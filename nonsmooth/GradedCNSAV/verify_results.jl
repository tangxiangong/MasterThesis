# Validate the independent trials before assembling the tables read by Typst.
using CSV, Tables

const RESULTS = get(ENV,"CNSAV_RESULTS",joinpath(@__DIR__,"results"))
readrows(name) = Tables.rowtable(CSV.File(joinpath(RESULTS,name); strict=true))

startup_step(N,κ) = 1/(1+(1+(N-2)/κ)^κ)
largest_step(N,κ) = 1-startup_step(N,κ)*(1+(1+(N-3)/κ)^κ)

function verify_reference(name,pair,m,κ,Ns; forced=false)
    rows = sort(readrows(name);by=r->r.N)
    @assert getproperty.(rows,:N) == collect(Ns) name
    @assert all(r->(r.pair,r.m,r.kappa)==(pair,m,κ),rows) name
    @assert all(r->r.q≥32 && ispow2(r.q) && 0 < r.Ev_final ≤ r.Ev_max,rows) name
    @assert all(r->r.h≈sqrt(2)/m && r.tau≈largest_step(r.N,κ),rows) name
    @assert all(r->0 < r.Es_max < Inf && 0 ≤ min(r.eta_E,r.eta_C) &&
                   max(r.eta_E,r.eta_C)<1e-11 && 0 ≤ r.Gplus < (forced ? Inf : 1e-11),rows) name
    @assert all(r->r.final_reference_pass && r.max_reference_pass,rows) name
    @assert ismissing(first(rows).order_v) && ismissing(first(rows).order_s) name
    ratios = map(((:Ev_final,:prev_final,:change_final),(:Ev_max,:prev_max,:change_max))) do (err,previous,change)
        @assert all(r -> isfinite(r[err]) && 0 ≤ r[previous] < Inf && 0 ≤ r[change] < Inf, rows) name
        threshold = 0.05*minimum(r[err] for r in rows if r[err]>0)
        ratio = maximum(max(r[previous],r[change]) for r in rows)/threshold
        @assert ratio ≤ 1 "Unresolved $err reference in $name"
        ratio
    end
    for (coarse,fine) in zip(rows,Iterators.drop(rows,1))
        span = log(coarse.tau/fine.tau)
        @assert span > 0 name
        @assert fine.order_v ≈ log(coarse.Ev_max/fine.Ev_max)/span name
        @assert fine.order_s ≈ log(coarse.Es_max/fine.Es_max)/span name
    end
    @info "Reference refinements verified" file=name terminal_ratio=ratios[1] nodal_ratio=ratios[2]
    rows
end

function verify_pressure()
    pressure = readrows("pressure.csv")
    forced = readrows("forced_study.csv")
    @assert length(pressure)==18 && length(forced)==10
    # The affine gradient is exactly representable. It must leave the
    # velocity of the separately assembled weak-load experiment unchanged.
    for pair in ("TH","SV"), N in (16,32,64,128,256)
        row = only(r for r in pressure if (r.study,r.pair,r.m,r.N)==("time",pair,6,N))
        base = only(r for r in forced if (r.pair,r.m,r.N)==(pair,6,N))
        @assert isapprox(row.max_velocity_error,base.Ev_max;rtol=0,atol=1e-12)
    end
    # In SV the pure gradient gives the L² projection of x²y−1/6.
    # Orthogonality separates spatial error and interpolation in time.
    primitive(t) = (4/3)*t^(3/4)
    δ = startup_step(16,5)
    t = [0.0; δ; [δ*(1+(1+(i-2)/5)^5) for i in 2:16]]
    t[end] = 1.0
    steps = zip(t[1:end-1],t[2:end])
    mean_sq = sum((primitive(b)-primitive(a))^2/(b-a) for (a,b) in steps)
    for m in (4,8,12,16)
        row = only(r for r in pressure if (r.study,r.pair,r.m,r.N)==("space","SV",m,16))
        gap_sq = (row.primitive_error/primitive(1.0))^2
        projected_sq = 7/180-gap_sq
        @assert min(gap_sq,projected_sq)>0
        @assert row.mean_error ≈ sqrt(mean_sq*gap_sq)
        mid_sq = maximum(steps) do (a,b)
            actual = primitive((a+b)/2)
            affine = (primitive(a)+primitive(b))/2
            actual^2*gap_sq + (actual-affine)^2*projected_sq
        end
        @assert row.mid_error ≈ sqrt(mid_sq)
    end
    @info "Pressure gradient shifts and SV projection identities verified"
end

function verify_history()
    rows = readrows("history.csv")
    expected = Set((pair,m,N) for pair in ("TH","SV") for m in (16,32,64)
                   for N in (4,8,16,32,64,4m))
    @assert length(rows)==length(expected) && Set((r.pair,r.m,r.N) for r in rows)==expected
    for r in rows
        @assert r.kappa==5 && r.h≈sqrt(2)/r.m && r.tau≈largest_step(r.N,5)
        @assert 0 < r.Lambda_h < Inf && 0 < r.Gamma_hat_h < Inf
        @assert 0 ≤ r.sampling_change < 1e-3 && 0 ≤ r.delta_G1_sq < Inf
    end
    # The initial projection and its constrained convection are independent of N.
    for pair in ("TH","SV"), m in (16,32,64)
        loads = [r.delta_G1_sq/startup_step(r.N,5) for r in rows if (r.pair,r.m)==(pair,m)]
        @assert minimum(loads) ≈ maximum(loads)
    end
    @info "Numerical histories verified" runs=length(rows)
end

# The trial tables retain the two reference flags checked above.
function reported(r)
    (; r.pair,r.m,r.kappa,r.N,r.h,r.tau,r.q,r.Ev_final,r.Ev_max,r.Es_max,
       r.order_v,r.order_s,r.prev_final,r.change_final,r.prev_max,r.change_max,
       r.eta_E,r.eta_C,r.Gplus)
end

function verify_spatial()
    rows = readrows("space_2_4_8_16.csv")
    @assert length(rows)==8
    for t in (1/40,1/20)
        group = sort(filter(r->r.t==t,rows);by=r->r.m)
        @assert getproperty.(group,:m)==[2,4,8,16]
        threshold = 0.05*minimum(r.Ev for r in group)
        @assert isfinite(threshold) && threshold>0
        @assert ismissing(first(group).order)
        @assert length(unique((r.mref,r.pref,r.N,r.mother_steps,r.q) for r in group))==1
        for r in group
            @assert isfinite(r.Ev) && r.h≈sqrt(2)/r.m
            @assert r.N≥128 && ispow2(r.N) && r.pref==6 && r.mref==16
            @assert r.mother_steps*r.q==r.N && r.mother_steps in (32,r.N) && r.q≥1
            @assert all(x->0≤x≤threshold,(r.dt_change1,r.dt_change2,r.ref_change1,
                                         r.ref_change2,r.quad_change,r.solve_change))
        end
        for (a,b) in zip(group,Iterators.drop(group,1))
            @assert b.order≈log(a.Ev/b.Ev)/log(a.h/b.h)
        end
    end
    @info "Spatial differences verified" runs=length(rows)
end

function verify_resolution()
    projections = readrows("resolution.csv")
    @assert length(projections)==24
    @assert Set((r.pair,r.m,r.N,r.degree,r.corrections) for r in projections)==
        Set((pair,m,32,d,c) for pair in ("TH","SV") for m in (8,16,32,64)
            for (d,c) in ((12,1),(18,0),(24,0)))
    @assert all(r->0≤r.projection_change≤r.max_velocity_change<Inf &&
                   0≤r.max_scalar_change<Inf,projections)
    rows = readrows("error_resolution.csv")
    @assert length(rows)==14
    for (pair,m,N,q) in (("TH",16,8,32),("SV",16,8,32),("TH",32,256,8),("TH",64,256,8))
        group = filter(r->(r.pair,r.m,r.N,r.q)==(pair,m,N,q),rows)
        settings = [(12,6,0),(24,6,0),(12,6,2)]
        N==8 && push!(settings,(12,10,0))
        @assert [(r.initial_degree,r.form_degree,r.corrections) for r in group] == settings
        base = first(group)
        @assert base.max_error_change==base.projection_change==0
        for r in group
            @assert 0≤r.projection_change<Inf && 0<r.Ev_final≤r.Ev_max<Inf
            @assert 0≤r.final_error_change≤r.max_error_change<Inf
            @assert 0≤r.eta_C<1e-11 && 0≤r.eta_E<1e-11
            # Reverse triangle inequalities for the velocity-error fields.
            @assert abs(r.Ev_final-base.Ev_final) ≤ r.final_error_change+8eps(r.Ev_max)
            @assert abs(r.Ev_max-base.Ev_max) ≤ r.max_error_change+8eps(r.Ev_max)
        end
    end
    @info "Resolution checks verified" projections=length(projections) paired_runs=length(rows)
end

function verify_results()
    if isfile(joinpath(RESULTS,"pilot.csv"))
        verify_reference("pilot.csv","TH",4,5,(4,8,16))
    end
    temporal = NamedTuple[]
    for pair in ("TH","SV"), m in (32,64)
        exponents = m==64 ? (5,) : pair=="TH" ? (1,3,5,6) : (1,3,4,5,6)
        for κ in exponents
            name = "time_$(pair)_$(m)_$(κ).csv"
            append!(temporal,reported.(verify_reference(name,pair,m,κ,(32,64,128,256))))
        end
    end
    @assert length(temporal)==44
    for pair in ("TH","SV")
        verify_reference("singular_$(pair).csv",pair,4,5,(32,64,128,256);forced=true)
    end
    verify_history()
    verify_resolution()
    verify_spatial()
    verify_pressure()

    coupling = NamedTuple[]
    for pair in ("TH","SV"), m in (16,32,64)
        name = "coupling_$(pair)_$(m).csv"
        append!(coupling,reported.(verify_reference(name,pair,m,5,(4,8,16,32,64))))
    end
    @assert length(coupling)==30

    energy = readrows("energy.csv")
    @assert Set((r.pair,r.m,r.kappa,r.N) for r in energy) ==
        Set((pair,16,κ,N) for pair in ("TH","SV") for κ in (1,5) for N in (4,8,16,32))
    @assert length(energy)==16
    @assert all(r->r.tau≈largest_step(r.N,r.kappa) && 0 ≤ min(r.eta_E,r.eta_C,r.Gplus) &&
                   max(r.eta_E,r.eta_C,r.Gplus)<1e-11,energy)

    trace = readrows("energy_trace.csv")
    @assert length(trace)==36
    for pair in ("TH","SV"), κ in (1,5)
        group = filter(r->r.pair==pair && r.kappa==κ,trace)
        @assert getproperty.(group,:n)==collect(0:8)
        @assert first(group).H_over_H0==1 && last(group).t==1
        @assert issorted(getproperty.(group,:H_over_H0);rev=true)
        @assert all(r->r.N==8 && abs(r.balance_over_H0-1)<1e-11,group)
    end

    strong = readrows("strong_16_32_64.csv")
    @assert Set((r.pair,r.m) for r in strong) == Set((pair,m) for pair in ("TH","SV") for m in (16,32,64))
    @assert length(strong)==6
    @assert all(r->r.N==4r.m && r.tau≈largest_step(r.N,5) &&
                   all(v->0<v<Inf,(r.M1,r.M_inf,r.J_t,r.J_A)) && 0≤r.sampling_change<1e-3,strong)
    CSV.write(joinpath(RESULTS,"temporal.csv"),temporal)
    CSV.write(joinpath(RESULTS,"coupling.csv"),coupling)
    @info "Diagnostics verified" temporal=length(temporal) coupling=length(coupling) energy=length(energy) strong=length(strong)
end

if abspath(PROGRAM_FILE)==@__FILE__
    isempty(ARGS) || error("Usage: verify_results.jl")
    verify_results()
end
