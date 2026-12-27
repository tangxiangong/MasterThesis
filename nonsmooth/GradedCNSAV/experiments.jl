using GradedCNSAV, LinearAlgebra, Gridap
using Gridap.CellData: CellPoint, ReferenceDomain, Interpolable

include("history_sampling.jl")

BLAS.set_num_threads(parse(Int,get(ENV,"CNSAV_BLAS_THREADS","1")))
const EXPERIMENT_PAIRS = (:TH,:SV)
const COUPLING_MESHES = (16,32,64)
const COUPLING_STEPS = (4,8,16,32,64)
const TEMPORAL_STEPS = (32,64,128,256)
const out = get(ENV,"CNSAV_RESULTS",joinpath(@__DIR__,"results"))
function table(f, name, header; directory=out)
    mkpath(directory)
    file,io = mktemp(directory)
    try
        println(io,header)
        row(values...) = println(io,join(values,','))
        f(row)
        close(io)
        mv(file,joinpath(directory,name*".csv");force=true)
    finally
        isopen(io) && close(io)
        isfile(file) && rm(file)
    end
end

function energy_study()
    table("energy","pair,m,kappa,N,h,tau,eta_E,eta_C,Gplus") do row
        for pair in (:TH,:SV)
            m = 16
            fe = discretize(square_mesh(m;pair);pair)
            for κ in (1,5), N in (4,8,16,32)
                r = evolve(fe,graded_grid(N,κ))
                row(pair,m,κ,N,sqrt(2)/m,r.tau,r.eta_E,r.eta_C,r.Gplus)
                @assert max(r.eta_E,r.eta_C,r.Gplus) < 1e-11
            end
        end
    end
end

function energy_trace()
    table("energy_trace","pair,kappa,N,n,t,H_over_H0,balance_over_H0") do row
        for pair in (:TH,:SV)
            fe = discretize(square_mesh(16;pair);pair)
            H0 = l2sq(fe,fe.u)+1
            for κ in (1,5)
                N = 8
                sumD = 0.0
                row(pair,κ,N,0,0.0,1.0,1.0)
                evolve(fe,graded_grid(N,κ);observe=(n,t,u,s,Q,Σ,D)->begin
                    sumD += D
                    H = l2sq(fe,u)+s^2
                    row(pair,κ,N,n,t,H/H0,(H+sumD)/H0)
                end)
            end
        end
    end
end

function series(fe,t,q;method=:elimination,average_load=nothing)
    us = [fe.u]
    ss = [1.0]
    scalar = Ref(0.0)
    r = evolve(fe,t; subdivisions=q,method,average_load,observe=(n,time,u,s,Q,Σ,D)->begin
        if n % q == 0
            push!(us,u)
            push!(ss,s)
            scalar[] = max(scalar[],abs(s-exp(-time)))
        end
    end)
    (;us,ss,scalar=scalar[],r)
end

function distances(fe,a,b)
    length(a.us) == length(b.us) || throw(ArgumentError("time references must share the trial nodes"))
    difference = similar(first(a.us))
    final = largest = 0.0
    for (u,v) in zip(a.us,b.us)
        difference .= u .- v
        final = sqrt(l2sq(fe,difference))
        largest = max(largest,final)
    end
    (final,largest)
end

function time_study(m,κ,Ns; pair=:TH, name="time_$(pair)_$(m)_$(κ)",initial_degree=12,method=:elimination,max_q=typemax(Int))
    fe = discretize(square_mesh(m;pair);pair,initial_degree)
    run(grid,q) = series(fe,grid,q;method)
    reference_study(run,fe,pair,m,κ,Ns,name,max_q)
end

# Recompute both thresholds after each round. Refining one row can lower
# the smallest error and make a previously resolved row require more steps.
function reference_study(run,fe,pair,m,κ,Ns,name,max_q;directory=out)
    max_q ≥ 32 || throw(ArgumentError("need at least q=8,16,32"))
    grids = [graded_grid(N,κ) for N in Ns]
    trials = [run(t,1) for t in grids]
    qs = fill(8,length(Ns))
    refs = [run(t,8) for t in grids]
    previous = fill((Inf,Inf),length(Ns))
    changes = copy(previous)
    errors = distances.(Ref(fe),trials,refs)
    while true
        all(e->all(isfinite,e),errors) ||
            error("Nonfinite velocity difference in $name")
        thresholds = [0.05*minimum(e[j] for e in errors if e[j]>0) for j in 1:2]
        passed(i,j) = max(previous[i][j],changes[i][j]) ≤ thresholds[j]
        refine = [i for i in eachindex(Ns)
                  if !(passed(i,1) && passed(i,2))]
        if isempty(refine)
            resolved = [all(i->passed(i,j),eachindex(Ns)) for j in 1:2]
            header = "pair,m,kappa,N,h,tau,q,Ev_final,Ev_max,Es_max,order_v,order_s," *
                     "prev_final,change_final,prev_max,change_max,eta_E,eta_C,Gplus," *
                     "final_reference_pass,max_reference_pass"
            table(name,header;directory) do row
                for (i,N) in enumerate(Ns)
                    tr = trials[i]; r = tr.r; h = sqrt(2)/m
                    order(a,b) = log(a/b)/log(trials[i-1].r.tau/r.tau)
                    ov = (i==1 || !resolved[2]) ? "" : order(errors[i-1][2],errors[i][2])
                    os = i==1 ? "" : order(trials[i-1].scalar,tr.scalar)
                    @assert 0 < errors[i][1] ≤ errors[i][2]
                    @assert max(r.eta_E,r.eta_C) < 1e-11
                    if hasproperty(r,:work)
                        @assert isfinite(r.work) && 0 ≤ r.Gplus < Inf
                        @assert abs(l2sq(fe,r.u)+r.s^2+r.sum_D-(l2sq(fe,fe.u)+1)-r.work) < 1e-11
                    else
                        @assert r.Gplus < 1e-11
                    end
                    row(pair,m,κ,N,h,r.tau,qs[i],errors[i]...,tr.scalar,ov,os,
                        previous[i][1],changes[i][1],previous[i][2],changes[i][2],
                        r.eta_E,r.eta_C,r.Gplus,resolved...)
                end
            end
            return
        end
        for i in refine
            qs[i] ≤ max_q ÷ 2 || error("Unresolved reference in $name, N=$(Ns[i]), q=$(qs[i])")
        end
        for i in refine
            qs[i] *= 2
            @info "Refining time reference" pair m kappa=κ N=Ns[i] subdivisions=qs[i]
            finer = run(grids[i],qs[i])
            previous[i],changes[i] = changes[i],distances(fe,refs[i],finer)
            all(isfinite,changes[i]) ||
                error("Nonfinite reference change in $name, N=$(Ns[i]), q=$(qs[i])")
            refs[i] = finer
            # Only this row changed. The stopping thresholds still use
            # every row, including those resolved in earlier rounds.
            errors[i] = distances(fe,trials[i],finer)
        end
    end
end

# P2 is sampled on nested barycentric lattices, including all edges.
function sampled_maxsq(fe,u,subdiv)
    pts = [Point(i/subdiv,j/subdiv) for i in 0:subdiv for j in 0:subdiv-i]
    cp = CellPoint(fill(pts,num_cells(fe.Ω)),fe.Ω,ReferenceDomain())
    maximum(cell -> maximum(v->v⋅v,cell),velocity(fe,u)(cp))
end

function resolved_maxsq(fe,u)
    subdiv = 4
    coarse = sampled_maxsq(fe,u,subdiv)
    previous_change = Inf
    while true
        subdiv *= 2
        fine = sampled_maxsq(fe,u,subdiv)
        change = abs(fine-coarse)/max(fine,floatmin())
        if max(change,previous_change) < 1e-3
            return fine,max(change,previous_change)
        end
        coarse,previous_change = fine,change
    end
end

function mixed_riesz(fe,load)
    rhs = zeros(size(fe.mixed,1))
    rhs[1:fe.nv] = load
    (fe.projection \ rhs)[1:fe.nv]
end

function strong_study(ms=(16,32,64))
    table("strong_"*join(ms,"_"),"pair,m,N,tau,M1,M_inf,J_t,J_A,sampling_change") do row
        for m in ms, pair in (:TH,:SV)
            fe = discretize(square_mesh(m;pair);pair)
            lattices = HistoryLattices(fe)
            N = 4m
            t = graded_grid(N)
            prev = fe.u
            M1 = dot(prev,fe.stiff,prev)
            Mi = Jt = JA = sampling_change = 0.0
            r = evolve(fe,t;observe=(n,time,u,s,Q,Σ,D)->begin
                k = time-t[n]
                AQ = mixed_riesz(fe,fe.stiff*Q)
                JA += k*l2sq(fe,AQ)
                Jt += l2sq(fe,u-prev)/k
                M1 = max(M1,dot(u,fe.stiff,u))
                maxsq,change = accelerated_maxsq(fe,u,lattices)
                sampling_change = max(sampling_change,change)
                Mi = max(Mi,sqrt(min(time,1))*maxsq)
                prev = u
            end)
            @assert max(r.eta_E,r.eta_C,r.Gplus) < 1e-11
            row(pair,m,N,r.tau,M1,Mi,Jt,JA,sampling_change)
        end
    end
end

function history_diagnostics(fe,t;method=:endpoint,maximum_sample=resolved_maxsq)
    ks = diff(t)
    y0 = velocity(fe,fe.u)
    initial_load = assemble_vector(v->∫(GradedCNSAV.skew_density(y0,v))*fe.dx,fe.V)
    G1 = mixed_riesz(fe,initial_load)
    older = prev = fe.u
    Λ = Γ = sampling_change = 0.0
    r = evolve(fe,t;method,observe=(n,time,u,s,Q,Σ,D)->begin
        k = ks[n]
        y = n ≤ 2 ? prev : prev + (k/(2ks[n-1]))*(prev-older)
        if n ≥ 3
            Λ += k*dot(y,fe.stiff,y)
        end
        maxsq,change = maximum_sample(fe,y)
        sampling_change = max(sampling_change,change)
        dy = ∇(velocity(fe,y))
        grad_sq = dy⊙dy
        grad4 = sum(∫(grad_sq*grad_sq)*fe.dx)^(1/4)
        Γ += k*(sqrt(maxsq)+grad4)^2
        older,prev = prev,u
    end)
    @assert max(r.eta_E,r.eta_C,r.Gplus) < 1e-11
    (;tau=r.tau,Lambda_h=Λ,Gamma_hat_h=Γ,delta_G1_sq=ks[1]*l2sq(fe,G1),sampling_change)
end

function history_study()
    table("history","pair,m,kappa,N,h,tau,Lambda_h,Gamma_hat_h,delta_G1_sq,sampling_change") do row
        for pair in EXPERIMENT_PAIRS, m in COUPLING_MESHES
            fe = discretize(square_mesh(m;pair);pair)
            κ = 5
            lattices = HistoryLattices(fe)
            maximum_sample(fe,u) = accelerated_maxsq(fe,u,lattices)
            for N in sort!(unique([COUPLING_STEPS...;4m]))
                r = history_diagnostics(fe,graded_grid(N,κ);maximum_sample)
                row(pair,m,κ,N,sqrt(2)/m,r.tau,r.Lambda_h,r.Gamma_hat_h,r.delta_G1_sq,r.sampling_change)
            end
        end
    end
end

# For nested TH meshes, prolonging the *coarse* P2 function to the fine
# nodes represents it exactly on every fine triangle.
function spatial_distance(a,b)
    coarse = Interpolable(velocity(a.fe,a.u))
    fine_values = get_free_dof_values(interpolate_everywhere(coarse,b.fe.V))
    sqrt(l2sq(b.fe,fine_values-b.u))
end

spatial_time_change(a,b) = sqrt(l2sq(a.fe,a.u-b.u))

# The two velocity changes add by the triangle inequality in the common L² norm.
function spatial_error_change(changes,coarse_count,reference_pairs)
    bound = maximum(changes[i]+last(changes) for i in 1:coarse_count)
    for i in reference_pairs
        bound = max(bound,changes[i]+changes[i+1])
    end
    bound
end

# Scalar convergence has an exact reference even before velocity references
# have converged. Keep these measured errors in a separate table.
function grading_scalar()
    table("grading_scalar","m,kappa,N,tau,Es_max,order_s,eta_E,eta_C") do row
        for m in (32,64)
            fe = discretize(square_mesh(m))
            for κ in (m==32 ? (1,3,5,6) : (5,))
                old = nothing
                for N in (32,64,128,256)
                    trial = series(fe,graded_grid(N,κ),1)
                    r = trial.r
                    order = isnothing(old) ? "" : log(old.scalar/trial.scalar)/log(old.r.tau/r.tau)
                    row(m,κ,N,r.tau,trial.scalar,order,r.eta_E,r.eta_C)
                    old = trial
                end
            end
        end
    end
end

function resolution_checks(ms=(8,16,32,64); N=32)
    table("resolution","pair,m,N,degree,corrections,projection_change,max_velocity_change,max_scalar_change") do row
        for m in ms, pair in (:TH,:SV)
            model = square_mesh(m;pair)
            fe = discretize(model;pair)
            t = graded_grid(N)
            base = series(fe,t,1)
            for (degree,corrections) in ((18,0),(24,0),(12,1))
                other = discretize(model;pair,initial_degree=degree,corrections)
                trial = series(other,t,1)
                row(pair,m,N,degree,corrections,sqrt(l2sq(fe,fe.u-other.u)),
                    distances(fe,base,trial)[2],maximum(abs.(base.ss-trial.ss)))
            end
        end
    end
end

# Perturb the trial and its same-space reference together. The q=8 runs
# probe sensitivity to arithmetic and quadrature at the finest temporal level.
function error_resolution_checks()
    cases = ((:TH,16,8,32),(:SV,16,8,32),(:TH,32,256,8),(:TH,64,256,8))
    table("error_resolution",
          "pair,m,N,q,initial_degree,form_degree,corrections,projection_change,Ev_final,Ev_max,Es_max,final_error_change,max_error_change,eta_E,eta_C") do row
        for (pair,m,N,q) in cases
            model = square_mesh(m;pair)
            t = graded_grid(N)
            fe = discretize(model;pair)
            base = series(fe,t,1;method=:endpoint)
            base_ref = series(fe,t,q;method=:endpoint)
            final,nodal = distances(fe,base,base_ref)
            row(pair,m,N,q,12,6,0,0.0,final,nodal,base.scalar,0.0,0.0,base.r.eta_E,base.r.eta_C)
            for (initial_degree,quadrature_degree,corrections) in ((24,6,0),(12,6,2),(12,10,0))
                # The degree-six forms are polynomial integrals. Recheck at
                # higher quadrature on coarse steps of each element pair.
                quadrature_degree > 6 && N > 8 && continue
                other = discretize(model;pair,initial_degree,quadrature_degree,corrections)
                trial = series(other,t,1;method=:endpoint)
                reference = series(other,t,q;method=:endpoint)
                final_error,max_error = distances(other,trial,reference)
                error_change = [sqrt(l2sq(fe,(u-v)-(u₀-v₀)))
                                for (u,v,u₀,v₀) in zip(trial.us,reference.us,base.us,base_ref.us)]
                row(pair,m,N,q,initial_degree,quadrature_degree,corrections,
                    sqrt(l2sq(fe,fe.u-other.u)),final_error,max_error,trial.scalar,
                    last(error_change),maximum(error_change),trial.r.eta_E,trial.r.eta_C)
            end
            @info "Error sensitivity measured" pair m N q
        end
    end
end

# Late-time screen retained to quantify time contamination of the original observations.
# Save raw differences to diagnose time contamination before increasing m_ref.
function spatial_screen(ms=(8,16,32,64),mref=128,Ns=(32,64))
    all(m->2≤m<mref && rem(mref,m)==0,ms) ||
        throw(ArgumentError("each coarse Taylor–Hood grid must be nested in the reference grid"))
    table("spatial_screen","time,m,m_ref,N,h,coarse_fine_difference,time_change,reference_time_change") do row
        ref = discretize(square_mesh(mref;pair=:TH);pair=:TH)
        for time in (0.25,1.0)
            refs = [evolve(ref,graded_grid(N;T=time)).u for N in Ns]
            for m in ms
                fe = discretize(square_mesh(m;pair=:TH);pair=:TH)
                prev = nothing
                for (i,N) in enumerate(Ns)
                    u = evolve(fe,graded_grid(N;T=time)).u
                    diff = spatial_distance((;fe,u),(;fe=ref,u=refs[i]))
                    change = i==1 ? "" : sqrt(l2sq(fe,u-prev))
                    refchange = i==1 ? "" : sqrt(l2sq(ref,refs[i]-refs[i-1]))
                    row(time,m,mref,N,sqrt(2)/m,diff,change,refchange)
                    prev = u
                end
            end
        end
    end
end

function coupling_groups(args)
    isempty(args) && return Iterators.product(EXPERIMENT_PAIRS,COUPLING_MESHES)
    length(args)==2 || throw(ArgumentError("expected coupling or coupling PAIR M"))
    pair = Symbol(args[1])
    m = tryparse(Int,args[2])
    pair in EXPERIMENT_PAIRS && !isnothing(m) && m ≥ 2 ||
        throw(ArgumentError("expected pair TH or SV and an integer mesh size of at least 2"))
    ((pair,m),)
end

include("spatial_convergence.jl")

function main(args)
    study = isempty(args) ? "energy" : args[1]
    if study == "energy"
        energy_study()
        energy_trace()
    elseif study == "scalar"
        grading_scalar()
    elseif study == "resolution"
        resolution_checks()
    elseif study == "error-resolution"
        error_resolution_checks()
    elseif study == "time"
        for pair in EXPERIMENT_PAIRS, m in (32,64)
            time_study(m,5,TEMPORAL_STEPS;pair,method=:endpoint)
        end
    elseif study == "grading"
        for pair in EXPERIMENT_PAIRS, κ in (pair==:SV ? (1,3,4,5,6) : (1,3,5,6))
            time_study(32,κ,TEMPORAL_STEPS;pair,method=:endpoint)
        end
    elseif study == "coupling"
        for (pair,m) in coupling_groups(args[2:end])
            time_study(m,5,COUPLING_STEPS;pair,method=:endpoint,name="coupling_$(pair)_$m")
        end
    elseif study == "strong"
        strong_study()
    elseif study == "history"
        history_study()
    elseif study == "spatial-screen"
        spatial_screen()
    elseif study == "space"
        spatial_main(args[2:end])
    elseif study == "pilot"
        time_study(4,5,[4,8,16];name="pilot")
    else
        error("unknown study $study")
    end
end

if abspath(PROGRAM_FILE) == @__FILE__
    main(ARGS)
end
