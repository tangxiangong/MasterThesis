# Run with julia --project=plots verify_results.jl.
using CSV, Tables

const RESULTS = joinpath(@__DIR__, "results")
readrows(name) = Tables.rowtable(CSV.File(joinpath(RESULTS,name); strict=true))

function verify_reference(name,pair,m,κ,Ns)
    rows = sort(readrows(name);by=r->r.N)
    @assert getproperty.(rows,:N) == collect(Ns) name
    @assert all(r->(r.pair,r.m,r.kappa)==(pair,m,κ),rows) name
    @assert all(r->r.q≥32 && ispow2(r.q) && 0 < r.Ev_final ≤ r.Ev_max,rows) name
    @assert all(r->r.h≈sqrt(2)/m && r.R_ex≈r.tau^2/r.h && r.R_wk≈r.tau^2/r.h^1.5,rows) name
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

function verify_results()
    for (m,κ,fallback) in ((32,1,"grading_resolved_1.csv"),(32,3,"grading_resolved_3.csv"),
                          (32,5,"time_TH_32_endpoint.csv"),(32,6,"grading_resolved_6.csv"),
                          (64,5,"time_TH_64_verified.csv"))
        generated = "time_TH_$(m)_$(κ).csv"
        name = isfile(joinpath(RESULTS,generated)) ? generated : fallback
        verify_reference(name,"TH",m,κ,(32,64,128,256))
    end

    coupling = map(Iterators.product(("TH","SV"),(16,32,64))) do (pair,m)
        name = "coupling_$(pair)_$(m).csv"
        isfile(joinpath(RESULTS,name)) || error("Missing coupling result $name")
        rows = verify_reference(name,pair,m,5,(4,8,16,32,64))
        [merge(r,(;final_reference_pass=true,max_reference_pass=true)) for r in rows]
    end
    all_coupling = sort(vcat(coupling...);by=r->(r.pair,r.m,r.N))
    CSV.write(joinpath(RESULTS,"coupling.csv"),all_coupling)

    energy = readrows("energy.csv")
    @assert Set((r.pair,r.m,r.kappa,r.N) for r in energy) ==
        Set((pair,16,κ,N) for pair in ("TH","SV") for κ in (1,5) for N in (4,8,16,32))
    @assert length(energy)==16
    @assert all(r->max(r.eta_E,r.eta_C,r.Gplus)<1e-11,energy)

    strong = isfile(joinpath(RESULTS,"strong_16_32_64.csv")) ?
        readrows("strong_16_32_64.csv") : vcat(readrows("strong_16.csv"),readrows("strong_32_64.csv"))
    @assert Set((r.pair,r.m) for r in strong) == Set((pair,m) for pair in ("TH","SV") for m in (16,32,64))
    @assert length(strong)==6
    @assert all(r->r.N==4r.m && min(r.M1,r.M_inf,r.J_t,r.J_A)>0 && r.sampling_change<1e-3,strong)
    @info "Diagnostics verified" coupling_runs=length(all_coupling) energy_runs=length(energy) strong_runs=length(strong)
end

if abspath(PROGRAM_FILE)==@__FILE__
    verify_results()
end
