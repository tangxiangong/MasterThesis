# Run with julia --project=plots figures.jl. GR renders PNGs headlessly.
get!(ENV, "GKSwstype", "100")
using CSV, Plots, Tables

const RESULTS = joinpath(@__DIR__, "results")
readrows(name) = Tables.rowtable(CSV.File(joinpath(RESULTS,name); strict=true))
gr()

function merge_time_refinements()
    base = sort(readrows("time_TH_64_q32.csv"); by=r->r.N)
    extensions = readrows("time_TH_64_extension.csv")
    rows = map(base) do row
        candidates = filter(r->r.N == row.N && r.q > row.q, extensions)
        isempty(candidates) ? row : merge(row, argmax(r->r.q, candidates))
    end
    for (err,previous,change) in ((:Ev_final,:prev_final,:change_final),(:Ev_max,:prev_max,:change_max))
        all(r->0 < r[err] < Inf, rows) || error("Invalid $err reference error")
        tolerance = 0.05*minimum(r[err] for r in rows)
        for r in rows
            0 ≤ r[previous] ≤ tolerance && 0 ≤ r[change] ≤ tolerance ||
                error("Unresolved $err at N=$(r.N)")
        end
    end
    verified = map(eachindex(rows)) do i
        r = rows[i]
        order_v = i==1 ? missing : log(rows[i-1].Ev_max/r.Ev_max)/log(rows[i-1].tau/r.tau)
        merge(r,(;order_v,final_reference_pass=true,max_reference_pass=true))
    end
    CSV.write(joinpath(RESULTS,"time_TH_64_verified.csv"),verified)
end

function energy_figure()
    rows = readrows("energy_trace.csv")
    fig = plot(layout=(1,2),link=:y,size=(940,370),dpi=170,
               xlabel="Time",gridalpha=0.18,legendfontsize=8)
    for (panel,pair) in enumerate(("TH","SV"))
        plot!(fig[panel],title=pair,ylabel=panel==1 ? "Fraction of initial joint energy" : "",
              legend=panel==1 ? false : :bottomleft)
        for (k,marker,color) in ((1,:circle,:steelblue),(5,:square,:darkorange))
            trace = sort(filter(r->r.pair==pair && r.kappa==k,rows);by=r->r.n)
            t = getproperty.(trace,:t)
            plot!(fig[panel],t,getproperty.(trace,:H_over_H0);marker,color,
                  markersize=3,linewidth=1.6,label="Energy, κ=$k")
            plot!(fig[panel],t,getproperty.(trace,:balance_over_H0);marker,color,
                  markercolor=:white,markerstrokecolor=color,linestyle=:dot,
                  markersize=2.8,linewidth=1.3,label="Balance, κ=$k")
        end
    end
    savefig(fig,joinpath(RESULTS,"energy.png"))
end

function grading_figure()
    fig = plot(xscale=:log10,yscale=:log10,xlabel="Largest time step τ",
               ylabel="Maximum nodal velocity error",legend=:topright,yticks=10.0 .^ (-6:-3),
               size=(680,500),dpi=170,gridalpha=0.2)
    fits = map((1,3,5,6),(:circle,:square,:diamond,:utriangle)) do k,marker
        name = "time_TH_32_$k.csv"
        if !isfile(joinpath(RESULTS,name))
            name = k==5 ? "time_TH_32_endpoint.csv" : "grading_resolved_$k.csv"
        end
        rows = sort(readrows(name);by=r->r.N)
        all(r->r.max_reference_pass,rows) || error("Unresolved nodal velocity reference in $name")
        tau, errors = getproperty.(rows,:tau), getproperty.(rows,:Ev_max)
        x,y = log.(tau),log.(errors)
        xc,yc = x .- sum(x)/length(x), y .- sum(y)/length(y)
        slope = sum(xc.*yc)/sum(abs2,xc)
        plot!(fig,tau,errors;marker,markersize=4,linewidth=1.7,
              label="κ=$k  (fit $(round(slope;digits=2)))")
        finest = last(rows)
        (;kappa=k,N=finest.N,tau=finest.tau,Ev_max=finest.Ev_max,
          fitted_order_v=slope,Es_max=finest.Es_max)
    end
    guide = [0.024,0.095]
    plot!(fig,guide,4e-7 .* (guide ./ first(guide)).^2;
          color=:gray35,linestyle=:dash,linewidth=1.3,label="Slope 2")
    savefig(fig,joinpath(RESULTS,"grading.png"))
    CSV.write(joinpath(RESULTS,"grading_fits.csv"),collect(fits))
end

if abspath(PROGRAM_FILE)==@__FILE__
    if isfile(joinpath(RESULTS,"time_TH_64_extension.csv"))
        merge_time_refinements()
    end
    energy_figure()
    grading_figure()
end
