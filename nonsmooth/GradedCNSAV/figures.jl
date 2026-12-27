# Run with julia --project=plots figures.jl. GR renders PNGs headlessly.
get!(ENV, "GKSwstype", "100")
using CSV, Plots, Tables

const RESULTS = get(ENV,"CNSAV_RESULTS",joinpath(@__DIR__,"results"))
readrows(name) = Tables.rowtable(CSV.File(joinpath(RESULTS,name); strict=true))
gr()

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
    runs = readrows("temporal.csv")
    fig = plot(layout=(1,2),link=:both,size=(960,410),dpi=180,
               xscale=:log10,yscale=:log10,xlabel="Largest step τ",
               xticks=([0.005,0.02,0.1],["0.005","0.02","0.1"]),
               legend=:topright,gridalpha=0.15,legendfontsize=8)
    fits = NamedTuple[]
    for (panel,pair) in enumerate(("TH","SV"))
        pane = fig[panel]
        plot!(pane;title=pair,ylabel=panel==1 ? "Maximum nodal velocity error" : "")
        for (k,marker) in zip((1,3,4,5,6),(:circle,:diamond,:star5,:square,:utriangle))
            pair=="TH" && k==4 && continue
            rows = sort(filter(r->r.pair==pair && r.m==32 && r.kappa==k,runs);by=r->r.N)
            @assert getproperty.(rows,:N)==[32,64,128,256]
            tau, errors = getproperty.(rows,:tau),getproperty.(rows,:Ev_max)
            x,y = log.(tau),log.(errors)
            xc,yc = x .- sum(x)/length(x), y .- sum(y)/length(y)
            slope = sum(xc.*yc)/sum(abs2,xc)
            plot!(pane,tau,errors;marker,markersize=3,linewidth=1.5,
                  color=findfirst(==(k),(1,3,4,5,6)),label="κ=$k")
            finest = last(rows)
            push!(fits,(;pair,kappa=k,N=finest.N,tau=finest.tau,Ev_max=finest.Ev_max,
                         fitted_order_v=slope,Es_max=finest.Es_max))
        end
        guide = [0.035,0.15]
        plot!(pane,guide,5e-7 .* (guide ./ first(guide)).^2;
              color=:gray35,linestyle=:dash,linewidth=1.3,label="Slope 2")
    end
    savefig(fig,joinpath(RESULTS,"grading.png"))
    CSV.write(joinpath(RESULTS,"grading_fits.csv"),fits)
end

if abspath(PROGRAM_FILE)==@__FILE__
    energy_figure()
    grading_figure()
end
