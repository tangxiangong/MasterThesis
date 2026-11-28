using GradedCNSAV, LinearAlgebra, Gridap
using Gridap.CellData: CellPoint, ReferenceDomain, Interpolable

BLAS.set_num_threads(parse(Int,get(ENV,"CNSAV_BLAS_THREADS","1")))
out = joinpath(@__DIR__,"results")
mkpath(out)
function table(f, name, header)
    file,io = mktemp(out)
    try
        println(io,header)
        row(values...) = println(io,join(values,','))
        f(row)
        close(io)
        mv(file,joinpath(out,name*".csv");force=true)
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

function series(fe,t,q;method=:elimination)
    us = [fe.u]
    ss = [1.0]
    scalar = Ref(0.0)
    r = evolve(fe,t; subdivisions=q,method,observe=(n,time,u,s,Q,Σ,D)->begin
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
    errors = [sqrt(l2sq(fe,u-v)) for (u,v) in zip(a.us,b.us)]
    (last(errors),maximum(errors))
end

# Evaluate both successive reference changes against the smallest positive
# error for each norm across *all* the resolutions in the study.
function time_study(m,κ,Ns; pair=:TH, name="time_$(pair)_$(m)_$(κ)",initial_degree=12,method=:elimination,max_q=typemax(Int))
    max_q ≥ 32 || throw(ArgumentError("need at least q=8,16,32"))
    fe = discretize(square_mesh(m;pair);pair,initial_degree)
    grids = graded_grid.(Ns,κ)
    trials = [series(fe,t,1;method) for t in grids]
    qs = fill(8,length(Ns))
    refs = [series(fe,t,8;method) for t in grids]
    previous = fill((Inf,Inf),length(Ns))
    changes = copy(previous)
    while true
        errors = distances.(Ref(fe),trials,refs)
        thresholds = [0.05*minimum(e[j] for e in errors if e[j]>0) for j in 1:2]
        passed(i,j) = max(previous[i][j],changes[i][j]) ≤ thresholds[j]
        refine = [i for i in eachindex(Ns)
                  if qs[i] ≤ max_q ÷ 2 && !(passed(i,1) && passed(i,2))]
        if isempty(refine)
            resolved = [all(i->passed(i,j),eachindex(Ns)) for j in 1:2]
            table(name,"pair,m,kappa,N,h,tau,q,Ev_final,Ev_max,Es_max,order_v,order_s,prev_final,change_final,prev_max,change_max,R_ex,R_wk,eta_E,eta_C,Gplus,final_reference_pass,max_reference_pass") do row
                for (i,N) in enumerate(Ns)
                    tr = trials[i]; r = tr.r; h = sqrt(2)/m
                    order(a,b) = log(a/b)/log(trials[i-1].r.tau/r.tau)
                    ov = (i==1 || !resolved[2]) ? "" : order(errors[i-1][2],errors[i][2])
                    os = i==1 ? "" : order(trials[i-1].scalar,tr.scalar)
                    row(pair,m,κ,N,h,r.tau,qs[i],errors[i]...,tr.scalar,ov,os,
                        previous[i][1],changes[i][1],previous[i][2],changes[i][2],
                        r.tau^2/h,r.tau^2/h^1.5,r.eta_E,r.eta_C,r.Gplus,resolved...)
                end
            end
            return
        end
        for i in refine
            qs[i] *= 2
            @info "Refining time reference" pair m kappa=κ N=Ns[i] subdivisions=qs[i]
            finer = series(fe,grids[i],qs[i];method)
            previous[i],changes[i] = changes[i],distances(fe,refs[i],finer)
            refs[i] = finer
        end
    end
end

# P2 is sampled on nested barycentric lattices, including all edges.
function sampled_maxsq(fe,u,subdiv)
    pts = [Point(i/subdiv,j/subdiv) for i in 0:subdiv for j in 0:subdiv-i]
    cp = CellPoint(fill(pts,num_cells(fe.Ω)),fe.Ω,ReferenceDomain())
    maximum(cell -> maximum(v->v⋅v,cell),velocity(fe,u)(cp))
end

function strong_study(ms=(16,32,64))
    table("strong_"*join(ms,"_"),"pair,m,N,tau,M1,M_inf,J_t,J_A,sampling_change") do row
        for m in ms, pair in (:TH,:SV)
            fe = discretize(square_mesh(m;pair);pair)
            N = 4m
            t = graded_grid(N)
            prev = fe.u
            M1 = dot(prev,fe.stiff,prev)
            Mi = Jt = JA = sampling_change = 0.0
            r = evolve(fe,t;observe=(n,time,u,s,Q,Σ,D)->begin
                k = time-t[n]
                rhs = zeros(size(fe.mixed,1))
                rhs[1:fe.nv] = fe.stiff*Q
                AQ = (fe.projection \ rhs)[1:fe.nv]
                JA += k*l2sq(fe,AQ)
                Jt += l2sq(fe,u-prev)/k
                M1 = max(M1,dot(u,fe.stiff,u))
                subdiv = 4
                coarse = sampled_maxsq(fe,u,subdiv)
                previous_change = Inf
                while true
                    subdiv *= 2
                    fine = sampled_maxsq(fe,u,subdiv)
                    change = abs(fine-coarse)/max(fine,floatmin())
                    if max(change,previous_change) < 1e-3
                        sampling_change = max(sampling_change,change,previous_change)
                        Mi = max(Mi,sqrt(min(time,1))*fine)
                        break
                    end
                    coarse,previous_change = fine,change
                end
                prev = u
            end)
            row(pair,m,N,r.tau,M1,Mi,Jt,JA,sampling_change)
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

function spatial_snapshot(m,N,time;reuse_fraction=0.08)
    fe = discretize(square_mesh(m))
    u = evolve(fe,graded_grid(N;T=time);method=:endpoint,reuse_fraction).u
    # Comparisons need the P2 basis and mass norm only. Release the saddle
    # matrices and factorizations before assembling the next finer mesh.
    (;fe=(;V=fe.V,mass=fe.mass),u)
end

function spatial_study(ms=(8,16,32,64); first_ref=128,times=(0.25,1.0))
    all(m->2≤m<first_ref && rem(first_ref,m)==0,ms) ||
        throw(ArgumentError("each coarse square grid must be nested in the reference grid"))
    suffix = length(times)==1 ? "_t"*string(only(times)) : ""
    table("space_"*join(ms,"_")*suffix,"t,m,h,N,mref,Ev,order,dt_change,ref_change1,ref_change2") do row
        for time in times
            levels = [ms...; first_ref]
            N = 32
            snapshots(N) = [spatial_snapshot(m,N,time) for m in levels]
            old = snapshots(N)
            N *= 2
            fine = snapshots(N)
            while true
                xs = [spatial_distance(f,fine[end]) for f in fine[1:length(ms)]]
                tol = 0.05*minimum(filter(>(0),xs))
                dt = [sqrt(l2sq(a.fe,a.u-b.u)) for (a,b) in zip(old,fine)]
                @info "Spatial reference check" time N mref=last(levels) tolerance=tol temporal_change=maximum(dt)
                flush(stderr)
                if maximum(dt)>tol
                    old = fine
                    N *= 2
                    fine = snapshots(N)
                    continue
                end
                changes = [spatial_distance(fine[i],fine[i+1])
                           for i in max(length(ms)+1,length(fine)-2):length(fine)-1]
                if length(changes)==2 && maximum(changes)≤tol
                    for (i,m) in enumerate(ms)
                        order = i==1 ? "" : log(xs[i-1]/xs[i])/log(m/ms[i-1])
                        row(time,m,sqrt(2)/m,N,levels[end],xs[i],order,maximum(dt),changes...)
                    end
                    break
                end
                push!(levels,2last(levels))
                push!(old,spatial_snapshot(last(levels),N÷2,time))
                push!(fine,spatial_snapshot(last(levels),N,time))
            end
        end
    end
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

# First spatial-reference comparison at the paper's specified starting m_ref.
# Save raw differences to diagnose time contamination before increasing m_ref.
function spatial_screen(ms=(8,16,32,64),mref=128,Ns=(32,64))
    all(m->2≤m<mref && rem(mref,m)==0,ms) ||
        throw(ArgumentError("each coarse square grid must be nested in the reference grid"))
    table("spatial_screen","time,m,m_ref,N,h,coarse_fine_difference,time_change,reference_time_change") do row
        ref = discretize(square_mesh(mref))
        for time in (0.25,1.0)
            refs = [evolve(ref,graded_grid(N;T=time)).u for N in Ns]
            for m in ms
                fe = discretize(square_mesh(m))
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
        for m in (32,64)
            time_study(m,5,[32,64,128,256];method=:endpoint)
        end
    elseif study == "grading"
        for κ in (1,3,5,6)
            time_study(32,κ,[32,64,128,256];method=:endpoint)
        end
    elseif study == "coupling"
        for pair in (:TH,:SV), m in (16,32,64)
            time_study(m,5,[4,8,16,32,64];pair,method=:endpoint,name="coupling_$(pair)_$m")
        end
    elseif study == "strong"
        strong_study()
    elseif study == "spatial-screen"
        spatial_screen()
    elseif study == "space-quarter"
        spatial_study(;times=(0.25,))
    elseif study == "space-final"
        spatial_study(;times=(1.0,))
    elseif study == "space"
        spatial_study()
    elseif study == "pilot"
        time_study(4,5,[4,8,16];name="pilot")
    else
        error("unknown study $study")
    end
end

if abspath(PROGRAM_FILE) == @__FILE__
    main(ARGS)
end
