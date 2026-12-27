# julia --startup-file=no --project=. experiments.jl space [1/40|1/20] [auto|native|mother]

const SPATIAL_TIMES = (1/40,1/20)
const SPATIAL_NAME = "space_2_4_8_16"
const SPATIAL_HEADER =
    "t,m,h,N,mother_steps,q,mref,pref,Ev,order,dt_change1,dt_change2,ref_change1,ref_change2,quad_change,solve_change"

# Refine the reference in polynomial degree on the same triangulation.
function spatial_discretization(m, degree; initial_degree=24, corrections=0)
    model = square_mesh(m;pair=:TH)
    degree == 2 && return discretize(model;pair=:TH,initial_degree,corrections)
    V = TestFESpace(model,ReferenceFE(lagrangian,VectorValue{2,Float64},degree);
                    conformity=:H1,dirichlet_tags="boundary")
    P = TestFESpace(model,ReferenceFE(lagrangian,Float64,degree-1);
                    conformity=:H1,constraint=:zeromean)
    X = MultiFieldFESpace([V,P])
    Ω = Triangulation(model)
    # The convection integrand has degree at most 3p−1.
    dx = Measure(Ω,3degree-1)
    mass = assemble_matrix((u,v)->∫(u⋅v)*dx,V,V)
    stiff = assemble_matrix((u,v)->∫(∇(u)⊙∇(v))*dx,V,V)
    mixed = assemble_matrix(((u,p),(v,q))->∫(u⋅v-p*(∇⋅v)-q*(∇⋅u))*dx,X,X)
    diffusion = assemble_matrix(((u,p),(v,q))->∫(∇(u)⊙∇(v))*dx,X,X)
    dx0 = Measure(Ω,initial_degree)
    rhs = assemble_vector(((v,q),)->∫(v⋅initial_velocity)*dx0,X)
    projection = lu(mixed)
    nv = num_free_dofs(V)
    u = GradedCNSAV.solve_refined(projection,mixed,rhs,corrections)[1:nv]
    (;V,P,Ω,dx,mass,stiff,mixed,diffusion,projection,nv,u,corrections)
end

function spatial_levels(spaces, N, time; mother=N, initial_degree=24, corrections=0, solve_tol=1e-13)
    q = div(N,mother)
    @assert q*mother == N
    t = graded_grid(mother;T=time)
    snapshots = NamedTuple[]
    for (cells,degree) in spaces
        @info "Computing spatial snapshot" time cells degree N mother q initial_degree solve_tol
        flush(stderr)
        # Dispatch once per snapshot to compile each discrete space separately.
        fe = Base.invokelatest(spatial_discretization,cells,degree;initial_degree,corrections)
        result = Base.invokelatest(
            evolve,fe,t;subdivisions=q,method=:endpoint,reuse_fraction=0.2,solve_tol)
        max(result.eta_E,result.eta_C,result.Gplus) < 1e-11 ||
            error("Joint energy balance failed on mesh m=$cells, p=$degree")
        push!(snapshots,(;fe=(;V=fe.V,mass=fe.mass),result.u))
    end
    snapshots
end

function comparison_space(cells,degree)
    model = square_mesh(cells;pair=:TH)
    V = TestFESpace(model,ReferenceFE(lagrangian,VectorValue{2,Float64},degree);
                    conformity=:H1,dirichlet_tags="boundary")
    dx = Measure(Triangulation(model),2degree)
    mass = assemble_matrix((u,v)->∫(u⋅v)*dx,V,V)
    (;V,mass)
end

function velocity_in_common_space(space, snapshot)
    v = Interpolable(velocity(snapshot.fe,snapshot.u))
    get_free_dof_values(interpolate_everywhere(v,space.V))
end

function comparison_fields(space, snapshots, coarse_count, reference_pairs)
    fields = [velocity_in_common_space(space,snapshot) for snapshot in snapshots]
    trial_differences = [fields[i]-last(fields) for i in 1:coarse_count]
    reference_differences = [fields[i]-fields[i+1] for i in reference_pairs]
    vcat(trial_differences,reference_differences)
end

function comparison_change(space, old, new)
    maximum(sqrt(l2sq(space,a-b)) for (a,b) in zip(old,new))
end

function checked_spatial_rows(meshes, ref_mesh, ref_degrees, common_space, time, mother)
    spaces = [(m,2) for m in meshes]
    append!(spaces,((ref_mesh,p) for p in ref_degrees))
    coarse_count = length(meshes)
    reference_pairs = (coarse_count+1):(length(spaces)-1)
    compare(snapshots) = comparison_fields(common_space,snapshots,coarse_count,reference_pairs)
    starting_steps = 32
    batch(N;kwargs...) = spatial_levels(spaces,N,time;mother=isnothing(mother) ? N : mother,kwargs...)
    old = compare(batch(starting_steps))
    mid = compare(batch(2starting_steps))
    dt1 = comparison_change(common_space,old,mid)
    N = 4starting_steps
    while true
        fine = batch(N)
        # This space represents both fields exactly, including the finest
        # P2 trial and a reference of higher degree on a coarser mesh.
        differences = compare(fine)
        norms = [sqrt(l2sq(common_space,field)) for field in differences]
        errors = norms[1:coarse_count]
        threshold = 0.05minimum(errors)
        @assert isfinite(threshold) && threshold>0
        # Changes are measured on the reported difference fields at the
        # same observation time on both successive grids.
        dt2 = comparison_change(common_space,mid,differences)
        ref1,ref2 = norms[coarse_count+1:end]
        @info "Spatial comparison" time N errors=Tuple(errors) threshold dt1 dt2 ref1 ref2
        flush(stderr)
        if max(dt1,dt2) ≤ threshold
            max(ref1,ref2) ≤ threshold ||
                error("The polynomial reference refinements exceed the 5% tolerance")
            quadrature = batch(N;initial_degree=36)
            tighter = batch(N;corrections=1,solve_tol=1e-14)
            quad_change = spatial_error_change(
                spatial_time_change.(fine,quadrature),coarse_count,reference_pairs)
            solve_change = spatial_error_change(
                spatial_time_change.(fine,tighter),coarse_count,reference_pairs)
            max(quad_change,solve_change) ≤ threshold ||
                error("The initial quadrature or linear solve change exceeds the 5% tolerance")
            mother_steps = isnothing(mother) ? N : mother
            rows = [(
                time,m,sqrt(2)/m,N,mother_steps,div(N,mother_steps),ref_mesh,last(ref_degrees),errors[i],
                i==1 ? "" : log2(errors[i-1]/errors[i]),
                dt1,dt2,ref1,ref2,quad_change,solve_change,
            ) for (i,m) in enumerate(meshes)]
            @info "Accepted spatial comparison" time N mother_steps q=div(N,mother_steps) quad_change solve_change
            return (;rows,differences,threshold)
        end
        isnothing(mother) && N==512 && return nothing
        N < 4096 || error("The time refinements exceed the 5% tolerance")
        mid,dt1 = differences,dt2
        N *= 2
    end
end

spatial_time_label(time) = time==first(SPATIAL_TIMES) ? "1_40" : "1_20"

function write_spatial_rows(name,rows)
    table(name,SPATIAL_HEADER) do row
        for values in rows
            row(values...)
        end
    end
end

function spatial_convergence(times=SPATIAL_TIMES; method=:auto)
    method in (:auto,:native,:mother) || throw(ArgumentError("expected auto, native, or mother"))
    !isempty(times) && all(time->time in SPATIAL_TIMES,times) ||
        throw(ArgumentError("observation times must be 1/40 or 1/20"))
    meshes = (2,4,8,16)
    ref_mesh = 16
    ref_degrees = (4,5,6)
    common_space = Base.invokelatest(comparison_space,last(meshes),last(ref_degrees))
    checkpoint_dir = "spatial_checkpoints"
    mkpath(joinpath(out,checkpoint_dir))
    measurements = Tuple[]
    for time in times
        function run_and_save(label,mother)
            result = Base.invokelatest(
                checked_spatial_rows,meshes,ref_mesh,ref_degrees,common_space,time,mother)
            if !isnothing(result)
                checkpoint = joinpath(checkpoint_dir,SPATIAL_NAME*"_"*spatial_time_label(time)*"_"*label)
                write_spatial_rows(checkpoint,result.rows)
            end
            result
        end
        native = method==:mother ? nothing : run_and_save("native",nothing)
        if method==:native && isnothing(native)
            error("Native refinements through N=512 exceed the 5% temporal tolerance at t=$time")
        end
        if method==:auto && isnothing(native)
            @info "Continuing with subdivisions of the 32-step mother grid" time
        end
        subdivided = run_and_save("mother",32)
        if isnothing(native)
            append!(measurements,subdivided.rows)
        else
            cross_change = comparison_change(common_space,native.differences,subdivided.differences)
            tolerance = min(native.threshold,subdivided.threshold)
            @info "Native and mother grid cross-check" time cross_change tolerance
            cross_change ≤ tolerance ||
                error("Native and mother grid differences disagree at the 5% tolerance at t=$time")
            append!(measurements,native.rows)
        end
    end
    name = length(times)==1 ? SPATIAL_NAME*"_"*spatial_time_label(only(times)) : SPATIAL_NAME
    write_spatial_rows(name,measurements)
end

function spatial_main(args)
    usage = "Usage: experiments.jl space [1/40|1/20] [auto|native|mother]"
    length(args)≤2 || throw(ArgumentError(usage))
    labels = ("1/40","1/20")
    selection = isempty(args) ? nothing : findfirst(==(args[1]),labels)
    if isnothing(selection)
        length(args)≤1 || throw(ArgumentError(usage))
        times = SPATIAL_TIMES
        method = isempty(args) ? :auto : Symbol(only(args))
    else
        times = (SPATIAL_TIMES[selection],)
        method = length(args)==1 ? :auto : Symbol(args[2])
    end
    method in (:auto,:native,:mother) || throw(ArgumentError(usage))
    spatial_convergence(times;method)
end
