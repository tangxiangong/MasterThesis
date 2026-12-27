# From this package directory, run:
# julia --threads=2 --project=. sv_fast.jl check
# julia --threads=2 --project=. sv_fast.jl check 64
# julia --threads=2 --project=. sv_fast.jl coupling 64
# julia --threads=2 --project=. sv_fast.jl time 32 5 1 3 4 6
# Set CNSAV_RESULTS to a separate directory to reproduce existing tables.
include("experiments.jl")
using SparseArrays
using Gridap.FESpaces: get_cell_dof_ids
using Gridap.Geometry: get_cell_coordinates
using Gridap.ReferenceFEs: LagrangianRefFE, Quadrature, get_coordinates, get_weights,
    get_dof_basis, get_nodes, get_dof_to_node, get_dof_to_comp

# The curl maps the clamped Hsieh–Clough–Tocher cubic space bijectively to
# the Scott–Vogelius kernel on this simply connected Alfeld mesh.
const MACRO_VERTEX = ([0.0,0.0],[1.0,0.0],[0.0,1.0])
const MACRO_EDGE = ((1,2),(2,3),(3,1))
normal(t) = [-t[2],t[1]]
cubic_values(x,y) = [1,x,y,x*x,x*y,y*y,x^3,x*x*y,x*y*y,y^3]
cubic_gradient(x,y) = [0 1 0 2x y 0 3x*x 2x*y y*y 0;
                      0 0 1 0 x 2y 0 x*x 2x*y 3y*y]

function cubic_coefficients()
    # One cubic on each of the three subtriangles. Matching the quadratic
    # gradients at three points and one value matches the entire edge trace.
    A = zeros(33,30)
    block(i) = 10(i-1)+1:10i
    center = [1/3,1/3]
    row = 0
    for i in 1:3
        j = mod1(i+1,3)
        v = MACRO_VERTEX[MACRO_EDGE[i][2]]
        row += 1
        A[row,block(i)] = cubic_values(v...)
        A[row,block(j)] = -A[row,block(i)]
        for point in (v,(v+center)/2,center)
            rows = row+1:row+2
            A[rows,block(i)] = cubic_gradient(point...)
            A[rows,block(j)] = -A[rows,block(i)]
            row += 2
        end
    end
    for (i,v) in enumerate(MACRO_VERTEX)
        A[21+3i-2,block(i)] = cubic_values(v...)
        A[21+3i-1:21+3i,block(i)] = cubic_gradient(v...)
    end
    for (i,(a,b)) in enumerate(MACRO_EDGE)
        v,w = MACRO_VERTEX[a],MACRO_VERTEX[b]
        A[30+i,block(i)] = vec(normal(w-v)'*cubic_gradient(((v+w)/2)...))
    end
    rhs = vcat(zeros(21,12),Matrix{Float64}(I,12,12))
    coefficients = qr(A) \ rhs
    norm(A*coefficients-rhs,Inf) < 1e-11 || error("Invalid HCT interpolation")
    coefficients
end

function cell_geometry(coords,m)
    leaf = [round.(Int,3m .* [x[1],x[2]]) for x in coords]
    isvertex(x) = all(n->n%3==0,x)
    outer = filter(isvertex,leaf)
    center = only(filter(!isvertex,leaf))
    length(outer)==2 || error("Expected a three-way Alfeld split")
    vertices = sort!([outer[1],outer[2],3center-outer[1]-outer[2]])
    edge = only(i for (i,(a,b)) in enumerate(MACRO_EDGE)
                if vertices[a] in outer && vertices[b] in outer)
    J = hcat(vertices[2]-vertices[1],vertices[3]-vertices[1])/3
    K = hcat(leaf[2]-leaf[1],leaf[3]-leaf[1])/3
    ξ = J\((leaf[1]-vertices[1])/3)
    (;vertices,edge,J,K,ξ)
end

function dof_transform(J)
    # The vertex values are m times the physical stream function. The other
    # global degrees of freedom are physical derivatives. Along a macro edge
    # the endpoint values and tangent derivatives determine its Hermite cubic.
    T = Matrix{Float64}(I,12,12)
    for i in 1:3
        T[3i-1:3i,3i-1:3i] = J'
    end
    for (i,(a,b)) in enumerate(MACRO_EDGE)
        t = MACRO_VERTEX[b]-MACRO_VERTEX[a]
        n = normal(t)
        edge = J*t
        # Macro vertices are in lexicographic order, which orients shared edges.
        q = J \ (a<b ? normal(edge) : -normal(edge))
        tangent = dot(q,t)/dot(t,t)
        transversal = dot(q,n)/dot(n,n)
        T[9+i,:] .= 0
        T[9+i,3a-2] = 1.5tangent/transversal
        T[9+i,3b-2] = -1.5tangent/transversal
        T[9+i,3a-1:3a] = (tangent/4/transversal)*edge
        T[9+i,3b-1:3b] = (tangent/4/transversal)*edge
        T[9+i,9+i] = inv(transversal)
    end
    T
end

function reduced_dofs!(indices,vertices,m)
    on_side(a,axis,value) = a[axis]==value
    on_boundary(v) = any(axis->v[axis] in (0,3m),1:2)
    edge_boundary(a,b) = any(on_side(a,axis,v) && on_side(b,axis,v) for axis in 1:2 for v in (0,3m))
    id(key) = get!(() -> length(indices)+1, indices,key)
    dofs = Int[]
    for v in vertices, c in 1:3
        push!(dofs,on_boundary(v) ? 0 : id((Tuple(v),c)))
    end
    for (a,b) in MACRO_EDGE
        v,w = vertices[min(a,b)],vertices[max(a,b)]
        push!(dofs,edge_boundary(v,w) ? 0 : id((Tuple(v),Tuple(w))))
    end
    dofs
end

function velocity_map(V,Ω,m,basis,coefficients)
    nv = num_free_dofs(V)
    rows,cols,values = Int[],Int[],Float64[]
    done = falses(nv)
    indices = Dict{Tuple,Int}()
    nodes = get_nodes(basis)
    dof_nodes,dof_comps = get_dof_to_node(basis),get_dof_to_comp(basis)
    coords = get_cell_coordinates(Ω)
    ids = get_cell_dof_ids(V)
    transforms = Dict{Tuple,Matrix{Float64}}()
    for (cell,dofs) in zip(coords,ids)
        g = cell_geometry(cell,m)
        rdofs = reduced_dofs!(indices,g.vertices,m)
        key = (Tuple(g.J),Tuple(g.K),Tuple(g.ξ),g.edge)
        local_map = get!(transforms,key) do
            T = dof_transform(g.J)
            P = coefficients[10(g.edge-1)+1:10g.edge,:]*T
            H = g.J\g.K
            C = [0.0 1.0;-1.0 0.0]/g.J'
            maps = [C*cubic_gradient((g.ξ+H*[x[1],x[2]])...)*P for x in nodes]
            reduce(vcat,[maps[dof_nodes[i]][dof_comps[i]:dof_comps[i],:] for i in eachindex(dof_nodes)])
        end
        for (i,row) in enumerate(dofs)
            row>0 && !done[row] || continue
            done[row] = true
            for (j,col) in enumerate(rdofs)
                val = local_map[i,j]
                col>0 && abs(val)>1e-13 || continue
                push!(rows,row)
                push!(cols,col)
                push!(values,val)
            end
        end
    end
    all(done) || error("Missing velocity degree of freedom")
    size_expected = 3(m-1)^2 + (m^2+2m*(m-1))
    length(indices)==size_expected || error("Unexpected dimension of the solenoidal space")
    sparse(rows,cols,values,nv,length(indices))
end

quadratic_values(x,y) = [1,x,y,x*x,x*y,y*y]
quadratic_gradient(x,y) = [0 1 0 2x y 0;0 0 1 0 x 2y]

function convection_data(V,Ω,m,basis,degree)
    q = Quadrature(TRI,degree)
    coords,weights = get_coordinates(q),get_weights(q)
    nodes = get_nodes(basis)
    P = reduce(vcat,[quadratic_values(x...)' for x in nodes])\Matrix{Float64}(I,6,6)
    Vq = reduce(hcat,[vec(quadratic_values(x...)'*P) for x in coords])
    derivatives = [quadratic_gradient(x...)*P for x in coords]
    to_dof = get_dof_to_node(basis)
    to_comp = get_dof_to_comp(basis)
    perm = [only(i for i in eachindex(to_dof) if to_dof[i]==node && to_comp[i]==c)
            for node in 1:6, c in 1:2]
    cells = num_cells(Ω)
    ids = Matrix{Int}(undef,12,cells)
    types = Vector{Int}(undef,cells)
    shapes = Dict{NTuple{4,Float64},Int}()
    kernels = NamedTuple{(:Dx,:Dy,:w),Tuple{Matrix{Float64},Matrix{Float64},Vector{Float64}}}[]
    pad = num_free_dofs(V)+1
    for (i,(cell,dofs)) in enumerate(zip(get_cell_coordinates(Ω),get_cell_dof_ids(V)))
        ds = cell_geometry(cell,m).K
        types[i] = get!(shapes,Tuple(ds)) do
            grad = [m*(ds'\d) for d in derivatives]
            Dx = reduce(hcat,[vec(d[1,:]) for d in grad])
            Dy = reduce(hcat,[vec(d[2,:]) for d in grad])
            push!(kernels,(;Dx,Dy,w=(abs(det(ds))/m^2).*weights))
            length(kernels)
        end
        for j in 1:12
            id = dofs[perm[j]]
            ids[j,i] = id>0 ? id : pad
        end
    end
    (;Vq,ids,types,kernels,pad)
end

function convection_chunk!(load,data,y,first,last)
    ids,Vq = data.ids,data.Vq
    @inbounds for cell in first:last
        D = data.kernels[data.types[cell]]
        for k in eachindex(D.w)
            u = v = ux = uy = vx = vy = 0.0
            @simd for j in 1:6
                a,b = y[ids[j,cell]],y[ids[j+6,cell]]
                w,wx,wy = Vq[j,k],D.Dx[j,k],D.Dy[j,k]
                u += a*w
                v += b*w
                ux += a*wx
                uy += a*wy
                vx += b*wx
                vy += b*wy
            end
            f1 = (u*ux+v*uy)*D.w[k]/2
            f2 = (u*vx+v*vy)*D.w[k]/2
            for j in 1:6
                adv = (u*D.Dx[j,k]+v*D.Dy[j,k])*D.w[k]/2
                load[ids[j,cell]] += Vq[j,k]*f1-adv*u
                load[ids[j+6,cell]] += Vq[j,k]*f2-adv*v
            end
        end
    end
end

function convection!(loads,data,y)
    ncell = length(data.types)
    nt = length(loads)
    Threads.@threads for j in 1:nt
        fill!(loads[j],0)
        convection_chunk!(loads[j],data,y,(j-1)*ncell÷nt+1,j*ncell÷nt)
    end
    for j in 2:nt
        loads[1] .+= loads[j]
    end
    view(loads[1],1:data.pad-1)
end

function convection(data,u)
    loads = [zeros(data.pad) for _ in 1:min(2,Threads.nthreads())]
    collect(convection!(loads,data,[u;0.0]))
end

function fast_sv(m;initial_degree=12,quadrature_degree=6)
    initial_degree isa Integer && initial_degree > 0 || throw(ArgumentError("invalid initial quadrature degree"))
    quadrature_degree isa Integer && quadrature_degree ≥ 6 || throw(ArgumentError("require quadrature degree ≥ 6"))
    model = square_mesh(m;pair=:SV)
    reffe = LagrangianRefFE(VectorValue{2,Float64},TRI,2)
    V = TestFESpace(model,reffe;conformity=:H1,dirichlet_tags="boundary")
    Ω = Triangulation(model)
    dx = Measure(Ω,quadrature_degree)
    dx0 = Measure(Ω,initial_degree)
    M = assemble_matrix((u,v)->∫(u⋅v)*dx,V,V)
    A = assemble_matrix((u,v)->∫(∇(u)⊙∇(v))*dx,V,V)
    load = assemble_vector(v->∫(v⋅initial_velocity)*dx0,V)
    basis = get_dof_basis(reffe)
    Z = velocity_map(V,Ω,m,basis,cubic_coefficients())
    data = convection_data(V,Ω,m,basis,quadrature_degree)
    mass = sparse(Symmetric(Z'*(M*Z)))
    stiff = sparse(Symmetric(Z'*(A*Z)))
    u = cholesky(Symmetric(mass))\(Z'*load)
    (;Z,data,mass,stiff,u,V,Ω,dx,M)
end

function fast_series(fe,t,q)
    ks = repeat(diff(t)./q;inner=q)
    ts = [first(t); [j==q ? t[i+1] : t[i]+(t[i+1]-t[i])*(j/q)
                    for i in 1:length(t)-1 for j in 1:q]]
    all(>(0),diff(ts)) || error("Reference time steps below floating-point resolution")
    u = copy(fe.u)
    older = u
    us = [u]
    ss = [1.0]
    s = 1.0
    scalar = 0.0
    H0 = l2sq(fe,u)+1
    H = H0
    totalD = defect = growth = 0.0
    scale = -1.0
    factor = cholesky(Symmetric(fe.mass+fe.stiff))
    padded_y = zeros(fe.data.pad)
    y_full = view(padded_y,1:fe.data.pad-1)
    loads = [zeros(fe.data.pad) for _ in 1:min(2,Threads.nthreads())]
    g = similar(u)
    for (n,k) in enumerate(ks)
        startup = n ≤ 2
        θ = startup ? 1.0 : 0.5
        c = θ*k
        β = exp(startup ? ts[n+1] : (ts[n]+ts[n+1])/2)
        y = startup ? u : u + (k/(2ks[n-1]))*(u-older)
        mul!(y_full,fe.Z,y)
        mul!(g,transpose(fe.Z),convection!(loads,fe.data,padded_y))
        if c != scale
            cholesky!(factor,Symmetric(fe.mass+c*fe.stiff))
            scale = c
        end
        advance = fe.mass*u
        startup || (advance .-= c*(fe.stiff*u))
        a = factor\advance
        d = factor\g
        stage_a = θ*a+(1-θ)*u
        Σ = (s+c*β*dot(g,stage_a))/(1+c+(c*β)^2*dot(g,d))
        next_u = a-(k*β*Σ)*d
        next_s = s+(Σ-s)/θ
        if q==1
            Q = stage_a - (c*β*Σ)*d
            D = 2k*(dot(Q,fe.stiff,Q)+Σ^2)
            startup && (D += l2sq(fe,next_u-u)+(next_s-s)^2)
            next_H = l2sq(fe,next_u)+next_s^2
            defect = max(defect,abs(next_H-H+D))
            growth = max(growth,next_H-H)
            totalD += D
            H = next_H
        end
        older,u,s = u,next_u,next_s
        if n%q==0
            push!(us,u)
            push!(ss,s)
            scalar = max(scalar,abs(s-exp(-ts[n+1])))
        end
    end
    r = (;u,s,tau=maximum(ks),eta_E=q==1 ? defect/H0 : missing,
         eta_C=q==1 ? abs(H+totalD-H0)/H0 : missing,Gplus=q==1 ? growth/H0 : missing)
    (;us,ss,scalar,r)
end

function check_fast_sv(m=4;cases=((1,9,1),(4,10,4),(5,8,8),(6,16,2)))
    fast = fast_sv(m)
    base = discretize(square_mesh(m;pair=:SV);pair=:SV)
    B = base.mixed[base.nv+1:end,1:base.nv]
    @assert size(fast.Z,2) == base.nv-size(B,1)
    @assert norm(B*fast.Z,Inf) < 1e-12
    @assert sqrt(l2sq(base,fast.Z*fast.u-base.u)) < 1e-12
    y = fast.Z*fast.u
    field = velocity(base,y)
    load = assemble_vector(v->∫(GradedCNSAV.skew_density(field,v))*base.dx,base.V)
    @assert norm(convection(fast.data,y)-load,Inf) ≤ 1e-10*norm(load,Inf)
    for (κ,N,q) in cases
        t = graded_grid(N,κ)
        f = fast_series(fast,t,q)
        b = series(base,t,q;method=:endpoint)
        @assert length(f.us) == length(b.us) == length(f.ss) == length(b.ss) == N+1
        max_vel = maximum(sqrt(l2sq(base,fast.Z*x-y)) for (x,y) in zip(f.us,b.us))
        max_scalar = maximum(abs.(f.ss-b.ss))
        @assert max_vel < 1e-12 && max_scalar < 1e-12
        q==1 && @assert max(f.r.eta_E,f.r.eta_C,f.r.Gplus) < 1e-11
        @info "Reduced and mixed solutions agree" m κ N q max_vel max_scalar
    end
end

function fast_time_study(fe,m,κ,Ns;name="time_SV_$(m)_$(κ)",max_q=1024)
    isfile(joinpath(out,name*".csv")) && error("Result already exists for $name")
    reference_study((grid,q)->fast_series(fe,grid,q),fe,:SV,m,κ,Ns,name,max_q)
end

if abspath(PROGRAM_FILE) == @__FILE__
    @info "SV experiment environment" gridap=Base.pkgversion(Gridap) threads=Threads.nthreads() blas=BLAS.get_num_threads()
    if ARGS == ["check"]
        check_fast_sv()
    elseif length(ARGS)==2 && ARGS[1]=="check"
        check_fast_sv(parse(Int,ARGS[2]);cases=((5,4,8),))
    elseif !isempty(ARGS) && ARGS[1] == "coupling"
        m = length(ARGS)==2 ? parse(Int,ARGS[2]) : 64
        fast_time_study(fast_sv(m),m,5,COUPLING_STEPS;name="coupling_SV_$m")
    elseif length(ARGS) ≥ 3 && ARGS[1] == "time"
        m = parse(Int,ARGS[2])
        fe = fast_sv(m)
        for κ in parse.(Int,ARGS[3:end])
            fast_time_study(fe,m,κ,TEMPORAL_STEPS)
        end
    else
        error("Expected check [m], coupling [m], or time m κ [κ ...]")
    end
end
