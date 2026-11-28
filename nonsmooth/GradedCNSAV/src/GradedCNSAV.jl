module GradedCNSAV

using Gridap
using Gridap.Adaptivity: refine
using LinearAlgebra

export graded_grid, square_mesh, initial_velocity, discretize, evolve, velocity, l2sq

function graded_grid(N::Integer, κ::Real=5; T=1.0)
    N ≥ 2 && isfinite(κ) && κ ≥ 1 && isfinite(T) && T > 0 || throw(ArgumentError("require N ≥ 2, κ ≥ 1, T > 0"))
    δ = T / (1 + (1 + (N-2)/κ)^κ)
    t = [0.0; δ; [δ*(1+(1+(n-2)/κ)^κ) for n in 2:N]]
    t[end] = T
    all(>(0),diff(t)) || throw(ArgumentError("grid is not representable at this precision"))
    t
end

function square_mesh(m::Integer; pair=:TH)
    m ≥ 2 || throw(ArgumentError("m must be at least 2"))
    model = simplexify(CartesianDiscreteModel((0,1,0,1), (m,m); map=x->Point(1-x[2],x[1])))
    pair == :TH && return model
    pair == :SV || throw(ArgumentError("unknown element pair $pair"))
    refine(model; refinement_method="barycentric")
end

function initial_velocity(x)
    f(t) = (t*(1-t))^(7/4)
    df(t) = (7/4)*(t*(1-t))^(3/4)*(1-2t)
    VectorValue(f(x[1])*df(x[2]), -df(x[1])*f(x[2]))
end

function solve_refined(factor,matrix,rhs,corrections)
    x = factor \ rhs
    for _ in 1:corrections
        x += factor \ (rhs - matrix*x)
    end
    x
end

"""Assemble on a 2D triangular model with homogeneous velocity data.
For SV supply an Alfeld-refined model. The mixed mass solve projects u0 onto V_h
with its own quadrature degree. Degree six integrates the discrete forms exactly
on affine triangles."""
function discretize(model, u0=initial_velocity; pair=:TH, boundary="boundary",
                    initial_degree=12, quadrature_degree=6, corrections=0)
    initial_degree isa Integer && initial_degree > 0 || throw(ArgumentError("invalid initial quadrature degree"))
    quadrature_degree isa Integer && quadrature_degree ≥ 6 || throw(ArgumentError("require quadrature degree ≥ 6"))
    corrections isa Integer && corrections ≥ 0 || throw(ArgumentError("invalid refinement count"))
    pair in (:TH,:SV) || throw(ArgumentError("unknown element pair $pair"))
    V = TestFESpace(model, ReferenceFE(lagrangian,VectorValue{2,Float64},2);
                    conformity=:H1, dirichlet_tags=boundary)
    P = TestFESpace(model, ReferenceFE(lagrangian,Float64,1);
                    conformity=pair == :TH ? :H1 : :L2, constraint=:zeromean)
    X = MultiFieldFESpace([V,P])
    Ω = Triangulation(model)
    dx = Measure(Ω,quadrature_degree)
    mass = assemble_matrix((u,v)->∫(u⋅v)*dx,V,V)
    stiff = assemble_matrix((u,v)->∫(∇(u)⊙∇(v))*dx,V,V)
    mixed = assemble_matrix(((u,p),(v,q))->∫(u⋅v - p*(∇⋅v) - q*(∇⋅u))*dx,X,X)
    diffusion = assemble_matrix(((u,p),(v,q))->∫(∇(u)⊙∇(v))*dx,X,X)
    dx0 = Measure(Ω,initial_degree)
    rhs = assemble_vector(((v,q),)->∫(v⋅u0)*dx0,X)
    projection = lu(mixed)
    nv = num_free_dofs(V)
    u = solve_refined(projection,mixed,rhs,corrections)[1:nv]
    (; V, P, Ω, dx, mass, stiff, mixed, diffusion, projection, nv, u, corrections)
end

velocity(fe,u) = FEFunction(fe.V,u)
l2sq(fe,u) = dot(u,fe.mass,u)

skew_density(y,v) = ((y⋅∇(y))⋅v - (y⋅∇(v))⋅y)/2

# Fully coupled weak stage equations on V × P × ℝ. The pressure multiplier
# absorbs the time scaling. The constant-field equation is normalized by |Ω|.
function coupled_stage(fe,space,area,y,u,s,c,ν,γ,β)
    dx = fe.dx
    old = velocity(fe,u)
    form((Q,p,S),(v,q,r)) = ∫(Q⋅v + c*ν*(∇(Q)⊙∇(v)) - p*(∇⋅v) - q*(∇⋅Q)
        + c*β*(S*skew_density(y,v)-r*skew_density(y,Q))
        + ((1+c*γ)/area)*S*r)*dx
    load((v,q,r)) = ∫(old⋅v+(s/area)*r)*dx
    op = AffineFEOperator(form,load,space,space)
    Q,_,S = solve(op)
    collect(get_free_dof_values(Q)),only(get_free_dof_values(S))
end

# A nearby shifted Stokes LU is a preconditioner only. Both right-hand
# sides must satisfy the current weak matrix, including its pressure rows.
function reuse_stokes(factor,matrix,rhs,tol)
    x = factor \ rhs
    scales = [norm(col,Inf) for col in eachcol(rhs)]
    for _ in 1:12
        residual = rhs-matrix*x
        if all(j->norm(view(residual,:,j),Inf) ≤ tol*scales[j],axes(rhs,2))
            return x
        end
        x += factor \ residual
    end
    nothing
end

"""Advance on supplied nodes. observe(n,t,u,s,Q,Σ,D) receives velocity
coefficients, stage values and step dissipation after each accepted step."""
function evolve(fe, t; ν=1.0, γ=1.0, subdivisions::Integer=1, method=:elimination, reuse_fraction=0.0, solve_tol=1e-13, observe=(args...)->nothing)
    ks = diff(t)
    length(ks) ≥ 2 && first(t) == 0 && all(k->isfinite(k) && k>0,ks) ||
        throw(ArgumentError("need two or more positive steps from zero"))
    subdivisions ≥ 1 || throw(ArgumentError("subdivisions must be positive"))
    if subdivisions > 1
        # Identical mathematical substeps use identical matrix coefficients.
        # Preserve the parent's right endpoint exactly for nodal comparisons.
        ks = repeat(ks ./ subdivisions; inner=subdivisions)
        t = [first(t); [j==subdivisions ? t[i+1] : t[i]+(t[i+1]-t[i])*(j/subdivisions)
            for i in 1:length(t)-1 for j in 1:subdivisions]]
        all(>(0),diff(t)) || throw(ArgumentError("substeps below floating-point time resolution"))
    end
    isfinite(ν) && ν > 0 && isfinite(γ) && γ > 0 || throw(ArgumentError("require positive viscosity and damping"))
    0 ≤ reuse_fraction < 1 || throw(ArgumentError("reuse_fraction must be in [0,1)"))
    0 < solve_tol < 1 || throw(ArgumentError("solve_tol must be in (0,1)"))
    u = copy(fe.u)
    older = u
    s = 1.0
    H0 = l2sq(fe,u)+s^2
    H = H0
    totalD = defect = growth = 0.0
    method in (:elimination,:endpoint,:coupled) || throw(ArgumentError("unknown solution method $method"))
    coupled = method == :coupled ? MultiFieldFESpace([fe.V,fe.P,ConstantFESpace(fe.Ω)]) : nothing
    area = method == :coupled ? sum(∫(1)*fe.dx) : 1.0
    matrix_scale = factor_scale = -1.0
    factor = fe.projection
    matrix = fe.mixed
    dx = fe.dx
    for (n,k) in enumerate(ks)
        startup = n ≤ 2
        θ = startup ? 1.0 : 0.5
        c = θ*k
        β = exp(γ*(startup ? t[n+1] : (t[n]+t[n+1])/2))
        isfinite(β) || throw(OverflowError("exp(γt) exceeds floating-point range"))
        y = velocity(fe,startup ? u : u + (k/(2ks[n-1]))*(u-older))
        if method == :coupled
            Q,Σ = coupled_stage(fe,coupled,area,y,u,s,c,ν,γ,β)
        else
            g = assemble_vector(v->∫(skew_density(y,v))*dx,fe.V)
            scale = c*ν
            if scale != matrix_scale
                matrix = fe.mixed + scale*fe.diffusion
                matrix_scale = scale
            end
            rhs = zeros(size(fe.mixed,1),2)
            rhs[1:fe.nv,1] = fe.mass*u
            # Algebraically equivalent endpoint formulation. Imposing B*Uⁿ=0
            # here prevents an undamped alternating divergence residual when the
            # true velocity decays by many orders of magnitude.
            if method == :endpoint && !startup
                rhs[1:fe.nv,1] -= ((1-θ)*k*ν)*(fe.stiff*u)
            end
            rhs[1:fe.nv,2] = g
            ad = nothing
            if factor_scale == scale
                ad = solve_refined(factor,matrix,rhs,fe.corrections)
            elseif factor_scale > 0 && abs(scale-factor_scale) ≤ reuse_fraction*factor_scale
                ad = reuse_stokes(factor,matrix,rhs,solve_tol)
            end
            if isnothing(ad)
                factor = lu(matrix)
                factor_scale = scale
                ad = solve_refined(factor,matrix,rhs,fe.corrections)
            end
            a, d = view(ad,1:fe.nv,1), view(ad,1:fe.nv,2)
            stage_a = method == :endpoint ? θ*a+(1-θ)*u : a
            Σ = (s+c*β*dot(g,stage_a))/(1+c*γ+(c*β)^2*dot(g,d))
            Q = stage_a - (c*β*Σ)*d
            if method == :endpoint
                next_u = a-(k*β*Σ)*d
            end
        end
        if method != :endpoint
            next_u = u + (Q-u)/θ
        end
        next_s = s + (Σ-s)/θ
        D = 2k*(ν*dot(Q,fe.stiff,Q)+γ*Σ^2)
        if startup
            D += l2sq(fe,next_u-u)+(next_s-s)^2
        end
        next_H = l2sq(fe,next_u)+next_s^2
        defect = max(defect,abs(next_H-H+D))
        growth = max(growth,next_H-H)
        totalD += D
        older,u,s,H = u,next_u,next_s,next_H
        observe(n,t[n+1],u,s,Q,Σ,D)
    end
    (; u,s,tau=maximum(ks),eta_E=defect/H0,eta_C=abs(H+totalD-H0)/H0,Gplus=growth/H0)
end

end
