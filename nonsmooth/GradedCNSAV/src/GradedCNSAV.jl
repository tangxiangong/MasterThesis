module GradedCNSAV

using Gridap
using Gridap.Adaptivity: refine
using LinearAlgebra

export graded_grid, square_mesh, initial_velocity, discretize, evolve, velocity, pressure, l2sq,
       assemble_velocity_load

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

"""
    pressure(fe, p)

Reconstruct the mean-zero Gridap pressure field from the free multiplier
coordinates supplied to `observe_pressure`. The same map applies to their
time integrals. A wrong number of entries raises `DimensionMismatch`.
"""
function pressure(fe,p)
    length(p) == num_free_dofs(fe.P) || throw(DimensionMismatch("wrong pressure dimension"))
    FEFunction(fe.P,p)
end

l2sq(fe,u) = dot(u,fe.mass,u)

function checked_load(fe,load)
    load isa AbstractVector{<:Real} ||
        throw(ArgumentError("the velocity load must be a real vector"))
    length(load) == fe.nv ||
        throw(DimensionMismatch("expected $(fe.nv) free velocity test entries, got $(length(load))"))
    f = load isa Vector{Float64} ? load : Float64[x for x in load]
    all(isfinite,f) || throw(ArgumentError("the velocity load must be finite in Float64"))
    f
end

"""
    assemble_velocity_load(fe, field; degree=nothing)

Assemble the entries `∫ field ⋅ vᵢ` for the free velocity tests of `fe`.
`field` may be a spatial function returning a two-component Gridap `VectorValue`
or a compatible cell field. The default quadrature is `fe.dx`. Supply a
positive integer `degree` to change it. The result is a weak load vector
with no pressure rows or mass inversion. Invalid degrees and nonfinite
loads raise `ArgumentError`.
"""
function assemble_velocity_load(fe,field;degree=nothing)
    isnothing(degree) || (degree isa Integer && degree > 0) ||
        throw(ArgumentError("the load quadrature degree must be a positive integer"))
    dx = isnothing(degree) ? fe.dx : Measure(fe.Ω,degree)
    checked_load(fe,assemble_vector(v->∫(v⋅field)*dx,fe.V))
end

skew_density(y,v) = ((y⋅∇(y))⋅v - (y⋅∇(v))⋅y)/2

# Fully coupled weak stage equations on V × P × ℝ. The pressure multiplier
# absorbs the time scaling. The constant-field equation is normalized by |Ω|.
function coupled_stage(fe,space,area,y,u,s,c,ν,γ,β,fbar)
    dx = fe.dx
    old = velocity(fe,u)
    form((Q,p,S),(v,q,r)) = ∫(Q⋅v + c*ν*(∇(Q)⊙∇(v)) - p*(∇⋅v) - q*(∇⋅Q)
        + c*β*(S*skew_density(y,v)-r*skew_density(y,Q))
        + ((1+c*γ)/area)*S*r)*dx
    load((v,q,r)) = ∫(old⋅v+(s/area)*r)*dx
    op = AffineFEOperator(form,load,space,space)
    if !isnothing(fbar)
        # Consecutive fields put the free velocity tests first in V × P × ℝ.
        view(get_vector(op),1:fe.nv) .+= c .* fbar
    end
    solution = solve(op)
    Q,_,S = solution
    # The component FE function has already shifted its gauge. Keep the
    # original mixed coordinates so pressure(fe,p) applies that shift once.
    multiplier = view(get_free_dof_values(solution),fe.nv+1:size(fe.mixed,1))
    collect(get_free_dof_values(Q)),only(get_free_dof_values(S)),multiplier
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

# Return Σ, cβΣ and βΣ. In the large-factor regime solve for cβΣ
# directly so neither squaring cβ nor rounding a tiny Σ loses the update.
function stage_coefficients(s,c,γ,β,ga,gd)
    ρ = c*β
    isfinite(ρ) || throw(OverflowError("the SAV step factor exceeds floating-point range"))
    damping = 1+c*γ
    if iszero(gd)
        Σ = (s+ρ*ga)/damping
    elseif ρ > 1 && (ρ > sqrt(floatmax(Float64)) || abs(gd) > floatmax(Float64)/ρ^2 ||
                     abs(ga) > floatmax(Float64)/ρ)
        w = (s/ρ+ga)/(damping/ρ/ρ+gd)
        return w/ρ,w,w/c
    else
        Σ = (s+ρ*ga)/(damping+ρ^2*gd)
    end
    Σ,ρ*Σ,β*Σ
end

"""
    evolve(fe, t; ν=1.0, γ=1.0, subdivisions=1, method=:elimination,
           reuse_fraction=0.0, solve_tol=1e-13, average_load=nothing, observe=...,
           observe_pressure=nothing)

Advance from `fe.u` and scalar one on increasing nodes starting at zero.
The first two steps after subdivision use backward Euler. The damping
`γ` sets the scalar reference `exp(-γ*t)` independently of the stopping time.
Use `:elimination`, `:endpoint` or `:coupled`. A positive `reuse_fraction`
allows nearby Stokes factors to be reused subject to `solve_tol`.

For a forced run, `average_load(a,b)` is called once per actual interval,
including each substep. Return the time average of the force acting on
all `fe.nv` free velocity tests in their assembly order. This can be an
H⁻¹ functional. For a physical mean field use `assemble_velocity_load`.
The vector is read without mutation. A wrong length raises `DimensionMismatch`,
invalid parameters or loads raise `ArgumentError`, and an unrepresentable
exponential factor raises `OverflowError`.

If supplied, `observe_pressure(n,a,b,p)` receives physical pressure
coordinates on each actual interval (a,b] including the two Euler starts.
Use `pressure(fe,p)` for the mean-zero field. The callback receives a fresh
vector and can retain it. The comparison target is the interval mean.

`observe(n,t,u,s,Q,Σ,D)` receives the endpoint, stage and nonnegative
dissipation after each step. Return `u, s, tau, eta_E, eta_C, Gplus`.
The two defects measure the largest absolute step balance and absolute
final balance divided by initial joint energy. `Gplus` is the largest
positive energy increment divided by that same energy, including growth
due to forcing. With a load, also return signed cumulative `work`
(sum of `2k*dot(average_load(a,b),Q)`) and cumulative dissipation `sum_D`.
"""
function evolve(fe, t; ν=1.0, γ=1.0, subdivisions::Integer=1, method=:elimination,
                reuse_fraction=0.0, solve_tol=1e-13, average_load=nothing, observe=(args...)->nothing,
                observe_pressure=nothing)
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
    totalD = total_work = defect = growth = 0.0
    method in (:elimination,:endpoint,:coupled) || throw(ArgumentError("unknown solution method $method"))
    coupled = method == :coupled ? MultiFieldFESpace([fe.V,fe.P,ConstantFESpace(fe.Ω)]) : nothing
    area = method == :coupled ? sum(∫(1)*fe.dx) : 1.0
    matrix_scale = factor_scale = -1.0
    factor = fe.projection
    matrix = fe.mixed
    # Both backsolves preserve their right-hand sides. Overwrite the two
    # velocity blocks each step and keep the divergence rows identically zero.
    rhs = method == :coupled ? nothing : zeros(size(fe.mixed,1),2)
    dx = fe.dx
    for (n,k) in enumerate(ks)
        startup = n ≤ 2
        θ = startup ? 1.0 : 0.5
        c = θ*k
        β = exp(γ*(startup ? t[n+1] : (t[n]+t[n+1])/2))
        isfinite(β) || throw(OverflowError("exp(γt) exceeds floating-point range"))
        fbar = isnothing(average_load) ? nothing : checked_load(fe,average_load(t[n],t[n+1]))
        y = velocity(fe,startup ? u : u + (k/(2ks[n-1]))*(u-older))
        if method == :coupled
            Q,Σ,multiplier = coupled_stage(fe,coupled,area,y,u,s,c,ν,γ,β,fbar)
            if !isnothing(observe_pressure)
                observe_pressure(n,t[n],t[n+1],multiplier ./ c)
            end
        else
            g = assemble_vector(v->∫(skew_density(y,v))*dx,fe.V)
            scale = c*ν
            if scale != matrix_scale
                matrix = fe.mixed + scale*fe.diffusion
                matrix_scale = scale
            end
            advance = view(rhs,1:fe.nv,1)
            mul!(advance,fe.mass,u)
            # Algebraically equivalent endpoint formulation. Imposing B*Uⁿ=0
            # here prevents an undamped alternating divergence residual when the
            # true velocity decays by many orders of magnitude.
            if method == :endpoint && !startup
                advance .-= ((1-θ)*k*ν) .* (fe.stiff*u)
            end
            if !isnothing(fbar)
                # The endpoint equation advances by k. The stage advances by θk.
                advance .+= (method == :endpoint ? k : c) .* fbar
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
            stage_a = method == :endpoint && !startup ? θ .* a .+ (1-θ) .* u : a
            Σ,w,βΣ = stage_coefficients(s,c,γ,β,dot(g,stage_a),dot(g,d))
            Q = stage_a .- w .* d
            if !isnothing(observe_pressure)
                scale_p = method == :endpoint ? k : c
                rows = fe.nv+1:size(fe.mixed,1)
                p = view(ad,rows,1) ./ scale_p .- βΣ .* view(ad,rows,2)
                observe_pressure(n,t[n],t[n+1],p)
            end
            if method == :endpoint
                next_u = startup ? Q : a .- (w/θ) .* d
            end
        end
        if method != :endpoint
            next_u = startup ? Q : u + (Q-u)/θ
        end
        next_s = startup ? Σ : s + (Σ-s)/θ
        D = 2k*(ν*dot(Q,fe.stiff,Q)+γ*Σ^2)
        if startup
            D += l2sq(fe,next_u-u)+(next_s-s)^2
        end
        next_H = l2sq(fe,next_u)+next_s^2
        work = isnothing(fbar) ? 0.0 : 2k*dot(fbar,Q)
        defect = max(defect,abs(next_H-H+D-work))
        growth = max(growth,next_H-H)
        totalD += D
        total_work += work
        older,u,s,H = u,next_u,next_s,next_H
        observe(n,t[n+1],u,s,Q,Σ,D)
    end
    result = (; u,s,tau=maximum(ks),eta_E=defect/H0,eta_C=abs(H+totalD-H0-total_work)/H0,Gplus=growth/H0)
    isnothing(average_load) ? result : (; result...,work=total_work,sum_D=totalD)
end

end
