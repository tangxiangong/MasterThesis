module simulation

using Gridap
using LinearAlgebra

export solve_nsfp_euler_sav_fem

function time_nodes(T, τ, α)
    isfinite(T) && isfinite(τ) && 0 < τ ≤ T && 0.5 < α < 1 ||
        throw(ArgumentError("require 0 < τ ≤ T and 1/2 < α < 1"))
    first_step = T*(τ/T)^(1/(1-α))
    first_step > 0 || throw(ArgumentError("initial time step underflows"))
    nodes = [zero(first_step), first_step]
    while last(nodes) < T
        t = last(nodes)
        next = min(T, t + τ*(t/T)^α)
        next > t || throw(ArgumentError("time step below floating-point resolution"))
        push!(nodes, next)
    end
    nodes
end

"""
    solve_nsfp_euler_sav_fem(params)

求解 Navier-Stokes-Fokker-Planck 方程的 Euler-SAV-FEM 格式

每一步先联立求解速度、压力和 SAV，再用新速度推进浓度。

参数:
- `n`: 空间网格单元数
- `domain`: 计算域 (x0, x1, y0, y1)
- `T`: 终止时间
- `τ`: 最大时间步长
- `α`: 时间网格参数, α ∈ (1/2, 1)
- `v0`: 初始速度场
- `u0`: 初始浓度场
- `order_v`: 速度有限元阶数 (默认2, P2)
- `order_p`: 压力有限元阶数 (默认1, P1)
- `order_u`: 浓度有限元阶数 (默认1, P1)
- `verbose`: 是否输出进度信息 (默认false)
"""
function solve_nsfp_euler_sav_fem(;
    n=20,
    domain=(0.0, 1.0, 0.0, 1.0),
    T=1.0,
    τ=0.01,
    α=0.75,
    v0=(x) -> VectorValue(0.0, 0.0),
    u0=(x) -> 1.0,
    order_v=2,
    order_p=1,
    order_u=1,
    verbose=false
)

    # 创建空间网格
    t_nodes = time_nodes(T, τ, α)
    τ_steps = diff(t_nodes)
    partition = (n, n)
    model = simplexify(CartesianDiscreteModel(domain, partition))

    # 定义有限元空间
    # X_h: 速度空间 (零边界条件)
    reffeᵥ = ReferenceFE(lagrangian, VectorValue{2,Float64}, order_v)
    Xₕ = TestFESpace(model, reffeᵥ, conformity=:H1, dirichlet_tags="boundary")

    # Q_h: 压力空间 (零均值约束)
    reffeₚ = ReferenceFE(lagrangian, Float64, order_p)
    Qₕ = TestFESpace(model, reffeₚ, conformity=:H1, constraint=:zeromean)

    # V_h: 浓度空间 (零边界条件)
    reffeᵤ = ReferenceFE(lagrangian, Float64, order_u)
    Vₕ = TestFESpace(model, reffeᵤ, conformity=:H1, dirichlet_tags="boundary")

    Ω = Triangulation(model)
    degree = max(3order_v, order_v+2order_u, order_v+order_p)
    dΩ = Measure(Ω, degree)
    dx0 = Measure(Ω, max(12, degree))
    area = sum(∫(1)*dΩ)
    VP = MultiFieldFESpace([Xₕ, Qₕ])
    mixed_mass((v,p),(w,q)) = ∫(v⋅w - p*(∇⋅w) - q*(∇⋅v))*dΩ
    vₕ, _ = solve(AffineFEOperator(mixed_mass, ((w,q),)->∫(v0⋅w)*dx0, VP, VP))
    uₕ = solve(AffineFEOperator((u,φ)->∫(u*φ)*dΩ, φ->∫(u0*φ)*dx0, Vₕ, Vₕ))
    Sₕ = 1.0
    coupled = MultiFieldFESpace([Xₕ, Qₕ, ConstantFESpace(Ω)])
    skew(y,w) = ((y⋅∇(y))⋅w - (y⋅∇(w))⋅y)/2
    N = length(τ_steps)
    verbose && println("时间层数: N = $N")
    for (n,k) in enumerate(τ_steps)
        β = exp(t_nodes[n+1]/T)
        verbose && (n % 10 == 0 || n == 1) && println("  步骤 $n/$N")
        # Pressure is scaled by k. The scalar equation is integrated over Ω once.
        a((v,p,S),(w,q,r)) = ∫(v⋅w + k*(∇(v)⊙∇(w)) - p*(∇⋅w) - q*(∇⋅v)
            + k*β*(S*skew(vₕ,w) - r*skew(vₕ,v)) + (1+k/T)*S*r/area)*dΩ
        load((w,q,r)) = ∫(vₕ⋅w + Sₕ*r/area)*dΩ
        v_new, _, scalar = solve(AffineFEOperator(a, load, coupled, coupled))
        concentration(u,φ) = ∫(u*φ + k*(∇(u)⋅∇(φ) + (v_new⋅∇(u))*φ))*dΩ
        uₕ = solve(AffineFEOperator(concentration, φ->∫(uₕ*φ)*dΩ, Vₕ, Vₕ))
        vₕ = v_new
        Sₕ = only(get_free_dof_values(scalar))
    end

    return (vₕ=vₕ, uₕ=uₕ, Sₕ=Sₕ, model=model, t_nodes=t_nodes, τ_steps=τ_steps)
end

end # module simulation
