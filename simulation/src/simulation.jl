module simulation

using Gridap
using LinearAlgebra

export solve_nsfp_euler_sav_fem

"""
    solve_nsfp_euler_sav_fem(params)

求解 Navier-Stokes-Fokker-Planck 方程的 Euler-SAV-FEM 格式

SAV 方法（Scalar Auxiliary Variable）解耦策略：
1. 给定 (v_h^{n-1}, S_h^{n-1}, u_h^{n-1})
2. 求解线性系统：(v_h^n, p_h^n, u_h^n) （S_h^{n-1} 显式处理）
3. 更新 SAV 变量：S_h^n = (S_h^{n-1}/τ_n + b(v^{n-1},v^{n-1},v^n)/exp) / (1/τ_n + 1/T)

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
    partition = (n, n)
    model = CartesianDiscreteModel(domain, partition)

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

    # 试函数空间（初始化时使用非齐次边界）
    Uₕ = TrialFESpace(Xₕ, v0)
    Pₕ = TrialFESpace(Qₕ)
    u0_interp = interpolate_everywhere(u0, Vₕ)
    Φₕ = TrialFESpace(Vₕ, (x) -> 0.0)

    # 组合空间：(v, p, u)
    Y = MultiFieldFESpace([Xₕ, Qₕ, Vₕ])
    X = MultiFieldFESpace([Uₕ, Pₕ, Φₕ])

    # 定义测度
    degree = 2 * max(order_v, order_p, order_u)
    Ω = Triangulation(model)
    dΩ = Measure(Ω, degree)

    # 生成时间网格 (eq:timestep)
    # τ_1 = T(τ/T)^(1/(1-α))
    # τ_n ~ τ(t_{n-1}/T)^α, n ≥ 2
    τ₁ = T * (τ / T)^(1 / (1 - α))

    # 构建时间序列
    t_nodes = [0.0]
    τ_steps = [τ₁]
    t_current = τ₁

    min_τ = 1e-12  # 最小时间步长，避免数值问题

    while t_current < T
        t_prev = t_nodes[end]
        τₙ = τ * (t_prev / T)^α
        τₙ = min(τₙ, T - t_current)  # 确保不超过 T

        # 避免步长过小导致数值问题
        if τₙ < min_τ && (T - t_current) > min_τ
            τₙ = max(τₙ, min_τ)
        elseif τₙ < min_τ
            # 如果已经接近终点，直接到达 T
            τₙ = T - t_current
        end

        push!(τ_steps, τₙ)
        t_current += τₙ
        push!(t_nodes, t_current)
    end

    N = length(τ_steps)
    verbose && println("时间层数: N = $N")

    # 初始化
    vₕ = interpolate_everywhere(v0, Uₕ)
    uₕ = u0_interp
    Sₕ = 1.0

    # 从第一步开始边界条件变齐次
    Uₕ = TrialFESpace(Xₕ, (x) -> VectorValue(0.0, 0.0))
    Φₕ = TrialFESpace(Vₕ, (x) -> 0.0)
    X = MultiFieldFESpace([Uₕ, Pₕ, Φₕ])

    # 三线性形式（在循环外定义）
    b(u, v, w) = ∫((u ⋅ ∇(v)) ⋅ w)dΩ + 0.5 * ∫((∇ ⋅ u) * (v ⋅ w))dΩ

    # 时间迭代
    for n in 1:N
        tₙ = t_nodes[n+1]
        τₙ = τ_steps[n]

        tₙ >= T && break

        verbose && (n % 10 == 0 || n == 1) && println("  步骤 $n/$N")

        exp_factor = exp(-tₙ / T)

        # 双线性形式（SAV 方法：用 S_h^{n-1} 显式处理）
        a((v, p, u), (w, q, φ)) =
            ∫((1 / τₙ) * (v ⋅ w))dΩ +
            ∫(∇(v) ⊙ ∇(w))dΩ -
            ∫(p * (∇ ⋅ w))dΩ -
            ∫(q * (∇ ⋅ v))dΩ +
            ∫((1 / τₙ) * u * φ)dΩ +
            ∫(∇(u) ⊙ ∇(φ))dΩ +
            ∫((v ⋅ ∇(u)) * φ)dΩ

        # 线性形式（包含 SAV 项）
        l((w, q, φ)) =
            ∫((1 / τₙ) * (vₕ ⋅ w))dΩ -
            (Sₕ / exp_factor) * b(vₕ, vₕ, w) +
            ∫(0.0 * q)dΩ +
            ∫((1 / τₙ) * uₕ * φ)dΩ

        # 求解线性系统
        op = AffineFEOperator(a, l, X, Y)
        vₕⁿ, pₕⁿ, uₕⁿ = solve(op)

        # 更新 SAV 变量
        b_term = sum(b(vₕ, vₕ, vₕⁿ))
        Sₕⁿ = (Sₕ / τₙ + b_term / exp_factor) / (1 / τₙ + 1 / T)

        # 更新到下一步
        vₕ = vₕⁿ
        Sₕ = Sₕⁿ
        uₕ = uₕⁿ
    end

    return (vₕ=vₕ, uₕ=uₕ, Sₕ=Sₕ, model=model, t_nodes=t_nodes, τ_steps=τ_steps)
end

end # module simulation
