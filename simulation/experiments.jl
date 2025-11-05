"""
数值实验 - 复现论文第6章的所有实验

实验设置:
- Ω = (0,1) × (0,1)
- T = 10
- P2-P1 Taylor-Hood 有限元
- 时间步长: τ_n = (t_{n-1}/T)^α * τ, n ≥ 2
"""

using Pkg
Pkg.activate(@__DIR__)

using simulation
using Gridap
using Printf
using Dates

# ============================================================
# 实验 1: 验证时间剖分的计算复杂度
# ============================================================
function experiment1_time_partition_complexity()
    println("="^70)
    println("实验 1: 时间剖分复杂度验证")
    println("="^70)

    T_values = [0.1, 0.5, 1.0, 5.0, 10.0, 50.0, 100.0]
    α_values = [0.6, 0.7, 0.9]
    τ_values = [1 / 64, 1 / 128, 1 / 256]

    println("\n生成表格数据...")

    for α in α_values
        println("\nα = $α:")
        println("τ\\T\t\t", join([@sprintf("%.1f", T) for T in T_values], "\t"))

        for τ in τ_values
            row_data = Int[]
            for T in T_values
                # 计算时间剖分数
                τ₁ = T * (τ / T)^(1 / (1 - α))
                t_nodes = [0.0]
                t_current = τ₁

                while t_current < T
                    t_prev = t_nodes[end]
                    τₙ = τ * (t_prev / T)^α
                    τₙ = min(τₙ, T - t_current)
                    t_current += τₙ
                    push!(t_nodes, t_current)
                end

                N = length(t_nodes) - 1
                push!(row_data, N)
            end

            println("1/$(Int(1/τ))\t\t", join(row_data, "\t"))
        end

        # 计算 Nτ/T 的最大值
        max_ratio = 0.0
        for τ in τ_values
            for T in T_values
                τ₁ = T * (τ / T)^(1 / (1 - α))
                t_nodes = [0.0]
                t_current = τ₁

                while t_current < T
                    t_prev = t_nodes[end]
                    τₙ = τ * (t_prev / T)^α
                    τₙ = min(τₙ, T - t_current)
                    t_current += τₙ
                    push!(t_nodes, t_current)
                end

                N = length(t_nodes) - 1
                ratio = N * τ / T
                max_ratio = max(max_ratio, ratio)
            end
        end
        println("最大 Nτ/T = ", @sprintf("%.2f", max_ratio))
    end
end

# ============================================================
# 实验 2: Example 1 - H^{2-ε} 初值
# ============================================================
function experiment2_example1()
    println("\n" * "="^70)
    println("实验 2: Example 1 - w = sin^{5/2}(πx)sin^{5/2}(πy)")
    println("v^0 ∈ H^{2-ε} ∩ H_0^1")
    println("="^70)

    # 初值
    function v0(x)
        w(x, y) = sin(π * x)^(5 / 2) * sin(π * y)^(5 / 2)
        wx = 5 / 2 * π * cos(π * x[1]) * sin(π * x[1])^(3 / 2) * sin(π * x[2])^(5 / 2)
        wy = 5 / 2 * π * sin(π * x[1])^(5 / 2) * cos(π * x[2]) * sin(π * x[2])^(3 / 2)
        return VectorValue(wy, -wx)
    end

    u0(x) = 0.0

    # 参考解: h=1/256, τ=1/10240
    println("\n计算参考解 (h=1/256, τ=1/10240)...")
    result_ref = solve_nsfp_euler_sav_fem(
        n=256, domain=(0.0, 1.0, 0.0, 1.0), T=10.0,
        τ=1 / 10240, α=0.8, v0=v0, u0=u0,
        order_v=2, order_p=1, order_u=1
    )
    vₕ_ref = result_ref.vₕ

    # 时间误差 (固定 h=1/128)
    println("\n时间收敛性测试 (h=1/128):")
    println("τ\t\t误差\t\t\t收敛阶")

    τ_list = [1 / 128, 1 / 256, 1 / 512, 1 / 1024]
    errors_t = Float64[]

    for τ in τ_list
        result = solve_nsfp_euler_sav_fem(
            n=128, domain=(0.0, 1.0, 0.0, 1.0), T=10.0,
            τ=τ, α=0.8, v0=v0, u0=u0,
            order_v=2, order_p=1, order_u=1
        )

        # 计算 L2 误差
        Ω = Triangulation(result.model)
        dΩ = Measure(Ω, 4)
        error = sqrt(sum(∫((result.vₕ - vₕ_ref) ⋅ (result.vₕ - vₕ_ref))dΩ))
        push!(errors_t, error)

        if length(errors_t) == 1
            @printf("1/%d\t\t%.4E\t\t-\n", Int(1 / τ), error)
        else
            order = log2(errors_t[end-1] / error)
            @printf("1/%d\t\t%.4E\t\t%.4f\n", Int(1 / τ), error, order)
        end
    end

    # 空间误差 (固定 τ=1/5120)
    println("\n空间收敛性测试 (τ=1/5120):")
    println("h\t\t误差\t\t\t收敛阶")

    h_list = [1 / 16, 1 / 32, 1 / 64, 1 / 128]
    errors_h = Float64[]

    for h in h_list
        n = Int(1 / h)
        result = solve_nsfp_euler_sav_fem(
            n=n, domain=(0.0, 1.0, 0.0, 1.0), T=10.0,
            τ=1 / 5120, α=0.8, v0=v0, u0=u0,
            order_v=2, order_p=1, order_u=1
        )

        Ω = Triangulation(result.model)
        dΩ = Measure(Ω, 4)
        error = sqrt(sum(∫((result.vₕ - vₕ_ref) ⋅ (result.vₕ - vₕ_ref))dΩ))
        push!(errors_h, error)

        if length(errors_h) == 1
            @printf("1/%d\t\t%.4E\t\t-\n", Int(1 / h), error)
        else
            order = log2(errors_h[end-1] / error)
            @printf("1/%d\t\t%.4E\t\t%.4f\n", Int(1 / h), error, order)
        end
    end

    # 能量演化
    println("\n计算能量演化 (h=1/64, τ=1/64)...")
    result = solve_nsfp_euler_sav_fem(
        n=64, domain=(0.0, 1.0, 0.0, 1.0), T=10.0,
        τ=1 / 64, α=0.8, v0=v0, u0=u0,
        order_v=2, order_p=1, order_u=1
    )

    println("修正动能 E^N = ||v_h^N||^2 + |S_h^N|^2 = ",
        @sprintf("%.6f", sum(∫(result.vₕ ⋅ result.vₕ)dΩ) + result.Sₕ^2))
end

# ============================================================
# 实验 3: Example 2 - H^{1-ε} 初值
# ============================================================
function experiment3_example2()
    println("\n" * "="^70)
    println("实验 3: Example 2 - w = sin^{3/2}(πx)sin^{3/2}(πy)")
    println("v^0 ∈ H^{1-ε}")
    println("="^70)

    # 初值
    function v0(x)
        wx = 3 / 2 * π * cos(π * x[1]) * sin(π * x[1])^(1 / 2) * sin(π * x[2])^(3 / 2)
        wy = 3 / 2 * π * sin(π * x[1])^(3 / 2) * cos(π * x[2]) * sin(π * x[2])^(1 / 2)
        return VectorValue(wy, -wx)
    end

    u0(x) = 0.0

    # 参考解
    println("\n计算参考解 (h=1/256, τ=1/10240)...")
    result_ref = solve_nsfp_euler_sav_fem(
        n=256, domain=(0.0, 1.0, 0.0, 1.0), T=10.0,
        τ=1 / 10240, α=0.8, v0=v0, u0=u0,
        order_v=2, order_p=1, order_u=1
    )
    vₕ_ref = result_ref.vₕ

    # 时间误差
    println("\n时间收敛性测试 (h=1/128):")
    println("τ\t\t误差\t\t\t收敛阶")

    τ_list = [1 / 128, 1 / 256, 1 / 512, 1 / 1024]
    errors_t = Float64[]

    for τ in τ_list
        result = solve_nsfp_euler_sav_fem(
            n=128, domain=(0.0, 1.0, 0.0, 1.0), T=10.0,
            τ=τ, α=0.8, v0=v0, u0=u0,
            order_v=2, order_p=1, order_u=1
        )

        Ω = Triangulation(result.model)
        dΩ = Measure(Ω, 4)
        error = sqrt(sum(∫((result.vₕ - vₕ_ref) ⋅ (result.vₕ - vₕ_ref))dΩ))
        push!(errors_t, error)

        if length(errors_t) == 1
            @printf("1/%d\t\t%.4E\t\t-\n", Int(1 / τ), error)
        else
            order = log2(errors_t[end-1] / error)
            @printf("1/%d\t\t%.4E\t\t%.4f\n", Int(1 / τ), error, order)
        end
    end

    # 空间误差
    println("\n空间收敛性测试 (τ=1/5120):")
    println("h\t\t误差\t\t\t收敛阶")

    h_list = [1 / 16, 1 / 32, 1 / 64, 1 / 128]
    errors_h = Float64[]

    for h in h_list
        n = Int(1 / h)
        result = solve_nsfp_euler_sav_fem(
            n=n, domain=(0.0, 1.0, 0.0, 1.0), T=10.0,
            τ=1 / 5120, α=0.8, v0=v0, u0=u0,
            order_v=2, order_p=1, order_u=1
        )

        Ω = Triangulation(result.model)
        dΩ = Measure(Ω, 4)
        error = sqrt(sum(∫((result.vₕ - vₕ_ref) ⋅ (result.vₕ - vₕ_ref))dΩ))
        push!(errors_h, error)

        if length(errors_h) == 1
            @printf("1/%d\t\t%.4E\t\t-\n", Int(1 / h), error)
        else
            order = log2(errors_h[end-1] / error)
            @printf("1/%d\t\t%.4E\t\t%.4f\n", Int(1 / h), error, order)
        end
    end
end

# ============================================================
# 实验 4: Example 3 - 带浓度场
# ============================================================
function experiment4_example3()
    println("\n" * "="^70)
    println("实验 4: Example 3 - w = sin(πx)sin(πy), u^0 = xy(1-x)(1-y)")
    println("="^70)

    # 初值
    function v0(x)
        wx = π * cos(π * x[1]) * sin(π * x[2])
        wy = π * sin(π * x[1]) * cos(π * x[2])
        return VectorValue(wy, -wx)
    end

    u0(x) = x[1] * x[2] * (1 - x[1]) * (1 - x[2])

    # 参考解
    println("\n计算参考解 (h=1/256, τ=1/10240)...")
    result_ref = solve_nsfp_euler_sav_fem(
        n=256, domain=(0.0, 1.0, 0.0, 1.0), T=10.0,
        τ=1 / 10240, α=0.8, v0=v0, u0=u0,
        order_v=2, order_p=1, order_u=1
    )
    vₕ_ref = result_ref.vₕ
    uₕ_ref = result_ref.uₕ

    # 速度场时间误差
    println("\n速度场时间收敛性 (h=1/128):")
    println("τ\t\t误差\t\t\t收敛阶")

    τ_list = [1 / 128, 1 / 256, 1 / 512, 1 / 1024]
    errors_v_t = Float64[]

    for τ in τ_list
        result = solve_nsfp_euler_sav_fem(
            n=128, domain=(0.0, 1.0, 0.0, 1.0), T=10.0,
            τ=τ, α=0.8, v0=v0, u0=u0,
            order_v=2, order_p=1, order_u=1
        )

        Ω = Triangulation(result.model)
        dΩ = Measure(Ω, 4)
        error = sqrt(sum(∫((result.vₕ - vₕ_ref) ⋅ (result.vₕ - vₕ_ref))dΩ))
        push!(errors_v_t, error)

        if length(errors_v_t) == 1
            @printf("1/%d\t\t%.4E\t\t-\n", Int(1 / τ), error)
        else
            order = log2(errors_v_t[end-1] / error)
            @printf("1/%d\t\t%.4E\t\t%.4f\n", Int(1 / τ), error, order)
        end
    end

    # 速度场空间误差
    println("\n速度场空间收敛性 (τ=1/5120):")
    println("h\t\t误差\t\t\t收敛阶")

    h_list = [1 / 16, 1 / 32, 1 / 64, 1 / 128]
    errors_v_h = Float64[]

    for h in h_list
        n = Int(1 / h)
        result = solve_nsfp_euler_sav_fem(
            n=n, domain=(0.0, 1.0, 0.0, 1.0), T=10.0,
            τ=1 / 5120, α=0.8, v0=v0, u0=u0,
            order_v=2, order_p=1, order_u=1
        )

        Ω = Triangulation(result.model)
        dΩ = Measure(Ω, 4)
        error = sqrt(sum(∫((result.vₕ - vₕ_ref) ⋅ (result.vₕ - vₕ_ref))dΩ))
        push!(errors_v_h, error)

        if length(errors_v_h) == 1
            @printf("1/%d\t\t%.4E\t\t-\n", Int(1 / h), error)
        else
            order = log2(errors_v_h[end-1] / error)
            @printf("1/%d\t\t%.4E\t\t%.4f\n", Int(1 / h), error, order)
        end
    end

    # 浓度场时间误差
    println("\n浓度场时间收敛性 (h=1/128):")
    println("τ\t\t误差\t\t\t收敛阶")

    errors_u_t = Float64[]

    for τ in τ_list
        result = solve_nsfp_euler_sav_fem(
            n=128, domain=(0.0, 1.0, 0.0, 1.0), T=10.0,
            τ=τ, α=0.8, v0=v0, u0=u0,
            order_v=2, order_p=1, order_u=1
        )

        Ω = Triangulation(result.model)
        dΩ = Measure(Ω, 4)
        error = sqrt(sum(∫((result.uₕ - uₕ_ref) * (result.uₕ - uₕ_ref))dΩ))
        push!(errors_u_t, error)

        if length(errors_u_t) == 1
            @printf("1/%d\t\t%.4E\t\t-\n", Int(1 / τ), error)
        else
            order = log2(errors_u_t[end-1] / error)
            @printf("1/%d\t\t%.4E\t\t%.4f\n", Int(1 / τ), error, order)
        end
    end

    # 浓度场空间误差
    println("\n浓度场空间收敛性 (τ=1/5120):")
    println("h\t\t误差\t\t\t收敛阶")

    errors_u_h = Float64[]

    for h in h_list
        n = Int(1 / h)
        result = solve_nsfp_euler_sav_fem(
            n=n, domain=(0.0, 1.0, 0.0, 1.0), T=10.0,
            τ=1 / 5120, α=0.8, v0=v0, u0=u0,
            order_v=2, order_p=1, order_u=1
        )

        Ω = Triangulation(result.model)
        dΩ = Measure(Ω, 4)
        error = sqrt(sum(∫((result.uₕ - uₕ_ref) * (result.uₕ - uₕ_ref))dΩ))
        push!(errors_u_h, error)

        if length(errors_u_h) == 1
            @printf("1/%d\t\t%.4E\t\t-\n", Int(1 / h), error)
        else
            order = log2(errors_u_h[end-1] / error)
            @printf("1/%d\t\t%.4E\t\t%.4f\n", Int(1 / h), error, order)
        end
    end
end

# ============================================================
# 主程序
# ============================================================
function main()
    println("论文第6章数值实验复现")
    println("开始时间: ", Dates.now())

    # 实验1: 时间剖分复杂度
    experiment1_time_partition_complexity()

    # 实验2: Example 1
    experiment2_example1()

    # 实验3: Example 2
    experiment3_example2()

    # 实验4: Example 3
    experiment4_example3()

    println("\n" * "="^70)
    println("所有实验完成!")
    println("结束时间: ", Dates.now())
    println("="^70)
end

# 运行主程序
if abspath(PROGRAM_FILE) == @__FILE__
    main()
end
