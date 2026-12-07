using DirichletLRISAV
using LinearAlgebra
using Test

BLAS.set_num_threads(1)

@testset "Conforming velocity and projected convection" begin
    cells = 4
    mesh = square_mesh(cells)
    space = discretize(mesh; viscosity = 0.05)
    coefficients = 0.1 .* sin.(1:length(space.rates))
    @test length(coefficients) == 4(cells - 1)^2
    @test project_velocity(space, (x, y) -> (0.0, 0.0)) == zero(coefficients)

    u, v, ux, uy, vx, vy = velocity_fields(space, coefficients)
    _, weights = gauss_quadrature(mesh)
    tensor_weights = weights * weights'
    @test sum(weights) ≈ 1
    @test dot(tensor_weights, abs2.(u) + abs2.(v)) ≈ velocity_l2(space, coefficients)^2 rtol =
        1e-12
    @test dot(tensor_weights, abs2.(ux) + abs2.(uy) + abs2.(vx) + abs2.(vy)) ≈
          gradient_l2(space, coefficients)^2 rtol = 1e-12
    force = convection(space, coefficients)
    @test norm(force) > 0
    @test abs(dot(force, coefficients)) < 1e-13 * norm(force) * norm(coefficients)

    # Four-point differentiation is exact on each cell's cubic polynomials.
    # It checks divergence from velocity values independently of stored derivatives.
    centers = ((1:cells) .- 0.5) ./ cells
    δ = inv(16cells)
    points = vcat(centers, centers .+ δ, centers .- δ, centers .+ 2δ, centers .- 2δ, [0, 1])
    values = velocity_fields(space, coefficients, points)
    u, v = values.u, values.v
    center, plus, minus, plus2, minus2 = (offset * cells .+ (1:cells) for offset = 0:4)
    dx =
        (
            8 * (u[plus, center] - u[minus, center]) -
            (u[plus2, center] - u[minus2, center])
        ) / (12δ)
    dy =
        (
            8 * (v[center, plus] - v[center, minus]) -
            (v[center, plus2] - v[center, minus2])
        ) / (12δ)
    @test maximum(abs, dx + dy) < 1e-11
    boundary = length(points) .- [1, 0]
    for component in (u, v)
        @test maximum(abs, component[boundary, :]) < 1e-13
        @test maximum(abs, component[:, boundary]) < 1e-13
    end
    @test velocity_fields(space, coefficients, [points[1]], points[2:3]).u ≈ u[1:1, 2:3]
end

@testset "Coupled SAV equations and time grids" begin
    space = discretize(square_mesh(4); viscosity = 0.05)
    initial = project_velocity(space, (x, y) -> (sinpi(x) * sinpi(y), x * (1 - y)))
    original = copy(initial)
    @test norm(initial) > 0
    final_time = 0.2
    factor = exp.(-final_time .* space.rates)
    w = factor .* initial
    beta = final_time * exp(1)

    # A step with τ/h² = 3.2 directly exercises both equations before elimination.
    for variant in (:LRIa, :LRIb)
        result =
            sav_step(space, initial, 1.0, 0.0, final_time; decay_time = final_time, variant)
        force =
            variant === :LRIa ? factor .* convection(space, initial) : convection(space, w)
        @test norm(result.velocity - w + (beta * result.scalar) .* force) < 1e-13
        @test abs(2 * result.scalar - 1 - beta * dot(force, result.velocity)) < 1e-13
        @test abs(result.energy_residual) < 1e-13
        @test result.energy_increment <= 0

        zero_step = sav_step(
            space,
            zero(initial),
            0.6,
            0.0,
            final_time;
            decay_time = final_time,
            variant,
        )
        @test iszero(zero_step.velocity)
        @test zero_step.scalar == 0.3

        times = [0.0, 0.013, 0.075, final_time]
        solution = solve(space, initial, times; variant, initial_scalar = 0.7)
        @test solution.times == times
        @test solution.velocities[:, 1] == initial
        @test solution.scalars[1] == 0.7
        @test maximum(abs, solution.energy_residuals) < 1e-13
        @test maximum(solution.energy_increments) <= 0

        first = sav_step(space, initial, 0.7, 0, times[2]; decay_time = final_time, variant)
        @test first.velocity == solution.velocities[:, 2]
        @test first.scalar == solution.scalars[2]
        restart = solve(
            space,
            first.velocity,
            times[2:end];
            initial_scalar = first.scalar,
            decay_time = final_time,
            variant,
        )
        @test restart.velocities == solution.velocities[:, 2:end]
        @test restart.scalars == solution.scalars[2:end]
    end
    @test initial == original
end

@testset "Input contracts" begin
    @test_throws ArgumentError square_mesh(1)
    mesh = square_mesh(2)
    @test_throws ArgumentError discretize(mesh; viscosity = 0)
    @test_throws ArgumentError discretize(mesh; viscosity = Inf)
    space = discretize(mesh)
    @test_throws ArgumentError project_velocity(space, (x, y) -> (1, 2, 3))
    @test_throws ArgumentError project_velocity(space, (x, y) -> (0.0, Inf))
    initial = zeros(length(space.rates))
    @test_throws ArgumentError velocity_fields(space, initial, [-0.1])
    @test_throws DimensionMismatch velocity_l2(space, [0.0])
    @test_throws ArgumentError sav_step(space, initial, 1, 1, 0; decay_time = 1)
    @test_throws ArgumentError sav_step(space, initial, 1, 0, 1; decay_time = Inf)
    @test_throws ArgumentError solve(space, initial, Float64[])
    @test_throws ArgumentError solve(space, initial, [0.0, 0.0, 1.0])
    @test_throws ArgumentError solve(space, initial, [0.0, Inf])
    @test_throws ArgumentError solve(space, initial, [0, 1]; variant = :unknown)
    @test_throws ArgumentError solve(space, initial, [0, 1]; initial_scalar = NaN)
end
