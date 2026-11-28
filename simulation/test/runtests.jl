using Test
include(joinpath(@__DIR__, "..", "experiments.jl"))

@testset "Euler–SAV terminal step" begin
    for τ in (0.5, 0.25)
        r = solve_nsfp_euler_sav_fem(n=3, T=0.5, τ=τ, α=0.75)
        @test first(r.t_nodes) == 0 && last(r.t_nodes) == 0.5
        @test diff(r.t_nodes) == r.τ_steps
        @test first(r.τ_steps) == 0.5*(τ/0.5)^4
        @test all(>(0), r.τ_steps)
        @test r.Sₕ ≈ prod(k->inv(1+k/0.5), r.τ_steps)
    end
    @test_throws ArgumentError simulation.time_nodes(1, 0, 0.75)
end

@testset "Coupled step and nested-grid comparison" begin
    v0(x) = 32*VectorValue(x[1]*(1-x[1])*x[2], -x[2]*(1-x[2])*x[1])
    u0(x) = x[1]*x[2]*(1-x[1])*(1-x[2])
    solve_on(n) = solve_nsfp_euler_sav_fem(;n, T=0.25, τ=0.25, v0, u0)
    coarse, fine = solve_on(3), solve_on(6)
    @test 0 < reference_error(coarse.vₕ, fine.vₕ) < Inf
    @test 0 < reference_error(coarse.uₕ, fine.uₕ) < Inf
    @test reference_error(fine.uₕ, fine.uₕ) < 1e-14

    # Test the actual end-of-step fields against the manuscript equations.
    dx = Measure(Triangulation(coarse.model), 8)
    v, u, S = coarse.vₕ, coarse.uₕ, coarse.Sₕ
    k = only(coarse.τ_steps)
    kinetic = sum(∫(v⋅v - v0⋅v + k*(∇(v)⊙∇(v)))*dx)
    @test abs(kinetic + (S-1)*S + S^2) < 1e-11
    concentration = sum(∫((u-u0)*u + k*(∇(u)⋅∇(u) + (v⋅∇(u))*u))*dx)
    @test abs(concentration) < 1e-12
end
