"""
Fixed-grid CN–SAV experiment with an unbounded solenoidal initial velocity.
Run from the GradedCNSAV directory with `julia --project=. rough_initial.jl
--generate [directory]` or `--verify [directory]`. Verification reads only
rough_initial.csv and checks the paired quadratures and all mesh levels.
"""
module RoughInitialStudy

include("experiments.jl")

const MESHES = (4, 8, 16, 32)
const DEGREES = (24, 48)
const STEPS = 12
const GRADING = 5
const RADIUS = 3 / 8
const NAME = "rough_initial"
const COLUMNS = (
    :pair, :m, :h, :N, :kappa, :delta, :tau, :initial_degree,
    :u0_l2, :u0_h1, :u0_linf_sample, :sampling_change, :div_residual,
    :G1_l2, :delta_G1_sq, :S1, :first_residual, :max_h1,
    :J_A, :J_t, :J_S, :strong_sum, :energy_initial, :energy_final, :sum_D,
    :eta_E, :eta_C, :Gplus, :projection_change_l2, :projection_change_h1,
    :load_rel_change, :strong_rel_change, :load_mesh_ratio, :strong_mesh_ratio,
)

# With X=x-1/2, Y=y-1/2, r²=X²+Y², s=r²/R² and L=log(eR/r), take
# ψ=Y a(r), a=exp(-s/(1-s)) L^(1/3) inside r<R and zero outside.
# Its rotated gradient is (a + (Y/r)² r a', -(X/r)(Y/r) r a').
# Uniformly in angle u₁ ~ L^(1/3), while |∇u| = O(1/(r L^(2/3))).
# The squared gradient is integrable since ∫₁^∞ L^(-4/3) dL is finite.
# The inner boundary term is O(r L^(1/3)) and the cutoff is flat at R,
# so these are weak derivatives and curl ψ is solenoidal in H¹₀.
# Zero at the single center point selects a representative, with no radial cap.
function rough_velocity(x)
    X, Y = x[1] - 0.5, x[2] - 0.5
    r2 = X^2 + Y^2
    (iszero(r2) || r2 >= RADIUS^2) && return VectorValue(0.0, 0.0)
    s = r2 / RADIUS^2
    L = 1 - log(s) / 2
    a = exp(-s / (1 - s)) * cbrt(L)
    b = -a * (2s / (1 - s)^2 + 1 / (3L))
    VectorValue(a + b * (Y^2 / r2), -b * (X * Y / r2))
end

mass_norm(fe, u) = sqrt(l2sq(fe, u))
energy_norm(fe, u) = sqrt(dot(u, fe.stiff, u))

function trajectory_stats(fe, t, lattices)
    y0 = velocity(fe, fe.u)
    load = assemble_vector(v -> ∫(GradedCNSAV.skew_density(y0, v)) * fe.dx, fe.V)
    G1 = mixed_riesz(fe, load)
    g2 = l2sq(fe, G1)
    @assert isapprox(dot(load, G1), g2; rtol=1e-9)
    maxsq, sampling_change = accelerated_maxsq(fe, fe.u, lattices)
    B = fe.mixed[fe.nv+1:end, 1:fe.nv]
    div_residual = norm(B * fe.u, Inf)
    u0_h1 = energy_norm(fe, fe.u)
    max_h1 = u0_h1
    prev, prev_s = fe.u, 1.0
    J_A = J_t = J_S = sum_D = 0.0
    S1 = first_residual = NaN
    function observe(n, time, u, s, Q, Σ, D)
        k = time - t[n]
        # Q is the BE endpoint for steps 1 and 2, then the CN midpoint.
        AQ = mixed_riesz(fe, fe.stiff * Q)
        du = u - prev
        J_A += k * l2sq(fe, AQ)
        J_t += l2sq(fe, du) / k
        J_S += (s - prev_s)^2 / k
        sum_D += D
        max_h1 = max(max_h1, energy_norm(fe, u))
        div_residual = max(div_residual, norm(B * u, Inf))
        if n == 1
            S1 = s
            residual = du / k + AQ + (exp(time) * Σ) * G1
            first_residual = mass_norm(fe, residual) /
                (mass_norm(fe, du) / k + mass_norm(fe, AQ) + exp(time) * abs(Σ) * sqrt(g2))
        end
        prev, prev_s = u, s
    end
    r = evolve(fe, t; method=:endpoint, observe)
    (; u0_l2=mass_norm(fe, fe.u), u0_h1, u0_linf_sample=sqrt(maxsq), sampling_change,
       div_residual, G1_l2=sqrt(g2), delta_G1_sq=t[2]*g2, S1, first_residual, max_h1,
       J_A, J_t, J_S, strong_sum=J_A+J_t+J_S, energy_initial=1+l2sq(fe, fe.u),
       energy_final=l2sq(fe, r.u)+r.s^2, sum_D, r.eta_E, r.eta_C, r.Gplus)
end

function mesh_stats(pair, m, t)
    fe = discretize(square_mesh(m; pair), rough_velocity; pair, initial_degree=first(DEGREES))
    # Only the initial load changes. Reuse the same mixed mass LU and DOF ordering.
    dx = Measure(fe.Ω, last(DEGREES))
    rhs = assemble_vector(v -> ∫(v ⋅ rough_velocity) * dx, fe.V)
    fine = mixed_riesz(fe, rhs)
    difference = fine - fe.u
    lattices = HistoryLattices(fe)
    low = trajectory_stats(fe, t, lattices)
    high = trajectory_stats(merge(fe, (; u=fine)), t, lattices)
    changes = (;
        projection_change_l2=mass_norm(fe, difference),
        projection_change_h1=energy_norm(fe, difference),
        load_rel_change=abs(low.delta_G1_sq-high.delta_G1_sq) / high.delta_G1_sq,
        strong_rel_change=abs(low.strong_sum-high.strong_sum) / high.strong_sum,
    )
    (low, high), changes
end

function validate(rows)
    t = graded_grid(STEPS, GRADING)
    @assert length(rows) == length(EXPERIMENT_PAIRS) * length(MESHES) * length(DEGREES)
    for pair in EXPERIMENT_PAIRS, m in MESHES
        group = [only(r for r in rows if (r.pair, r.m, r.initial_degree) == (pair, m, d))
                 for d in DEGREES]
        a, b = group
        for r in group
            @assert keys(r) == COLUMNS
            @assert all(k -> isfinite(r[k]), COLUMNS[2:end-2])
            @assert r.N == STEPS && r.kappa == GRADING && r.h ≈ sqrt(2) / m
            @assert r.delta ≈ 1 / 244 && r.delta ≈ t[2] && r.tau ≈ maximum(diff(t))
            @assert min(r.u0_l2, r.u0_h1, r.u0_linf_sample, r.G1_l2) > 0
            @assert r.max_h1 >= r.u0_h1 && 0 <= r.sampling_change < 1e-3
            @assert 0 <= r.div_residual < 1e-10 && 0 <= r.first_residual < 1e-8
            @assert r.delta_G1_sq ≈ r.delta * r.G1_l2^2
            @assert min(r.J_A, r.J_t, r.J_S) > 0
            @assert r.strong_sum ≈ r.J_A + r.J_t + r.J_S
            @assert (exp(r.delta) * r.S1)^2 * r.delta_G1_sq <= 2 * (r.J_A + r.J_t) + 1e-12
            @assert r.energy_initial ≈ 1 + r.u0_l2^2
            @assert 0 <= r.energy_final <= r.energy_initial && r.sum_D > 0
            @assert 0 <= min(r.eta_E, r.eta_C, r.Gplus) && max(r.eta_E, r.eta_C, r.Gplus) < 1e-11
            balance = abs(r.energy_final + r.sum_D - r.energy_initial) / r.energy_initial
            @assert isapprox(balance, r.eta_C; atol=8eps(Float64))
            @assert 0 <= r.projection_change_l2 <= a.u0_l2 + b.u0_l2 + 1e-12
            @assert 0 <= r.projection_change_h1 <= a.u0_h1 + b.u0_h1 + 1e-12
            @assert abs(a.u0_l2-b.u0_l2) <= r.projection_change_l2 + 1e-12
            @assert abs(a.u0_h1-b.u0_h1) <= r.projection_change_h1 + 1e-12
            @assert r.load_rel_change ≈ abs(a.delta_G1_sq-b.delta_G1_sq) / b.delta_G1_sq
            @assert r.strong_rel_change ≈ abs(a.strong_sum-b.strong_sum) / b.strong_sum
            if m == first(MESHES)
                @assert ismissing(r.load_mesh_ratio) && ismissing(r.strong_mesh_ratio)
            else
                prev = only(p for p in rows if
                    (p.pair, p.m, p.initial_degree) == (pair, m ÷ 2, r.initial_degree))
                @assert r.load_mesh_ratio ≈ r.delta_G1_sq / prev.delta_G1_sq
                @assert r.strong_mesh_ratio ≈ r.strong_sum / prev.strong_sum
            end
        end
        @assert a.projection_change_l2 == b.projection_change_l2
        @assert a.projection_change_h1 == b.projection_change_h1
    end
    nothing
end

function generate(directory)
    t = graded_grid(STEPS, GRADING)
    rows = NamedTuple[]
    for pair in EXPERIMENT_PAIRS
        previous = nothing
        for m in MESHES
            @info "Unbounded initial velocity" pair m degrees=DEGREES
            stats, changes = mesh_stats(pair, m, t)
            for (i, r) in enumerate(stats)
                ratios = isnothing(previous) ? (missing, missing) :
                    (r.delta_G1_sq / previous[i].delta_G1_sq, r.strong_sum / previous[i].strong_sum)
                push!(rows, (; pair, m, h=sqrt(2)/m, N=STEPS, kappa=GRADING, delta=t[2],
                    tau=maximum(diff(t)), initial_degree=DEGREES[i], r..., changes...,
                    load_mesh_ratio=ratios[1], strong_mesh_ratio=ratios[2]))
            end
            previous = stats
        end
    end
    validate(rows)
    table(NAME, join(COLUMNS, ','); directory) do row
        for r in rows
            row((ismissing(x) ? "" : x for x in values(r))...)
        end
    end
end

function parse_column(key, value)
    key == :pair && return Symbol(value)
    key in (:m, :N, :kappa, :initial_degree) && return parse(Int, value)
    isempty(value) && key in (:load_mesh_ratio, :strong_mesh_ratio) && return missing
    parse(Float64, value)
end

function verify(directory)
    path = joinpath(directory, NAME * ".csv")
    rows = open(path) do io
        readline(io) == join(COLUMNS, ',') || error("Unexpected header in $path")
        map(readlines(io)) do line
            cells = split(line, ','; keepempty=true)
            length(cells) == length(COLUMNS) || error("Wrong column count in $path")
            NamedTuple{COLUMNS}(map(parse_column, COLUMNS, Tuple(cells)))
        end
    end
    validate(rows)
    @info "Verified initial projections, strong sums and energy balances" path rows=length(rows)
end

function run_study(args)
    1 <= length(args) <= 2 && first(args) in ("--generate", "--verify") ||
        throw(ArgumentError("Usage: rough_initial.jl --generate|--verify [directory]"))
    directory = length(args) == 2 ? abspath(args[2]) : out
    first(args) == "--generate" && generate(directory)
    verify(directory)
end

end

if abspath(PROGRAM_FILE) == @__FILE__
    RoughInitialStudy.run_study(ARGS)
end
