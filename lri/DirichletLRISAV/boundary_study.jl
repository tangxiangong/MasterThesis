"""
First-step boundary experiment for the square polynomial in the appendix.
From the package directory run `julia --project=. boundary_study.jl
--generate [directory]` or `--verify [directory]`. The latter only checks
the saved boundary_study.csv, including both IFRK4 refinement differences.
"""
module BoundaryStudy

using DirichletLRISAV
using LinearAlgebra
include("experiments.jl")
using .DirichletLRISAVExperiments: reference
using .DirichletLRISAVExperiments.LRIResultTables: DEFAULT_RESULTS, read_table, write_table

const MESHES = (4, 8, 16, 24, 32)
const AMPLITUDES = (1, 1000)
const DT = 0.002
const DECAY_TIME = 0.2
const REF_FRACTION = 1e-3
const FILE_NAME = "boundary_study.csv"
const SCHEMA = (;
    m=Int, dofs=Int, amplitude=Int, tau=Float64, T=Float64,
    exact_moment=Float64, projected_moment=Float64,
    w_x_sq=Float64, w_y_sq=Float64, w_moment=Float64, raw_moment=Float64,
    grad_B0=Float64, grad_fa=Float64, grad_fb=Float64, fb_l2=Float64,
    Sa=Float64, Sb=Float64, b_update_l2=Float64, b_update_grad=Float64,
    b_l2=Float64, b_grad=Float64, w_l2=Float64, w_grad=Float64,
    a_l2=Float64, a_grad=Float64, ref_steps=Int, prev_l2=Float64, change_l2=Float64,
    prev_grad=Float64, change_grad=Float64, step_residual=Float64,
    energy_residual=Float64, energy_increment=Float64,
)

# ψ = X(x)Y(y), with X=x²(1-x)² and Y=y³(1-y)³. Amplitudes multiply
# the entire projected datum. Each nonlinear trajectory is solved afresh.
function polynomial_velocity(x, y)
    a, b = x * (1 - x), y * (1 - y)
    return 3a^2 * b^2 * (1 - 2y), -2a * (1 - 2x) * b^3
end

function moments(space, initial, w)
    weights = space.weights
    p = velocity_fields(space, initial)
    projected_moment = 2 * dot(weights, p.u .^ 2 .- p.v .^ 2)
    u, v, ux, uy, vx, vy = velocity_fields(space, w)
    w_x_sq = dot(weights, abs2.(u))
    w_y_sq = dot(weights, abs2.(v))
    w_moment = 2 * (w_x_sq - w_y_sq)
    # Independently integrate -((w⋅∇)w, ∇(x²-y²)) before projection.
    # Its projected counterpart pairs to zero with the harmonic gradient.
    x, y = space.points, transpose(space.points)
    fx = u .* ux .+ v .* uy
    fy = u .* vx .+ v .* vy
    raw_moment = 2 * dot(weights, y .* fy .- x .* fx)
    return (; projected_moment, w_x_sq, w_y_sq, w_moment, raw_moment)
end

norms(space, y) = (velocity_l2(space, y), gradient_l2(space, y))

function resolved(errors, prev_l2, change_l2, prev_grad, change_grad)
    return max(prev_l2, change_l2) <= REF_FRACTION * min(errors.b_l2, errors.w_l2, errors.a_l2) &&
           max(prev_grad, change_grad) <= REF_FRACTION * min(errors.b_grad, errors.w_grad, errors.a_grad)
end

function error_study(space, initial, b, w, a)
    # Sample only at 0 and τ. T appears solely in the SAV equations.
    endpoint(n) = reference(space, initial, DT, 1, n)[:, end]
    n = 4
    coarse = endpoint(n)
    prev_l2 = prev_grad = Inf
    while n < 4096
        n *= 2
        fine = endpoint(n)
        change_l2, change_grad = norms(space, fine - coarse)
        b_l2, b_grad = norms(space, b - fine)
        w_l2, w_grad = norms(space, w - fine)
        a_l2, a_grad = norms(space, a - fine)
        errors = (; b_l2, b_grad, w_l2, w_grad, a_l2, a_grad)
        all(isfinite, values(errors)) && isfinite(change_l2) && isfinite(change_grad) ||
            error("Nonfinite IFRK4 comparison on m=$(space.mesh.cells), substeps=$n")
        if resolved(errors, prev_l2, change_l2, prev_grad, change_grad)
            return (; errors..., ref_steps=n, prev_l2, change_l2, prev_grad, change_grad)
        end
        prev_l2, prev_grad = change_l2, change_grad
        coarse = fine
    end
    error("Unresolved IFRK4 reference on m=$(space.mesh.cells) after $n substeps of [0, τ]")
end

function row_for(space, base, amplitude)
    m = space.mesh.cells
    @info "Square boundary study" m amplitude
    initial = amplitude .* base
    filter = exp.(-DT .* space.rates)
    w = filter .* initial
    B0 = convection(space, initial)
    fa = filter .* B0
    fb = convection(space, w)
    a = sav_step(space, initial, 1.0, 0.0, DT; decay_time=DECAY_TIME, variant=:LRIa)
    b = sav_step(space, initial, 1.0, 0.0, DT; decay_time=DECAY_TIME, variant=:LRIb)
    beta = DT * exp(DT / DECAY_TIME)
    function residual(z, f)
        velocity = norm(z.velocity - w + (beta * z.scalar) .* f)
        scalar = abs((1 + DT / DECAY_TIME) * z.scalar - 1 - beta * dot(f, z.velocity))
        return max(velocity, scalar)
    end
    b_update_l2, b_update_grad = norms(space, b.velocity - w)
    errors = error_study(space, initial, b.velocity, w, a.velocity)
    @info "Resolved same-mesh first-step reference" m amplitude steps=errors.ref_steps
    return (;
        m, dofs=length(base), amplitude, tau=DT, T=DECAY_TIME,
        exact_moment=amplitude^2 / 1051050, moments(space, initial, w)...,
        grad_B0=gradient_l2(space, B0), grad_fa=gradient_l2(space, fa),
        grad_fb=gradient_l2(space, fb), fb_l2=velocity_l2(space, fb),
        Sa=a.scalar, Sb=b.scalar, b_update_l2, b_update_grad, errors...,
        step_residual=max(residual(a, fa), residual(b, fb)),
        energy_residual=max(abs(a.energy_residual), abs(b.energy_residual)),
        energy_increment=max(a.energy_increment, b.energy_increment),
    )
end

function mesh_rows(m)
    space = discretize(square_mesh(m))
    base = project_velocity(space, polynomial_velocity)
    return [row_for(space, base, amplitude) for amplitude in AMPLITUDES]
end

function validate(rows)
    @assert length(rows) == length(MESHES) * length(AMPLITUDES)
    for m in MESHES
        records = [only(r for r in rows if (r.m, r.amplitude) == (m, c)) for c in AMPLITUDES]
        for r in records
            @assert keys(r) == keys(SCHEMA) && all(isfinite, values(r))
            @assert r.dofs == 4 * (m - 1)^2 && r.tau == DT && r.T == DECAY_TIME
            @assert r.exact_moment ≈ r.amplitude^2 / 1051050
            @assert min(r.w_x_sq, r.w_y_sq) > 0
            @assert r.w_moment ≈ 2 * (r.w_x_sq - r.w_y_sq)
            energy = r.w_x_sq + r.w_y_sq
            @assert abs(r.raw_moment - r.w_moment) <= 1e-10 * energy
            @assert abs(r.w_moment) > 1e-10 * energy
            @assert min(r.grad_B0, r.grad_fa, r.grad_fb, r.fb_l2) > 0
            @assert r.grad_fa <= r.grad_B0 && 0 < r.Sb <= 1
            beta = r.tau * exp(r.tau / r.T)
            @assert r.Sb ≈ inv(1 + r.tau / r.T + (beta * r.fb_l2)^2)
            @assert r.b_update_l2 ≈ beta * r.Sb * r.fb_l2
            @assert r.b_update_grad ≈ beta * r.Sb * r.grad_fb
            @assert min(r.b_l2, r.b_grad, r.w_l2, r.w_grad, r.a_l2, r.a_grad) > 0
            for (eb, ew, correction) in ((r.b_l2, r.w_l2, r.b_update_l2),
                                        (r.b_grad, r.w_grad, r.b_update_grad))
                @assert abs(eb - ew) <= correction + 1e-12
                @assert correction <= eb + ew + 1e-12
            end
            @assert 16 <= r.ref_steps <= 4096 && ispow2(r.ref_steps)
            @assert min(r.prev_l2, r.change_l2, r.prev_grad, r.change_grad) >= 0
            @assert resolved(r, r.prev_l2, r.change_l2, r.prev_grad, r.change_grad)
            @assert 0 <= r.step_residual < 1e-11 && 0 <= r.energy_residual < 1e-11
            @assert r.energy_increment <= 0
        end
        # The stage depends linearly on the datum. Its convection and
        # component energies scale quadratically, unlike the SAV errors.
        base, scaled = records
        for key in (:projected_moment, :w_x_sq, :w_y_sq, :w_moment, :raw_moment,
                    :grad_B0, :grad_fa, :grad_fb, :fb_l2)
            @assert scaled[key] ≈ scaled.amplitude^2 * base[key]
        end
    end
    nothing
end

function run_study(args)
    1 <= length(args) <= 2 && first(args) in ("--generate", "--verify") ||
        throw(ArgumentError("Usage: boundary_study.jl --generate|--verify [directory]"))
    directory = length(args) == 2 ? abspath(args[2]) : DEFAULT_RESULTS
    path = joinpath(directory, FILE_NAME)
    if first(args) == "--generate"
        BLAS.set_num_threads(1)
        rows = NamedTuple[]
        for m in MESHES
            append!(rows, mesh_rows(m))
        end
        validate(rows)
        write_table(path, SCHEMA, rows)
    end
    saved = read_table(path, SCHEMA)
    validate(saved)
    @info "Verified boundary diagnostics and IFRK4 refinements" path rows=length(saved)
end

end

if abspath(PROGRAM_FILE) == @__FILE__
    BoundaryStudy.run_study(ARGS)
end
