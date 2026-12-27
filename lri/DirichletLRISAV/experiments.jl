"""
Reproduce the LRIa-SAV and LRIb-SAV Dirichlet experiments with DirichletLRISAV.
Generate CSV diagnostics for temporal refinement and final-time spatial comparisons.
"""
module DirichletLRISAVExperiments

using DirichletLRISAV
using LinearAlgebra

include("result_tables.jl")
using .LRIResultTables:
    DEFAULT_RESULTS,
    VARIANTS,
    COARSE_DIAGNOSTIC_STEPS,
    TEMPORAL_STEPS,
    SPATIAL_MESHES,
    FINE_MESH,
    TEMPORAL_FINAL_TIME,
    SPATIAL_FINAL_TIMES,
    VISCOSITY,
    REFERENCE_TOLERANCE,
    GRADIENT_TOLERANCE,
    TEMPORAL,
    SPATIAL,
    REFERENCE,
    SPATIAL_REFERENCE,
    write_table

function benchmark_velocity(x, y)
    fx = x^2 * (1 - x)^2
    fy = y^2 * (1 - y)^2
    dfx = 2x * (1 - x) * (1 - 2x)
    dfy = 2y * (1 - y) * (1 - 2y)
    return 64fx * (1 + x / 2) * dfy, -64(dfx * (1 + x / 2) + fx / 2) * fy
end

function benchmark(cells, viscosity)
    space = discretize(square_mesh(cells); viscosity)
    return space, project_velocity(space, benchmark_velocity)
end

function reference(space, initial, final_time, samples, substeps)
    dt = final_time / (samples * substeps)
    half = exp.((-dt / 2) .* space.rates)
    full = half .^ 2
    trajectory = Matrix{Float64}(undef, length(initial), samples + 1)
    y = copy(initial)
    trajectory[:, 1] = y
    for sample = 1:samples
        for _ = 1:substeps
            # Classical RK4 in integrating-factor variables, written using decaying factors.
            intermediate = half .* y
            linear = full .* y
            k1 = -convection(space, y)
            k2 = -convection(space, intermediate .+ (dt / 2) .* half .* k1)
            k3 = -convection(space, intermediate .+ (dt / 2) .* k2)
            k4 = -convection(space, linear .+ dt .* half .* k3)
            y = linear .+ (dt / 6) .* (full .* k1 .+ 2 .* half .* (k2 .+ k3) .+ k4)
        end
        trajectory[:, sample+1] = y
    end
    return trajectory
end

function checked_reference(space, initial, final_time, samples)
    substeps = cld(512, samples)
    coarse = reference(space, initial, final_time, samples, substeps)
    for _ = 1:7
        substeps *= 2
        fine = reference(space, initial, final_time, samples, substeps)
        differences = eachcol(fine - coarse)
        velocity_change = maximum(norm, differences)
        gradient_change = maximum(error -> gradient_l2(space, error), differences)
        if velocity_change <= REFERENCE_TOLERANCE && gradient_change < GRADIENT_TOLERANCE
            initial_force = convection(space, initial)
            initial_convection_norm = norm(initial_force)
            initial_skew_residual =
                abs(dot(initial_force, initial)) / (initial_convection_norm * norm(initial))
            coarse_steps, fine_steps = samples * substeps ÷ 2, samples * substeps
            data = (;
                settings(space, final_time)...,
                samples,
                coarse_steps,
                fine_steps,
                velocity_change,
                gradient_change,
                initial_convection_norm,
                initial_skew_residual,
            )
            return (; coarse, fine, data)
        end
        coarse = fine
    end
    error(
        "The integrating-factor RK4 reference on m=$(space.mesh.cells) did not meet " *
        "the refinement tolerances after $(samples * substeps) time steps",
    )
end

settings(space, final_time) = (;
    cells = space.mesh.cells,
    dofs = length(space.rates),
    final_time,
    viscosity = space.viscosity,
)

function run_settings(space, final_time, steps, variant)
    dt = final_time / steps
    return (;
        variant,
        settings(space, final_time)...,
        steps,
        dt,
        dt_over_h2 = dt * space.mesh.cells^2,
    )
end

function step_diagnostics(space, solution, final_time, variant)
    dt = solution.times[2] - solution.times[1]
    factor = exp.(-dt .* space.rates)
    first = view(solution.velocities, :, 1)
    stage = factor .* first
    next = view(solution.velocities, :, 2)
    scalar = solution.scalars[2]
    force_a = factor .* convection(space, first)
    force_b = convection(space, stage)
    force, alternate = variant === :LRIa ? (force_a, force_b) : (force_b, force_a)
    beta = dt / exp(-solution.times[2] / final_time)
    return (;
        max_energy_residual = maximum(abs, solution.energy_residuals),
        max_energy_increment = maximum(solution.energy_increments),
        first_velocity_residual = norm(next - stage + (beta * scalar) .* force),
        first_scalar_residual = abs(
            (1 + dt / final_time) * scalar - solution.scalars[1] - beta * dot(force, next),
        ),
        first_alternate_velocity_residual = norm(
            next - stage + (beta * scalar) .* alternate,
        ),
    )
end

function error_norms(space, solution, target)
    steps = length(solution.times) - 1
    intervals = size(target, 2) - 1
    final_only = intervals == 1
    target_stride, remainder = divrem(intervals, steps)
    final_only ||
        remainder == 0 && target_stride >= 1 ||
        error("The reference must sample every SAV node or just the endpoints")
    velocity, gradient, shared_velocity, peak_time = 0.0, 0.0, 0.0, 0.0
    for n in (final_only ? (steps:steps) : (1:steps))
        sample = final_only ? 2 : 1 + n * target_stride
        difference = view(solution.velocities, :, n + 1) - view(target, :, sample)
        nodal_error = velocity_l2(space, difference)
        if nodal_error > velocity
            velocity, peak_time = nodal_error, solution.times[n+1]
        end
        # These nodes are also present in the run with half as many steps.
        if iseven(n)
            shared_velocity = max(shared_velocity, nodal_error)
        end
        gradient = max(gradient, gradient_l2(space, difference))
    end
    return (; velocity, gradient, shared_velocity, peak_time)
end

rate(before, after) = log2(before / after)

function error_row(fine, coarse, previous)
    velocity_order = isnothing(previous) ? missing : rate(previous.velocity, fine.velocity)
    gradient_order = isnothing(previous) ? missing : rate(previous.gradient, fine.gradient)
    return (;
        velocity_error = fine.velocity,
        gradient_error = fine.gradient,
        coarse_reference_velocity_error = coarse.velocity,
        coarse_reference_gradient_error = coarse.gradient,
        velocity_order,
        gradient_order,
    )
end

function temporal_studies(directory)
    final_time = TEMPORAL_FINAL_TIME
    runs, references = NamedTuple[], NamedTuple[]
    for (cells, step_counts) in TEMPORAL_STEPS
        space, initial = benchmark(cells, VISCOSITY)
        println("Computing time reference on m = $cells")
        reference_data = checked_reference(space, initial, final_time, last(step_counts))
        push!(references, reference_data.data)
        for variant in VARIANTS
            previous = nothing
            previous_scalar = nothing
            for steps in (COARSE_DIAGNOSTIC_STEPS, step_counts...)
                solution = solve(
                    space,
                    initial,
                    range(0.0, final_time; length = steps + 1);
                    variant,
                )
                fine_error = error_norms(space, solution, reference_data.fine)
                coarse_error = error_norms(space, solution, reference_data.coarse)
                scalar_error =
                    maximum(abs, solution.scalars - exp.(-solution.times ./ final_time))
                scalar_order =
                    isnothing(previous_scalar) ? missing :
                    rate(previous_scalar, scalar_error)
                push!(
                    runs,
                    (;
                        run_settings(space, final_time, steps, variant)...,
                        error_row(fine_error, coarse_error, previous)...,
                        scalar_error,
                        scalar_order,
                        peak_time = fine_error.peak_time,
                        shared_velocity_error = fine_error.shared_velocity,
                        step_diagnostics(space, solution, final_time, variant)...,
                    ),
                )
                previous, previous_scalar = fine_error, scalar_error
            end
        end
    end
    return (
        write_table(joinpath(directory, "temporal.csv"), TEMPORAL, runs),
        write_table(joinpath(directory, "temporal_references.csv"), REFERENCE, references),
    )
end

function physical_errors(weights, fields, reference_fields)
    u, v, ux, uy, vx, vy =
        map((u, uref) -> dot(weights, abs2.(u - uref)), fields, reference_fields)
    return (; velocity = sqrt(u + v), gradient = sqrt(ux + uy + vx + vy))
end

function spatial_reference(data, previous_mesh, previous_fields, fields, weights)
    gap =
        isnothing(previous_fields) ? nothing :
        physical_errors(weights, fields, previous_fields)
    return (;
        data...,
        previous_mesh,
        adjacent_velocity_gap = isnothing(gap) ? missing : gap.velocity,
        adjacent_gradient_gap = isnothing(gap) ? missing : gap.gradient,
    )
end

function spatial_study(final_time)
    fine_space, fine_initial = benchmark(FINE_MESH, VISCOSITY)
    println("Computing final-time reference on m = $FINE_MESH at T = $final_time")
    fine_reference = checked_reference(fine_space, fine_initial, final_time, 1)
    fine_fields = velocity_fields(fine_space, view(fine_reference.fine, :, 2))
    coarse_fields = velocity_fields(fine_space, view(fine_reference.coarse, :, 2))
    points, weights = gauss_quadrature(fine_space.mesh)
    common_weights = weights * weights'
    runs, references = NamedTuple[], NamedTuple[]
    previous_errors = Dict{Symbol,NamedTuple}()
    previous_mesh, previous_fields = missing, nothing
    for cells in SPATIAL_MESHES
        space, initial = benchmark(cells, VISCOSITY)
        reference_data = checked_reference(space, initial, final_time, 1)
        # The common fine quadrature subdivides every coarse cell and integrates
        # all piecewise polynomial fields and gradient products exactly.
        fields = velocity_fields(space, view(reference_data.fine, :, 2), points)
        push!(
            references,
            spatial_reference(
                reference_data.data,
                previous_mesh,
                previous_fields,
                fields,
                common_weights,
            ),
        )
        previous_mesh, previous_fields = cells, fields
        steps = 32cells^2
        for variant in VARIANTS
            solution =
                solve(space, initial, range(0.0, final_time; length = steps + 1); variant)
            simulated_fields =
                velocity_fields(space, @view(solution.velocities[:, end]), points)
            fine_error = physical_errors(common_weights, simulated_fields, fine_fields)
            coarse_error = physical_errors(common_weights, simulated_fields, coarse_fields)
            temporal_error = error_norms(space, solution, reference_data.fine)
            push!(
                runs,
                (;
                    run_settings(space, final_time, steps, variant)...,
                    reference_mesh = FINE_MESH,
                    error_row(
                        fine_error,
                        coarse_error,
                        get(previous_errors, variant, nothing),
                    )...,
                    temporal_velocity_error = temporal_error.velocity,
                    temporal_gradient_error = temporal_error.gradient,
                    step_diagnostics(space, solution, final_time, variant)...,
                ),
            )
            previous_errors[variant] = fine_error
        end
    end
    push!(
        references,
        spatial_reference(
            fine_reference.data,
            previous_mesh,
            previous_fields,
            fine_fields,
            common_weights,
        ),
    )
    return (; runs, references)
end

function spatial_studies(directory)
    runs, references = NamedTuple[], NamedTuple[]
    for final_time in SPATIAL_FINAL_TIMES
        study = spatial_study(final_time)
        append!(runs, study.runs)
        append!(references, study.references)
    end
    return (
        write_table(joinpath(directory, "spatial.csv"), SPATIAL, runs),
        write_table(
            joinpath(directory, "spatial_references.csv"),
            SPATIAL_REFERENCE,
            references,
        ),
    )
end

"""
    main(args)

Generate temporal CSVs by default, spatial CSVs with `--spatial`, or both with
`--all`. An optional results directory follows the mode, defaulting to the
package's `results/` directory. Invalid arguments raise `ArgumentError`.
"""
function main(args = ARGS)
    has_mode = !isempty(args) && startswith(first(args), "--")
    mode = has_mode ? first(args) : "--temporal"
    directories = has_mode ? args[2:end] : args
    mode in ("--temporal", "--spatial", "--all") && length(directories) <= 1 || throw(
        ArgumentError(
            "Usage: julia --project=. experiments.jl [--temporal|--spatial|--all] [results-directory]",
        ),
    )
    directory = isempty(directories) ? DEFAULT_RESULTS : only(directories)
    BLAS.set_num_threads(1)
    if mode != "--spatial"
        foreach(println, temporal_studies(directory))
    end
    if mode != "--temporal"
        foreach(println, spatial_studies(directory))
    end
end

end

if abspath(PROGRAM_FILE) == @__FILE__
    DirichletLRISAVExperiments.main(ARGS)
end
