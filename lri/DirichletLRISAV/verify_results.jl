using Test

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
    read_table

function check_settings(row, final_time)
    @test row.dofs == 4(row.cells - 1)^2
    @test row.final_time == final_time
    @test row.viscosity == VISCOSITY
end

function check_references(rows, expected, final_time)
    @test sort([(row.cells, row.samples) for row in rows]) == sort(collect(expected))
    for row in rows
        @testset "Reference m=$(row.cells)" begin
            check_settings(row, final_time)
            @test row.coarse_steps >= 512
            @test row.coarse_steps % row.samples == 0
            @test row.fine_steps == 2row.coarse_steps
            @test 0 <= row.velocity_change <= REFERENCE_TOLERANCE
            @test 0 <= row.gradient_change < GRADIENT_TOLERANCE
            @test 0 < row.initial_convection_norm < Inf
            @test 0 <= row.initial_skew_residual < 1e-12
        end
    end
    return Dict(row.cells => row for row in rows)
end

function check_run(row, reference)
    check_settings(row, reference.final_time)
    @test row.dt ≈ row.final_time / row.steps
    @test row.dt_over_h2 ≈ row.dt * row.cells^2
    @test 0 <= row.max_energy_residual < 1e-12
    @test -Inf < row.max_energy_increment <= 0
    @test 0 <= row.first_velocity_residual < 1e-12
    @test 0 <= row.first_scalar_residual < 1e-12
    @test 32 * (eps(Float64) + row.first_velocity_residual) <
          row.first_alternate_velocity_residual <
          Inf
    @test 0 < row.velocity_error < Inf
    @test 0 < row.gradient_error < Inf
    @test 0 < row.coarse_reference_velocity_error < Inf
    @test 0 < row.coarse_reference_gradient_error < Inf
    @test reference.velocity_change < 0.01row.velocity_error
    @test reference.gradient_change < 0.01row.gradient_error
    resampling_roundoff = 1e-13
    @test abs(row.velocity_error - row.coarse_reference_velocity_error) <=
          reference.velocity_change + resampling_roundoff
    @test abs(row.gradient_error - row.coarse_reference_gradient_error) <=
          reference.gradient_change + resampling_roundoff
end

function check_orders(coarse, fine, ratio; expected_sign = 1)
    @test ratio > 1
    for (error, coarse_reference_error, order) in (
        (:velocity_error, :coarse_reference_velocity_error, :velocity_order),
        (:gradient_error, :coarse_reference_gradient_error, :gradient_order),
    )
        fine_order = log(coarse[error] / fine[error]) / log(ratio)
        coarse_order =
            log(coarse[coarse_reference_error] / fine[coarse_reference_error]) / log(ratio)
        @test fine[order] ≈ fine_order
        @test expected_sign * fine_order > 0
        @test abs(fine_order - coarse_order) < 0.02
    end
end

function check_temporal(directory)
    rows = read_table(joinpath(directory, "temporal.csv"), TEMPORAL)
    references = check_references(
        read_table(joinpath(directory, "temporal_references.csv"), REFERENCE),
        ((cells, last(steps)) for (cells, steps) in TEMPORAL_STEPS),
        TEMPORAL_FINAL_TIME,
    )
    expected = [
        (variant, cells, n) for (cells, steps) in TEMPORAL_STEPS for variant in VARIANTS for
        n in (COARSE_DIAGNOSTIC_STEPS, steps...)
    ]
    @test sort([(r.variant, r.cells, r.steps) for r in rows]) == sort(expected)
    common_steps = intersect((collect(steps) for (_, steps) in TEMPORAL_STEPS)...)
    @test any(row -> row.steps in common_steps && row.dt_over_h2 > 1, rows)
    for variant in VARIANTS
        for refinement_steps in ((COARSE_DIAGNOSTIC_STEPS,), common_steps)
            scaled = [
                row.velocity_error / row.dt for
                row in rows if row.variant == variant && row.steps in refinement_steps
            ]
            @test maximum(scaled) < 2 * minimum(scaled)
        end
    end
    for variant in VARIANTS, (cells, _) in TEMPORAL_STEPS
        @testset "$variant m=$cells" begin
            group = sort(
                filter(row -> row.variant == variant && row.cells == cells, rows);
                by = row -> row.steps,
            )
            for row in group
                check_run(row, references[cells])
                @test 0 < row.scalar_error < Inf
                @test 0 < row.peak_time <= row.final_time
                @test row.peak_time / row.dt ≈ round(row.peak_time / row.dt)
                @test 0 < row.shared_velocity_error <= row.velocity_error
            end
            @test all(
                ismissing,
                (
                    first(group).velocity_order,
                    first(group).gradient_order,
                    first(group).scalar_order,
                ),
            )
            for (coarse, fine) in zip(group, Iterators.drop(group, 1))
                ratio = coarse.dt / fine.dt
                # The coarsest LRIa comparison documents its pre-asymptotic increase.
                expected_sign =
                    (variant === :LRIa && coarse.steps == COARSE_DIAGNOSTIC_STEPS) ? -1 : 1
                check_orders(coarse, fine, ratio; expected_sign)
                @test fine.shared_velocity_error < coarse.velocity_error
                if expected_sign < 0
                    @test fine.peak_time < coarse.peak_time
                    @test isodd(round(Int, fine.peak_time / fine.dt))
                end
                @test fine.scalar_order ≈
                      log(coarse.scalar_error / fine.scalar_error) / log(ratio)
                @test fine.scalar_order > 0
            end
            @test all(
                order -> 0.85 < order < 1.15,
                (
                    last(group).velocity_order,
                    last(group).gradient_order,
                    last(group).scalar_order,
                ),
            )
        end
    end
end

function check_spatial_study(rows, reference_rows, final_time)
    meshes = (SPATIAL_MESHES..., FINE_MESH)
    references = check_references(
        reference_rows,
        ((cells, 1) for cells in meshes),
        final_time,
    )
    @test all(
        ismissing,
        (
            references[first(meshes)].previous_mesh,
            references[first(meshes)].adjacent_velocity_gap,
            references[first(meshes)].adjacent_gradient_gap,
        ),
    )
    for (lo, hi) in zip(meshes, Iterators.drop(meshes, 1))
        row = references[hi]
        @test row.previous_mesh == lo
        @test 0 < row.adjacent_velocity_gap < Inf
        @test 0 < row.adjacent_gradient_gap < Inf
        previous_gap = references[lo].adjacent_velocity_gap
        if !ismissing(previous_gap)
            @test row.adjacent_velocity_gap < previous_gap
        end
    end
    expected =
        [(variant, cells, 32cells^2) for cells in SPATIAL_MESHES for variant in VARIANTS]
    @test sort([(r.variant, r.cells, r.steps) for r in rows]) == sort(expected)
    for variant in VARIANTS
        @testset "$variant spatial" begin
            group = sort(filter(row -> row.variant == variant, rows); by = row -> row.cells)
            for row in group
                @test row.reference_mesh == FINE_MESH
                check_run(row, references[FINE_MESH])
                @test 0 < row.temporal_velocity_error < 0.05row.velocity_error
                @test 0 < row.temporal_gradient_error < 0.05row.gradient_error
                # Triangle inequalities compare the fully discrete error with
                # the gap between semidiscrete references on the two meshes.
                if row.cells == last(SPATIAL_MESHES)
                    reference = references[FINE_MESH]
                    @test abs(row.velocity_error - reference.adjacent_velocity_gap) <=
                          row.temporal_velocity_error + 1e-13
                    @test abs(row.gradient_error - reference.adjacent_gradient_gap) <=
                          row.temporal_gradient_error + 1e-13
                end
            end
            @test all(ismissing, (first(group).velocity_order, first(group).gradient_order))
            for (coarse, fine) in zip(group, Iterators.drop(group, 1))
                check_orders(coarse, fine, fine.cells / coarse.cells)
            end
            # The early-time comparison tests the cubic velocity approximation rate.
            if final_time == first(SPATIAL_FINAL_TIMES)
                @test 2.8 < last(group).velocity_order < 3.2
            else
                @test 3.4 < last(group).velocity_order < 3.5
                @test 7e-9 < last(group).velocity_error < 7.1e-9
            end
            @test 1.8 < last(group).gradient_order < 2.2
        end
    end
end

function check_spatial(directory)
    rows = read_table(joinpath(directory, "spatial.csv"), SPATIAL)
    reference_rows =
        read_table(joinpath(directory, "spatial_references.csv"), SPATIAL_REFERENCE)
    @test sort(unique(row.final_time for row in rows)) == collect(SPATIAL_FINAL_TIMES)
    @test sort(unique(row.final_time for row in reference_rows)) == collect(SPATIAL_FINAL_TIMES)
    for final_time in SPATIAL_FINAL_TIMES
        @testset "Final time T=$final_time" check_spatial_study(
            filter(row -> row.final_time == final_time, rows),
            filter(row -> row.final_time == final_time, reference_rows),
            final_time,
        )
    end
end

"""
    verify_results([directory])

Read the generated numerical CSVs and test mesh coverage, SAV equations,
energy, reference refinement and observed orders. The default directory
is the package's results folder. Missing or inconsistent data fail the check.
"""
function verify_results(directory::AbstractString = DEFAULT_RESULTS)
    @testset "LRI-SAV numerical data" begin
        @testset "Temporal refinement" check_temporal(directory)
        @testset "Spatial refinement" check_spatial(directory)
    end
end

if abspath(PROGRAM_FILE) == @__FILE__
    length(ARGS) <= 1 ||
        error("Usage: julia --project=. verify_results.jl [results-directory]")
    verify_results(isempty(ARGS) ? DEFAULT_RESULTS : only(ARGS))
end
