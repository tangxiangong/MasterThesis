"""
Typed CSV schemas and I/O for the DirichletLRISAV numerical studies.
"""
module LRIResultTables

const DEFAULT_RESULTS = joinpath(@__DIR__, "results")
const VARIANTS = (:LRIa, :LRIb)
const COARSE_DIAGNOSTIC_STEPS = 16
const TIME_STEP_COUNTS = (32, 64, 128, 256, 512, 1024, 2048)
const TEMPORAL_STEPS = ((4, TIME_STEP_COUNTS), (8, TIME_STEP_COUNTS), (16, TIME_STEP_COUNTS))
const SPATIAL_MESHES = (2, 4, 8, 16)
const FINE_MESH = 32
const TEMPORAL_FINAL_TIME = 0.2
const SPATIAL_FINAL_TIMES = (0.01, 0.2)
const VISCOSITY = 1.0
const REFERENCE_TOLERANCE = 2e-10
const GRADIENT_TOLERANCE = 1e-8
const MaybeFloat = Union{Missing,Float64}

const SETTINGS = (; cells = Int, dofs = Int, final_time = Float64, viscosity = Float64)
const RUN =
    (; variant = Symbol, SETTINGS..., steps = Int, dt = Float64, dt_over_h2 = Float64)
const ERRORS = (;
    velocity_error = Float64,
    gradient_error = Float64,
    coarse_reference_velocity_error = Float64,
    coarse_reference_gradient_error = Float64,
    velocity_order = MaybeFloat,
    gradient_order = MaybeFloat,
)
const DIAGNOSTICS = (;
    max_energy_residual = Float64,
    max_energy_increment = Float64,
    first_velocity_residual = Float64,
    first_scalar_residual = Float64,
    first_alternate_velocity_residual = Float64,
)
const TEMPORAL =
    (; RUN..., ERRORS..., scalar_error = Float64, scalar_order = MaybeFloat,
       peak_time = Float64, shared_velocity_error = Float64, DIAGNOSTICS...)
const SPATIAL = (;
    RUN...,
    reference_mesh = Int,
    ERRORS...,
    temporal_velocity_error = Float64,
    temporal_gradient_error = Float64,
    DIAGNOSTICS...,
)
const REFERENCE = (;
    SETTINGS...,
    samples = Int,
    coarse_steps = Int,
    fine_steps = Int,
    velocity_change = Float64,
    gradient_change = Float64,
    initial_convection_norm = Float64,
    initial_skew_residual = Float64,
)
const SPATIAL_REFERENCE = (;
    REFERENCE...,
    previous_mesh = Union{Missing,Int},
    adjacent_velocity_gap = MaybeFloat,
    adjacent_gradient_gap = MaybeFloat,
)

function write_table(path, schema, rows)
    parent = dirname(path)
    mkpath(parent)
    mktemp(parent) do temporary, output
        println(output, join(keys(schema), ','))
        for row in rows
            keys(row) == keys(schema) || error("Unexpected columns for $path")
            println(
                output,
                join((ismissing(value) ? "" : string(value) for value in row), ','),
            )
        end
        close(output)
        mv(temporary, path; force = true)
    end
    return path
end

parse_cell(::Type{Symbol}, text) = Symbol(text)
parse_cell(::Type{Union{Missing,T}}, text) where {T} =
    isempty(text) ? missing : parse(T, text)
parse_cell(::Type{T}, text) where {T} = parse(T, text)

function read_table(path, schema)
    isfile(path) || throw(ArgumentError("Missing $path. Generate it with experiments.jl."))
    return open(path) do input
        readline(input) == join(keys(schema), ',') || error("Unexpected columns in $path")
        rows = NamedTuple[]
        for (row_number, line) in enumerate(eachline(input))
            cells = split(line, ','; keepempty = true)
            length(cells) == length(schema) ||
                error("Invalid row $(row_number + 1) in $path")
            push!(
                rows,
                NamedTuple{keys(schema)}(
                    Tuple(map(parse_cell, values(schema), Tuple(cells))),
                ),
            )
        end
        return rows
    end
end

end
