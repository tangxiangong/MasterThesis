"""
Conforming, exactly divergence-free Hermite finite elements and exponential
LRIa-SAV and LRIb-SAV time integration for the unforced incompressible
Navier–Stokes equations on the no-slip unit square.
"""
module DirichletLRISAV

using LinearAlgebra
using SparseArrays

export SquareMesh,
    GalerkinSpace,
    square_mesh,
    gauss_quadrature,
    discretize,
    project_velocity,
    velocity_fields,
    velocity_l2,
    gradient_l2,
    convection,
    sav_step,
    solve

"""
    SquareMesh(cells)

A uniform unit-square mesh with integer `cells ≥ 2` in each coordinate.
Throws `ArgumentError` when no interior Hermite nodes would remain.
"""
struct SquareMesh
    cells::Int
    function SquareMesh(cells::Integer)
        cells ≥ 2 || throw(ArgumentError("cells must be at least 2"))
        return new(Int(cells))
    end
end

"""
    square_mesh(cells)

Construct a `SquareMesh` with `cells` uniform subdivisions in each coordinate.
Use at least two cells to obtain a nontrivial zero-trace velocity space.
"""
square_mesh(cells::Integer) = SquareMesh(cells)

struct HermiteGrid
    values::SparseMatrixCSC{Float64,Int}
    first::SparseMatrixCSC{Float64,Int}
    second::SparseMatrixCSC{Float64,Int}
end

"""
The discrete velocity space returned by `discretize`. The `modes` are the
columns of the full mass-orthonormal Stokes eigenbasis and `rates` are its
positive diffusion eigenvalues, including viscosity. The library uses
`Float64` modal coefficients throughout.
"""
struct GalerkinSpace
    mesh::SquareMesh
    basis::HermiteGrid
    points::Vector{Float64}
    weights::Matrix{Float64}
    modes::Matrix{Float64}
    rates::Vector{Float64}
    viscosity::Float64
end

"""
    gauss_quadrature(mesh)

Return the one-dimensional nodes and weights of the six-point Gauss–Legendre
rule mapped to each mesh cell. Their tensor product is used for the velocity
mass, stiffness and convection forms.
"""
function gauss_quadrature(mesh::SquareMesh)
    cells = mesh.cells
    recurrence = [k / sqrt(4k^2 - 1) for k = 1:5]
    nodes, vectors = eigen(SymTridiagonal(zeros(6), recurrence))
    points = [(cell + (node + 1) / 2) / cells for node in nodes, cell = 0:(cells-1)]
    return vec(points), repeat(vectors[1, :] .^ 2 ./ cells, cells)
end

function hermite_grid(mesh, points)
    cells = mesh.cells
    rows, columns = Int[], Int[]
    values, first, second = Float64[], Float64[], Float64[]
    for (row, x) in enumerate(points)
        # Compare in physical coordinates. For instance, 22 * (15 / 22)
        # rounds below 15, where the second derivative has a jump.
        scaled = cells * x
        knot = round(Int, scaled)
        knot_x = knot / cells
        cell = x < knot_x ? knot - 1 : min(knot, cells - 1)
        s = x == knot_x ? Float64(knot - cell) : scaled - cell
        # Slope coefficients represent h times the physical nodal derivative.
        h0 = (1 - 3s^2 + 2s^3, s - 2s^2 + s^3, 3s^2 - 2s^3, -s^2 + s^3)
        h1 = (-6s + 6s^2, 1 - 4s + 3s^2, 6s - 6s^2, -2s + 3s^2)
        h2 = (-6 + 12s, -4 + 6s, 6 - 12s, -2 + 6s)
        for local_dof = 1:4
            column = 2cell + local_dof - 2
            # Remove the value and slope degrees of freedom at each boundary.
            1 <= column <= 2(cells - 1) || continue
            push!(rows, row)
            push!(columns, column)
            push!(values, h0[local_dof])
            push!(first, cells * h1[local_dof])
            push!(second, cells^2 * h2[local_dof])
        end
    end
    dims = (length(points), 2(cells - 1))
    return HermiteGrid(
        sparse(rows, columns, values, dims...),
        sparse(rows, columns, first, dims...),
        sparse(rows, columns, second, dims...),
    )
end

function velocity_load(space, u, v)
    grid = space.basis
    return vec(
        grid.values' * (space.weights .* u) * grid.first -
            grid.first' * (space.weights .* v) * grid.values,
    )
end

function positive_float(value, name)
    result = Float64(value)
    isfinite(result) && result > 0 ||
        throw(ArgumentError("$name must be finite and positive"))
    return result
end

"""
    discretize(mesh; viscosity=1.0)

Assemble the clamped bicubic Hermite streamfunction space and return its
mass-orthonormal `GalerkinSpace`. The velocities are rotated gradients and
satisfy homogeneous Dirichlet conditions. `viscosity` must be finite and positive.
"""
function discretize(mesh::SquareMesh; viscosity::Real=1.0)
    ν = positive_float(viscosity, "viscosity")
    points, weights = gauss_quadrature(mesh)
    grid = hermite_grid(mesh, points)
    weight = spdiagm(weights)
    M0 = Matrix(grid.values' * weight * grid.values)
    M1 = Matrix(grid.first' * weight * grid.first)
    M2 = Matrix(grid.second' * weight * grid.second)
    mass = Symmetric(kron(M1, M0) + kron(M0, M1))
    stiffness = Symmetric(ν * (kron(M2, M0) + 2kron(M1, M1) + kron(M0, M2)))
    all(isfinite, stiffness) ||
        throw(ArgumentError("the stiffness matrix exceeds Float64 range"))
    rates, modes = eigen(stiffness, mass)
    all(r -> isfinite(r) && r > 0, rates) ||
        error("The discrete Stokes spectrum must be positive and finite")
    return GalerkinSpace(mesh, grid, points, weights * weights', modes, rates, ν)
end

"""
    project_velocity(space, field)

Return the mass-orthonormal modal coefficients of the quadrature-based
`L²` projection of `field(x, y)` onto `space`. Each call must return two
finite real velocity components. The projected field is exactly
divergence-free and vanishes on the boundary.
"""
function project_velocity(space::GalerkinSpace, field)
    points = space.points
    u = Matrix{Float64}(undef, length(points), length(points))
    v = similar(u)
    for (j, y) in enumerate(points), (i, x) in enumerate(points)
        value = field(x, y)
        if !(value isa Tuple || value isa AbstractVector) ||
            length(value) != 2 ||
            !all(component -> component isa Real, value)
            throw(ArgumentError("field(x, y) must return two real components"))
        end
        u[i, j], v[i, j] = value
    end
    all(isfinite, u) && all(isfinite, v) ||
        throw(ArgumentError("field components must be finite in Float64"))
    projected = space.modes' * velocity_load(space, u, v)
    all(isfinite, projected) || error("The projected velocity exceeds Float64 range")
    return projected
end

function checked_velocity(space, y)
    length(y) == length(space.rates) || throw(
        DimensionMismatch("expected $(length(space.rates)) modal velocity coefficients"),
    )
    coefficients = y isa Vector{Float64} ? y : Float64[value for value in y]
    all(isfinite, coefficients) ||
        throw(ArgumentError("velocity coefficients must be finite"))
    return coefficients
end

function checked_points(values)
    points = Float64[value for value in values]
    all(point -> 0 <= point <= 1, points) ||
        throw(ArgumentError("sampling coordinates must be in the unit interval"))
    return points
end

function evaluate_fields(space, y, grid_x, grid_y)
    d = size(grid_x.values, 2)
    coefficients = reshape(space.modes * y, d, d)
    v0 = grid_x.values * coefficients
    v1 = grid_x.first * coefficients
    u = v0 * grid_y.first'
    v = -(v1 * grid_y.values')
    ux = v1 * grid_y.first'
    uy = v0 * grid_y.second'
    vx = -(grid_x.second * coefficients * grid_y.values')
    return (; u, v, ux, uy, vx, vy=(-ux))
end

"""
    velocity_fields(space, y[, xpoints[, ypoints]])

Evaluate the modal velocity `y` and its first derivatives at the Cartesian
product of the supplied coordinates. The named tuple contains `u, v, ux, uy,
vx, vy` with rows indexed by `xpoints` and columns by `ypoints`. Both axes
default to the quadrature nodes. Coordinates must belong to the unit interval.
At interior knots the derivatives use the cell on the right.
"""
function velocity_fields(
    space::GalerkinSpace,
    y::AbstractVector{<:Real},
    xpoints::AbstractVector{<:Real}=space.points,
    ypoints::AbstractVector{<:Real}=xpoints,
)
    coefficients = checked_velocity(space, y)
    grid_x =
        xpoints === space.points ? space.basis :
        hermite_grid(space.mesh, checked_points(xpoints))
    grid_y =
        ypoints === xpoints ? grid_x :
        ypoints === space.points ? space.basis :
        hermite_grid(space.mesh, checked_points(ypoints))
    return evaluate_fields(space, coefficients, grid_x, grid_y)
end

"""
    velocity_l2(space, y)

Return the physical `L²` norm of finite modal coefficients `y`.
Throws `DimensionMismatch` when the coefficients do not match `space`.
"""
velocity_l2(space::GalerkinSpace, y::AbstractVector{<:Real}) =
    norm(checked_velocity(space, y))

"""
    gradient_l2(space, y)

Return the `L²` norm of the physical gradient of finite modal coefficients
`y`. Throws `DimensionMismatch` when the coefficients do not match `space`.
"""
function gradient_l2(space::GalerkinSpace, y::AbstractVector{<:Real})
    coefficients = checked_velocity(space, y)
    return sqrt(dot(space.rates, abs2.(coefficients)) / space.viscosity)
end

function convection_unchecked(space, y)
    u, v, ux, uy, vx, vy = evaluate_fields(space, y, space.basis, space.basis)
    return space.modes' * velocity_load(space, u .* ux .+ v .* uy, u .* vx .+ v .* vy)
end

"""
    convection(space, y)

Assemble the projected advective convection `B_h(y, y)` in modal coordinates.
The velocity vector must be finite and match `space`.
"""
convection(space::GalerkinSpace, y::AbstractVector{<:Real}) =
    convection_unchecked(space, checked_velocity(space, y))

function validate_variant(variant)
    variant in (:LRIa, :LRIb) || throw(ArgumentError("variant must be :LRIa or :LRIb"))
    return variant
end

function step_weights(space, dt)
    return exp.(-dt .* space.rates), -expm1.(-2dt .* space.rates)
end

function eliminate(stage, force, scalar, damping, beta, variant)
    weighted = beta .* force
    denominator = damping + dot(weighted, weighted)
    # For LRIb, (B_h(w,w),w) = 0. Evaluating this cancellation in
    # floating point can overwhelm a small scalar on restart.
    numerator = variant === :LRIa ? scalar + dot(weighted, stage) : scalar
    if !isfinite(denominator) || !isfinite(numerator)
        # A late restart can overflow the squared norm, while the velocity
        # correction is still representable. Round only after that product.
        all(isfinite, force) && isfinite(damping) ||
            error("The SAV force or damping exceeds Float64 range")
        wide = BigFloat(beta) .* force
        rhs = variant === :LRIa ? scalar + dot(wide, stage) : scalar
        s = rhs / (damping + dot(wide, wide))
        return Float64(s), Float64.(stage .- s .* wide)
    end
    s = numerator / denominator
    return s, stage .- s .* weighted
end

function advance(space, y, scalar, filter, dissipation, dt, next_time, decay_time, variant)
    stage = filter .* y
    force =
        variant === :LRIa ? filter .* convection_unchecked(space, y) :
        convection_unchecked(space, stage)
    # A short restart step can offset underflow of the scalar reference.
    exponent = next_time / decay_time
    beta = exponent > -log(floatmin(Float64)) ?
           exp(log(dt) + exponent) : dt / exp(-exponent)
    isfinite(beta) || throw(ArgumentError("the SAV step factor exceeds Float64 range"))
    next_scalar, next_y = eliminate(stage, force, scalar, 1 + dt / decay_time, beta, variant)

    increment = dot(next_y, next_y) + next_scalar^2 - (dot(y, y) + scalar^2)
    residual =
        increment +
            dot(dissipation, abs2.(y)) +
            sum(abs2, next_y - stage) +
            (next_scalar - scalar)^2 +
            2(dt / decay_time) * next_scalar^2
    all(isfinite, next_y) && isfinite(next_scalar) && isfinite(residual) ||
        error("The SAV update or its energy balance exceeds Float64 range")
    return (;
        velocity=next_y,
        scalar=next_scalar,
        energy_residual=residual,
        energy_increment=increment,
    )
end

"""
    sav_step(space, y, scalar, previous_time, next_time; decay_time, variant=:LRIa)

Advance one LRI-SAV step from finite modal coefficients and a finite scalar.
The times must be finite with `0 ≤ previous_time < next_time`. The positive
`decay_time` is the denominator of the exponential scalar reference.
Return the new `velocity`, `scalar`, signed `energy_residual` and
`energy_increment`. The inputs are preserved. Invalid data raise
`ArgumentError` or `DimensionMismatch`.
"""
function sav_step(
    space::GalerkinSpace,
    y::AbstractVector{<:Real},
    scalar::Real,
    previous_time::Real,
    next_time::Real;
    decay_time::Real,
    variant::Symbol=:LRIa,
)
    validate_variant(variant)
    t0, t1 = Float64(previous_time), Float64(next_time)
    0 <= t0 < t1 && isfinite(t1) ||
        throw(ArgumentError("times must be finite with 0 ≤ previous_time < next_time"))
    T = positive_float(decay_time, "decay_time")
    s = Float64(scalar)
    isfinite(s) || throw(ArgumentError("the scalar must be finite"))
    dt = t1 - t0
    filter, dissipation = step_weights(space, dt)
    return advance(
        space,
        checked_velocity(space, y),
        s,
        filter,
        dissipation,
        dt,
        t1,
        T,
        variant,
    )
end

"""
    solve(space, initial, time_grid; variant=:LRIa, initial_scalar=1.0, decay_time=nothing)

Advance on a finite, strictly increasing grid with at least two nonnegative
nodes. `initial` and `initial_scalar` are the state at the first grid point.
If omitted, `decay_time` is the last grid time. A positive supplied value
supports restarts with the original scalar reference. Return `times`,
`velocities` as columns of modal coefficients, `scalars`, and one signed
`energy_residuals` and `energy_increments` entry per step. Supports both
`:LRIa` and `:LRIb`. Invalid data raise `ArgumentError` or
`DimensionMismatch`.
"""
function solve(
    space::GalerkinSpace,
    initial::AbstractVector{<:Real},
    time_grid::AbstractVector{<:Real};
    variant::Symbol=:LRIa,
    initial_scalar::Real=1.0,
    decay_time::Union{Nothing,Real}=nothing,
)
    validate_variant(variant)
    times = Float64[value for value in time_grid]
    length(times) >= 2 &&
        all(isfinite, times) &&
        first(times) >= 0 &&
        all(>(0), diff(times)) || throw(
        ArgumentError(
            "the time grid must contain at least two finite, strictly increasing nonnegative nodes",
        ),
    )
    T = positive_float(isnothing(decay_time) ? last(times) : decay_time, "decay_time")
    y = checked_velocity(space, initial)
    scalar = Float64(initial_scalar)
    isfinite(scalar) || throw(ArgumentError("the initial scalar must be finite"))

    velocities = Matrix{Float64}(undef, length(y), length(times))
    scalars = Vector{Float64}(undef, length(times))
    energy_residuals = Vector{Float64}(undef, length(times) - 1)
    energy_increments = similar(energy_residuals)
    velocities[:, 1] = y
    scalars[1] = scalar
    dt = times[2] - times[1]
    filter, dissipation = step_weights(space, dt)
    for n = 2:length(times)
        next_dt = times[n] - times[n-1]
        if next_dt != dt
            dt = next_dt
            filter, dissipation = step_weights(space, dt)
        end
        result = advance(space, y, scalar, filter, dissipation, dt, times[n], T, variant)
        y, scalar = result.velocity, result.scalar
        velocities[:, n] = y
        scalars[n] = scalar
        energy_residuals[n-1] = result.energy_residual
        energy_increments[n-1] = result.energy_increment
    end
    return (; times, velocities, scalars, energy_residuals, energy_increments)
end

end
