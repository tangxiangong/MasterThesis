using Gridap.Arrays: array_cache, getindex!

# Reuse the reference points and Bernstein weights on every affine triangle.
struct HistoryLattices{P}
    interpolation_points::P
    weights::Dict{Int,Vector{NTuple{6,Float64}}}
end

function HistoryLattices(fe)
    points = [
        Point(0.0,0.0), Point(1.0,0.0), Point(0.0,1.0),
        Point(0.5,0.0), Point(0.0,0.5), Point(0.5,0.5),
    ]
    cell_points = CellPoint(fill(points,num_cells(fe.Ω)),fe.Ω,ReferenceDomain())
    HistoryLattices(cell_points,Dict{Int,Vector{NTuple{6,Float64}}}())
end

function lattice_weights(lattices, subdivision)
    get!(lattices.weights,subdivision) do
        map([(i,j) for i in 0:subdivision for j in 0:(subdivision-i)]) do (i,j)
            x,y = i/subdivision,j/subdivision
            z = 1-x-y
            (z*z,x*x,y*y,2z*x,2z*y,2x*y)
        end
    end
end

function bernstein_points(fe,u,lattices)
    values = velocity(fe,u)(lattices.interpolation_points)
    cache = array_cache(values)
    controls = Vector{NTuple{6,VectorValue{2,Float64}}}(undef,length(values))
    bounds = Vector{Float64}(undef,length(values))
    node_max = 0.0
    for cell in eachindex(values)
        p = getindex!(cache,values,cell)
        a,b,c,ab,ac,bc = p
        # Recover each edge control point from the true midpoint value.
        coefficients = (a,b,c,2ab-(a+b)/2,2ac-(a+c)/2,2bc-(b+c)/2)
        controls[cell] = coefficients
        bounds[cell] = maximum(v->v⋅v,coefficients)
        node_max = max(node_max,maximum(v->v⋅v,p))
    end
    controls,bounds,node_max
end

function lattice_maxsq(controls,bounds,weights,node_max)
    best = node_max
    @inbounds for cell in eachindex(controls)
        # Bernstein basis weights are nonnegative and sum to one.
        # Allow a roundoff margin when comparing the upper bound to the best sample.
        bounds[cell] < (1-64eps(Float64))*best && continue
        a,b,c,ab,ac,bc = controls[cell]
        for (wa,wb,wc,wab,wac,wbc) in weights
            v = wa*a + wb*b + wc*c + wab*ab + wac*ac + wbc*bc
            best = max(best,v⋅v)
        end
    end
    best
end

function accelerated_maxsq(fe,u,lattices)
    controls,bounds,node_max = bernstein_points(fe,u,lattices)
    upper = maximum(bounds)
    isfinite(upper) || error("Nonfinite quadratic velocity bound")
    iszero(upper) && return 0.0,0.0
    subdiv = 4
    coarse = lattice_maxsq(controls,bounds,lattice_weights(lattices,subdiv),node_max)
    previous_change = Inf
    while true
        subdiv *= 2
        fine = lattice_maxsq(controls,bounds,lattice_weights(lattices,subdiv),coarse)
        change = abs(fine-coarse)/max(fine,floatmin())
        if max(change,previous_change) < 1e-3
            return fine,max(change,previous_change)
        end
        coarse,previous_change = fine,change
    end
end
