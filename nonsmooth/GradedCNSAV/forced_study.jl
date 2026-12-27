"""
Forced CN–SAV convergence against an exact weak solution on the unit square.
Run `julia --project=. forced_study.jl --generate [directory]` to compute and
check forced_study.csv, or use `--verify [directory]` to check saved rows.
Use `--singular [directory]` for the discontinuous, time-singular load.
Its references are checked by verify_results.jl.
"""
module ForcedStudy

include("experiments.jl")

const CELLS = 6
const GRADING = 5
const EXPONENT = 5 / 4
const STEPS = (16, 32, 64, 128, 256)
const NAME = "forced_study"
const COLUMNS = (
    :pair, :m, :N, :kappa, :beta, :delta, :tau, :z_l2_sq, :z_grad_sq, :z_div_l2,
    :projection_error, :Ev_max, :Es_max, :order_v, :order_s, :Ev_final, :Es_final,
    :energy_initial, :energy_final, :sum_D, :work, :exact_work, :work_error,
    :eta_E, :eta_C, :Gplus, :strong_sum, :effective_sum, :startup_jump, :final_h1_sq,
    :strong_defect,
)

# p(s)=(1-|s-1|)₊, P(s)=∫_{-∞}^s p. For B(X,Y)=∫₀¹ p(X-r)p(Y-r) dr,
# integrate the two constant pieces of p'(X-r) to obtain ∂₁B.
function hat_integral(s)
    s <= 0 && return 0.0
    s <= 1 && return s^2 / 2
    s <= 2 && return 1 - (2-s)^2 / 2
    1.0
end

function box_dx(X, Y)
    at(s) = hat_integral(Y - clamp(s, 0.0, 1.0))
    2 * at(X-1) - at(X) - at(X-2)
end

# ψ=B(3x,3y) is C¹ and supported on the closed unit square. Its rotated
# gradient vanishes on the boundary and is continuous piecewise quadratic.
# All break lines 3x, 3y, 3(x-y) ∈ ℤ follow edges of the m=6 SW–NE mesh.
# Thus z lies in both discrete kernels, also after the Alfeld split.
function profile(x)
    X, Y = 3 * x[1], 3 * x[2]
    VectorValue(3 * box_dx(Y, X), -3 * box_dx(X, Y))
end

# On 0≤r≤1 the autocorrelation of p is C(r)=2/3-r²+r³/2.
# ‖z‖² = 4∫₀¹(1-r) C(r) (-C''(r))dr = 19/15.
# ∫ B_XY² = 2∫₀¹(1-r)(2-3r)²dr = 3/2. The three translates in
# B_XX have disjoint unit strips with weights 1,-2,1, so ∫ B_XX² = 4.
# Consequently ‖∇z‖² = 3²(4+2⋅3/2+4) = 99.
const MASS_SQ = 19 / 15
const GRAD_SQ = 99.0
const EXACT_WORK = MASS_SQ + 2 * GRAD_SQ / (2 * EXPONENT + 1)

function setup(pair)
    projected = discretize(square_mesh(CELLS; pair), profile; pair, initial_degree=6)
    z = collect(get_free_dof_values(interpolate_everywhere(profile, projected.V)))
    projection_error = sqrt(l2sq(projected, z - projected.u))
    fe = merge(projected, (; u=zero(z)))
    Z = velocity(fe, z)
    div_z = ∇ ⋅ Z
    z_div_l2 = sqrt(sum(∫(div_z * div_z) * fe.dx))
    # For U=t^β z, p=0, the exact continuum load acts on v as
    # βt^(β-1)(z,v) + t^β(∇z,∇v) + t^(2β)((z⋅∇)z,v).
    # The weak Laplacian includes edge jumps. No elementwise strong
    # Laplacian or velocity projection of the force is used.
    Mz = fe.mass * z
    Kz = fe.stiff * z
    g = assemble_velocity_load(fe, Z ⋅ ∇(Z))
    @assert norm(g) > 0
    @assert abs(dot(g, z)) <= 1e-12 * norm(g) * norm(z)
    stats = (; z_l2_sq=dot(z, Mz), z_grad_sq=dot(z, Kz), z_div_l2, projection_error)
    (; fe, z, Mz, Kz, g, stats)
end

# Evaluate (b^p-a^p)/(b-a) without subtracting nearby powers.
function power_slope(a, b, p)
    iszero(a) && return b^(p-1)
    -b^p * expm1(p * log1p((a-b)/b)) / (b-a)
end

function mean_force(data, a, b)
    β = EXPONENT
    derivative = power_slope(a, b, β)
    linear = power_slope(a, b, β+1) / (β+1)
    quadratic = power_slope(a, b, 2β+1) / (2β+1)
    derivative .* data.Mz .+ linear .* data.Kz .+ quadratic .* data.g
end

# The jump is on mesh edges. Its normal component jumps too, so this
# load has a nonzero distributional divergence and a nonzero curl.
function singular_study(directory)
    m = 4
    for pair in EXPERIMENT_PAIRS
        fe = discretize(square_mesh(m;pair);pair,initial_degree=24)
        g = assemble_velocity_load(fe,x->x[2]<0.5 ? VectorValue(1.0,1.0) : VectorValue(0.0,0.0))
        mean(a,b) = (power_slope(a,b,3/4)/(3/4)) .* g
        run(t,q) = series(fe,t,q;method=:endpoint,average_load=mean)
        reference_study(run,fe,pair,m,GRADING,(32,64,128,256),"singular_$(pair)",2048;directory)
    end
end

rate(old, new, key) = log(old[key] / new[key]) / log(old.tau / new.tau)

function trial(data, pair, N, prev)
    t = graded_grid(N, GRADING)
    fe = data.fe
    Ev_max = Es_max = Ev_final = Es_final = 0.0
    old = older = fe.u
    old_s = 1.0
    strong_sum = effective_sum = startup_jump = final_h1_sq = strong_defect = 0.0
    function observe(n, time, u, s, Q, Σ, D)
        Ev_final = sqrt(l2sq(fe, u - time^EXPONENT * data.z))
        Es_final = abs(s - exp(-time))
        Ev_max = max(Ev_max, Ev_final)
        Es_max = max(Es_max, Es_final)
        # Assemble the effective momentum load independently of the velocity
        # difference and Stokes term. The TH divergence correction matters.
        k = time - t[n]
        c = n <= 2 ? time : (time+t[n])/2
        y = velocity(fe, n <= 2 ? old : old + k/(2*(t[n]-t[n-1])) * (old-older))
        g = assemble_vector(v->∫((y⋅∇(y))⋅v + 0.5*(∇⋅y)*(y⋅v))*fe.dx, fe.V)
        load = mixed_riesz(fe, mean_force(data,t[n],time) - (exp(c)*Σ)*g)
        AQ = mixed_riesz(fe, fe.stiff*Q)
        du = u - old
        ds = (s-old_s)^2/k
        strong_sum += l2sq(fe,du)/k + k*l2sq(fe,AQ) + ds
        effective_sum += k*l2sq(fe,load) + ds
        n <= 2 && (startup_jump += dot(du,fe.stiff,du))
        final_h1_sq = dot(u,fe.stiff,u)
        # The initial velocity is zero. Check every prefix, including both starts.
        defect = abs(strong_sum + final_h1_sq + startup_jump - effective_sum)
        strong_defect = max(strong_defect, defect / (1 + effective_sum))
        @assert effective_sum/2 <= strong_sum <= effective_sum
        older,old,old_s = old,u,s
    end
    r = evolve(data.fe, t; method=:endpoint, average_load=(a,b)->mean_force(data,a,b), observe)
    errors = (; r.tau, Ev_max, Es_max)
    order_v = isnothing(prev) ? missing : rate(prev, errors, :Ev_max)
    order_s = isnothing(prev) ? missing : rate(prev, errors, :Es_max)
    (; pair, m=CELLS, N, kappa=GRADING, beta=EXPONENT, delta=t[2], r.tau, data.stats...,
       Ev_max, Es_max, order_v, order_s, Ev_final, Es_final, energy_initial=1.0,
       energy_final=l2sq(data.fe, r.u)+r.s^2, r.sum_D, r.work, exact_work=EXACT_WORK,
       work_error=abs(r.work-EXACT_WORK), r.eta_E, r.eta_C, r.Gplus, strong_sum,
       effective_sum, startup_jump, final_h1_sq, strong_defect)
end

function validate(rows)
    @assert length(rows) == length(EXPERIMENT_PAIRS) * length(STEPS)
    for pair in EXPERIMENT_PAIRS
        prev = nothing
        for N in STEPS
            r = only(row for row in rows if (row.pair, row.N) == (pair, N))
            @assert keys(r) == COLUMNS
            @assert all(k -> k === :pair || ismissing(r[k]) || isfinite(r[k]), COLUMNS)
            @assert r.m == CELLS && r.kappa == GRADING && r.beta == EXPONENT
            t = graded_grid(N, GRADING)
            @assert r.delta ≈ t[2] && r.tau ≈ maximum(diff(t))
            @assert isapprox(r.z_l2_sq, MASS_SQ; rtol=1e-11)
            @assert isapprox(r.z_grad_sq, GRAD_SQ; rtol=1e-11)
            @assert 0 <= r.projection_error < 1e-10 && 0 <= r.z_div_l2 < 1e-10
            @assert 0 <= r.Ev_final <= r.Ev_max && 0 <= r.Es_final <= r.Es_max
            @assert min(r.Ev_max, r.Es_max) > 0
            if isnothing(prev)
                @assert ismissing(r.order_v) && ismissing(r.order_s)
            else
                @assert r.tau < prev.tau
                @assert r.order_v ≈ rate(prev, r, :Ev_max)
                @assert r.order_s ≈ rate(prev, r, :Es_max)
            end
            @assert r.energy_initial == 1 && r.energy_final >= 0 && r.sum_D > 0
            @assert !iszero(r.work)
            @assert r.exact_work ≈ r.z_l2_sq + 2 * r.z_grad_sq / (2 * r.beta + 1)
            @assert r.work_error ≈ abs(r.work-r.exact_work)
            balance = abs(r.energy_final + r.sum_D - r.energy_initial - r.work) / r.energy_initial
            @assert isapprox(r.eta_C, balance; atol=8eps(Float64))
            @assert 0 <= min(r.eta_E, r.eta_C) && max(r.eta_E, r.eta_C) < 1e-11
            @assert r.Gplus >= 0 && r.energy_final <= r.energy_initial * (1 + N * r.Gplus) + 1e-12
            @assert 0 < r.effective_sum/2 <= r.strong_sum <= r.effective_sum
            @assert min(r.startup_jump,r.final_h1_sq) > 0
            defect = abs(r.strong_sum + r.final_h1_sq + r.startup_jump - r.effective_sum)
            @assert 0 <= defect/(1 + r.effective_sum) <= r.strong_defect < 1e-11
            prev = r
        end
    end
    nothing
end

function generate(directory)
    rows = NamedTuple[]
    for pair in EXPERIMENT_PAIRS
        data = setup(pair)
        prev = nothing
        for N in STEPS
            @info "Forced CN–SAV" pair m=CELLS N
            prev = trial(data, pair, N, prev)
            push!(rows, prev)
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
    key === :pair && return Symbol(value)
    key in (:m, :N, :kappa) && return parse(Int, value)
    isempty(value) && key in (:order_v, :order_s) && return missing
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
    @info "Verified forced errors, rates and energy balances" path rows=length(rows)
end

function run_study(args)
    1 <= length(args) <= 2 && first(args) in ("--generate", "--verify", "--singular") ||
        throw(ArgumentError("Usage: forced_study.jl --generate|--verify|--singular [directory]"))
    directory = length(args) == 2 ? abspath(args[2]) : out
    first(args) == "--singular" && return singular_study(directory)
    first(args) == "--generate" && generate(directory)
    verify(directory)
end

end

if abspath(PROGRAM_FILE) == @__FILE__
    ForcedStudy.run_study(ARGS)
end
