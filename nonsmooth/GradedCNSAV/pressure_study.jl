"""
Interval-mean and time-integrated pressure errors for two exact solutions.
Run with --generate or --verify, followed by an optional output directory.
"""
module PressureStudy

using GradedCNSAV, Gridap, LinearAlgebra
include("forced_study.jl")

const NAME = "pressure"
const MESHES = (4,8,12,16)
const COLUMNS = (:study,:pair,:m,:N,:h,:tau,:mean_error,:mean_order,:primitive_error,
                 :primitive_order,:mid_error,:mid_order,:max_velocity_error,:gauge_error,:eta_E,:eta_C)

# Both pressures have zero spatial mean and the factor t^(-1/4).
affine(x) = x[1] - 2x[2] + 0.5
cubic(x) = x[1]^2 * x[2] - 1/6
singular_average(a,b) = ForcedStudy.power_slope(a,b,3/4)/(3/4)

function measure(fe, t, shape, force, exact)
    phi = CellField(shape,fe.Ω)
    cumulative = zeros(num_free_dofs(fe.P))
    mean_sq = primitive_error = mid_error = max_velocity_error = gauge_error = 0.0
    function inspect_pressure(n,a,b,p)
        field = pressure(fe,p)
        gauge_error = max(gauge_error,abs(sum(∫(field)*fe.dx)))
        diff = field - singular_average(a,b)*phi
        mean_sq += (b-a)*sum(∫(diff*diff)*fe.dx)
        # Half of the current constant pressure increment, plus all previous ones.
        mid = (a+b)/2
        diff = pressure(fe,cumulative + (mid-a)*p) - (4/3*mid^(3/4))*phi
        mid_error = max(mid_error,sqrt(sum(∫(diff*diff)*fe.dx)))
        cumulative .+= (b-a) .* p
        # Evaluate the primitive directly at b, independently of the averaging routine.
        diff = pressure(fe,cumulative) - (4/3*b^(3/4))*phi
        primitive_error = max(primitive_error,sqrt(sum(∫(diff*diff)*fe.dx)))
    end
    function inspect_velocity(n,time,u,s,Q,Σ,D)
        max_velocity_error = max(max_velocity_error,sqrt(l2sq(fe,u-exact(time))))
    end
    r = evolve(fe,t;method=:endpoint,average_load=force,
               observe_pressure=inspect_pressure,observe=inspect_velocity)
    (; tau=r.tau, mean_error=sqrt(mean_sq), primitive_error, mid_error,
       max_velocity_error, gauge_error, r.eta_E, r.eta_C)
end

function order(prev,row,key,scale)
    isnothing(prev) ? missing : log(prev[key]/row[key])/log(prev[scale]/row[scale])
end

function record!(rows,study,pair,m,N,result,prev)
    scale = study == :time ? :tau : :h
    row = (;study,pair,m,N,h=sqrt(2)/m,result...)
    mo = order(prev,row,:mean_error,scale)
    po = order(prev,row,:primitive_error,scale)
    io = order(prev,row,:mid_error,scale)
    push!(rows,(;row...,mean_order=mo,primitive_order=po,mid_order=io))
    last(rows)
end

function generate()
    rows = NamedTuple[]
    for pair in (:TH,:SV)
        data = ForcedStudy.setup(pair)
        g = assemble_velocity_load(data.fe,x->VectorValue(1.0,-2.0))
        mean_load(a,b) = ForcedStudy.mean_force(data,a,b) + singular_average(a,b)*g
        prev = nothing
        for N in ForcedStudy.STEPS
            @info "Temporal pressure comparison" pair N
            t = graded_grid(N,5)
            result = measure(data.fe,t,affine,mean_load,x->x^ForcedStudy.EXPONENT*data.z)
            prev = record!(rows,:time,pair,ForcedStudy.CELLS,N,result,prev)
        end
        prev = nothing
        for m in MESHES
            @info "Spatial pressure comparison" pair m
            fe = discretize(square_mesh(m;pair),x->VectorValue(0.0,0.0);pair)
            grad = assemble_velocity_load(fe,x->VectorValue(2*x[1]*x[2],x[1]^2))
            result = measure(fe,graded_grid(16,5),cubic,
                             (a,b)->singular_average(a,b)*grad,x->fe.u)
            prev = record!(rows,:space,pair,m,16,result,prev)
        end
    end
    rows
end

function validate(rows)
    @assert length(rows) == 2*(length(ForcedStudy.STEPS)+length(MESHES))
    for pair in (:TH,:SV), study in (:time,:space)
        prev = nothing
        for level in (study == :time ? ForcedStudy.STEPS : MESHES)
            m,N = study == :time ? (ForcedStudy.CELLS,level) : (level,16)
            row = only(x for x in rows if (x.study,x.pair,x.m,x.N)==(study,pair,m,N))
            @assert row.h ≈ sqrt(2)/m && row.tau ≈ maximum(diff(graded_grid(N,5)))
            @assert 0 < row.primitive_error <= row.mean_error < Inf
            @assert 0 < row.mid_error < Inf
            @assert 0 <= row.max_velocity_error < Inf
            @assert 0 <= row.gauge_error < 1e-9
            @assert 0 <= min(row.eta_E,row.eta_C) && max(row.eta_E,row.eta_C) < 1e-11
            if study == :space && pair == :SV
                @assert row.max_velocity_error < 1e-10
            end
            for (key,q) in ((:mean_error,:mean_order),(:primitive_error,:primitive_order),
                            (:mid_error,:mid_order))
                if isnothing(prev)
                    @assert ismissing(row[q])
                else
                    @assert row[q] ≈ order(prev,row,key,study == :time ? :tau : :h)
                end
            end
            prev = row
        end
    end
end

function parse_value(k,x)
    k in (:study,:pair) && return Symbol(x)
    k in (:m,:N) && return parse(Int,x)
    isempty(x) && k in (:mean_order,:primitive_order,:mid_order) && return missing
    parse(Float64,x)
end

function run_study(args)
    1 <= length(args) <= 2 && first(args) in ("--generate","--verify") ||
        throw(ArgumentError("Usage: pressure_study.jl --generate|--verify [directory]"))
    directory = length(args)==2 ? abspath(args[2]) : ForcedStudy.out
    path = joinpath(directory,NAME * ".csv")
    if first(args) == "--generate"
        rows = generate()
        validate(rows)
        ForcedStudy.table(NAME,join(COLUMNS,',');directory) do row
            for r in rows
                row((ismissing(r[k]) ? "" : r[k] for k in COLUMNS)...)
            end
        end
    end
    rows = open(path) do io
        @assert readline(io) == join(COLUMNS,',')
        map(readlines(io)) do line
            cells = Tuple(split(line,',';keepempty=true))
            @assert length(cells)==length(COLUMNS)
            NamedTuple{COLUMNS}(map(parse_value,COLUMNS,cells))
        end
    end
    validate(rows)
    @info "Verified interval and integrated pressure errors" path rows=length(rows)
end

end

if abspath(PROGRAM_FILE) == @__FILE__
    PressureStudy.run_study(ARGS)
end
