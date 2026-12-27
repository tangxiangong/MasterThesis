using GradedCNSAV, Gridap, LinearAlgebra, Test
BLAS.set_num_threads(1)
@testset "Gridap weak equations" for pair in (:TH,:SV)
    model = square_mesh(4;pair)
    @test num_cells(Triangulation(model)) == (pair == :TH ? 32 : 96)
    fe = discretize(model,x->32initial_velocity(x);pair)
    t = graded_grid(9)
    @test t[2] == t[3]-t[2]
    @test t[end] == 1 && all(>(0),diff(t))
    function trace(method)
        values = []
        r = evolve(fe,t;ν=0.7,γ=1.3,method,observe=(n,time,u,s,Q,Σ,D)->push!(values,(u,s)))
        @test r.eta_E < 1e-12
        values
    end
    fast = evolve(fe,graded_grid(32,1);method=:endpoint,reuse_fraction=0.08)
    direct = evolve(fe,graded_grid(32,1);method=:endpoint)
    @test sqrt(l2sq(fe,fast.u-direct.u)) < 1e-11
    tclose = [0.0,0.1,0.2,0.4,0.604,0.813]
    fast = evolve(fe,tclose;method=:endpoint,reuse_fraction=0.08)
    direct = evolve(fe,tclose;method=:endpoint)
    @test sqrt(l2sq(fe,fast.u-direct.u)) < 1e-11
    @test abs(fast.s-direct.s) < 1e-12
    B = fe.mixed[fe.nv+1:end,1:fe.nv]
    @test norm(B*fe.u) < 1e-12
    for ((a,s),(b,z),(c,r)) in zip(trace(:elimination),trace(:coupled),trace(:endpoint))
        @test sqrt(l2sq(fe,a-c)) < 1e-11
        @test abs(s-r) < 1e-12
        @test sqrt(l2sq(fe,a-b)) < 1e-11
        @test abs(s-z) < 1e-12
        @test norm(B*a) < 1e-12
    end
end

module CNSAVExperiments
include(joinpath(@__DIR__,"..","experiments.jl"))
end

@testset "Independent result directories and interrupted writes" begin
    original = CNSAVExperiments.out
    mktempdir() do root
        directory = joinpath(root,"separate")
        path = joinpath(directory,"trial.csv")
        CNSAVExperiments.table("trial","step,value";directory) do row
            row(1,0.5)
        end
        @test read(path,String) == "step,value\n1,0.5\n"
        @test_throws ErrorException CNSAVExperiments.table("trial","step,value";directory) do row
            row(1,0.25)
            error("interrupted trial")
        end
        @test readdir(directory) == ["trial.csv"]
        @test read(path,String) == "step,value\n1,0.5\n"
        @test CNSAVExperiments.out == original
    end
end

@testset "Experiment selection and spatial reference changes" begin
    @test length(CNSAVExperiments.coupling_groups(String[])) == 6
    @test CNSAVExperiments.coupling_groups(["SV","64"]) == ((:SV,64),)
    @test_throws ArgumentError CNSAVExperiments.coupling_groups(["SV"])
    @test_throws ArgumentError CNSAVExperiments.coupling_groups(["SV","0"])
    @test CNSAVExperiments.spatial_error_change([0.03,0.01,0.04],2,3:2) ≈ 0.07
    @test CNSAVExperiments.spatial_error_change([0.01,0.02,0.05,0.04,0.02],2,3:4) ≈ 0.09
    fe = discretize(square_mesh(2))
    a = (;us=[fe.u,3fe.u,2fe.u])
    b = (;us=[fe.u,-fe.u,fe.u])
    final,largest = CNSAVExperiments.distances(fe,a,b)
    @test final ≈ sqrt(l2sq(fe,fe.u))
    @test largest ≈ 4final
    @test a.us[2] == 3fe.u && b.us[2] == -fe.u
    @test_throws ArgumentError CNSAVExperiments.distances(fe,a,(;us=b.us[1:2]))
end

@testset "History diagnostics" for pair in (:TH,:SV)
    fe = discretize(square_mesh(3;pair);pair)
    t = graded_grid(5)
    ks = diff(t)
    result = CNSAVExperiments.history_diagnostics(fe,t)
    lattices = CNSAVExperiments.HistoryLattices(fe)
    maximum_sample(fe,y) = CNSAVExperiments.accelerated_maxsq(fe,y,lattices)
    accelerated = CNSAVExperiments.history_diagnostics(fe,t;maximum_sample)
    @test isapprox(result.Gamma_hat_h,accelerated.Gamma_hat_h;rtol=2e-13)
    @test isapprox(result.sampling_change,accelerated.sampling_change;atol=2e-13)
    @test maximum_sample(fe,zero(fe.u)) == (0.0,0.0)
    us = CNSAVExperiments.series(fe,t,1;method=:endpoint).us
    for u in us
        sampled,change = CNSAVExperiments.resolved_maxsq(fe,u)
        fast,fast_change = maximum_sample(fe,u)
        @test isapprox(fast,sampled;rtol=2e-13)
        @test isapprox(fast_change,change;atol=2e-13)
    end
    predictors = [n ≤ 2 ? us[n] : us[n]+ks[n]/(2ks[n-1])*(us[n]-us[n-1])
                  for n in eachindex(ks)]
    @test result.tau == maximum(ks)
    @test result.Lambda_h ≈ sum(ks[n]*dot(predictors[n],fe.stiff,predictors[n]) for n in 3:5)

    function history_weight(y)
        dy = ∇(velocity(fe,y))
        fourth_power(d) = (d⊙d)^2
        grad4 = sum(∫(fourth_power ∘ dy)*fe.dx)^(1/4)
        maxsq = CNSAVExperiments.sampled_maxsq(fe,y,64)
        (sqrt(maxsq)+grad4)^2
    end
    expected = sum(k*history_weight(y) for (k,y) in zip(ks,predictors))
    @test isapprox(result.Gamma_hat_h,expected;rtol=2e-3)
    @test 0 ≤ result.sampling_change < 1e-3

    y0 = velocity(fe,fe.u)
    load = assemble_vector(v->∫(GradedCNSAV.skew_density(y0,v))*fe.dx,fe.V)
    B = fe.mixed[fe.nv+1:end,1:fe.nv]
    Z = nullspace(Matrix(B))
    projected = Z*((Z'*fe.mass*Z)\(Z'*load))
    @test result.delta_G1_sq ≈ ks[1]*l2sq(fe,projected)

    startup = CNSAVExperiments.history_diagnostics(fe,graded_grid(2))
    @test startup.Lambda_h == 0
    @test startup.Gamma_hat_h > 0
    @test startup.delta_G1_sq ≈ 0.5*l2sq(fe,projected)
end

@testset "Mesh and parameter contracts" begin
    @test_throws ArgumentError graded_grid(1)
    @test_throws ArgumentError graded_grid(4,Inf)
    @test_throws ArgumentError graded_grid(4;T=0.0)
    @test_throws ArgumentError square_mesh(4;pair=:unknown)
    square = square_mesh(4)
    cells = Gridap.Geometry.get_cell_coordinates(Triangulation(square))
    for i in 0:3, j in 0:3
        sw,ne = Point(i/4,j/4),Point((i+1)/4,(j+1)/4)
        @test count(triangle->sw in triangle && ne in triangle,cells) == 2
    end
end

@testset "Convection tensor orientation" begin
    Ω = Triangulation(square_mesh(2))
    dx = Measure(Ω,6)
    y = CellField(x->VectorValue(x[2],0.0),Ω)
    v = CellField(x->VectorValue(x[1]*x[2],0.0),Ω)
    # The first advective derivative vanishes; the second integrand is -y_coord^3/2.
    @test sum(∫(GradedCNSAV.skew_density(y,v))*dx) ≈ -1/8
end

@testset "Large finite SAV factors" begin
    # The exponential is finite but its square would overflow even for
    # an exactly zero convection load.
    fe = discretize(square_mesh(2),x->VectorValue(0.0,0.0))
    for method in (:elimination,:endpoint,:coupled)
        r = evolve(fe,[0.0,0.5,1.0];method,γ=400.0,
                   observe_pressure=(n,a,b,p)->(@test iszero(p)))
        @test iszero(r.u)
        @test r.s ≈ 1/201^2 rtol=1e-12
        @test max(r.eta_E,r.eta_C) < 1e-12
    end
    for (γ,ga,gd) in ((400.0,0.3,0.5),(390.0,0.0,1e-20),(350.0,-0.2,1e12))
        c,β,s = 0.25,exp(γ),0.25
        Σ,w,βΣ = GradedCNSAV.stage_coefficients(s,c,γ,β,ga,gd)
        ρ = BigFloat(c)*β
        ref = (s+ρ*ga)/(1+c*γ+ρ^2*gd)
        @test Σ ≈ Float64(ref) rtol=1e-13 atol=nextfloat(0.0)
        @test w ≈ Float64(ρ*ref) rtol=1e-13
        @test βΣ ≈ Float64(β*ref) rtol=1e-13
    end
end

@testset "Velocity loads and discrete pressure gradients" for pair in (:TH,:SV)
    fe = discretize(square_mesh(3;pair);pair)
    t = [0.0,0.025,0.05,0.11,0.16]
    @test assemble_velocity_load(fe,velocity(fe,fe.u)) ≈ fe.mass*fe.u
    # The affine pressure x-2y belongs to both pressure spaces modulo a constant.
    gradp = assemble_velocity_load(fe,x->VectorValue(1.0,-2.0);degree=8)
    @test length(gradp)==fe.nv && norm(gradp)>0
    @test abs(dot(gradp,fe.u)) < 1e-12
    if pair == :SV
        # Exact divergence freedom also removes ∇(x²y), outside the pressure space.
        cubic_gradient = assemble_velocity_load(fe,x->VectorValue(2*x[1]*x[2],x[1]^2))
        @test abs(dot(cubic_gradient,fe.u)) < 1e-12
    end
    @test_throws ArgumentError assemble_velocity_load(fe,initial_velocity;degree=0)
    @test_throws DimensionMismatch evolve(fe,t;average_load=(a,b)->zeros(fe.nv+1))
    @test_throws ArgumentError evolve(fe,t;average_load=(a,b)->zeros(fe.nv,1))
    @test_throws ArgumentError evolve(fe,t;average_load=(a,b)->fill(NaN,fe.nv))
    for method in (:elimination,:endpoint,:coupled)
        old = evolve(fe,t;method,subdivisions=2)
        @test keys(old) == (:u,:s,:tau,:eta_E,:eta_C,:Gplus)
        zero_load = zeros(fe.nv)
        zero_run = evolve(fe,t;method,subdivisions=2,average_load=(a,b)->zero_load)
        @test all(k->old[k]==zero_run[k],keys(old))
        @test iszero(zero_run.work) && iszero(zero_load)
        gradient = evolve(fe,t;method,subdivisions=2,average_load=(a,b)->(a+b)/2*gradp)
        @test sqrt(l2sq(fe,gradient.u-old.u)) < 1e-11
        @test abs(gradient.s-old.s) < 1e-12
        @test abs(gradient.work) < 1e-12
        @test max(gradient.eta_E,gradient.eta_C) < 1e-11
    end
end

@testset "Forced stages, subintervals and work" for pair in (:TH,:SV)
    projected = discretize(square_mesh(3;pair);pair)
    z = 6 * projected.u / sqrt(l2sq(projected,projected.u))
    fe = merge(projected,(;u=zero(z)))
    B = fe.mixed[fe.nv+1:end,1:fe.nv]
    Mz, Kz = fe.mass*z, fe.stiff*z
    Z = velocity(fe,z)
    # Independent integration by parts form, including the TH divergence term.
    g = assemble_vector(v->∫((Z⋅∇(Z))⋅v + 0.5*(∇⋅Z)*(Z⋅v))*fe.dx,fe.V)
    @test norm(g)>0 && abs(dot(g,z)) < 1e-12*norm(g)*norm(z)
    ν,γ = 0.7,1.25
    parents = [0.0,1/16,3/16,1/4]
    nodes = [0.0,1/32,1/16,1/8,3/16,7/32,1/4]
    intervals = collect(zip(nodes[1:end-1],nodes[2:end]))
    # Piecewise constant loads give the exact discrete response uⁿ=tₙ z.
    # The predictor and stage are collinear, so only damping changes S.
    expected = NamedTuple[]
    scalar = 1.0
    for (n,(a,b)) in enumerate(intervals)
        k = b-a
        time = n<=2 ? b : (a+b)/2
        predictor = n<=2 ? a : time
        Σ = scalar/(1+γ*(time-a))
        scalar -= k*γ*Σ
        load = Mz + ν*time*Kz + exp(γ*time)*Σ*predictor^2*g
        work = 2k*(time*dot(z,Mz)+ν*time^2*dot(z,Kz))
        push!(expected,(;time,scalar,Σ,load,work))
    end
    function forced_trace(method)
        calls = Tuple{Float64,Float64}[]
        states = NamedTuple[]
        loads = [copy(r.load) for r in expected]
        function average_load(a,b)
            push!(calls,(a,b))
            loads[length(calls)]
        end
        function observe(n,t,u,s,Q,Σ,D)
            e = expected[n]
            @test length(calls)==n && calls[n]==intervals[n] && t==nodes[n+1]
            @test sqrt(l2sq(fe,u-t*z)) < 1e-10
            @test sqrt(l2sq(fe,Q-e.time*z)) < 1e-10
            @test abs(s-e.scalar) < 1e-10 && abs(Σ-e.Σ) < 1e-10
            @test max(norm(B*u,Inf),norm(B*Q,Inf)) < 1e-11
            H = l2sq(fe,u)+s^2
            Hprev = n==1 ? 1.0 : states[end].H
            @test D>=0 && isapprox(H-Hprev+D,e.work;atol=1e-10,rtol=1e-11)
            push!(states,(;u,s,H,D))
        end
        r = evolve(fe,parents;ν,γ,method,subdivisions=2,average_load,observe)
        @test calls==intervals && length(states)==length(expected)
        @test all(i->loads[i]==expected[i].load,eachindex(loads))
        @test r.work ≈ sum(e.work for e in expected)
        @test r.sum_D ≈ sum(x.D for x in states)
        @test r.work>0 && r.Gplus>0 && last(states).H>1
        @test max(r.eta_E,r.eta_C) < 1e-11
        states
    end
    traces = map(forced_trace,(:elimination,:endpoint,:coupled))
    for (a,b,c) in zip(traces...)
        for other in (b,c)
            @test sqrt(l2sq(fe,a.u-other.u)) < 1e-10
            @test abs(a.s-other.s) < 1e-10
        end
    end
end

include(joinpath(@__DIR__,"..","forced_study.jl"))

@testset "Exact weak forcing and its time average" for pair in (:TH,:SV)
    data = ForcedStudy.setup(pair)
    @test iszero(data.fe.u)
    @test data.stats.z_l2_sq ≈ 19/15
    @test data.stats.z_grad_sq ≈ 99
    @test data.stats.z_div_l2 < 1e-10
    @test data.stats.projection_error < 1e-10
    β = ForcedStudy.EXPONENT
    # The integrated load telescopes over a nonuniform partition starting at zero.
    nodes = [0.0,1e-7,0.007,0.09,0.27,1.0]
    total = sum((b-a)*ForcedStudy.mean_force(data,a,b)
                for (a,b) in zip(nodes[1:end-1],nodes[2:end]))
    @test total ≈ data.Mz + data.Kz/(β+1) + data.g/(2β+1)
    @test ForcedStudy.power_slope(prevfloat(1.0),1.0,β) ≈ β

    # Compare the actual weak forcing on a shortened grid with the original γ.
    t = [0.0,0.01,0.02,0.05]
    force(a,b) = ForcedStudy.mean_force(data,a,b)
    coupled = evolve(data.fe,t;method=:coupled,average_load=force)
    @test coupled.work > 0 && max(coupled.eta_E,coupled.eta_C) < 1e-11
    for method in (:elimination,:endpoint)
        result = evolve(data.fe,t;method,average_load=force)
        @test sqrt(l2sq(data.fe,result.u-coupled.u)) < 1e-11
        @test abs(result.s-coupled.s) < 1e-11
        @test result.work ≈ coupled.work
        @test max(result.eta_E,result.eta_C) < 1e-11
    end
end

@testset "Physical pressure on Euler and CN substeps" for pair in (:TH,:SV)
    fe = discretize(square_mesh(3;pair), x->25initial_velocity(x);pair)
    grad = assemble_velocity_load(fe,x->VectorValue(1.0,-2.0))
    phi = CellField(x->x[1]-2x[2]+0.5,fe.Ω)
    @test_throws DimensionMismatch pressure(fe,Float64[])
    times = [0.0,0.0625,0.1875,0.25]
    nodes = [0.0,1/32,1/16,1/8,3/16,7/32,1/4]
    function record(method,force)
        history = Vector{Float64}[]
        previous = older = fe.u
        function store_pressure(n,a,b,p)
            @test n==length(history)+1 && a==nodes[n] && b==nodes[n+1]
            @test abs(sum(∫(pressure(fe,p))*fe.dx)) < 1e-11
            push!(history,p)
        end
        function check_momentum(n,time,u,s,Q,Σ,D)
            k = time-nodes[n]
            c = n<=2 ? time : time-k/2
            y = velocity(fe,n<=2 ? previous :
                previous+k/(2*(nodes[n]-nodes[n-1]))*(previous-older))
            # Test the unscaled physical equation on all velocity basis
            # functions, including those outside the divergence kernel.
            p = pressure(fe,history[n])
            conv = (y⋅∇(y)) + 0.5*(∇⋅y)*y
            term = assemble_vector(v->∫(exp(c)*Σ*(conv⋅v)-p*(∇⋅v))*fe.dx,fe.V)
            rhs = isnothing(force) ? zero(u) : force(nodes[n],time)
            @test norm(fe.mass*((u-previous)/k)+fe.stiff*Q+term-rhs,Inf) < 1e-10
            older,previous = previous,u
        end
        evolve(fe,times;method,subdivisions=2,average_load=force,
               observe_pressure=store_pressure,observe=check_momentum)
        @test length(history)==6
        history
    end
    base = record(:endpoint,nothing)
    @test any(p->norm(p)>1e-5,base)
    for method in (:elimination,:endpoint,:coupled)
        plain = record(method,nothing)
        shifted = record(method,(a,b)->(a+b)/2*grad)
        integral = zero(first(plain))
        for n in eachindex(plain)
            a,b = nodes[n],nodes[n+1]
            @test norm(plain[n]-base[n]) < 1e-9
            dp = shifted[n]-plain[n]
            err = pressure(fe,dp) - (a+b)/2*phi
            @test sqrt(sum(∫(err*err)*fe.dx)) < 1e-10
            integral .+= (b-a) .* dp
            err = pressure(fe,integral) - b^2/2*phi
            @test sqrt(sum(∫(err*err)*fe.dx)) < 1e-10
        end
    end
end
