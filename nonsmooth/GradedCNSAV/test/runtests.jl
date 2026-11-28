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
