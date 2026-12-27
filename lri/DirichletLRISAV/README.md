# DirichletLRISAV

LRIa-SAV and LRIb-SAV for unforced incompressible flow on the no-slip unit square. The package uses clamped Hermite finite elements and needs Julia 1.13.5 or later with its standard library. Start Julia with this directory as the project.

```julia
using DirichletLRISAV
space = discretize(square_mesh(4))
initial = project_velocity(space, (x, y) ->
    (sinpi(x)^2 * sinpi(2y), -sinpi(2x) * sinpi(y)^2))
times = [0.0, 0.001, 0.008, 0.03, 0.2]
solution = solve(space, initial, times; variant=:LRIb)
step = sav_step(space, initial, 1.0, times[1], times[2]; decay_time=times[end])
fields = velocity_fields(space, solution.velocities[:, end])
```

Run these commands in sequence from the package directory. Wait for each Julia process to exit before launching the next one.

```sh
julia --startup-file=no --project=. -e 'using Pkg; Pkg.test()'
julia --startup-file=no --project=. experiments.jl --all
julia --startup-file=no --project=. verify_results.jl
julia --startup-file=no --project=. boundary_study.jl --generate
julia --startup-file=no --project=. boundary_study.jl --verify
```

The main refinement experiments write four CSVs to `results/`. Use `--temporal` or `--spatial` for one study. The spatial tables record both final times, 0.01 and 0.2. The time-refinement table includes a coarse 16-step diagnostic and refinements from 32 to 2048 steps. Both scripts accept an optional output or input directory. The reference time step is halved until the maximum sampled velocity difference is at most `2e-10` and the maximum sampled gradient difference is below `1e-8`. Verification checks the convergence rates, both SAV equations at the first step, and the energy diagnostics over all time steps.

The article reads all six numerical tables from the [results directory](results/). The solver computes the step factor before forming the weighted convection. On a late restart, if the scalar numerator or denominator overflows, it evaluates the scalar solve and velocity correction in higher precision, then returns both unknowns in Float64.

## First-step boundary comparison

[The boundary study](boundary_study.jl) uses the polynomial streamfunction in the appendix at its original amplitude and at 1000 times that amplitude. It fixes τ = 0.002 and T = 0.2 while increasing the number of cells per side through 4, 8, 16, 24 and 32. The two amplitudes share one eigendecomposition per mesh. Each trajectory has its own nonlinear reference.

[The resulting table](results/boundary_study.csv) compares LRIa, LRIb and the filtered first stage against the same-mesh Galerkin solution at τ. It reports both the gradient and mass errors, the gradient of each projected load, and two evaluations of the harmonic moment. The final two reference changes in each norm must each be at most 0.1% of the smallest error among the three comparisons. The checker imposes no monotonicity across meshes.

Both `--generate` and `--verify` accept an optional directory. Generation also checks the saved file. In the temporal table `peak_time` locates the largest velocity error and `shared_velocity_error` restricts sampling to every second time node.
