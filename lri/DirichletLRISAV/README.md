# DirichletLRISAV

LRIa-SAV and LRIb-SAV for unforced incompressible flow on the no-slip unit square. The package uses clamped Hermite finite elements and needs Julia 1.10 or later with its standard library. Start Julia with this directory as the project.

```julia
using DirichletLRISAV
space = discretize(square_mesh(4); viscosity=0.05)
initial = project_velocity(space, (x, y) ->
    (sinpi(x)^2 * sinpi(2y), -sinpi(2x) * sinpi(y)^2))
times = [0.0, 0.001, 0.008, 0.03, 0.2]
solution = solve(space, initial, times; variant=:LRIb)
step = sav_step(space, initial, 1.0, times[1], times[2]; decay_time=times[end])
fields = velocity_fields(space, solution.velocities[:, end])
```

Run from the package directory.

```sh
julia --startup-file=no --project=. -e 'using Pkg; Pkg.test()'
julia --startup-file=no --project=. experiments.jl --all
julia --startup-file=no --project=. verify_results.jl
```

Experiments write four CSVs to `results/`. Use `--temporal` or `--spatial` for one study. Both scripts accept an optional output or input directory. Verification checks convergence against independently refined time references, the two SAV updates, and per-step energy diagnostics.
