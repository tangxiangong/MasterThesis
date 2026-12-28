# GradedCNSAV

This package solves the two-dimensional Navier–Stokes problem on the no-slip unit square with an optional body force. The time integrator uses two backward Euler–SAV steps followed by extrapolated Crank–Nicolson–SAV steps. The velocity and scalar equations use the same skew convection load.

| Choice | Space | Mesh |
| --- | --- | --- |
| TH | Continuous quadratic velocity and continuous linear pressure | Two triangles per square |
| SV | Continuous quadratic velocity and discontinuous linear pressure | Three-way Alfeld split of each triangle |

For both spaces, `m` counts squares along a side and the maximum triangle diameter is √2/m. The SV solver also supports clamped Hsieh–Clough–Tocher streamfunction coordinates for the same discrete velocity kernel. Its cross-check compares the constrained projection, divergence, assembled convection, velocity and scalar trajectories with the mixed solver.

## Environment

Use Julia 1.13.5 and start in this directory. The project pins Gridap 0.20.12 through its manifest. The plotting environment pins CSV 1.3.0, Tables 1.14.0 and Plots 1.41.11. Run the commands in order, with one large Julia job at a time. The driver uses one BLAS thread by default.

```sh
julia --startup-file=no --project=. -e 'using Pkg; Pkg.instantiate()'
julia --startup-file=no --project=plots -e 'using Pkg; Pkg.instantiate()'
julia --startup-file=no --project=. test/runtests.jl
julia --startup-file=no --threads=2 --project=. sv_fast.jl check
```

## Apply a body force

Pass `average_load(a,b)` to `evolve`. It returns the mean weak load on the free velocity tests over the actual step or reference substep. Supply exactly `fe.nv` finite entries in assembly order. The callback can represent an H⁻¹ functional directly. For an ordinary spatial field, `assemble_velocity_load` integrates against the velocity tests without inverting the mass matrix or adding pressure rows.

```julia
using GradedCNSAV, Gridap
fe = discretize(square_mesh(4); initial_degree=24)
g = assemble_velocity_load(fe, x -> x[2] < 0.5 ? VectorValue(1.0,1.0) : VectorValue(0.0,0.0))
average_load(a,b) = (4/3 * (b^(3/4) - a^(3/4)) / (b-a)) .* g
r = evolve(fe, graded_grid(32,5); method=:endpoint, average_load)
```

The example averages the singular power without sampling the origin. The [experiment](forced_study.jl) uses `log1p` and `expm1` to evaluate divided differences at nearby positive times. The three methods `:endpoint`, `:elimination` and `:coupled` accept the same callback. Forced runs also return `work` and `sum_D`. For the joint energy E the balance is `E_final + sum_D = E_initial + work`, where work includes the factor two. The balance diagnostics subtract the external work. Positive energy growth `Gplus` is possible.

## Recover mean-zero pressure

The mixed solver exposes an optional `observe_pressure(n,a,b,p)` callback on each actual interval, including both startup steps and any reference substeps. The vector `p` contains physical pressure coordinates. Pass it to `pressure(fe,p)` to apply the spatial mean constraint. It can be accumulated before reconstruction.

```julia
using GradedCNSAV, Gridap
fe = discretize(square_mesh(4; pair=:SV); pair=:SV)
integrated = zeros(num_free_dofs(fe.P))
function observe_pressure(n,a,b,p)
    integrated .+= (b-a) .* p
end
r = evolve(fe, graded_grid(32,5); method=:endpoint, observe_pressure)
integrated_field = pressure(fe,integrated)
```

The stage methods divide the mixed multiplier by θ times the step length. The endpoint method uses the whole step length. The two-solve variants include the pressure contribution of the convection solve. Both solves use the original weak functionals on all velocity tests, including their gradient components. The velocity-only streamfunction reduction in `sv_fast.jl` has no mixed multiplier.

## Inspect the included results

```sh
julia --project=. rough_initial.jl --verify
julia --project=. forced_study.jl --verify
julia --project=. pressure_study.jl --verify
julia --project=plots verify_results.jl
julia --project=plots figures.jl
cd ..
typst compile nonsmooth_cn_sav.typ
```

The verifier checks the input runs, recomputes orders and reference thresholds, checks the strong-stability table and assembles the temporal and independent-refinement tables. It also compares the velocities before and after the affine pressure shift. For the pure gradient on SV, orthogonality of the pressure projection gives independent checks of the mean and midpoint errors from the nodal primitive error. The plotting script writes the grading fits, grading plot and energy plot. Typst reads the checked tables and plots in [results](results/) directly.

| Study | Data used in the article |
| --- | --- |
| Time and grading | [44 trials](results/temporal.csv) at N = 32, 64, 128, 256. Both pairs use κ = 1, 3, 5, 6 on m = 32 and κ = 5 on m = 64. SV also uses κ = 4 on m = 32. |
| Spatial differences | [Eight comparisons](results/space_2_4_8_16.csv) on m = 2, 4, 8, 16 at t = 1/40 and 1/20. The reference on m = 16 uses velocity degrees 4, 5, 6. |
| Energy | [16 runs](results/energy.csv) on m = 16 with κ = 1, 5 and N = 4, 8, 16, 32. [Stepwise balances](results/energy_trace.csv) use N = 8. |
| Independent refinement | [30 runs](results/coupling.csv) for both pairs on m = 16, 32, 64 and N = 4, 8, 16, 32, 64. |
| Strong stability | [Six runs](results/strong_16_32_64.csv) with N = 4m. The Stokes norm uses endpoint velocities at startup and midpoint velocities at later steps. |
| Numerical histories | [34 distinct runs](results/history.csv) from the two preceding studies. The columns are Λₕ, Γ̂ₕ and `delta_G1_sq` = δ‖Bₕ(Pₕu₀,Pₕu₀)‖². |
| Unbounded initial data | [First-load study](results/rough_initial.csv) with a logarithmically singular streamfunction gradient, both pairs, m = 4, 8, 16, 32, and quadrature degrees 24 and 48. |
| Singular forcing | [TH](results/singular_TH.csv) and [SV](results/singular_SV.csv) on m = 4, κ = 5, N = 32, 64, 128, 256. The spatial jump is aligned with mesh edges. The last velocity orders are 2.0235 and 2.0231. |
| Dual forcing | [Ten exact-solution comparisons](results/forced_study.csv) on m = 6, κ = 5 and N = 16 to 256 by doubling. The weak diffusion load includes edge jumps. Both finest velocity orders round to 2.0223. |
| Pressure | [18 comparisons](results/pressure.csv) using [pressure_study.jl](pressure_study.jl). Both pairs use κ = 5. Time refinement uses m = 6 and N = 16 to 256 by doubling. Spatial refinement uses N = 16 and m = 4, 8, 12, 16. |
| Resolution | [Projection checks](results/resolution.csv), [same-space error sensitivity](results/error_resolution.csv) and [late-time screening](results/spatial_screen.csv). |

## Recompute

The commands below run the paper studies in sequence. Run the checks and plotting command above afterwards. To keep the included measurements intact, set `CNSAV_RESULTS` to a separate output directory for all steps. Typst uses the checked-in `results/` path.

For a small check of the adaptive reference calculation, `julia --project=. experiments.jl pilot` runs TH on m = 4 with N = 4, 8 and 16. The verifier checks [pilot.csv](results/pilot.csv) when present. This diagnostic is separate from the paper tables.

```sh
julia --project=. experiments.jl energy
julia --project=. experiments.jl time
julia --project=. experiments.jl grading
julia --project=. experiments.jl coupling
julia --project=. experiments.jl strong
julia --project=. experiments.jl history
julia --project=. experiments.jl resolution
julia --project=. experiments.jl error-resolution
julia --project=. experiments.jl spatial-screen
julia --project=. experiments.jl space mother
julia --project=. rough_initial.jl --generate
julia --project=. forced_study.jl --generate
julia --project=. forced_study.jl --singular
julia --project=. pressure_study.jl --generate
```

The mixed solver can be expensive for SV reference trajectories. To reproduce the article's comparison of mixed and streamfunction solutions at m = 64, κ = 5, N = 4 and q = 8, run `julia --threads=2 --project=. sv_fast.jl check 64`. This checks the projection and the convection load and reports the largest velocity and scalar differences at all five trial nodes.

For individual SV runs, the following commands use the equivalent streamfunction coordinates. Each writes only a new file, so use an empty output directory when reproducing an existing group.

```sh
julia --threads=2 --project=. sv_fast.jl time 32 1 3 4 5 6
julia --threads=2 --project=. sv_fast.jl time 64 5
julia --threads=2 --project=. sv_fast.jl coupling 64
```

For a single mixed refinement group, use `experiments.jl coupling SV 64` or replace the pair and mesh size. The full group uses a common tolerance across all five step counts. The older single-row files named `coupling_slice_*` use separate tolerances and are excluded from that comparison.

The unbounded-data run fixes N = 12 and κ = 5, so δ = 1/244 on every mesh. It includes the scalar difference quotient in the strong sum and checks the first momentum equation independently. The two quadrature degrees measure sensitivity to the singular initial projection. The assigned velocity at the center changes only a single point. Section 7.2 proves that the squared first load for this fixed datum with exact projection is comparable to the cube root of log(1/h). The full logarithm in Section 7.3 is a supremum over the unit ball. The four stored meshes do not resolve the cube-root logarithmic growth for the fixed datum. The small-step threshold for the strong-sum bound has not been certified for N = 12.

The command `forced_study.jl --generate` computes the exact-solution comparisons and checks the stored rows. The separate `--singular` command computes both same-space reference studies. The main verifier checks their reference changes and orders. The spatial command `experiments.jl space mother` replaces the former `space-quarter` and `space-final` runs. The later observation times remain available as a resolution check through `spatial-screen`.

In the exact-solution study `strong_sum` is the sum of squared Stokes and time-difference norms with time weights. The independently assembled `effective_sum` uses the force minus the scaled convection and the scalar rate. At each node, `strong_sum + final_h1_sq + startup_jump = effective_sum` because the initial velocity vanishes. The largest absolute discrepancy divided by one plus the effective sum is stored in `strong_defect`. Both inequalities of the strong estimate are checked on every prefix.

## Reading the diagnostics

The pressure study uses the singular factor t^(−1/4). The temporal case adds an affine pressure gradient to the manufactured velocity experiment. The spatial case prescribes a cubic pressure with zero exact velocity. `mean_error` is the square root of the sum of squared interval-mean pressure errors weighted by step length. `primitive_error` and `mid_error` are maximum errors in the pressure integral from zero to trial nodes and to step midpoints, respectively. The latter retains time interpolation error when only the spatial mesh changes. `gauge_error` measures the largest absolute spatial mean. All field errors are L² norms.

- The temporal reference subdivides every trial interval into q equal parts. At each trial node, compare velocities in the mass norm. Both successive reference changes must be at most 5% of the smallest reported nonzero error in that study, separately for the maximum and final errors. The rate uses the actual ratio of largest time steps.
- The spatial comparison uses direct CN–SAV velocities at a common positive time with the scalar decay horizon fixed at 1. The velocity differences are integrated in a common polynomial space. The two consecutive time-refinement checks use the difference fields. Two degree refinements, an initial quadrature change and a tightened solve are checked separately. `N = mother_steps * q`. Use `experiments.jl space 1/40` or `experiments.jl space 1/20` to select a time. The optional last argument `native` rebuilds the graded grid at each level and cross-checks it against subdivision. The article uses `mother`, which subdivides each interval of the same 32-step graded grid equally. The first step then scales as 1/q. This time grid is used only for isolating the spatial error. Per-time checkpoints are written under `spatial_checkpoints/`.
- The late-time data at t = 1/4 and 1 show substantial time contamination. Only the earlier, independently refined comparisons supply spatial rates.
- The maximum-norm diagnostic uses nested barycentric lattices. The Bernstein control points bound the magnitude on each quadratic triangle and allow cells to be skipped when they cannot improve the current sample. The reported maximum is a sampled estimate.
- The archive combines earlier TH and strong-stability runs with new SV, history and spatial computations. The trial files use `time_PAIR_m_kappa.csv` and `coupling_PAIR_m.csv`. The superseded columns `R_ex` and `R_wk` are omitted. The complete strong table combines the two original batches. The initial SV batch used Gridap 0.20.11. The critical κ = 4 run, the spatial study, energy and pressure tables and the mixed/streamfunction cross-check ran with Gridap 0.20.12. Changes near roundoff in the final velocity do not determine the reported temporal order.
