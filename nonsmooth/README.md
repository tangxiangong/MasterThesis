# A Graded Crank–Nicolson Method with a Scalar Auxiliary Variable for Nonsmooth Initial Data

The article studies two-dimensional incompressible Navier–Stokes flow with no-slip boundary conditions. On a graded time grid, both exactly and weakly divergence-free spaces satisfying the stated hypotheses give second-order temporal convergence and nodal H¹ stability for sufficiently small time steps independent of the spatial mesh.

- [Read the article](nonsmooth_cn_sav.pdf) or [view the Typst source](nonsmooth_cn_sav.typ).
- [Use the Julia package](GradedCNSAV/) for the finite element solver and [archived diagnostics](GradedCNSAV/results/).
- [Read the main Lean theorem](lean/CNSAV/PaperTheorem.lean) or [browse the proofs](lean/CNSAV/).

## Body forces

The momentum equation uses the exact mean load on each time interval. Energy stability holds for the sum of a finite L²-valued measure in time and a square-integrable H⁻¹ load. For arbitrary discrete loads, a two-sided estimate relates the full strong sum to the effective momentum load and the scalar rate.

The weighted hypotheses in Section 8 give the same spatial and temporal error bounds as in the homogeneous problem. They allow `f(t) = t^(-q) g` for any L² vector field g and 0 < q < 1/2. The force need not have a value at zero. For integrable dual loads a separate temporal criterion uses the regularity of the Galerkin solution. A fixed-space counterexample shows that an interior singularity can preclude second order even for a square-integrable force.

## Pressure estimates

Section 9 recovers the mean-zero pressure using every velocity test in the mixed space. Both right-hand sides must retain the original weak functionals. Projection onto the velocity kernel loses the contribution of a pressure gradient. The comparison at a time step is the interval mean of the exact pressure. Under the velocity hypotheses, the full forcing assumptions and first-order pressure approximation, the pressure integral has uniform error O(h + τ²) on arbitrary time intervals. This includes endpoints inside a step. The same order holds in the negative time norm H⁻¹(0,T;L²₀).

With divergence inclusion a gradient impulse shifts the pressure integral on a grid window by the pressure projection of its potential. An impulse inside a step creates a jump of the exact primitive and can make the squared time norm of the discrete pressure grow like the reciprocal step length.

The time-weighted sum of squared pressure norms and velocity mass rates is bounded independently of the first convective load. With Neumann H² regularity and the stated approximation of Neumann potentials in the weakly divergence-free case, the root mean-square error of the interval means is O(√h + τ). The same order holds for the time-dependent pressure and for right-node or midpoint samples with the initial weight σ^(1−α). The logarithmic example explains the need for a weight when comparing with the continuous pressure.

For an integrable dual load satisfying the Galerkin trajectory criterion, the pressure primitive relative to the same-space Galerkin solution is second order on grid windows. Its interval means have the fixed-space bound O(τ²/h), improved to O(τ²/√h) with the trace estimate and the stronger pressure approximation in Section 9.3. See the [pressure data](GradedCNSAV/results/pressure.csv) and [solver interface](GradedCNSAV/README.md).

## Formal verification

For the homogeneous problem, the Lean theorems `main_on_graded_mixed_mesh` and `main_on_explicit_mixed_mesh` cover 3/4 < α < 1 for both divergence regimes, and α = 3/4 for exactly divergence-free spaces. They construct the Galerkin trajectory and bound the joint error and accumulated dissipation on every prefix. Lean counts the Crank–Nicolson steps, so a run with N total steps uses N − 2 in Lean and scalar damping γ = 1/T.

The [spectral-band argument](lean/CNSAV/BandStability.lean) bounds the maximum norm of the temporal error without any mesh coupling. The [strong-sum theorem](lean/CNSAV/InitialLoad.lean) gives two-sided control by the weighted initial load I = δ‖Bₕ(Pₕu₀,Pₕu₀)‖². In particular, δ(1 + |log h|) bounded is sufficient. The [critical grading proof](lean/CNSAV/EndpointTemporal.lean) uses the integrated Taylor remainder to avoid a logarithmic loss.

The spatial error proof takes [SpatialEvolutionData](lean/CNSAV/SpatialEvolution.lean) as input. It assumes the projected error equation, continuous load and derivative bounds, approximation properties, Stokes flow estimates and a bound on the propagated convection difference.

[BodyForce](lean/CNSAV/BodyForce.lean) takes the mass representatives of the interval loads as inputs. It proves existence and uniqueness of the numerical trajectory, the work balance, a bound in terms of discrete L¹ and L² load budgets, and cancellation of a common load in the joint error estimate. [ForcedSamples](lean/CNSAV/ForcedSamples.lean) derives the averaged residual and the startup bound from the interval balance. It connects the computed trajectory to the shared `RegularSteps` error equations. [ForceBounds](lean/CNSAV/ForceBounds.lean) proves the exact strong identity, two-sided effective-load bounds, the initial-load lower estimate and the unweighted load sum used in the high bands. The continuous weighted regularity proof and global forced convergence theorem are in the manuscript and have not been formalized in full.

The pressure proofs use the following modules.

| Module | Result |
| --- | --- |
| [Pressure](lean/CNSAV/Pressure.lean) and [PressureVelocity](lean/CNSAV/PressureVelocity.lean) | Unique mixed recovery, stage and endpoint elimination from both mixed equations, the link to a computed forced step and the mass-rate estimate after separating the first increment. |
| [PressureDefect](lean/CNSAV/PressureDefect.lean) and [PressureWindow](lean/CNSAV/PressureWindow.lean) | Full-test decomposition, stability, exact and projected gradient shifts, the cost of an impulse, summation over arbitrary grid windows and the resulting bounds. |
| [PressureMean](lean/CNSAV/PressureMean.lean) and [PressureRates](lean/CNSAV/PressureRates.lean) | Transfer from kernel tests, fixed-space estimates and the uniform bound on the weighted sum of squared errors. |
| [PressurePrimitive](lean/CNSAV/PressurePrimitive.lean) and [PressureTime](lean/CNSAV/PressureTime.lean) | Weighted derivative trace, interpolation inside startup and regular steps, dual time tests, weighted time errors and point samples. |

These are conditional finite element results. The divergence lift, velocity and full-test consistency estimates, Stokes and Neumann regularity, trace and Green formula estimates and local time Poincaré estimates are inputs at the indicated steps. The continuous PDE realizations and the logarithmic counterexample are proved analytically in the article.

The [Julia driver](GradedCNSAV/experiments.jl) covers Taylor–Hood and Scott–Vogelius elements. See the [reproduction notes](GradedCNSAV/README.md) for the temporal, spatial, energy, history, forced and pressure studies. The Typst numerical section reads the verified CSV files and plots directly from `GradedCNSAV/results/`.

To check the formalized results, run `lake build` and `lake env lean Audit.lean` from `lean/`. See the [verification record](lean/verification.txt).

<details>
<summary>Breaking Changes in the Lean interface</summary>

- `RegularSteps.numericalScalar` replaces `RegularSteps.numerical`. The `velocity` field takes the difference of the sampled and numerical momentum equations. The same subtraction is now an input to `subtract_weak`, `scheme_error_estimate` and `euler_startup_bound`, allowing a common interval load in both equations.
- `uniform_strong_inputs` drops the final proofs of `0 ≤ G` and `3/4 < α`. Given the mass error, the regular-step weight only needs node comparability. The main error theorems retain their grading requirements.
- `main_on_graded_mixed_mesh` and `main_on_explicit_mixed_mesh` remove the extra scaling parameter and ratio budget. Both now return unconditional-in-h maximum-norm estimates and a two-sided first-load bound on the full strong sum. The mesh range includes the critical endpoint with a proof of exact divergence freedom there. `CNSAV.BoundedRatio` and `bounded_ratio_stability` are replaced by the band and initial-load results.
- The continuous comparison now takes a seminorm and `SpatialEvolutionData` in place of a nonnegative function and a supplied `HillSuliSpatialError` bound. The theorem derives its spatial constant. Neither main result requires `FiniteODEContinuation`.
- `temporal_on_graded_mesh` and `temporal_on_grid` replace `exact_temporal_on_graded_mesh` and `exact_temporal_on_grid`. They take `PredictorControl` and bound `prefixDissipation` through every node. `global_semidiscrete_trajectory` and `semidiscrete_existence` no longer take a continuation argument.
- `MixedStokesLiftAssumptions` and `StokesLiftData` replace `gradientInverse`, `fortinOrderTwo` and `fortinW14` with `cells`, `discreteGrad4`, `average_l4`, `average_l2_error` and `cell_inverse`. The former also drops `w14`, `grad4_le_w14` and `w14_poincare`. The latter drops `continuousTest`. Both `gradient_from_stokes_lift` and `spatial_norms_from_lift` drop the implicit `CompleteSpace E` argument.
- `CNSAV.ExactTemporal` and `CNSAV.PaperTheorem` now use averaged consistency. Import `CNSAV.DifferentiatedConsistency` directly for the differentiated estimate, or use the umbrella import `CNSAV`.

</details>
