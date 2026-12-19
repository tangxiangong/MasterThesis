# A Graded Crank–Nicolson Method with a Scalar Auxiliary Variable for Nonsmooth Initial Data

The article studies two-dimensional incompressible Navier–Stokes flow with no-slip boundary conditions. On a graded time grid, both exactly and weakly divergence-free spaces satisfying the stated hypotheses give second-order temporal convergence and nodal H¹ stability for sufficiently small time steps independent of the spatial mesh.

- [Read the article](nonsmooth_cn_sav.pdf) or [view the Typst source](nonsmooth_cn_sav.typ).
- [Use the Julia package](GradedCNSAV/) for the finite element solver and [archived diagnostics](GradedCNSAV/results/).
- [Read the main Lean theorem](lean/CNSAV/PaperTheorem.lean) or [browse the proofs](lean/CNSAV/).

The Lean theorems `main_on_graded_mixed_mesh` and `main_on_explicit_mixed_mesh` cover both divergence regimes for 3/4 < α < 1. They construct the Galerkin trajectory, prove the localized error and dissipation bounds, and use a bound on τ²/h only for the additional strong estimates. Lean counts the Crank–Nicolson steps, so a run with N total steps in the paper uses N − 2 in Lean and scalar damping γ = 1/T.

The spatial error proof takes [SpatialEvolutionData](lean/CNSAV/SpatialEvolution.lean) as input. It assumes the projected error equation, continuous load and derivative bounds, approximation properties, Stokes flow estimates and a bound on the propagated convection difference.

The article describes a proposed experiment protocol. The [Julia driver](GradedCNSAV/experiments.jl) runs Taylor–Hood for `time` and `grading`. The paper also proposes Scott–Vogelius runs for those studies. The archived diagnostics cover part of the protocol, and the paper leaves the measurement tables and plots blank.

To check the formalized results, run `lake build` and `lake env lean Audit.lean` from `lean/`. See the [verification record](lean/verification.txt).

<details>
<summary>Breaking Changes in the Lean interface</summary>

- `main_on_graded_mixed_mesh` and `main_on_explicit_mixed_mesh` replace `main_on_graded_exact_mesh` and `main_on_explicit_exact_mesh`. Both use χ to select the spatial regime and fix ε = (2α − 3/2)/4. The explicit mixed theorem drops the free ε argument and replaces h ≤ 1, τ ≤ 1 and τ² ≤ c h^χ with a mesh-independent time threshold. Both theorems quantify Kτ and Cx before the spaces, return dissipation through every node, and require τ² ≤ Kτ h only for the separate strong estimates.
- The continuous comparison now takes a seminorm and `SpatialEvolutionData` in place of a nonnegative function and a supplied `HillSuliSpatialError` bound. The theorem derives its spatial constant. Neither main result requires `FiniteODEContinuation`.
- `temporal_on_graded_mesh` and `temporal_on_grid` replace `exact_temporal_on_graded_mesh` and `exact_temporal_on_grid`. They take `PredictorControl` and bound `prefixDissipation` through every node. `global_semidiscrete_trajectory` and `semidiscrete_existence` no longer take a continuation argument.
- `MixedStokesLiftAssumptions` and `StokesLiftData` replace `gradientInverse`, `fortinOrderTwo` and `fortinW14` with `cells`, `discreteGrad4`, `average_l4`, `average_l2_error` and `cell_inverse`. The former also drops `w14`, `grad4_le_w14` and `w14_poincare`. The latter drops `continuousTest`. Both `gradient_from_stokes_lift` and `spatial_norms_from_lift` drop the implicit `CompleteSpace E` argument.
- `CNSAV.ExactTemporal` and `CNSAV.PaperTheorem` now use averaged consistency. Import `CNSAV.DifferentiatedConsistency` directly for the differentiated estimate, or use the umbrella import `CNSAV`.

</details>
