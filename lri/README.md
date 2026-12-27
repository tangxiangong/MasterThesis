# First-Order Velocity Error Bounds for Two Low-Regularity Navier–Stokes Integrators with a Scalar Auxiliary Variable

The article proves mesh-independent velocity error bounds for two time discretizations of the two-dimensional incompressible Navier–Stokes equations with no-slip boundary conditions.

- [Read the article](lri_sav_error_analysis.pdf) or [view the Typst source](lri_sav_error_analysis.typ).
- [Use the Julia package](DirichletLRISAV/) to solve the equations and reproduce the numerical experiments.
- [Read the main Lean theorem](lean/LRISAV/PaperTheorem.lean) or [browse the proofs](lean/LRISAV/).

The two methods share a stage recursion against the unfiltered Galerkin solution. The stage is the numerical node for LRIa and the Stokes-filtered node for LRIb. The gradient estimate for LRIb applies to the filtered stage. The Lean proof uses the rectangle rule, cell averages, a real-time comparison of Stokes flows and fractional graph norms for the nonlinear bounds.

The finite element hypothesis is first-order energy approximation of Stokes reconstructions. The proof derives the mass and projection stability estimates by duality. The [Hermite argument](lean/LRISAV/HermiteApproximation.lean) proves the reference identities and assembles the global estimate from local bounds. Local trace and Bramble–Hilbert estimates remain inputs. The [one-step lower bound](lean/LRISAV/LocalObstruction.lean) applies to both schemes with the polynomial datum on the square.

The experiments use all degrees of freedom of a clamped bicubic Hermite streamfunction space. Both methods are run at 16 through 2048 steps by doubling, on 4, 8 and 16 cells per side. The spatial tables compare four trial meshes with a 32-cell reference at final times 0.01 and 0.2.

The [fixed-step experiment](DirichletLRISAV/results/boundary_study.csv) uses the polynomial initial field from the appendix at two amplitudes on five meshes. For the original amplitude the LRIb first-node gradient error increases from 2.796 × 10⁻⁸ to 7.315 × 10⁻⁸ between 4 and 32 cells per side. The appendix proves the limiting boundary obstruction. The [reproduction notes](DirichletLRISAV/README.md) give the commands for all three studies.

The domain theorem assumes a strong solution with a weak Laplacian satisfying the projected equation, compactness of the Stokes inverse, convection estimates and compatible physical fields on each mesh. The [continuous-space theorem](lean/LRISAV/ContinuousPaper.lean) takes a limit along a compatible refining family of finite element spaces.

To check the formalized results, run `lake build` and `lake env lean Audit.lean` from `lean/`. See the [verification record](lean/verification.txt).

<details>
<summary>Breaking Changes in the Lean interface</summary>

- `DirichletFEMesh.energy_approximation` replaces `fortin`, `fortin_mass1`, `fortin_mass2` and `fortin_energy2`. The discrete Sobolev, convection, Galerkin, inverse and initial graph bounds now use Ritz energy approximation. The public error theorems consume this weaker mesh interface. The common-stage consistency proof uses the switched rectangle operator.

- `frozenRectangleError` and `frozen_rectangle_weighted_bound` replace `lriaMultiplier`, `lria_multiplier_bound`, `lria_kernel_identity`, `lria_kernel_bound` and `diagonal_lria_kernel_bound`. `defectConstant` takes `M, β` instead of `M, C, T, β`. `diagonal_common_stage_defect_bounds` replaces `diagonal_stage_defect_bounds` with one accumulated mass error and a one-step graph estimate.
- `semidiscrete_sav_bounds`, `finite_element_sav_bounds` and `dirichlet_sav_gradient_dissipation` return an additional `Cstage` and an energy and maximum norm bound for the convection stage. The principal nodal error theorem signatures are unchanged.
- `DirichletFEMesh.cell_gradients` supplies `CellGradientData`. Removed fields are `regularSobolev4`, `fortin_energy_stable`, `fortin_sobolev4_regular`, `inverse_sup_regular`, `inverse_grad4_regular`, `interp_mass_regular` and `gradient_le_sobolev4_regular`. Removed accessors and lemmas are `sobolev4`, `fortin_sobolev4_stable`, `inverse_sup`, `inverse_grad4`, `interp_mass` and `gradient_le_sobolev4`. The `continuous_gn_regular` and `continuous_gn` estimates accept differences with arbitrary discrete velocities. `interp_energy_regular` and `interp_energy` use the gradient L⁴ norm.
- `discrete_sobolev`, `projectedConvection_bounds` and `finite_element_galerkin_uniform` take `CellGradientData` and the revised interpolation estimates. Their argument lists drop the W¹,⁴ seminorm, Fortin mass and stability bounds, supremum and gradient-L⁴ inverse bounds, continuous Agmon bound, mass interpolation bound and gradient comparison. `agmonCoefficient` and `gradientCoefficient` moved to `FiniteElement.lean` with revised formulas. `finiteElementLiftErrorCoefficient` also has a new formula.
- `SharedConvectionSpace` drops `sobolev4` and `sobolev4_spec`. `finite_element_ritz_lift_error` and `finite_element_initial_lift_error` drop the corresponding arguments. The former decomposition via `fortinStrongCoefficient`, `fortin_strong_coefficient_tendsto` and `fortin_strong_error` was removed.
- `FiniteElementSpaceError` now imports `RealTimeFlow`. Users of contour or scalar inversion lemmas through that module, `FiniteElementGradients`, `SpectralGalerkin`, `PaperTheorem` or `ContinuousPaper` should import `LRISAV.RealContour` or `LRISAV.ScalarInversion` directly. The umbrella import `LRISAV` still includes both.

</details>
