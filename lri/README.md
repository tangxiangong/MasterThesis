# First-Order Velocity Error Bounds for Two Low-Regularity Navier–Stokes Integrators with a Scalar Auxiliary Variable

The article proves mesh-independent velocity error bounds for two time discretizations of the two-dimensional incompressible Navier–Stokes equations with no-slip boundary conditions.

- [Read the article](lri_sav_error_analysis.pdf) or [view the Typst source](lri_sav_error_analysis.typ).
- [Use the Julia package](DirichletLRISAV/) to solve the equations and reproduce the numerical experiments.
- [Read the main Lean theorem](lean/LRISAV/PaperTheorem.lean) or [browse the proofs](lean/LRISAV/).

To check the proofs, run `lake build` and `lake env lean Audit.lean` from `lean/`.
