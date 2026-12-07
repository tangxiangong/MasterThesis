# A Graded Crank–Nicolson Method with a Scalar Auxiliary Variable for Nonsmooth Initial Data

The article studies two-dimensional incompressible Navier–Stokes flow with no-slip boundary conditions. A graded time grid resolves the initial layer and yields second-order temporal error estimates for the finite element method.

- [Read the article](nonsmooth_cn_sav.pdf) or [view the Typst source](nonsmooth_cn_sav.typ).
- [Use the Julia package](GradedCNSAV/) to run the finite element experiments.
- [Read the main Lean theorem](lean/CNSAV/PaperTheorem.lean) or [browse the proofs](lean/CNSAV/).

To check the proofs, run `lake build` and `lake env lean Audit.lean` from `lean/`.
