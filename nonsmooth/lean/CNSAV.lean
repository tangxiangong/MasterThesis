import CNSAV.Smoothing
import CNSAV.Galerkin
import CNSAV.ODETests
import CNSAV.TimeGrid
import CNSAV.Cascade
import CNSAV.Residuals
import CNSAV.Interpolation
import CNSAV.WeakForm
import CNSAV.External
import CNSAV.InitialLayer
import CNSAV.Strong
import CNSAV.Consistency
import CNSAV.Spatial
import CNSAV.Evolution
import CNSAV.Weighted
import CNSAV.Kernels
import CNSAV.Discrete
import CNSAV.Convergence
import CNSAV.Startup
import CNSAV.ExactSteps
import CNSAV.Trilinear
import CNSAV.GalerkinSteps
import CNSAV.Sampled
import CNSAV.MeshBudget
import CNSAV.StartupSamples
import CNSAV.ResidualBudget
import CNSAV.Temporal
import CNSAV.SpatialControl
import CNSAV.PredictorBounds
import CNSAV.Main
import CNSAV.StrongTrajectory
import CNSAV.StrongLoad
import CNSAV.StrongBounds
import CNSAV.MainStability
import CNSAV.SpatialAssembly
import CNSAV.ConvectionControl
import CNSAV.StokesLift
import CNSAV.InitialDatum
import CNSAV.HolderPairings
import CNSAV.ExplicitMesh
import CNSAV.FiniteElementSpatial
import CNSAV.FiniteElementTheorem
import CNSAV.FortinLift
import CNSAV.ODEContinuation
import CNSAV.TrajectoryExistence
import CNSAV.PaperTheorem
import CNSAV.FullHistory

/-! The uncoupled exactly divergence-free result on two-sided graded meshes
is `CNSAV.main_on_graded_exact_mesh`. The explicit mesh specializes it in
`CNSAV.main_on_explicit_exact_mesh`.
`CNSAV.main_on_explicit_mixed_mesh` gives the additional coupled strong
estimates. Numerical-history bounds are in `CNSAV.global_history_rate`
and `CNSAV.full_history_stability`. -/
