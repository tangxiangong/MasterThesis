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
import CNSAV.DifferentiatedConsistency
import CNSAV.AveragedConsistency
import CNSAV.SpatialEvolution
import CNSAV.MixedProduct
import CNSAV.MixedPrefix
import CNSAV.MidpointTail
import CNSAV.NodalSplit
import CNSAV.QuadraticImprovement
import CNSAV.MixedClosure
import CNSAV.ExactTemporal
import CNSAV.BoundedRatio
import CNSAV.PaperTheorem
import CNSAV.FullHistory

/-! `CNSAV.main_on_graded_mixed_mesh` and `CNSAV.main_on_explicit_mixed_mesh`
cover both divergence regimes. Only their strong-norm implications use
a bound on the time-step square divided by the mesh size. The spatial
comparison uses `CNSAV.spatial_evolution_error`. The averaged consistency
estimate is used in the proof and the differentiated estimate is independent.
Numerical histories are treated by `CNSAV.global_history_rate` and
`CNSAV.full_history_stability`. -/
