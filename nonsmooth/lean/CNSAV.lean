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
import CNSAV.BandStability
import CNSAV.EndpointTemporal
import CNSAV.PaperTheorem
import CNSAV.FullHistory
import CNSAV.BodyForce
import CNSAV.ForceBounds
import CNSAV.ForcedSamples
import CNSAV.Pressure
import CNSAV.PressureWindow
import CNSAV.PressureMean
import CNSAV.PressureVelocity
import CNSAV.PressureRates
import CNSAV.PressureTime
import CNSAV.PressureDefect
import CNSAV.PressurePrimitive

/-! `CNSAV.main_on_graded_mixed_mesh` and `CNSAV.main_on_explicit_mixed_mesh`
cover both divergence regimes, including critical grading for exact
divergence freedom. The spectral maximum-norm estimate is independent of
the mesh ratio. The first explicit load controls the complete strong sum
in both directions. Spatial comparison uses `CNSAV.spatial_evolution_error`.
Numerical histories are treated by `CNSAV.global_history_rate` and
`CNSAV.full_history_stability`. For averaged loads, see
`CNSAV.forced_energy_bound`, `CNSAV.forced_error_estimate`,
`CNSAV.forced_effective_bounds` and `CNSAV.forced_load_tail`.
Mixed pressure recovery and estimates are in `CNSAV.ForcedStep.pressure`,
`CNSAV.ForcedTrajectory.mass_rates` and `CNSAV.PressurePair`. -/
