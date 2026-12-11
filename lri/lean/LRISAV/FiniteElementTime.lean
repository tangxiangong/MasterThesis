import LRISAV.GalerkinTime
import LRISAV.Pairings

/-!
# Temporal convergence in the physical finite element space

A Dirichlet mesh supplies the raw approximation, inverse and continuous
interpolation inequalities of the article. Its load comes from actual
velocity and gradient fields. The time theorem derives the discrete
Agmon and Hölder bounds, skew cancellation, uniform spectral lower
bound and initial graph bound within the proof.
-/

namespace LRISAV.FiniteElement

open MeasureTheory
open scoped ENNReal RealInnerProductSpace
open Set

variable {V H E : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- The subspace on which the higher Sobolev and essential-supremum
norms are finite. It contains the Stokes reconstructions, the discrete
velocities, and their differences. The ambient energy space need not
embed in these higher norms. -/
def regularVelocitySpace (J : V →L[ℝ] H) (K : Submodule ℝ V) : Submodule ℝ V :=
  LinearMap.range J.adjoint.toLinearMap ⊔ K

/-- The Stokes reconstruction as an element of the higher-regularity
subspace. -/
noncomputable def regularReconstruction (J : V →L[ℝ] H) (K : Submodule ℝ V) (f : H) :
    regularVelocitySpace J K :=
  ⟨J.adjoint f, Submodule.mem_sup_left (LinearMap.mem_range_self J.adjoint.toLinearMap f)⟩

/-- A finite element velocity in the higher-regularity subspace. -/
def regularDiscreteVelocity (J : V →L[ℝ] H) (K : Submodule ℝ V) (v : K) :
    regularVelocitySpace J K :=
  ⟨v, Submodule.mem_sup_right v.property⟩

private noncomputable def regularProjection (J : V →L[ℝ] H) (K : Submodule ℝ V) :
    V →ₗ[ℝ] regularVelocitySpace J K :=
  (regularVelocitySpace J K).linearProjOfIsCompl
    (Classical.choose (regularVelocitySpace J K).exists_isCompl)
    (Classical.choose_spec (regularVelocitySpace J K).exists_isCompl)

@[simp] private theorem regularProjection_apply_coe (J : V →L[ℝ] H) (K : Submodule ℝ V)
    (v : regularVelocitySpace J K) : regularProjection J K (v : V) = v :=
  Submodule.linearProjOfIsCompl_apply_left _ v

private noncomputable def massSpaceOperatorRing (J : V →L[ℝ] H) (K : Submodule ℝ V) :
    NormedRing (massSpace J K →L[ℝ] massSpace J K) := ContinuousLinearMap.toNormedRing

attribute [local instance] massSpaceOperatorRing

/-- The exact discrete Stokes filter on the finite element mass space,
formed with the operator exponential of minus time times the generator. -/
noncomputable def massStokesFlow (J : V →L[ℝ] H) (K : Submodule ℝ V) [FiniteDimensional ℝ K]
    (hJ : Function.Injective J) (t : ℝ) : massSpace J K →L[ℝ] massSpace J K :=
  NormedSpace.exp ℝ ((-t) • massStokes J K hJ)

omit [CompleteSpace V] [CompleteSpace H] in
/-- The discrete Stokes exponential is contractive in the mass norm at
every nonnegative time. This uses positivity of the stiffness form on the
trial space and requires no mesh estimate. -/
theorem massStokesFlow_contractive (J : V →L[ℝ] H) (K : Submodule ℝ V) [FiniteDimensional ℝ K]
    (hJ : Function.Injective J) {t : ℝ} (ht : 0 ≤ t) (v : massSpace J K) :
    ‖massStokesFlow J K hJ t v‖ ≤ ‖v‖ := by
  obtain ⟨b, μ, hμ, heq⟩ := symmetric_generator_coordinates (massStokes J K hJ).toLinearMap
    (massStokes_symmetric J K hJ) (lower := 0) (by
      intro z
      rw [zero_mul, ContinuousLinearMap.coe_coe, massStokes_inner_self]
      exact sq_nonneg _)
  have hA : massStokes J K hJ = spectralOperator b μ := by
    apply ContinuousLinearMap.ext
    intro z
    exact (heq z).trans (spectralOperator_apply b μ z).symm
  rw [massStokesFlow, hA, ← diagonalHeat_eq_exp]
  exact spectral_flow_contract b μ v ht hμ

/-- The physical data and primitive estimates on one exactly
divergence-free, conforming Dirichlet mesh. The Sobolev norm on V includes
the fixed viscosity in its gradient inner product. The operator J embeds
V into the solenoidal mass space H, i embeds H isometrically into physical
L², h is the mesh size, and C is a common mesh-independent constant. -/
structure DirichletFEMesh (μ : Measure E) (J : V →L[ℝ] H) (K : Submodule ℝ V)
    [FiniteDimensional ℝ K] (hJ : Function.Injective J)
    (i : H →ₗᵢ[ℝ] Lp E 2 μ) (h C : ℝ) where
  /-- Positive mesh size. -/
  mesh_pos : 0 < h
  /-- Continuous energy-to-mass embedding bound. -/
  embedding_bound : ‖J‖ ≤ C
  /-- The Fortin map restricted to the solenoidal velocity space. -/
  fortin : V →ₗ[ℝ] K
  /-- The H² norm on the domain of the Stokes operator. -/
  graphRegularity : V → ℝ
  /-- The velocity essential-supremum seminorm. -/
  regularSup : Seminorm ℝ (regularVelocitySpace J K)
  /-- The W¹,⁴ Sobolev seminorm. -/
  regularSobolev4 : Seminorm ℝ (regularVelocitySpace J K)
  /-- The gradient L⁴ seminorm. -/
  regularGrad4 : Seminorm ℝ (regularVelocitySpace J K)
  /-- The velocity L⁴ seminorm. -/
  regularVelocity4 : Seminorm ℝ (regularVelocitySpace J K)
  /-- The linear velocity and gradient fields of the finite element space. -/
  fields : Pairings.FieldConvection (E := E) μ (massSpace J K)
  /-- The reconstructed H² norm is nonnegative. -/
  graph_nonneg : ∀ f, 0 ≤ graphRegularity (J.adjoint f)
  /-- Stationary Stokes regularity, measured on the reconstructed velocity. -/
  stokes_regularity : ∀ f, graphRegularity (J.adjoint f) ≤ C * ‖f‖
  /-- The order-h Fortin approximation in the mass norm. -/
  fortin_mass1 : ∀ x, ‖J (x - fortin x)‖ ≤ C * h * ‖x‖
  /-- H¹ stability of the Fortin projection in the energy norm. -/
  fortin_energy_stable : ∀ x, ‖fortin x‖ ≤ C * ‖x‖
  /-- The order-h² Fortin mass error on reconstructed velocities. -/
  fortin_mass2 :
    ∀ f, ‖J (J.adjoint f - fortin (J.adjoint f))‖ ≤ C * h ^ 2 * graphRegularity (J.adjoint f)
  /-- The order-h Fortin gradient error on reconstructed velocities. -/
  fortin_energy2 :
    ∀ f, ‖J.adjoint f - fortin (J.adjoint f)‖ ≤ C * h * graphRegularity (J.adjoint f)
  /-- Finite exponent W¹,⁴ stability of the Fortin map. -/
  fortin_sobolev4_regular : ∀ f,
    regularSobolev4 (regularDiscreteVelocity J K (fortin (J.adjoint f))) ≤
      C * regularSobolev4 (regularReconstruction J K f)
  /-- The conforming finite element gradient inverse inequality. -/
  inverse_energy : ∀ w : K, ‖w‖ ≤ (C / h) * ‖J w‖
  /-- The finite element L∞ inverse inequality in two dimensions. -/
  inverse_sup_regular : ∀ w : K, regularSup (regularDiscreteVelocity J K w) ≤ (C / h) * ‖J w‖
  /-- The squared gradient-L⁴ inverse inequality in two dimensions. -/
  inverse_grad4_regular : ∀ w : K, regularGrad4 (regularDiscreteVelocity J K w) ^ 2 ≤
    (C / h) * ‖w‖ ^ 2
  /-- Continuous Agmon on the Stokes domain, in squared form. -/
  continuous_agmon_regular : ∀ f, regularSup (regularReconstruction J K f) ^ 2 ≤
    C * ‖J (J.adjoint f)‖ * graphRegularity (J.adjoint f)
  /-- The continuous Gagliardo–Nirenberg inequality for the Fortin
  remainder, in cubed form. -/
  continuous_gn_regular : ∀ f,
    let r := regularReconstruction J K f - regularDiscreteVelocity J K (fortin (J.adjoint f))
    regularSup r ^ 3 ≤ C * ‖J (r : V)‖ * regularSobolev4 r ^ 2
  /-- Continuous interpolation between L² and H², in fourth-power form. -/
  interp_mass_regular : ∀ f, regularSobolev4 (regularReconstruction J K f) ^ 4 ≤
    C * ‖J (J.adjoint f)‖ * graphRegularity (J.adjoint f) ^ 3
  /-- Continuous interpolation between H¹ and H² in squared form. -/
  interp_energy_regular : ∀ f, regularSobolev4 (regularReconstruction J K f) ^ 2 ≤
    C * ‖J.adjoint f‖ * graphRegularity (J.adjoint f)
  /-- The gradient L⁴ seminorm is bounded by the W¹,⁴ Sobolev norm. -/
  gradient_le_sobolev4_regular : ∀ x, regularGrad4 x ≤ regularSobolev4 x
  /-- Continuous Ladyzhenskaya restricted to the conforming velocities. -/
  ladyzhenskaya_regular : ∀ w : K,
    regularVelocity4 (regularDiscreteVelocity J K w) ^ 2 ≤ C * ‖J w‖ * ‖w‖
  /-- The velocity fields represent the actual physical L² embeddings. -/
  physical_velocity : ∀ v : massSpace J K, i (v : H) =ᵐ[μ] fields.velocity v
  /-- The essential supremum of the field is bounded by its spatial norm. -/
  physical_sup_regular : ∀ v, eLpNorm (fields.velocity v) ∞ μ ≤
    ENNReal.ofReal (regularSup (regularDiscreteVelocity J K (energyCoordinate J K hJ v)))
  /-- The L⁴ norm of the field is bounded by its spatial norm. -/
  physical_velocity4_regular : ∀ v, eLpNorm (fields.velocity v) 4 μ ≤
    ENNReal.ofReal (regularVelocity4 (regularDiscreteVelocity J K (energyCoordinate J K hJ v)))
  /-- Convert the viscosity-weighted energy norm to the L² gradient. -/
  physical_gradient2 : ∀ v, eLpNorm (fields.gradient v) 2 μ ≤
    ENNReal.ofReal (C * ‖energyCoordinate J K hJ v‖)
  /-- The L⁴ norm of the gradient field is bounded by its spatial norm. -/
  physical_gradient4_regular : ∀ v, eLpNorm (fields.gradient v) 4 μ ≤
    ENNReal.ofReal (regularGrad4 (regularDiscreteVelocity J K (energyCoordinate J K hJ v)))
  /-- Off the interfaces, the chosen gradient is the derivative of the
  physical finite element velocity. -/
  physical_derivative : ∀ v, ∀ᵐ x ∂μ, HasFDerivAt (fields.velocity v) (fields.gradient v x) x
  /-- The scalar weak divergence test for the no-slip and exactly
  divergence-free velocity. The test is the product of two finite
  element velocities. -/
  weak_divergence : ∀ a b z,
    (∫ x, fderiv ℝ (fun p => ⟪fields.velocity b p, fields.velocity z p⟫)
      x (fields.velocity a x) ∂μ) = 0

namespace DirichletFEMesh

variable {μ : Measure E} {J : V →L[ℝ] H} {K : Submodule ℝ V} [FiniteDimensional ℝ K]
  {hJ : Function.Injective J} {i : H →ₗᵢ[ℝ] Lp E 2 μ} {h C : ℝ}

/-- Algebraic extension of the physical essential-supremum seminorm.
All physical estimates below use it only on the regularity subspace. -/
noncomputable def supNorm (M : DirichletFEMesh μ J K hJ i h C) : Seminorm ℝ V :=
  M.regularSup.comp (regularProjection J K)

/-- Algebraic extension of the physical W¹,⁴ seminorm. -/
noncomputable def sobolev4 (M : DirichletFEMesh μ J K hJ i h C) : Seminorm ℝ V :=
  M.regularSobolev4.comp (regularProjection J K)

/-- Algebraic extension of the physical gradient-L⁴ seminorm. -/
noncomputable def grad4 (M : DirichletFEMesh μ J K hJ i h C) : Seminorm ℝ V :=
  M.regularGrad4.comp (regularProjection J K)

/-- Algebraic extension of the physical velocity-L⁴ seminorm. -/
noncomputable def velocity4 (M : DirichletFEMesh μ J K hJ i h C) : Seminorm ℝ V :=
  M.regularVelocity4.comp (regularProjection J K)

private theorem supNorm_regular (M : DirichletFEMesh μ J K hJ i h C)
    (w : regularVelocitySpace J K) : M.supNorm (w : V) = M.regularSup w := by
  simp [supNorm, Seminorm.comp_apply]

private theorem sobolev4_regular (M : DirichletFEMesh μ J K hJ i h C)
    (w : regularVelocitySpace J K) : M.sobolev4 (w : V) = M.regularSobolev4 w := by
  simp [sobolev4, Seminorm.comp_apply]

private theorem grad4_regular (M : DirichletFEMesh μ J K hJ i h C)
    (w : regularVelocitySpace J K) : M.grad4 (w : V) = M.regularGrad4 w := by
  simp [grad4, Seminorm.comp_apply]

private theorem velocity4_regular (M : DirichletFEMesh μ J K hJ i h C)
    (w : regularVelocitySpace J K) : M.velocity4 (w : V) = M.regularVelocity4 w := by
  simp [velocity4, Seminorm.comp_apply]

/-- Apply the physical Fortin W¹,⁴ stability to Stokes reconstructions. -/
theorem fortin_sobolev4_stable (M : DirichletFEMesh μ J K hJ i h C) (f : H) :
    M.sobolev4 (M.fortin (J.adjoint f)) ≤ C * M.sobolev4 (J.adjoint f) := by
  change M.sobolev4 (regularDiscreteVelocity J K (M.fortin (J.adjoint f)) : V) ≤
    C * M.sobolev4 (regularReconstruction J K f : V)
  rw [M.sobolev4_regular, M.sobolev4_regular]
  exact M.fortin_sobolev4_regular f

/-- The essential-supremum inverse bound on the discrete subspace. -/
theorem inverse_sup (M : DirichletFEMesh μ J K hJ i h C) (w : K) :
    M.supNorm w ≤ (C / h) * ‖J w‖ := by
  change M.supNorm (regularDiscreteVelocity J K w : V) ≤ _
  rw [M.supNorm_regular]
  exact M.inverse_sup_regular w

/-- The squared gradient-L⁴ inverse bound on the discrete subspace. -/
theorem inverse_grad4 (M : DirichletFEMesh μ J K hJ i h C) (w : K) :
    M.grad4 w ^ 2 ≤ (C / h) * ‖w‖ ^ 2 := by
  change M.grad4 (regularDiscreteVelocity J K w : V) ^ 2 ≤ _
  rw [M.grad4_regular]
  exact M.inverse_grad4_regular w

/-- The continuous Agmon estimate on Stokes reconstructions. -/
theorem continuous_agmon (M : DirichletFEMesh μ J K hJ i h C) (f : H) :
    M.supNorm (J.adjoint f) ^ 2 ≤ C * ‖J (J.adjoint f)‖ * M.graphRegularity (J.adjoint f) := by
  change M.supNorm (regularReconstruction J K f : V) ^ 2 ≤ _
  rw [M.supNorm_regular]
  exact M.continuous_agmon_regular f

/-- Gagliardo–Nirenberg on the Fortin remainder of a reconstruction. -/
theorem continuous_gn (M : DirichletFEMesh μ J K hJ i h C) (f : H) :
    let r := J.adjoint f - M.fortin (J.adjoint f)
    M.supNorm r ^ 3 ≤ C * ‖J r‖ * M.sobolev4 r ^ 2 := by
  let r := regularReconstruction J K f -
    regularDiscreteVelocity J K (M.fortin (J.adjoint f))
  change M.supNorm (r : V) ^ 3 ≤ C * ‖J (r : V)‖ * M.sobolev4 (r : V) ^ 2
  rw [M.supNorm_regular, M.sobolev4_regular]
  exact M.continuous_gn_regular f

/-- The mass-to-W¹,⁴ interpolation on Stokes reconstructions. -/
theorem interp_mass (M : DirichletFEMesh μ J K hJ i h C) (f : H) :
    M.sobolev4 (J.adjoint f) ^ 4 ≤ C * ‖J (J.adjoint f)‖ * M.graphRegularity (J.adjoint f) ^ 3 := by
  change M.sobolev4 (regularReconstruction J K f : V) ^ 4 ≤ _
  rw [M.sobolev4_regular]
  exact M.interp_mass_regular f

/-- The energy-to-W¹,⁴ interpolation on Stokes reconstructions. -/
theorem interp_energy (M : DirichletFEMesh μ J K hJ i h C) (f : H) :
    M.sobolev4 (J.adjoint f) ^ 2 ≤ C * ‖J.adjoint f‖ * M.graphRegularity (J.adjoint f) := by
  change M.sobolev4 (regularReconstruction J K f : V) ^ 2 ≤ _
  rw [M.sobolev4_regular]
  exact M.interp_energy_regular f

/-- Both algebraic extensions use the same projection, so their ordering
is inherited from the physical seminorms on the regularity subspace. -/
theorem gradient_le_sobolev4 (M : DirichletFEMesh μ J K hJ i h C) (v : V) :
    M.grad4 v ≤ M.sobolev4 v :=
  M.gradient_le_sobolev4_regular (regularProjection J K v)

/-- The Ladyzhenskaya bound restricted to the actual discrete velocities. -/
theorem ladyzhenskaya (M : DirichletFEMesh μ J K hJ i h C) (w : K) :
    M.velocity4 w ^ 2 ≤ C * ‖J w‖ * ‖w‖ := by
  change M.velocity4 (regularDiscreteVelocity J K w : V) ^ 2 ≤ _
  rw [M.velocity4_regular]
  exact M.ladyzhenskaya_regular w

/-- The essential supremum bound for the physical finite element fields. -/
theorem physical_sup (M : DirichletFEMesh μ J K hJ i h C) (v : massSpace J K) :
    eLpNorm (M.fields.velocity v) ∞ μ ≤ ENNReal.ofReal (M.supNorm (energyCoordinate J K hJ v)) := by
  change _ ≤ ENNReal.ofReal (M.supNorm (regularDiscreteVelocity J K (energyCoordinate J K hJ v) : V))
  rw [M.supNorm_regular]
  exact M.physical_sup_regular v

/-- The L⁴ bound for the physical finite element velocity fields. -/
theorem physical_velocity4 (M : DirichletFEMesh μ J K hJ i h C) (v : massSpace J K) :
    eLpNorm (M.fields.velocity v) 4 μ ≤ ENNReal.ofReal (M.velocity4 (energyCoordinate J K hJ v)) := by
  change _ ≤ ENNReal.ofReal (M.velocity4 (regularDiscreteVelocity J K (energyCoordinate J K hJ v) : V))
  rw [M.velocity4_regular]
  exact M.physical_velocity4_regular v

/-- The L⁴ bound for the physical finite element gradient fields. -/
theorem physical_gradient4 (M : DirichletFEMesh μ J K hJ i h C) (v : massSpace J K) :
    eLpNorm (M.fields.gradient v) 4 μ ≤ ENNReal.ofReal (M.grad4 (energyCoordinate J K hJ v)) := by
  change _ ≤ ENNReal.ofReal (M.grad4 (regularDiscreteVelocity J K (energyCoordinate J K hJ v) : V))
  rw [M.grad4_regular]
  exact M.physical_gradient4_regular v

variable [CompleteSpace E]

/-- The assembled Dirichlet Galerkin load is the solenoidal restriction
and finite element mass projection of the physical convection. -/
noncomputable def convection (M : DirichletFEMesh μ J K hJ i h C) :
    massSpace J K →L[ℝ] massSpace J K →L[ℝ] massSpace J K :=
  projectedConvection J K (restrictedConvectionLoad J K i M.fields.rawConvection)

omit [CompleteSpace E] in
/-- The derived discrete sup and gradient-L⁴ bounds for the mass-space
velocities, with constants independent of the mesh size. -/
theorem graphSobolev (M : DirichletFEMesh μ J K hJ i h C) (hC : 0 ≤ C)
    (v : massSpace J K) :
    let D := energyCoordinate J K hJ
    let A := massStokes J K hJ
    M.supNorm (D v) ≤ agmonCoefficient C * Real.sqrt (‖v‖ * ‖A v‖) ∧
    M.grad4 (D v) ≤ gradientCoefficient C * Real.sqrt (‖D v‖ * ‖A v‖) := by
  dsimp only
  let D := energyCoordinate J K hJ
  let A := massStokes J K hJ
  have ht := discrete_sobolev J K hJ M.fortin M.graphRegularity M.supNorm M.sobolev4 M.grad4
    M.mesh_pos hC M.graph_nonneg M.stokes_regularity M.fortin_mass1 M.fortin_energy_stable
    M.fortin_mass2 M.fortin_energy2 M.fortin_sobolev4_stable M.inverse_energy M.inverse_sup
    M.inverse_grad4 M.continuous_agmon M.continuous_gn M.interp_mass M.interp_energy
    M.gradient_le_sobolev4 (D v)
  have h₁ : J (D v) = (v : H) := energyCoordinate_coe J K hJ v
  have h₂ : discreteStokes J K hJ (D v) = A v := rfl
  simpa [agmonCoefficient, gradientCoefficient, h₁, h₂] using ht

/-- The tested action of the assembled load equals the actual pointwise
convection integral. -/
theorem convection_test (M : DirichletFEMesh μ J K hJ i h C) (a b z : massSpace J K) :
    ⟪M.convection a b, z⟫ =
      Pairings.advective μ (M.fields.velocity a) (M.fields.gradient b) (M.fields.velocity z) := by
  rw [convection, projectedConvection_test, restrictedConvectionLoad_test]
  exact M.fields.rawConvection_test (i.toContinuousLinearMap.comp (massSpace J K).subtypeL)
    M.physical_velocity a b z

/-- The scalar weak divergence test and the product rule imply exact
skew symmetry of the mass-assembled physical convection. -/
theorem convection_skew (M : DirichletFEMesh μ J K hJ i h C) (a b z : massSpace J K) :
    ⟪M.convection a b, z⟫ = -⟪M.convection a z, b⟫ := by
  let I := i.toContinuousLinearMap.comp (massSpace J K).subtypeL
  simp only [convection, projectedConvection_test, restrictedConvectionLoad_test]
  exact M.fields.rawConvection_skew_from_product_test I M.physical_velocity a b z 0
    Filter.EventuallyEq.rfl (M.physical_derivative b) (M.physical_derivative z)
    (by simpa using M.weak_divergence a b z)

omit [CompleteSpace E] in
/-- The spectral lower bound follows directly from the continuous
energy-to-mass embedding. The square of C appears because the Stokes
form is the squared energy norm. -/
theorem stokes_coercive (M : DirichletFEMesh μ J K hJ i h C) (hC : 0 < C)
    (v : massSpace J K) :
    (C ^ 2)⁻¹ * ‖v‖ ^ 2 ≤ ⟪massStokes J K hJ v, v⟫ := by
  let D := energyCoordinate J K hJ
  have he : ‖v‖ ≤ C * ‖D v‖ := calc
    _ = ‖J (D v)‖ := by rw [energyCoordinate_coe]; rfl
    _ ≤ ‖J‖ * ‖D v‖ := J.le_opNorm (D v : V)
    _ ≤ C * ‖D v‖ :=
      mul_le_mul_of_nonneg_right M.embedding_bound (norm_nonneg _)
  rw [massStokes_inner_self, ← div_eq_inv_mul, div_le_iff₀ (sq_pos_of_pos hC), mul_comm]
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg v) he 2

end DirichletFEMesh

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- The physical Galerkin trajectory yields the uniform nodal, gradient
and dissipation bounds for both SAV variants. The constants
is chosen before the mesh, spaces, physical coefficients and numerical
trajectory. The hypotheses are those of DirichletFEMesh, and the proof
derives skew cancellation and the nonlinear and graph bounds from them. -/
theorem finite_element_sav_bounds {T C L₀ β : ℝ}
    (hT : 0 < T) (hC : 1 ≤ C) (hL₀ : 0 ≤ L₀)
    (hβ₀ : 1 / 2 < β) (hβ₁ : β < 1) :
    ∃ Ctime ≥ 0, ∃ τg > 0, ∃ Cgrad ≥ 0, ∃ Cinc ≥ 0, ∀ {V H E : Type}
      [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
      {μ : Measure E} {J : V →L[ℝ] H} {K : Submodule ℝ V} [FiniteDimensional ℝ K]
      {hJ : Function.Injective J} {i : H →ₗᵢ[ℝ] Lp E 2 μ} {h : ℝ}
      (M : DirichletFEMesh μ J K hJ i h C) (f₀ : H),
      ‖f₀‖ ≤ L₀ → ‖J (J.adjoint f₀)‖ ≤ L₀ →
      let A := massStokes J K hJ
      let B := M.convection
      let u₀ := (massSpace J K).orthogonalProjection (J (J.adjoint f₀))
      ∃ U : ℝ → massSpace J K, U 0 = u₀ ∧
        (∀ t ∈ Icc 0 T, HasDerivWithinAt U (galerkinField A B (U t)) (Icc 0 T) t) ∧
        (∀ (j : Variant) (v : ℕ → massSpace J K) (S : ℕ → ℝ) (N : ℕ) (τ : ℝ),
          0 < τ → (N : ℝ) * τ ≤ T → v 0 = u₀ → S 0 = 1 →
          IsTrajectory (massStokesFlow J K hJ τ).toLinearMap
            (convectionLinear B) j v S N τ (τ * T⁻¹) →
          (∀ n ≤ N, ‖v n - U ((n : ℝ)*τ)‖ + |savError (τ*T⁻¹) S n| ≤ Ctime*τ) ∧
          (∀ (gu : ℕ → V) (Cspace : ℝ), τ ≤ τg → (N : ℝ)*τ = T → 0 ≤ Cspace →
            let G := K.subtypeL.comp (energyCoordinate J K hJ)
            (∀ n ≤ N, ‖G (U ((n : ℝ)*τ)) - gu n‖ ≤ Cspace*h) →
            GridGradientBounds G (massStokesFlow J K hJ τ) j v gu N τ T
              (Cgrad * Real.sqrt τ + Cspace*h) ∧
            GridErrorDissipation (massStokesFlow J K hJ τ)
              (fun n => v n - U ((n : ℝ)*τ)) S N τ T Ctime Cinc)) := by
  have hC₀ : 0 ≤ C := by linarith
  have hCp : 0 < C := by linarith
  let Cb := C ^ 2 + C * agmonCoefficient C + C * Real.sqrt C * gradientCoefficient C
  let lower := (C ^ 2)⁻¹
  have hCb : 0 ≤ Cb := by dsimp [Cb, agmonCoefficient, gradientCoefficient]; positivity
  have hAg : 0 ≤ agmonCoefficient C := by unfold agmonCoefficient; positivity
  have hLower : 0 < lower := inv_pos.mpr (sq_pos_of_pos hCp)
  obtain ⟨Mreg, hMreg, huniform⟩ := finite_element_galerkin_uniform hT.le hC₀ hL₀
  obtain ⟨Ct, hCt, τg, hτg, Cgrad, hCgrad, Cinc, hCinc, htime⟩ := semidiscrete_sav_bounds (ν := 1) (C := Cb)
    (A₀ := agmonCoefficient C) (K := C) (L₀ := Mreg) hT (by norm_num)
    hLower hCb hAg hC₀ hMreg hβ₀ hβ₁
  refine ⟨Ct, hCt, τg, hτg, Cgrad, hCgrad, Cinc, hCinc, ?_⟩
  intro V H E _ _ _ _ _ _ _ _ _ _ μ J K _ hJ i h M f₀ hf₀ hm₀
  dsimp only
  let D := energyCoordinate J K hJ
  let A := massStokes J K hJ
  let raw := restrictedConvectionLoad J K i M.fields.rawConvection
  let B := M.convection
  let I := i.toContinuousLinearMap.comp (massSpace J K).subtypeL
  let qh := M.supNorm.comp (K.subtype.comp D.toLinearMap)
  have hI (z : massSpace J K) : ‖I z‖ = ‖z‖ := i.norm_map z
  have hphys := M.fields.physical_convection_bounds I M.physical_velocity hI
    (fun z => ‖D z‖) (fun z => M.supNorm (D z)) (fun z => M.velocity4 (D z))
    (fun z => M.grad4 (D z)) hC₀ (fun _ => norm_nonneg _)
    (fun _ => apply_nonneg M.supNorm _) (fun _ => apply_nonneg M.velocity4 _)
    (fun _ => apply_nonneg M.grad4 _) M.physical_sup M.physical_velocity4
    M.physical_gradient2 M.physical_gradient4
  have hbound1 (a b : massSpace J K) : ‖raw a b‖ ≤ C * M.supNorm (D a) * ‖D b‖ :=
    (restrictedConvectionLoad_norm J K i M.fields.rawConvection a b).trans (hphys.1 a b)
  have hbound4 (a b : massSpace J K) :
      ‖raw a b‖ ≤ C * M.velocity4 (D a) * M.grad4 (D b) := calc
    _ ≤ ‖M.fields.rawConvection a b‖ :=
      restrictedConvectionLoad_norm J K i M.fields.rawConvection a b
    _ ≤ M.velocity4 (D a) * M.grad4 (D b) := hphys.2.1 a b
    _ ≤ _ := by
      have hi := apply_nonneg M.velocity4 (D a : V)
      have hg := apply_nonneg M.grad4 (D b : V)
      simpa [mul_assoc] using le_mul_of_one_le_left (mul_nonneg hi hg) hC
  have htested (a b z : massSpace J K) : ⟪raw a b, (z : H)⟫ = ⟪M.fields.rawConvection a b, I z⟫ :=
    restrictedConvectionLoad_test J K i M.fields.rawConvection a b z
  have htestB (a b z : massSpace J K) : ⟪B a b, z⟫ = ⟪M.fields.rawConvection a b, I z⟫ :=
    (projectedConvection_test J K raw a b z).trans (htested a b z)
  have hskew (a b : massSpace J K) : ⟪B a b, b⟫ = 0 := by
    linarith only [M.convection_skew a b b]
  have hrawSkew (a b : massSpace J K) : ⟪raw a b, (b : H)⟫ = 0 :=
    (projectedConvection_test J K raw a b b).symm.trans (hskew a b)
  have htrilinear (a b : massSpace J K) : |⟪raw a b, (a : H)⟫| ≤
      C * (M.velocity4 (D a) ^ 2 * ‖D b‖) := by
    rw [htested]
    simpa only [mul_assoc] using hphys.2.2.1 a b
  have hLady (a : massSpace J K) : M.velocity4 (D a) ^ 2 ≤ C * ‖a‖ * ‖D a‖ := by
    simpa only [D, energyCoordinate_coe] using M.ladyzhenskaya (D a)
  have hdata := projectedConvection_bounds J K hJ M.fortin M.graphRegularity M.supNorm
    M.sobolev4 M.grad4 M.velocity4 raw M.mesh_pos hC₀ M.graph_nonneg M.stokes_regularity
    M.fortin_mass1 M.fortin_energy_stable M.fortin_mass2 M.fortin_energy2
    M.fortin_sobolev4_stable M.inverse_energy M.inverse_sup M.inverse_grad4 M.continuous_agmon
    M.continuous_gn M.interp_mass M.interp_energy M.gradient_le_sobolev4
    hbound1 hbound4 htrilinear hLady
  obtain ⟨U, hU₀, hUdata⟩ := huniform J K hJ M.fortin M.graphRegularity M.supNorm
    M.sobolev4 M.grad4 M.velocity4 raw h M.mesh_pos M.graph_nonneg M.stokes_regularity
    M.fortin_mass1 M.fortin_energy_stable M.fortin_mass2 M.fortin_energy2
    M.fortin_sobolev4_stable M.inverse_energy M.inverse_sup M.inverse_grad4 M.continuous_agmon
    M.continuous_gn M.interp_mass M.interp_energy M.gradient_le_sobolev4
    hrawSkew hbound1 hbound4 htrilinear hLady f₀ hf₀ hm₀
  have hU : ∀ t ∈ Icc 0 T, HasDerivWithinAt U (galerkinField A B (U t)) (Icc 0 T) t :=
    fun t ht => (hUdata.1 t ht).1
  have hAt₀ : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hU₀Norm : ‖U 0‖ ≤ Mreg := (hUdata.1 0 hAt₀).2.1
  have hA₀Norm : ‖A (U 0)‖ ≤ Mreg := (hUdata.1 0 hAt₀).2.2.2.1
  have hFirst (a b z : massSpace J K) :
      |⟪B a b, z⟫| ≤ C * qh a * (Real.sqrt (1 : ℝ) * ‖D b‖) * ‖z‖ := by
    rw [htestB, Real.sqrt_one, one_mul]
    exact hphys.2.2.2.1 a b z
  have hLast (a b z : massSpace J K) :
      |⟪B a b, z⟫| ≤ C * ‖a‖ * (Real.sqrt (1 : ℝ) * ‖D b‖) * qh z := by
    rw [htestB, Real.sqrt_one, one_mul]
    exact hphys.2.2.2.2 a b z
  have hAgmon (z : massSpace J K) :
      qh z ≤ agmonCoefficient C * Real.sqrt (‖z‖ * ‖A z‖) :=
    (M.graphSobolev hC₀ z).1
  have henergy (z : massSpace J K) : ⟪A z, z⟫ = 1 * ‖D z‖ ^ 2 := by
    rw [one_mul]
    exact massStokes_inner_self J K hJ z
  refine ⟨U, hU₀, hU, ?_⟩
  intro j v S N τ hτ hgrid hv₀ hS₀ hmethod
  let G := K.subtypeL.comp D
  have ⟨hnode, hg⟩ := htime A B G qh U (massStokes_symmetric J K hJ)
    (M.stokes_coercive hCp) henergy hskew hdata.1 hdata.2.1 hdata.2.2
    hAgmon hFirst hLast hU hU₀Norm hA₀Norm j v S N τ hτ hgrid
    (hv₀.trans hU₀.symm) hS₀ hmethod
  refine ⟨hnode, ?_⟩
  intro gu Cspace hτg' hgrid' hCspace hspace
  exact hg gu h Cspace hτg' hgrid' M.mesh_pos.le hCspace hspace

/-- The nodal temporal estimates for the physical Galerkin trajectory
selected by the mesh theorem, for every admissible grid. -/
theorem finite_element_sav_temporal {T C L₀ β : ℝ}
    (hT : 0 < T) (hC : 1 ≤ C) (hL₀ : 0 ≤ L₀)
    (hβ₀ : 1 / 2 < β) (hβ₁ : β < 1) :
    ∃ Ctime ≥ 0, ∀ {V H E : Type}
      [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
      {μ : Measure E} {J : V →L[ℝ] H} {K : Submodule ℝ V} [FiniteDimensional ℝ K]
      {hJ : Function.Injective J} {i : H →ₗᵢ[ℝ] Lp E 2 μ} {h : ℝ}
      (M : DirichletFEMesh μ J K hJ i h C) (f₀ : H),
      ‖f₀‖ ≤ L₀ → ‖J (J.adjoint f₀)‖ ≤ L₀ →
      let A := massStokes J K hJ
      let B := M.convection
      let u₀ := (massSpace J K).orthogonalProjection (J (J.adjoint f₀))
      ∃ U : ℝ → massSpace J K, U 0 = u₀ ∧
        (∀ t ∈ Icc 0 T, HasDerivWithinAt U (galerkinField A B (U t)) (Icc 0 T) t) ∧
        (∀ (j : Variant) (v : ℕ → massSpace J K) (S : ℕ → ℝ) (N : ℕ) (τ : ℝ),
          0 < τ → (N : ℝ) * τ ≤ T → v 0 = u₀ → S 0 = 1 →
          IsTrajectory (massStokesFlow J K hJ τ).toLinearMap
            (convectionLinear B) j v S N τ (τ * T⁻¹) →
          ∀ n ≤ N, ‖v n - U ((n : ℝ) * τ)‖ + |savError (τ * T⁻¹) S n| ≤ Ctime * τ) := by
  obtain ⟨Ct, hCt, _, _, _, _, _, _, bounds⟩ := finite_element_sav_bounds hT hC hL₀ hβ₀ hβ₁
  refine ⟨Ct, hCt, ?_⟩
  intro V H E _ _ _ _ _ _ _ _ _ _ μ J K _ hJ i h M f₀ hf₀ hm₀
  obtain ⟨U, hU₀, hU, hEst⟩ := bounds M f₀ hf₀ hm₀
  exact ⟨U, hU₀, hU, fun j v S N τ hτ hg hv₀ hS₀ hstep =>
    (hEst j v S N τ hτ hg hv₀ hS₀ hstep).1⟩

end LRISAV.FiniteElement
