import LRISAV.ContinuousLimit
import LRISAV.FiniteElementGeometry
import LRISAV.FiniteElementTime
import LRISAV.SpatialConvection
import Mathlib.Analysis.Normed.Operator.Compact

/-! Limits of the actual Galerkin inverse, mass projection and Sobolev lifts. -/

namespace LRISAV.FiniteElement

open Filter MeasureTheory
open scoped Topology

variable {V H X E I : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

private theorem vanishing_error {Y : Type} [NormedAddCommGroup Y] {l : Filter I}
    {z : I → Y} {y : Y} {r : I → ℝ}
    (hr : Tendsto r l (𝓝 0)) (h : ∀ᶠ i in l, ‖z i - y‖ ≤ r i) :
    Tendsto z l (𝓝 y) := by
  have hz : Tendsto (fun i => z i - y) l (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) h hr)
  simpa only [sub_add_cancel, zero_add] using hz.add (tendsto_const_nhds (x := y))

/-- The lifted discrete inverse Stokes operators converge in the actual
mass-space operator norm. The family supplies only the energy approximation property
and the stationary Stokes regularity recorded in each mesh. -/
theorem finite_element_inverses_tendsto (J : V →L[ℝ] H) (hJ : Function.Injective J)
    (K : I → Submodule ℝ V) [∀ i, FiniteDimensional ℝ (K i)]
    {μ : Measure E} (inc : H →ₗᵢ[ℝ] Lp E 2 μ)
    {l : Filter I} {h : I → ℝ} {C : ℝ}
    (M : ∀ i, DirichletFEMesh μ J (K i) hJ inc (h i) C)
    (hC : 0 ≤ C) (hm : Tendsto h l (𝓝 0)) :
    Tendsto (fun i => discreteInverse J (K i)) l (𝓝 (continuousInverse J)) := by
  apply vanishing_error
  · simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using
      (tendsto_const_nhds (x := (C ^ 2 * C + C) * C)).mul (hm.pow 2)
  · exact Eventually.of_forall fun i =>
      stokes_inverse_approximation J (K i) (M i).graphRegularity
        (M i).mesh_pos.le hC hC (M i).ritz_energy_approximation (M i).stokes_regularity

/-- A refining conforming family with common Ritz approximation and Stokes bounds
makes the continuous Stokes inverse compact. The discrete inverses are
finite-rank and converge in operator norm. -/
theorem continuous_inverse_compact_of_refinement (J : V →L[ℝ] H) (hJ : Function.Injective J)
    (K : I → Submodule ℝ V) [∀ j, FiniteDimensional ℝ (K j)]
    {μ : Measure E} (inc : H →ₗᵢ[ℝ] Lp E 2 μ)
    {l : Filter I} [l.NeBot] {h : I → ℝ} {C : ℝ}
    (mesh : ∀ j, DirichletFEMesh μ J (K j) hJ inc (h j) C)
    (hC : 0 ≤ C) (hm : Tendsto h l (𝓝 0)) : IsCompactOperator (continuousInverse J) := by
  apply isCompactOperator_of_tendsto (finite_element_inverses_tendsto J hJ K inc mesh hC hm)
  exact Eventually.of_forall fun j => by
    haveI := FiniteDimensional.proper_rclike ℝ (K j)
    have hid : IsCompactOperator (ContinuousLinearMap.id ℝ (K j)) := by
      apply (isCompactOperator_iff_image_closedBall_subset_compact
        (f := (ContinuousLinearMap.id ℝ (K j)).toLinearMap) zero_lt_one).mpr
      exact ⟨Metric.closedBall 0 1, isCompact_closedBall _ _, by simp⟩
    exact (hid.comp_clm ((K j).orthogonalProjection.comp J.adjoint)).clm_comp
      (J.comp (K j).subtypeL)

/-- The actual finite element mass projections tend strongly to the identity
on the solenoidal mass space. The Ritz approximants give
competitors for every velocity in the dense energy space. -/
theorem finite_element_mass_projectors_tendsto (J : V →L[ℝ] H) (hJ : Function.Injective J)
    (hDense : DenseRange J) (K : I → Submodule ℝ V) [∀ i, FiniteDimensional ℝ (K i)]
    {μ : Measure E} (inc : H →ₗᵢ[ℝ] Lp E 2 μ)
    {l : Filter I} {h : I → ℝ} {C : ℝ}
    (M : ∀ i, DirichletFEMesh μ J (K i) hJ inc (h i) C)
    (hm : Tendsto h l (𝓝 0)) :
    StrongOperatorLimit l (fun i => (massSpace J (K i)).starProjection)
      (ContinuousLinearMap.id ℝ H) := by
  apply mass_projectors_strong_limit (fun i => massSpace J (K i)) J hDense
    (fun i v => J ((K i).starProjection v))
  · intro v
    apply vanishing_error
    · simpa only [mul_zero, zero_mul] using
        ((tendsto_const_nhds (x := C ^ 2)).mul hm).mul (tendsto_const_nhds (x := ‖v‖))
    · refine Eventually.of_forall (fun i => ?_)
      rw [norm_sub_rev, ← map_sub]
      have h := (M i).ritz_mass_approximation v
      have hv : ‖v - (K i).starProjection v‖ ≤ ‖v‖ := by
        simpa only [sub_zero] using projection_error_le (K i) v ((K i).zero_mem : (0 : V) ∈ K i)
      exact h.trans (mul_le_mul_of_nonneg_left hv (mul_nonneg (sq_nonneg C) (M i).mesh_pos.le))
  · intro i v
    exact ⟨(K i).orthogonalProjection v, rfl⟩

private def liftEnergyCoefficient (C : ℝ) : ℝ :=
  C * (2 * C ^ 4 + C ^ 2) + C ^ 2

private noncomputable def liftGradientCoefficient (C : ℝ) : ℝ :=
  Real.sqrt C * (liftEnergyCoefficient C + C ^ 2) + 2 * Real.sqrt (C ^ 3)

private noncomputable def liftSupCoefficient (C : ℝ) : ℝ :=
  1 + C * (C ^ 4 + C ^ 2) * liftGradientCoefficient C ^ 2

/-- Mesh-dependent coefficient for Ritz and mass-projection errors in the
shared convection norm. The energy and supremum estimates use the same
stationary regularity and element average bounds on every mesh. -/
noncomputable def finiteElementLiftErrorCoefficient (C h : ℝ) : ℝ :=
  liftEnergyCoefficient C * h + liftSupCoefficient C * h ^ (2 / 3 : ℝ) * (1 + Real.sqrt h)

/-- The common lifted-velocity error coefficient vanishes with the mesh. -/
theorem finite_element_lift_coefficient_tendsto {l : Filter I} {h : I → ℝ}
    (hm : Tendsto h l (𝓝 0)) (C : ℝ) :
    Tendsto (fun i => finiteElementLiftErrorCoefficient C (h i)) l (𝓝 0) := by
  have hs : Tendsto (fun i => Real.sqrt (h i)) l (𝓝 0) := by
    simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hm
  have hp : Tendsto (fun i => (h i) ^ (2 / 3 : ℝ)) l (𝓝 0) := by
    simpa only [Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)] using
      ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2 / 3)).tendsto 0).comp hm
  simpa only [finiteElementLiftErrorCoefficient, mul_zero, zero_mul, zero_add] using
    ((tendsto_const_nhds (x := liftEnergyCoefficient C)).mul hm).add
      (((tendsto_const_nhds (x := liftSupCoefficient C)).mul hp).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).add hs))

section Lift

variable (J : V →L[ℝ] H) (hJ : Function.Injective J)
  (K : Submodule ℝ V) [FiniteDimensional ℝ K]
variable {μ : Measure E} (inc : H →ₗᵢ[ℝ] Lp E 2 μ) {h C : ℝ}
variable (M : DirichletFEMesh μ J K hJ inc h C)

variable (ιX : X →L[ℝ] V) (D : K →L[ℝ] X) (R : H →L[ℝ] X)
variable (hD : ∀ z, ιX (D z) = (z : V)) (hR : ∀ g, ιX (R g) = J.adjoint g)
variable (L : Seminorm ℝ X)
variable (hL : ∀ x, ιX x ∈ regularVelocitySpace J K → L x = M.supNorm (ιX x))
variable (hnorm : ∀ x, ‖x‖ ≤ ‖ιX x‖ + L x)

include hD hR hL hnorm in
private theorem strong_reconstruction_error (g : H) (v : K)
    (hmass : ‖J ((v : V) - J.adjoint g)‖ ≤ (C ^ 4 + C ^ 2) * h ^ 2 * ‖g‖) :
    ‖D v - R g‖ ≤ finiteElementLiftErrorCoefficient C h * ‖g‖ := by
  let z := J.adjoint g
  let p := K.orthogonalProjection z
  let Ce := liftEnergyCoefficient C
  let Cg := liftGradientCoefficient C
  let Cs := liftSupCoefficient C
  have hh := M.mesh_pos
  have hC : 0 ≤ C := (norm_nonneg J).trans M.embedding_bound
  have hn : 0 ≤ ‖g‖ := norm_nonneg _
  have hCe : 0 ≤ Ce := by dsimp [Ce, liftEnergyCoefficient]; positivity
  have hCg : 0 ≤ Cg := by dsimp [Cg, liftGradientCoefficient]; positivity
  have hCs : 0 ≤ Cs := by dsimp [Cs, liftSupCoefficient]; positivity
  have ritzEnergy : ‖z - p‖ ≤ C ^ 2 * h * ‖g‖ := calc
    _ ≤ C * h * M.graphRegularity z := M.ritz_energy_approximation g
    _ ≤ C * h * (C * ‖g‖) :=
      mul_le_mul_of_nonneg_left (M.stokes_regularity g) (mul_nonneg hC hh.le)
    _ = _ := by ring
  have ritzMass : ‖J (z - p)‖ ≤ C ^ 4 * h ^ 2 * ‖g‖ := calc
    _ ≤ C ^ 2 * h * ‖z - p‖ := M.ritz_mass_approximation z
    _ ≤ C ^ 2 * h * (C ^ 2 * h * ‖g‖) :=
      mul_le_mul_of_nonneg_left ritzEnergy (by positivity)
    _ = _ := by ring
  have em : ‖J (v - p : K)‖ ≤ (2 * C ^ 4 + C ^ 2) * h ^ 2 * ‖g‖ := calc
    _ = ‖J ((v : V) - z) + J (z - p)‖ := by simp only [← map_add, sub_add_sub_cancel,
      Submodule.coe_sub]
    _ ≤ ‖J ((v : V) - z)‖ + ‖J (z - p)‖ := norm_add_le _ _
    _ ≤ _ := by linarith only [hmass, ritzMass]
  have ee : ‖(v : V) - z‖ ≤ Ce * h * ‖g‖ := calc
    _ = ‖((v : V) - p) + ((p : V) - z)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖(v : V) - p‖ + ‖(p : V) - z‖ := norm_add_le _ _
    _ = ‖v - p‖ + ‖z - p‖ := by
      rw [norm_sub_rev (p : V) z]
      rfl
    _ ≤ (C / h) * ‖J (v - p : K)‖ + C ^ 2 * h * ‖g‖ :=
      add_le_add (M.inverse_energy (v - p)) ritzEnergy
    _ ≤ (C / h) * ((2 * C ^ 4 + C ^ 2) * h ^ 2 * ‖g‖) + C ^ 2 * h * ‖g‖ := by gcongr
    _ = _ := by dsimp only [Ce, liftEnergyCoefficient]; field_simp
  have qz : M.graphRegularity z ≤ C * ‖g‖ := M.stokes_regularity g
  have hqz : 0 ≤ M.graphRegularity z := M.graph_nonneg g
  have hnormZ : ‖z‖ ≤ C * ‖g‖ := by
    have hj := J.adjoint.le_opNorm g
    rw [ContinuousLinearMap.adjoint.norm_map J] at hj
    exact hj.trans (mul_le_mul_of_nonneg_right M.embedding_bound hn)
  have grecon : M.grad4 z ≤ Real.sqrt (C ^ 3) * ‖g‖ := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc
      _ ≤ C * ‖z‖ * M.graphRegularity z := M.interp_energy g
      _ ≤ C * (C * ‖g‖) * (C * ‖g‖) := by gcongr
      _ = _ := by ring
  have sqr : Real.sqrt (C / h) * h = Real.sqrt C * Real.sqrt h := by
    rw [Real.sqrt_div hC, div_mul_eq_mul_div]
    have hp : 0 < Real.sqrt h := Real.sqrt_pos.2 hh
    apply (div_eq_iff (ne_of_gt hp)).mpr
    rw [mul_assoc, Real.mul_self_sqrt hh.le]
  have gdiff : M.grad4 ((v : V) - z) ≤ Cg * (1 + Real.sqrt h) * ‖g‖ := calc
    _ ≤ Real.sqrt (C / h) * (‖(v : V) - z‖ + C * h * M.graphRegularity z) + 2 * M.grad4 z :=
      M.cell_gradients.gradient_error J K hh hC v g
    _ ≤ Real.sqrt (C / h) * (Ce * h * ‖g‖ + C * h * (C * ‖g‖)) +
        2 * (Real.sqrt (C ^ 3) * ‖g‖) := by gcongr
    _ = (Real.sqrt (C / h) * h) * (Ce + C ^ 2) * ‖g‖ +
        2 * Real.sqrt (C ^ 3) * ‖g‖ := by ring
    _ ≤ _ := by
      rw [sqr]
      have hn : 0 ≤ Real.sqrt h * (2 * Real.sqrt (C ^ 3)) * ‖g‖ +
          Real.sqrt C * (Ce + C ^ 2) * ‖g‖ := by positivity
      dsimp only [Cg, liftGradientCoefficient, Ce] at *
      linarith only [hn]
  have supCube : M.supNorm ((v : V) - z) ^ 3 ≤ (Cs - 1) *
      (h ^ 2 * (1 + Real.sqrt h) ^ 2) * ‖g‖ ^ 3 := calc
    _ ≤ C * ‖J ((v : V) - z)‖ * M.grad4 ((v : V) - z) ^ 2 := M.continuous_gn v g
    _ ≤ C * ((C ^ 4 + C ^ 2) * h ^ 2 * ‖g‖) * (Cg * (1 + Real.sqrt h) * ‖g‖) ^ 2 := by gcongr
    _ = _ := by dsimp only [Cs, liftSupCoefficient, Cg]; ring
  have hpow : (h ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = h ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hh.le,
      show (2 / 3 : ℝ) * (↑(3 : ℕ) : ℝ) = (↑(2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hpower : h ^ 2 * (1 + Real.sqrt h) ^ 2 ≤
      (h ^ (2 / 3 : ℝ) * (1 + Real.sqrt h)) ^ 3 := by
    rw [mul_pow, hpow]
    have hm := mul_nonneg (sq_nonneg (1 + Real.sqrt h)) (Real.sqrt_nonneg h)
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg h)
    nlinarith only [hm]
  have Cs1 : 1 ≤ Cs := by
    dsimp only [Cs, liftSupCoefficient]
    exact le_add_of_nonneg_right (by positivity)
  have CsCube : Cs - 1 ≤ Cs ^ 3 := by
    nlinarith only [Cs1, mul_nonneg (sub_nonneg.mpr Cs1) (sq_nonneg Cs),
      mul_nonneg (sub_nonneg.mpr Cs1) (add_nonneg hCs (by norm_num : (0 : ℝ) ≤ 1))]
  have hsup : M.supNorm ((v : V) - z) ≤ Cs * h ^ (2 / 3 : ℝ) * (1 + Real.sqrt h) * ‖g‖ := by
    apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
    calc
      _ ≤ (Cs - 1) * (h ^ 2 * (1 + Real.sqrt h) ^ 2) * ‖g‖ ^ 3 := supCube
      _ ≤ Cs ^ 3 * (h ^ (2 / 3 : ℝ) * (1 + Real.sqrt h)) ^ 3 * ‖g‖ ^ 3 := by
        gcongr
      _ = _ := by ring
  have incDiff : ιX (D v - R g) = (v : V) - z := by rw [map_sub, hD, hR]
  have incMem : ιX (D v - R g) ∈ regularVelocitySpace J K := by
    rw [incDiff]
    exact Submodule.sub_mem _ (regularDiscreteVelocity J K v).property
      (regularReconstruction J K g).property
  calc
    _ ≤ ‖ιX (D v - R g)‖ + L (D v - R g) := hnorm _
    _ = ‖(v : V) - z‖ + M.supNorm ((v : V) - z) := by rw [hL _ incMem, incDiff]
    _ ≤ _ := by
      unfold finiteElementLiftErrorCoefficient
      change ‖(v : V) - z‖ + M.supNorm ((v : V) - z) ≤
        (Ce * h + Cs * h ^ (2 / 3 : ℝ) * (1 + Real.sqrt h)) * ‖g‖
      rw [add_mul]
      exact add_le_add ee hsup

include hD hR hL hnorm in
/-- The actual Ritz reconstruction error in the shared convection norm.
The mesh-derived mass-space Ritz estimate supplies the required
order-`h²` mass residual. -/
theorem finite_element_ritz_lift_error (g : H) :
    ‖D (K.orthogonalProjection (J.adjoint g)) - R g‖ ≤
      finiteElementLiftErrorCoefficient C h * ‖g‖ := by
  apply strong_reconstruction_error J hJ K inc M ιX D R hD hR L hL hnorm g
  have hC : 0 ≤ C := (norm_nonneg J).trans M.embedding_bound
  have hop := stokes_inverse_approximation J K M.graphRegularity M.mesh_pos.le
    hC hC M.ritz_energy_approximation M.stokes_regularity
  have hg := (discreteInverse J K - continuousInverse J).le_opNorm g
  calc
    _ = ‖(discreteInverse J K - continuousInverse J) g‖ := by
      rw [map_sub]
      rfl
    _ ≤ ‖discreteInverse J K - continuousInverse J‖ * ‖g‖ := hg
    _ ≤ ((C ^ 2 * C + C) * C) * h ^ 2 * ‖g‖ :=
      mul_le_mul_of_nonneg_right hop (norm_nonneg g)
    _ = _ := by ring

include hD hR hL hnorm in
/-- The actual mass projection of reconstructed initial data converges
in the shared convection norm. Best approximation against the Ritz
projection gives the order-`h²` mass residual. -/
theorem finite_element_initial_lift_error (g : H) :
    ‖D (massProjection J K hJ (J (J.adjoint g))) - R g‖ ≤
      finiteElementLiftErrorCoefficient C h * ‖g‖ := by
  let z := J.adjoint g
  let v := massProjection J K hJ (J z)
  have hC : 0 ≤ C := (norm_nonneg J).trans M.embedding_bound
  apply strong_reconstruction_error J hJ K inc M ιX D R hD hR L hL hnorm g v
  have hp : J v = (massSpace J K).starProjection (J z) :=
    energyCoordinate_coe J K hJ ((massSpace J K).orthogonalProjection (J z))
  let r := K.orthogonalProjection z
  have hr : J r ∈ massSpace J K := ⟨r, rfl⟩
  calc
    _ = ‖J z - (massSpace J K).starProjection (J z)‖ := by
      rw [map_sub, hp, norm_sub_rev]
    _ ≤ ‖J z - J r‖ := projection_error_le (massSpace J K) (J z) hr
    _ = ‖J (z - r)‖ := by rw [map_sub]
    _ ≤ C ^ 2 * h * ‖z - r‖ := M.ritz_mass_approximation z
    _ ≤ C ^ 2 * h * (C * h * M.graphRegularity z) :=
      mul_le_mul_of_nonneg_left (M.ritz_energy_approximation g)
        (mul_nonneg (sq_nonneg C) M.mesh_pos.le)
    _ ≤ C ^ 2 * h * (C * h * (C * ‖g‖)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (M.stokes_regularity g)
        (mul_nonneg hC M.mesh_pos.le)) (mul_nonneg (sq_nonneg C) M.mesh_pos.le)
    _ = C ^ 4 * h ^ 2 * ‖g‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg C)) (sq_nonneg h))
      (norm_nonneg g)

end Lift

noncomputable section Filters

variable (J : V →L[ℝ] H) (K : Submodule ℝ V) [FiniteDimensional ℝ K]
  (hJ : Function.Injective J)

local instance : NormedRing (massSpace J K →L[ℝ] massSpace J K) :=
  ContinuousLinearMap.toNormedRing

/-- Lift the actual ambient Galerkin exponential to the space controlling
convection by decoding the finite element velocity and using its stronger
Sobolev realization. -/
noncomputable def liftedAmbientGalerkinFlow (D : K →L[ℝ] X) (t : ℝ) : H →L[ℝ] X :=
  D.comp ((energyCoordinate J K hJ).comp
    ((NormedSpace.exp ℝ ((-t) • massStokes J K hJ)).comp (massSpace J K).orthogonalProjection))

omit [CompleteSpace H] [CompleteSpace V] in
/-- Including the lifted filter in the mass space recovers the same
Galerkin exponential and projection. -/
theorem lifted_ambient_galerkin_flow_mass (D : K →L[ℝ] X) (ιX : X →L[ℝ] V)
    (hD : ∀ z, ιX (D z) = (z : V)) (t : ℝ) :
    (J.comp ιX).comp (liftedAmbientGalerkinFlow J K hJ D t) =
      ambientGalerkinFlow J K hJ t := by
  ext g
  simp only [ContinuousLinearMap.comp_apply, liftedAmbientGalerkinFlow, ambientGalerkinFlow, hD,
    energyCoordinate_coe]
  rfl

/-- The lift of the Galerkin heat step is the Ritz projection of the
continuous Stokes reconstruction of the Galerkin graph filter. -/
theorem lifted_ambient_galerkin_flow_ritz (D : K →L[ℝ] X) (t : ℝ) (g : H) :
    liftedAmbientGalerkinFlow J K hJ D t g =
      D (K.orthogonalProjection (J.adjoint (ambientGalerkinGraph J K hJ t g))) := by
  let z := NormedSpace.exp ℝ ((-t) • massStokes J K hJ) ((massSpace J K).orthogonalProjection g)
  change D (energyCoordinate J K hJ z) =
    D (K.orthogonalProjection (J.adjoint (massStokes J K hJ z : H)))
  exact congrArg D (ritz_reconstruction J K hJ (energyCoordinate J K hJ z)).symm

end Filters

section Family

variable (J : V →L[ℝ] H) (hJ : Function.Injective J)
  (K : I → Submodule ℝ V) [∀ i, FiniteDimensional ℝ (K i)]
variable {μ : Measure E} (inc : H →ₗᵢ[ℝ] Lp E 2 μ) {h : I → ℝ} {C : ℝ}
variable (M : ∀ i, DirichletFEMesh μ J (K i) hJ inc (h i) C)

/-- The common strong space used to compare mesh velocities and continuous
Stokes reconstructions. The required norms are the same physical
seminorms on the overlap with each mesh's regular velocity space. -/
structure SharedConvectionSpace where
  /-- Inclusion of the stronger space in the energy space. -/
  energyInclusion : X →L[ℝ] V
  /-- Each finite element space represented in the stronger space. -/
  discrete : ∀ i, K i →L[ℝ] X
  /-- The continuous Stokes reconstruction into the stronger space. -/
  reconstruct : H →L[ℝ] X
  /-- The representation of a finite element velocity agrees in energy space. -/
  discrete_spec : ∀ i z, energyInclusion (discrete i z) = (z : V)
  /-- The reconstruction in energy space is the adjoint of the mass inclusion. -/
  reconstruct_spec : ∀ g, energyInclusion (reconstruct g) = J.adjoint g
  /-- The common essential-supremum seminorm. -/
  supNorm : Seminorm ℝ X
  /-- The supremum seminorm agrees on each mesh's regular subspace. -/
  sup_spec : ∀ i x, energyInclusion x ∈ regularVelocitySpace J (K i) →
    supNorm x = (M i).supNorm (energyInclusion x)
  /-- The convection norm is controlled by the energy norm and supremum. -/
  norm_bound : ∀ x, ‖x‖ ≤ ‖energyInclusion x‖ + supNorm x

variable (S : SharedConvectionSpace (X := X) J hJ K inc M)

/-- The mass-projected start converges in the common convection norm for
data in the continuous Stokes graph domain. -/
theorem finite_element_lifted_initial_tendsto {l : Filter I}
    (hm : Tendsto h l (𝓝 0)) (g : H) :
    Tendsto (fun i => S.discrete i (massProjection J (K i) hJ (J (J.adjoint g)))) l
      (𝓝 (S.reconstruct g)) := by
  apply vanishing_error
  · simpa only [zero_mul] using
      (finite_element_lift_coefficient_tendsto hm C).mul (tendsto_const_nhds (x := ‖g‖))
  · exact Eventually.of_forall fun i =>
      finite_element_initial_lift_error J hJ (K i) inc (M i) S.energyInclusion
        (S.discrete i) S.reconstruct (S.discrete_spec i) S.reconstruct_spec
        S.supNorm (S.sup_spec i) S.norm_bound g

/-- The actual finite element filters converge strongly from the mass
space to the shared convection space at every fixed positive step.
The limiting filter is the continuous Stokes reconstruction composed
with the graph spectral filter. Its mass image is the real heat filter. -/
theorem finite_element_lifted_filters_tendsto {ι : Type*} (b : HilbertBasis ι ℝ H)
    {l : Filter I} (hC : 0 ≤ C) (hm : Tendsto h l (𝓝 0)) {t : ℝ} (ht : 0 < t) :
    let F := S.reconstruct.comp (realOperatorCfc b (inverseHeatGraph t) (continuousInverse J))
    StrongOperatorLimit l (fun i => liftedAmbientGalerkinFlow J (K i) hJ (S.discrete i) t) F ∧
      (J.comp S.energyInclusion).comp F = realOperatorCfc b (inverseHeat t) (continuousInverse J) := by
  have hR : (J.comp S.energyInclusion).comp S.reconstruct = continuousInverse J := by
    ext g
    simp [continuousInverse, S.reconstruct_spec]
  have hpos : (continuousInverse J).IsPositive := J.isPositive_self_comp_adjoint
  have hp : ∀ᶠ i in l, (discreteInverse J (K i)).IsPositive :=
    Eventually.of_forall fun i => (variational_inverses_positive J (K i)).2
  apply inverse_spectral_reconstructed_filter_limit b _ S.reconstruct (J.comp S.energyInclusion)
    (finiteElementLiftErrorCoefficient C ∘ h) ht
    (finite_element_inverses_tendsto J hJ K inc M hC hm) hp hpos
    (finite_element_lift_coefficient_tendsto hm C) hR
  refine Eventually.of_forall fun i g => ?_
  rw [← ambient_galerkin_graph_eq_cfc J (K i) hJ b ht,
    lifted_ambient_galerkin_flow_ritz]
  exact finite_element_ritz_lift_error J hJ (K i) inc (M i) S.energyInclusion
    (S.discrete i) S.reconstruct (S.discrete_spec i) S.reconstruct_spec
    S.supNorm (S.sup_spec i) S.norm_bound
    (ambientGalerkinGraph J (K i) hJ t g)

end Family

section AmbientSpace

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

private theorem strong_limit_comp {U Z : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {l : Filter I}
    {Lh : I → U →L[ℝ] X} {L : U →L[ℝ] X} (hL : StrongOperatorLimit l Lh L)
    (P : Y →L[ℝ] U) (Q : X →L[ℝ] Z) :
    StrongOperatorLimit l (fun i => Q.comp ((Lh i).comp P)) (Q.comp (L.comp P)) := by
  constructor
  · intro y
    exact (Q.continuous.tendsto _).comp (hL.strong (P y))
  · obtain ⟨C, hC⟩ := hL.isBounded
    refine ⟨‖Q‖ * (C * ‖P‖), ?_⟩
    filter_upwards [hC] with i hi
    calc
      _ ≤ ‖Q‖ * ‖(Lh i).comp P‖ := Q.opNorm_comp_le _
      _ ≤ ‖Q‖ * (‖Lh i‖ * ‖P‖) :=
        mul_le_mul_of_nonneg_left ((Lh i).opNorm_comp_le P) (norm_nonneg Q)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hi (norm_nonneg P)) (norm_nonneg Q)

private theorem lifted_subspace_projection (S : Submodule ℝ Y) [S.HasOrthogonalProjection]
    (K : Submodule ℝ S) [FiniteDimensional ℝ K] :
    (K.map S.subtype).starProjection = S.subtypeL.comp (K.starProjection.comp S.orthogonalProjection) := by
  have hle : K.map S.subtype ≤ S := by
    rintro _ ⟨x, hx, rfl⟩
    exact x.property
  ext x
  have hp := DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le hle) x
  have hs := S.subtypeₗᵢ.map_starProjection K (S.orthogonalProjection x)
  exact hp.symm.trans hs.symm

/-- Orthogonal projection onto each conforming mass subspace, viewed in
the full physical L² space, converges to the solenoidal orthogonal
projector. Here `S` is the continuous solenoidal subspace and the mesh
projection limit within `S` is the identity. -/
theorem finite_element_projectors_ambient_tendsto {l : Filter I}
    (S : Submodule ℝ Y) [S.HasOrthogonalProjection]
    (K : I → Submodule ℝ S) [∀ i, FiniteDimensional ℝ (K i)]
    (hP : StrongOperatorLimit l (fun i => (K i).starProjection) (ContinuousLinearMap.id ℝ S)) :
    StrongOperatorLimit l (fun i => ((K i).map S.subtype).starProjection) S.starProjection := by
  simp only [lifted_subspace_projection]
  simpa only [ContinuousLinearMap.id_comp, Submodule.starProjection] using
    strong_limit_comp hP S.orthogonalProjection S.subtypeL

/-- A lifted filter on the solenoidal mass space acts on the full physical
mass space by taking the solenoidal projection first. Strong convergence
and the uniform boundedness of the filters pass through that projection. -/
theorem finite_element_filters_ambient_tendsto {l : Filter I}
    (S : Submodule ℝ Y) [S.HasOrthogonalProjection]
    {Fh : I → S →L[ℝ] X} {F : S →L[ℝ] X} (hF : StrongOperatorLimit l Fh F) :
    StrongOperatorLimit l (fun i => (Fh i).comp S.orthogonalProjection)
      (F.comp S.orthogonalProjection) := by
  simpa only [ContinuousLinearMap.id_comp] using
    strong_limit_comp hF S.orthogonalProjection (ContinuousLinearMap.id ℝ X)

end AmbientSpace

end LRISAV.FiniteElement
