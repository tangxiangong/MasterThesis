import LRISAV.Defects
import LRISAV.SpectralStages
import LRISAV.ErrorDissipation
import LRISAV.NodalBounds

/-! Gradient estimates and summed dissipation for the actual Galerkin SAV
trajectory, downstream of the nodal and stage error theorem. -/

namespace LRISAV

open scoped BigOperators RealInnerProductSpace
open Set MeasureTheory

section Discrete

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {E J L : H →ₗ[ℝ] H} {B : H →ₗ[ℝ] H →ₗ[ℝ] H}

/-- On a uniform grid the time normalization in the SAV scheme agrees
with the exponential at the physical node. -/
theorem exact_scalar_at_grid_time (T τ : ℝ) (n : ℕ) :
    sExact (τ * T⁻¹) n = Real.exp (-((n : ℝ) * τ) / T) := by
  unfold sExact
  congr 1
  rw [div_eq_mul_inv]
  ring

private theorem scalar_grid_bounds {T τ : ℝ} (hT : 0 < T) (hτ : 0 ≤ τ) (n N : ℕ)
    (hn : n ≤ N) (hgrid : (N : ℝ) * τ ≤ T) :
    0 < sExact (τ * T⁻¹) n ∧ sExact (τ * T⁻¹) n ≤ 1 ∧
      (sExact (τ * T⁻¹) n)⁻¹ ≤ Real.exp 1 := by
  rw [exact_scalar_at_grid_time]
  exact reference_scalar_bounds hT (by positivity)
    ((mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hτ).trans hgrid)

private theorem convection_size (D : TemporalBounds E J L B) (j : Variant)
    (v u : H) (hu : ‖J u‖ ≤ D.M) (hx : ‖J (stageFilter E j v - stageFilter E j u)‖ ≤ 1) :
    ‖B (stageFilter E j v) (stageFilter E j v)‖ ≤ 4 * D.M ^ 3 := by
  have hM := zero_le_one.trans D.one_le
  have hy := (provisional_bounds D j v u hu hx).1
  calc
    _ ≤ D.M * ‖J (stageFilter E j v)‖ * ‖J (stageFilter E j v)‖ := D.strong_convection _ _
    _ ≤ D.M * (2 * D.M) * (2 * D.M) := by gcongr
    _ = _ := by ring

/-- The constant for the absolute one-step scalar error increment. It
combines the force and force-error pairings, the backward difference
defect and the known nodal velocity and scalar error constant `C`. -/
noncomputable def scalarIncrementConstant (M T C : ℝ) : ℝ :=
  (T⁻¹ + 2 * Real.exp 1 + 1) *
    (C + 4 * M ^ 3 * C + 3 * M ^ 4 * C + (T⁻¹) ^ 2 + Real.exp 1 * M ^ 4)

/-- Once nodal convergence and the unit fractional stage bound hold, the
actual SAV scalar error changes by at most a constant times `τ²` per step.
This follows from the subtracted scalar equation, using the two discrete
nonlinear pairings and the scalar reference defect. -/
theorem actual_scalar_error_increment (D : TemporalBounds E J L B) (j : Variant)
    (v U : ℕ → H) (S : ℕ → ℝ) (N i : ℕ) {τ T C : ℝ}
    (hT : 0 < T) (hτ : 0 < τ) (hgrid : (N : ℝ) * τ ≤ T) (hi : i < N)
    (steps : IsTrajectory E B j v S N τ (τ * T⁻¹))
    (hU : ∀ n ≤ N, ‖J (U n)‖ ≤ D.M)
    (hinc : ‖U (i+1) - U i‖ + ‖E (U i) - U i‖ ≤ D.M * τ)
    (hx : ‖J (stageError E j v U i)‖ ≤ 1)
    (herror : ∀ n ≤ N, ‖v n - U n‖ + |savError (τ * T⁻¹) S n| ≤ C * τ) :
    |savError (τ * T⁻¹) S (i+1) - savError (τ * T⁻¹) S i| ≤
      scalarIncrementConstant D.M T C * τ ^ 2 := by
  let M := D.M
  let κ := T⁻¹
  let δ := τ * κ
  let f := force E (fun a b => B a b) (v i) j
  let fref := force E (fun a b => B a b) (U i) j
  let s := sExact δ (i+1)
  let α := τ / s
  let η := savError δ S
  let ε := s - sExact δ i + δ*s - α * ⟪fref, U (i+1)⟫
  let P := C + 4 * M^3 * C + 3 * M^4 * C + κ^2 + Real.exp 1 * M^4
  have hM : 0 ≤ M := zero_le_one.trans D.one_le
  have hκ : 0 ≤ κ := inv_nonneg.mpr hT.le
  have hC : 0 ≤ C := by
    have hn := herror i hi.le
    exact nonneg_of_mul_nonneg_left (le_trans
      (add_nonneg (norm_nonneg _) (abs_nonneg _)) hn) hτ
  obtain ⟨hs, _, hsInv⟩ := scalar_grid_bounds hT hτ.le (i+1) N hi hgrid
  have hs' : 0 < s := hs
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have h₁ : 0 ≤ 4 * M^3 * C := by positivity
  have h₂ : 0 ≤ 3 * M^4 * C := by positivity
  have h₃ : 0 ≤ κ^2 + Real.exp 1 * M^4 := by positivity
  have hP₀ : C ≤ P := by dsimp [P]; linarith only [h₁, h₂, h₃]
  have hP₁ : 4 * M^3 * C ≤ P := by dsimp [P]; linarith only [hC, h₂, h₃]
  have hP₂ : 3 * M^4 * C ≤ P := by dsimp [P]; linarith only [hC, h₁, h₃]
  have hP₃ : κ^2 + Real.exp 1 * M^4 ≤ P := by dsimp [P]; linarith only [hC, h₁, h₂]
  have hv (n : ℕ) (hn : n ≤ N) : ‖v n - U n‖ ≤ C*τ := by
    linarith only [herror n hn, abs_nonneg (savError (τ * T⁻¹) S n)]
  have hy (n : ℕ) (hn : n ≤ N) : |η n| ≤ C*τ := by
    change |savError (τ * T⁻¹) S n| ≤ C*τ
    linarith only [herror n hn, norm_nonneg (v n - U n)]
  have hf : ‖f‖ ≤ 4 * M^3 := by
    dsimp [f]
    rw [force_eq_stage]
    apply (norm_forceFilter D j _).trans
    exact convection_size D j (v i) (U i) (hU i hi.le) hx
  have hx₀ : ‖stageError E j v U i‖ ≤ C*τ := by
    cases j with
    | a => exact hv i hi.le
    | b =>
      change ‖E (v i) - E (U i)‖ ≤ C*τ
      rw [← E.map_sub]
      exact (D.contractive _).trans (hv i hi.le)
  have ha : |⟪f, v (i+1) - U (i+1)⟫| ≤ P*τ := by
    calc
      _ ≤ ‖f‖ * ‖v (i+1) - U (i+1)‖ := abs_real_inner_le_norm _ _
      _ ≤ (4*M^3) * (C*τ) :=
        mul_le_mul hf (hv (i+1) hi) (norm_nonneg _) (by positivity)
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hP₁ hτ.le
  have hb : |⟪f - fref, U (i+1)⟫| ≤ P*τ := by
    have h := scalar_pair_difference D j (v i) (U i) (U (i+1)) (hU i hi.le) (hU (i+1) hi) hx
    exact h.trans <| calc
      _ ≤ (3*M^4) * (C*τ) := mul_le_mul_of_nonneg_left hx₀ (by positivity)
      _ ≤ P*τ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hP₂ hτ.le
  have hN : ((i+1 : ℕ) : ℝ) * δ ≤ 1 := by
    have h := (mul_le_mul_of_nonneg_right (by exact_mod_cast hi : ((i+1 : ℕ) : ℝ) ≤ (N : ℝ))
      hτ.le).trans hgrid
    calc
      _ = (((i+1 : ℕ) : ℝ) * τ) * κ := by dsimp [δ]; ring
      _ ≤ T * κ := mul_le_mul_of_nonneg_right h hκ
      _ = 1 := mul_inv_cancel₀ hT.ne'
  have hε : |ε/τ| ≤ P*τ := by
    have he := scalar_reference_defect_bound D j (U i) (U (i+1)) i hτ.le hκ hN
      (hU i hi.le) hinc
    rw [abs_div, abs_of_pos hτ, div_le_iff₀ hτ]
    refine he.trans ?_
    simpa [pow_two, mul_assoc] using mul_le_mul_of_nonneg_right hP₃ (sq_nonneg τ)
  have heq := scalar_error_equation (E (v i)) f fref (v (i+1)) (U (i+1)) (steps i hi)
    (show ε = s - sExact δ i + δ*s - α * ⟪fref, U (i+1)⟫ from rfl)
  have heq' : η (i+1) - η i =
      -τ * κ * η (i+1) + τ * s⁻¹ * (⟪f, v (i+1) - U (i+1)⟫ + ⟪f - fref, U (i+1)⟫)
        - τ * (ε/τ) := by
    have hh : τ * (ε / τ) = ε := by field_simp
    rw [hh]
    change (1 + δ) * η (i+1) - η i =
      α * (⟪f, v (i+1) - U (i+1)⟫ + ⟪f - fref, U (i+1)⟫) - ε at heq
    dsimp only [δ, α] at heq
    rw [div_eq_mul_inv] at heq
    linear_combination heq
  have h := scalar_increment_bound hτ.le hκ (inv_nonneg.mpr hs'.le) heq'
    ((hy (i+1) hi).trans (mul_le_mul_of_nonneg_right hP₀ hτ.le)) ha hb hε
  have hsInv' : s⁻¹ ≤ Real.exp 1 := hsInv
  apply h.trans
  unfold scalarIncrementConstant
  change (κ + 2 * s⁻¹ + 1) * P * τ^2 ≤ (κ + 2 * Real.exp 1 + 1) * P * τ^2
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hsInv']) hP)
    (sq_nonneg τ)

/-- The coefficient of the nonlinear update is uniformly bounded by
the numerical modified-energy law and the exponential normalization. -/
theorem trajectory_normalized_coefficient (D : TemporalBounds E J L B) (j : Variant)
    (v U : ℕ → H) (S : ℕ → ℝ) (N i : ℕ) {τ T : ℝ}
    (hT : 0 < T) (hτ : 0 ≤ τ) (hgrid : (N : ℝ) * τ ≤ T) (hi : i ≤ N)
    (hv₀ : v 0 = U 0) (hS₀ : S 0 = 1) (hU₀ : ‖J (U 0)‖ ≤ D.M)
    (steps : IsTrajectory E B j v S N τ (τ * T⁻¹)) :
    |(τ / sExact (τ * T⁻¹) i) * S i| ≤ Real.exp 1 * (D.M^2 + 1) * τ := by
  have hM := zero_le_one.trans D.one_le
  have hu : ‖U 0‖ ≤ D.M^2 := (D.physical_embedding _).trans <| by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left hU₀ hM
  have he := numerical_energy D.contractive j v S N (mul_nonneg hτ (inv_nonneg.mpr hT.le)) steps i hi
  rw [hv₀, hS₀] at he
  unfold energy at he
  have hES : S i ^ 2 ≤ (D.M^2 + 1)^2 := by
    nlinarith only [he, sq_nonneg ‖v i‖, pow_le_pow_left₀ (norm_nonneg _) hu 2, sq_nonneg D.M]
  have hS : |S i| ≤ D.M^2 + 1 :=
    (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by simpa only [sq_abs] using hES)
  obtain ⟨hs, _, hsinv⟩ := scalar_grid_bounds hT hτ i N hi hgrid
  rw [div_eq_mul_inv, abs_mul, abs_of_nonneg (mul_nonneg hτ (inv_nonneg.mpr hs.le))]
  calc
    _ ≤ (τ * Real.exp 1) * (D.M^2 + 1) := mul_le_mul
      (mul_le_mul_of_nonneg_left hsinv hτ) hS (abs_nonneg _) (by positivity)
    _ = _ := by ring

end Discrete

section Grid

variable {ι H W : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

/-- The nodal and time-summed gradient comparison with the exact solution.
The raw-node estimate applies to the LRIa variant. `gu` supplies exact
gradients at the nodes, and `R` is the common error bound. -/
structure GridGradientBounds (G : H →L[ℝ] W) (E : H → H) (j : Variant)
    (v : ℕ → H) (gu : ℕ → W) (N : ℕ) (τ T R : ℝ) : Prop where
  /-- Nodal gradient error of the filtered predecessor, at the next time. -/
  filtered : ∀ i < N, ‖G (E (v i)) - gu (i+1)‖ ≤ R
  /-- Nodal gradient error of the raw LRIa node. -/
  raw : j = .a → ∀ i < N, ‖G (v (i+1)) - gu (i+1)‖ ≤ R
  /-- Filtered gradient error in the time-weighted squared norm. -/
  filteredSum : Real.sqrt (τ * ∑ i ∈ Finset.range N, ‖G (E (v i)) - gu (i+1)‖^2)
    ≤ Real.sqrt T * R
  /-- Raw LRIa gradient error in the time-weighted squared norm. -/
  rawSum : j = .a →
    Real.sqrt (τ * ∑ i ∈ Finset.range N, ‖G (v (i+1)) - gu (i+1)‖^2) ≤ Real.sqrt T * R

/-- The gradient constant for both schemes is determined by the Stokes
smoothing bound, the nodal velocity error coefficient, the force bound
and the already bounded SAV stage and scalar. -/
noncomputable def gridGradientConstant (ν M C Cf : ℝ) : ℝ :=
  (Real.sqrt ν)⁻¹ * (C + 2*Cf + Real.exp 1 * (M^2 + 1) * (4*M^3))

/-- The actual uniform Galerkin stage trajectory yields the filtered and
LRIa raw gradient estimates at each node and in time-weighted ℓ².
The mild formula comes from the Galerkin ODE and the numerical coefficient
from its modified-energy estimate. The spatial gradient comparison is
the one for the reference Galerkin trajectory. -/
theorem actual_grid_gradient_bounds (b : OrthonormalBasis ι ℝ H) (μ : ι → ℝ)
    (G : H →L[ℝ] W) (B : H →ₗ[ℝ] H →ₗ[ℝ] H) (j : Variant)
    (D : TemporalBounds (spectralFlow b μ τ).toLinearMap (spectralStageMap b μ β)
      (spectralEnergyMap b μ) B)
    (v : ℕ → H) (U : ℝ → H) (S : ℕ → ℝ) (gu : ℕ → W) (N : ℕ)
    {ν T h C Cf Cspace : ℝ} (hν : 0 < ν) (hT : 0 < T) (hτ : 0 < τ)
    (hμ : ∀ i, 0 < μ i) (hh : 0 ≤ h) (hC : 0 ≤ C) (hCx : 0 ≤ Cspace)
    (hgrid : (N : ℝ)*τ = T) (hv₀ : v 0 = U 0) (hS₀ : S 0 = 1)
    (hform : ∀ v, ⟪spectralMultiplier b μ v, v⟫ = ν * ‖G v‖^2)
    (steps : IsTrajectory (spectralFlow b μ τ).toLinearMap B j v S N τ (τ*T⁻¹))
    (hforce : ∀ r ∈ Icc 0 T, ‖B (U r) (U r)‖ ≤ Cf)
    (hforceCont : ContinuousOn (fun r => B (U r) (U r)) (Icc 0 T))
    (hODE : ∀ r ∈ Icc 0 T, HasDerivWithinAt U
      (-spectralOperator b μ (U r) - B (U r) (U r)) (Icc 0 T) r)
    (href : ∀ n ≤ N, ‖spectralStageMap b μ β (U ((n : ℝ)*τ))‖ ≤ D.M)
    (hstage : ∀ n ≤ N, ‖spectralStageMap b μ β
      (stageError (spectralFlow b μ τ).toLinearMap j v (fun k => U ((k : ℝ)*τ)) n)‖ ≤ 1)
    (hnodal : ∀ n ≤ N, ‖v n - U ((n : ℝ)*τ)‖ ≤ C * τ)
    (hspace : ∀ n ≤ N, ‖G (U ((n : ℝ)*τ)) - gu n‖ ≤ Cspace*h) :
    GridGradientBounds G (spectralFlow b μ τ) j v gu N τ T
      (gridGradientConstant ν D.M C Cf * Real.sqrt τ + Cspace*h) := by
  let E := spectralFlow b μ
  let F : ℝ → H := fun r => B (U r) (U r)
  let R := gridGradientConstant ν D.M C Cf * Real.sqrt τ + Cspace*h
  have hM : 0 ≤ D.M := zero_le_one.trans D.one_le
  have hF : 0 ≤ Cf := (norm_nonneg _).trans (hforce 0 ⟨le_rfl, hT.le⟩)
  have hR : 0 ≤ R := by dsimp [R, gridGradientConstant]; positivity
  have hnode (i : ℕ) (hi : i < N) :
      ‖G (E τ (v i)) - gu (i+1)‖ ≤ R ∧
      (j = .a → ‖G (v (i+1)) - gu (i+1)‖ ≤ R) := by
    let t := (i : ℝ)*τ
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have hidx : ((i+1 : ℕ) : ℝ)*τ = t+τ := by simp [t, add_mul]
    have ht' : t+τ ≤ T := by
      rw [← hidx, ← hgrid]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hτ.le
    have hsub : Icc t (t+τ) ⊆ Icc 0 T := Icc_subset_Icc ht ht'
    have hr : MapsTo (fun r : ℝ => t+r) (Icc 0 τ) (Icc t (t+τ)) := fun r hr =>
      ⟨le_add_of_nonneg_right hr.1, add_le_add_left hr.2 _⟩
    have hFc : ContinuousOn F (Icc t (t+τ)) := hforceCont.mono hsub
    have hFshift : ContinuousOn (fun r => F (t+r)) (Icc 0 τ) :=
      hFc.comp (continuous_const.add continuous_id).continuousOn hr
    have hI : IntervalIntegrable (fun r => E (τ-r) (F (t+r))) volume 0 τ :=
      (((continuous_diagonalHeat b μ).comp (continuous_const.sub continuous_id)).continuousOn
        |>.clm_apply hFshift).intervalIntegrable_of_Icc hτ.le
    have hm := diagonal_mild_step b μ F U hτ.le hFc (fun r hr =>
      (hODE r (hsub hr)).mono hsub)
    rw [← hidx] at hm
    have hc :=
      trajectory_normalized_coefficient D j v (fun k => U ((k : ℝ)*τ)) S N (i+1)
        hT hτ.le hgrid.le hi (by simpa using hv₀) hS₀ (href 0 (by omega)) steps
    have hconv : j = .a → ‖B (v i) (v i)‖ ≤ 4 * D.M^3 := by
      intro heq
      simpa [heq, stageFilter] using convection_size D j (v i) (U t) (href i hi.le)
        (hstage i hi.le)
    have hbound := spectral_step_gradient_bounds b μ G (fun a₁ a₂ => B a₁ a₂) j
      (fun r => F (t+r)) (v i) (v (i+1)) (U t) (U (((i+1 : ℕ) : ℝ)*τ)) (gu (i+1))
      hν hτ hμ hform (fun r hmem => hforce _ (hsub (hr hmem))) hI hm (hnodal i hi.le)
      (hspace (i+1) hi) hc hconv (steps i hi)
    have hmarg : 0 ≤ (Real.sqrt ν)⁻¹ * (Real.exp 1 * (D.M^2 + 1) * (4*D.M^3))
        * Real.sqrt τ := by positivity
    refine ⟨hbound.1.trans ?_, hbound.2⟩
    dsimp only [R, gridGradientConstant]
    linarith only [hmarg]
  have hsumGrid : τ * (N : ℝ) ≤ T := by rw [mul_comm τ, hgrid]
  refine ⟨fun i hi => (hnode i hi).1, fun hj i hi => (hnode i hi).2 hj, ?_, ?_⟩
  · exact gradient_accumulated_bound (fun i => G (E τ (v i)) - gu (i+1)) N hτ.le hsumGrid hR
      (fun i hi => (hnode i hi).1)
  · exact fun hj => gradient_accumulated_bound (fun i => G (v (i+1)) - gu (i+1)) N hτ.le hsumGrid hR
      (fun i hi => (hnode i hi).2 hj)

end Grid

section Dissipation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {E J L : H →ₗ[ℝ] H} {B : H →ₗ[ℝ] H →ₗ[ℝ] H}

/-- The four dissipative error conclusions on a uniform grid, together
with the normalized scalar bound. Here `I` is the scalar increment
coefficient obtained from the actual scalar step equation. -/
structure GridErrorDissipation (E : H → H) (e : ℕ → H) (S : ℕ → ℝ) (N : ℕ)
    (τ T C I : ℝ) : Prop where
  /-- Maximum nodal velocity and auxiliary scalar energy error. -/
  nodal : ∀ n ≤ N, ‖e n‖^2 + (savError (τ*T⁻¹) S n)^2 ≤ 2*C^2*τ^2
  /-- Accumulated semigroup and velocity defect dissipation. -/
  velocitySum : (∑ i ∈ Finset.range N,
    (‖e i‖^2 - ‖E (e i)‖^2 + ‖e (i+1) - E (e i)‖^2)) ≤ 5*C^2*T*τ
  /-- Accumulated scalar increment dissipation. -/
  scalarIncrements : (∑ i ∈ Finset.range N,
    (savError (τ*T⁻¹) S (i+1) - savError (τ*T⁻¹) S i)^2) ≤ I^2*T*τ^3
  /-- Time-weighted scalar energy error. -/
  scalarSum : τ * (∑ i ∈ Finset.range N, (savError (τ*T⁻¹) S (i+1))^2) ≤ C^2*T*τ^2
  /-- Error in the ratio of the numerical and exact SAV variables. -/
  normalizedScalar : ∀ n ≤ N, |S n / sExact (τ*T⁻¹) n - 1| ≤ Real.exp 1 * (C*τ)

/-- Summed error dissipation for the actual numerical trajectory. The
absolute scalar increments are derived from the actual scalar equation
and the temporal errors rather than prescribed independently. -/
theorem actual_grid_error_dissipation (D : TemporalBounds E J L B) (j : Variant)
    (v U : ℕ → H) (S : ℕ → ℝ) (N : ℕ) {τ T C : ℝ}
    (hT : 0 < T) (hτ : 0 < τ) (hgrid : (N : ℝ)*τ = T)
    (steps : IsTrajectory E B j v S N τ (τ*T⁻¹))
    (hU : ∀ n ≤ N, ‖J (U n)‖ ≤ D.M)
    (hinc : ∀ i < N, ‖U (i+1) - U i‖ + ‖E (U i) - U i‖ ≤ D.M*τ)
    (hstage : ∀ n ≤ N, ‖J (stageError E j v U n)‖ ≤ 1)
    (hnodal : ∀ n ≤ N, ‖v n - U n‖ + |savError (τ*T⁻¹) S n| ≤ C*τ) :
    GridErrorDissipation E (fun i => v i - U i) S N τ T C (scalarIncrementConstant D.M T C) := by
  have hv (n : ℕ) (hn : n ≤ N) : ‖v n - U n‖ ≤ C*τ := by
    linarith only [hnodal n hn, abs_nonneg (savError (τ*T⁻¹) S n)]
  have hs (n : ℕ) (hn : n ≤ N) : |savError (τ*T⁻¹) S n| ≤ C*τ := by
    linarith only [hnodal n hn, norm_nonneg (v n - U n)]
  have hI (i : ℕ) (hi : i < N) := actual_scalar_error_increment D j v U S N i hT hτ hgrid.le hi
    steps hU (hinc i hi) (hstage i hi.le) hnodal
  obtain ⟨h1, h2, h3, h4⟩ :=
    summed_error_dissipation E (fun i => v i - U i) (savError (τ*T⁻¹) S)
      N hτ.le hgrid D.contractive hv hs hI
  refine ⟨h1, h2, h3, h4, ?_⟩
  intro n hn
  have htime : (n : ℝ)*τ ≤ T := by
    rw [← hgrid]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hτ.le
  rw [exact_scalar_at_grid_time]
  apply normalized_scalar_error hT (by positivity) htime
  simpa only [savError, exact_scalar_at_grid_time] using hs n hn

end Dissipation

/-- Section 6 gradient and dissipation conclusions from the convergence
hypotheses for the Galerkin schemes. The mesh-independent step threshold
also ensures the proven fractional stage bound lies in the unit ball.
The gradient constants and all dissipation coefficients are explicit in
the temporal error constant and the fixed analytic data. -/
theorem galerkin_gradient_dissipation {M K β T : ℝ} (hM₁ : 1 ≤ M) (hK : 0 ≤ K)
    (hβ₀ : (1/2 : ℝ) < β) (hβ₁ : β < 1) (hT : 0 < T) :
    ∃ τ₁ > 0, ∃ C ≥ 0, ∀ {ι H W : Type*} [Fintype ι] [NormedAddCommGroup H]
      [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup W] [NormedSpace ℝ W]
      [CompleteSpace W] (b : OrthonormalBasis ι ℝ H) (μ : ι → ℝ)
      (G : H →L[ℝ] W) (B : H →ₗ[ℝ] H →ₗ[ℝ] H) (j : Variant)
      (v : ℕ → H) (U : ℝ → H) (S : ℕ → ℝ) (gu : ℕ → W) (N : ℕ)
      (ν τ h Cf Cspace : ℝ),
      ∀ D : TemporalBounds (spectralFlow b μ τ).toLinearMap (spectralStageMap b μ β)
        (spectralEnergyMap b μ) B,
      let E := (spectralFlow b μ τ).toLinearMap
      let J := spectralStageMap b μ β
      let Ugrid := fun n : ℕ => U ((n : ℝ)*τ)
      D.M = M → 0 < ν → 0 < τ → τ ≤ τ₁ → (∀ i, 0 < μ i) →
      0 ≤ h → 0 ≤ Cspace → (N : ℝ)*τ = T → v 0 = U 0 → S 0 = 1 →
      (∀ a, ⟪spectralMultiplier b μ a, a⟫ = ν*‖G a‖^2) →
      IsTrajectory E B j v S N τ (τ*T⁻¹) →
      (∀ r ∈ Icc 0 T, ‖B (U r) (U r)‖ ≤ Cf) →
      ContinuousOn (fun r => B (U r) (U r)) (Icc 0 T) →
      (∀ r ∈ Icc 0 T, HasDerivWithinAt U
        (-spectralOperator b μ (U r) - B (U r) (U r)) (Icc 0 T) r) →
      (∀ n ≤ N, ‖J (Ugrid n)‖ ≤ M) →
      (∀ i < N, ‖Ugrid (i+1) - Ugrid i‖ + ‖E (Ugrid i) - Ugrid i‖ ≤ M*τ) →
      (τ ≤ 1 → ∀ n ≤ N, ‖stageDefectHistory E B j Ugrid τ n‖ ≤ K*τ) →
      (τ ≤ 1 → ∀ n ≤ N, ‖J (stageDefectHistory E B j Ugrid τ n)‖ ≤ K*τ^(1-β)) →
      (∀ n ≤ N, ‖G (Ugrid n) - gu n‖ ≤ Cspace*h) →
      GridGradientBounds G E j v gu N τ T (gridGradientConstant ν M C Cf * Real.sqrt τ + Cspace*h) ∧
      GridErrorDissipation E (fun i => v i - Ugrid i) S N τ T C (scalarIncrementConstant M T C) := by
  obtain ⟨τ₀, hτ₀, C, hC, htemporal⟩ :=
    galerkin_temporal_error hM₁ hK hβ₀ hβ₁ hT
  obtain ⟨τ₁, hτ₁, hcut, hunit⟩ :=
    exists_power_step_threshold hC hτ₀ zero_lt_one (sub_pos.mpr hβ₁)
  refine ⟨τ₁, hτ₁, C, hC, ?_⟩
  intro ι H W _ _ _ _ _ _ _ b μ G B j v U S gu N ν τ h Cf Cspace D
  dsimp only
  intro hDM hν hτ hsmall hμ hh hCx hgrid hv₀ hS₀ hform steps hforce hfcont hODE
    hU hinc hdef hdefβ hspace
  let E := (spectralFlow b μ τ).toLinearMap
  let Ugrid := fun n : ℕ => U ((n : ℝ)*τ)
  have hJlag (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (m : ℕ) (hm : 0 < m) (z : H) :
      ‖spectralStageMap b μ ρ ((E^m) z)‖ ≤ M * (((m : ℝ)*τ)^(-ρ)) * ‖z‖ :=
    (spectral_stage_lag b μ z hτ hμ hρ₀ hρ₁ m hm).trans (by
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by
        have hm' : 0 < (m : ℝ)*τ := mul_pos (Nat.cast_pos.mpr hm) hτ
        positivity) hM₁)
  have hv₀' : v 0 = Ugrid 0 := by simpa [Ugrid] using hv₀
  obtain ⟨hnodal, hstage⟩ := htemporal E (spectralStageMap b μ β) (spectralEnergyMap b μ)
    B D hDM j v Ugrid S N τ hτ hgrid.le hv₀' hS₀ steps
    (hJlag β ((by norm_num : (0 : ℝ) ≤ 1/2).trans hβ₀.le) hβ₁.le)
    (hJlag (1/2) (by norm_num) (by norm_num)) hU hinc hdef hdefβ
  have hs (n : ℕ) (hn : n ≤ N) : ‖spectralStageMap b μ β (stageError E j v Ugrid n)‖ ≤ 1 := by
    have hh := hstage (hsmall.trans hcut) n hn
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans (hh.trans (hunit hτ.le hsmall))
  have hnode (n : ℕ) (hn : n ≤ N) : ‖v n - Ugrid n‖ ≤ C*τ :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans (hnodal n hn)
  have hGu := actual_grid_gradient_bounds b μ G B j D v U S gu N hν hT hτ hμ hh hC hCx hgrid
    hv₀ hS₀ hform steps hforce hfcont hODE (hDM.symm ▸ hU) hs hnode hspace
  have hDu := actual_grid_error_dissipation D j v Ugrid S N hT hτ hgrid steps
    (hDM.symm ▸ hU) (hDM.symm ▸ hinc) hs hnodal
  simpa only [hDM] using And.intro hGu hDu

end LRISAV
