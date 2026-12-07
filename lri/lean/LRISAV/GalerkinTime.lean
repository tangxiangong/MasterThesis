import LRISAV.Galerkin
import LRISAV.SpectralStages
import LRISAV.DefectHistory
import LRISAV.GradientConclusions

/-! The semidiscrete Galerkin trajectory and the temporal LRI-SAV theorem. -/

namespace LRISAV

open Set MeasureTheory
open scoped RealInnerProductSpace BigOperators

variable {H W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The diagonal cancellation of the Galerkin convection pairing implies
skewness in the transported and test velocities by polarization. -/
theorem galerkin_skew_of_cancel (B : H →L[ℝ] H →L[ℝ] H)
    (h : ∀ a b, ⟪B a b, b⟫ = 0) (a b c : H) :
    ⟪B a b, c⟫ = -⟪B a c, b⟫ := by
  have e := h a (b + c)
  rw [map_add, inner_add_left, inner_add_right, inner_add_right,
    h a b, h a c, zero_add, add_zero] at e
  linarith only [e]

private noncomputable def graphConvectionConstant (ν lower C A K : ℝ) : ℝ :=
  let p := lower ^ ((0 : ℝ) - 1 / 2)
  let r := lower ^ ((0 : ℝ) - 1)
  let d := (Real.sqrt ν)⁻¹
  C * Real.sqrt r * d + C * (Real.sqrt (p * d)) ^ 2 + K * A * Real.sqrt r

private theorem graphConvectionConstant_nonneg {ν lower C A K : ℝ}
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hK : 0 ≤ K) :
    0 ≤ graphConvectionConstant ν lower C A K := by
  unfold graphConvectionConstant
  positivity

private theorem graph_convection_bounds {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ H) (μ : ι → ℝ) (B : H →L[ℝ] H →L[ℝ] H)
    (D : H →L[ℝ] W) (q : Seminorm ℝ H) {ν lower C A K : ℝ}
    (hν : 0 < ν) (hlower : 0 < lower) (hμ : ∀ i, lower ≤ μ i)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hform : ∀ z, ⟪spectralOperator b μ z, z⟫ = ν * ‖D z‖ ^ 2)
    (hskew : ∀ a v, ⟪B a v, v⟫ = 0)
    (hAgmon : ∀ z, q z ≤ A * Real.sqrt (‖z‖ * ‖spectralOperator b μ z‖))
    (hFirst : ∀ a v z, |⟪B a v, z⟫| ≤ K * q a * ‖spectralEnergyMap b μ v‖ * ‖z‖)
    (hLast : ∀ a v z, |⟪B a v, z⟫| ≤ K * ‖a‖ * ‖spectralEnergyMap b μ v‖ * q z)
    (hStrong : ∀ a v, ‖B a v‖ ≤ C * Real.sqrt (‖a‖ * ‖spectralOperator b μ a‖) * ‖D v‖)
    (hStrong₄ : ∀ a v, ‖B a v‖ ≤ C * Real.sqrt (‖a‖ * ‖D a‖) *
      Real.sqrt (‖D v‖ * ‖spectralOperator b μ v‖)) :
    let L := spectralOperator b μ
    let Q := spectralEnergyMap b μ
    let C' := graphConvectionConstant ν lower C A K
    (∀ a v, ‖B a v‖ ≤ C' * ‖Q a‖ * ‖L v‖) ∧
    (∀ a v, ‖B a v‖ ≤ C' * ‖L a‖ * ‖Q v‖) ∧
    (∀ a v z, |⟪B a v, z⟫| ≤ C' * ‖a‖ * ‖L v‖ * ‖Q z‖) ∧
    (∀ a v z, |⟪B a v, z⟫| ≤ C' * ‖L a‖ * ‖v‖ * ‖Q z‖) := by
  let L := spectralOperator b μ
  let Q := spectralEnergyMap b μ
  let p := lower ^ ((0 : ℝ) - 1 / 2)
  let r := lower ^ ((0 : ℝ) - 1)
  let d := (Real.sqrt ν)⁻¹
  let C' := graphConvectionConstant ν lower C A K
  have hp : 0 ≤ p := Real.rpow_nonneg hlower.le _
  have hr : 0 ≤ r := Real.rpow_nonneg hlower.le _
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hC' : 0 ≤ C' := graphConvectionConstant_nonneg hC hA hK
  have hD (z : H) : ‖D z‖ = d * ‖Q z‖ :=
    spectral_gradient_norm b μ D z hν (fun i => hlower.trans_le (hμ i)) (hform z)
  have hQL (z : H) : ‖Q z‖ ≤ p * ‖L z‖ := by
    have h := spectral_graph_comparison b μ z hlower hμ (show (1/2 : ℝ) ≤ 1 by norm_num)
    unfold p
    rw [show (0 : ℝ) - 1 / 2 = 1 / 2 - 1 by ring]
    simpa only [L, Q, spectralEnergyMap, spectralStageMap, spectralOperator_apply,
      ContinuousLinearMap.coe_coe, Real.rpow_one] using h
  have hHQ (z : H) : ‖z‖ ≤ p * ‖Q z‖ := by
    have h := spectral_graph_comparison b μ z hlower hμ (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    simpa only [p, Q, spectralEnergyMap, spectralStageMap, spectralOperator_apply,
      ContinuousLinearMap.coe_coe, Real.rpow_zero, spectral_multiplier_one] using h
  have hHL (z : H) : ‖z‖ ≤ r * ‖L z‖ := by
    have h := spectral_graph_comparison b μ z hlower hμ (show (0 : ℝ) ≤ 1 by norm_num)
    simpa only [r, L, spectralOperator_apply, Real.rpow_zero, Real.rpow_one,
      spectral_multiplier_one] using h
  have hsqrt (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      Real.sqrt (a * b ^ 2) = Real.sqrt a * b := by rw [Real.sqrt_mul ha, Real.sqrt_sq hb]
  have hrootL (z : H) : Real.sqrt (‖z‖ * ‖L z‖) ≤ Real.sqrt r * ‖L z‖ := by
    calc
      _ ≤ Real.sqrt (r * ‖L z‖ ^ 2) := Real.sqrt_le_sqrt (by
        rw [pow_two, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hHL z) (norm_nonneg _))
      _ = _ := hsqrt r _ hr (norm_nonneg _)
  have hrootQ (z : H) : Real.sqrt (‖z‖ * ‖D z‖) ≤ Real.sqrt (p * d) * ‖Q z‖ := by
    calc
      _ ≤ Real.sqrt ((p * d) * ‖Q z‖ ^ 2) := Real.sqrt_le_sqrt (by
        rw [hD]
        calc
          _ ≤ (p * ‖Q z‖) * (d * ‖Q z‖) :=
            mul_le_mul_of_nonneg_right (hHQ z) (by positivity)
          _ = _ := by ring)
      _ = _ := hsqrt (p * d) _ (mul_nonneg hp hd) (norm_nonneg _)
  have hrootD (z : H) : Real.sqrt (‖D z‖ * ‖L z‖) ≤ Real.sqrt (p * d) * ‖L z‖ := by
    calc
      _ ≤ Real.sqrt ((p * d) * ‖L z‖ ^ 2) := Real.sqrt_le_sqrt (by
        rw [hD]
        calc
          _ ≤ (d * (p * ‖L z‖)) * ‖L z‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hQL z) hd) (norm_nonneg _)
          _ = _ := by ring)
      _ = _ := hsqrt (p * d) _ (mul_nonneg hp hd) (norm_nonneg _)
  have hq (z : H) : q z ≤ (A * Real.sqrt r) * ‖L z‖ := by
    exact (hAgmon z).trans ((mul_le_mul_of_nonneg_left (hrootL z) hA).trans_eq (by ring))
  have hc₁ : C * Real.sqrt r * d ≤ C' := by
    change C * Real.sqrt r * d ≤
      C * Real.sqrt r * d + C * (Real.sqrt (p * d)) ^ 2 + K * A * Real.sqrt r
    have e₁ : 0 ≤ C * (Real.sqrt (p * d)) ^ 2 := by positivity
    have e₂ : 0 ≤ K * A * Real.sqrt r := by positivity
    linarith
  have hc₂ : C * (Real.sqrt (p * d)) ^ 2 ≤ C' := by
    change C * (Real.sqrt (p * d)) ^ 2 ≤
      C * Real.sqrt r * d + C * (Real.sqrt (p * d)) ^ 2 + K * A * Real.sqrt r
    have e₁ : 0 ≤ C * Real.sqrt r * d := by positivity
    have e₂ : 0 ≤ K * A * Real.sqrt r := by positivity
    linarith
  have hc₃ : K * A * Real.sqrt r ≤ C' := by
    change K * A * Real.sqrt r ≤
      C * Real.sqrt r * d + C * (Real.sqrt (p * d)) ^ 2 + K * A * Real.sqrt r
    have e₁ : 0 ≤ C * Real.sqrt r * d := by positivity
    have e₂ : 0 ≤ C * (Real.sqrt (p * d)) ^ 2 := by positivity
    linarith
  dsimp only []
  change (∀ a v, ‖B a v‖ ≤ C' * ‖Q a‖ * ‖L v‖) ∧
    (∀ a v, ‖B a v‖ ≤ C' * ‖L a‖ * ‖Q v‖) ∧
    (∀ a v z, |⟪B a v, z⟫| ≤ C' * ‖a‖ * ‖L v‖ * ‖Q z‖) ∧
    (∀ a v z, |⟪B a v, z⟫| ≤ C' * ‖L a‖ * ‖v‖ * ‖Q z‖)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a v
    calc
      ‖B a v‖ ≤ C * Real.sqrt (‖a‖ * ‖D a‖) * Real.sqrt (‖D v‖ * ‖L v‖) := hStrong₄ a v
      _ ≤ C * (Real.sqrt (p * d) * ‖Q a‖) * (Real.sqrt (p * d) * ‖L v‖) := by
        gcongr
        · exact hrootQ a
        · exact hrootD v
      _ = (C * (Real.sqrt (p * d)) ^ 2) * ‖Q a‖ * ‖L v‖ := by ring
      _ ≤ _ := by gcongr
  · intro a v
    calc
      ‖B a v‖ ≤ C * Real.sqrt (‖a‖ * ‖L a‖) * ‖D v‖ := hStrong a v
      _ ≤ C * (Real.sqrt r * ‖L a‖) * (d * ‖Q v‖) := by
        rw [hD]
        gcongr
        exact hrootL a
      _ = (C * Real.sqrt r * d) * ‖L a‖ * ‖Q v‖ := by ring
      _ ≤ _ := by gcongr
  · intro a v z
    rw [galerkin_skew_of_cancel B hskew a v z, abs_neg]
    calc
      _ ≤ K * ‖a‖ * ‖Q z‖ * q v := hLast a z v
      _ ≤ K * ‖a‖ * ‖Q z‖ * ((A * Real.sqrt r) * ‖L v‖) := by
        gcongr
        exact hq v
      _ = (K * A * Real.sqrt r) * ‖a‖ * ‖L v‖ * ‖Q z‖ := by ring
      _ ≤ _ := by gcongr
  · intro a v z
    rw [galerkin_skew_of_cancel B hskew a v z, abs_neg]
    calc
      _ ≤ K * q a * ‖Q z‖ * ‖v‖ := hFirst a z v
      _ ≤ K * ((A * Real.sqrt r) * ‖L a‖) * ‖Q z‖ * ‖v‖ := by
        gcongr
        exact hq a
      _ = (K * A * Real.sqrt r) * ‖L a‖ * ‖v‖ * ‖Q z‖ := by ring
      _ ≤ _ := by gcongr

set_option maxHeartbeats 1500000 in
/-- Nodal, gradient, and dissipation bounds for the actual semidiscrete
Galerkin equation. The common constant depends on the initial mass and Stokes bounds, the
viscosity, the spectral lower bound, spatial convection and interpolation
bounds, and the final time. The proof derives the force variation and
both accumulated defects from the supplied Galerkin equation and uses
the same reference solution in the numerical error. -/
theorem semidiscrete_sav_bounds {T ν lower C A₀ K L₀ β : ℝ}
    (hT : 0 < T) (hν : 0 < ν) (hlower : 0 < lower) (hC : 0 ≤ C)
    (hA₀ : 0 ≤ A₀) (hK : 0 ≤ K) (hL₀ : 0 ≤ L₀)
    (hβ₀ : 1 / 2 < β) (hβ₁ : β < 1) :
    ∃ Ctime ≥ 0, ∃ τg > 0, ∃ Cgrad ≥ 0, ∃ Cinc ≥ 0, ∀ {V G : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      [FiniteDimensional ℝ V] [CompleteSpace V] [NormedAddCommGroup G] [NormedSpace ℝ G]
      (A : V →L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] V) (D : V →L[ℝ] G)
      (q : Seminorm ℝ V) (U : ℝ → V),
      A.toLinearMap.IsSymmetric →
      (∀ z, lower * ‖z‖ ^ 2 ≤ ⟪A z, z⟫) →
      (∀ z, ⟪A z, z⟫ = ν * ‖D z‖ ^ 2) →
      (∀ a b, ⟪B a b, b⟫ = 0) →
      (∀ a b, |⟪B a b, a⟫| ≤ C * ‖D b‖ * ‖a‖ * ‖D a‖) →
      (∀ a b, ‖B a b‖ ≤ C * Real.sqrt (‖a‖ * ‖A a‖) * ‖D b‖) →
      (∀ a b, ‖B a b‖ ≤ C * Real.sqrt (‖a‖ * ‖D a‖) * Real.sqrt (‖D b‖ * ‖A b‖)) →
      (∀ z, q z ≤ A₀ * Real.sqrt (‖z‖ * ‖A z‖)) →
      (∀ a b z, |⟪B a b, z⟫| ≤ K * q a * (Real.sqrt ν * ‖D b‖) * ‖z‖) →
      (∀ a b z, |⟪B a b, z⟫| ≤ K * ‖a‖ * (Real.sqrt ν * ‖D b‖) * q z) →
      (∀ t ∈ Icc 0 T, HasDerivWithinAt U (galerkinField A B (U t)) (Icc 0 T) t) →
      ‖U 0‖ ≤ L₀ → ‖A (U 0)‖ ≤ L₀ →
      ∀ (j : Variant) (v : ℕ → V) (S : ℕ → ℝ) (N : ℕ) (τ : ℝ),
      0 < τ → (N : ℝ) * τ ≤ T → v 0 = U 0 → S 0 = 1 →
      IsTrajectory (NormedSpace.exp ℝ ((-τ) • A)).toLinearMap
        (convectionLinear B) j v S N τ (τ * T⁻¹) →
      (∀ n ≤ N, ‖v n - U ((n : ℝ) * τ)‖ + |savError (τ * T⁻¹) S n| ≤ Ctime * τ) ∧
      (∀ [CompleteSpace G] (gu : ℕ → G) (h Cspace : ℝ),
        τ ≤ τg → (N : ℝ)*τ = T → 0 ≤ h → 0 ≤ Cspace →
        (∀ n ≤ N, ‖D (U ((n : ℝ)*τ)) - gu n‖ ≤ Cspace*h) →
        GridGradientBounds D ((NormedSpace.exp ℝ ((-τ) • A)) : V →L[ℝ] V) j v gu N τ T
          (Cgrad * Real.sqrt τ + Cspace*h) ∧
        GridErrorDissipation ((NormedSpace.exp ℝ ((-τ) • A)) : V →L[ℝ] V)
          (fun n => v n - U ((n : ℝ)*τ)) S N τ T Ctime Cinc) := by
  obtain ⟨M, hM, hregularity⟩ := galerkin_uniform_regularity hT.le hν hC hL₀
  let R := 1 + lower ^ (β - 1) * M + 2 * M
  let Ms := spectralTemporalConstant lower β A₀ K R
  let Cg := graphConvectionConstant ν lower C A₀ K
  let Kd := defectConstant M Cg T β
  have hC_g : 0 ≤ Cg := graphConvectionConstant_nonneg hC hA₀ hK
  have hKd : 0 ≤ Kd := by
    have hγ := sub_pos.mpr hβ₁
    unfold Kd defectConstant
    positivity
  have hR₀ : 0 ≤ R := by unfold R; positivity
  have hR₁ : 1 ≤ R := by
    dsimp only [R]
    have h : 0 ≤ lower ^ (β - 1) * M := by positivity
    linarith
  have hmargin : R ≤ Ms := spectral_temporal_margin hlower hA₀ hK
  have hMs : 1 ≤ Ms := hR₁.trans hmargin
  obtain ⟨τ₀, hτ₀, Ctime, hCtime, htime⟩ := galerkin_temporal_error hMs hKd hβ₀ hβ₁ hT
  obtain ⟨τg, hτg, hcut, hunit⟩ :=
    exists_power_step_threshold hCtime hτ₀ zero_lt_one (sub_pos.mpr hβ₁)
  let Cgrad := gridGradientConstant ν Ms Ctime M
  let Cinc := scalarIncrementConstant Ms T Ctime
  have hMs₀ : 0 ≤ Ms := zero_le_one.trans hMs
  have hCgrad : 0 ≤ Cgrad := by unfold Cgrad gridGradientConstant; positivity
  have hCinc : 0 ≤ Cinc := by unfold Cinc scalarIncrementConstant; positivity
  refine ⟨Ctime, hCtime, τg, hτg, Cgrad, hCgrad, Cinc, hCinc, ?_⟩
  intro V G _ _ _ _ _ _ A B D q U hsymm hcoercive hform hskew htri hstrong hstrong₄ hAgmon
    hFirst hLast hU hU₀ hGraph₀ j v S N τ hτ hgrid hv₀ hS₀ hmethod
  obtain ⟨b, μ, hμ, heq⟩ := symmetric_generator_coordinates A.toLinearMap hsymm hcoercive
  let L := spectralOperator b μ
  let J := spectralStageMap b μ β
  let G₁ := spectralEnergyMap b μ
  let E := (spectralFlow b μ τ).toLinearMap
  let t := fun n : ℕ => (n : ℝ) * τ
  let u := U ∘ t
  let dU := fun r => galerkinField A B (U r)
  have hSpec : A = L := by
    ext z
    exact (heq z).trans (spectralOperator_apply b μ z).symm
  have hD (z : V) : Real.sqrt ν * ‖D z‖ = ‖G₁ z‖ := by
    have h := spectral_gradient_norm b μ D z hν (fun i => hlower.trans_le (hμ i)) (by
      change ⟪L z, z⟫ = _
      rw [← hSpec]
      exact hform z)
    change ‖D z‖ = (Real.sqrt ν)⁻¹ * ‖G₁ z‖ at h
    rw [h, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.2 hν).ne', one_mul]
  have hAgmon' (z : V) : q z ≤ A₀ * Real.sqrt (‖z‖ * ‖L z‖) := by
    rw [← hSpec]
    exact hAgmon z
  have hFirst' (a b z : V) : |⟪B a b, z⟫| ≤ K * q a * ‖G₁ b‖ * ‖z‖ := by
    rw [← hD]
    exact hFirst a b z
  have hLast' (a b z : V) : |⟪B a b, z⟫| ≤ K * ‖a‖ * ‖G₁ b‖ * q z := by
    rw [← hD]
    exact hLast a b z
  obtain ⟨hstrongLeft, hstrongRight, hweakLeft, hweakRight⟩ :=
    graph_convection_bounds b μ B D q hν hlower hμ hC hA₀ hK
      (by rw [← show L = spectralOperator b μ from rfl, ← hSpec]; exact hform)
      hskew hAgmon' hFirst' hLast'
      (by rw [← show L = spectralOperator b μ from rfl, ← hSpec]; exact hstrong)
      (by rw [← show L = spectralOperator b μ from rfl, ← hSpec]; exact hstrong₄)
  obtain ⟨hreg, _, _, hvariation⟩ :=
    hregularity A B D U hform hskew htri hstrong hstrong₄ hU hU₀ hGraph₀
  have hgraph (r : ℝ) (hr : r ∈ Icc 0 T) : ‖L (U r)‖ ≤ M := by
    rw [← hSpec]
    exact (hreg r hr).2.2.1
  have hderiv (r : ℝ) (hr : r ∈ Icc 0 T) : ‖dU r‖ ≤ M := (hreg r hr).2.2.2.1
  have hForce0 : ‖B (U 0) (U 0)‖ ≤ M :=
    (hreg 0 ⟨le_rfl, hT.le⟩).2.2.2.2.1
  have hU' (r : ℝ) (hr : r ∈ Icc 0 T) :
      HasDerivWithinAt U (-L (U r) - B (U r) (U r)) (Icc 0 T) r := by
    rw [← hSpec]
    exact hU r hr
  have hVari : (∫ r in (0 : ℝ)..T, ‖B (U r) (-L (U r) - B (U r) (U r)) +
      B (-L (U r) - B (U r) (U r)) (U r)‖) ≤ M := by
    rw [← hSpec]
    exact hvariation
  obtain ⟨data, hdata⟩ := build_spectral_temporal_bounds b μ q (convectionLinear B) hτ.le
    hlower hμ hβ₀ hA₀ hK hR₀ hAgmon' (galerkin_skew_of_cancel B hskew) hFirst' hLast'
  have hPositive (i) : 0 < μ i := hlower.trans_le (hμ i)
  have hβ : 0 ≤ β := (by norm_num : 0 ≤ (1 / 2 : ℝ)).trans hβ₀.le
  have hJ (m : ℕ) (hm : 0 < m) (z : V) : ‖J ((E ^ m) z)‖ ≤
      Ms * (((m : ℝ) * τ) ^ (-β)) * ‖z‖ := by
    have h := spectral_stage_lag b μ z hτ hPositive hβ hβ₁.le m hm
    exact h.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left
      (Real.rpow_nonneg (by positivity) _) hMs) (norm_nonneg _))
  have hL (m : ℕ) (hm : 0 < m) (z : V) : ‖G₁ ((E ^ m) z)‖ ≤
      Ms * (((m : ℝ) * τ) ^ (-(1 / 2 : ℝ))) * ‖z‖ := by
    have h := spectral_stage_lag b μ z hτ hPositive
      (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num : (1 / 2 : ℝ) ≤ 1) m hm
    exact h.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left
      (Real.rpow_nonneg (by positivity) _) hMs) (norm_nonneg _))
  have hnode (i : ℕ) (hi : i ≤ N) : t i ∈ Icc 0 T := ⟨by dsimp [t]; positivity,
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hτ.le).trans hgrid⟩
  have hRgraph : lower ^ (β - 1) * M ≤ Ms := by
    apply le_trans _ hmargin
    dsimp only [R]
    linarith
  have hRderiv : 2 * M ≤ Ms := by
    apply le_trans _ hmargin
    dsimp only [R]
    have h : 0 ≤ lower ^ (β - 1) * M := by positivity
    linarith
  have hUall (i : ℕ) (hi : i ≤ N) : ‖J (u i)‖ ≤ Ms := by
    have h := spectral_graph_comparison b μ (u i) hlower hμ hβ₁.le
    have hz : ‖J (u i)‖ ≤ lower ^ (β - 1) * ‖L (u i)‖ := by
      simpa only [J, L, spectralStageMap, ContinuousLinearMap.coe_coe,
        spectralOperator_apply, Real.rpow_one] using h
    exact (hz.trans (mul_le_mul_of_nonneg_left (hgraph (t i) (hnode i hi))
      (Real.rpow_nonneg hlower.le _))).trans hRgraph
  have hUinc (i : ℕ) (hi : i < N) : ‖u (i + 1) - u i‖ + ‖E (u i) - u i‖ ≤ Ms * τ := by
    have ht : t i + τ = t (i + 1) := by simp [t, Nat.cast_add, add_mul]
    have hEnd : t i + τ ≤ T := ht.le.trans (hnode (i + 1) (Nat.succ_le_of_lt hi)).2
    have h := (spectral_reference_stages b μ U dU (β := β) hlower hμ hβ₁.le hτ
      (hnode i hi.le).1 hEnd hgraph hU hderiv).2
    have hsum : ‖u (i + 1) - u i‖ + ‖E (u i) - u i‖ ≤ (2 * M) * τ := by
      simpa only [ht, ← two_mul] using h
    exact hsum.trans (mul_le_mul_of_nonneg_right hRderiv hτ.le)
  have hdef (hτ₁ : τ ≤ 1) := (diagonal_stage_defect_bounds b μ B U N hPositive hτ hτ₁
    hβ₀.le hβ₁ hC_g hM hgrid hU' hgraph hForce0 hVari
    hstrongLeft hstrongRight hweakLeft hweakRight).2
  have hE : E = (NormedSpace.exp ℝ ((-τ) • A)).toLinearMap := by
    dsimp only [E]
    rw [diagonalHeat_eq_exp, ← show L = spectralOperator b μ from rfl, ← hSpec]
  have hstep : IsTrajectory E (convectionLinear B) j v S N τ (τ * T⁻¹) := by rw [hE]; exact hmethod
  have hv0 : v 0 = u 0 := by simpa [u, t] using hv₀
  obtain ⟨hnodal, hstage⟩ := htime E J G₁ (convectionLinear B) data hdata j v u S N τ hτ
    hgrid hv0 hS₀ hstep hJ hL hUall hUinc (fun h n hn => (hdef h j n hn).1)
    (fun h n hn => (hdef h j n hn).2)
  refine ⟨hnodal, ?_⟩
  intro _ gu h Cspace hτg' hgrid' hh hspace₀ hspace
  have hstage₁ (n : ℕ) (hn : n ≤ N) :
      ‖J (stageError E j v u n)‖ ≤ 1 :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans
      ((hstage (hτg'.trans hcut) n hn).trans (hunit hτ.le hτg'))
  have hvel (n : ℕ) (hn : n ≤ N) : ‖v n - u n‖ ≤ Ctime*τ :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans (hnodal n hn)
  have hForce (r : ℝ) (hr : r ∈ Icc 0 T) : ‖B (U r) (U r)‖ ≤ M :=
    (hreg r hr).2.2.2.2.1
  have hForceCont : ContinuousOn (fun r => B (U r) (U r)) (Icc 0 T) := by
    have huCont : ContinuousOn U (Icc 0 T) := fun r hr => (hU r hr).continuousWithinAt
    exact (continuousOn_const.clm_apply huCont).clm_apply huCont
  have hform' (z : V) : ⟪spectralMultiplier b μ z, z⟫ = ν * ‖D z‖ ^ 2 := by
    rw [← heq]
    exact hform z
  have hgrad := actual_grid_gradient_bounds b μ D (convectionLinear B) j data v U S gu N hν
    hT hτ hPositive hh hCtime hspace₀ hgrid' hv₀ hS₀ hform' hstep hForce hForceCont hU'
    (hdata.symm ▸ hUall) hstage₁ hvel hspace
  have hdiss := actual_grid_error_dissipation data j v u S N hT hτ hgrid' hstep (hdata.symm ▸ hUall)
    (hdata.symm ▸ hUinc) hstage₁ hnodal
  change GridGradientBounds D E j v gu N τ T _ at hgrad
  change GridErrorDissipation E _ S N τ T _ _ at hdiss
  rw [hE] at hgrad hdiss
  simpa only [Cgrad, Cinc, hdata] using And.intro hgrad hdiss

/-- The two semidiscrete SAV schemes converge at first temporal order on
the full admissible grid, as a consequence of the combined nodal,
gradient and dissipation estimates. -/
theorem semidiscrete_sav_temporal {T ν lower C A₀ K L₀ β : ℝ}
    (hT : 0 < T) (hν : 0 < ν) (hlower : 0 < lower) (hC : 0 ≤ C)
    (hA₀ : 0 ≤ A₀) (hK : 0 ≤ K) (hL₀ : 0 ≤ L₀)
    (hβ₀ : 1 / 2 < β) (hβ₁ : β < 1) :
    ∃ Ctime ≥ 0, ∀ {V G : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      [FiniteDimensional ℝ V] [CompleteSpace V] [NormedAddCommGroup G] [NormedSpace ℝ G]
      (A : V →L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] V) (D : V →L[ℝ] G)
      (q : Seminorm ℝ V) (U : ℝ → V),
      A.toLinearMap.IsSymmetric →
      (∀ z, lower * ‖z‖ ^ 2 ≤ ⟪A z, z⟫) →
      (∀ z, ⟪A z, z⟫ = ν * ‖D z‖ ^ 2) →
      (∀ a b, ⟪B a b, b⟫ = 0) →
      (∀ a b, |⟪B a b, a⟫| ≤ C * ‖D b‖ * ‖a‖ * ‖D a‖) →
      (∀ a b, ‖B a b‖ ≤ C * Real.sqrt (‖a‖ * ‖A a‖) * ‖D b‖) →
      (∀ a b, ‖B a b‖ ≤ C * Real.sqrt (‖a‖ * ‖D a‖) * Real.sqrt (‖D b‖ * ‖A b‖)) →
      (∀ z, q z ≤ A₀ * Real.sqrt (‖z‖ * ‖A z‖)) →
      (∀ a b z, |⟪B a b, z⟫| ≤ K * q a * (Real.sqrt ν * ‖D b‖) * ‖z‖) →
      (∀ a b z, |⟪B a b, z⟫| ≤ K * ‖a‖ * (Real.sqrt ν * ‖D b‖) * q z) →
      (∀ t ∈ Icc 0 T, HasDerivWithinAt U (galerkinField A B (U t)) (Icc 0 T) t) →
      ‖U 0‖ ≤ L₀ → ‖A (U 0)‖ ≤ L₀ →
      ∀ (j : Variant) (v : ℕ → V) (S : ℕ → ℝ) (N : ℕ) (τ : ℝ),
      0 < τ → (N : ℝ) * τ ≤ T → v 0 = U 0 → S 0 = 1 →
      IsTrajectory (NormedSpace.exp ℝ ((-τ) • A)).toLinearMap
        (convectionLinear B) j v S N τ (τ * T⁻¹) →
      ∀ n ≤ N, ‖v n - U ((n : ℝ) * τ)‖ + |savError (τ * T⁻¹) S n| ≤ Ctime * τ := by
  obtain ⟨Ct, hCt, _, _, _, _, _, _, bounds⟩ :=
    semidiscrete_sav_bounds hT hν hlower hC hA₀ hK hL₀ hβ₀ hβ₁
  refine ⟨Ct, hCt, ?_⟩
  intro V G _ _ _ _ _ _ A B D q U hsymm hcoercive hform hskew htri hstrong hstrong₄ hAgmon
    hFirst hLast hU hU₀ hGraph₀ j v S N τ hτ hgrid hv₀ hS₀ hmethod
  exact (bounds A B D q U hsymm hcoercive hform hskew htri hstrong hstrong₄ hAgmon
    hFirst hLast hU hU₀ hGraph₀ j v S N τ hτ hgrid hv₀ hS₀ hmethod).1

end LRISAV
