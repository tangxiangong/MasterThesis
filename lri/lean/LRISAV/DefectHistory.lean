import LRISAV.Defects
import LRISAV.Temporal

/-! The common-stage quadrature bound for the unfiltered Galerkin reference.
The constants are independent of the dimension and largest eigenvalue. -/

namespace LRISAV

open MeasureTheory Set
open scoped RealInnerProductSpace BigOperators

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Fintype ι]

/-- Forget continuity of the two arguments of the Galerkin convection
operator to use it with the algebraic definition of the SAV step. -/
def convectionLinear (B : H →L[ℝ] H →L[ℝ] H) : H →ₗ[ℝ] H →ₗ[ℝ] H :=
  (ContinuousLinearMap.coeLM ℝ).comp B.toLinearMap

/-- Given a bound `M` on the force and its total variation and an exponent
`0 ≤ β < 1`, this coefficient controls the accumulated mass error and the
one-step defect in the fractional graph norm. -/
noncomputable def defectConstant (M β : ℝ) : ℝ :=
  3 * M + M / (1 - β)

private theorem diagonal_local_defect (b : OrthonormalBasis ι ℝ H) (μ : ι → ℝ)
    (u f : ℝ → H) {t τ β M : ℝ} (hτ : 0 < τ) (hβ : 0 ≤ β) (hβ₁ : β < 1)
    (hμ : ∀ i, 0 < μ i)
    (hf : ContinuousOn f (Icc t (t + τ))) (hF : ∀ s ∈ Icc t (t + τ), ‖f s‖ ≤ M)
    (hU : ∀ s ∈ Icc t (t + τ),
      HasDerivWithinAt u (-spectralOperator b μ (u s) - f s) (Icc t (t + τ)) s) :
    ‖spectralOperator b (fun i => μ i ^ β)
      (u (t + τ) - velocity (spectralFlow b μ τ (u t)) (spectralFlow b μ τ (f t)) τ 1)‖ ≤
      (M + M / (1 - β)) * τ ^ (1 - β) := by
  let J := spectralOperator b (fun i => μ i ^ β)
  let F := fun r : ℝ => spectralFlow b μ (τ - r) (f (t + r))
  have hshift (r : ℝ) (hr : r ∈ Icc 0 τ) : t + r ∈ Icc t (t + τ) :=
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hcont : ContinuousOn F (Icc 0 τ) := by
    have ha : Continuous (fun r : ℝ => spectralFlow b μ (τ - r)) :=
      (continuous_diagonalHeat b μ).comp (continuous_const.sub continuous_id)
    exact ha.continuousOn.clm_apply (hf.comp (continuous_const.add continuous_id).continuousOn hshift)
  have hInt : IntervalIntegrable F volume 0 τ := hcont.intervalIntegrable_of_Icc hτ.le
  have hS (s : ℝ) (hs : 0 < s) (z : H) :
      ‖J (spectralFlow b μ s z)‖ ≤ s ^ (-β) * ‖z‖ := by
    simpa only [J, spectralOperator_apply, spectralFlow, multiplier_comp] using
      spectral_smoothing b μ z hs hμ hβ hβ₁.le
  have hW : ‖∫ r in (0 : ℝ)..τ, J (F r)‖ ≤ M * (τ ^ (1 - β) / (1 - β)) := by
    have hp : IntervalIntegrable (fun x : ℝ => x ^ (-β)) MeasureTheory.volume 0 τ :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hkernel : IntervalIntegrable (fun r : ℝ => (τ - r) ^ (-β)) MeasureTheory.volume 0 τ := by
      simpa using (hp.comp_sub_left τ).symm
    have hJInt : IntervalIntegrable (fun r => J (F r)) volume 0 τ :=
      (J.continuous.comp_continuousOn hcont).intervalIntegrable_of_Icc hτ.le
    calc
      _ ≤ ∫ r in (0 : ℝ)..τ, ‖J (F r)‖ := intervalIntegral.norm_integral_le_integral_norm hτ.le
      _ ≤ ∫ r in (0 : ℝ)..τ, M * (τ - r) ^ (-β) := by
        apply intervalIntegral.integral_mono_on_of_le_Ioo hτ.le
          hJInt.norm (hkernel.const_mul M)
        intro r hr
        apply (hS (τ - r) (sub_pos.mpr hr.2) _).trans
        rw [mul_comm M]
        exact mul_le_mul_of_nonneg_left (hF _ (hshift _ ⟨hr.1.le, hr.2.le⟩))
          (Real.rpow_nonneg (sub_pos.mpr hr.2).le _)
      _ = _ := by rw [intervalIntegral.integral_const_mul, smoothing_integral hβ₁]
  have hSource := hS τ hτ (f t)
  have hTime : τ * τ ^ (-β) = τ ^ (1 - β) := by
    calc
      _ = τ ^ (1 : ℝ) * τ ^ (-β) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hτ]; congr 1
  have hInit : τ * ‖J (spectralFlow b μ τ (f t))‖ ≤ M * τ ^ (1 - β) := by
    calc
      _ ≤ τ * (τ ^ (-β) * M) :=
        mul_le_mul_of_nonneg_left (hSource.trans (mul_le_mul_of_nonneg_left
          (hF t ⟨le_rfl, by linarith⟩) (Real.rpow_nonneg hτ.le _))) hτ.le
      _ = _ := by rw [← hTime]; ring
  have hd : u (t + τ) -
      velocity (spectralFlow b μ τ (u t)) (spectralFlow b μ τ (f t)) τ 1 =
      τ • spectralFlow b μ τ (f t) - ∫ r in (0 : ℝ)..τ, F r := by
    rw [diagonal_mild_step b μ f u hτ.le hf hU, velocity, mul_one]
    abel
  change ‖J _‖ ≤ _
  rw [hd, map_sub, map_smul, ← J.intervalIntegral_comp_comm hInt]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg hτ.le]
  exact (add_le_add hInit hW).trans_eq (by ring)

/-- The single quadrature defect used for either SAV variant corresponds
to comparing its convection stage with the unfiltered reference.
Only the velocity norm is needed for the accumulated estimate. A local
fractional bound follows from smoothing on the final integration interval. -/
theorem diagonal_common_stage_defect_bounds (b : OrthonormalBasis ι ℝ H) (μ : ι → ℝ)
    (B : H →L[ℝ] H →L[ℝ] H) (u : ℝ → H) (N : ℕ)
    {τ β M T : ℝ} (hμ : ∀ i, 0 < μ i) (hτ : 0 < τ)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hM : 0 ≤ M) (hT : (N : ℝ) * τ ≤ T)
    (hU : ∀ s ∈ Icc 0 T, HasDerivWithinAt u
      (-spectralOperator b μ (u s) - B (u s) (u s)) (Icc 0 T) s)
    (hF : ∀ t ∈ Icc 0 T, ‖B (u t) (u t)‖ ≤ M)
    (hvariation : (∫ s in (0 : ℝ)..T,
      ‖B (u s) (-spectralOperator b μ (u s) - B (u s) (u s)) +
        B (-spectralOperator b μ (u s) - B (u s) (u s)) (u s)‖) ≤ M) :
    let E := (spectralFlow b μ τ).toLinearMap
    let U := fun i : ℕ => u ((i : ℝ) * τ)
    let J := spectralOperator b (fun i => μ i ^ β)
    let K := defectConstant M β
    (∀ n ≤ N, ‖stageDefectHistory E (convectionLinear B) .a U τ n‖ ≤ K * τ) ∧
    (∀ i < N, ‖J (velocityDefect E (convectionLinear B) .a τ U i)‖ ≤ K * τ ^ (1 - β)) := by
  let E := (spectralFlow b μ τ).toLinearMap
  let t := fun i : ℕ => (i : ℝ) * τ
  let U := u ∘ t
  let J := spectralOperator b (fun i => μ i ^ β)
  let K := defectConstant M β
  let W := fun ω : ℝ => spectralOperator b (fun i => μ i ^ ω)
  let f := fun s => B (u s) (u s)
  let du := fun s => -spectralOperator b μ (u s) - f s
  let df := fun s => B (u s) (du s) + B (du s) (u s)
  have hT₀ : 0 ≤ T := (by positivity : 0 ≤ (N : ℝ) * τ).trans hT
  have hγ : 0 < 1 - β := sub_pos.mpr hβ₁
  change (∀ n ≤ N, ‖stageDefectHistory E (convectionLinear B) .a U τ n‖ ≤ K * τ) ∧
    (∀ i < N, ‖J (velocityDefect E (convectionLinear B) .a τ U i)‖ ≤ K * τ ^ (1 - β))
  have hcU : ContinuousOn u (Icc 0 T) := fun s hs => (hU s hs).continuousWithinAt
  have hcF : ContinuousOn f (Icc 0 T) := (continuousOn_const.clm_apply hcU).clm_apply hcU
  have ht (k) : 0 ≤ t k := by dsimp only [t]; positivity
  have hmono : Monotone t := fun _ _ hij =>
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hτ.le
  have hstep (k) : t (k + 1) = t k + τ := by simp [t, Nat.cast_add, add_mul]
  refine ⟨?_, ?_⟩
  · intro n hn
    have htn : t n ≤ T :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hτ.le).trans hT
    have hthat (k) (hk : k ≤ n) : t k ∈ Icc 0 T := ⟨ht k, (hmono hk).trans htn⟩
    have hsub (k) (hk : k < n) : Icc (t k) (t (k + 1)) ⊆ Icc 0 T :=
      Icc_subset_Icc (ht k) (hthat _ (Nat.succ_le_of_lt hk)).2
    have hcD : ContinuousOn du (Icc 0 T) := by dsimp only [du, f]; fun_prop
    have hcf' : ContinuousOn df (Icc 0 T) := by dsimp only [df]; fun_prop
    have hderiv (k) (hk : k < n) (s) (hs : s ∈ Icc (t k) (t (k + 1))) :
        HasDerivWithinAt f (df s) (Icc (t k) (t (k + 1))) s :=
      B.hasDerivWithinAt_of_bilinear ((hU s (hsub k hk hs)).mono (hsub k hk))
        ((hU s (hsub k hk hs)).mono (hsub k hk))
    have hint (k) (hk : k < n) : IntervalIntegrable df volume (t k) (t (k + 1)) :=
      (hcf'.mono (hsub k hk)).intervalIntegrable_of_Icc (hmono (Nat.le_succ k))
    have hV : (∫ s in t 0..t n, ‖df s‖) ≤ M := by
      have hV₀ : (∫ s in t 0..t n, ‖df s‖) ≤ ∫ s in (0 : ℝ)..T, ‖df s‖ :=
        intervalIntegral.integral_mono_interval (ht 0) (hmono (Nat.zero_le n)) htn
          (Filter.Eventually.of_forall fun _ => norm_nonneg _) (hcf'.norm.intervalIntegrable_of_Icc hT₀)
      exact hV₀.trans hvariation
    have hF₀ : ‖f (t 0)‖ ≤ M := hF (t 0) (hthat 0 (Nat.zero_le n))
    let Hₐ := stageDefectHistory E (convectionLinear B) .a U τ n
    have hA (ω : ℝ) (hω₀ : 0 ≤ ω) (hω₁ : ω < 1) :
        ‖W ω Hₐ‖ ≤ (2 * M + M / (1 - ω)) * τ ^ (1 - ω) := by
      have hraw := diagonal_lria_consistency b μ f df u t n hμ hτ hω₀ hω₁
        (fun k _ => hstep k) hderiv hint
        (fun i hi s hs => (hU s (hsub i hi hs)).mono (hsub i hi))
      have heq : Hₐ = ∑ i ∈ Finset.range n, (E ^ (n - 1 - i))
          (u (t (i + 1)) - velocity (E (U i)) (E (f (t i))) τ 1) := rfl
      rw [heq]
      exact hraw.trans (calc
        _ ≤ τ ^ (1 - ω) * (M + M) + τ ^ (1 - ω) / (1 - ω) * M := by
          have hp := Real.rpow_nonneg hτ.le (1 - ω)
          have hq := div_nonneg hp (sub_nonneg.mpr hω₁.le)
          exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add hF₀ hV) hp)
            (mul_le_mul_of_nonneg_left hV hq)
        _ = _ := by ring)
    have hW₀ (v : H) : W 0 v = v := by simp [W, Real.rpow_zero]
    have hz := hA 0 le_rfl zero_lt_one
    simp only [hW₀, sub_zero, Real.rpow_one, div_one] at hz
    apply hz.trans
    apply mul_le_mul_of_nonneg_right _ hτ.le
    have hd : 0 ≤ M / (1 - β) := div_nonneg hM hγ.le
    unfold K defectConstant
    linarith only [hd]
  · intro i hi
    have hs : Icc (t i) (t i + τ) ⊆ Icc 0 T := by
      rw [← hstep i]
      exact Icc_subset_Icc (ht i) ((hmono (Nat.succ_le_of_lt hi)).trans hT)
    have hj := diagonal_local_defect b μ u f hτ hβ₀ hβ₁ hμ (hcF.mono hs)
      (fun r hr => hF r (hs hr)) (fun r hr => (hU r (hs hr)).mono hs)
    rw [← hstep i] at hj
    change ‖J (velocityDefect E (convectionLinear B) .a τ U i)‖ ≤ _ at hj
    exact hj.trans (mul_le_mul_of_nonneg_right (by
      unfold K defectConstant
      linarith only [hM]) (Real.rpow_nonneg hτ.le _))

end LRISAV
