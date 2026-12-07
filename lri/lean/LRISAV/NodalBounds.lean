import LRISAV.Step
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Normalization of the auxiliary variable and extension of the nodal
estimate from sufficiently small steps to the entire interval of step sizes. -/

namespace LRISAV

/-- On the physical interval `[0,T]`, the exact scalar is positive,
bounded above by one, and its reciprocal is bounded by `exp 1`. -/
theorem reference_scalar_bounds {T t : ℝ} (hT : 0 < T) (h₀ : 0 ≤ t) (ht : t ≤ T) :
    0 < Real.exp (-t / T) ∧ Real.exp (-t / T) ≤ 1 ∧ (Real.exp (-t / T))⁻¹ ≤ Real.exp 1 := by
  refine ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hT.le), ?_⟩
  rw [← Real.exp_neg, Real.exp_le_exp]
  rw [neg_div, neg_neg]
  exact (div_le_one hT).mpr ht

/-- The absolute scalar error implies the same temporal order for its
normalized coefficient, uniformly for all observation times in `[0,T]`. -/
theorem normalized_scalar_error {T t S C τ : ℝ} (hT : 0 < T) (h₀ : 0 ≤ t) (ht : t ≤ T)
    (he : |S - Real.exp (-t / T)| ≤ C * τ) :
    |S / Real.exp (-t / T) - 1| ≤ Real.exp 1 * (C * τ) := by
  let s := Real.exp (-t / T)
  have hs : 0 < s := Real.exp_pos _
  change |S / s - 1| ≤ _
  rw [show S / s - 1 = s⁻¹ * (S - s) by field_simp, abs_mul, abs_of_pos (inv_pos.mpr hs)]
  exact mul_le_mul (reference_scalar_bounds hT h₀ ht).2.2 he (abs_nonneg _) (Real.exp_pos _).le

/-- For a scheme with a modified-energy bound, extend an estimate obtained
for `τ ≤ τ₀` to every positive step. `M` bounds the reference velocity and
the numerical initial energy is at most `M²`. -/
theorem all_steps_nodal_error {H : Type*} [NormedAddCommGroup H]
    (v u : H) (S s : ℝ) {τ τ₀ C M : ℝ}
    (hτ : 0 < τ) (h₀ : 0 < τ₀) (hM : 0 ≤ M)
    (henergy : energy v S ≤ M ^ 2) (hu : ‖u‖ ≤ M) (hs : |s| ≤ 1)
    (hsmall : τ ≤ τ₀ → ‖v - u‖ + |S - s| ≤ C * τ) :
    ‖v - u‖ + |S - s| ≤ max C ((3*M+1)/τ₀) * τ := by
  by_cases h : τ ≤ τ₀
  · exact (hsmall h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hτ.le)
  · have hv : ‖v‖ ≤ M := by
      unfold energy at henergy
      nlinarith only [henergy, sq_nonneg S, norm_nonneg v, hM]
    have hS : |S| ≤ M := by
      unfold energy at henergy
      nlinarith only [henergy, sq_abs S, sq_nonneg ‖v‖, abs_nonneg S, hM]
    have hk : 0 ≤ (3*M+1)/τ₀ := by positivity
    calc
      _ ≤ (‖v‖ + ‖u‖) + (|S| + |s|) := add_le_add (norm_sub_le _ _) (abs_sub _ _)
      _ ≤ 3*M+1 := by linarith
      _ = (3*M+1)/τ₀ * τ₀ := by field_simp
      _ ≤ (3*M+1)/τ₀ * τ := mul_le_mul_of_nonneg_left (le_of_not_ge h) hk
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hτ.le
end LRISAV
