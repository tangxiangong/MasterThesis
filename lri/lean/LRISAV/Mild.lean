import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! Variation of constants for the Galerkin equation with the actual
exponential of its bounded Stokes operator. -/

namespace LRISAV
open MeasureTheory Set NormedSpace

/-- On any interval of the Galerkin trajectory the differential equation
`U' = -A U - f` implies the mild equation with the exact exponential.
Only continuity of the force on that time interval is required. -/
theorem mild_galerkin {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (A : H →L[ℝ] H) (f U : ℝ → H) {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b))
    (hU : ∀ s ∈ Icc a b, HasDerivWithinAt U (-A (U s) - f s) (Icc a b) s) :
    U b = exp ℝ ((a-b) • A) (U a) - ∫ s in a..b, exp ℝ ((s-b) • A) (f s) := by
  let E := fun s : ℝ => exp ℝ ((s-b) • A)
  have hE (s : ℝ) : HasDerivAt E (E s * A) s := by
    simpa [E] using (hasDerivAt_exp_smul_const A (s-b)).scomp s ((hasDerivAt_id s).sub_const b)
  have cE : Continuous E := continuous_iff_continuousAt.mpr (fun x => (hE x).continuousAt)
  have cU := fun s hs => (hU s hs).continuousWithinAt
  have hd (s : ℝ) (hs : s ∈ Ioo a b) :
      HasDerivAt (fun r => E r (U r)) (-(E s (f s))) s := by
    have h := (hU s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    convert (hE s).clm_apply h using 1
    simp [ContinuousLinearMap.mul_apply]
    abel
  have cF := cE.continuousOn.clm_apply hf
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (cE.continuousOn.clm_apply cU) hd (cF.neg.intervalIntegrable_of_Icc hab)
  simp only [intervalIntegral.integral_neg] at hh
  have hi : E b (U b) = U b := by simp [E]
  rw [hi] at hh
  change U b = E a (U a) - ∫ s in a..b, E s (f s)
  rw [eq_sub_iff_add_eq]
  apply sub_eq_zero.mp
  calc
    _ = (U b - E a (U a)) + ∫ s in a..b, E s (f s) := by abel
    _ = 0 := by rw [← hh]; abel

end LRISAV
