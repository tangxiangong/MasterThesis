import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! Integral form of Stokes semigroup dissipation in spectral coordinates.
Tonelli's theorem extends the scalar identity to a general spectral mass
distribution, even when the initial velocity has no finite gradient norm. -/

namespace LRISAV

open MeasureTheory Set
open scoped ENNReal

/-- At eigenvalue `λ`, integrating twice the filtered gradient energy to
time `τ` gives the loss of squared amplitude of that mode. -/
theorem mode_integrated_energy (mu τ : ℝ) :
    (∫ r in 0..τ, 2 * mu * Real.exp (-2 * r * mu)) = 1 - Real.exp (-2 * τ * mu) := by
  have hd (r : ℝ) : HasDerivAt (fun t : ℝ => -Real.exp (-2 * t * mu))
      (2 * mu * Real.exp (-2 * r * mu)) r := by
    convert (((((hasDerivAt_id r).const_mul (-2 : ℝ)).mul_const mu).exp).neg) using 1
    simp only [id_eq]
    ring
  simpa [sub_eq_add_neg, add_comm] using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
    ((by fun_prop : Continuous (fun r : ℝ => 2 * mu * Real.exp (-2 * r * mu))).intervalIntegrable 0 τ)

/-- For any measurable nonnegative spectral variable on an s-finite measure
space, integrating the time-dependent gradient energy first over modes and
then over time equals the integrated modal loss. The spectral measure may
include the entire squared amplitude of the initial datum. -/
theorem integrated_spectral_energy {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (mu : X → ℝ) (hμ : Measurable mu)
    (hpos : ∀ x, 0 ≤ mu x) {τ : ℝ} (hτ : 0 ≤ τ) :
    (∫⁻ r in Ioc 0 τ, ∫⁻ x, ENNReal.ofReal (2 * mu x * Real.exp (-2 * r * mu x)) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (1 - Real.exp (-2 * τ * mu x)) ∂μ := by
  rw [lintegral_lintegral_swap]
  · apply lintegral_congr
    intro x
    have hi : IntegrableOn (fun r : ℝ => 2 * mu x * Real.exp (-2 * r * mu x)) (Icc 0 τ) volume := (by fun_prop : Continuous (fun r : ℝ => 2 * mu x * Real.exp (-2 * r * mu x))).integrableOn_Icc
    rw [← ofReal_integral_eq_lintegral_ofReal (hi.mono_set Ioc_subset_Icc_self)
      (ae_of_all _ (fun r => mul_nonneg (mul_nonneg (by norm_num) (hpos x)) (Real.exp_pos _).le)),
      ← intervalIntegral.integral_of_le hτ, mode_integrated_energy]
  · fun_prop

end LRISAV
