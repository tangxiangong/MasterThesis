import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! The fixed annular test profile and integration of translated logarithmic profiles. -/

namespace CNSAV.Rough
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

/-- On the unit log-radius interval this polynomial and its first two derivatives
vanish at both endpoints. The test stream function is extended by zero outside. -/
def bump (x : ℝ) : ℝ := x ^ 3 * (1 - x) ^ 3

/-- Derivative of the annular polynomial with respect to log radius. -/
def slope (x : ℝ) : ℝ := 3 * x ^ 2 * (1 - x) ^ 2 * (1 - 2 * x)

/-- The velocity uses the derivative of the stream function. -/
theorem bump_deriv (x : ℝ) : HasDerivAt bump (slope x) x := by
  convert ((hasDerivAt_id' x).pow 3).mul
    (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).pow 3) using 1
  dsimp [slope]
  ring

/-- Positive radial mass gives a nonzero leading angular moment. -/
theorem bump_mass : 0 < ∫ x in (0 : ℝ)..1, bump x := by
  apply intervalIntegral.integral_pos zero_lt_one (by unfold bump; fun_prop)
  · intro x hx
    exact mul_nonneg (pow_nonneg hx.1.le _) (pow_nonneg (sub_nonneg.mpr hx.2) _)
  · exact ⟨1/2, by simp [Set.mem_Icc]; norm_num, by norm_num [bump]⟩

private theorem shift_limit (F : ℝ → ℝ) {L : ℝ}
    (lim : Tendsto (fun s : ℝ => s ^ (1/3 : ℝ) * F s) atTop (𝓝 L))
    (x : ℝ) (hx : 0 ≤ x) :
    Tendsto (fun j : ℕ => (j : ℝ) ^ (1/3 : ℝ) * F (j + 2 + x)) atTop (𝓝 L) := by
  have ht : Tendsto (fun j : ℕ => (j : ℝ) + 2 + x) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hr : Tendsto (fun j : ℕ => (j : ℝ) / (j + 2 + x)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := 2 + x)).div_atTop ht)
    rw [sub_zero] at h
    refine h.congr' (Eventually.of_forall fun j => ?_)
    have hp : 0 < (j : ℝ) + 2 + x := by positivity
    dsimp
    field_simp
    ring
  have h := (hr.rpow_const (p := (1/3 : ℝ)) (Or.inl one_ne_zero)).mul (lim.comp ht)
  rw [Real.one_rpow, one_mul] at h
  refine h.congr' (Eventually.of_forall fun j => ?_)
  have hp : 0 < (j : ℝ) + 2 + x := by positivity
  dsimp
  rw [Real.div_rpow (by positivity) hp.le, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]

/-- Integrate a translated coefficient on a unit annulus. The asymptotic scale is
uniformly dominated there because j ≤ s = j + 2 + x. -/
theorem translate_integral (a F : ℝ → ℝ) {L : ℝ} (ca : Continuous a)
    (cf : ∀ s, 1 < s → ContinuousAt F s)
    (lim : Tendsto (fun s : ℝ => s ^ (1/3 : ℝ) * F s) atTop (𝓝 L)) :
    Tendsto (fun j : ℕ => (j : ℝ) ^ (1/3 : ℝ) *
      ∫ x in (0 : ℝ)..1, a x * F (j + 2 + x)) atTop (𝓝 (L * ∫ x in (0 : ℝ)..1, a x)) := by
  let f (j : ℕ) (x : ℝ) := (j : ℝ) ^ (1/3 : ℝ) * (a x * F (j + 2 + x))
  let g (x : ℝ) := (|L| + 1) * |a x|
  simp_rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    ← MeasureTheory.integral_const_mul]
  apply tendsto_integral_filter_of_dominated_convergence (F := f) g
  · refine Eventually.of_forall fun j => ContinuousOn.aestronglyMeasurable
      (continuousOn_of_forall_continuousAt fun x hx => ?_) measurableSet_Ioc
    exact continuousAt_const.mul (ca.continuousAt.mul
      ((cf (j + 2 + x) (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) j])).comp
        (continuousAt_const.add continuousAt_id)))
  · obtain ⟨s₀, hs⟩ := eventually_atTop.mp (lim.abs.eventually_lt_const (lt_add_one _))
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop s₀)] with j hj
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
    have hle : (j : ℝ) ≤ j + 2 + x := by linarith [hx.1]
    have hpos : 0 ≤ (j : ℝ) + 2 + x := (Nat.cast_nonneg _).trans hle
    have bd := (hs _ (le_trans hj hle)).le
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hpos _)] at bd
    dsimp [f, g]
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (j : ℝ) ^ (1/3 : ℝ)),
      abs_mul, mul_comm |a x|, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) hle (by norm_num)) (abs_nonneg _)).trans bd) (abs_nonneg _)
  · have cg : Continuous g := continuous_const.mul ca.abs
    exact (cg.integrableOn_Icc (μ := volume) (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
    refine ((shift_limit F lim x hx.1.le).mul_const (a x)).congr' (Eventually.of_forall fun j => ?_)
    dsimp [f]
    ring

end
end CNSAV.Rough
