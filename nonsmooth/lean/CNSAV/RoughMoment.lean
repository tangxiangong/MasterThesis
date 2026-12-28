import CNSAV.RoughAngular
import CNSAV.RoughProfile
import CNSAV.RoughSignal

/-! Annular moments for the fixed logarithmic stream function. The expressions below
use area measure in polar coordinates after the change s = 1 + log(R/r). -/

namespace CNSAV.Rough
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

/-- Squared mass of an unnormalized annular test, before angular integration. -/
def annulusMass : ℝ := ∫ x in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..2 * Real.pi,
  (2 * bump x * Real.cos (2 * θ)) ^ 2 + (slope x * Real.sin (2 * θ)) ^ 2

/-- Common positive L² norm used to normalize the disjoint tests. -/
def scale : ℝ := Real.sqrt annulusMass

/-- The test velocity is not identically zero. -/
theorem mass_pos : 0 < annulusMass := by
  unfold annulusMass
  simp_rw [angular_norm]
  apply intervalIntegral.integral_pos zero_lt_one (by unfold bump slope; fun_prop)
  · intro x _
    positivity
  · refine ⟨1/2, by norm_num, ?_⟩
    apply mul_pos Real.pi_pos
    norm_num [bump, slope]

/-- The normalization factor is strictly positive and independent of the annulus. -/
theorem scale_pos : 0 < scale := Real.sqrt_pos_of_pos mass_pos

/-- Pairing with the unnormalized test on j+2 < s < j+3, after cancelling both
inverse radii against the polar area element. -/
def moment (j : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..2 * Real.pi,
    polarPair (profile (j + 2 + x)) (deriv profile (j + 2 + x))
      (deriv (deriv profile) (j + 2 + x)) (bump x) (slope x) θ

private def radial (s : ℝ) := -2 * profile s * deriv profile s + (deriv profile s)^2
private def tangential (s : ℝ) :=
  ((deriv profile s)^2 - profile s * deriv (deriv profile) s) / 2

private theorem coefficients (s : ℝ) (hs : 1 < s) :
    ContinuousAt radial s ∧ ContinuousAt tangential s := by
  have h := profile_smooth hs
  have h₁ : ContDiffAt ℝ 1 (deriv profile) s :=
    (h.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℝ)))
  have h₂ : ContDiffAt ℝ 0 (deriv (deriv profile)) s :=
    (h₁.fderiv_right (m := 0) (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℝ)))
  have f := h.continuousAt
  have g := h₁.continuousAt
  have k := h₂.continuousAt
  exact ⟨((continuousAt_const.mul f).mul g).add (g.pow 2),
    ((g.pow 2).sub (f.mul k)).div_const 2⟩

private theorem integrable_shift (j : ℕ) (a F : ℝ → ℝ) (ca : Continuous a)
    (cf : ∀ s, 1 < s → ContinuousAt F s) :
    IntervalIntegrable (fun x : ℝ => a x * F (j + 2 + x)) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  refine continuousOn_of_forall_continuousAt fun x hx => ca.continuousAt.mul ?_
  exact (cf (j + 2 + x) (by linarith [Nat.cast_nonneg (α := ℝ) j, hx.1])).comp
    (continuousAt_const.add continuousAt_id)

private theorem moment_eq (j : ℕ) :
    moment j = Real.pi * ((∫ x in (0 : ℝ)..1, bump x * radial (j + 2 + x)) +
      ∫ x in (0 : ℝ)..1, slope x * tangential (j + 2 + x)) := by
  unfold moment
  simp_rw [angular_pair, intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_add
    (integrable_shift j bump radial (by unfold bump; fun_prop) fun s h => (coefficients s h).1)
    (integrable_shift j slope tangential (by unfold slope; fun_prop) fun s h => (coefficients s h).2)]
  rfl

/-- The convective pairing on the actual logarithmic profile has a strictly
negative leading coefficient. The tangential term has zero rescaled limit. -/
theorem moment_limit : Tendsto (fun j : ℕ => (j : ℝ) ^ (1/3 : ℝ) * moment j) atTop
    (𝓝 (Real.pi * ((-2/3) * ∫ x in (0 : ℝ)..1, bump x))) := by
  have hr := translate_integral bump radial (by unfold bump; fun_prop)
    (fun s h => (coefficients s h).1) radial_limit
  have ht := translate_integral slope tangential (by unfold slope; fun_prop)
    (fun s h => (coefficients s h).2) tangential_limit
  rw [zero_mul] at ht
  have p := (hr.add ht).const_mul Real.pi
  rw [add_zero] at p
  refine p.congr' (Eventually.of_forall fun j => ?_)
  dsimp only
  rw [moment_eq]
  ring

/-- A uniform lower bound on the absolute rescaled moments for all large indices. -/
theorem moment_lower : ∃ c : ℝ, 0 < c ∧ ∀ᶠ j : ℕ in atTop,
    c ≤ (j : ℝ) ^ (1/3 : ℝ) * |moment j| := by
  let m := Real.pi * ((-2/3) * ∫ x in (0 : ℝ)..1, bump x)
  have hm : m < 0 := mul_neg_of_pos_of_neg Real.pi_pos
    (mul_neg_of_neg_of_pos (by norm_num) bump_mass)
  have hp := abs_pos.mpr hm.ne
  refine ⟨|m| / 2, by positivity, ?_⟩
  filter_upwards [moment_limit.abs.eventually_const_lt (half_lt_self hp)] with j hj
  rw [abs_mul _ (moment j), abs_of_nonneg (by positivity : 0 ≤ (j : ℝ) ^ (1/3 : ℝ))] at hj
  exact hj.le

end
end CNSAV.Rough
