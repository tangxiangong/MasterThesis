import CNSAV.RoughProfile
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Initial energy near the singular point

The scaled derivative limits of the logarithmic radial profile bound its
gradient energy near the center. Exponential decay in the logarithmic
coordinate also controls the boundary term on a shrinking circle.
-/

namespace CNSAV.Rough

open Filter MeasureTheory Real Set
open scoped Topology

private theorem restore_power {s p y : ℝ} (hs : 0 < s) :
    s ^ (-p) * (s ^ p * y) = y := by
  rw [← mul_assoc, ← rpow_add hs, neg_add_cancel, rpow_zero, one_mul]

private theorem eventually_sq_bound {f : ℝ → ℝ} {p c : ℝ}
    (h : Tendsto (fun s => s ^ p * f s) atTop (𝓝 c)) (hc : |c| < 2) :
    ∀ᶠ s in atTop, (f s)^2 ≤ 4 * s ^ (-p + -p) := by
  filter_upwards [h.abs.eventually_le_const hc, eventually_gt_atTop (0 : ℝ)] with s hb hp
  have hscale := rpow_nonneg hp.le (-p)
  have hbound : |f s| ≤ s ^ (-p) * 2 := calc
    |f s| = s ^ (-p) * |s ^ p * f s| := by
      rw [← abs_of_nonneg hscale, ← abs_mul, restore_power hp]
    _ ≤ _ := mul_le_mul_of_nonneg_left hb hscale
  calc
    (f s)^2 = |f s|^2 := (sq_abs _).symm
    _ ≤ (s ^ (-p) * 2)^2 := pow_le_pow_left₀ (abs_nonneg _) hbound 2
    _ = _ := by rw [rpow_add hp]; ring

private theorem profile_gradient_continuous :
    ContinuousOn (fun s => (deriv profile s)^2 + (deriv (deriv profile) s)^2) (Ioi (1 : ℝ)) := by
  have h₂ : ContDiffOn ℝ 2 profile (Ioi (1 : ℝ)) :=
    fun _ hs => (profile_smooth hs).contDiffWithinAt
  have h₁ : ContDiffOn ℝ 1 (deriv profile) (Ioi (1 : ℝ)) :=
    h₂.deriv_of_isOpen isOpen_Ioi le_rfl
  have h₀ := h₁.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
  exact (h₁.continuousOn.pow 2).add (h₀.pow 2)

/-- In logarithmic radius, the squared first and second derivatives of the
profile have finite total integral on the part of the disk with `s > 2`. -/
theorem profile_energy :
    IntegrableOn (fun s => (deriv profile s)^2 + (deriv (deriv profile) s)^2)
      (Ioi (2 : ℝ)) volume := by
  have h₁ := eventually_sq_bound profile_first_scaled_limit (by norm_num)
  have h₂ := eventually_sq_bound profile_second_scaled_limit (by norm_num)
  have h : ∀ᶠ s : ℝ in atTop, (deriv profile s)^2 + (deriv (deriv profile) s)^2 ≤
      8 * s ^ (-4 / 3 : ℝ) := by
    filter_upwards [h₁, h₂, eventually_ge_atTop (1 : ℝ)] with s hfirst hsecond hs
    rw [show (-(2 / 3) + -(2 / 3) : ℝ) = -4 / 3 by norm_num] at hfirst
    rw [show (-(5 / 3) + -(5 / 3) : ℝ) = -10 / 3 by norm_num] at hsecond
    have hm : s ^ (-10 / 3 : ℝ) ≤ s ^ (-4 / 3 : ℝ) :=
      rpow_le_rpow_of_exponent_le hs (by norm_num)
    linarith
  obtain ⟨S, hS⟩ := eventually_atTop.1 h
  let K := max 2 S
  have hK : 2 ≤ K := le_max_left _ _
  have hc := profile_gradient_continuous
  have hsubset : Icc 2 K ⊆ Ioi (1 : ℝ) := fun _ hx =>
    (by norm_num : (1 : ℝ) < 2).trans_le hx.1
  have hcompact := (hc.mono hsubset).integrableOn_Icc (μ := volume)
  have htail : IntegrableOn (fun s => (deriv profile s)^2 + (deriv (deriv profile) s)^2)
      (Ioi K) volume := by
    have hpow : IntegrableOn (fun s : ℝ => s ^ (-4 / 3 : ℝ)) (Ioi K) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) (by linarith)
    apply (hpow.const_mul 8).mono'
    · exact (hc.mono (Ioi_subset_Ioi (by linarith))).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := K))] with s hs
      rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact hS s ((le_max_right _ _).trans (le_of_lt hs))
  rw [← Ioc_union_Ioi_eq_Ioi hK]
  exact (hcompact.mono_set Ioc_subset_Icc_self).union htail

/-- The profile diverges to positive infinity toward the center of the disk. -/
theorem profile_grows : Tendsto profile atTop atTop := by
  have hbound := profile_scaled_limit.eventually_const_le (by norm_num : (1 / 2 : ℝ) < 1)
  have hg := (tendsto_rpow_atTop (y := (1 / 3 : ℝ)) (by norm_num)).const_mul_atTop
    (by norm_num : (0 : ℝ) < 1 / 2)
  refine tendsto_atTop_mono' _ ?_ hg
  filter_upwards [hbound, eventually_gt_atTop (0 : ℝ)] with s hb hs
  have hmul := mul_le_mul_of_nonneg_left hb (rpow_nonneg hs.le (1 / 3 : ℝ))
  have he : s ^ (1 / 3 : ℝ) * (s ^ (-1 / 3 : ℝ) * profile s) = profile s := by
    rw [← mul_assoc, ← rpow_add hs]
    norm_num
  rwa [he, mul_comm _ (1 / 2)] at hmul

private theorem exp_mul_profile_limit {f : ℝ → ℝ} {p c : ℝ}
    (h : Tendsto (fun s => s ^ p * f s) atTop (𝓝 c)) :
    Tendsto (fun s => exp (-s) * f s) atTop (𝓝 0) := by
  have hd := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-p) 1 (by norm_num)
  have hprod := hd.mul h
  simp only [neg_one_mul, zero_mul] at hprod
  apply hprod.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  rw [mul_comm (s ^ (-p)) (exp (-s)), mul_assoc, restore_power hs]

/-- The profile and its first derivative, multiplied by the circle's radius
in logarithmic coordinates up to a fixed factor, vanish at the center. -/
theorem center_trace :
    Tendsto (fun s : ℝ => exp (-s) * (|profile s| + |deriv profile s|)) atTop (𝓝 0) := by
  have h := (exp_mul_profile_limit profile_scaled_limit).abs.add
    (exp_mul_profile_limit profile_first_scaled_limit).abs
  simp only [abs_zero, add_zero] at h
  apply h.congr
  intro s
  simp [abs_mul, abs_of_pos (exp_pos _), mul_add]

end CNSAV.Rough
