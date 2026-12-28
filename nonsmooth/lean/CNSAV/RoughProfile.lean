import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Radial profile for the strong-stability counterexample

In the logarithmic coordinate `s = 1 + log (R / r)`, the stream function
has the radial factor `profile s`. The cutoff is a smooth function of
`exp (-2 * (s - 1))` near zero. Its derivatives therefore contribute
terms that vanish after multiplication by any fixed power of `s`.
-/

namespace CNSAV.Rough

open Filter Real Set
open scoped Topology

/-- Radial factor in the stream function, expressed in the logarithmic radius `s > 1`. -/
noncomputable def profile (s : ℝ) : ℝ :=
  s ^ (1 / 3 : ℝ) * exp (-1 / (exp (2 * (s - 1)) - 1))

private noncomputable def decay (s : ℝ) : ℝ := exp (-2 * (s - 1))

private noncomputable def shape (z : ℝ) : ℝ := exp (-z / (1 - z))

private noncomputable def shapeFirst (z : ℝ) : ℝ := shape z * (-1 / (1 - z)^2)

private noncomputable def shapeSecond (z : ℝ) : ℝ :=
  shape z * ((-1 / (1 - z)^2)^2 + -2 / (1 - z)^3)

private noncomputable def cutoff (s : ℝ) : ℝ := shape (decay s)

private noncomputable def cutoffFirst (s : ℝ) : ℝ := shapeFirst (decay s) * (-2 * decay s)

private noncomputable def cutoffSecond (s : ℝ) : ℝ :=
  shapeSecond (decay s) * (-2 * decay s)^2 + shapeFirst (decay s) * (4 * decay s)

private theorem decay_lt_one {s : ℝ} (hs : 1 < s) : decay s < 1 := by
  exact exp_lt_one_iff.mpr (by linarith : -2 * (s - 1) < 0)

private theorem profile_eq {s : ℝ} (hs : 1 < s) :
    profile s = s ^ (1 / 3 : ℝ) * cutoff s := by
  unfold profile cutoff shape decay
  congr 2
  rw [show -2 * (s - 1) = -(2 * (s - 1)) by ring, exp_neg]
  have hpos : 0 < exp (2 * (s - 1)) := exp_pos _
  have hgt : 1 < exp (2 * (s - 1)) := one_lt_exp_iff.mpr (by linarith)
  field_simp [ne_of_gt hpos, ne_of_gt (sub_pos.mpr hgt)]

private theorem profile_eventuallyEq {s : ℝ} (hs : 1 < s) :
    profile =ᶠ[𝓝 s] fun x => x ^ (1 / 3 : ℝ) * cutoff x := by
  filter_upwards [Ioi_mem_nhds hs] with x hx using profile_eq hx

/-- The radial factor is twice continuously differentiable in the open disk away
from its center when expressed in the logarithmic radius `s > 1`. -/
theorem profile_smooth {s : ℝ} (hs : 1 < s) : ContDiffAt ℝ 2 profile s := by
  apply ContDiffAt.congr_of_eventuallyEq _ (profile_eventuallyEq hs)
  apply ContDiffAt.mul (contDiffAt_rpow_const_of_ne (ne_of_gt (by linarith : 0 < s)))
  have hd : 1 - decay s ≠ 0 := ne_of_gt (sub_pos.mpr (decay_lt_one hs))
  unfold cutoff shape decay at *
  fun_prop (disch := exact hd)

private theorem decay_deriv (s : ℝ) : HasDerivAt decay (-2 * decay s) s := by
  have h := ((hasDerivAt_id s).sub_const (1 : ℝ)).const_mul (-2)
  convert h.exp using 1
  simp [decay, mul_comm]

private theorem shape_deriv {z : ℝ} (hz : 1 - z ≠ 0) :
    HasDerivAt shape (shapeFirst z) z := by
  have h := (((hasDerivAt_id z).neg).div
    ((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id z)) hz).exp
  convert h using 1
  simp [shape, shapeFirst, div_eq_mul_inv]

private theorem shapeFirst_deriv {z : ℝ} (hz : 1 - z ≠ 0) :
    HasDerivAt shapeFirst (shapeSecond z) z := by
  have hs := ((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id z)).pow 2
  have h := (shape_deriv hz).mul ((hasDerivAt_const z (-1 : ℝ)).div hs (pow_ne_zero _ hz))
  convert h using 1
  simp [shapeFirst, shapeSecond]
  field_simp [hz]

private theorem cutoff_deriv {s : ℝ} (hs : 1 < s) :
    HasDerivAt cutoff (cutoffFirst s) s :=
  (shape_deriv (ne_of_gt (sub_pos.mpr (decay_lt_one hs)))).comp s (decay_deriv s)

private theorem cutoffFirst_deriv {s : ℝ} (hs : 1 < s) :
    HasDerivAt cutoffFirst (cutoffSecond s) s := by
  have hd := decay_deriv s
  have h := ((shapeFirst_deriv (ne_of_gt (sub_pos.mpr (decay_lt_one hs)))).comp s hd).mul
    (hd.const_mul (-2))
  convert h using 1
  simp only [cutoffSecond, Function.comp_apply]
  ring

private theorem profile_deriv {s : ℝ} (hs : 1 < s) :
    deriv profile s = 1 / 3 * s ^ (-2 / 3 : ℝ) * cutoff s + s ^ (1 / 3 : ℝ) * cutoffFirst s := by
  have hp := hasDerivAt_rpow_const (p := (1 / 3 : ℝ))
    (Or.inl (ne_of_gt (by linarith : 0 < s)))
  have h := ((hp.mul (cutoff_deriv hs)).congr_of_eventuallyEq (profile_eventuallyEq hs)).deriv
  rw [show (1 / 3 : ℝ) - 1 = -2 / 3 by norm_num] at h
  exact h

private theorem profile_second {s : ℝ} (hs : 1 < s) :
    deriv (deriv profile) s =
      (-2 / 9 : ℝ) * s ^ (-5 / 3 : ℝ) * cutoff s +
        (2 / 3 : ℝ) * s ^ (-2 / 3 : ℝ) * cutoffFirst s +
          s ^ (1 / 3 : ℝ) * cutoffSecond s := by
  have hpos : 0 < s := by linarith
  have hp (p : ℝ) := hasDerivAt_rpow_const (p := p) (Or.inl hpos.ne')
  have hA := (((hp (-2 / 3)).const_mul (1 / 3)).mul (cutoff_deriv hs))
  have hB := (hp (1 / 3)).mul (cutoffFirst_deriv hs)
  have heq : deriv profile =ᶠ[𝓝 s] fun x =>
      1 / 3 * x ^ (-2 / 3 : ℝ) * cutoff x + x ^ (1 / 3 : ℝ) * cutoffFirst x := by
    filter_upwards [Ioi_mem_nhds hs] with x hx using profile_deriv hx
  have h := ((hA.add hB).congr_of_eventuallyEq heq).deriv
  rw [h, show (-2 / 3 : ℝ) - 1 = -5 / 3 by norm_num,
    show (1 / 3 : ℝ) - 1 = -2 / 3 by norm_num]
  ring

private theorem scaled_decay (p : ℝ) :
    Tendsto (fun s => s ^ p * decay s) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p 2 (by norm_num)).const_mul (exp 2)
  simp only [mul_zero] at h
  apply h.congr
  intro s
  rw [decay, show -2 * (s - 1) = 2 + -2 * s by ring, exp_add]
  ring

private theorem decay_limit : Tendsto decay atTop (𝓝 0) := by
  simpa only [rpow_zero, one_mul] using scaled_decay 0

private theorem cutoff_limit : Tendsto cutoff atTop (𝓝 1) := by
  have hc : ContinuousAt shape 0 := by unfold shape; fun_prop (disch := norm_num)
  simpa [shape, cutoff, Function.comp_def] using hc.tendsto.comp decay_limit

private theorem cutoffFirst_limit : Tendsto (fun s => s * cutoffFirst s) atTop (𝓝 0) := by
  have hc : ContinuousAt shapeFirst 0 := by unfold shapeFirst shape; fun_prop (disch := norm_num)
  have hd : Tendsto (fun s => s * decay s) atTop (𝓝 0) := by
    simpa only [rpow_one] using scaled_decay 1
  have h := ((hc.tendsto.comp decay_limit).mul hd).const_mul (-2)
  simp only [mul_zero] at h
  apply h.congr
  intro s
  simp only [cutoffFirst, Function.comp_apply]
  ring

private theorem cutoffSecond_limit : Tendsto (fun s => s^2 * cutoffSecond s) atTop (𝓝 0) := by
  have hc₁ : ContinuousAt shapeFirst 0 := by
    unfold shapeFirst shape
    fun_prop (disch := norm_num)
  have hc₂ : ContinuousAt shapeSecond 0 := by
    unfold shapeSecond shape
    fun_prop (disch := norm_num)
  have hd : Tendsto (fun s => s^2 * decay s) atTop (𝓝 0) := by
    simpa only [rpow_two] using scaled_decay 2
  have h₁ := (((hc₂.tendsto.comp decay_limit).mul hd).mul decay_limit).const_mul 4
  have h₂ := ((hc₁.tendsto.comp decay_limit).mul hd).const_mul 4
  have h := h₁.add h₂
  simp only [mul_zero, add_zero] at h
  apply h.congr
  intro s
  simp only [cutoffSecond, Function.comp_apply]
  ring

/-- The radial factor divided by `s^(1/3)` tends to one. -/
theorem profile_scaled_limit : Tendsto (fun s => s ^ (-1 / 3 : ℝ) * profile s) atTop (𝓝 1) := by
  apply cutoff_limit.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with s hs
  have hp : 0 < s := by linarith
  rw [profile_eq hs, ← mul_assoc, ← rpow_add hp]
  norm_num

/-- The scaled first derivative tends to the derivative coefficient of the power `s^(1/3)`. -/
theorem profile_first_scaled_limit :
    Tendsto (fun s => s ^ (2 / 3 : ℝ) * deriv profile s) atTop (𝓝 (1 / 3 : ℝ)) := by
  have h := (cutoff_limit.const_mul (1 / 3)).add cutoffFirst_limit
  simp only [mul_one, add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with s hs
  have hp : 0 < s := by linarith
  rw [profile_deriv hs]
  symm
  calc
    _ = (1 / 3) * (s ^ (2 / 3 : ℝ) * s ^ (-2 / 3 : ℝ)) * cutoff s
        + (s ^ (2 / 3 : ℝ) * s ^ (1 / 3 : ℝ)) * cutoffFirst s := by ring
    _ = _ := by simp only [← rpow_add hp]; norm_num [rpow_one]

/-- The scaled second derivative tends to the second derivative coefficient of `s^(1/3)`. -/
theorem profile_second_scaled_limit :
    Tendsto (fun s => s ^ (5 / 3 : ℝ) * deriv (deriv profile) s) atTop (𝓝 (-2 / 9 : ℝ)) := by
  have h := ((cutoff_limit.const_mul (-2 / 9)).add (cutoffFirst_limit.const_mul (2 / 3))).add
    cutoffSecond_limit
  simp only [mul_one, mul_zero, add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with s hs
  have hp : 0 < s := by linarith
  rw [profile_second hs]
  symm
  calc
    _ = (-2 / 9) * (s ^ (5 / 3 : ℝ) * s ^ (-5 / 3 : ℝ)) * cutoff s
        + (2 / 3) * ((s ^ (5 / 3 : ℝ) * s ^ (-2 / 3 : ℝ)) * cutoffFirst s)
        + (s ^ (5 / 3 : ℝ) * s ^ (1 / 3 : ℝ)) * cutoffSecond s := by ring
    _ = _ := by simp only [← rpow_add hp]; norm_num [rpow_one, rpow_two]

private theorem inverse_limit : Tendsto (fun s : ℝ => s ^ (-1 : ℝ)) atTop (𝓝 0) :=
  tendsto_rpow_neg_atTop one_pos

private theorem pairing_first_limit :
    Tendsto (fun s => s ^ (1 / 3 : ℝ) * (profile s * deriv profile s)) atTop (𝓝 (1 / 3 : ℝ)) := by
  have h := profile_scaled_limit.mul profile_first_scaled_limit
  simp only [one_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hp
  have he : s ^ (-1 / 3 : ℝ) * s ^ (2 / 3 : ℝ) = s ^ (1 / 3 : ℝ) := by
    rw [← rpow_add hp]
    congr 1
    norm_num
  rw [← he]
  ring

private theorem first_sq_limit :
    Tendsto (fun s => s ^ (1 / 3 : ℝ) * (deriv profile s)^2) atTop (𝓝 0) := by
  have h := inverse_limit.mul (profile_first_scaled_limit.pow 2)
  simp only [zero_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hp
  have he : s ^ (-1 : ℝ) * s ^ (2 / 3 : ℝ) * s ^ (2 / 3 : ℝ) = s ^ (1 / 3 : ℝ) := by
    rw [← rpow_add hp, ← rpow_add hp]
    congr 1
    norm_num
  rw [← he]
  ring

private theorem pairing_second_limit :
    Tendsto (fun s => s ^ (1 / 3 : ℝ) * (profile s * deriv (deriv profile) s)) atTop (𝓝 0) := by
  have h := inverse_limit.mul (profile_scaled_limit.mul profile_second_scaled_limit)
  simp only [zero_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hp
  have he : s ^ (-1 : ℝ) * s ^ (-1 / 3 : ℝ) * s ^ (5 / 3 : ℝ) = s ^ (1 / 3 : ℝ) := by
    rw [← rpow_add hp, ← rpow_add hp]
    congr 1
    norm_num
  rw [← he]
  ring

/-- The scaled coefficient of the second angular harmonic of the radial convection tends to
`-2/3`. Its nonzero limit determines the sign and size of the annular pairings. -/
theorem radial_limit :
    Tendsto (fun s : ℝ => s ^ (1 / 3 : ℝ) * (-2 * profile s * deriv profile s + (deriv profile s)^2))
      atTop (𝓝 (-2 / 3 : ℝ)) := by
  have h := (pairing_first_limit.const_mul (-2)).add first_sq_limit
  norm_num at h ⊢
  apply h.congr
  intro s
  ring

/-- The scaled coefficient of the second angular harmonic of the tangential convection tends
to zero. -/
theorem tangential_limit :
    Tendsto (fun s : ℝ =>
        s ^ (1 / 3 : ℝ) * (((deriv profile s)^2 - profile s * deriv (deriv profile) s) / 2))
      atTop (𝓝 (0 : ℝ)) := by
  have h := (first_sq_limit.sub pairing_second_limit).div_const 2
  simp only [sub_zero, zero_div] at h
  apply h.congr
  intro s
  ring

end CNSAV.Rough
