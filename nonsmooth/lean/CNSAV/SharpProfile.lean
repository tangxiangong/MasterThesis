import CNSAV.RoughProfile

/-!
# Derivative bounds for the fixed logarithmic profile

Differentiation in logarithmic radius acts on functions of the cutoff
argument `z = exp (-2 * (s - 1))` by the operator `-2 z d/dz`.
Every differentiated cutoff therefore has an exponentially small factor.
This gives the third derivative estimate for the fixed initial datum.
-/

namespace CNSAV.Rough

open Filter Real Set
open scoped Topology ContDiff

private noncomputable def argument (s : ℝ) : ℝ := exp (-2 * (s - 1))

private noncomputable def cutShape : ℕ → ℝ → ℝ
  | 0 => fun z => exp (-z / (1 - z))
  | n + 1 => fun z => (-2 * z) * deriv (cutShape n) z

private noncomputable def cut (n : ℕ) (s : ℝ) : ℝ := cutShape n (argument s)

private noncomputable def term (p : ℝ) (n : ℕ) (s : ℝ) : ℝ := s ^ p * cut n s

private theorem cutShape_smooth (n : ℕ) : ContDiffOn ℝ ∞ (cutShape n) (Iio (1 : ℝ)) := by
  induction n with
  | zero =>
    intro z hz
    have hd : 1 - z ≠ 0 := ne_of_gt (sub_pos.mpr hz)
    have h : ContDiffAt ℝ ∞ (fun y : ℝ => exp (-y / (1 - y))) z := by
      fun_prop (disch := exact hd)
    exact h.contDiffWithinAt
  | succ n ih =>
    change ContDiffOn ℝ ∞ (fun z : ℝ => (-2 * z) * deriv (cutShape n) z) (Iio 1)
    have hd := ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Iio).mp ih).2
    exact ((contDiffOn_const (c := (-2 : ℝ))).mul contDiffOn_id).mul hd

private theorem argument_deriv (s : ℝ) : HasDerivAt argument (-2 * argument s) s := by
  have h := ((hasDerivAt_id s).sub_const (1 : ℝ)).const_mul (-2)
  convert h.exp using 1
  simp [argument, mul_comm]

private theorem argument_lt_one {s : ℝ} (hs : 1 < s) : argument s < 1 :=
  exp_lt_one_iff.mpr (by linarith : -2 * (s - 1) < 0)

private theorem cut_deriv (n : ℕ) {s : ℝ} (hs : 1 < s) :
    HasDerivAt (cut n) (cut (n + 1) s) s := by
  have h := ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Iio).mp (cutShape_smooth n)).1
  have hd := (h (argument s) (argument_lt_one hs)).differentiableAt
    (Iio_mem_nhds (argument_lt_one hs))
  simpa only [cut, cutShape, mul_comm] using hd.hasDerivAt.comp s (argument_deriv s)

private theorem term_deriv (p : ℝ) (n : ℕ) {s : ℝ} (hs : 1 < s) :
    HasDerivAt (term p n) (p * term (p - 1) n s + term p (n + 1) s) s := by
  have hp := hasDerivAt_rpow_const (p := p) (Or.inl (ne_of_gt (by linarith : 0 < s)))
  simpa only [term, mul_assoc] using hp.mul (cut_deriv n hs)

private theorem profile_term {s : ℝ} (hs : 1 < s) : profile s = term (1 / 3) 0 s := by
  unfold profile term cut cutShape argument
  congr 2
  rw [show -2 * (s - 1) = -(2 * (s - 1)) by ring, exp_neg]
  have hpos : 0 < exp (2 * (s - 1)) := exp_pos _
  have hgt : 1 < exp (2 * (s - 1)) := one_lt_exp_iff.mpr (by linarith)
  field_simp [ne_of_gt hpos, ne_of_gt (sub_pos.mpr hgt)]

private theorem profile_deriv_term {s : ℝ} (hs : 1 < s) :
    deriv profile s = (1 / 3) * term (-2 / 3) 0 s + term (1 / 3) 1 s := by
  have heq : profile =ᶠ[𝓝 s] term (1 / 3) 0 := by
    filter_upwards [Ioi_mem_nhds hs] with x hx using profile_term hx
  simpa only [show (1 / 3 : ℝ) - 1 = -2 / 3 by norm_num] using
    ((term_deriv (1 / 3) 0 hs).congr_of_eventuallyEq heq).deriv

private theorem profile_second_term {s : ℝ} (hs : 1 < s) :
    deriv (deriv profile) s =
      (-2 / 9) * term (-5 / 3) 0 s +
        (2 / 3) * term (-2 / 3) 1 s + term (1 / 3) 2 s := by
  have heq : deriv profile =ᶠ[𝓝 s] fun x => (1 / 3) * term (-2 / 3) 0 x + term (1 / 3) 1 x := by
    filter_upwards [Ioi_mem_nhds hs] with x hx using profile_deriv_term hx
  have h := (((term_deriv (-2 / 3) 0 hs).const_mul (1 / 3)).add (term_deriv (1 / 3) 1 hs))
  rw [(h.congr_of_eventuallyEq heq).deriv, show (-2 / 3 : ℝ) - 1 = -5 / 3 by norm_num,
    show (1 / 3 : ℝ) - 1 = -2 / 3 by norm_num]
  ring

private theorem profile_third_term {s : ℝ} (hs : 1 < s) :
    deriv (deriv (deriv profile)) s =
      (10 / 27) * term (-8 / 3) 0 s - (2 / 3) * term (-5 / 3) 1 s +
        term (-2 / 3) 2 s + term (1 / 3) 3 s := by
  have heq : deriv (deriv profile) =ᶠ[𝓝 s] fun x =>
      (-2 / 9) * term (-5 / 3) 0 x + (2 / 3) * term (-2 / 3) 1 x + term (1 / 3) 2 x := by
    filter_upwards [Ioi_mem_nhds hs] with x hx using profile_second_term hx
  have h0 := (term_deriv (-5 / 3) 0 hs).const_mul (-2 / 9)
  have h1 := (term_deriv (-2 / 3) 1 hs).const_mul (2 / 3)
  have h2 := term_deriv (1 / 3) 2 hs
  rw [(((h0.add h1).add h2).congr_of_eventuallyEq heq).deriv,
    show (-5 / 3 : ℝ) - 1 = -8 / 3 by norm_num, show (-2 / 3 : ℝ) - 1 = -5 / 3 by norm_num,
    show (1 / 3 : ℝ) - 1 = -2 / 3 by norm_num]
  ring

private theorem argument_scaled_limit (p : ℝ) :
    Tendsto (fun s => s ^ p * argument s) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p 2 (by norm_num)).const_mul (exp 2)
  simp only [mul_zero] at h
  apply h.congr
  intro s
  rw [argument, show -2 * (s - 1) = 2 + -2 * s by ring, exp_add]
  ring

private theorem argument_limit : Tendsto argument atTop (𝓝 0) := by
  simpa only [rpow_zero, one_mul] using argument_scaled_limit 0

private theorem cut_limit : Tendsto (cut 0) atTop (𝓝 1) := by
  have hc := (cutShape_smooth 0).continuousOn.continuousAt
    (Iio_mem_nhds zero_lt_one)
  simpa only [cutShape, neg_zero, sub_zero, zero_div, exp_zero, Function.comp_def, cut]
    using hc.tendsto.comp argument_limit

private theorem cut_deriv_limit (n : ℕ) (p : ℝ) :
    Tendsto (fun s => s ^ p * cut (n + 1) s) atTop (𝓝 0) := by
  have hc := ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Iio).mp (cutShape_smooth n)).2
  have hd := hc.continuousOn.continuousAt (Iio_mem_nhds zero_lt_one)
  have h := ((argument_scaled_limit p).mul (hd.tendsto.comp argument_limit)).const_mul (-2)
  simp only [zero_mul, mul_zero] at h
  apply h.congr
  intro s
  simp only [Function.comp_apply, cut, cutShape]
  ring

/-- The scaled third derivative tends to the third derivative coefficient of the power
`s^(1/3)`. In particular, the third derivative is bounded by a multiple of
`s^(-8/3)` at large logarithmic radii. -/
theorem profile_third_scaled_limit :
    Tendsto (fun s => s ^ (8 / 3 : ℝ) * deriv (deriv (deriv profile)) s) atTop (𝓝 (10 / 27 : ℝ)) := by
  have h := (((cut_limit.const_mul (10 / 27)).sub ((cut_deriv_limit 0 1).const_mul (2 / 3))).add
    (cut_deriv_limit 1 2)).add (cut_deriv_limit 2 3)
  simp only [mul_one, mul_zero, sub_zero, add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with s hs
  have hp : 0 < s := by linarith
  rw [profile_third_term hs]
  symm
  calc
    _ = (10 / 27) * (s ^ (8 / 3 : ℝ) * s ^ (-8 / 3 : ℝ)) * cut 0 s
        - (2 / 3) * ((s ^ (8 / 3 : ℝ) * s ^ (-5 / 3 : ℝ)) * cut 1 s)
        + (s ^ (8 / 3 : ℝ) * s ^ (-2 / 3 : ℝ)) * cut 2 s
        + (s ^ (8 / 3 : ℝ) * s ^ (1 / 3 : ℝ)) * cut 3 s := by unfold term; ring
    _ = _ := by simp only [← rpow_add hp]; norm_num [rpow_one]

private theorem profile_smooth_on : ContDiffOn ℝ ∞ profile (Ioi (1 : ℝ)) := by
  intro s hs
  have hne : exp (2 * (s - 1)) - 1 ≠ 0 := by
    apply ne_of_gt (sub_pos.mpr (one_lt_exp_iff.mpr _))
    change 1 < s at hs
    linarith
  have hw := contDiffAt_rpow_const_of_ne (p := (1 / 3 : ℝ)) (n := ∞)
    (ne_of_gt ((by norm_num : (0 : ℝ) < 1).trans hs))
  have he : ContDiffAt ℝ ∞ (fun y : ℝ => exp (-1 / (exp (2 * (y - 1)) - 1))) s := by
    fun_prop (disch := exact hne)
  exact (hw.mul he).contDiffWithinAt

/-- The actual radial profile is three times continuously differentiable
at each logarithmic radius `s > 1`. -/
theorem profile_smooth_three {s : ℝ} (hs : 1 < s) : ContDiffAt ℝ 3 profile s :=
  contDiffAt_infty.mp ((profile_smooth_on s hs).contDiffAt (Ioi_mem_nhds hs)) 3

/-- The scaled profile limit yields a uniform power estimate away from the
boundary of its smoothness interval. -/
private theorem bound_of_scaled_limit {f : ℝ → ℝ} {p c : ℝ}
    (hf : ContinuousOn f (Ioi (1 : ℝ)))
    (hl : Tendsto (fun s => s ^ p * f s) atTop (𝓝 c)) :
    ∃ K : ℝ, 0 < K ∧ ∀ s : ℝ, 2 ≤ s → |f s| ≤ K * s ^ (-p) := by
  obtain ⟨S, hS⟩ := eventually_atTop.mp (hl.abs.eventually_le_const
    (lt_add_of_pos_right |c| zero_lt_one))
  have hsub : Icc 2 (max 2 S) ⊆ Ioi (1 : ℝ) := fun _ hx =>
    (by norm_num : (1 : ℝ) < 2).trans_le hx.1
  have hp_cont : ContinuousOn (fun x : ℝ => x ^ p) (Ioi (1 : ℝ)) := by
    intro s hs
    have hspos : 0 < s := (by norm_num : (0 : ℝ) < 1).trans hs
    exact (continuousAt_id.rpow_const (Or.inl hspos.ne')).continuousWithinAt
  have hc := (hp_cont.mul hf).abs
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (hc.mono hsub)
  let K := max (|c| + 1) M
  refine ⟨K, lt_of_lt_of_le (by linarith [abs_nonneg c]) (le_max_left _ _), ?_⟩
  intro s hs
  have hp : 0 < s := (by norm_num : (0 : ℝ) < 2).trans_le hs
  have hb : |s ^ p * f s| ≤ K := by
    by_cases ht : S ≤ s
    · exact (hS s ht).trans (le_max_left _ _)
    · exact (hM (mem_image_of_mem _ ⟨hs, (le_of_not_ge ht).trans (le_max_right _ _)⟩)).trans
        (le_max_right _ _)
  have hpow := rpow_nonneg hp.le (-p)
  calc
    |f s| = s ^ (-p) * |s ^ p * f s| := by
      rw [← abs_of_nonneg hpow, ← abs_mul, ← mul_assoc, ← rpow_add hp, neg_add_cancel, rpow_zero, one_mul]
    _ ≤ s ^ (-p) * K := mul_le_mul_of_nonneg_left hb hpow
    _ = _ := mul_comm _ _

/-- For every logarithmic radius `s ≥ 2`, the initial profile is bounded by a
multiple of `s^(1/3)` and each of its first three derivatives by a multiple of
`s^(-2/3)`. The constant is common to all four estimates. -/
theorem profile_bounds :
    ∃ K : ℝ, 0 < K ∧ ∀ s : ℝ, 2 ≤ s →
      |profile s| ≤ K * s ^ (1 / 3 : ℝ) ∧
      |deriv profile s| ≤ K * s ^ (-2 / 3 : ℝ) ∧
      |deriv (deriv profile) s| ≤ K * s ^ (-2 / 3 : ℝ) ∧
      |deriv (deriv (deriv profile)) s| ≤ K * s ^ (-2 / 3 : ℝ) := by
  have h0 := profile_smooth_on
  have h1 := ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mp h0).2
  have h2 := ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mp h1).2
  have h3 := ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mp h2).2
  obtain ⟨K0, hK0, b0⟩ := bound_of_scaled_limit h0.continuousOn profile_scaled_limit
  obtain ⟨K1, hK1, b1⟩ := bound_of_scaled_limit h1.continuousOn profile_first_scaled_limit
  obtain ⟨K2, hK2, b2⟩ := bound_of_scaled_limit h2.continuousOn profile_second_scaled_limit
  obtain ⟨K3, hK3, b3⟩ := bound_of_scaled_limit h3.continuousOn profile_third_scaled_limit
  let K := max (max K0 K1) (max K2 K3)
  have hk0 : K0 ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hk1 : K1 ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hk2 : K2 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hk3 : K3 ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K, hK0.trans_le hk0, fun s hs => ?_⟩
  have hs1 : 1 ≤ s := (by norm_num : (1 : ℝ) ≤ 2).trans hs
  have hbound {q q' C a : ℝ} (hc : 0 ≤ C) (hC : C ≤ K) (hq : q ≤ q')
      (ha : a ≤ C * s ^ q) : a ≤ K * s ^ q' :=
    ha.trans ((mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hs1 hq) hc).trans
      (mul_le_mul_of_nonneg_right hC (rpow_nonneg (zero_le_one.trans hs1) q')))
  exact ⟨hbound hK0.le hk0 (by norm_num) (b0 s hs),
    hbound hK1.le hk1 (by norm_num) (b1 s hs),
    hbound hK2.le hk2 (by norm_num) (b2 s hs),
    hbound hK3.le hk3 (by norm_num) (b3 s hs)⟩

end CNSAV.Rough
