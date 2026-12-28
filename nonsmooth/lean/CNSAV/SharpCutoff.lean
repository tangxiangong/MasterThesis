import CNSAV.RoughProfile
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Capping the singular profile in logarithmic radius

The velocity is made constant near the center by capping the radial profile
over a unit interval in logarithmic radius. The extra derivatives of the
cutoff multiply the increment of the profile over that interval.
-/

namespace CNSAV.Rough

open Filter Real Set
open scoped Topology

/-- The transition is smooth, takes values in the unit interval and has
bounded first, second and third derivatives. -/
structure Cutoff (χ : ℝ → ℝ) (A : ℝ) : Prop where
  /-- Nonnegative common bound for the three derivatives. -/
  bound_nonneg : 0 ≤ A
  /-- Smoothness across both endpoints of the transition. -/
  smooth : ContDiff ℝ 3 χ
  /-- Values outside the transition on the left. -/
  left : ∀ x ≤ 0, χ x = 1
  /-- Values outside the transition on the right. -/
  right : ∀ x ≥ 1, χ x = 0
  /-- The function gives convex weights throughout the transition. -/
  unit : ∀ x, χ x ∈ Icc 0 1
  /-- Bounds on the derivatives used in the Leibniz formulas. -/
  derivatives : ∀ x, |deriv χ x| ≤ A ∧
    |deriv (deriv χ) x| ≤ A ∧ |deriv (deriv (deriv χ)) x| ≤ A

/-- Freeze the value at `F L` over the shifted transition. The cap equals
`F` for `s ≤ L` and equals `F L` for `L+1 ≤ s`. -/
def cappedProfile (F χ : ℝ → ℝ) (L s : ℝ) : ℝ :=
  F L + χ (s - L) * (F s - F L)

/-- The profile and all three derivatives agree with the original profile
at every point strictly before the transition. -/
theorem capped_left {F χ : ℝ → ℝ} {A L s : ℝ} (hc : Cutoff χ A) (hs : s < L) :
    cappedProfile F χ L s = F s ∧
    deriv (cappedProfile F χ L) s = deriv F s ∧
    deriv (deriv (cappedProfile F χ L)) s = deriv (deriv F) s ∧
    deriv (deriv (deriv (cappedProfile F χ L))) s = deriv (deriv (deriv F)) s := by
  have he : cappedProfile F χ L =ᶠ[𝓝 s] F := by
    filter_upwards [Iio_mem_nhds hs] with u hu
    simp [cappedProfile, hc.left _ (sub_nonpos.mpr hu.le)]
  exact ⟨he.self_of_nhds, he.deriv_eq, he.deriv.deriv_eq, he.deriv.deriv.deriv_eq⟩

/-- The central cap is constant and all three derivatives vanish strictly
beyond the transition. -/
theorem capped_flat {F χ : ℝ → ℝ} {A L s : ℝ} (hc : Cutoff χ A) (hs : L+1 < s) :
    cappedProfile F χ L s = F L ∧
    deriv (cappedProfile F χ L) s = 0 ∧
    deriv (deriv (cappedProfile F χ L)) s = 0 ∧
    deriv (deriv (deriv (cappedProfile F χ L))) s = 0 := by
  have he : cappedProfile F χ L =ᶠ[𝓝 s] fun _ => F L := by
    filter_upwards [Ioi_mem_nhds hs] with u hu
    simp [cappedProfile, hc.right (u-L) (by linarith [mem_Ioi.mp hu])]
  refine ⟨he.self_of_nhds, ?_, ?_, ?_⟩
  · rw [he.deriv_eq, deriv_const]
  · rw [he.deriv.deriv_eq, deriv_const', deriv_const]
  · rw [he.deriv.deriv.deriv_eq, deriv_const', deriv_const', deriv_const]

private theorem deriv_contDiffAt {f : ℝ → ℝ} {s : ℝ} {m n : WithTop ℕ∞}
    (h : ContDiffAt ℝ n f s) (hmn : m + 1 ≤ n) : ContDiffAt ℝ m (deriv f) s := by
  exact (h.fderiv_right hmn).clm_apply
    (contDiffAt_const : ContDiffAt ℝ m (fun _ : ℝ => (1 : ℝ)) s)

/-- The usual smooth transition, reflected in value, supplies a cutoff.
All of its derivatives are zero outside the compact transition interval. -/
theorem cutoff_exists : ∃ χ : ℝ → ℝ, ∃ A : ℝ, Cutoff χ A := by
  let χ := fun x : ℝ => 1 - Real.smoothTransition x
  have hχ : ContDiff ℝ 3 χ := contDiff_const.sub Real.smoothTransition.contDiff
  have left (x : ℝ) (hx : x ≤ 0) : χ x = 1 := by
    simp [χ, Real.smoothTransition.zero_of_nonpos hx]
  have right (x : ℝ) (hx : 1 ≤ x) : χ x = 0 := by
    simp [χ, Real.smoothTransition.one_of_one_le hx]
  let g := fun x : ℝ => |deriv χ x| + |deriv (deriv χ) x| + |deriv (deriv (deriv χ)) x|
  have c : Continuous g := continuous_iff_continuousAt.mpr fun x => by
    have d₁ := deriv_contDiffAt (m := 2) (hχ.contDiffAt (x := x)) (by norm_num)
    have d₂ := deriv_contDiffAt (m := 1) d₁ (by norm_num)
    have d₃ := deriv_contDiffAt (m := 0) d₂ (by norm_num)
    exact (d₁.continuousAt.abs.add d₂.continuousAt.abs).add d₃.continuousAt.abs
  obtain ⟨A, hA⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image c.continuousOn
  refine ⟨χ, max 0 A, le_max_left _ _, hχ, left, right, ?_, ?_⟩
  · intro x
    exact ⟨sub_nonneg.mpr (Real.smoothTransition.le_one x),
      sub_le_self 1 (Real.smoothTransition.nonneg x)⟩
  · intro x
    have b : g x ≤ max 0 A := by
      by_cases hx : x ∈ Icc (0 : ℝ) 1
      · exact (hA (mem_image_of_mem _ hx)).trans (le_max_right _ _)
      have he : ∃ v : ℝ, χ =ᶠ[𝓝 x] fun _ => v := by
        by_cases hl : x < 0
        · refine ⟨1, ?_⟩
          filter_upwards [Iio_mem_nhds hl] with y hy using left y (mem_Iio.mp hy).le
        · have hr : 1 < x := lt_of_not_ge (fun h => hx ⟨le_of_not_gt hl, h⟩)
          refine ⟨0, ?_⟩
          filter_upwards [Ioi_mem_nhds hr] with y hy using right y (mem_Ioi.mp hy).le
      obtain ⟨v,hv⟩ := he
      dsimp [g]
      rw [hv.deriv_eq, hv.deriv.deriv_eq, hv.deriv.deriv.deriv_eq]
      simpa only [deriv_const', deriv_const, abs_zero, add_zero] using le_max_left 0 A
    have n₁ := abs_nonneg (deriv χ x)
    have n₂ := abs_nonneg (deriv (deriv χ) x)
    have n₃ := abs_nonneg (deriv (deriv (deriv χ)) x)
    dsimp [g] at b
    exact ⟨by linarith, by linarith, by linarith⟩

/-- The capped profile preserves the differentiability order of the original
profile away from the disk boundary. -/
theorem capped_smooth {F χ : ℝ → ℝ} {A L s : ℝ} (hc : Cutoff χ A)
    (hf : ContDiffAt ℝ 3 F s) : ContDiffAt ℝ 3 (cappedProfile F χ L) s :=
  contDiffAt_const.add
    (((hc.smooth.contDiffAt (x := s-L)).comp s (contDiffAt_id.sub contDiffAt_const)).mul
      (hf.sub contDiffAt_const))

private theorem deriv_shifted {f : ℝ → ℝ} {L s : ℝ} (hf : DifferentiableAt ℝ f (s-L)) :
    HasDerivAt (fun x => f (x-L)) (deriv f (s-L)) s := by
  simpa only [Function.comp_def, mul_one] using hf.hasDerivAt.comp s
    ((hasDerivAt_id' s).sub_const L)

private theorem capped_deriv {F χ : ℝ → ℝ} {L s : ℝ}
    (hF : DifferentiableAt ℝ F s) (hχ : DifferentiableAt ℝ χ (s-L)) :
    deriv (cappedProfile F χ L) s =
      deriv χ (s-L) * (F s - F L) + χ (s-L) * deriv F s := by
  exact (((deriv_shifted hχ).mul (hF.hasDerivAt.sub_const (F L))).const_add (F L)).deriv

private theorem capped_second {F χ : ℝ → ℝ} {L s : ℝ}
    (hs : 1 < s) (hF : ∀ x > 1, ContDiffAt ℝ 3 F x) (hχ : ContDiff ℝ 3 χ) :
    deriv (deriv (cappedProfile F χ L)) s =
      deriv (deriv χ) (s-L) * (F s - F L) +
        2 * deriv χ (s-L) * deriv F s + χ (s-L) * deriv (deriv F) s := by
  have he : deriv (cappedProfile F χ L) =ᶠ[𝓝 s] fun x =>
      deriv χ (x-L) * (F x - F L) + χ (x-L) * deriv F x := by
    filter_upwards [Ioi_mem_nhds hs] with x hx using
      capped_deriv ((hF x hx).differentiableAt (by norm_num))
        (hχ.differentiable (by norm_num) _)
  have df := (hF s hs).differentiableAt (by norm_num)
  have df₁ := (deriv_contDiffAt (m := 2) (hF s hs) (by norm_num)).differentiableAt (by norm_num)
  have dc := deriv_shifted (hχ.differentiable (by norm_num) (s-L))
  have dc₁ := deriv_shifted
    ((deriv_contDiffAt (m := 2) hχ.contDiffAt (by norm_num)).differentiableAt
      (x := s-L) (by norm_num))
  rw [(((dc₁.mul (df.hasDerivAt.sub_const (F L))).add
    (dc.mul df₁.hasDerivAt)).congr_of_eventuallyEq he).deriv]
  ring

private theorem capped_third {F χ : ℝ → ℝ} {L s : ℝ}
    (hs : 1 < s) (hF : ∀ x > 1, ContDiffAt ℝ 3 F x) (hχ : ContDiff ℝ 3 χ) :
    deriv (deriv (deriv (cappedProfile F χ L))) s =
      deriv (deriv (deriv χ)) (s-L) * (F s - F L) +
        3 * deriv (deriv χ) (s-L) * deriv F s +
        3 * deriv χ (s-L) * deriv (deriv F) s +
        χ (s-L) * deriv (deriv (deriv F)) s := by
  have he : deriv (deriv (cappedProfile F χ L)) =ᶠ[𝓝 s] fun x =>
      deriv (deriv χ) (x-L) * (F x - F L) +
        2 * deriv χ (x-L) * deriv F x + χ (x-L) * deriv (deriv F) x := by
    filter_upwards [Ioi_mem_nhds hs] with x hx using capped_second hx hF hχ
  have fs₁ := deriv_contDiffAt (m := 2) (hF s hs) (by norm_num)
  have df := (hF s hs).differentiableAt (by norm_num)
  have df₁ := fs₁.differentiableAt (by norm_num)
  have df₂ := (deriv_contDiffAt (m := 1) fs₁ (by norm_num)).differentiableAt (by norm_num)
  have cs₁ := deriv_contDiffAt (m := 2) (s := s-L) hχ.contDiffAt (by norm_num)
  have dc := deriv_shifted (hχ.differentiable (by norm_num) (s-L))
  have dc₁ := deriv_shifted (cs₁.differentiableAt (by norm_num))
  have dc₂ := deriv_shifted
    ((deriv_contDiffAt (m := 1) cs₁ (by norm_num)).differentiableAt (by norm_num))
  rw [((((dc₂.mul (df.hasDerivAt.sub_const (F L))).add
    ((dc₁.const_mul (2 : ℝ)).mul df₁.hasDerivAt)).add
    (dc.mul df₂.hasDerivAt)).congr_of_eventuallyEq he).deriv]
  ring

private theorem profile_increment {F : ℝ → ℝ} {K L s : ℝ} (hK : 0 ≤ K)
    (hF : ∀ x ≥ 2, DifferentiableAt ℝ F x)
    (hd : ∀ x ≥ 2, |deriv F x| ≤ K * x ^ (-2/3 : ℝ))
    (hL : 2 ≤ L) (hs : L ≤ s) :
    |F s - F L| ≤ K * L ^ (-2/3 : ℝ) * (s-L) := by
  refine norm_image_sub_le_of_norm_deriv_le_segment' (f' := deriv F) (b := s)
    (fun x hx => (hF x (hL.trans hx.1)).hasDerivAt.hasDerivWithinAt) ?_ s ⟨hs, le_rfl⟩
  intro x hx
  exact (hd x (hL.trans hx.1)).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by linarith) hx.1 (by norm_num)) hK)

private theorem abs_mul_bound {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |a*b| ≤ A*B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

private theorem tail_bound {F χ : ℝ → ℝ} {K A L s : ℝ} (hK : 0 ≤ K)
    (hF : ∀ x ≥ 2, DifferentiableAt ℝ F x)
    (hd : ∀ x ≥ 2, |deriv F x| ≤ K * x ^ (-2/3 : ℝ))
    (hc : Cutoff χ A) (hL : 2 ≤ L) (hs : L ≤ s) :
    |F s - cappedProfile F χ L s| + |deriv F s - deriv (cappedProfile F χ L) s| ≤
      (A+1)*K*(1+s-L)*L ^ (-2/3 : ℝ) := by
  let q := L ^ (-2/3 : ℝ)
  have hq : 0 ≤ q := Real.rpow_nonneg (by linarith) _
  have hincr := profile_increment hK hF hd hL hs
  have hdom : |deriv F s| ≤ K*q := (hd s (hL.trans hs)).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by linarith) hs (by norm_num)) hK)
  have hunit : |1-χ (s-L)| ≤ 1 := by
    have hu := hc.unit (s-L)
    rw [abs_of_nonneg (sub_nonneg.mpr hu.2)]
    linarith [hu.1]
  have e₀ := abs_mul_bound hunit hincr
  have e₁ := abs_mul_bound hunit hdom
  have e₂ := abs_mul_bound (hc.derivatives (s-L)).1 hincr
  rw [show F s - cappedProfile F χ L s = (1-χ (s-L))*(F s - F L) by unfold cappedProfile; ring,
    capped_deriv (hF s (hL.trans hs)) (hc.smooth.differentiable (by norm_num) _)]
  rw [show deriv F s - (deriv χ (s-L)*(F s-F L) + χ (s-L)*deriv F s) =
    (1-χ (s-L))*deriv F s - deriv χ (s-L)*(F s-F L) by ring]
  have add := abs_sub ((1-χ (s-L))*deriv F s) (deriv χ (s-L)*(F s-F L))
  change _ ≤ (A+1)*K*(1+s-L)*q
  change _ ≤ 1*(K*q*(s-L)) at e₀
  change _ ≤ A*(K*q*(s-L)) at e₂
  nlinarith only [e₀, e₁, e₂, add, mul_nonneg hc.bound_nonneg (mul_nonneg hK hq)]

private theorem scale_compare {L s : ℝ} (hL : 4 ≤ L) (hs : L ≤ s) (ht : s ≤ L+1) :
    L ^ (-2/3 : ℝ) ≤ 2 * s ^ (-2/3 : ℝ) := by
  have hs₀ : 0 < s := by linarith
  have hp := Real.rpow_le_rpow_of_nonpos (x := s/2) (y := L)
    (by positivity) (by linarith) (z := (-2/3 : ℝ)) (by norm_num)
  apply hp.trans
  rw [Real.div_rpow hs₀.le (by norm_num : (0:ℝ) ≤ 2),
    show (-2/3 : ℝ) = -(2/3) by ring, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    div_inv_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le
    (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (2/3 : ℝ) ≤ 1)).trans_eq (Real.rpow_one 2))
    (Real.rpow_nonneg hs₀.le _)

private theorem abs_sum_three (a b c : ℝ) : |a+b+c| ≤ |a|+|b|+|c| :=
  (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)

private theorem abs_sum_four (a b c d : ℝ) : |a+b+c+d| ≤ |a|+|b|+|c|+|d| :=
  (abs_add_le _ _).trans (add_le_add_right (abs_sum_three _ _ _) _)

/-- Uniform pointwise bounds for the capped profile. The trilinear product
estimates use the original power bounds up to `L+1`. The profile error and its
first derivative grow at most linearly in `s-L` beyond `L`, at scale
`L^(-2/3)`. The same constant works for all cap locations `L ≥ 4`. -/
theorem capped_bounds {F χ : ℝ → ℝ} {K A : ℝ} (hK : 0 < K)
    (hsmooth : ∀ s > 1, ContDiffAt ℝ 3 F s)
    (hF : ∀ s ≥ 2, |F s| ≤ K * s ^ (1/3 : ℝ) ∧
      |deriv F s| ≤ K * s ^ (-2/3 : ℝ) ∧
      |deriv (deriv F) s| ≤ K * s ^ (-2/3 : ℝ) ∧
      |deriv (deriv (deriv F)) s| ≤ K * s ^ (-2/3 : ℝ))
    (hc : Cutoff χ A) :
    ∃ C > 0, ∀ L ≥ 4,
      (∀ s ≥ L, |F s - cappedProfile F χ L s| + |deriv F s - deriv (cappedProfile F χ L) s| ≤
        C * (1+s-L) * L ^ (-2/3 : ℝ)) ∧
      (∀ s, 2 ≤ s → s ≤ L+1 → |cappedProfile F χ L s| ≤ C * s ^ (1/3 : ℝ) ∧
        |deriv (cappedProfile F χ L) s| + |deriv (deriv (cappedProfile F χ L)) s| +
          |deriv (deriv (deriv (cappedProfile F χ L))) s| ≤ C * s ^ (-2/3 : ℝ)) := by
  have hA := hc.bound_nonneg
  let C := (14*A+3)*K
  have hc₁ : K ≤ C := by dsimp [C]; nlinarith
  have hc₃ : 3*K ≤ C := by dsimp [C]; nlinarith
  have hd : ∀ x ≥ 2, DifferentiableAt ℝ F x :=
    fun x hx => (hsmooth x (by linarith)).differentiableAt (by norm_num)
  refine ⟨C, hK.trans_le hc₁, fun L hL => ⟨?_, ?_⟩⟩
  · intro s hs
    have he := tail_bound hK.le hd (fun x hx => (hF x hx).2.1) hc (by linarith) hs
    have hC : (A+1)*K ≤ C := by dsimp [C]; nlinarith
    exact he.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC (by linarith)) (Real.rpow_nonneg (by linarith) _))
  · intro s hs ht
    have hs₀ : 0 ≤ s := by linarith
    have hq : 0 ≤ s ^ (-2/3 : ℝ) := Real.rpow_nonneg hs₀ _
    obtain ⟨hf₀, hf₁, hf₂, hf₃⟩ := hF s hs
    by_cases hlt : s < L
    · obtain ⟨e₀,e₁,e₂,e₃⟩ := capped_left hc hlt
      rw [e₀,e₁,e₂,e₃]
      refine ⟨hf₀.trans (mul_le_mul_of_nonneg_right hc₁ (Real.rpow_nonneg hs₀ _)), ?_⟩
      calc
        _ ≤ (3*K) * s ^ (-2/3 : ℝ) := by linarith only [hf₁,hf₂,hf₃]
        _ ≤ _ := mul_le_mul_of_nonneg_right hc₃ hq
    have hLs : L ≤ s := le_of_not_gt hlt
    have hL₂ : 2 ≤ L := by linarith
    have hL₀ : 0 ≤ L := by linarith
    have hFL := ((hF L hL₂).1).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow hL₀ hLs (by norm_num)) hK.le)
    have hu := hc.unit (s-L)
    have hχ₁ : |χ (s-L)| = χ (s-L) := abs_of_nonneg hu.1
    have hχ₂ : |1-χ (s-L)| = 1-χ (s-L) := abs_of_nonneg (sub_nonneg.mpr hu.2)
    have hp₀ := abs_mul_bound (le_of_eq hχ₂) hFL
    have hp₁ := abs_mul_bound (le_of_eq hχ₁) hf₀
    constructor
    · rw [show cappedProfile F χ L s = (1-χ (s-L))*F L + χ (s-L)*F s by
        unfold cappedProfile; ring]
      have hb := (abs_add_le _ _).trans (add_le_add hp₀ hp₁)
      exact hb.trans (by rw [← add_mul, sub_add_cancel, one_mul]
                         exact mul_le_mul_of_nonneg_right hc₁ (Real.rpow_nonneg hs₀ _))
    have hinc : |F s-F L| ≤ 2 * (K * s ^ (-2/3 : ℝ)) := calc
      _ ≤ K * L ^ (-2/3 : ℝ) * (s-L) := profile_increment hK.le hd
        (fun x hx => (hF x hx).2.1) hL₂ hLs
      _ ≤ K * L ^ (-2/3 : ℝ) := mul_le_of_le_one_right
        (by positivity) (by linarith)
      _ ≤ _ := (mul_le_mul_of_nonneg_left (scale_compare hL hLs ht) hK.le).trans_eq (by ring)
    obtain ⟨h₁, h₂, h₃⟩ := hc.derivatives (s-L)
    have h₀ : |χ (s-L)| ≤ 1 := hχ₁.le.trans hu.2
    rw [capped_deriv (hd s hs) (hc.smooth.differentiable (by norm_num) _),
      capped_second (by linarith) hsmooth hc.smooth, capped_third (by linarith) hsmooth hc.smooth]
    have b₁ := (abs_add_le _ _).trans (add_le_add (abs_mul_bound h₁ hinc) (abs_mul_bound h₀ hf₁))
    have b₂ := (abs_sum_three _ _ _).trans (add_le_add (add_le_add (abs_mul_bound h₂ hinc)
      (abs_mul_bound (abs_mul_bound (show |(2:ℝ)| ≤ 2 by norm_num) h₁) hf₁))
      (abs_mul_bound h₀ hf₂))
    have b₃ := (abs_sum_four _ _ _ _).trans (add_le_add
      (add_le_add (add_le_add (abs_mul_bound h₃ hinc)
        (abs_mul_bound (abs_mul_bound (show |(3:ℝ)| ≤ 3 by norm_num) h₂) hf₁))
        (abs_mul_bound (abs_mul_bound (show |(3:ℝ)| ≤ 3 by norm_num) h₁) hf₂))
      (abs_mul_bound h₀ hf₃))
    dsimp [C]
    linarith only [b₁, b₂, b₃]

end CNSAV.Rough
