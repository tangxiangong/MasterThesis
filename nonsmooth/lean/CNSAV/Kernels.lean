import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace CNSAV
open MeasureTheory intervalIntegral
/-- Scalar Peano kernel against an arbitrary quadratic. For a vector
trajectory one may apply this identity to each continuous linear functional.
The differentiability assumptions apply to the exact smooth trajectory. -/
theorem quadratic_kernel (f d dd : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (d x) x)
    (hd : ∀ x, HasDerivAt d (dd x) x) (hdd : Continuous dd)
    (a b A B C : ℝ) :
    (∫ x in a..b, (A*x^2+B*x+C)*dd x) =
      (A*b^2+B*b+C)*d b-(A*a^2+B*a+C)*d a
      -(2*A*b+B)*f b+(2*A*a+B)*f a+2*A*(∫ x in a..b, f x) := by
  have c₀ : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hf x).continuousAt)
  have c₁ : Continuous d := continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)
  have cp : Continuous (fun x : ℝ => A*x^2+B*x+C) := by fun_prop
  have cq : Continuous (fun x : ℝ => 2*A*x+B) := by fun_prop
  have hp (x : ℝ) : HasDerivAt (fun y : ℝ => A*y^2+B*y+C) (2*A*x+B) x := by
    convert ((((hasDerivAt_id x).pow 2).const_mul A).add
      ((hasDerivAt_id x).const_mul B)).add_const C using 1; simp; ring
  have hq (x : ℝ) : HasDerivAt (fun y : ℝ => 2*A*y+B) (2*A) x := by
    simpa using ((hasDerivAt_id x).const_mul (2*A)).add_const B
  rw [integral_mul_deriv_eq_deriv_mul_of_hasDerivAt cp.continuousOn c₁.continuousOn
       (fun x _ => hp x) (fun x _ => hd x) (cq.intervalIntegrable a b)
       (hdd.intervalIntegrable a b),
      integral_mul_deriv_eq_deriv_mul_of_hasDerivAt cq.continuousOn c₀.continuousOn
       (fun x _ => hq x) (fun x _ => hf x) (continuous_const.intervalIntegrable a b)
       (c₁.intervalIntegrable a b),intervalIntegral.integral_const_mul]
  ring

section
variable (f d dd : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (d x) x)
    (hd : ∀ x, HasDerivAt d (dd x) x) (hdd : Continuous dd)
include hf hd hdd

theorem trapezoid_kernel (a b : ℝ) :
    (∫ x in a..b, (x-a)*(b-x)*dd x) =
      (b-a)*(f b+f a)-2*(∫ x in a..b, f x) := by
  convert quadratic_kernel f d dd hf hd hdd a b (-1) (a+b) (-a*b) using 1
  · congr 1; ext x; ring
  · ring

theorem midpoint_kernel (a b : ℝ) :
    let m := (a+b)/2
    (∫ x in a..m, (x-a)^2*dd x)+(∫ x in m..b, (b-x)^2*dd x) =
      2*((∫ x in a..b, f x)-(b-a)*f m) := by
  let m := (a+b)/2
  change (∫ x in a..m, _)+(∫ x in m..b, _) = _
  have h₁ := quadratic_kernel f d dd hf hd hdd a m 1 (-2*a) (a^2)
  have h₂ := quadratic_kernel f d dd hf hd hdd m b 1 (-2*b) (b^2)
  have h₃ := integral_add_adjacent_intervals (μ := volume)
    ((continuous_iff_continuousAt.mpr (fun x => (hf x).continuousAt)).intervalIntegrable a m)
    ((continuous_iff_continuousAt.mpr (fun x => (hf x).continuousAt)).intervalIntegrable m b)
  simp_rw [show ∀ x : ℝ, (x-a)^2 = 1*x^2+ -2*a*x+a^2 by intro x; ring,
    show ∀ x : ℝ, (b-x)^2 = 1*x^2+ -2*b*x+b^2 by intro x; ring]
  rw [h₁,h₂,← h₃]
  dsimp [m]
  ring

theorem extrapolation_kernel (c a k : ℝ) (hca : c < a) :
    let m := a+k/2
    (1+k/(2*(a-c)))*f a-k/(2*(a-c))*f c-f m =
      -(k/(2*(a-c)))*(∫ x in c..a, (x-c)*dd x) -
      (∫ x in a..m, (m-x)*dd x) := by
  let m := a+k/2
  have h₁ := quadratic_kernel f d dd hf hd hdd c a 0 1 (-c)
  have h₂ := quadratic_kernel f d dd hf hd hdd a m 0 (-1) m
  simp only [zero_mul,one_mul,zero_add,neg_one_mul,← sub_eq_add_neg] at h₁ h₂
  simp only [zero_sub] at h₂
  change _ = _ * (∫ x in c..a, _) - (∫ x in a..m, _)
  rw [h₁,show (∫ x in a..m, (m-x)*dd x) = ∫ x in a..m, (-x+m)*dd x by
    congr 1; ext x; ring,h₂]
  dsimp [m]
  field_simp [ne_of_gt (sub_pos.mpr hca)]
  ring
/-- A local trapezoidal defect bound uses only dd on the current interval;
the constant B may depend on the left endpoint. -/
theorem trapezoid_bound {a b B : ℝ} (hab : a < b)
    (bound : ∀ x ∈ Set.Icc a b, |dd x| ≤ B) :
    |(f b+f a)/2 - (∫ x in a..b, f x)/(b-a)| ≤ (b-a)^2*B/2 := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (bound a (Set.left_mem_Icc.mpr hab.le))
  have kpos := sub_pos.mpr hab
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (C := (b-a)^2*B) (f := fun x => (x-a)*(b-x)*dd x) (fun x hx => by
      rw [Set.uIoc_of_le hab.le] at hx
      rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hx.1.le),
        abs_of_nonneg (sub_nonneg.mpr hx.2)]
      have hh₁ : (x-a)*(b-x) ≤ (b-a)^2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hx.1.le) (sub_nonneg.mpr hx.2),
          sq_nonneg (b-x),sq_nonneg (x-a)]
      exact mul_le_mul hh₁ (bound x ⟨hx.1.le,hx.2⟩) (abs_nonneg _) (sq_nonneg _))
  rw [trapezoid_kernel f d dd hf hd hdd, Real.norm_eq_abs,abs_of_pos kpos] at hh
  have hs : (f b+f a)/2-(∫ x in a..b, f x)/(b-a) =
      ((b-a)*(f b+f a)-2*(∫ x in a..b, f x))/(2*(b-a)) := by
    field_simp
  rw [hs,abs_div,abs_of_pos (mul_pos (by norm_num) kpos)]
  apply (div_le_iff₀ (by positivity)).mpr
  linarith

end

/-- Transfer the tested Peano estimate to a Banach-space norm; the
interval constant B only bounds f'' on [a,b]. In the application the
norm is H¹ or the discrete dual norm, depending on the residual. -/
theorem banach_trapezoid {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (f d dd : ℝ → V) (hf : ∀ x, HasDerivAt f (d x) x)
    (hd : ∀ x, HasDerivAt d (dd x) x) (hdd : Continuous dd)
    {a b B : ℝ} (hab : a < b) (bound : ∀ x ∈ Set.Icc a b, ‖dd x‖ ≤ B) :
    ‖(1/2:ℝ) • (f b+f a) - (1/(b-a)) • (∫ x in a..b, f x)‖ ≤ (b-a)^2*B/2 := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (bound a (Set.left_mem_Icc.mpr hab.le))
  have cf := continuous_iff_continuousAt.mpr (fun x => (hf x).continuousAt)
  apply NormedSpace.norm_le_dual_bound ℝ _ (by positivity)
  intro g
  have hg := trapezoid_bound (g ∘ f) (g ∘ d) (g ∘ dd)
    (fun x => g.hasFDerivAt.comp_hasDerivAt x (hf x))
    (fun x => g.hasFDerivAt.comp_hasDerivAt x (hd x)) (g.continuous.comp hdd) hab
    (fun x hx => (g.le_opNorm (dd x)).trans
      (mul_le_mul_of_nonneg_left (bound x hx) (norm_nonneg g)))
  simp only [Function.comp_apply] at hg
  rw [g.intervalIntegral_comp_comm (cf.intervalIntegrable a b)] at hg
  simp only [map_sub,map_add,map_smul,smul_eq_mul,Real.norm_eq_abs]
  convert hg using 1 <;> ring_nf

end CNSAV
