import CNSAV.PressureDefect
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Uniform pressure primitives, including times strictly inside a step. -/
namespace CNSAV.PressurePair
open MeasureTheory Set intervalIntegral

/-- Weighted derivative control in the energy dual implies a pointwise
bound on the regular part of the forcing derivative. The integrated
derivative identity can be supplied on any compact positive-time interval. -/
theorem weighted_derivative_trace {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {t T B : ℝ} (ht : 0 < t) (h : t ≤ T) (a aT : X) (d : ℝ → X)
    (fundamental : aT-a=∫ s in t..T,d s)
    (integrable : IntervalIntegrable d volume t T)
    (weighted : IntervalIntegrable (fun s => s^4*‖d s‖^2) volume t T)
    (bound : (∫ s in t..T,s^4*‖d s‖^2) ≤ B) :
    t^(3/2:ℝ)*‖a‖ ≤ T^(3/2:ℝ)*‖aT‖+(1/3+B)/2 := by
  have hT := ht.trans_le h
  have outside : (0:ℝ) ∉ uIcc t T := by
    rw [uIcc_of_le h]
    exact fun hh => ht.not_ge hh.1
  have pw : IntervalIntegrable (fun s : ℝ => s^(-4:ℝ)) volume t T :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr outside)
  have cmp := intervalIntegral.integral_mono_on h
    (integrable.norm.const_mul (2*t^(3/2:ℝ))) ((pw.const_mul (t^3)).add weighted) (by
      intro s hs
      have sp := ht.trans_le hs.1
      have w : (t^(3/2:ℝ))^2 = t^3 := by
        rw [← Real.rpow_natCast,← Real.rpow_mul ht.le]
        norm_num
      have sq := sq_nonneg (t^(3/2:ℝ)-s^4*‖d s‖)
      rw [Real.rpow_neg sp.le,show (4:ℝ)=((4:ℕ):ℝ) by norm_num,Real.rpow_natCast]
      field_simp
      nlinarith only [sq,w])
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    (pw.const_mul (t^3)) weighted,intervalIntegral.integral_const_mul,
    integral_rpow (Or.inr ⟨by norm_num,outside⟩)] at cmp
  have term : t^3*((T^((-4:ℝ)+1)-t^((-4:ℝ)+1))/((-4:ℝ)+1)) ≤ 1/3 := by
    rw [show (-4:ℝ)+1 = -((3:ℕ):ℝ) by norm_num,Real.rpow_neg hT.le,Real.rpow_neg ht.le,
      Real.rpow_natCast,Real.rpow_natCast]
    norm_num
    field_simp
    nlinarith only [pow_pos ht 3]
  have tri : ‖a‖ ≤ ‖aT‖+(∫ s in t..T,‖d s‖) := by
    have ab := norm_sub_le aT (aT-a)
    rw [sub_sub_cancel,fundamental] at ab
    exact ab.trans (add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm h))
  have grow := Real.rpow_le_rpow ht.le h (by norm_num : (0:ℝ) ≤ 3/2)
  linarith only [cmp,term,bound,mul_le_mul_of_nonneg_right grow (norm_nonneg aT),
    mul_le_mul_of_nonneg_left tri (Real.rpow_nonneg ht.le (3/2))]

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Interpolate two endpoint primitive errors. Only an integral
oscillation relative to one constant c is paid inside the step. -/
theorem primitive_inside (p : ℝ → P) (ph c J : P) {a t b B L : ℝ}
    (hab : a < b) (ht : t ∈ Icc a b)
    (left : ‖J‖ ≤ B) (right : ‖J+(∫ s in a..b,p s)-(b-a) • ph‖ ≤ B)
    (osc : ∀ r ∈ Icc a b, ‖(∫ s in a..r,p s)-(r-a) • c‖ ≤ L) :
    ‖J+(∫ s in a..t,p s)-(t-a) • ph‖ ≤ B+2*L := by
  let θ := (t-a)/(b-a)
  let K := J+(∫ s in a..b,p s)-(b-a) • ph
  let F := fun r => (∫ s in a..r,p s)-(r-a) • c
  have hp := sub_pos.mpr hab
  have nn : 0 ≤ θ := div_nonneg (sub_nonneg.mpr ht.1) hp.le
  have ub : θ ≤ 1 := (div_le_one hp).mpr (sub_le_sub ht.2 le_rfl)
  have mult : θ*(b-a)=t-a := div_mul_cancel₀ _ hp.ne'
  have id : J+(∫ s in a..t,p s)-(t-a) • ph =
      ((1-θ) • J+θ • K)+(F t-θ • F b) := by
    dsimp only [K,F]
    rw [smul_sub,smul_add,smul_sub θ _ ((b-a) • c),smul_smul,smul_smul,mult]
    module
  have small : ‖F t-θ • F b‖ ≤ 2*L := by
    apply (norm_sub_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg nn]
    have f : ‖F t‖ ≤ L := osc t ht
    have g : ‖F b‖ ≤ L := osc b ⟨hab.le,le_rfl⟩
    nlinarith only [f,g,mul_le_mul_of_nonneg_right ub (norm_nonneg (F b))]
  have linear : ‖(1-θ) • J+θ • K‖ ≤ B := by
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg nn,
      abs_of_nonneg (sub_nonneg.mpr ub)]
    change ‖K‖ ≤ B at right
    nlinarith only [mul_le_mul_of_nonneg_left right nn,
      mul_le_mul_of_nonneg_left left (sub_nonneg.mpr ub)]
  rw [id]
  exact (norm_add_le _ _).trans (add_le_add linear small)

variable [CompleteSpace P]

/-- On a positive-time interval use the actual pressure at its left
endpoint as c. Lipschitz regularity is needed only on that interval. -/
theorem primitive_regular (p : ℝ → P) (ph J : P) {a t b B L : ℝ}
    (hab : a < b) (ht : t ∈ Icc a b) (hl : 0 ≤ L)
    (ip : IntervalIntegrable p volume a b)
    (left : ‖J‖ ≤ B) (right : ‖J+(∫ s in a..b,p s)-(b-a) • ph‖ ≤ B)
    (lip : ∀ r ∈ Icc a b, ‖p r-p a‖ ≤ L*(r-a)) :
    ‖J+(∫ s in a..t,p s)-(t-a) • ph‖ ≤ B+2*(L*(b-a)^2) := by
  apply primitive_inside p ph (p a) J hab ht left right
  intro r hr
  have sub : IntervalIntegrable p volume a r := ip.mono_set (by
    rw [uIcc_of_le hr.1,uIcc_of_le hab.le]
    exact Icc_subset_Icc le_rfl hr.2)
  have bnd : ∀ s ∈ uIoc a r, ‖p s-p a‖ ≤ L*(b-a) := by
    rw [uIoc_of_le hr.1]
    intro s hs
    exact (lip s ⟨hs.1.le,hs.2.trans hr.2⟩).trans (mul_le_mul_of_nonneg_left
      (sub_le_sub (hs.2.trans hr.2) le_rfl) hl)
  have est := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun s => p s-p a) bnd
  rw [intervalIntegral.integral_sub sub intervalIntegrable_const,
    intervalIntegral.integral_const,abs_of_nonneg (sub_nonneg.mpr hr.1)] at est
  apply est.trans
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (sub_le_sub hr.2 le_rfl) (mul_nonneg hl (sub_nonneg.mpr hab.le))

omit [CompleteSpace P] in
/-- On a startup interval all that is needed is an L² bound on the
pressure, expressed by its Cauchy–Schwarz estimate on partial intervals. -/
theorem primitive_start (p : ℝ → P) (ph J : P) {a t b B M K τ : ℝ}
    (hab : a < b) (ht : t ∈ Icc a b) (hm : 0 ≤ M) (hk : 0 ≤ K)
    (small : b-a ≤ (K*τ^2)^2)
    (left : ‖J‖ ≤ B) (right : ‖J+(∫ s in a..b,p s)-(b-a) • ph‖ ≤ B)
    (cs : ∀ r ∈ Icc a b, ‖∫ s in a..r,p s‖ ≤ M*Real.sqrt (r-a)) :
    ‖J+(∫ s in a..t,p s)-(t-a) • ph‖ ≤ B+2*(M*(K*τ^2)) := by
  apply primitive_inside p ph 0 J hab ht left right
  intro r hr
  rw [smul_zero,sub_zero]
  apply (cs r hr).trans
  apply mul_le_mul_of_nonneg_left _ hm
  exact (Real.sqrt_le_sqrt ((sub_le_sub hr.2 le_rfl).trans small)).trans_eq
    (Real.sqrt_sq (by positivity))

/-- On regular cells grading with α ≥ 3/4 offsets the t^(-3/2)
pressure derivative. G includes the scaling by the fixed horizon. -/
theorem primitive_graded (p : ℝ → P) (ph J : P) {a t b B α M G τ : ℝ}
    (ha : 0 < a) (hab : a < b) (ht : t ∈ Icc a b) (hm : 0 ≤ M)
    (hg : 0 ≤ G) (htau : 0 ≤ τ) (alpha : 3/4 ≤ α)
    (grid : b-a ≤ G*τ*(min 1 a)^α) (ip : IntervalIntegrable p volume a b)
    (left : ‖J‖ ≤ B) (right : ‖J+(∫ s in a..b,p s)-(b-a) • ph‖ ≤ B)
    (lip : ∀ r ∈ Icc a b, ‖p r-p a‖ ≤ M/(a^(3/2:ℝ))*(r-a)) :
    ‖J+(∫ s in a..t,p s)-(t-a) • ph‖ ≤ B+2*(M*G^2*τ^2) := by
  apply (primitive_regular p ph J hab ht (by positivity : 0 ≤ M/(a^(3/2:ℝ))) ip left right lip).trans
  have cmp : (min 1 a)^α ≤ a^(3/4:ℝ) :=
    (Real.rpow_le_rpow_of_exponent_ge (lt_min zero_lt_one ha) (min_le_left _ _) alpha).trans
      (Real.rpow_le_rpow (le_min zero_le_one ha.le) (min_le_right _ _) (by norm_num))
  have step := grid.trans (mul_le_mul_of_nonneg_left cmp (mul_nonneg hg htau))
  have sq := pow_le_pow_left₀ (sub_nonneg.mpr hab.le) step 2
  have pw : (a^(3/4:ℝ))^2 = a^(3/2:ℝ) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul ha.le]
    norm_num
  rw [mul_pow,mul_pow,pw] at sq
  have bd : M/a^(3/2:ℝ)*(b-a)^2 ≤ M*G^2*τ^2 := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_left sq hm]
  linarith only [bd]

end CNSAV.PressurePair
