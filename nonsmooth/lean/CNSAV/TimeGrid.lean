import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace CNSAV
/-- Index j counts from the second node (j=0). -/
noncomputable def gridPower (κ : ℝ) (j : ℕ) : ℝ := (1+(j:ℝ)/κ)^κ

noncomputable def gridDelta (T κ : ℝ) (lastIndex : ℕ) := T/(1+gridPower κ lastIndex)

noncomputable def gridNode (T κ : ℝ) (lastIndex : ℕ) : ℕ → ℝ
  | 0 => 0
  | 1 => gridDelta T κ lastIndex
  | j+2 => gridDelta T κ lastIndex*(1+gridPower κ j)

theorem grid_positive {T κ : ℝ} (hT : 0 < T) (hk : 0 < κ) (j : ℕ) :
    0 < gridDelta T κ j := by unfold gridDelta gridPower; positivity

theorem grid_start (T κ : ℝ) (j : ℕ) :
    gridNode T κ j 2-gridNode T κ j 1 = gridNode T κ j 1-gridNode T κ j 0 := by
  simp [gridNode,gridPower]; ring

theorem grid_end {T κ : ℝ} (hk : 0 < κ) (j : ℕ) : gridNode T κ j (j+2) = T := by
  simp only [gridNode,gridDelta,gridPower]
  field_simp [show (1+(1+(j:ℝ)/κ)^κ) ≠ 0 by positivity]

theorem grid_strict {T κ : ℝ} (hT : 0 < T) (hk : 0 < κ) (lastIndex n : ℕ) :
    gridNode T κ lastIndex n < gridNode T κ lastIndex (n+1) := by
  have pos := grid_positive hT hk lastIndex
  cases n with
  | zero => exact pos
  | succ n =>
    cases n with
    | zero => simp [gridNode,gridPower]; linarith
    | succ j =>
      simp only [gridNode,gridPower]
      apply mul_lt_mul_of_pos_left _ pos
      apply add_lt_add_left
      apply Real.rpow_lt_rpow (by positivity) _ hk
      apply add_lt_add_left
      apply div_lt_div_of_pos_right _ hk
      exact_mod_cast Nat.lt_succ_self j

theorem startup_step_ratio {κ : ℝ} (hk : 1 < κ) :
    1 < (1+1/κ)^κ-1 ∧ (1+1/κ)^κ-1 < Real.exp 1-1 := by
  have hκ : 0 < κ := zero_lt_one.trans hk
  have hs : 0 < 1/κ := by positivity
  have bern := one_add_mul_self_lt_rpow_one_add (by linarith : -1 ≤ 1/κ) hs.ne' hk
  have hk1 : (1/κ)*κ=1 := by field_simp
  have hk2 : κ*(1/κ)=1 := by field_simp
  have hlog := Real.log_lt_sub_one_of_pos (by positivity : 0 < 1+1/κ)
    (by linarith : 1+1/κ ≠ 1)
  constructor
  · linarith
  · rw [Real.rpow_def_of_pos (by positivity : 0 < 1+1/κ)]
    apply sub_lt_sub_right
    apply Real.exp_lt_exp.mpr
    nlinarith [mul_lt_mul_of_pos_right hlog hκ]

/-- On every regular interval the unscaled step is ξ^(κ-1). -/
theorem grid_increment {κ a : ℝ} (hk : 1 < κ) :
    ∃ ξ ∈ Set.Ioo a (a+1/κ), (a+1/κ)^κ-a^κ=ξ^(κ-1) := by
  have hp : 0 < κ := zero_lt_one.trans hk
  have hs : 0 < 1/κ := by positivity
  obtain ⟨ξ,hξ,eq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t^κ) (fun t => κ*t^(κ-1))
    (show a < a+1/κ by linarith)
    ((Real.continuous_rpow_const (by positivity : 0 ≤ κ)).continuousOn)
    (fun t _ => Real.hasDerivAt_rpow_const (Or.inr hk.le))
  refine ⟨ξ,hξ,?_⟩
  rw [add_sub_cancel_left] at eq
  have h := (eq_div_iff hs.ne').mp eq
  rw [mul_right_comm,show κ*(1/κ)=1 by field_simp,one_mul] at h
  exact h.symm

/-- Compare successive increments by integrating the shifted derivative.
The local shift is 1/κ, giving the strict e bound independently of N. -/
theorem next_increment_ratio {κ a : ℝ} (hk : 1 < κ) (ha : 1 ≤ a) :
    let s := 1/κ
    (a+s)^κ-a^κ ≤ (a+s+s)^κ-(a+s)^κ ∧
    (a+s+s)^κ-(a+s)^κ < Real.exp 1*((a+s)^κ-a^κ) := by
  let s := 1/κ
  let d := fun x : ℝ => κ*x^(κ-1)
  have hκ : 0 < κ := zero_lt_one.trans hk
  have hs : 0 < s := by dsimp [s]; positivity
  have inc (x : ℝ) : (∫ t in x..(x+s),d t)=(x+s)^κ-x^κ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => Real.hasDerivAt_rpow_const (Or.inr hk.le))
      (((continuous_const (y := κ)).mul (Real.continuous_rpow_const (by linarith : 0 ≤ κ-1))).intervalIntegrable _ _)
  have cd : Continuous d := continuous_const.mul (Real.continuous_rpow_const (by linarith))
  have shifted := intervalIntegral.integral_comp_add_right (a := a) (b := a+s) d s
  rw [inc (a+s)] at shifted
  have lo : a ≤ a+s := by linarith
  have shiftc : Continuous (fun x => d (x+s)) := cd.comp (continuous_id.add continuous_const)
  have lower : (∫ x in a..a+s,d x) ≤ ∫ x in a..a+s,d (x+s) := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) lo
    (cd.intervalIntegrable _ _) (shiftc.intervalIntegrable _ _)
    (fun x hx => by
      change κ*x^(κ-1) ≤ κ*(x+s)^(κ-1)
      apply mul_le_mul_of_nonneg_left _ hκ.le
      exact Real.rpow_le_rpow (by linarith [hx.1]) (by linarith) (by linarith))
  have upper := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) lo
    (shiftc.intervalIntegrable _ _)
    (((continuous_const (y := (1+s)^(κ-1))).mul cd).intervalIntegrable _ _) (fun x hx => by
      change κ*(x+s)^(κ-1) ≤ (1+s)^(κ-1)*(κ*x^(κ-1))
      have h := Real.rpow_le_rpow (by linarith [hx.1] : 0 ≤ x+s)
        (show x+s ≤ (1+s)*x by nlinarith [mul_nonneg hs.le (show 0 ≤ x-1 by linarith [hx.1])])
        (by linarith : 0 ≤ κ-1)
      rw [Real.mul_rpow (by linarith) (by linarith [hx.1])] at h
      nlinarith [mul_le_mul_of_nonneg_left h hκ.le])
  change (∫ x in a..(a+s),d x) ≤ ∫ x in a..(a+s),d (x+s) at lower
  change (∫ x in a..(a+s),d (x+s)) ≤ ∫ x in a..(a+s),(1+s)^(κ-1)*d x at upper
  rw [inc a,shifted] at lower
  rw [shifted,intervalIntegral.integral_const_mul,inc a] at upper
  have strict : (1+s)^(κ-1) < Real.exp 1 := by
    have h := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1+s) (by linarith : κ-1 ≤ κ)
    exact h.trans_lt (by have := (startup_step_ratio hk).2; dsimp [s]; linarith)
  have pos : 0 < (a+s)^κ-a^κ := sub_pos.mpr (Real.rpow_lt_rpow (by linarith) (by linarith) hκ)
  exact ⟨lower,upper.trans_lt (mul_lt_mul_of_pos_right strict pos)⟩

/-- Uniform local grading for the explicit grid in dimensionless
variables. Multiplying by δ recovers k_n and the weight at its left node.
The constants 1/2 and exp(1) do not depend on the node index or N. -/
theorem local_grid_grading {κ a : ℝ} (hk : 1 < κ) (ha : 1 ≤ a) :
    let α := 1-1/κ
    (1+a^κ)^α/2 ≤ (a+1/κ)^κ-a^κ ∧
    (a+1/κ)^κ-a^κ ≤ Real.exp 1*(1+a^κ)^α := by
  let α := 1-1/κ
  have hκ := zero_lt_one.trans hk
  have hα : 0 ≤ α := by dsimp [α]; have := (one_div_le_one_div_of_le zero_lt_one hk.le); linarith
  have αle : α ≤ 1 := by dsimp [α]; linarith [one_div_pos.mpr hκ]
  have ka : (a^κ)^α=a^(κ-1) := by
    rw [← Real.rpow_mul (zero_le_one.trans ha)]
    congr 1; dsimp [α]; field_simp
  obtain ⟨ξ,hξ,eq⟩ := grid_increment (a := a) hk
  have aa := Real.one_le_rpow ha hκ.le
  have left : (1+a^κ)^α ≤ 2*a^(κ-1) := by
    have q := Real.rpow_le_rpow (by positivity : 0 ≤ 1+a^κ)
      (by linarith : 1+a^κ ≤ 2*a^κ) hα
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (zero_le_one.trans ha) _),ka] at q
    have small : (2:ℝ)^α ≤ 2 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) αle
    exact q.trans (mul_le_mul_of_nonneg_right small (Real.rpow_nonneg (zero_le_one.trans ha) _))
  have lower := Real.rpow_le_rpow (zero_le_one.trans ha) hξ.1.le (sub_nonneg.mpr hk.le)
  have s0 := one_div_pos.mpr hκ
  have right : ξ^(κ-1) ≤ Real.exp 1*(a^κ)^α := by
    have upper := Real.rpow_le_rpow (by linarith [hξ.1] : 0 ≤ ξ)
      (show ξ ≤ (1+1/κ)*a by nlinarith [hξ.2,mul_nonneg s0.le (sub_nonneg.mpr ha)])
      (sub_nonneg.mpr hk.le)
    rw [Real.mul_rpow (by positivity) (zero_le_one.trans ha)] at upper
    have c := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1+1/κ)
      (by linarith : κ-1 ≤ κ)
    have ce : (1+1/κ)^κ ≤ Real.exp 1 := by linarith [(startup_step_ratio hk).2]
    rw [ka]
    exact upper.trans (mul_le_mul_of_nonneg_right (c.trans ce)
      (Real.rpow_nonneg (zero_le_one.trans ha) _))
  change _ ≤ _ ∧ _ ≤ Real.exp 1*(1+a^κ)^α
  rw [eq]
  exact ⟨by linarith, right.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Real.rpow_nonneg (zero_le_one.trans ha) _) (by linarith) hα)
    (Real.exp_pos _).le)⟩

end CNSAV
