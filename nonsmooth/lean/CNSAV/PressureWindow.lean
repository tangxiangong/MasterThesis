import CNSAV.Pressure

/-! Pressure primitives over arbitrary consecutive intervals. No
regularity of the individual velocity difference quotients is used. -/
namespace CNSAV.PressurePair
open scoped RealInnerProductSpace BigOperators

variable {X E P Q : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    {C : ℝ} (D : PressurePair X P Q C)

/-- Cauchy–Schwarz with a positive, possibly nonuniform quadrature. -/
theorem weighted_product (s : Finset ℕ) (k a b : ℕ → ℝ) (hk : ∀ i ∈ s, 0 ≤ k i)
    {A B : ℝ} (ha : ∑ i ∈ s,k i*(a i)^2 ≤ A^2) (hb : ∑ i ∈ s,k i*(b i)^2 ≤ B^2)
    (hA : 0 ≤ A) (hB : 0 ≤ B) : ∑ i ∈ s,k i*(a i*b i) ≤ A*B := by
  have sq (f : ℕ → ℝ) : ∑ i ∈ s,(Real.sqrt (k i)*f i)^2 = ∑ i ∈ s,k i*(f i)^2 := by
    exact Finset.sum_congr rfl fun i hi => by rw [mul_pow,Real.sq_sqrt (hk i hi)]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun i => Real.sqrt (k i)*a i) (fun i => Real.sqrt (k i)*b i)
  have cross : (∑ i ∈ s,Real.sqrt (k i)*a i*(Real.sqrt (k i)*b i)) =
      ∑ i ∈ s,k i*(a i*b i) := Finset.sum_congr rfl fun i hi => by
    rw [mul_mul_mul_comm,Real.mul_self_sqrt (hk i hi)]
  rw [cross,sq,sq] at cs
  have bd := cs.trans (mul_le_mul ha hb
    (Finset.sum_nonneg (fun i hi => mul_nonneg (hk i hi) (sq_nonneg _))) (sq_nonneg _))
  rw [← mul_pow] at bd
  exact le_of_sq_le_sq bd (mul_nonneg hA hB)

/-- The accumulated full-space defect is bounded by the endpoint error
increment plus the sum of the spatial and nonlinear defects. -/
theorem window (inc : X →ₗ[ℝ] E) (e du dU : ℕ → E) (k : ℕ → ℝ)
    (p : ℕ → P) (ph : ℕ → Q) (L Lh F : ℕ → X → ℝ) (R : ℕ → ℝ)
    {a b : ℕ} (hab : a ≤ b) (hk : ∀ i ∈ Finset.Ico a b, 0 ≤ k i)
    (eq : ∀ i ∈ Finset.Ico a b, D.Momentum inc (du i) (dU i) (L i) (Lh i) (F i) (p i) (ph i))
    (rate : ∀ i ∈ Finset.Ico a b, k i • (du i-dU i) = e (i+1)-e i)
    (mass : ∀ v, ‖inc v‖ ≤ C*‖v‖)
    (pos : ∀ i ∈ Finset.Ico a b, 0 ≤ R i)
    (defect : ∀ i ∈ Finset.Ico a b, ∀ v, |L i v-Lh i v| ≤ R i*‖v‖)
    (q : Q) :
    let s := Finset.Ico a b
    ‖(∑ i ∈ s,k i • p i)-D.embed (∑ i ∈ s,k i • ph i)‖ ≤
      (1+C^2)*‖(∑ i ∈ s,k i • p i)-D.embed q‖+
        C*(C*‖e b-e a‖+∑ i ∈ s,k i*R i) := by
  intro s
  have hc := zero_le_one.trans D.one_le
  have rp : 0 ≤ ∑ i ∈ s,k i*R i := Finset.sum_nonneg fun i hi => mul_nonneg (hk i hi) (pos i hi)
  apply D.estimate q (by positivity)
  intro v
  have point i (hi : i ∈ s) :
      D.test v (k i • p i)-D.test v (D.embed (k i • ph i)) =
        (⟪e (i+1),inc v⟫-⟪e i,inc v⟫)+k i*(L i v-Lh i v) := by
    rw [map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,← mul_sub,← map_sub,
      (eq i hi).difference,mul_add,← real_inner_smul_left,rate i hi,inner_sub_left]
  have sum := Finset.sum_congr rfl point
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← map_sum,← map_sum,← map_sum] at sum
  unfold s at sum
  rw [Finset.sum_Ico_sub (fun j => ⟪e j,inc v⟫) hab,← inner_sub_left] at sum
  rw [map_sub,sum]
  apply (abs_add_le _ _).trans
  rw [add_mul,Finset.sum_mul]
  refine add_le_add ((abs_real_inner_le_norm _ _).trans ?_) ?_
  · exact (mul_le_mul_of_nonneg_left (mass v) (norm_nonneg _)).trans_eq (by ring)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [abs_mul,abs_of_nonneg (hk i hi),mul_assoc]
    exact mul_le_mul_of_nonneg_left (defect i hi v) (hk i hi)

/-- Time-window rate with an integrated pressure approximant, a bound
on the endpoint difference and the square-summed remaining defect.
For B = O(h + τ²), the entire window costs at most O(B) on a fixed horizon. -/
theorem window_rate (inc : X →ₗ[ℝ] E) (e du dU : ℕ → E) (k : ℕ → ℝ)
    (p : ℕ → P) (ph : ℕ → Q) (L Lh F : ℕ → X → ℝ) (R : ℕ → ℝ)
    {a b : ℕ} (hab : a ≤ b) (hk : ∀ i ∈ Finset.Ico a b, 0 ≤ k i)
    (eq : ∀ i ∈ Finset.Ico a b, D.Momentum inc (du i) (dU i) (L i) (Lh i) (F i) (p i) (ph i))
    (rate : ∀ i ∈ Finset.Ico a b, k i • (du i-dU i) = e (i+1)-e i)
    (mass : ∀ v, ‖inc v‖ ≤ C*‖v‖) (pos : ∀ i ∈ Finset.Ico a b, 0 ≤ R i)
    (defect : ∀ i ∈ Finset.Ico a b, ∀ v, |L i v-Lh i v| ≤ R i*‖v‖)
    (q : ℕ → Q) {B Z : ℝ} (hB : 0 ≤ B) (endpoints : ‖e b-e a‖ ≤ Z)
    (budget : ∑ i ∈ Finset.Ico a b,k i*(R i+‖p i-D.embed (q i)‖)^2 ≤ B^2) :
    let s := Finset.Ico a b
    ‖(∑ i ∈ s,k i • p i)-D.embed (∑ i ∈ s,k i • ph i)‖ ≤
      C^2*Z + (1+C^2)*Real.sqrt (∑ i ∈ s,k i)*B := by
  intro s
  have hc := zero_le_one.trans D.one_le
  have upper := D.window inc e du dU k p ph L Lh F R hab hk eq rate mass pos defect
    (∑ i ∈ s,k i • q i)
  have approx : ‖(∑ i ∈ s,k i • p i)-D.embed (∑ i ∈ s,k i • q i)‖ ≤
      ∑ i ∈ s,k i*‖p i-D.embed (q i)‖ := by
    rw [map_sum,← Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    exact Finset.sum_le_sum fun i hi => by
      rw [map_smul,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hk i hi)]
  have cs := weighted_product s k (fun _ => 1) (fun i => R i+‖p i-D.embed (q i)‖)
    hk (A := Real.sqrt (∑ i ∈ s,k i)) (by
      simp only [one_pow,mul_one]
      exact (Real.sq_sqrt (Finset.sum_nonneg hk)).ge) budget
    (Real.sqrt_nonneg _) hB
  simp only [one_mul,mul_add,Finset.sum_add_distrib] at cs
  have nonneg := Finset.sum_nonneg (s := s) (f := fun i => k i*R i)
    (fun i hi => mul_nonneg (hk i hi) (pos i hi))
  apply upper.trans
  have le : C ≤ 1+C^2 := by nlinarith [sq_nonneg (C-1)]
  linarith only [mul_le_mul_of_nonneg_left endpoints (sq_nonneg C),
    mul_le_mul_of_nonneg_left approx (by positivity : 0 ≤ 1+C^2),
    mul_le_mul_of_nonneg_left cs (by positivity : 0 ≤ 1+C^2),mul_le_mul_of_nonneg_right le nonneg]

end CNSAV.PressurePair
