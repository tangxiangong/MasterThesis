import CNSAV.PressureWindow

/-! From kernel tests to full pressure tests via the Dirichlet Stokes
solution, a Fortin test and a Neumann decomposition. The trace appears
linearly before squaring, so that no inverse estimate on a pressure or
a space-time coupling condition is needed. -/
namespace CNSAV.PressurePair
open scoped RealInnerProductSpace BigOperators

variable {X E P Q : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    {C : ℝ} (D : PressurePair X P Q C)

/-- Analytic inputs for a single velocity rate difference d. The Stokes
solution has gradient norm z and normal derivative trace norm tr. The
gradient-pairing cost ε vanishes for an exactly solenoidal kernel. -/
structure StokesTest (D : PressurePair X P Q C) (inc : X →ₗ[ℝ] E) (d : E)
    (h ε M : ℝ) where
  /-- Gradient norm of the continuous Stokes solution. -/
  z : ℝ
  /-- Boundary norm of its normal derivative. -/
  tr : ℝ
  /-- Fortin test of the continuous Stokes velocity. -/
  w : X
  /-- The energy norm is nonnegative. -/
  zp : 0 ≤ z
  /-- The trace norm is nonnegative. -/
  tp : 0 ≤ tr
  /-- The Fortin test lies in the discrete kernel. -/
  kernel : ∀ q, D.test w (D.embed q)=0
  /-- Stability of the Fortin map on solenoidal velocities. -/
  stable : ‖w‖ ≤ C*z
  /-- Energy identity with the first-order Fortin mass defect. -/
  energy : z^2 ≤ |⟪d,inc w⟫|+C*h*M*z
  /-- Multiplicative trace estimate and elliptic regularity. -/
  trace : tr^2 ≤ C*z*M
  /-- Integration by parts against the solenoidal Neumann remainder,
  plus the error from testing the gradient against the discrete rate. -/
  split : ∀ v, |⟪d,inc v⟫| ≤ C*(z+tr+ε*M)*‖v‖

variable {D} {inc : X →ₗ[ℝ] E} {du dU : E} {L Lh F : X → ℝ} {p : P} {ph : Q}

/-- In the kernel only the best-approximation error of the exact pressure
survives. This step does not apply an L² projector to a full H¹ test. -/
theorem Momentum.kernel_rate (eq : D.Momentum inc du dU L Lh F p ph)
    (q : Q) {R : ℝ} (defect : ∀ v, |L v-Lh v| ≤ R*‖v‖)
    (w : X) (kernel : ∀ r, D.test w (D.embed r)=0) :
    |⟪du-dU,inc w⟫| ≤ (R+C*‖p-D.embed q‖)*‖w‖ := by
  have e := eq.difference w
  rw [map_sub,kernel,sub_zero] at e
  have b := D.bounded w (p-D.embed q)
  rw [map_sub,kernel,sub_zero] at b
  rw [show ⟪du-dU,inc w⟫=D.test w p-(L w-Lh w) by linarith only [e],add_mul,add_comm]
  exact (abs_sub _ _).trans (add_le_add b (defect w))

/-- Pointwise control of the pressure error in terms of approximation
and full-test defects, a mass rate and the Stokes boundary trace. -/
theorem Momentum.mean_step (eq : D.Momentum inc du dU L Lh F p ph)
    (q : Q) {h ε M R : ℝ} (hh : 0 ≤ h) (he : 0 ≤ ε) (hm : 0 ≤ M) (hr : 0 ≤ R)
    (defect : ∀ v, |L v-Lh v| ≤ R*‖v‖)
    (lift : D.StokesTest inc (du-dU) h ε M) :
    let a := R+C*‖p-D.embed q‖
    lift.z ≤ C*(a+h*M) ∧
    ‖p-D.embed ph‖ ≤ (1+C^2)*‖p-D.embed q‖+C*(R+C*(lift.z+lift.tr+ε*M)) := by
  have hc := zero_le_one.trans D.one_le
  have zp := lift.zp
  have tp := lift.tp
  constructor
  · have kz := eq.kernel_rate q defect lift.w lift.kernel
    have le := kz.trans (mul_le_mul_of_nonneg_left lift.stable (by positivity))
    by_cases zero : lift.z=0
    · rw [zero]; positivity
    apply le_of_mul_le_mul_right _ (lt_of_le_of_ne zp (Ne.symm zero))
    nlinarith only [lift.energy,le]
  · apply D.estimate q (by positivity)
    intro v
    rw [eq.difference,add_mul,add_comm (R*‖v‖)]
    exact (abs_add_le _ _).trans (add_le_add (lift.split v) (defect v))

set_option maxHeartbeats 650000 in
/-- Squared local estimate. The mixed term a M is kept for the
weighted Cauchy–Schwarz step, without a maximum over the time grid. -/
theorem Momentum.mean_square (eq : D.Momentum inc du dU L Lh F p ph)
    (q : Q) {h ε M R : ℝ} (hh : 0 ≤ h) (he : 0 ≤ ε) (hm : 0 ≤ M) (hr : 0 ≤ R)
    (defect : ∀ v, |L v-Lh v| ≤ R*‖v‖)
    (lift : D.StokesTest inc (du-dU) h ε M) :
    let a := R+C*‖p-D.embed q‖
    ‖p-D.embed ph‖^2 ≤ 4*(1+C^2+C+C^3)^2 *
      (a^2+(h^2+ε^2+C^2*h)*M^2+C^2*(a*M)) := by
  intro a
  have h1 := D.one_le
  have hc := zero_le_one.trans h1
  have zp := lift.zp
  have tp := lift.tp
  let K := 1+C^2+C+C^3
  have ha : ‖p-D.embed q‖ ≤ a := by
    dsimp only [a]
    nlinarith only [mul_le_mul_of_nonneg_right h1 (norm_nonneg (p-D.embed q)),hr]
  have ha0 := (norm_nonneg _).trans ha
  have ra : R ≤ a := le_add_of_nonneg_right (by positivity)
  have k : C^2 ≤ K := by dsimp only [K]; linarith only [hc,pow_nonneg hc 3]
  obtain ⟨z,err⟩ := eq.mean_step q hh he hm hr defect lift
  change lift.z ≤ C*(a+h*M) at z
  have t : lift.tr^2 ≤ C^2*(a*M)+C^2*h*M^2 := by
    apply lift.trace.trans
    convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left z hc) hm using 1
    ring
  have bound : ‖p-D.embed ph‖ ≤ K*(a+h*M+ε*M+lift.tr) := by
    apply err.trans
    have hK : C^3 ≤ K := by dsimp only [K]; linarith only [hc,sq_nonneg C]
    have one := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 1+C^2)
    have two := mul_le_mul_of_nonneg_left ra hc
    have three := mul_le_mul_of_nonneg_left z (sq_nonneg C)
    have four := mul_le_mul_of_nonneg_right hK (mul_nonneg hh hm)
    have five := mul_le_mul_of_nonneg_right k (add_nonneg (mul_nonneg he hm) tp)
    dsimp only [K] at *
    linarith only [one,two,three,four,five]
  have four (x y a b : ℝ) : (x+y+a+b)^2 ≤ 4*(x^2+y^2+a^2+b^2) := by
    nlinarith only [sq_nonneg (x-y),sq_nonneg (a-b),sq_nonneg (x+y-a-b)]
  apply (pow_le_pow_left₀ (norm_nonneg _) bound 2).trans
  rw [mul_pow,mul_comm (4:ℝ) (_^2),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg K)
  linarith only [four a (h*M) (ε*M) lift.tr,t]

/-- Step averages in the weighted ℓ² mass norm. B bounds the square
sum of the non-rate defect and pressure approximation, and Z that of
the two velocity rates. The error squared is O(B²+B Z+(h+ε²) Z²)
on bounded meshes. No maximum rate or first convective load occurs. -/
theorem mean_rate {N : ℕ} (k R M : ℕ → ℝ)
    (p : ℕ → P) (ph q : ℕ → Q) (du dU : ℕ → E) (L Lh F : ℕ → X → ℝ)
    {h ε B Z : ℝ} (hh : 0 ≤ h) (he : 0 ≤ ε) (hb : 0 ≤ B) (hz : 0 ≤ Z)
    (hk : ∀ i < N, 0 ≤ k i) (hm : ∀ i < N, 0 ≤ M i) (hr : ∀ i < N, 0 ≤ R i)
    (eq : ∀ i < N, D.Momentum inc (du i) (dU i) (L i) (Lh i) (F i) (p i) (ph i))
    (defect : ∀ i < N, ∀ v, |L i v-Lh i v| ≤ R i*‖v‖)
    (lift : ∀ i < N, D.StokesTest inc (du i-dU i) h ε (M i))
    (budget : ∑ i ∈ Finset.range N,k i*(R i+C*‖p i-D.embed (q i)‖)^2 ≤ B^2)
    (velocity : ∑ i ∈ Finset.range N,k i*(M i)^2 ≤ Z^2) :
    ∑ i ∈ Finset.range N,k i*‖p i-D.embed (ph i)‖^2 ≤
      4*(1+C^2+C+C^3)^2*(B^2+(h^2+ε^2+C^2*h)*Z^2+C^2*(B*Z)) := by
  let a := fun i => R i+C*‖p i-D.embed (q i)‖
  let s := Finset.range N
  let K := 4*(1+C^2+C+C^3)^2
  let G := h^2+ε^2+C^2*h
  have cs := weighted_product s k a M (fun i hi => hk i (Finset.mem_range.mp hi))
    budget velocity hb hz
  calc
    _ ≤ ∑ i ∈ s,K*(k i*(a i)^2+G*(k i*(M i)^2)+C^2*(k i*(a i*M i))) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have point := (eq i hi').mean_square (q i) hh he (hm i hi') (hr i hi')
        (defect i hi') (lift i hi')
      apply (mul_le_mul_of_nonneg_left point (hk i hi')).trans_eq
      change k i*(K*((a i)^2+G*(M i)^2+C^2*(a i*M i)))=_
      ring
    _ ≤ _ := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,
        ← Finset.mul_sum,← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by dsimp only [K]; positivity)
      exact add_le_add (add_le_add budget (mul_le_mul_of_nonneg_left velocity
        (by dsimp only [G]; positivity))) (mul_le_mul_of_nonneg_left cs (sq_nonneg C))

end CNSAV.PressurePair
