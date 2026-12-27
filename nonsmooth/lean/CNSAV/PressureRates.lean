import CNSAV.PressureVelocity

/-! Explicit rates, and the distinction between temporal accuracy on
one velocity space and estimates uniform in the spatial resolution. -/
namespace CNSAV.PressurePair
open scoped RealInnerProductSpace BigOperators

variable {X E P Q : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    {C : ℝ} {D : PressurePair X P Q C} {inc : X →ₗ[ℝ] E}
    {du dU : E} {L Lh F : X → ℝ} {q ph : Q}

/-- With a Galerkin comparison the rate difference itself can be tested
in the kernel. This does not require a Neumann regularity estimate. -/
theorem Momentum.fixed_space (eq : D.Momentum inc du dU L Lh F (D.embed q) ph)
    {R I : ℝ} (hR : 0 ≤ R) (hI : 0 ≤ I)
    (defect : ∀ v, |L v-Lh v| ≤ R*‖v‖)
    (v : X) (kernel : ∀ r, D.test v (D.embed r)=0) (rate : inc v=du-dU)
    (inverse : ‖v‖ ≤ I*‖inc v‖) (mass : ∀ w, ‖inc w‖ ≤ C*‖w‖) :
    ‖du-dU‖ ≤ I*R ∧ ‖D.embed q-D.embed ph‖ ≤ C*(1+C*I)*R := by
  have hc := zero_le_one.trans D.one_le
  have b := eq.kernel_rate q defect v kernel
  rw [rate,real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _),sub_self,norm_zero,
    mul_zero,add_zero] at b
  rw [rate] at inverse
  have r : ‖du-dU‖ ≤ I*R := by
    by_cases hz : ‖du-dU‖=0
    · rw [hz]; positivity
    apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
    nlinarith only [b,mul_le_mul_of_nonneg_left inverse hR]
  refine ⟨r,?_⟩
  have bound w : |D.test w (D.embed q-D.embed ph)| ≤ (I*R*C+R)*‖w‖ := by
    rw [eq.difference,add_mul,mul_assoc (I*R)]
    exact (abs_add_le _ _).trans (add_le_add
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul r (mass w) (norm_nonneg _) (by positivity)))
      (defect w))
  have h := D.estimate q (by positivity : 0 ≤ I*R*C+R) bound
  rw [sub_self,norm_zero,mul_zero,zero_add] at h
  exact h.trans_eq (by ring)

/-- Under the Neumann estimate and ε ≤ K h, kernel tests improve the
squared pressure-loss factor to 1/h, hence the norm loss to 1/√h. -/
theorem Momentum.fixed_space_trace (eq : D.Momentum inc du dU L Lh F (D.embed q) ph)
    {R h ε K : ℝ} (hr : 0 ≤ R) (hh : 0 < h) (hh1 : h ≤ 1)
    (he : 0 ≤ ε) (hk : 0 ≤ K) (eps : ε ≤ K*h)
    (defect : ∀ v, |L v-Lh v| ≤ R*‖v‖)
    (v : X) (kernel : ∀ r, D.test v (D.embed r)=0) (rate : inc v=du-dU)
    (inverse : ‖v‖ ≤ (K/h)*‖inc v‖) (mass : ∀ w, ‖inc w‖ ≤ C*‖w‖)
    (lift : D.StokesTest inc (du-dU) h ε ‖du-dU‖) :
    ‖D.embed q-D.embed ph‖^2 ≤
      4*(1+C^2+C+C^3)^2*((1+(1+K^2+C^2)*K^2+C^2*K)/h)*R^2 := by
  have b := eq.mean_square q hh.le he (norm_nonneg _) hr defect lift
  dsimp only at b
  rw [sub_self,norm_zero,mul_zero,add_zero] at b
  have r := (eq.fixed_space hr (by positivity : 0 ≤ K/h) defect v kernel rate inverse mass).1
  have a : h^2+ε^2+C^2*h ≤ (1+K^2+C^2)*h := by
    nlinarith only [pow_le_pow_left₀ he eps 2,mul_le_mul_of_nonneg_left hh1 hh.le,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh1 hh.le) (sq_nonneg K)]
  apply b.trans
  rw [mul_assoc (4*(_)^2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ R^2/h+((1+K^2+C^2)*h)*(K/h*R)^2+C^2*(R*(K/h*R)) := by
      refine add_le_add (add_le_add ?_ (mul_le_mul a (pow_le_pow_left₀ (norm_nonneg _) r 2)
        (sq_nonneg _) (by positivity))) (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left r hr) (sq_nonneg _))
      exact (le_div_iff₀ hh).mpr (by nlinarith only [mul_le_mul_of_nonneg_left hh1 (sq_nonneg R)])
    _ = _ := by field_simp

set_option maxHeartbeats 800000 in
/-- Uniform mean-pressure rate for the full momentum tests, assuming
the velocity, consistency, approximation and Stokes inputs. The squared
bound is proportional to h + τ², even for independent h and τ. -/
theorem uniform_mean_rate {N : ℕ} (k R M : ℕ → ℝ)
    (p : ℕ → P) (ph q : ℕ → Q) (du dU : ℕ → E) (L Lh F : ℕ → X → ℝ)
    {h τ ε B Z K : ℝ} (hh : 0 ≤ h) (hh1 : h ≤ 1) (ht : τ^2 ≤ 1)
    (he : 0 ≤ ε) (eps : ε^2 ≤ K*h) (hK : 0 ≤ K) (hb : 0 ≤ B) (hz : 0 ≤ Z)
    (hk : ∀ i < N, 0 ≤ k i) (hm : ∀ i < N, 0 ≤ M i) (hr : ∀ i < N, 0 ≤ R i)
    (eq : ∀ i < N, D.Momentum inc (du i) (dU i) (L i) (Lh i) (F i) (p i) (ph i))
    (defect : ∀ i < N, ∀ v, |L i v-Lh i v| ≤ R i*‖v‖)
    (lift : ∀ i < N, D.StokesTest inc (du i-dU i) h ε (M i))
    (budget : ∑ i ∈ Finset.range N,k i*(R i+C*‖p i-D.embed (q i)‖)^2 ≤ (B*(h+τ^2))^2)
    (velocity : ∑ i ∈ Finset.range N,k i*(M i)^2 ≤ Z^2) :
    ∑ i ∈ Finset.range N,k i*‖p i-D.embed (ph i)‖^2 ≤
      4*(1+C^2+C+C^3)^2*(2*B^2+(1+K+C^2)*Z^2+C^2*B*Z)*(h+τ^2) := by
  apply (mean_rate k R M p ph q du dU L Lh F hh he (by positivity : 0 ≤ B*(h+τ^2))
    hz hk hm hr eq defect lift budget velocity).trans
  rw [mul_assoc (4*(_)^2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have a : (h+τ^2)^2 ≤ 2*(h+τ^2) := by
    nlinarith only [mul_le_mul_of_nonneg_right (add_le_add hh1 ht) (add_nonneg hh (sq_nonneg τ))]
  have b : h^2+ε^2+C^2*h ≤ (1+K+C^2)*(h+τ^2) := by
    nlinarith only [mul_le_mul_of_nonneg_left hh1 hh,eps,
      mul_nonneg (by positivity : 0 ≤ 1+K+C^2) (sq_nonneg τ)]
  linarith only [mul_le_mul_of_nonneg_left a (sq_nonneg B),mul_le_mul_of_nonneg_right b (sq_nonneg Z)]

end CNSAV.PressurePair
