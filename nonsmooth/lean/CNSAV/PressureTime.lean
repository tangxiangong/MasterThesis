import CNSAV.PressureRates

/-! Continuous-in-time comparisons after cellwise Poincaré. The
time-test formulation uses only interval means of the pressure and
variation of the test means. It does not evaluate pressure at a node. -/
namespace CNSAV.PressurePair
open scoped BigOperators RealInnerProductSpace

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]

/-- Summation by parts against a time test. The final test slot is zero,
so that the last difference includes the boundary contribution. -/
theorem test_means {N : ℕ} (k : ℕ → ℝ) (r w J : ℕ → P) {A V : ℝ}
    (start : J 0=0) (last : w N=0)
    (increments : ∀ i < N, k i • r i = J (i+1)-J i)
    (bound : ∀ i ≤ N, ‖J i‖ ≤ A)
    (variation : ∑ i ∈ Finset.range N, ‖w i-w (i+1)‖ ≤ V) :
    |∑ i ∈ Finset.range N, k i*⟪r i,w i⟫| ≤ A*V := by
  have ha := (norm_nonneg _).trans (bound 0 (Nat.zero_le N))
  have step i (hi : i ∈ Finset.range N) :
      k i*⟪r i,w i⟫ = (⟪J (i+1),w (i+1)⟫-⟪J i,w i⟫)+⟪J (i+1),w i-w (i+1)⟫ := by
    rw [← real_inner_smul_left,increments i (Finset.mem_range.mp hi),inner_sub_left,inner_sub_right]
    ring
  rw [Finset.sum_congr rfl step,Finset.sum_add_distrib,
    Finset.sum_range_sub (fun i => ⟪J i,w i⟫),start,last,inner_zero_left,inner_zero_right,sub_zero,zero_add]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left variation ha)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (bound _ (Finset.mem_range.mp hi)) (norm_nonneg _))

/-- Local oscillation bound for both comparisons. U is the local L²
norm of p at startup or of t p' later, Y is the local L² norm of the
difference from its mean, and ω bounds the desired time weight.
The second estimate is for a primitive or a test vanishing in mean. -/
theorem oscillation {k ω U Y G τ : ℝ} (hk : 0 ≤ k) (hw : 0 ≤ ω)
    (hu : 0 ≤ U) (hy : 0 ≤ Y) (hg : 0 ≤ G) (ht : 0 ≤ τ)
    (cell : (Y ≤ U ∧ ω ≤ G*τ ∧ k ≤ G*τ^2) ∨
      ∃ a > 0, a*Y ≤ k*U ∧ ω*k ≤ G*τ*a ∧ k^2 ≤ G*τ^2*a) :
    ω*Y ≤ G*τ*U ∧ k*Y ≤ G*τ^2*U := by
  rcases cell with ⟨e,w,b⟩|⟨a,ha,e,w,b⟩
  · exact ⟨mul_le_mul w e hy (by positivity),mul_le_mul b e hy (by positivity)⟩
  constructor
  · apply le_of_mul_le_mul_left _ ha
    linarith only [mul_le_mul_of_nonneg_left e hw,mul_le_mul_of_nonneg_right w hu]
  · apply le_of_mul_le_mul_left _ ha
    linarith only [mul_le_mul_of_nonneg_left e hk,mul_le_mul_of_nonneg_right b hu]

/-- Negative time norm estimate in dual form. The input pairings are
the actual local tests against p minus its interval mean after subtracting
the mean of the test. The local Poincaré factors and the variation are
linear in the test norm W. -/
theorem negative_time_test {N : ℕ} (k : ℕ → ℝ) (r w J : ℕ → P)
    (localTest U d : ℕ → ℝ) {A G τ V W M : ℝ}
    (hg : 0 ≤ G) (hw : 0 ≤ W) (hm : 0 ≤ M)
    (start : J 0=0) (last : w N=0)
    (increments : ∀ i < N, k i • r i = J (i+1)-J i)
    (bound : ∀ i ≤ N, ‖J i‖ ≤ A)
    (variation : ∑ i ∈ Finset.range N, ‖w i-w (i+1)‖ ≤ V*W)
    (localBound : ∀ i < N, |localTest i| ≤ G*τ^2*(U i*d i))
    (data : ∑ i ∈ Finset.range N,(U i)^2 ≤ M^2)
    (test : ∑ i ∈ Finset.range N,(d i)^2 ≤ W^2) :
    |∑ i ∈ Finset.range N, (k i*⟪r i,w i⟫+localTest i)| ≤ (A*V+G*τ^2*M)*W := by
  have avg := test_means k r w J start last increments bound variation
  have cs := weighted_product (Finset.range N) (fun _ => 1) U d (fun _ _ => zero_le_one)
    (A := M) (B := W) (by simpa using data) (by simpa using test) hm hw
  simp only [one_mul] at cs
  have osc : |∑ i ∈ Finset.range N,localTest i| ≤ G*τ^2*(M*W) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left cs (by positivity : 0 ≤ G*τ^2))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => localBound i (Finset.mem_range.mp hi)
  rw [Finset.sum_add_distrib]
  exact ((abs_add_le _ _).trans (add_le_add avg osc)).trans_eq (by ring)

/-- From the weighted cell oscillations and the mean-square estimate
to the full time-dependent pressure. E contains the local squared errors
against the continuous pressure, not just errors of its averages. -/
theorem weighted_time_error {N : ℕ} (E k U r : ℕ → ℝ) {τ h K G M : ℝ}
    (localBound : ∀ i < N, E i ≤ (G*τ*U i)^2+k i*(r i)^2)
    (data : ∑ i ∈ Finset.range N,(U i)^2 ≤ M^2)
    (means : ∑ i ∈ Finset.range N,k i*(r i)^2 ≤ K*(h+τ^2)) :
    ∑ i ∈ Finset.range N,E i ≤ (G*τ*M)^2+K*(h+τ^2) := by
  have hsum := Finset.sum_le_sum (s := Finset.range N)
    (fun i hi => localBound i (Finset.mem_range.mp hi))
  rw [Finset.sum_add_distrib] at hsum
  apply hsum.trans
  refine add_le_add ?_ means
  simp_rw [mul_pow (G*τ),← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left data (sq_nonneg _)

omit [InnerProductSpace ℝ P] in
/-- Right nodes or midpoints. The local oscillation estimate is weighted
before summation, so the two startup samples can be unbounded as k → 0. -/
theorem weighted_samples {N : ℕ} (k ω U : ℕ → ℝ) (p avg ph : ℕ → P) {τ h K G M : ℝ}
    (hk : ∀ i < N, 0 ≤ k i) (wt : ∀ i < N, 0 ≤ ω i ∧ ω i ≤ 1)
    (osc : ∀ i < N, k i*(ω i*‖p i-avg i‖)^2 ≤ (G*τ*U i)^2)
    (data : ∑ i ∈ Finset.range N,(U i)^2 ≤ M^2)
    (means : ∑ i ∈ Finset.range N,k i*‖avg i-ph i‖^2 ≤ K*(h+τ^2)) :
    ∑ i ∈ Finset.range N,k i*(ω i*‖p i-ph i‖)^2 ≤ 2*((G*τ*M)^2+K*(h+τ^2)) := by
  let E := fun i => k i*(ω i*‖p i-ph i‖)^2/2
  have localBound i (hi : i < N) : E i ≤ (G*τ*U i)^2+k i*‖avg i-ph i‖^2 := by
    have tri := dist_triangle (p i) (avg i) (ph i)
    rw [dist_eq_norm,dist_eq_norm,dist_eq_norm] at tri
    have w := (wt i hi).1
    have t := mul_le_mul_of_nonneg_left tri w
    have b := mul_le_mul_of_nonneg_right (wt i hi).2 (norm_nonneg (avg i-ph i))
    have est : ω i*‖p i-ph i‖ ≤ ω i*‖p i-avg i‖+‖avg i-ph i‖ := by linarith only [t,b]
    have sq : (ω i*‖p i-ph i‖)^2 ≤ 2*((ω i*‖p i-avg i‖)^2+‖avg i-ph i‖^2) := by
      nlinarith only [pow_le_pow_left₀ (by positivity : 0 ≤ ω i*‖p i-ph i‖) est 2,
        sq_nonneg (ω i*‖p i-avg i‖-‖avg i-ph i‖)]
    dsimp only [E]
    linarith only [mul_le_mul_of_nonneg_left sq (hk i hi),osc i hi]
  have bd := weighted_time_error E k U (fun i => ‖avg i-ph i‖) localBound data means
  dsimp only [E] at bd
  rw [← Finset.sum_div] at bd
  linarith only [bd]

end CNSAV.PressurePair
