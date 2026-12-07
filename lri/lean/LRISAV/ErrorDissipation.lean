import LRISAV.Step
import Mathlib.Tactic.GCongr

/-! Nodal error and time-summed dissipation on a uniform time grid. -/

namespace LRISAV

/-- At a single node the four terms on the right of the scalar error equation
control its increment. Here `q` bounds the reciprocal reference scalar, and
`δ` is the reciprocal decay time. The force pairing, force error pairing,
local scalar defect, and nodal scalar error each have size at most `C * τ`. -/
theorem scalar_increment_bound {τ δ q a b d old new C : ℝ}
    (ht : 0 ≤ τ) (hd : 0 ≤ δ) (hq : 0 ≤ q)
    (hstep : new - old = -τ * δ * new + τ * q * (a + b) - τ * d)
    (hs : |new| ≤ C * τ) (ha : |a| ≤ C * τ) (hb : |b| ≤ C * τ)
    (herr : |d| ≤ C * τ) :
    |new - old| ≤ (δ + 2 * q + 1) * C * τ ^ 2 := by
  rw [hstep]
  calc
    _ ≤ (τ * δ) * |new| + (τ * q) * (|a| + |b|) + τ * |d| := by
      apply (abs_sub _ _).trans
      gcongr
      · apply (abs_add_le _ _).trans
        rw [abs_mul, abs_mul (τ * q), abs_of_nonneg (mul_nonneg ht hq)]
        simp only [neg_mul, abs_neg, abs_of_nonneg (mul_nonneg ht hd)]
        gcongr
        exact abs_add_le _ _
      · rw [abs_mul, abs_of_nonneg ht]
    _ ≤ _ := by
      calc
        _ ≤ (τ * δ) * (C * τ) + (τ * q) * (C * τ + C * τ) + τ * (C * τ) := by
          gcongr
        _ = _ := by ring

/-- Under the nodal velocity and scalar estimates and the scalar increment
bound, sum all four error dissipation estimates with `N * τ = T`. Velocity
increments compare the next error with the filtered previous error. -/
theorem summed_error_dissipation {H : Type*} [NormedAddCommGroup H]
    (E : H → H) (e : ℕ → H) (η : ℕ → ℝ) (N : ℕ) {τ T C L : ℝ}
    (ht : 0 ≤ τ) (hgrid : (N : ℝ) * τ = T)
    (hE : ∀ v, ‖E v‖ ≤ ‖v‖)
    (he : ∀ i ≤ N, ‖e i‖ ≤ C * τ) (hs : ∀ i ≤ N, |η i| ≤ C * τ)
    (hi : ∀ i < N, |η (i + 1) - η i| ≤ L * τ ^ 2) :
    (∀ i ≤ N, ‖e i‖ ^ 2 + (η i) ^ 2 ≤ 2 * C ^ 2 * τ ^ 2) ∧
    (∑ i ∈ Finset.range N, (‖e i‖ ^ 2 - ‖E (e i)‖ ^ 2 + ‖e (i+1) - E (e i)‖ ^ 2))
      ≤ 5 * C ^ 2 * T * τ ∧
    (∑ i ∈ Finset.range N, (η (i+1) - η i) ^ 2) ≤ L ^ 2 * T * τ ^ 3 ∧
    τ * (∑ i ∈ Finset.range N, η (i+1) ^ 2) ≤ C ^ 2 * T * τ ^ 2 := by
  have hvel i (h : i ≤ N) := pow_le_pow_left₀ (norm_nonneg _) (he i h) 2
  have hscalar i (h : i ≤ N) : η i ^ 2 ≤ (C * τ) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hs i h) 2
  refine ⟨fun i h => by nlinarith only [hvel i h, hscalar i h], ?_, ?_, ?_⟩
  · calc
      _ ≤ ∑ _i ∈ Finset.range N, 5 * (C * τ) ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi'
        have h := Finset.mem_range.mp hi'
        have hh : ‖e (i + 1) - E (e i)‖ ≤ C * τ + C * τ :=
          (norm_sub_le _ _).trans (add_le_add (he _ h) ((hE _).trans (he _ h.le)))
        nlinarith only [hvel i h.le, sq_nonneg ‖E (e i)‖,
          pow_le_pow_left₀ (norm_nonneg _) hh 2]
      _ = _ := by simp [← hgrid]; ring
  · calc
      _ ≤ ∑ _i ∈ Finset.range N, (L * τ ^ 2) ^ 2 := by
        apply Finset.sum_le_sum
        intro i h
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hi i (Finset.mem_range.mp h)) 2
      _ = _ := by simp [← hgrid]; ring
  · calc
      _ ≤ τ * ∑ _i ∈ Finset.range N, (C * τ) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun _ h => hscalar _ (Finset.mem_range.mp h))) ht
      _ = _ := by simp [← hgrid]; ring

end LRISAV
