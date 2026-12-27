import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Summation by parts and spectral estimates for the accumulated defects. -/

namespace LRISAV
open scoped BigOperators

section AbelSummation
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Sum the first `n` lag operators of a convolution kernel `K`. -/
noncomputable def kernelPrefix (K : ℕ → V →ₗ[ℝ] W) (n : ℕ) : V →ₗ[ℝ] W :=
  ∑ k ∈ Finset.range n, K k

/-- Abel summation for a convolution written in lag order. Here `f k` is
the datum at lag `k` and `f n` is the oldest of the `n+1` data. -/
theorem abel_sum (K : ℕ → V →ₗ[ℝ] W) (f : ℕ → V) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), K k (f k)) =
      kernelPrefix K (n + 1) (f n) +
        ∑ k ∈ Finset.range n, kernelPrefix K (k + 1) (f k - f (k + 1)) := by
  induction n with
  | zero => simp [kernelPrefix]
  | succ n ih =>
    rw [Finset.sum_range_succ (n := n + 1), ih, Finset.sum_range_succ (n := n)]
    have hprefix :
        kernelPrefix K (n + 1 + 1) (f (n + 1)) =
          kernelPrefix K (n + 1) (f (n + 1)) + K (n + 1) (f (n + 1)) := by
      simp [kernelPrefix, Finset.sum_range_succ (n := n + 1)]
    rw [hprefix, map_sub]
    abel

/-- If the kernel prefixes have a common norm bound `C`, the convolution
is bounded by `C` times the norm of the oldest datum plus the total variation
of all the data. The codomain norm may be a graph norm. -/
theorem abel_variation_bound (K : ℕ → V →ₗ[ℝ] W) (f : ℕ → V) (n : ℕ) (C : ℝ)
    (hK : ∀ i v, ‖kernelPrefix K i v‖ ≤ C * ‖v‖) :
    ‖∑ k ∈ Finset.range (n + 1), K k (f k)‖ ≤
      C * (‖f n‖ + ∑ k ∈ Finset.range n, ‖f k - f (k + 1)‖) := by
  rw [abel_sum, mul_add, Finset.mul_sum]
  apply (norm_add_le _ _).trans
  apply add_le_add (hK _ _)
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => hK _ _)
end AbelSummation

private theorem geom_telescope (r : ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, r ^ j * (1 - r)) = 1 - r ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

/-- Scalar rectangle-rule error on `n` intervals of length `τ`,
using the decaying Stokes mode with eigenvalue `μ`. -/
noncomputable def frozenRectangleError (τ μ : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, Real.exp (-(τ * μ)) ^ j *
    (τ * Real.exp (-(τ * μ)) - (1 - Real.exp (-(τ * μ))) / μ)

private theorem frozen_rectangle_enclosure {τ μ : ℝ} (hτ : 0 < τ) (hμ : 0 < μ) (n : ℕ) :
    0 ≤ -frozenRectangleError τ μ n ∧
      -frozenRectangleError τ μ n ≤ τ * (1 - Real.exp (-(τ * μ)) ^ n) ∧
      -frozenRectangleError τ μ n ≤ (1 - Real.exp (-(τ * μ)) ^ n) / μ := by
  let r := Real.exp (-(τ * μ))
  have hr : 0 ≤ r := (Real.exp_pos _).le
  have hright : τ * r ≤ (1 - r) / μ := by
    apply (le_div_iff₀ hμ).mpr
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (τ * μ)) hr
    have he : Real.exp (τ * μ) * r = 1 := by
      simp only [r, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linarith only [h, he, show τ * r * μ = τ * μ * r by ring]
  have hleft : (1 - r) / μ ≤ τ := by
    apply (div_le_iff₀ hμ).mpr
    have h := Real.add_one_le_exp (-(τ * μ))
    change -(τ * μ) + 1 ≤ r at h
    linarith only [h]
  have hsum : -frozenRectangleError τ μ n =
      ∑ j ∈ Finset.range n, r ^ j * ((1 - r) / μ - τ * r) := by
    unfold frozenRectangleError
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    change -(r ^ j * (τ * r - (1 - r) / μ)) = _
    ring
  rw [hsum]
  change 0 ≤ _ ∧ _ ≤ τ * (1 - r ^ n) ∧ _ ≤ (1 - r ^ n) / μ
  refine ⟨Finset.sum_nonneg (fun _ _ => mul_nonneg (pow_nonneg hr _) (sub_nonneg.mpr hright)), ?_, ?_⟩
  · rw [← geom_telescope r n, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by linarith only [hleft]) (pow_nonneg hr _)
  · rw [← geom_telescope r n, Finset.sum_div]
    apply Finset.sum_le_sum
    intro j _
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg hτ.le hr)) (pow_nonneg hr _)

/-- The rectangle error for a force switched on at offset `r` in a step
of length `τ` followed by `m` full steps. Only the exact integral counts
the part of the switch-on interval after `r`. -/
noncomputable def switchedRectangleError (τ μ : ℝ) (m : ℕ) (r : ℝ) : ℝ :=
  frozenRectangleError τ μ m -
    Real.exp (-(τ * μ)) ^ m * ((1 - Real.exp (-((τ - r) * μ))) / μ)

/-- The initial partial interval and the full-step rectangle errors have
the same sign. Their combined size never exceeds one time step. -/
theorem switched_rectangle_bound {τ μ r : ℝ} (hτ : 0 < τ) (hμ : 0 < μ)
    (hr : 0 ≤ r) (hrτ : r ≤ τ) (m : ℕ) :
    |switchedRectangleError τ μ m r| ≤ τ := by
  obtain ⟨hneg, hfull, _⟩ := frozen_rectangle_enclosure hτ hμ m
  let a := Real.exp (-(τ * μ)) ^ m
  let q := (1 - Real.exp (-((τ - r) * μ))) / μ
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hq : 0 ≤ q := by
    apply div_nonneg _ hμ.le
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by
      exact neg_nonpos.mpr (mul_nonneg (sub_nonneg.mpr hrτ) hμ.le)))
  have hqτ : q ≤ τ := by
    dsimp [q]
    apply (div_le_iff₀ hμ).mpr
    linarith only [Real.add_one_le_exp (-((τ - r) * μ)), mul_nonneg hr hμ.le]
  change |frozenRectangleError τ μ m - a * q| ≤ τ
  rw [abs_of_nonpos (sub_nonpos.mpr
    ((neg_nonneg.mp hneg).trans (mul_nonneg ha hq)))]
  change -frozenRectangleError τ μ m ≤ τ * (1 - a) at hfull
  linarith only [hfull, mul_le_mul_of_nonneg_left hqτ ha]

/-- At the right endpoint of the switch-on interval the partial interval
has zero length. -/
theorem switched_rectangle_right (τ μ : ℝ) (m : ℕ) :
    switchedRectangleError τ μ m τ = frozenRectangleError τ μ m := by
  simp [switchedRectangleError]

/-- At the left endpoint the missing rectangle sample combines with the
switch-on multiplier to give the frozen error over all remaining steps. -/
theorem switched_rectangle_left (τ μ : ℝ) (m : ℕ) :
    τ * Real.exp (-(τ * μ)) ^ (m + 1) + switchedRectangleError τ μ m 0 =
      frozenRectangleError τ μ (m + 1) := by
  unfold switchedRectangleError
  rw [show frozenRectangleError τ μ (m + 1) =
    frozenRectangleError τ μ m +
      Real.exp (-(τ * μ)) ^ m *
        (τ * Real.exp (-(τ * μ)) - (1 - Real.exp (-(τ * μ))) / μ) by
    exact Finset.sum_range_succ _ _]
  rw [sub_zero, pow_succ]
  ring

/-- Right and left rectangle sums enclose the integrated mode.
Their gap is at most one time step, and the integrated mode is bounded
above by its integral over the whole positive half-line. These two
bounds give the uniform estimate in the fractional Stokes norm. -/
theorem frozen_rectangle_weighted_bound {τ μ ω : ℝ} (hτ : 0 < τ) (hμ : 0 < μ)
    (hω₀ : 0 ≤ ω) (hω₁ : ω ≤ 1) (n : ℕ) :
    μ ^ ω * |frozenRectangleError τ μ n| ≤ τ ^ (1 - ω) := by
  obtain ⟨hneg, hτsum, hμsum⟩ := frozen_rectangle_enclosure hτ hμ n
  have hr : 0 ≤ Real.exp (-(τ * μ)) ^ n := by positivity
  have hτ' : -frozenRectangleError τ μ n ≤ τ :=
    hτsum.trans (by nlinarith only [mul_nonneg hτ.le hr])
  have hμ' : -frozenRectangleError τ μ n ≤ 1 / μ :=
    hμsum.trans (div_le_div_of_nonneg_right (by linarith only [hr]) hμ.le)
  rw [abs_of_nonpos (neg_nonneg.mp hneg)]
  let x := τ * μ
  have hx : 0 < x := mul_pos hτ hμ
  have hsplit : μ ^ ω * τ = τ ^ (1 - ω) * x ^ ω := by
    rw [show x = τ * μ from rfl, Real.mul_rpow hτ.le hμ.le, ← mul_assoc,
      ← Real.rpow_add hτ, sub_add_cancel, Real.rpow_one, mul_comm]
  by_cases h : x ≤ 1
  · calc
      _ ≤ μ ^ ω * τ := mul_le_mul_of_nonneg_left hτ' (by positivity)
      _ = τ ^ (1 - ω) * x ^ ω := hsplit
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (Real.rpow_le_one hx.le h hω₀)
  · have hp := Real.rpow_le_rpow_of_exponent_le (le_of_lt (lt_of_not_ge h)) hω₁
    rw [Real.rpow_one] at hp
    have he : μ ^ ω * (1 / μ) = τ ^ (1 - ω) * (x ^ ω / x) := by
      rw [← mul_div_assoc (τ ^ (1 - ω)) (x ^ ω) x, ← hsplit]
      dsimp [x]
      field_simp [hτ.ne', hμ.ne']
    calc
      _ ≤ μ ^ ω * (1 / μ) := mul_le_mul_of_nonneg_left hμ' (by positivity)
      _ = _ := he
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one hx).mpr hp)

/-- At a real spectral argument `x`, the energy removed from a unit mode
is at least `2 * x` times its filtered energy. -/
theorem spectral_dissipation_lower (x : ℝ) :
    2 * x * Real.exp (-2 * x) ≤ 1 - Real.exp (-2 * x) := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2 * x))
    (Real.exp_pos (-2 * x)).le
  rw [← Real.exp_add, show 2 * x + -2 * x = 0 by ring, Real.exp_zero] at h
  linarith only [h]

/-- The finite dimensional dissipation bound in a mass-orthonormal eigenbasis
with eigenvalues `μ`, coefficients `y` and step `τ`. -/
theorem diagonal_dissipation_lower {ι : Type*} [Fintype ι] (τ : ℝ) (μ y : ι → ℝ) :
    2 * τ * (∑ j, μ j * Real.exp (-2 * (τ * μ j)) * y j ^ 2) ≤
      ∑ j, (1 - Real.exp (-2 * (τ * μ j))) * y j ^ 2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have h := mul_le_mul_of_nonneg_right (spectral_dissipation_lower (τ * μ j))
    (sq_nonneg (y j))
  linarith only [h]

/-- The LRIb middle kernel telescopes in lag order. The formula applies to
any amplification factor `r` and includes the one extra filter. -/
theorem lrib_kernel_identity (τ r : ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, τ * r ^ (j + 1) * (1 - r)) = τ * r * (1 - r ^ n) := by
  rw [← geom_telescope r n, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_succ]
  ring

end LRISAV
