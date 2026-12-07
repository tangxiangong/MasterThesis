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

/-- The dimensionless multiplier in the LRIa accumulated kernel at spectral
argument `x = τ μ`. Its estimates apply to positive arguments. -/
noncomputable def lriaMultiplier (x : ℝ) : ℝ :=
  1 / (Real.exp x - 1) - 1 / x

/-- At a positive argument the absolute LRIa multiplier is bounded by both
one and the reciprocal of the argument. -/
theorem lria_multiplier_bound {x : ℝ} (hx : 0 < x) :
    |lriaMultiplier x| ≤ min 1 (1 / x) := by
  have he : 0 < Real.exp x - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
  have hp : x ≤ Real.exp x - 1 := by linarith only [Real.add_one_le_exp x]
  have hn : 1 / (Real.exp x - 1) ≤ 1 / x := one_div_le_one_div_of_le hx hp
  have hneg : lriaMultiplier x ≤ 0 := sub_nonpos.mpr hn
  rw [abs_of_nonpos hneg]
  apply le_min
  · have h := Real.add_one_le_exp (-x)
    rw [Real.exp_neg] at h
    have hmul := (le_div_iff₀ (Real.exp_pos x)).mp (show -x + 1 ≤ 1 / Real.exp x from
      by simpa [one_div] using h)
    have hprod : Real.exp x - 1 ≤ x * Real.exp x := by nlinarith only [hmul]
    have hdiv : 1 / x ≤ Real.exp x / (Real.exp x - 1) :=
      (div_le_div_iff₀ hx he).mpr (by simpa [mul_comm] using hprod)
    have heq : Real.exp x / (Real.exp x - 1) = 1 + 1 / (Real.exp x - 1) := by
      field_simp [he.ne']
      ring
    unfold lriaMultiplier
    rw [heq] at hdiv
    linarith only [hdiv]
  · unfold lriaMultiplier
    have : 0 ≤ 1 / (Real.exp x - 1) := by positivity
    linarith

private theorem geom_telescope (r : ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, r ^ j * (1 - r)) = 1 - r ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

/-- Exact spectral formula for the `n`-term LRIa kernel with positive
step `τ` and eigenvalue `μ`. -/
theorem lria_kernel_identity {τ μ : ℝ} (hτ : 0 < τ) (hμ : 0 < μ) (n : ℕ) :
    (∑ j ∈ Finset.range n, Real.exp (-(τ * μ)) ^ j *
        (τ * Real.exp (-(τ * μ)) - (1 - Real.exp (-(τ * μ))) / μ)) =
      τ * lriaMultiplier (τ * μ) * (1 - Real.exp (-(n : ℝ) * (τ * μ))) := by
  have hx : 0 < τ * μ := mul_pos hτ hμ
  have he : 0 < Real.exp (τ * μ) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
  have he' := (Real.exp_pos (τ * μ)).ne'
  have hfactor :
      τ * Real.exp (-(τ * μ)) - (1 - Real.exp (-(τ * μ))) / μ =
        τ * lriaMultiplier (τ * μ) * (1 - Real.exp (-(τ * μ))) := by
    rw [lriaMultiplier, Real.exp_neg]
    field_simp [hτ.ne', hμ.ne', he.ne', he']
  rw [show -(n : ℝ) * (τ * μ) = (n : ℝ) * (-(τ * μ)) by ring, Real.exp_nat_mul]
  rw [← geom_telescope (Real.exp (-(τ * μ))) n, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hfactor]
  ring

/-- Uniform weighted bound on the LRIa spectral kernel. For `0 ≤ ω ≤ 1`,
multiplication by `μ^ω` costs exactly the factor `τ^(1-ω)`. -/
theorem lria_kernel_bound {τ μ ω : ℝ} (hτ : 0 < τ) (hμ : 0 < μ)
    (hω₀ : 0 ≤ ω) (hω₁ : ω ≤ 1) (n : ℕ) :
    μ ^ ω * |τ * lriaMultiplier (τ * μ) * (1 - Real.exp (-(n : ℝ) * (τ * μ)))| ≤
      τ ^ (1 - ω) := by
  let x := τ * μ
  have hx : 0 < x := mul_pos hτ hμ
  have hd := lria_multiplier_bound hx
  have hf : x ^ ω * |lriaMultiplier x| ≤ 1 := by
    by_cases h : x ≤ 1
    · have p := Real.rpow_le_one hx.le h hω₀
      calc
        x ^ ω * |lriaMultiplier x| ≤ 1 * 1 :=
          mul_le_mul p (hd.trans (min_le_left _ _)) (abs_nonneg _) zero_le_one
        _ = 1 := by ring
    · have p := Real.rpow_le_rpow_of_exponent_le (le_of_lt (lt_of_not_ge h)) hω₁
      rw [Real.rpow_one] at p
      calc
        x ^ ω * |lriaMultiplier x| ≤ x * (1 / x) :=
          mul_le_mul p (hd.trans (min_le_right _ _)) (abs_nonneg _) hx.le
        _ = 1 := by field_simp
  have hn : -(n : ℝ) * x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by simp) hx.le
  have hp : 0 ≤ 1 - Real.exp (-(n : ℝ) * x) := by
    rw [sub_nonneg, Real.exp_le_one_iff]
    exact hn
  have hp' : 1 - Real.exp (-(n : ℝ) * x) ≤ 1 := by
    linarith only [Real.exp_pos (-(n : ℝ) * x)]
  have hsplit : μ ^ ω * τ = τ ^ (1 - ω) * x ^ ω := by
    rw [show x = τ * μ from rfl, Real.mul_rpow hτ.le hμ.le, ← mul_assoc,
      ← Real.rpow_add hτ, sub_add_cancel, Real.rpow_one, mul_comm]
  change μ ^ ω * |τ * lriaMultiplier x * (1 - Real.exp (-(n : ℝ) * x))| ≤ _
  rw [abs_mul, abs_mul, abs_of_pos hτ, abs_of_nonneg hp]
  calc
    μ ^ ω * (τ * |lriaMultiplier x| * (1 - Real.exp (-(n : ℝ) * x))) =
        (μ ^ ω * τ) * |lriaMultiplier x| * (1 - Real.exp (-(n : ℝ) * x)) := by ring
    _ =
        τ ^ (1 - ω) * (x ^ ω * |lriaMultiplier x| * (1 - Real.exp (-(n : ℝ) * x))) := by
      rw [hsplit]
      ring
    _ ≤ τ ^ (1 - ω) * (1 * 1) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hf hp' hp zero_le_one) (Real.rpow_nonneg hτ.le _)
    _ = _ := by ring

/-- The positive-spectrum LRIa kernel acts diagonally in the orthonormal
basis. The squared norm with `μ^ω` weights is bounded by the squared
unweighted input norm times `τ^(1-ω)^2`. -/
theorem diagonal_lria_kernel_bound {ι : Type*} [Fintype ι]
    {τ ω : ℝ} (hτ : 0 < τ) (hω₀ : 0 ≤ ω) (hω₁ : ω ≤ 1)
    (μ y : ι → ℝ) (hμ : ∀ j, 0 < μ j) (n : ℕ) :
    (∑ j, (μ j ^ ω * (τ * lriaMultiplier (τ * μ j) *
      (1 - Real.exp (-(n : ℝ) * (τ * μ j)))) * y j) ^ 2) ≤
      (τ ^ (1 - ω)) ^ 2 * ∑ j, y j ^ 2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  let k := μ j ^ ω * (τ * lriaMultiplier (τ * μ j) * (1 - Real.exp (-(n : ℝ) * (τ * μ j))))
  have h : |k| ≤ τ ^ (1 - ω) := by
    dsimp only [k]
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (hμ j).le _)]
    exact lria_kernel_bound hτ (hμ j) hω₀ hω₁ n
  have hs := pow_le_pow_left₀ (abs_nonneg k) h 2
  rw [sq_abs] at hs
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right hs (sq_nonneg _)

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
