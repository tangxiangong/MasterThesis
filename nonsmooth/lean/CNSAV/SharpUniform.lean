import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Data.Real.Sqrt

/-! The uniform boundedness principle transfers a worst-case bound on the
unit ball of initial data to a statement about fixed initial data.
Polarization lets us apply the linear principle to quadratic loads. -/

namespace CNSAV.Rough

/-- A pointwise bounded family of quadratic maps on a real Banach space
has a uniform quadratic bound. The bilinear maps that define the family
may be nonsymmetric. The codomain only needs to be normed. -/
theorem quadratic_uniform {ι X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : ι → X →L[ℝ] X →L[ℝ] E)
    (pointwise : ∀ x, ∃ M : ℝ, ∀ i, ‖Q i x x‖ ≤ M) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i x, ‖Q i x x‖ ≤ M * ‖x‖ ^ 2 := by
  let S := fun i => Q i + (Q i).flip
  have hpair (x y : X) : ∃ M : ℝ, ∀ i, ‖S i x y‖ ≤ M := by
    obtain ⟨Mx, hx⟩ := pointwise x
    obtain ⟨My, hy⟩ := pointwise y
    obtain ⟨Mxy, hxy⟩ := pointwise (x + y)
    refine ⟨Mxy + Mx + My, ?_⟩
    intro i
    have hpolar : S i x y = Q i (x + y) (x + y) - Q i x x - Q i y y := by
      simp only [S, ContinuousLinearMap.add_apply, ContinuousLinearMap.flip_apply, map_add]
      abel
    rw [hpolar]
    calc
      _ ≤ ‖Q i (x + y) (x + y) - Q i x x‖ + ‖Q i y y‖ := norm_sub_le _ _
      _ ≤ ‖Q i (x + y) (x + y)‖ + ‖Q i x x‖ + ‖Q i y y‖ :=
        add_le_add_right (norm_sub_le _ _) _
      _ ≤ Mxy + Mx + My := add_le_add (add_le_add (hxy i) (hx i)) (hy i)
  have hlinear (x : X) : ∃ M : ℝ, ∀ i, ‖S i x‖ ≤ M :=
    banach_steinhaus (g := fun i => S i x) (hpair x)
  obtain ⟨K, hK⟩ := banach_steinhaus (g := S) hlinear
  refine ⟨max K 0 / 2, by positivity, ?_⟩
  intro i x
  have hS : S i x x = (2 : ℝ) • Q i x x := by
    simp [S, two_smul]
  have hQ : 2 * ‖Q i x x‖ = ‖S i x x‖ := by
    rw [hS, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hnorm := (S i).le_opNorm₂ x x
  rw [← hQ] at hnorm
  have hbounded : ‖S i‖ * ‖x‖ * ‖x‖ ≤ max K 0 * ‖x‖ ^ 2 := by
    rw [mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_right ((hK i).trans (le_max_left _ _)) (sq_nonneg _)
  linarith only [hnorm.trans hbounded]

/-- Suppose each weight `δ i` is nonnegative and the squared load norm
attains at least `c * L i` at some initial datum in the unit ball. If
every fixed initial datum has a bounded weighted squared load across the
family, then the weighted scales `δ i * L i` are uniformly bounded.
The unit-ball datum may vary with the index. -/
theorem weighted_scale_bounded {ι X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : ι → X →L[ℝ] X →L[ℝ] E) (δ L : ι → ℝ) {c : ℝ} (hc : 0 < c)
    (hδ : ∀ i, 0 ≤ δ i)
    (lower : ∀ i, ∃ x, ‖x‖ ≤ 1 ∧ c * L i ≤ ‖Q i x x‖ ^ 2)
    (pointwise : ∀ x, ∃ C : ℝ, ∀ i, δ i * ‖Q i x x‖ ^ 2 ≤ C) :
    ∃ C : ℝ, ∀ i, δ i * L i ≤ C := by
  let R : ι → X →L[ℝ] X →L[ℝ] E := fun i => Real.sqrt (δ i) • Q i
  have hscale (i : ι) (x : X) : ‖R i x x‖ ^ 2 = δ i * ‖Q i x x‖ ^ 2 := by
    simp only [R, ContinuousLinearMap.smul_apply, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [mul_pow, Real.sq_sqrt (hδ i)]
  have hpoint (x : X) : ∃ C : ℝ, ∀ i, ‖R i x x‖ ≤ C := by
    obtain ⟨B, hB⟩ := pointwise x
    refine ⟨Real.sqrt (max B 0), fun i => ?_⟩
    apply (Real.le_sqrt (norm_nonneg _) (le_max_right _ _)).2
    rw [hscale]
    exact (hB i).trans (le_max_left _ _)
  obtain ⟨M, hM, hR⟩ := quadratic_uniform R hpoint
  refine ⟨M ^ 2 / c, fun i => ?_⟩
  obtain ⟨x, hx, hlower⟩ := lower i
  have hunit : ‖R i x x‖ ≤ M := by
    calc
      _ ≤ M * ‖x‖ ^ 2 := hR i x
      _ ≤ M * 1 ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2) hM
      _ = M := by simp
  have hub := pow_le_pow_left₀ (norm_nonneg _) hunit 2
  rw [hscale] at hub
  apply (le_div_iff₀ hc).2
  rw [mul_right_comm, mul_assoc]
  exact (mul_le_mul_of_nonneg_left hlower (hδ i)).trans hub

end CNSAV.Rough
