import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Small-step control of the quadratic convection error from two nodal error bounds. -/
namespace CNSAV

/-- If the early component `a` is `O(τ^(2+μ))` in the mass norm and bounded
in the energy norm, and the later component `c` is `O(τ²)` and `O(τ^α)`
in those norms, respectively, the mixed product estimate bounds the
quadratic convection of their sum by `τ²` times the test energy norm.
The threshold depends only on the grading exponent and the constants
`Q` and `M` in the product and component estimates. -/
theorem quadratic_improvement {α Q M : ℝ}
    (ar : 3/4 < α ∧ α < 1) (hQ : 0 ≤ Q) (hM : 0 ≤ M) :
    let μ := 2*α-3/2
    let ε := μ/4
    ∃ τ₀ > 0, ∀ {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      (J : H ≃L[ℝ] V) (b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
      (τ : ℝ) (a c : V),
      0 < τ → τ ≤ τ₀ →
      (∀ u v z, |b u v z| + |b v u z| ≤
        Q * ‖u‖^(1-ε) * ‖J.symm u‖^ε * ‖J.symm v‖ * ‖J.symm z‖) →
      ‖a‖ ≤ M * τ^(2+μ) → ‖J.symm a‖ ≤ M →
      ‖c‖ ≤ M*τ^2 → ‖J.symm c‖ ≤ M * τ^α →
      ∀ z, |b (a+c) (a+c) z| ≤ τ^2 * ‖J.symm z‖ := by
  intro μ ε
  have hμ : 0 < μ := by dsimp [μ]; linarith [ar.1]
  have hμ' : μ < 1/2 := by dsimp [μ]; linarith [ar.2]
  have hε : 0 ≤ ε := div_nonneg hμ.le (by norm_num)
  have hε' : ε < 1/8 := by dsimp [ε]; linarith
  have hε₁ : 0 ≤ 1-ε := by linarith
  have hα : 0 ≤ α := by linarith [ar.1]
  let p := (2+μ)*(1-ε)-2
  let q := 2*(1-ε)+α*ε+α-2
  have hp : 0 < p := by
    have eq : p = μ*(2-μ)/4 := by dsimp [p, ε]; ring
    rw [eq]
    exact div_pos (mul_pos hμ (by linarith)) (by norm_num)
  have hq : 0 < q := by
    have h := mul_nonneg hα hε
    dsimp only [q]
    nlinarith only [h, ar.1, hε']
  let δ := min p q
  have hδ : 0 < δ := lt_min hp hq
  let K := Q*M^2
  have hK : 0 ≤ K := mul_nonneg hQ (sq_nonneg _)
  let r := (3*(K+1))⁻¹
  have hr : 0 < r := inv_pos.mpr (by positivity)
  refine ⟨min 1 (r^(1/δ)), lt_min zero_lt_one (Real.rpow_pos_of_pos hr _), ?_⟩
  intro H V _ _ _ _ J b τ a c hτ ht product ha h₁a hc h₁c z
  have hτ₁ : τ ≤ 1 := ht.trans (min_le_left _ _)
  have small : τ^δ ≤ r := calc
    τ^δ ≤ (r^(1/δ))^δ :=
      Real.rpow_le_rpow hτ.le (ht.trans (min_le_right _ _)) hδ.le
    _ = r := by rw [← Real.rpow_mul hr.le, one_div_mul_cancel hδ.ne', Real.rpow_one]
  have pairing (u v : V) (s x y : ℝ) (hu : ‖u‖ ≤ M*τ^s)
      (h₁u : ‖J.symm u‖ ≤ M*τ^x) (h₁v : ‖J.symm v‖ ≤ M*τ^y)
      (weight : 2+δ ≤ s*(1-ε)+x*ε+y) :
      |b u v z| + |b v u z| ≤ K*τ^2*r*‖J.symm z‖ := by
    have mass := Real.rpow_le_rpow (norm_nonneg u) hu hε₁
    have energy := Real.rpow_le_rpow (norm_nonneg (J.symm u)) h₁u hε
    calc
      |b u v z| + |b v u z| ≤ Q*‖u‖^(1-ε)*‖J.symm u‖^ε*‖J.symm v‖*‖J.symm z‖ :=
        product u v z
      _ ≤ Q*(M*τ^s)^(1-ε)*(M*τ^x)^ε*(M*τ^y)*‖J.symm z‖ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul
            (mul_le_mul (mul_le_mul_of_nonneg_left mass hQ) energy
              (Real.rpow_nonneg (norm_nonneg _) _) (by positivity))
            h₁v (norm_nonneg _) (by positivity))
          (norm_nonneg _)
      _ = K*τ^(s*(1-ε)+x*ε+y)*‖J.symm z‖ := by
        rw [Real.mul_rpow hM (Real.rpow_nonneg hτ.le _),
          Real.mul_rpow hM (Real.rpow_nonneg hτ.le _),
          ← Real.rpow_mul hτ.le, ← Real.rpow_mul hτ.le]
        calc
          _ = Q*(M^(1-ε)*M^ε)*M*(τ^(s*(1-ε))*τ^(x*ε)*τ^y)*‖J.symm z‖ := by ring
          _ = _ := by
            rw [← Real.rpow_add_of_nonneg hM hε₁ hε, sub_add_cancel, Real.rpow_one,
              ← Real.rpow_add hτ, ← Real.rpow_add hτ]
            dsimp only [K]
            ring
      _ ≤ K*τ^(2+δ)*‖J.symm z‖ := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hτ hτ₁ weight) hK) (norm_nonneg _)
      _ ≤ K*τ^2*r*‖J.symm z‖ := by
        rw [Real.rpow_add hτ, Real.rpow_two]
        have := mul_le_mul_of_nonneg_left small (show 0 ≤ K*τ^2 by positivity)
        simpa only [mul_assoc] using (mul_le_mul_of_nonneg_right this (norm_nonneg (J.symm z)))
  have ha' : ‖J.symm a‖ ≤ M*τ^(0:ℝ) := by simpa using h₁a
  have hc' : ‖c‖ ≤ M*τ^(2:ℝ) := by simpa [Real.rpow_two] using hc
  have gapA : 2+δ ≤ (2+μ)*(1-ε) := by
    have h := min_le_left p q
    change δ ≤ (2+μ)*(1-ε)-2 at h
    nlinarith only [h]
  have gapC : 2+δ ≤ 2*(1-ε)+α*ε+α := by
    have h := min_le_right p q
    change δ ≤ 2*(1-ε)+α*ε+α-2 at h
    nlinarith only [h]
  have aa := pairing a a (2+μ) 0 0 ha ha' ha' (by simpa using gapA)
  have ac := pairing a c (2+μ) 0 α ha ha' h₁c (by
    simpa using gapA.trans (le_add_of_nonneg_right hα))
  have cc := pairing c c 2 α α hc' h₁c h₁c gapC
  have expansion : b (a+c) (a+c) z = (b a a z+b a c z)+(b c a z+b c c z) := by
    simp only [map_add, LinearMap.add_apply]
    ring
  calc
    |b (a+c) (a+c) z| ≤ |b a a z|+(|b a c z|+|b c a z|)+|b c c z| := by
      rw [expansion]
      linarith only [abs_add_le (b a a z+b a c z) (b c a z+b c c z),
        abs_add_le (b a a z) (b a c z), abs_add_le (b c a z) (b c c z)]
    _ ≤ 3*K*r*(τ^2*‖J.symm z‖) := by
      nlinarith only [aa, ac, cc, abs_nonneg (b a a z), abs_nonneg (b c c z)]
    _ ≤ τ^2*‖J.symm z‖ := by
      have coeff : 3*K*r ≤ 1 := by
        dsimp only [r]
        rw [← div_eq_mul_inv]
        exact (div_le_iff₀ (show 0 < 3*(K+1) by positivity)).2 (by linarith)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right coeff
        (show 0 ≤ τ^2*‖J.symm z‖ by positivity)

end CNSAV
