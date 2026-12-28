import CNSAV.RoughProjection

/-! Upper bound via a smooth solenoidal comparison. The mass projection acts
on the original datum. Only the comparison is capped, never the numerical data. -/

namespace CNSAV.Rough
open scoped RealInnerProductSpace
noncomputable section

variable {X E H V : Type}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {inc : X →L[ℝ] E} {B : X →L[ℝ] X →L[ℝ] StrongDual ℝ X}
  {u v : X} {w : ℕ → X} {K h : ℝ} {J : H ≃L[ℝ] V} {mass : V →ₗᵢ[ℝ] E}
  {energy : H →ₗᵢ[ℝ] X} {b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H}

/-- Transpose the divergence correction onto the differentiated velocity factor.
Only the diagonal of this trilinear form needs to agree with convection.
The product bound combines Ladyzhenskaya with the elementwise gradient inverse
estimate. The derivative falls on a discrete field, the first factor can be in X. -/
structure ProductTests (inc : X →L[ℝ] E) (B : X →L[ℝ] X →L[ℝ] StrongDual ℝ X)
    (T : X →ₗ[ℝ] X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (energy : H →ₗᵢ[ℝ] X) (K h : ℝ) : Prop where
  /-- The two trilinear forms give the same quadratic load. -/
  diagonal : ∀ x z, B x x z = T x x z
  /-- Squared L⁴–L⁴–L² estimate after applying the gradient inverse inequality. -/
  mixed : ∀ x y z, (T x (energy y) z)^2 ≤
    K * (‖inc x‖ / h) * ‖x‖ * ‖energy y‖^2 * ‖inc z‖^2

/-- Compare the projection of u to v using an approximant a to v. Both the
smoothing error and the Stokes projection mass error are of size h times r. -/
theorem compare_projection (A : Approximation inc B u w K h J mass energy b)
    (hk : 0 ≤ K) (hh : 0 < h) {r : ℝ}
    (tail : ‖inc (u - v)‖ ≤ h * r) (a : H)
    (l2 : ‖inc v - mass (J a)‖ ≤ h * r) (h1 : ‖energy a - v‖ ≤ r) :
    let p := energy (energyProjection J mass (inc u))
    ‖inc (p - v)‖ / h ≤ 3 * r ∧ ‖p - v‖ ≤ (2 * K + 1) * r := by
  let q := energyProjection J mass (inc u)
  have bound : ‖J (q - a)‖ ≤ 2 * (h * r) := by
    rw [map_sub] at tail
    apply (projection_mass_error J mass (inc u) a).trans
    exact (norm_sub_le_norm_sub_add_norm_sub (inc u) (inc v) (mass (J a))).trans
      ((add_le_add tail l2).trans_eq (by ring))
  have inv := A.inverse (J (q - a))
  rw [energyNorm, ContinuousLinearEquiv.symm_apply_apply] at inv
  constructor
  · rw [map_sub, A.commute, div_le_iff₀ hh]
    apply (norm_sub_le_norm_sub_add_norm_sub (mass (J q)) (mass (J a)) (inc v)).trans
    rw [← map_sub, ← map_sub, mass.norm_map, norm_sub_rev (mass (J a))]
    exact (add_le_add bound l2).trans_eq (by ring)
  · apply (norm_sub_le_norm_sub_add_norm_sub (energy q) (energy a) v).trans
    rw [← map_sub, energy.norm_map]
    apply (add_le_add (inv.trans (mul_le_mul_of_nonneg_left bound (div_nonneg hk hh.le))) h1).trans_eq
    field_simp

/-- Constant in the fixed-datum squared-load estimate. K is the uniform spatial
constant, M controls the cap comparison and the smooth test bounds. -/
def fixedConstant (K M : ℝ) : ℝ :=
  3 * (K * (3*M) * ((2*K+1)*M) * (K*(1+K))^2 + (M * ((2*K+1)*M))^2 + M)

private theorem three_sq (x y z : ℝ) :
    (x+y+z)^2 ≤ 3 * (x^2+y^2+z^2) := by
  nlinarith only [sq_nonneg (x-y), sq_nonneg (y-z), sq_nonneg (x-z)]

/-- Test the actual projected load against itself. The rough remainder is
placed in L⁴ and the capped velocity in L∞. For Z = L^(1/3), d = L^(-2/3),
the error terms are uniformly bounded and the smooth term costs O(Z). -/
theorem cap_transfer (A : Approximation inc B u w K h J mass energy b)
    {T : X →ₗ[ℝ] X →ₗ[ℝ] X →ₗ[ℝ] ℝ} (P : ProductTests inc B T energy K h)
    (hk : 0 ≤ K) (hh : 0 < h) {M Z d : ℝ} (hm : 0 ≤ M)
    (hz : 1 ≤ Z) (hd : 0 ≤ d) (small : Z * d ≤ 1)
    (tail : ‖inc (u - v)‖ ≤ h * (M * d))
    (approx : ∃ a, ‖inc v - mass (J a)‖ ≤ h * (M * d) ∧ ‖energy a - v‖ ≤ M * d)
    (smooth : ∀ x z, |T v x z| ≤ M * Z * ‖x‖ * ‖inc z‖)
    (self : ∀ z, (T v v z)^2 ≤ M * Z * ‖inc z‖^2) :
    let q := J (energyProjection J mass (inc u))
    ‖convectionOperator J b q q‖^2 ≤ fixedConstant K M * Z := by
  intro q
  let y := energyProjection J mass (inc u)
  let p := energy y
  let e := p - v
  let G := convectionOperator J b q q
  let z := energy (J.symm G)
  have nz : ‖inc z‖ = ‖G‖ := by
    rw [show inc z = mass (J (J.symm G)) from A.commute _, J.apply_symm_apply, mass.norm_map]
  have hp : ‖p‖ ≤ K * (1+K) := (projected_datum A hk hh).1
  obtain ⟨a, ha, hb⟩ := approx
  obtain ⟨el, eh⟩ := compare_projection A hk hh tail a ha hb
  have d1 : d ≤ 1 := (le_mul_of_one_le_left hd hz).trans small
  have z0 : 0 ≤ Z := zero_le_one.trans hz
  have em : ‖inc e‖ / h ≤ 3 * M :=
    el.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hm d1) (by norm_num))
  have en : ‖e‖ ≤ (2*K+1)*M :=
    eh.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hm d1) (by positivity))
  have h₁ : (T e p z)^2 ≤ K * (3*M) * ((2*K+1)*M) * (K*(1+K))^2 * (Z * ‖G‖^2) := by
    apply (P.mixed e y z).trans
    rw [nz]
    apply mul_le_mul _ (le_mul_of_one_le_left (sq_nonneg _) hz) (sq_nonneg _) (by positivity)
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left em hk) en (norm_nonneg _)
      (by positivity)) (pow_le_pow_left₀ (norm_nonneg _) hp 2) (sq_nonneg _) (by positivity)
  have h₂ : (T v e z)^2 ≤ (M*((2*K+1)*M))^2 * (Z * ‖G‖^2) := by
    have et : Z * ‖e‖ ≤ (2*K+1)*M := by
      apply (mul_le_mul_of_nonneg_left eh z0).trans
      calc
        _ = ((2*K+1)*M)*(Z*d) := by ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) small
    have s := smooth e z
    rw [nz, mul_assoc M Z] at s
    have st := s.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left et hm) (norm_nonneg _))
    rw [← sq_abs]
    apply (pow_le_pow_left₀ (abs_nonneg _) st 2).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sq_nonneg _) hz) (sq_nonneg _)
  have h₃ := self z
  rw [nz, mul_assoc] at h₃
  have eq : ‖G‖^2 = T e p z + T v e z + T v v z := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪convectionOperator J b (J y) (J y), G⟫ = _
    rw [test_convectionOperator, J.symm_apply_apply, A.restrict, P.diagonal]
    change T p p z = _
    simp only [e, map_sub, LinearMap.sub_apply]
    ring
  change ‖G‖^2 ≤ _
  have h : (‖G‖^2)^2 ≤ fixedConstant K M * Z * ‖G‖^2 := by
    conv_lhs => rw [eq]
    apply (three_sq _ _ _).trans
    apply (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁ h₂) h₃)
      (by norm_num : (0:ℝ) ≤ 3)).trans_eq
    unfold fixedConstant
    ring
  by_cases zero : ‖G‖^2 = 0
  · rw [zero]
    unfold fixedConstant
    positivity
  exact le_of_mul_le_mul_right (by simpa only [sq (‖G‖^2)] using h)
    (lt_of_le_of_ne (sq_nonneg _) (Ne.symm zero))

end
end CNSAV.Rough
