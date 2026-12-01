import CNSAV.HistoryEstimate
import CNSAV.SpatialAssembly

/-! Numerical-history controls for conforming mixed spaces. -/
namespace CNSAV
open scoped RealInnerProductSpace

/-- For the exact and numerical predictors `X,Y`, integration by parts
moves the derivative off their difference. The resulting coefficient uses
the maximum and gradient L⁴ norms of both histories. The divergence of
`Y` is retained through the mixed-space Hölder bound. -/
theorem mixed_history_difference {H V : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (J : H ≃L[ℝ] V)
    (b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (l4 g4 linf : V → ℝ)
    (adv div : V → V → V → ℝ) {C : ℝ} (hc : 0 ≤ C)
    (pair : AdvectivePairings (energyNorm J) l4 g4 linf adv div)
    (emb : ∀ z, l4 z ≤ C*energyNorm J z)
    (hn : ∀ v, 0 ≤ g4 v ∧ 0 ≤ linf v)
    (skew : ∀ a v z, b a v z=(adv a v z-adv a z v)/2) (X Y z : V) :
    |(b X X-b Y Y) z| ≤ ((1+C)*(linf X+g4 X+linf Y+g4 Y))*‖X-Y‖*energyNorm J z := by
  let d := X-Y
  have split : (b X X-b Y Y) z=b d X z+b Y d z := by
    dsimp [d]; simp only [map_sub,LinearMap.sub_apply]; ring
  have id : b Y d z= -adv Y z d-div Y z d/2 := by rw [skew]; linarith only [pair.parts Y z d]
  rw [split]
  apply (abs_add_le _ _).trans
  rw [id,skew,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have e := norm_nonneg (J.symm z)
  change 0 ≤ energyNorm J z at e
  have p := abs_sub (-adv Y z d) (div Y z d/2)
  rw [abs_neg,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at p
  have first := mul_le_mul_of_nonneg_left (emb z) (mul_nonneg (norm_nonneg d) (hn X).1)
  have second := mul_le_mul_of_nonneg_left (emb z) (mul_nonneg (hn Y).1 (norm_nonneg d))
  have surplus : 0 ≤ (C*(linf X+linf Y)+g4 X+g4 Y)*‖d‖*energyNorm J z :=
    mul_nonneg (mul_nonneg (add_nonneg (add_nonneg (mul_nonneg hc (add_nonneg (hn X).2 (hn Y).2)) (hn X).1) (hn Y).1) (norm_nonneg _)) e
  change _ ≤ _*‖d‖*_
  nlinarith only [abs_sub (adv d X z) (adv d z X),p,pair.l2_l4_l4 d X z,pair.l2_l2_linf d z X,
    pair.linf_l2_l2 Y z d,pair.div_l4_l4_l2 Y z d,first,second,surplus,
    mul_nonneg (mul_nonneg (hn X).2 (norm_nonneg d)) e,
    mul_nonneg (mul_nonneg hc (mul_nonneg (norm_nonneg d) (hn X).1)) e]

/-- For a mixed velocity `Y`, the Riesz load in the mass norm is bounded
by its energy norm times its maximum and gradient L⁴ norms. Together with
`strong_sums_for_method` this gives the load input for full-history stability. -/
theorem mixed_history_load {H V : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (J : H ≃L[ℝ] V) (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H) (l4 g4 linf : V → ℝ)
    (adv div : V → V → V → ℝ) {C : ℝ} (hc : 0 ≤ C)
    (pair : AdvectivePairings (energyNorm J) l4 g4 linf adv div)
    (emb : ∀ z, l4 z ≤ C*energyNorm J z) (hn : ∀ v, 0 ≤ g4 v ∧ 0 ≤ linf v)
    (skew : ∀ a v z, convectionForm J b a v z=(adv a v z-adv a z v)/2) (Y : V) :
    ‖convectionOperator J b Y Y‖ ≤ (linf Y+C*g4 Y)*energyNorm J Y := by
  have en : 0 ≤ energyNorm J Y := norm_nonneg _
  apply riesz_norm_from_tests _ (mul_nonneg (add_nonneg (hn _).2 (mul_nonneg hc (hn _).1)) en)
  intro z
  rw [convection_pairing,skew]
  have q := (skew_pairing_strong _ _ _ _ _ _ pair Y Y z).1
  linarith only [q,mul_le_mul_of_nonneg_right (emb Y) (mul_nonneg (hn Y).1 (norm_nonneg z))]

end CNSAV
