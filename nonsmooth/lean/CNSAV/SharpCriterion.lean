import CNSAV.SharpBall
import CNSAV.SharpStrong

/-! Sharp logarithmic mesh criterion. The strong sums may have a different
bound for each datum. Projection and the convection operator vary with the mesh. -/

namespace CNSAV.Rough
noncomputable section

/-- Transfer the two load estimates to the supremum of the strong sums.
The lower witness may depend on the mesh. The constants in the conclusion
depend only on the four comparison constants. -/
theorem ball_strong_order {X : Type} [NormedAddCommGroup X] (W G : X → ℝ)
    {δ L c C a A : ℝ} (hδ : 0 ≤ δ) (hL : 0 ≤ L) (ha : 0 < a) (hA : 0 < A)
    (lower : ∃ x, ‖x‖ ≤ 1 ∧ c * L ≤ G x)
    (upper : ∀ x, ‖x‖ ≤ 1 → G x ≤ C * L)
    (compare : ∀ x, ‖x‖ ≤ 1 → a * (1 + δ * G x) ≤ W x ∧ W x ≤ A * (1 + δ * G x)) :
    let worst := sSup (W '' {x | ‖x‖ ≤ 1})
    a * min 1 c * (1 + δ * L) ≤ worst ∧ worst ≤ A * max 1 C * (1 + δ * L) := by
  let S := W '' {x | ‖x‖ ≤ 1}
  have p := mul_nonneg hδ hL
  have ub : ∀ y ∈ S, y ≤ A * max 1 C * (1 + δ * L) := by
    rintro _ ⟨x, hx, rfl⟩
    have hi := mul_le_mul_of_nonneg_left (upper x hx) hδ
    have hmax := mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) C) p
    rw [mul_assoc A]
    apply (compare x hx).2.trans
    apply mul_le_mul_of_nonneg_left _ hA.le
    linarith only [hi, hmax, le_max_left (1:ℝ) C]
  obtain ⟨x, hx, lo⟩ := lower
  have mem : W x ∈ S := ⟨x, hx, rfl⟩
  refine ⟨le_trans ?_ (le_csSup ⟨_, ub⟩ mem), csSup_le ⟨_, mem⟩ ub⟩
  apply le_trans _ (compare x hx).1
  rw [mul_assoc a]
  apply mul_le_mul_of_nonneg_left _ ha.le
  linarith only [mul_le_mul_of_nonneg_left lo hδ, min_le_left (1:ℝ) c,
    mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) c) p]

/-- On the tail of an admissible mesh family, bounded δ log(1/h), a uniform
unit-ball bound on the strong sums, and bounded sums for every fixed datum in
the unit ball are equivalent. The load bounds are those of sharp_ball_lower
and sharp_ball_upper, and compare is the two-sided estimate of graded_strong_bounds. -/
theorem strong_mesh_criterion {ι : Type*} {X E : Type}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : Submodule ℝ X) [CompleteSpace U] (inc : X →L[ℝ] E)
    (H V : ι → Type)
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
    [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
    [∀ i, CompleteSpace (V i)]
    (J : ∀ i, H i ≃L[ℝ] V i) (mass : ∀ i, V i →ₗᵢ[ℝ] E)
    (b : ∀ i, H i →L[ℝ] H i →L[ℝ] StrongDual ℝ (H i))
    (δ h : ι → ℝ) (W : ι → U → ℝ) {c C a A : ℝ}
    (hc : 0 < c) (hC : 0 < C) (ha : 0 < a) (hA : 0 < A) (hδ : ∀ i, 0 ≤ δ i)
    (lower : ∀ i, ∃ u : U, ‖u‖ ≤ 1 ∧
      c * Real.log (1 / h i) ≤ ‖ballLoad inc (J i) (mass i) (b i) (u : X)‖ ^ 2)
    (upper : ∀ i (u : U), ‖u‖ ≤ 1 →
      ‖ballLoad inc (J i) (mass i) (b i) (u : X)‖ ^ 2 ≤ C * Real.log (1 / h i))
    (compare : ∀ i (u : U), ‖u‖ ≤ 1 →
      let I := δ i * ‖ballLoad inc (J i) (mass i) (b i) (u : X)‖ ^ 2
      a * (1 + I) ≤ W i u ∧ W i u ≤ A * (1 + I)) :
    let scaleBound := ∃ M : ℝ, ∀ i, δ i * Real.log (1 / h i) ≤ M
    let uniform := ∃ M : ℝ, ∀ i (u : U), ‖u‖ ≤ 1 → W i u ≤ M
    let pointwise := ∀ u : U, ‖u‖ ≤ 1 → ∃ M : ℝ, ∀ i, W i u ≤ M
    (scaleBound ↔ uniform) ∧ (uniform ↔ pointwise) := by
  intro scaleBound uniform pointwise
  have su : scaleBound → uniform := by
    rintro ⟨M, hM⟩
    refine ⟨A * (1 + C*M), fun i u hu => (compare i u hu).2.trans ?_⟩
    apply mul_le_mul_of_nonneg_left _ hA.le
    apply add_le_add le_rfl
    apply (mul_le_mul_of_nonneg_left (upper i u hu) (hδ i)).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hM i) hC.le
  have up : uniform → pointwise := by
    rintro ⟨M, hM⟩ u hu
    exact ⟨M, fun i => hM i u hu⟩
  have ps : pointwise → scaleBound := by
    intro pw
    apply weighted_mesh_log_bounded U inc H V J mass b δ h hc hδ lower
    intro u
    let r := (1 + ‖u‖)⁻¹
    have hr : 0 < r := by unfold r; positivity
    have hu : ‖r • u‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      dsimp only [r]
      rw [inv_mul_eq_div, div_le_iff₀ (by positivity)]
      linarith
    obtain ⟨M, hM⟩ := pw (r • u) hu
    refine ⟨M / (a * r^4), fun i => (le_div_iff₀ (by positivity)).mpr ?_⟩
    have hi := (compare i (r • u) hu).1.trans (hM i)
    rw [Submodule.coe_smul_of_tower, ballLoad_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _)] at hi
    linarith only [hi, ha]
  exact ⟨⟨su, ps.comp up⟩, ⟨up, su.comp ps⟩⟩

end
end CNSAV.Rough
