import CNSAV.RoughFailure
import CNSAV.SharpBlock
import CNSAV.SharpMoment
import CNSAV.SharpUniform
import CNSAV.BandBasis

/-! The full logarithm is attained when the solenoidal initial datum is allowed
to vary in a bounded energy ball. The discrete load and the mass projection
are the same as in the fixed-datum result. -/

namespace CNSAV.Rough
open Filter
open scoped Topology RealInnerProductSpace
noncomputable section

variable {X E H V : Type}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The first convection load in mass coordinates for the orthogonally projected datum. -/
def ballLoad (inc : X →L[ℝ] E) (J : H ≃L[ℝ] V) (mass : V →ₗᵢ[ℝ] E)
    (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H) (u : X) : V :=
  let p := J (energyProjection J mass (inc u))
  convectionOperator J b p p

/-- Scaling the datum multiplies its initial convection load by the squared scale. -/
theorem ballLoad_smul (inc : X →L[ℝ] E) (J : H ≃L[ℝ] V) (mass : V →ₗᵢ[ℝ] E)
    (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H) (s : ℝ) (u : X) :
    ballLoad inc J mass b (s • u) = s ^ 2 • ballLoad inc J mass b u := by
  simp only [ballLoad, energyProjection, ContinuousLinearEquiv.apply_symm_apply, map_smul,
    ContinuousLinearMap.smul_apply, smul_smul, pow_two]

/-- Both arguments of the continuous bilinear convection map are first projected
in the mass norm. Embedding the result into the ambient mass space supplies a
common codomain across spatial meshes. -/
def massBallLoad (inc : X →L[ℝ] E) (J : H ≃L[ℝ] V) (mass : V →ₗᵢ[ℝ] E)
    (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H) : X →L[ℝ] X →L[ℝ] E :=
  let project := mass.toContinuousLinearMap.adjoint.comp inc
  ((ContinuousLinearMap.compL ℝ V V E mass.toContinuousLinearMap).comp
    (convectionOperator J b)).bilinearComp project project

/-- The diagonal of the ambient-space bilinear map is the first discrete
load embedded isometrically in that space. -/
theorem massBallLoad_diagonal (inc : X →L[ℝ] E) (J : H ≃L[ℝ] V) (mass : V →ₗᵢ[ℝ] E)
    (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H) (u : X) :
    massBallLoad inc J mass b u u = mass (ballLoad inc J mass b u) := by
  simp [massBallLoad, ballLoad, energyProjection]

/-- The annular profiles attain the full logarithm on all sufficiently fine meshes.
The polar energy identity for each datum and the single reference integral
give a common normalization K via `band_gradient_bound`. The lower constant
and mesh threshold precede the discrete spaces and operators. -/
theorem sharp_ball_lower {K : ℝ} (hK : 1 ≤ K) (U : Submodule ℝ X)
    (inc : X →L[ℝ] E) (B : X →L[ℝ] X →L[ℝ] StrongDual ℝ X)
    (u w : ℕ → X)
    (reference : bandGradientBound 1 ≤ K^2)
    (datum : ∀ m, 2 ≤ m → u m ∈ U ∧ ‖u m‖^2 = bandGradientEnergy m)
    (orthogonal : Pairwise fun i j => ⟪inc (w i), inc (w j)⟫ = 0)
    (testMass : ∀ j, ‖inc (w j)‖ ^ 2 = annulusMass)
    (polar : ∀ m, 2 ≤ m → ∀ j ∈ Finset.Ico m (m + m),
      B (u m) (u m) (w j) = bandMoment bandCutoff m j)
    (bounded : ∀ x y z, |B x y z| ≤ K * ‖x‖ * ‖y‖ * ‖z‖)
    (smooth : ∀ j x y, |B x y (w j)| + |B y x (w j)| ≤
      K * Real.exp (2 * (j : ℝ)) * ‖inc x‖ * ‖y‖) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ),
      ∀ {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
        (J : H ≃L[ℝ] V) (mass : V →ₗᵢ[ℝ] E) (energy : H →ₗᵢ[ℝ] X)
        (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H),
        Approximation inc B (u (blockIndex h)) w K h J mass energy b →
        ∃ z ∈ U, ‖z‖ ≤ 1 ∧ c * Real.log (1 / h) ≤ ‖ballLoad inc J mass b z‖ ^ 2 := by
  have hk : 0 < K := zero_lt_one.trans_le hK
  have transferNonneg : 0 ≤ transferConstant K := by unfold transferConstant; positivity
  have momentPos : 0 < Real.pi * ∫ x in (0 : ℝ)..1, bump x := mul_pos Real.pi_pos bump_mass
  obtain ⟨a, ha, lower⟩ := sharp_block scale_pos transferNonneg momentPos
  refine ⟨a / K ^ 4, by positivity, ?_⟩
  filter_upwards [lower, self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)]
    with h hlow hh
  intro H V _ _ _ _ _ J mass energy b approx
  let m := blockIndex h
  have hm : 2 ≤ m := hlow.1
  obtain ⟨mem, radial⟩ := datum m hm
  have normU := le_of_sq_le_sq (radial.le.trans ((band_gradient_bound hm).trans reference)) hk.le
  let load := ballLoad inc J mass b (u m)
  have loadLower : a * Real.log (1 / h) ≤ ‖load‖ ^ 2 := by
    rw [← mass.norm_map load]
    refine hlow.2 (fun j => scale⁻¹ • inc (w j)) (mass load)
      (fun j => B (u m) (u m) (w j)) (normalized_tests testMass orthogonal) ?_ ?_
    · intro j hj
      dsimp only
      rw [polar m hm j hj]
      exact band_moment_lower bandCutoff band_cutoff_linear m hm j hj
    · intro j
      rw [real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ scale_pos.ne', one_mul]
      exact pairing_error approx hk.le hh normU bounded smooth j
  refine ⟨K⁻¹ • u m, U.smul_mem _ mem, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk)]
    exact (mul_le_mul_of_nonneg_left normU (inv_nonneg.mpr hk.le)).trans_eq (inv_mul_cancel₀ hk.ne')
  · rw [ballLoad_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    change a / K ^ 4 * Real.log (1 / h) ≤ (K⁻¹ ^ 2 * ‖load‖) ^ 2
    calc
      _ = K⁻¹ ^ 4 * (a * Real.log (1 / h)) := by
        rw [inv_pow, div_eq_mul_inv]
        ring
      _ ≤ K⁻¹ ^ 4 * ‖load‖ ^ 2 := mul_le_mul_of_nonneg_left loadLower (by positivity)
      _ = _ := by ring

/-- The spectral maximum-norm estimate bounds the same initial load over
the whole unit ball. The constant depends only on the uniform spatial
constants and the energy stability of the initial projection. -/
theorem sharp_ball_upper {C P : ℝ} (hC : 1 ≤ C) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ),
      ∀ {X E H V : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
        [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
        [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
        (inc : X →L[ℝ] E) (J : H ≃L[ℝ] V) (mass : V →ₗᵢ[ℝ] E)
        (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H) (supNorm : Seminorm ℝ V),
        (∀ v, ‖v‖ ≤ C * ‖J.symm v‖) →
        (∀ v, ‖J.symm v‖ ≤ (C / h) * ‖v‖) →
        (∀ v, supNorm v ≤ C * Real.sqrt (‖v‖ * ‖stokesOperator J v‖)) →
        (∀ v, ‖convectionOperator J b v v‖ ≤ 2 * supNorm v * ‖J.symm v‖) →
        ∀ u : X, ‖energyProjection J mass (inc u)‖ ≤ P →
        ‖ballLoad inc J mass b u‖ ^ 2 ≤ A * Real.log (1 / h) := by
  have logConstNonneg : 0 ≤ stokesMeshLogConstant C := by
    unfold stokesMeshLogConstant
    have logC := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hC
    positivity
  let Dh := fun h : ℝ => Real.log (1 / h)
  have hD : Tendsto Dh (𝓝[>] (0 : ℝ)) atTop := by
    simpa only [Dh, one_div, Function.comp_def] using
      Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  refine ⟨1 + 8 * stokesMeshLogConstant C * P ^ 4, by positivity, ?_⟩
  filter_upwards [hD.eventually_ge_atTop 1,
    self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with h hlarge hh
  intro X E H V _ _ _ _ _ _ _ _ _ _ _ _ inc J mass b supNorm poincare inverse agmon bound u proj
  have hp : 0 < h := hh
  have eqLog : Dh h = -Real.log h := by simp [Dh, one_div, Real.log_inv]
  have logAbs : |Real.log h| = Dh h := by
    rw [eqLog, abs_of_nonpos (by linarith [hlarge])]
  let p := J (energyProjection J mass (inc u))
  have energyBound : ‖J.symm p‖ ≤ P := by
    simpa only [p, ContinuousLinearEquiv.symm_apply_apply] using proj
  have startBound : (1 : ℝ) * (1 + |Real.log h|) ≤ 2 * Dh h := by
    rw [logAbs]
    linarith
  have rate := stokes_weighted_initial_load J supNorm hp hC zero_le_one startBound
    poincare inverse agmon p _ (bound p)
  unfold ballLoad
  calc
    ‖convectionOperator J b p p‖ ^ 2
        ≤ 4 * stokesMeshLogConstant C * (2 * Dh h) * ‖J.symm p‖ ^ 4 := by
      simpa only [one_mul] using rate
    _ ≤ 4 * stokesMeshLogConstant C * (2 * Dh h) * P ^ 4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) energyBound 4)
        (by have : 0 ≤ Dh h := zero_le_one.trans hlarge; positivity)
    _ ≤ (1 + 8 * stokesMeshLogConstant C * P ^ 4) * Real.log (1 / h) := by
      change _ ≤ (1 + 8 * stokesMeshLogConstant C * P ^ 4) * Dh h
      linarith only [hlarge]

/-- Apply uniform boundedness to the actual discrete loads of a mesh family.
If each fixed datum yields a bounded weighted load and the unit-ball lower
bound holds with a common constant, the weighted mesh logarithm is bounded. -/
theorem weighted_mesh_log_bounded {ι : Type*} (U : Submodule ℝ X) [CompleteSpace U]
    (inc : X →L[ℝ] E) (H V : ι → Type)
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
    [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
    [∀ i, CompleteSpace (V i)]
    (J : ∀ i, H i ≃L[ℝ] V i) (mass : ∀ i, V i →ₗᵢ[ℝ] E)
    (b : ∀ i, H i →L[ℝ] H i →L[ℝ] StrongDual ℝ (H i))
    (δ h : ι → ℝ) {c : ℝ} (hc : 0 < c) (hδ : ∀ i, 0 ≤ δ i)
    (lower : ∀ i, ∃ u : U, ‖u‖ ≤ 1 ∧
      c * Real.log (1 / h i) ≤ ‖ballLoad inc (J i) (mass i) (b i) (u : X)‖ ^ 2)
    (pointwise : ∀ u : U, ∃ B : ℝ, ∀ i,
      δ i * ‖ballLoad inc (J i) (mass i) (b i) (u : X)‖ ^ 2 ≤ B) :
    ∃ B : ℝ, ∀ i, δ i * Real.log (1 / h i) ≤ B := by
  let Q (i : ι) : U →L[ℝ] U →L[ℝ] E :=
    (massBallLoad inc (J i) (mass i) (b i)).bilinearComp U.subtypeL U.subtypeL
  have normQ (i : ι) (u : U) :
      ‖Q i u u‖ = ‖ballLoad inc (J i) (mass i) (b i) (u : X)‖ := by
    simp [Q, massBallLoad_diagonal]
  apply weighted_scale_bounded Q δ (fun i => Real.log (1 / h i)) hc hδ
  · simpa only [normQ] using lower
  · simpa only [normQ] using pointwise

end
end CNSAV.Rough
