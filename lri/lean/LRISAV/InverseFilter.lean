import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Fixed positive-time convergence of the two spectral filters in Appendix A,
including the zero eigenvalue on the complement of the Galerkin space. -/

namespace LRISAV
open Filter Set Topology

/-- The Stokes semigroup multiplier, written as a function of an inverse
Stokes eigenvalue `x` and extended by zero at the origin. -/
noncomputable def inverseHeat (τ x : ℝ) : ℝ := expNegInvGlue (x / τ)

/-- The multiplier of the Stokes generator times its semigroup on the
same inverse spectrum, with value zero at a spectral zero. -/
noncomputable def inverseHeatGraph (τ x : ℝ) : ℝ := x⁻¹ * inverseHeat τ x

/-- The two positive-spectrum multipliers agree with the exponential
formulas used in Appendix A. Both have value zero at the origin. -/
theorem inverse_heat_values {τ x : ℝ} (ht : 0 < τ) (hx : 0 < x) :
    inverseHeat τ x = Real.exp (-τ / x) ∧
    inverseHeatGraph τ x = x⁻¹ * Real.exp (-τ / x) ∧
    inverseHeat τ 0 = 0 ∧ inverseHeatGraph τ 0 = 0 := by
  have h : inverseHeat τ x = Real.exp (-τ / x) := by
    simp [inverseHeat, expNegInvGlue, (div_pos hx ht).not_ge, neg_div]
  exact ⟨h, by rw [inverseHeatGraph,h], by simp [inverseHeat], by simp [inverseHeatGraph]⟩

/-- Both inverse-spectrum filters are continuous through zero, including
the graph multiplier whose analytic formula contains a reciprocal. -/
theorem inverse_heat_continuous {τ : ℝ} (ht : 0 < τ) :
    Continuous (inverseHeat τ) ∧ Continuous (inverseHeatGraph τ) := by
  have hf := (expNegInvGlue.contDiff (n := 0)).continuous
  refine ⟨hf.comp (continuous_id.div_const τ), ?_⟩
  have hg : Continuous (fun y : ℝ => y⁻¹ * expNegInvGlue y) := by
    simpa using (expNegInvGlue.contDiff_polynomial_eval_inv_mul (n := 0) Polynomial.X).continuous
  have h := (hg.comp (continuous_id.div_const τ)).div_const τ
  convert h using 1
  funext x
  simp [inverseHeatGraph, inverseHeat, div_eq_mul_inv, mul_inv_rev, ht.ne', mul_comm,
    mul_left_comm]

/-- The inverse Stokes operator reconstructs the heat filter from its
generator-applied filter. The scalar identity holds at zero as well,
which is required for an extended Galerkin operator. -/
theorem inverse_stokes_filter_reconstruction {A : Type*}
    [NormedRing A] [StarRing A] [NormedAlgebra ℝ A]
    [IsometricContinuousFunctionalCalculus ℝ A IsSelfAdjoint] [ContinuousStar A]
    {K : A} {τ : ℝ} (ht : 0 < τ) (hK : IsSelfAdjoint K) :
    K * cfc (inverseHeatGraph τ) K = cfc (inverseHeat τ) K := by
  calc
    _ = cfc id K * cfc (inverseHeatGraph τ) K := by rw [cfc_id ℝ K hK]
    _ = cfc (fun x => x * inverseHeatGraph τ x) K :=
      (cfc_mul id (inverseHeatGraph τ) K continuous_id.continuousOn
        (inverse_heat_continuous ht).2.continuousOn).symm
    _ = _ := by
      apply cfc_congr
      intro x _
      change x * inverseHeatGraph τ x = inverseHeat τ x
      by_cases hx : x = 0
      · simp [hx, inverseHeat]
      · rw [inverseHeatGraph, ← mul_assoc, mul_inv_cancel₀ hx, one_mul]

/-- The inverse-spectrum heat filter has operator norm at most one for
a nonnegative spectrum and a positive step. -/
theorem inverse_stokes_filter_contraction {A : Type*}
    [NormedRing A] [StarRing A] [NormedAlgebra ℝ A]
    [IsometricContinuousFunctionalCalculus ℝ A IsSelfAdjoint]
    {K : A} {τ : ℝ} (ht : 0 < τ) (hs : ∀ x ∈ spectrum ℝ K, 0 ≤ x) :
    ‖cfc (inverseHeat τ) K‖ ≤ 1 := by
  apply norm_cfc_le zero_le_one
  intro x hx
  rcases (hs x hx).eq_or_lt with hzero | hpos
  · simp [← hzero, inverseHeat]
  · rw [(inverse_heat_values ht hpos).1, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) hpos.le)

/-- If Galerkin inverse operators converge in norm and their self-adjoint
spectra lie in a common compact interval, both continuous functional
calculi converge in norm for every fixed positive step. -/
theorem inverse_stokes_filters_tendsto {A I : Type*} [NormedRing A] [StarRing A]
    [NormedAlgebra ℝ A] [IsometricContinuousFunctionalCalculus ℝ A IsSelfAdjoint]
    [ContinuousStar A] {l : Filter I} {K : I → A} {K₀ : A} {M τ : ℝ}
    (ht : 0 < τ) (h : Tendsto K l (𝓝 K₀)) (hK : ∀ᶠ i in l, IsSelfAdjoint (K i))
    (h₀ : IsSelfAdjoint K₀) (hs : ∀ᶠ i in l, spectrum ℝ (K i) ⊆ Icc 0 M)
    (hs₀ : spectrum ℝ K₀ ⊆ Icc 0 M) :
    Tendsto (fun i => cfc (inverseHeat τ) (K i)) l (𝓝 (cfc (inverseHeat τ) K₀)) ∧
    Tendsto (fun i => cfc (inverseHeatGraph τ) (K i)) l (𝓝 (cfc (inverseHeatGraph τ) K₀)) := by
  obtain ⟨hc, hg⟩ := inverse_heat_continuous ht
  exact ⟨h.cfc isCompact_Icc _ hs hK hs₀ h₀ hc.continuousOn,
    h.cfc isCompact_Icc _ hs hK hs₀ h₀ hg.continuousOn⟩

end LRISAV
