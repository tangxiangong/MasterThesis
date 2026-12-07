import LRISAV.Complexification
import LRISAV.ScalarInversion
import LRISAV.Spatial

/-! Transfer the complex Stokes contour estimate back to the real mass space. -/

namespace LRISAV

open MeasureTheory Set
open scoped Topology

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private noncomputable def integratedInverseSymbol (t μ : ℝ) : ℝ :=
  μ - inverseHeat t μ * μ

private noncomputable def laplaceNormalization : ℂ := 2 * (Real.pi : ℂ) * Complex.I

private theorem laplaceNormalization_norm : ‖laplaceNormalization‖ = 2 * Real.pi := by
  unfold laplaceNormalization
  have h2 : ‖(2 : ℂ)‖ = 2 := by
    change ‖Complex.ofReal (2 : ℝ)‖ = 2
    rw [Complex.norm_real]
    norm_num
  rw [norm_mul, norm_mul, Complex.norm_I, mul_one, h2, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]

private theorem integrated_symbol_continuous {t : ℝ} (ht : 0 < t) :
    Continuous (integratedInverseSymbol t) :=
  continuous_id.sub ((inverse_heat_continuous ht).1.mul continuous_id)

private theorem integratedStokes_complexify (b : HilbertBasis ι ℝ H)
    (K : H →L[ℝ] H) {t : ℝ} (ht : 0 < t) (hp : K.IsPositive) :
    complexifyOperator b (integratedStokes K (realOperatorCfc b (inverseHeat t) K)) =
      cfc (integratedInverseSymbol t) (complexifyOperator b K) := by
  let Q := complexifyOperator b K
  have hQ : IsSelfAdjoint Q := (complexifyOperator_positive b hp).isSelfAdjoint
  change complexifyOperatorHom b (K - realOperatorCfc b (inverseHeat t) K * K) = _
  rw [map_sub, map_mul]
  change Q - complexifyOperator b (realOperatorCfc b (inverseHeat t) K) * Q = _
  rw [complexify_realOperatorCfc]
  change Q - cfc (inverseHeat t) Q * Q = _
  symm
  change cfc (fun μ : ℝ => μ - inverseHeat t μ * μ) Q =
    Q - cfc (inverseHeat t) Q * Q
  have hsub : cfc (fun μ : ℝ => μ - inverseHeat t μ * μ) Q =
      cfc id Q - cfc (fun μ => inverseHeat t μ * μ) Q :=
    cfc_sub id (fun μ => inverseHeat t μ * μ) Q continuous_id.continuousOn
      (((inverse_heat_continuous ht).1.mul continuous_id).continuousOn)
  have hmul : cfc (fun μ => inverseHeat t μ * μ) Q =
      cfc (inverseHeat t) Q * cfc id Q :=
    cfc_mul (inverseHeat t) id Q (inverse_heat_continuous ht).1.continuousOn
      continuous_id.continuousOn
  rw [hsub, hmul, cfc_id ℝ Q hQ]

private theorem normalized_real_integrated_contour (b : HilbertBasis ι ℝ H)
    (K : H →L[ℝ] H) (hp : K.IsPositive) {t θ : ℝ} (ht : 0 < t)
    (hθ₁ : Real.pi / 2 < θ) (hθ₂ : θ < Real.pi)
    (hscalar : ∀ μ : ℝ, 0 ≤ μ →
      -(∫ r in Ioi (1 : ℝ), rayWeight r (-θ) * ((μ : ℂ) / (1 + sectorPoint t r (-θ) * μ))) +
        (∫ a in Icc (-θ) θ, arcWeight a * ((μ : ℂ) / (1 + sectorPoint t 1 a * μ))) +
        (∫ r in Ioi (1 : ℝ), rayWeight r θ * ((μ : ℂ) / (1 + sectorPoint t r θ * μ))) =
          laplaceNormalization * (integratedInverseSymbol t μ : ℂ)) :
    scaledStokesContour (complexifyOperator b K) t θ =
      laplaceNormalization • complexifyOperator b
        (integratedStokes K (realOperatorCfc b (inverseHeat t) K)) := by
  let Q := complexifyOperator b K
  have hQ := complexifyOperator_positive b hp
  let g : ℂ → ℂ := fun z => (integratedInverseSymbol t z.re : ℂ)
  have hg : Continuous g := Complex.continuous_ofReal.comp
    ((integrated_symbol_continuous ht).comp Complex.continuous_re)
  let G : C(spectrum ℂ Q, ℂ) :=
    ⟨fun x => g x, hg.comp continuous_subtype_val⟩
  rw [scaled_stokes_contour_formula Q hQ (laplaceNormalization • G) ht hθ₁ hθ₂,
    map_smul, integratedStokes_complexify b K ht hp]
  · rw [cfc_real_eq_complex (integratedInverseSymbol t) hQ.isSelfAdjoint,
      cfc_eq_cfcL hQ.isSelfAdjoint.isStarNormal hg.continuousOn]
    rfl
  · intro x
    have hxReal : (↑(x : ℂ).re : ℂ) = (x : ℂ) :=
      (SpectrumRestricts.real_iff.mp hQ.isSelfAdjoint.spectrumRestricts _ x.prop).symm
    have hμ : (x : ℂ).re ∈ spectrum ℝ Q := by
      apply spectrum.of_algebraMap_mem (S := ℂ)
      change (↑(x : ℂ).re : ℂ) ∈ spectrum ℂ Q
      rw [hxReal]
      exact x.prop
    have hμ₀ : 0 ≤ (x : ℂ).re :=
      spectrum_nonneg_of_nonneg ((ContinuousLinearMap.nonneg_iff_isPositive _).mpr hQ) hμ
    change _ = laplaceNormalization * (integratedInverseSymbol t (x : ℂ).re : ℂ)
    simpa only [hxReal] using hscalar (x : ℂ).re hμ₀

/-- The real operator-norm constant for the integrated Stokes contour.
It includes the scalar inverse Laplace normalization. -/
noncomputable def stokesContourConstant (θ : ℝ) : ℝ :=
  ((1 + Real.cos θ)⁻¹) ^ 2 *
    (2 * (-Real.exp (Real.cos θ) / Real.cos θ) + 2 * θ * Real.exp 1) / (2 * Real.pi)

private theorem real_integrated_stokes_bound_of_inversion (b : HilbertBasis ι ℝ H)
    (Kₕ K : H →L[ℝ] H) (hpₕ : Kₕ.IsPositive) (hp : K.IsPositive) {t θ : ℝ} (ht : 0 < t)
    (hθ₁ : Real.pi / 2 < θ) (hθ₂ : θ < Real.pi)
    (hscalar : ∀ μ : ℝ, 0 ≤ μ →
      -(∫ r in Ioi (1 : ℝ), rayWeight r (-θ) * ((μ : ℂ) / (1 + sectorPoint t r (-θ) * μ))) +
        (∫ a in Icc (-θ) θ, arcWeight a * ((μ : ℂ) / (1 + sectorPoint t 1 a * μ))) +
        (∫ r in Ioi (1 : ℝ), rayWeight r θ * ((μ : ℂ) / (1 + sectorPoint t r θ * μ))) =
          laplaceNormalization * (integratedInverseSymbol t μ : ℂ)) :
    ‖integratedStokes Kₕ (realOperatorCfc b (inverseHeat t) Kₕ) -
      integratedStokes K (realOperatorCfc b (inverseHeat t) K)‖ ≤
        stokesContourConstant θ * ‖Kₕ - K‖ := by
  let Dₕ := integratedStokes Kₕ (realOperatorCfc b (inverseHeat t) Kₕ)
  let D := integratedStokes K (realOperatorCfc b (inverseHeat t) K)
  have hbound := scaled_stokes_contour_bound (complexifyOperator b Kₕ) (complexifyOperator b K)
    (complexifyOperator_positive b hpₕ) (complexifyOperator_positive b hp) ht hθ₁ hθ₂
  rw [normalized_real_integrated_contour b Kₕ hpₕ ht hθ₁ hθ₂ hscalar,
    normalized_real_integrated_contour b K hp ht hθ₁ hθ₂ hscalar, ← smul_sub, norm_smul,
    laplaceNormalization_norm] at hbound
  change (2 * Real.pi) * ‖complexifyOperatorHom b Dₕ - complexifyOperatorHom b D‖ ≤
    _ * ‖complexifyOperatorHom b Kₕ - complexifyOperatorHom b K‖ at hbound
  rw [← map_sub, ← map_sub] at hbound
  have hbound' : (2 * Real.pi) * ‖Dₕ - D‖ ≤
      ((1 + Real.cos θ)⁻¹) ^ 2 *
        (2 * (-Real.exp (Real.cos θ) / Real.cos θ) + 2 * θ * Real.exp 1) * ‖Kₕ - K‖ := by
    change (2 * Real.pi) * ‖complexifyOperator b (Dₕ - D)‖ ≤
      _ * ‖complexifyOperator b (Kₕ - K)‖ at hbound
    simpa only [complexifyOperator_norm] using hbound
  unfold stokesContourConstant
  change ‖Dₕ - D‖ ≤ _ * ‖Kₕ - K‖
  have hpπ : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  apply le_of_mul_le_mul_left _ hpπ
  convert hbound' using 1
  field_simp [hpπ.ne']

/-- The contour constant is nonnegative for all admissible contour angles. -/
theorem stokesContourConstant_nonneg {θ : ℝ}
    (hθ₁ : Real.pi / 2 < θ) (hθ₂ : θ < Real.pi) : 0 ≤ stokesContourConstant θ := by
  have hθ : 0 ≤ θ := by linarith [Real.pi_pos]
  have hcos : Real.cos θ < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hθ₁ (by linarith [Real.pi_pos])
  have hterm : 0 ≤ -Real.exp (Real.cos θ) / Real.cos θ :=
    div_nonneg_of_nonpos (neg_nonpos.mpr (Real.exp_pos _).le) hcos.le
  unfold stokesContourConstant
  positivity

/-- Uniform norm comparison of the two integrated Stokes semigroups on
the real mass space. For a fixed contour angle the constant is independent
of time and Galerkin dimension. The operators are positive inverses and
the heat steps are their real spectral filters. -/
theorem real_integrated_stokes_contour_bound (b : HilbertBasis ι ℝ H)
    (Kₕ K : H →L[ℝ] H) (hpₕ : Kₕ.IsPositive) (hp : K.IsPositive) {t θ : ℝ} (ht : 0 < t)
    (hθ₁ : Real.pi / 2 < θ) (hθ₂ : θ < Real.pi) :
    ‖integratedStokes Kₕ (realOperatorCfc b (inverseHeat t) Kₕ) -
      integratedStokes K (realOperatorCfc b (inverseHeat t) K)‖ ≤
        stokesContourConstant θ * ‖Kₕ - K‖ := by
  apply real_integrated_stokes_bound_of_inversion b Kₕ K hpₕ hp ht hθ₁ hθ₂
  intro μ hμ
  change scaledScalarStokesContour t θ μ = _ * _
  rw [scaledScalarStokesContour_eq ht hθ₁ hθ₂ hμ]
  congr 1
  rcases hμ.eq_or_lt with hzero | hpos
  · simp [← hzero, scalarIntegratedSemigroup, integratedInverseSymbol]
  · simp [scalarIntegratedSemigroup, integratedInverseSymbol, (inverse_heat_values ht hpos).1,
      Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_div]
    ring

end LRISAV
