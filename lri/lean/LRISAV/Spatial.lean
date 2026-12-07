import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import LRISAV.ContourGeometry

/-! Operator and nonlinear estimates for the Galerkin spatial error in §4.5. -/

namespace LRISAV

open MeasureTheory
open scoped InnerProductSpace Interval

section RitzOperators

variable {𝕜 H V : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [NormedSpace 𝕜 H]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/-- The Ritz error for a Stokes reconstruction, measured in the mass space, gives
the operator-norm difference between the continuous and Galerkin inverse Stokes operators.
Here `R` is the reconstruction to the energy space, `J` is the mass inclusion,
and `S` is the conforming Galerkin energy subspace. -/
theorem ritz_inverse_operator_bound (J : V →L[𝕜] H) (R : H →L[𝕜] V)
    (S : Submodule 𝕜 V) [S.HasOrthogonalProjection] {C h : ℝ} (hC : 0 ≤ C)
    (ritz : ∀ g, ‖J (R g - S.starProjection (R g))‖ ≤ C * h ^ 2 * ‖g‖) :
    ‖J.comp (S.starProjection.comp R) - J.comp R‖ ≤ C * h ^ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC (sq_nonneg h))
  intro g
  simpa only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, map_sub,
    norm_sub_rev] using ritz g

end RitzOperators

section Resolvent

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [NormedSpace 𝕜 H]

/-- The bounded-resolvent expression `K (I + z K)⁻¹` on the mass space. The
argument `D` supplies the invertible denominator, which is identified in the lemmas below. -/
def inverseStokesResolvent (K : H →L[𝕜] H) (D : (H →L[𝕜] H)ˣ) : H →L[𝕜] H :=
  K * (↑D⁻¹ : H →L[𝕜] H)

/-- Resolvent difference identity for arbitrary bounded inverse Stokes operators
`Kₕ, K`. The units `Dₕ, D` are the complex resolvent denominators at `z`. -/
theorem inverse_stokes_resolvent_diff (Kₕ K : H →L[𝕜] H) (z : 𝕜)
    (Dₕ D : (H →L[𝕜] H)ˣ)
    (hDₕ : (Dₕ : H →L[𝕜] H) = 1 + z • Kₕ)
    (hD : (D : H →L[𝕜] H) = 1 + z • K) :
    inverseStokesResolvent Kₕ Dₕ - inverseStokesResolvent K D =
      (↑Dₕ⁻¹ : H →L[𝕜] H) * (Kₕ - K) * (↑D⁻¹ : H →L[𝕜] H) := by
  have commute (A : H →L[𝕜] H) : Commute (1 + z • A) A := by
    show (1 + z • A) * A = A * (1 + z • A)
    rw [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  have commuteₕ : Commute (Dₕ : H →L[𝕜] H) Kₕ := hDₕ ▸ commute Kₕ
  have across : Kₕ * (D : H →L[𝕜] H) - (Dₕ : H →L[𝕜] H) * K = Kₕ - K := by
    rw [hD, hDₕ, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
    abel
  unfold inverseStokesResolvent
  calc
    Kₕ * (↑Dₕ⁻¹ : H →L[𝕜] H) - K * (↑D⁻¹ : H →L[𝕜] H) =
        (↑Dₕ⁻¹ : H →L[𝕜] H) * Kₕ - K * (↑D⁻¹ : H →L[𝕜] H) := by
      rw [commuteₕ.symm.units_inv_right.eq]
    _ = (↑Dₕ⁻¹ : H →L[𝕜] H) * (Kₕ * D - Dₕ * K) * (↑D⁻¹ : H →L[𝕜] H) := by
      simp only [mul_sub, sub_mul, mul_assoc, Units.mul_inv, mul_one, ← mul_assoc _ (↑Dₕ : H →L[𝕜] H),
        Units.inv_mul, one_mul]
    _ = (↑Dₕ⁻¹ : H →L[𝕜] H) * (Kₕ - K) * (↑D⁻¹ : H →L[𝕜] H) := by rw [across]

/-- The two inverse denominator norm bounds control the norm of the resolvent
difference by the inverse Stokes operator error. -/
theorem inverse_stokes_resolvent_bound (Kₕ K : H →L[𝕜] H) (z : 𝕜)
    (Dₕ D : (H →L[𝕜] H)ˣ)
    (hDₕ : (Dₕ : H →L[𝕜] H) = 1 + z • Kₕ)
    (hD : (D : H →L[𝕜] H) = 1 + z • K)
    {Mₕ M : ℝ} (hMₕ : ‖(↑Dₕ⁻¹ : H →L[𝕜] H)‖ ≤ Mₕ)
    (hM : ‖(↑D⁻¹ : H →L[𝕜] H)‖ ≤ M) :
    ‖inverseStokesResolvent Kₕ Dₕ - inverseStokesResolvent K D‖ ≤ Mₕ * M * ‖Kₕ - K‖ := by
  rw [inverse_stokes_resolvent_diff Kₕ K z Dₕ D hDₕ hD]
  calc
    _ ≤ ‖(↑Dₕ⁻¹ : H →L[𝕜] H)‖ * ‖Kₕ - K‖ * ‖(↑D⁻¹ : H →L[𝕜] H)‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ Mₕ * ‖Kₕ - K‖ * M :=
      mul_le_mul (mul_le_mul_of_nonneg_right hMₕ (norm_nonneg _)) hM (norm_nonneg _)
        (mul_nonneg ((norm_nonneg _).trans hMₕ) (norm_nonneg _))
    _ = Mₕ * M * ‖Kₕ - K‖ := by ring

end Resolvent

section Sector

open scoped ComplexConjugate NNReal

private theorem real_add_complex_mul_lower (z : ℂ) {a b ρ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (hz : -ρ * ‖z‖ ≤ z.re) :
    (1 - ρ) * a ≤ ‖(a : ℂ) + z * (b : ℂ)‖ := by
  have expand : ‖(a : ℂ) + z * (b : ℂ)‖ ^ 2 =
      a ^ 2 + 2 * a * b * z.re + b ^ 2 * ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  refine (sq_le_sq₀ (mul_nonneg (sub_nonneg.mpr hρ₁) ha) (norm_nonneg _)).mp ?_
  rw [expand]
  have cross := mul_le_mul_of_nonneg_left hz (show 0 ≤ 2 * a * b by positivity)
  nlinarith only [cross, sq_nonneg (b * ‖z‖ - ρ * a),
    mul_nonneg (mul_nonneg hρ (sub_nonneg.mpr hρ₁)) (sq_nonneg a)]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For positive `K`, `I + z K` is invertible on the mass Hilbert space. The
sector `Re z ≥ -ρ |z|` with `0 ≤ ρ < 1` gives an inverse norm at most
`(1 - ρ)⁻¹`, uniformly over `K` and `z` in that sector. -/
theorem sector_stokes_denominator (K : H →L[ℂ] H) (positive : K.IsPositive) (z : ℂ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hz : -ρ * ‖z‖ ≤ z.re) :
    ∃ D : (H →L[ℂ] H)ˣ, (D : H →L[ℂ] H) = 1 + z • K ∧
      ‖(↑D⁻¹ : H →L[ℂ] H)‖ ≤ (1 - ρ)⁻¹ := by
  let F : H →L[ℂ] H := 1 + z • K
  let c : ℝ≥0 := ⟨1 - ρ, sub_nonneg.mpr hρ₁.le⟩
  have hc : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have hc' : 0 < c := by exact_mod_cast hc
  have lower (x : H) : ‖x‖ ^ 2 * (c : ℝ) ≤ ‖⟪F x, x⟫_ℂ‖ := by
    have hK := (ContinuousLinearMap.isPositive_iff_complex K).mp positive x
    have zbar := real_add_complex_mul_lower (conj z) (a := ‖x‖ ^ 2)
      (b := (⟪K x, x⟫_ℂ).re) (sq_nonneg _) hK.2 hρ hρ₁.le (by simpa using hz)
    change ‖x‖ ^ 2 * (1 - ρ) ≤ _
    rw [mul_comm]
    rw [show F x = x + z • K x from rfl, inner_add_left, inner_smul_left,
      inner_self_eq_norm_sq_to_K, ← hK.1]
    simpa only [Complex.ofReal_pow] using zbar
  obtain ⟨D, hD⟩ := ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map F hc' lower
  refine ⟨D, hD, ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc.le) ?_⟩
  intro y
  let x := (↑D⁻¹ : H →L[ℂ] H) y
  change ‖x‖ ≤ _
  have hFx : F x = y := by
    rw [← hD]
    change ((D : H →L[ℂ] H) * (↑D⁻¹ : H →L[ℂ] H)) y = y
    rw [Units.mul_inv, ContinuousLinearMap.one_apply]
  have hx := (lower x).trans (norm_inner_le_norm (F x) x)
  rw [hFx] at hx
  change ‖x‖ ^ 2 * (1 - ρ) ≤ ‖y‖ * ‖x‖ at hx
  by_cases hzero : x = 0
  · simp [hzero, mul_nonneg (inv_nonneg.mpr hc.le) (norm_nonneg y)]
  · have cancel := le_of_mul_le_mul_right
      (show (‖x‖ * (1 - ρ)) * ‖x‖ ≤ ‖y‖ * ‖x‖ by nlinarith only [hx])
      (norm_pos_iff.mpr hzero)
    simpa only [div_eq_inv_mul] using (le_div_iff₀ hc).mpr cancel

/-- The resolvent comparison with a constant depending only on the common
sector, derived from positivity of the two inverse Stokes operators. -/
theorem sector_inverse_stokes_resolvent_bound (Kₕ K : H →L[ℂ] H)
    (hKₕ : Kₕ.IsPositive) (hK : K.IsPositive) (z : ℂ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hz : -ρ * ‖z‖ ≤ z.re) :
    ∃ Dₕ D : (H →L[ℂ] H)ˣ,
      (Dₕ : H →L[ℂ] H) = 1 + z • Kₕ ∧ (D : H →L[ℂ] H) = 1 + z • K ∧
      ‖inverseStokesResolvent Kₕ Dₕ - inverseStokesResolvent K D‖ ≤
        ((1 - ρ)⁻¹) ^ 2 * ‖Kₕ - K‖ := by
  obtain ⟨Dₕ, hDₕ, hDₕnorm⟩ := sector_stokes_denominator Kₕ hKₕ z hρ hρ₁ hz
  obtain ⟨D, hD, hDnorm⟩ := sector_stokes_denominator K hK z hρ hρ₁ hz
  exact ⟨Dₕ, D, hDₕ, hD, by
    simpa only [pow_two] using inverse_stokes_resolvent_bound Kₕ K z Dₕ D hDₕ hD hDₕnorm hDnorm⟩

end Sector

section Contour

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The resolvent of the Stokes generator expressed through its bounded inverse.
`Ring.inverse` coincides with the actual inverse on the sector established above. -/
noncomputable def stokesResolvent (K : H →L[ℂ] H) (z : ℂ) : H →L[ℂ] H :=
  K * Ring.inverse (1 + z • K)

/-- The sector resolvent error in its canonical form, with no explicit inverse witnesses. -/
theorem stokes_resolvent_sector_bound (Kₕ K : H →L[ℂ] H)
    (hKₕ : Kₕ.IsPositive) (hK : K.IsPositive) (z : ℂ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hz : -ρ * ‖z‖ ≤ z.re) :
    ‖stokesResolvent Kₕ z - stokesResolvent K z‖ ≤ ((1 - ρ)⁻¹) ^ 2 * ‖Kₕ - K‖ := by
  obtain ⟨Dₕ, D, hDₕ, hD, hbound⟩ :=
    sector_inverse_stokes_resolvent_bound Kₕ K hKₕ hK z hρ hρ₁ hz
  simpa only [stokesResolvent, ← hDₕ, ← hD, Ring.inverse_unit, inverseStokesResolvent] using hbound

variable {P : Type*} [MeasurableSpace P] {μ : Measure P}

/-- The difference of contour integrals is bounded by the elliptic inverse error
times the absolute mass of the oriented contour weight. The parameter space may
be a single segment or the disjoint union of the rays and arc. -/
theorem stokes_resolvent_contour_difference_bound (Kₕ K : H →L[ℂ] H)
    (hKₕ : Kₕ.IsPositive) (hK : K.IsPositive) (z w : P → ℂ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hz : ∀ᵐ r ∂μ, -ρ * ‖z r‖ ≤ (z r).re)
    (hw : Integrable (fun r ↦ ‖w r‖) μ)
    (hiₕ : Integrable (fun r ↦ w r • stokesResolvent Kₕ (z r)) μ)
    (hi : Integrable (fun r ↦ w r • stokesResolvent K (z r)) μ) :
    ‖(∫ r, w r • stokesResolvent Kₕ (z r) ∂μ) - ∫ r, w r • stokesResolvent K (z r) ∂μ‖ ≤
      (((1 - ρ)⁻¹) ^ 2 * ‖Kₕ - K‖) * ∫ r, ‖w r‖ ∂μ := by
  rw [← integral_sub hiₕ hi, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hw.const_mul _)
  exact hz.mono fun r hr ↦ by
    rw [← smul_sub, norm_smul, mul_comm _ ‖w r‖]
    exact mul_le_mul_of_nonneg_left
      (stokes_resolvent_sector_bound Kₕ K hKₕ hK (z r) hρ hρ₁ hr) (norm_nonneg _)

end Contour

section SpectralContour

variable {P A : Type*} [MeasurableSpace P] {μ : Measure P} [CStarAlgebra A]

/-- Pointwise scalar Laplace inversion on the spectrum implies the operator
contour formula. The Bochner integral may be moved through the spectral point
evaluations and through `cfcL`. The scalar contour inversion is the stated input. -/
theorem spectral_contour_transfer {a : A} (normal : IsStarNormal a)
    (Φ : P → C(spectrum ℂ a, ℂ)) (g : C(spectrum ℂ a, ℂ))
    (hint : Integrable Φ μ) (scalar_inversion : ∀ x, ∫ r, Φ r x ∂μ = g x) :
    (∫ r, cfcL normal (Φ r) ∂μ) = cfcL normal g := by
  rw [(cfcL normal).integral_comp_comm hint]
  congr 1
  ext x
  exact ((ContinuousMap.evalCLM ℂ x).integral_comp_comm hint).symm.trans (scalar_inversion x)

/-- The continuous functional calculus sends the scalar rational resolvent from
the spectrum to the bounded operator `a (I + z a)⁻¹`. The scalar unit `D`
is the denominator as a continuous function on the spectrum. -/
theorem spectral_rational_resolvent {a : A} (normal : IsStarNormal a) (z : ℂ)
    (D : C(spectrum ℂ a, ℂ)ˣ)
    (denominator : (D : C(spectrum ℂ a, ℂ)) =
      1 + z • (ContinuousMap.id ℂ).restrict (spectrum ℂ a)) :
    cfcL normal ((ContinuousMap.id ℂ).restrict (spectrum ℂ a) *
      (↑D⁻¹ : C(spectrum ℂ a, ℂ))) =
      a * Ring.inverse (1 + z • a) := by
  let φ := cfcHom (R := ℂ) normal
  let U := Units.map φ.toMonoidHom D
  have valU : (U : A) = 1 + z • a := by
    change φ (D : C(spectrum ℂ a, ℂ)) = _
    rw [denominator, map_add, map_one, map_smul, show φ _ = a from cfcHom_id normal]
  rw [← valU, Ring.inverse_unit, cfcL_apply, map_mul, cfcHom_id]
  rfl

/-- With a uniformly separated denominator, the spectral contour integrand is
absolutely integrable under the scalar majorant `|w| / |z|`. This extra inverse
power of the contour radius comes from the individual resolvent, rather than
from the difference estimate. The premises specify the scalar integrand and its
measurability on the contour. -/
theorem spectral_rational_contour_integrable {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (lam : C(X, ℂ)) (Φ : P → C(X, ℂ)) (w z : P → ℂ) {c : ℝ} (hc : 0 < c)
    (hf : AEStronglyMeasurable Φ μ) (hz : ∀ᵐ r ∂μ, z r ≠ 0)
    (hcΦ : ∀ᵐ r ∂μ, ∀ x, c ≤ ‖1 + z r * lam x‖ ∧
      Φ r x = w r * (lam x / (1 + z r * lam x)))
    (hw : Integrable (fun r ↦ ‖w r‖ / ‖z r‖) μ) : Integrable Φ μ := by
  apply (hw.const_mul (1 + c⁻¹)).mono' hf
  filter_upwards [hz, hcΦ] with r hzr hden
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  let d : ℂ := 1 + z r * lam x
  have hd : c ≤ ‖d‖ := (hden x).1
  have hdpos : 0 < ‖d‖ := hc.trans_le hd
  have hzpos : 0 < ‖z r‖ := norm_pos_iff.mpr hzr
  have triangle : ‖lam x‖ * ‖z r‖ ≤ ‖d‖ + 1 := by
    have eqd : z r * lam x = d - 1 := by simp [d]
    rw [mul_comm, ← norm_mul, eqd]
    simpa only [norm_one] using norm_sub_le d (1 : ℂ)
  have bound : ‖lam x‖ / ‖d‖ ≤ (1 + c⁻¹) / ‖z r‖ := by
    have hn := inv_le_inv₀ hdpos hc |>.mpr hd
    rw [le_div_iff₀ hzpos, div_mul_eq_mul_div, div_le_iff₀ hdpos]
    calc
      _ ≤ ‖d‖ + 1 := triangle
      _ = (1 + ‖d‖⁻¹) * ‖d‖ := by field_simp
      _ ≤ (1 + c⁻¹) * ‖d‖ :=
        mul_le_mul_of_nonneg_right (add_le_add_left hn 1) hdpos.le
  change ‖Φ r x‖ ≤ (1 + c⁻¹) * (‖w r‖ / ‖z r‖)
  rw [(hden x).2, norm_mul, norm_div]
  exact (mul_le_mul_of_nonneg_left bound (norm_nonneg _)).trans_eq (by ring)

end SpectralContour

section SpectralStokes

variable {P H : Type*} [MeasurableSpace P] {μ : Measure P}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The scalar rational Stokes resolvent as a continuous function on the
spectrum of the bounded inverse `K`. Its value is `λ / (1 + z λ)` when `z`
belongs to the sector. -/
noncomputable def spectralStokesResolvent (K : H →L[ℂ] H) (z : ℂ) : C(spectrum ℂ K, ℂ) :=
  let lam := (ContinuousMap.id ℂ).restrict (spectrum ℂ K)
  lam * Ring.inverse (1 + z • lam)

open scoped ComplexOrder in
private theorem spectral_sector_positive (K : H →L[ℂ] H) (hK : K.IsPositive) (z : ℂ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hz : -ρ * ‖z‖ ≤ z.re) (x : spectrum ℂ K) :
    1 - ρ ≤ ‖1 + z * (x : ℂ)‖ := by
  have hx : (0 : ℂ) ≤ x := spectrum_nonneg_of_nonneg ((ContinuousLinearMap.nonneg_iff_isPositive _).mpr hK) x.property
  have hz' : 0 ≤ (x : ℂ).re ∧ 0 = (x : ℂ).im := Complex.nonneg_iff.mp hx
  have hr : ((x : ℂ).re : ℂ) = (x : ℂ) := by
    apply Complex.ext <;> simp [← hz'.2]
  simpa only [mul_one, Complex.ofReal_one, hr] using
    real_add_complex_mul_lower z (a := 1) (b := (x : ℂ).re) zero_le_one hz'.1 hρ hρ₁.le hz

private theorem spectral_denominator_isUnit (K : H →L[ℂ] H) (hK : K.IsPositive) (z : ℂ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hz : -ρ * ‖z‖ ≤ z.re) :
    IsUnit (1 + z • (ContinuousMap.id ℂ).restrict (spectrum ℂ K)) := by
  apply (ContinuousMap.isUnit_iff_forall_isUnit _).mpr
  intro x
  change IsUnit (1 + z * (x : ℂ))
  exact isUnit_iff_ne_zero.mpr <| norm_pos_iff.mp <|
    (sub_pos.mpr hρ₁).trans_le (spectral_sector_positive K hK z hρ hρ₁ hz x)

private theorem spectral_resolvent_value (K : H →L[ℂ] H) (hK : K.IsPositive) (z : ℂ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hz : -ρ * ‖z‖ ≤ z.re) (x : spectrum ℂ K) :
    spectralStokesResolvent K z x = (x : ℂ) / (1 + z * (x : ℂ)) := by
  let d : C(spectrum ℂ K, ℂ) := 1 + z • (ContinuousMap.id ℂ).restrict (spectrum ℂ K)
  have hD : IsUnit d := spectral_denominator_isUnit K hK z hρ hρ₁ hz
  have hInv : (Ring.inverse d) x = (d x)⁻¹ := by
    have hnz : d x ≠ 0 := norm_pos_iff.mp <|
      (sub_pos.mpr hρ₁).trans_le (spectral_sector_positive K hK z hρ hρ₁ hz x)
    apply (mul_eq_one_iff_eq_inv₀ hnz).mp
    nth_rw 1 [← hD.unit_spec]
    rw [Ring.inverse_unit]
    calc
      _ = (↑hD.unit⁻¹ : C(spectrum ℂ K, ℂ)) x * (hD.unit : C(spectrum ℂ K, ℂ)) x :=
        congrArg (fun D : C(spectrum ℂ K, ℂ) ↦ (↑hD.unit⁻¹ : C(spectrum ℂ K, ℂ)) x * D x)
          hD.unit_spec.symm
      _ = 1 := ContinuousMap.congr_fun hD.unit.inv_mul x
  unfold spectralStokesResolvent
  change (x : ℂ) * (Ring.inverse d) x = _
  rw [hInv, div_eq_mul_inv]
  rfl

/-- The continuous functional calculus evaluates the actual scalar spectral
resolvent as the same Stokes resolvent used in the operator-norm comparison. -/
theorem spectral_stokes_resolvent_operator (K : H →L[ℂ] H) (hK : K.IsPositive) (z : ℂ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hz : -ρ * ‖z‖ ≤ z.re) :
    cfcL hK.isSelfAdjoint.isStarNormal (spectralStokesResolvent K z) = stokesResolvent K z := by
  let lam := (ContinuousMap.id ℂ).restrict (spectrum ℂ K)
  have hD : IsUnit (1 + z • lam) := spectral_denominator_isUnit K hK z hρ hρ₁ hz
  have hInv : Ring.inverse (1 + z • lam) = (↑hD.unit⁻¹ : C(spectrum ℂ K, ℂ)) := by
    exact (congrArg Ring.inverse hD.unit_spec.symm).trans (Ring.inverse_unit hD.unit)
  change cfcL _ (lam * Ring.inverse (1 + z • lam)) = _
  rw [hInv]
  exact spectral_rational_resolvent hK.isSelfAdjoint.isStarNormal z hD.unit hD.unit_spec

/-- The canonical scalar resolvent is continuous on any parametrized contour
staying in the sector. Inversion of the continuous-function denominator is
continuous at every parameter because that denominator is a unit. -/
theorem spectral_stokes_resolvent_continuousOn {X : Type*} [TopologicalSpace X] {s : Set X}
    (K : H →L[ℂ] H) (hK : K.IsPositive) (z : X → ℂ) (hz : ContinuousOn z s)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1) (sector : ∀ x ∈ s, -ρ * ‖z x‖ ≤ (z x).re) :
    ContinuousOn (fun x ↦ spectralStokesResolvent K (z x)) s := by
  let lam := (ContinuousMap.id ℂ).restrict (spectrum ℂ K)
  let d := fun x ↦ 1 + z x • lam
  have hd : ContinuousOn d s := continuousOn_const.add (hz.smul continuousOn_const)
  have hinv : ContinuousOn (fun x ↦ Ring.inverse (d x)) s := by
    intro x hx
    have hU : IsUnit (d x) := spectral_denominator_isUnit K hK _ hρ hρ₁ (sector x hx)
    have hc := NormedRing.inverse_continuousAt hU.unit
    rw [hU.unit_spec] at hc
    exact hc.comp_continuousWithinAt (hd x hx)
  exact continuousOn_const.mul hinv

/-- Push scalar Laplace inversion through the Stokes spectral calculus.
The operator contour integrand is absolutely integrable by the spectral
rational bound. The statement returns both its integrability and the operator
identity, with scalar inversion and path regularity as inputs. -/
theorem stokes_spectral_contour_transfer (K : H →L[ℂ] H) (hK : K.IsPositive)
    (w z : P → ℂ) (g : C(spectrum ℂ K, ℂ)) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hz : ∀ᵐ r ∂μ, -ρ * ‖z r‖ ≤ (z r).re) (hnz : ∀ᵐ r ∂μ, z r ≠ 0)
    (hmeas : AEStronglyMeasurable (fun r ↦ w r • spectralStokesResolvent K (z r)) μ)
    (hw : Integrable (fun r ↦ ‖w r‖ / ‖z r‖) μ)
    (scalar_inversion : ∀ x : spectrum ℂ K,
      (∫ r, w r * ((x : ℂ) / (1 + z r * (x : ℂ))) ∂μ) = g x) :
    Integrable (fun r ↦ w r • stokesResolvent K (z r)) μ ∧
      (∫ r, w r • stokesResolvent K (z r) ∂μ) = cfcL hK.isSelfAdjoint.isStarNormal g := by
  let φ := cfcL (R := ℂ) hK.isSelfAdjoint.isStarNormal
  let f := fun r ↦ w r • spectralStokesResolvent K (z r)
  have hint : Integrable f μ :=
    spectral_rational_contour_integrable ((ContinuousMap.id ℂ).restrict _) f w z
      (sub_pos.mpr hρ₁) hmeas hnz (hz.mono fun r hr x ↦ by
        change 1 - ρ ≤ ‖1 + z r * (x : ℂ)‖ ∧
          w r * (spectralStokesResolvent K (z r) x) = w r * ((x : ℂ) / (1 + z r * (x : ℂ)))
        exact ⟨spectral_sector_positive K hK _ hρ hρ₁ hr x,
          congrArg (w r * ·) (spectral_resolvent_value K hK _ hρ hρ₁ hr x)⟩) hw
  have aeOp : (fun r ↦ φ (f r)) =ᵐ[μ] (fun r ↦ w r • stokesResolvent K (z r)) :=
    hz.mono fun r hr ↦ by
      change φ (w r • spectralStokesResolvent K (z r)) = _
      rw [map_smul, spectral_stokes_resolvent_operator K hK _ hρ hρ₁ hr]
  refine ⟨(φ.integrable_comp hint).congr aeOp, ?_⟩
  rw [← integral_congr_ae aeOp]
  apply spectral_contour_transfer _ f g hint
  intro x
  rw [← scalar_inversion x]
  apply integral_congr_ae
  exact hz.mono fun r hr ↦ by
    change w r * spectralStokesResolvent K (z r) x = _
    rw [spectral_resolvent_value K hK _ hρ hρ₁ hr x]

end SpectralStokes

section ScaledContour

open Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private structure StokesPathData (K : H →L[ℂ] H) (hK : K.IsPositive)
    (z w : ℝ → ℂ) (s : Set ℝ) where
  values : C(spectrum ℂ K, ℂ)
  integrable : IntegrableOn (fun r ↦ w r • stokesResolvent K (z r)) s
  operator_eq : (∫ r in s, w r • stokesResolvent K (z r)) = cfcL hK.isSelfAdjoint.isStarNormal values
  scalar_eq : ∀ x : spectrum ℂ K, values x = ∫ r in s, w r * ((x : ℂ) / (1 + z r * (x : ℂ)))

private noncomputable def stokes_path_data (K : H →L[ℂ] H) (hK : K.IsPositive)
    (z w : ℝ → ℂ) {s : Set ℝ} (hs : MeasurableSet s)
    (hzCont : ContinuousOn z s) (hwCont : ContinuousOn w s)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (sector : ∀ r ∈ s, -ρ * ‖z r‖ ≤ (z r).re) (hnz : ∀ r ∈ s, z r ≠ 0)
    (hw : IntegrableOn (fun r ↦ ‖w r‖ / ‖z r‖) s) : StokesPathData K hK z w s := by
  let f := fun r ↦ w r • spectralStokesResolvent K (z r)
  have hf : ContinuousOn f s := hwCont.smul
    (spectral_stokes_resolvent_continuousOn K hK z hzCont hρ hρ₁ sector)
  have aemem : ∀ᵐ r ∂volume.restrict s, r ∈ s := ae_restrict_mem hs
  have hInt : IntegrableOn f s :=
    spectral_rational_contour_integrable ((ContinuousMap.id ℂ).restrict _) f w z
      (sub_pos.mpr hρ₁) (hf.aestronglyMeasurable hs) (aemem.mono hnz) (aemem.mono fun r hr x ↦ by
        change 1 - ρ ≤ ‖1 + z r * (x : ℂ)‖ ∧
          w r * spectralStokesResolvent K (z r) x = w r * ((x : ℂ) / (1 + z r * (x : ℂ)))
        exact ⟨spectral_sector_positive K hK _ hρ hρ₁ (sector r hr) x,
          congrArg (w r * ·) (spectral_resolvent_value K hK _ hρ hρ₁ (sector r hr) x)⟩) hw
  let φ := cfcL (R := ℂ) hK.isSelfAdjoint.isStarNormal
  have aeOp : (fun r ↦ φ (f r)) =ᵐ[volume.restrict s] (fun r ↦ w r • stokesResolvent K (z r)) :=
    aemem.mono fun r hr ↦ by
      change φ (w r • spectralStokesResolvent K (z r)) = _
      rw [map_smul, spectral_stokes_resolvent_operator K hK _ hρ hρ₁ (sector r hr)]
  refine ⟨∫ r in s, f r, (φ.integrable_comp hInt).congr aeOp, ?_, ?_⟩
  · exact (integral_congr_ae aeOp).symm.trans (φ.integral_comp_comm hInt)
  · intro x
    change (ContinuousMap.evalCLM ℂ x) (∫ r in s, f r) = _
    rw [← (ContinuousMap.evalCLM ℂ x).integral_comp_comm hInt]
    exact integral_congr_ae (aemem.mono fun r hr ↦ by
      change w r * spectralStokesResolvent K (z r) x = _
      rw [spectral_resolvent_value K hK _ hρ hρ₁ (sector r hr) x])

private noncomputable def stokes_ray_data (K : H →L[ℂ] H) (hK : K.IsPositive)
    {t a θ : ℝ} (ht : 0 < t) (ha : |a| ≤ θ) (hθ : θ ≤ Real.pi)
    (hcos : Real.cos a < 0) (hρ : 0 ≤ -Real.cos θ) (hρ₁ : -Real.cos θ < 1) :
    StokesPathData K hK (fun r ↦ sectorPoint t r a) (fun r ↦ rayWeight r a) (Ioi 1) := by
  have hzCont : Continuous (fun r ↦ sectorPoint t r a) := by unfold sectorPoint; fun_prop
  have hwCont : ContinuousOn (fun r ↦ rayWeight r a) (Ioi 1) := by
    unfold rayWeight
    refine (show Continuous (fun r : ℝ ↦ Complex.exp ((r : ℂ) * Complex.exp (a * Complex.I))) by fun_prop).continuousOn.div
      (show Continuous (fun r : ℝ ↦ (r : ℂ)) by fun_prop).continuousOn (fun r hr ↦ ?_)
    exact_mod_cast (lt_trans zero_lt_one hr).ne'
  refine stokes_path_data K hK _ _ measurableSet_Ioi hzCont.continuousOn hwCont hρ hρ₁
    (fun r hr ↦ ?_) (fun r hr ↦ ?_) (ray_extra_integrable ht hcos)
  · rw [neg_neg]
    exact (scaled_sector ht (le_trans zero_le_one hr.le) ha hθ).2
  · apply norm_pos_iff.mp
    rw [(scaled_sector ht (le_trans zero_le_one hr.le) ha hθ).1]
    exact div_pos (zero_lt_one.trans hr) ht

private noncomputable def stokes_arc_data (K : H →L[ℂ] H) (hK : K.IsPositive)
    {t θ : ℝ} (ht : 0 < t) (hθ : θ ≤ Real.pi)
    (hρ : 0 ≤ -Real.cos θ) (hρ₁ : -Real.cos θ < 1) :
    StokesPathData K hK (sectorPoint t 1) arcWeight (Icc (-θ) θ) := by
  have hzCont : Continuous (fun a ↦ sectorPoint t 1 a) := by unfold sectorPoint; fun_prop
  have hwCont : Continuous (fun a ↦ arcWeight a) := by unfold arcWeight; fun_prop
  refine stokes_path_data K hK _ _ measurableSet_Icc hzCont.continuousOn hwCont.continuousOn
    hρ hρ₁ (fun a ha ↦ ?_) (fun a ha ↦ ?_) (arc_extra_integrable ht).2
  · rw [neg_neg]
    exact (scaled_sector ht zero_le_one (abs_le.mpr ha) hθ).2
  · apply norm_pos_iff.mp
    rw [(scaled_sector ht zero_le_one (abs_le.mpr ha) hθ).1]
    exact div_pos zero_lt_one ht

/-- The actual scaled operator contour, with the lower ray oriented inward.
The common `1/(2πi)` normalization is kept outside the three integrals. -/
noncomputable def scaledStokesContour (K : H →L[ℂ] H) (t θ : ℝ) : H →L[ℂ] H :=
  -(∫ r in Ioi (1 : ℝ), rayWeight r (-θ) • stokesResolvent K (sectorPoint t r (-θ))) +
    (∫ a in Icc (-θ) θ, arcWeight a • stokesResolvent K (sectorPoint t 1 a)) +
    ∫ r in Ioi (1 : ℝ), rayWeight r θ • stokesResolvent K (sectorPoint t r θ)

/-- The norm comparison for the concrete scaled Stokes contours has a constant
independent of the observation time and the Galerkin dimension. It includes the
absolute integrability of each individual operator contour constituent. -/
theorem scaled_stokes_contour_bound (Kₕ K : H →L[ℂ] H)
    (hKₕ : Kₕ.IsPositive) (hK : K.IsPositive) {t θ : ℝ} (ht : 0 < t)
    (hθ₁ : Real.pi / 2 < θ) (hθ₂ : θ < Real.pi) :
    ‖scaledStokesContour Kₕ t θ - scaledStokesContour K t θ‖ ≤
      (((1 + Real.cos θ)⁻¹) ^ 2 *
        (2 * (-Real.exp (Real.cos θ) / Real.cos θ) + 2 * θ * Real.exp 1)) * ‖Kₕ - K‖ := by
  have hθ : 0 ≤ θ := by linarith [Real.pi_pos]
  have hcos : Real.cos θ < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hθ₁ (by linarith [Real.pi_pos])
  have hρ : 0 ≤ -Real.cos θ := neg_nonneg.mpr hcos.le
  have hρ₁ : -Real.cos θ < 1 := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi hθ (le_refl _) hθ₂
    rw [Real.cos_pi] at h
    linarith
  let M := ((1 - -Real.cos θ)⁻¹) ^ 2 * ‖Kₕ - K‖
  have hM : 0 ≤ M := mul_nonneg (sq_nonneg _) (norm_nonneg _)
  let R := fun (K : H →L[ℂ] H) a ↦ ∫ r in Ioi (1 : ℝ), rayWeight r a • stokesResolvent K (sectorPoint t r a)
  let A := fun (K : H →L[ℂ] H) ↦ ∫ a in Icc (-θ) θ, arcWeight a • stokesResolvent K (sectorPoint t 1 a)
  have ray (a : ℝ) (ha : |a| ≤ θ) (hc : Real.cos a < 0) :
      ‖R Kₕ a - R K a‖ ≤ M * (-Real.exp (Real.cos a) / Real.cos a) := by
    apply (stokes_resolvent_contour_difference_bound Kₕ K hKₕ hK _ _ hρ hρ₁ _
      (ray_weight_budget a hc).1 (stokes_ray_data Kₕ hKₕ ht ha hθ₂.le hc hρ hρ₁).integrable
      (stokes_ray_data K hK ht ha hθ₂.le hc hρ hρ₁).integrable).trans
    · exact mul_le_mul_of_nonneg_left (ray_weight_budget a hc).2 hM
    · exact (ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦ by
        rw [neg_neg]
        exact (scaled_sector ht (le_trans zero_le_one hr.le) ha hθ₂.le).2
  have arc : ‖A Kₕ - A K‖ ≤ M * (2 * θ * Real.exp 1) := by
    apply (stokes_resolvent_contour_difference_bound Kₕ K hKₕ hK _ _ hρ hρ₁ _
      (arc_extra_integrable (θ := θ) ht).1 (stokes_arc_data Kₕ hKₕ ht hθ₂.le hρ hρ₁).integrable
      (stokes_arc_data K hK ht hθ₂.le hρ hρ₁).integrable).trans
    · apply mul_le_mul_of_nonneg_left _ hM
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (neg_le_self hθ)]
      exact arc_weight_budget hθ
    · exact (ae_restrict_mem measurableSet_Icc).mono fun a ha ↦ by
        rw [neg_neg]
        exact (scaled_sector ht zero_le_one (abs_le.mpr ha) hθ₂.le).2
  have lo := ray (-θ) (by simp [abs_of_nonneg hθ]) (by simpa using hcos)
  have up := ray θ (by simp [abs_of_nonneg hθ]) hcos
  rw [Real.cos_neg] at lo
  change ‖(-R Kₕ (-θ) + A Kₕ + R Kₕ θ) - (-R K (-θ) + A K + R K θ)‖ ≤ _
  rw [show (-R Kₕ (-θ) + A Kₕ + R Kₕ θ) - (-R K (-θ) + A K + R K θ) =
    -(R Kₕ (-θ) - R K (-θ)) + (A Kₕ - A K) + (R Kₕ θ - R K θ) by abel]
  calc
    _ ≤ ‖R Kₕ (-θ) - R K (-θ)‖ + ‖A Kₕ - A K‖ + ‖R Kₕ θ - R K θ‖ := by
      refine (norm_add_le _ _).trans <| add_le_add_right ((norm_add_le _ _).trans_eq ?_) _
      rw [norm_neg]
    _ ≤ M * (-Real.exp (Real.cos θ) / Real.cos θ) + M * (2 * θ * Real.exp 1) +
        M * (-Real.exp (Real.cos θ) / Real.cos θ) := add_le_add (add_le_add lo arc) up
    _ = _ := by dsimp [M]; rw [sub_neg_eq_add]; ring

/-- Pointwise inversion for the actual oriented contour transfers to the
continuous functional calculus. The scalar proof or standard inverse Laplace
formula supplies `scalar_inversion`. -/
theorem scaled_stokes_contour_formula (K : H →L[ℂ] H) (hK : K.IsPositive)
    (g : C(spectrum ℂ K, ℂ)) {t θ : ℝ} (ht : 0 < t)
    (hθ₁ : Real.pi / 2 < θ) (hθ₂ : θ < Real.pi)
    (scalar_inversion : ∀ x : spectrum ℂ K,
      -(∫ r in Ioi (1 : ℝ), rayWeight r (-θ) * ((x : ℂ) / (1 + sectorPoint t r (-θ) * (x : ℂ)))) +
        (∫ a in Icc (-θ) θ, arcWeight a * ((x : ℂ) / (1 + sectorPoint t 1 a * (x : ℂ)))) +
        (∫ r in Ioi (1 : ℝ), rayWeight r θ * ((x : ℂ) / (1 + sectorPoint t r θ * (x : ℂ)))) = g x) :
    scaledStokesContour K t θ = cfcL hK.isSelfAdjoint.isStarNormal g := by
  have hθ : 0 ≤ θ := by linarith [Real.pi_pos]
  have hcos : Real.cos θ < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hθ₁ (by linarith [Real.pi_pos])
  have hρ : 0 ≤ -Real.cos θ := neg_nonneg.mpr hcos.le
  have hρ₁ : -Real.cos θ < 1 := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi hθ (le_refl _) hθ₂
    rw [Real.cos_pi] at h
    linarith
  let lo := stokes_ray_data K hK ht (a := -θ) (by simp [abs_of_nonneg hθ]) hθ₂.le (by simpa using hcos) hρ hρ₁
  let up := stokes_ray_data K hK ht (a := θ) (by simp [abs_of_nonneg hθ]) hθ₂.le hcos hρ hρ₁
  let arc := stokes_arc_data K hK ht hθ₂.le hρ hρ₁
  have vals : -lo.values + arc.values + up.values = g := by
    ext x
    simp only [ContinuousMap.add_apply, ContinuousMap.neg_apply, lo.scalar_eq, arc.scalar_eq, up.scalar_eq]
    exact scalar_inversion x
  unfold scaledStokesContour
  rw [lo.operator_eq, arc.operator_eq, up.operator_eq, ← map_neg, ← map_add, ← map_add, vals]

end ScaledContour

section Semigroup

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The Stokes semigroup integral at a given time in the form `K - E K`,
including the extension by zero on the complement in the Galerkin realization. -/
def integratedStokes (K E : H →L[ℝ] H) : H →L[ℝ] H := K - E * K

/-- The initial-data difference separates the mass projection term from the
integrated Stokes error. `g` is the continuous Stokes load of the initial datum,
so that the velocity is `K g`. -/
theorem spatial_initial_difference (Kₕ K P Eₕ E : H →L[ℝ] H) (g : H) :
    (Eₕ * P - E) (K g) = Eₕ ((P * K - Kₕ) g) +
      (Kₕ - K - (integratedStokes Kₕ Eₕ - integratedStokes K E)) g := by
  simp only [integratedStokes, ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply,
    map_sub]
  abel

/-- Contractivity of the mass projection and Galerkin semigroup bounds the
initial mismatch by `(2 D₁ + D₂) ‖g‖`, with `D₁` the elliptic inverse error
and `D₂` the integrated semigroup error. -/
theorem spatial_initial_bound (Kₕ K P Eₕ E : H →L[ℝ] H) (g : H)
    (projected : P * Kₕ = Kₕ) (hP : ‖P‖ ≤ 1) (hE : ‖Eₕ‖ ≤ 1)
    {D₁ D₂ : ℝ} (elliptic : ‖Kₕ - K‖ ≤ D₁)
    (integrated : ‖integratedStokes Kₕ Eₕ - integratedStokes K E‖ ≤ D₂) :
    ‖(Eₕ * P - E) (K g)‖ ≤ (2 * D₁ + D₂) * ‖g‖ := by
  have hproj : P * K - Kₕ = P * (K - Kₕ) := by rw [mul_sub, projected]
  have hdisc : ‖P * K - Kₕ‖ ≤ D₁ := by
    rw [hproj]
    exact (norm_mul_le _ _).trans <|
      by simpa [norm_sub_rev] using mul_le_mul hP elliptic (norm_nonneg _) (zero_le_one : 0 ≤ (1:ℝ))
  have hfirst : ‖Eₕ ((P * K - Kₕ) g)‖ ≤ D₁ * ‖g‖ :=
    (Eₕ.le_opNorm _).trans (by
      calc
        _ ≤ ‖(P * K - Kₕ) g‖ := by simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hE (norm_nonneg ((P * K - Kₕ) g))
        _ ≤ _ := (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right hdisc (norm_nonneg _)))
  rw [spatial_initial_difference]
  calc
    _ ≤ ‖Eₕ ((P * K - Kₕ) g)‖ +
        ‖(Kₕ - K - (integratedStokes Kₕ Eₕ - integratedStokes K E)) g‖ := norm_add_le _ _
    _ ≤ (D₁ * ‖g‖) + ((D₁ + D₂) * ‖g‖) := add_le_add hfirst <|
      (ContinuousLinearMap.le_opNorm _ _).trans <|
        mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add elliptic integrated))
          (norm_nonneg _)
    _ = _ := by ring

end Semigroup

section Convolution

open Set

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

/-- Integration by parts in the common-force convolution. `D` is the
integrated semigroup difference, `ΔE` its derivative, `f` the common force and
`f'` its derivative. Interior derivatives and integrability suffice, with
continuity up to the endpoints and `D 0 = 0`. -/
theorem common_force_convolution_eq (D ΔE : ℝ → H →L[ℝ] H) (f f' : ℝ → H)
    {t : ℝ} (ht : 0 ≤ t) (hD0 : D 0 = 0)
    (hD : ContinuousOn D (Icc 0 t)) (hf : ContinuousOn f (Icc 0 t))
    (hderivD : ∀ s ∈ Ioo 0 t, HasDerivAt D (ΔE s) s)
    (hderivf : ∀ s ∈ Ioo 0 t, HasDerivAt f (f' s) s)
    (hi₁ : IntervalIntegrable (fun s ↦ ΔE (t - s) (f s)) volume 0 t)
    (hi₂ : IntervalIntegrable (fun s ↦ D (t - s) (f' s)) volume 0 t) :
    (∫ s in (0:ℝ)..t, ΔE (t - s) (f s)) =
      D t (f 0) + ∫ s in (0:ℝ)..t, D (t - s) (f' s) := by
  have dom (s : ℝ) (hs : s ∈ Icc 0 t) : t - s ∈ Icc 0 t :=
    ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩
  have hc : ContinuousOn (fun s ↦ D (t - s) (f s)) (Icc 0 t) :=
    (hD.comp (continuous_const.sub continuous_id).continuousOn dom).clm_apply hf
  have hd (s : ℝ) (hs : s ∈ Ioo 0 t) :
      HasDerivAt (fun s ↦ D (t - s) (f s))
        (D (t - s) (f' s) - ΔE (t - s) (f s)) s := by
    have hshift := (hderivD (t - s) ⟨sub_pos.mpr hs.2, sub_lt_self _ hs.1⟩).scomp s
      ((hasDerivAt_const s t).sub (hasDerivAt_id s))
    convert hshift.clm_apply (hderivf s hs) using 1
    simp [sub_eq_add_neg, add_comm]
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hc hd (hi₂.sub hi₁)
  rw [intervalIntegral.integral_sub hi₂ hi₁, sub_self, hD0, ContinuousLinearMap.zero_apply,
    sub_zero, zero_sub] at ftc
  calc
    _ = (∫ s in (0:ℝ)..t, D (t - s) (f' s)) -
        ((∫ s in (0:ℝ)..t, D (t - s) (f' s)) - ∫ s in (0:ℝ)..t, ΔE (t - s) (f s)) := by abel
    _ = _ := by rw [ftc]; abel

omit [CompleteSpace H] in
/-- The integrated common-force term has an error bounded by the operator
error `M` times the initial force norm and the time integral of `‖f'‖`. -/
theorem common_force_variation_bound (D : ℝ → H →L[ℝ] H) (f₀ : H) (f' : ℝ → H)
    {t M : ℝ} (ht : 0 ≤ t) (hD : ∀ s ∈ Icc 0 t, ‖D s‖ ≤ M)
    (hf' : IntervalIntegrable f' volume 0 t) :
    ‖D t f₀ + ∫ s in (0:ℝ)..t, D (t - s) (f' s)‖ ≤
      M * (‖f₀‖ + ∫ s in (0:ℝ)..t, ‖f' s‖) := by
  have ht' : t ∈ Icc (0:ℝ) t := ⟨ht, le_rfl⟩
  have hfirst := (D t).le_opNorm f₀ |>.trans <|
    mul_le_mul_of_nonneg_right (hD t ht') (norm_nonneg f₀)
  have hcomp : ‖∫ s in (0:ℝ)..t, D (t - s) (f' s)‖ ≤
      ∫ s in (0:ℝ)..t, M * ‖f' s‖ := by
    apply intervalIntegral.norm_integral_le_of_norm_le ht _ (hf'.norm.const_mul M)
    exact Filter.Eventually.of_forall fun s hs ↦
      ((D (t - s)).le_opNorm (f' s)).trans <|
        mul_le_mul_of_nonneg_right (hD _ ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1.le⟩) (norm_nonneg _)
  exact (norm_add_le _ _).trans <| by
    rw [intervalIntegral.integral_const_mul] at hcomp
    rw [mul_add]
    exact add_le_add hfirst hcomp

/-- The common-force convolution identity for a Bochner integrable weak
derivative. The force is given by the fundamental theorem of calculus, and
the operator primitive is the integrated semigroup difference. Fubini on the
triangle exchanges their integrals; no pointwise derivative of the force is used. -/
theorem common_force_convolution_weak (ΔE : ℝ → H →L[ℝ] H) (f f' : ℝ → H)
    {t : ℝ} (ht : 0 ≤ t) (hE : IntervalIntegrable ΔE volume 0 t)
    (hf' : IntervalIntegrable f' volume 0 t)
    (hFTC : ∀ s ∈ Icc 0 t, f s = f 0 + ∫ r in (0:ℝ)..s, f' r)
    (htri : Integrable (fun p : ℝ × ℝ ↦
      (Iic p.1).indicator (fun r ↦ ΔE (t - p.1) (f' r)) p.2)
      ((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 t)))) :
    (∫ s in (0:ℝ)..t, ΔE (t - s) (f s)) =
      (∫ s in (0:ℝ)..t, ΔE s) (f 0) +
        ∫ r in (0:ℝ)..t, (∫ s in (0:ℝ)..(t - r), ΔE s) (f' r) := by
  let μ := volume.restrict (Ioc 0 t)
  let g := fun s r ↦ (Iic s).indicator (fun q ↦ ΔE (t - s) (f' q)) r
  have hshift : IntervalIntegrable (fun s ↦ ΔE (t - s)) volume 0 t :=
    by simpa using (hE.comp_sub_left t).symm
  have hs₀ (s : ℝ) (hs : s ∈ Ioc 0 t) :
      (∫ r, g s r ∂μ) = ΔE (t - s) (∫ r in (0:ℝ)..s, f' r) := by
    have hSet : Iic s ∩ Ioc 0 t = Ioc 0 s := by
      ext r
      exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans hs.2⟩⟩
    change (∫ r, (Iic s).indicator (fun q ↦ ΔE (t - s) (f' q)) r ∂μ) = _
    dsimp [μ]
    rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, hSet,
      ← intervalIntegral.integral_of_le hs.1.le]
    apply ContinuousLinearMap.intervalIntegral_comp_comm
    exact hf'.mono_set (by rw [uIcc_of_le hs.1.le, uIcc_of_le ht]; exact Icc_subset_Icc_right hs.2)
  have hr₀ (r : ℝ) (hr : r ∈ Ioc 0 t) :
      (∫ s, g s r ∂μ) = (∫ s in (0:ℝ)..(t - r), ΔE s) (f' r) := by
    have hSet : Ici r ∩ Ioc 0 t = Icc r t := by
      ext s
      exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hr.1.trans_le h.1, h.2⟩⟩
    have hform : (fun s ↦ g s r) = (Ici r).indicator (fun s ↦ ΔE (t - s) (f' r)) := by
      funext s
      rfl
    dsimp only [μ]
    rw [hform, integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici, hSet,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr.2]
    have hi_r := hshift.mono_set (by
      rw [uIcc_of_le hr.2, uIcc_of_le ht]
      exact Icc_subset_Icc_left hr.1.le)
    rw [← ContinuousLinearMap.intervalIntegral_apply hi_r, intervalIntegral.integral_comp_sub_left, sub_self]
  have hi₀ : Integrable (fun s ↦ ΔE (t - s) (f 0)) μ :=
    (ContinuousLinearMap.apply ℝ H (f 0)).integrable_comp hshift.1
  have htri' : Integrable (Function.uncurry g) (μ.prod μ) := htri
  simp only [intervalIntegral.integral_of_le ht]
  change (∫ s, ΔE (t - s) (f s) ∂μ) = (∫ s, ΔE s ∂μ) (f 0) +
    ∫ r, (∫ s in (0:ℝ)..(t - r), ΔE s) (f' r) ∂μ
  calc
    _ = ∫ s, ΔE (t - s) (f 0) + (∫ r, g s r ∂μ) ∂μ := by
      apply integral_congr_ae
      exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
        change ΔE (t - s) (f s) = ΔE (t - s) (f 0) + (∫ r, g s r ∂μ)
        rw [hFTC s ⟨hs.1.le, hs.2⟩, map_add, hs₀ s hs]
    _ = (∫ s, ΔE (t - s) (f 0) ∂μ) + ∫ s, ∫ r, g s r ∂μ ∂μ :=
      integral_add hi₀ htri'.integral_prod_left
    _ = _ := by
      congr 1
      · change (∫ s, (ContinuousLinearMap.apply ℝ H (f 0)) (ΔE (t - s)) ∂μ) = _
        rw [(ContinuousLinearMap.apply ℝ H (f 0)).integral_comp_comm hshift.1]
        change (∫ s, ΔE (t - s) ∂μ) (f 0) = _
        dsimp [μ]
        rw [← intervalIntegral.integral_of_le ht, intervalIntegral.integral_comp_sub_left,
          sub_self, sub_zero, intervalIntegral.integral_of_le ht]
      · rw [integral_integral_swap htri']
        exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono hr₀)

omit [CompleteSpace H] in
/-- Boundedness of the filter difference and Bochner integrability of the
force derivative imply absolute integrability over the Fubini triangle. -/
theorem common_force_triangle_integrable (ΔE : ℝ → H →L[ℝ] H) (f' : ℝ → H)
    {t C : ℝ} (hC : 0 ≤ C)
    (hE : IntervalIntegrable ΔE volume 0 t) (hf' : IntervalIntegrable f' volume 0 t)
    (hbound : ∀ s ∈ Icc 0 t, ‖ΔE s‖ ≤ C) :
    Integrable (fun p : ℝ × ℝ ↦ (Iic p.1).indicator (fun r ↦ ΔE (t - p.1) (f' r)) p.2)
      ((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 t))) := by
  let μ := volume.restrict (Ioc 0 t)
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  let s : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}
  have hset : MeasurableSet s := measurableSet_le measurable_snd measurable_fst
  have hshift : IntervalIntegrable (fun r ↦ ΔE (t - r)) volume 0 t :=
    by simpa using (hE.comp_sub_left t).symm
  have hG : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ ΔE (t - p.1) (f' p.2)) (μ.prod μ) := by
    have hp : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (ΔE (t - p.1), f' p.2)) (μ.prod μ) :=
      hshift.1.aestronglyMeasurable.comp_fst.prodMk hf'.1.aestronglyMeasurable.comp_snd
    exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable hp
  have major : Integrable (fun p : ℝ × ℝ ↦ C * ‖f' p.2‖) (μ.prod μ) :=
    (hf'.norm.const_mul C).1.comp_snd μ
  change Integrable (s.indicator (fun p : ℝ × ℝ ↦ ΔE (t - p.1) (f' p.2))) (μ.prod μ)
  apply major.mono' (hG.indicator hset)
  have hmem : ∀ᵐ p : ℝ × ℝ ∂μ.prod μ, p.1 ∈ Ioc 0 t := by
    rw [Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioc)]
    exact (ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦ Filter.Eventually.of_forall fun _ ↦ hr
  filter_upwards [hmem] with p hp
  by_cases hs : p ∈ s
  · rw [indicator_of_mem hs]
    exact ((ΔE (t - p.1)).le_opNorm _).trans <|
      mul_le_mul_of_nonneg_right (hbound _ ⟨sub_nonneg.mpr hp.2, sub_le_self _ hp.1.le⟩) (norm_nonneg _)
  · rw [indicator_of_notMem hs, norm_zero]
    exact mul_nonneg hC (norm_nonneg _)

end Convolution

section SpatialGronwall

open Set

private theorem half_kernel_integral {a b : ℝ} :
    (∫ s in a..b, (b - s) ^ (-(1 / 2) : ℝ)) = 2 * Real.sqrt (b - a) := by
  rw [intervalIntegral.integral_comp_sub_left (fun q : ℝ ↦ q ^ (-(1 / 2) : ℝ)), sub_self,
    integral_rpow (Or.inl (by norm_num : -1 < (-(1 / 2) : ℝ)))]
  norm_num [← Real.sqrt_eq_rpow]
  ring

private theorem half_kernel_integrable (a b : ℝ) :
    IntervalIntegrable (fun r ↦ (b - r) ^ (-(1 / 2) : ℝ)) volume a b := by
  have h : IntervalIntegrable (fun r : ℝ ↦ r ^ (-(1 / 2) : ℝ)) volume 0 (b - a) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  simpa using (h.comp_sub_left b).symm

/-- Weakly singular Gronwall for the half-power Stokes smoothing kernel. Splitting a
short recent interval allows absorption at a maximum. The remaining integral has
a bounded coefficient, so ordinary Gronwall gives a bound independent of the mesh. -/
theorem spatial_half_kernel_gronwall (e : ℝ → ℝ) {T M C : ℝ}
    (hT : 0 ≤ T) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hcont : ContinuousOn e (Icc 0 T)) (hnonneg : ∀ s ∈ Icc 0 T, 0 ≤ e s)
    (ineq : ∀ s ∈ Icc 0 T, e s ≤ M + C * ∫ r in (0:ℝ)..s, (s - r) ^ (-(1 / 2) : ℝ) * e r) :
    ∀ t ∈ Icc 0 T, e t ≤ 2 * M * Real.exp (8 * C * (C + 1) * t) := by
  let L := 4 * (C + 1)
  let d := (L ^ 2)⁻¹
  have hL : 0 < L := by dsimp [L]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have sqrt_d : Real.sqrt d = L⁻¹ := by dsimp [d]; rw [Real.sqrt_inv, Real.sqrt_sq hL.le]
  have inv_root_d : d ^ (-(1 / 2) : ℝ) = L := by
    rw [Real.rpow_neg hd.le, ← Real.sqrt_eq_rpow, sqrt_d, inv_inv]
  have half : 2 * C * Real.sqrt d ≤ 1 / 2 := by
    rw [sqrt_d, ← div_eq_mul_inv, div_le_iff₀ hL]
    dsimp [L]
    linarith
  have simple (t : ℝ) (ht : t ∈ Icc 0 T) : e t ≤ 2 * M + (2 * C * L) * ∫ r in (0:ℝ)..t, e r := by
    obtain ⟨s, hs, hm⟩ := isCompact_Icc.exists_isMaxOn (⟨0, le_rfl, ht.1⟩ : (Icc 0 t).Nonempty)
      (hcont.mono (Icc_subset_Icc_right ht.2))
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    let b := max 0 (s - d)
    have hb0 : 0 ≤ b := le_max_left _ _
    have hbs : b ≤ s := max_le hs.1 (sub_le_self _ hd.le)
    have hclose : s - b ≤ d := sub_le_comm.mp (le_max_right (0:ℝ) (s - d))
    let k := fun r : ℝ ↦ (s - r) ^ (-(1 / 2) : ℝ)
    have hce : ContinuousOn e (uIcc 0 s) := by
      rw [uIcc_of_le hs.1]
      exact hcont.mono (Icc_subset_Icc_right hsT.2)
    have hk : IntervalIntegrable k volume 0 s := half_kernel_integrable _ _
    have he : IntervalIntegrable e volume 0 t := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le ht.1]
      exact hcont.mono (Icc_subset_Icc_right ht.2)
    have hknear : IntervalIntegrable k volume b s := hk.mono_set <| by
      rw [uIcc_of_le hbs, uIcc_of_le hs.1]
      exact Icc_subset_Icc_left hb0
    have hboth := hk.mul_continuousOn hce
    have hbothfar := hboth.mono_set (by
      rw [uIcc_of_le hb0, uIcc_of_le hs.1]
      exact Icc_subset_Icc_right hbs)
    have hbothnear := hboth.mono_set (by
      rw [uIcc_of_le hbs, uIcc_of_le hs.1]
      exact Icc_subset_Icc_left hb0)
    have far : (∫ r in (0:ℝ)..b, k r * e r) ≤ L * ∫ r in (0:ℝ)..t, e r := by
      have hein : IntervalIntegrable e volume 0 b := he.mono_set <| by
        rw [uIcc_of_le hb0, uIcc_of_le ht.1]
        exact Icc_subset_Icc_right (hbs.trans hs.2)
      have hbint : (∫ r in (0:ℝ)..b, e r) ≤ ∫ r in (0:ℝ)..t, e r :=
        intervalIntegral.integral_mono_interval (le_refl 0) hb0 (hbs.trans hs.2)
          (ae_restrict_iff' measurableSet_Ioc |>.mpr
            (Filter.Eventually.of_forall fun r hr ↦ hnonneg r ⟨hr.1.le, hr.2.trans ht.2⟩)) he
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hbint hL.le)
      by_cases hzero : b = 0
      · simp [hzero]
      · have hb : b = s - d := by
          apply max_eq_right
          by_contra! heq
          exact hzero (max_eq_left heq.le)
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_mono_on hb0 hbothfar (hein.const_mul L)
        intro r hr
        have hlag : d ≤ s - r := by linarith only [hr.2, hb]
        have hkernel := Real.rpow_le_rpow_of_nonpos hd hlag (by norm_num : (-(1/2) : ℝ) ≤ 0)
        rw [inv_root_d] at hkernel
        exact mul_le_mul_of_nonneg_right hkernel
          (hnonneg r ⟨hr.1, hr.2.trans (hbs.trans hsT.2)⟩)
    have near : (∫ r in b..s, k r * e r) ≤ (2 * Real.sqrt d) * e s := by
      calc
        _ ≤ ∫ r in b..s, k r * e s := by
          apply intervalIntegral.integral_mono_on hbs hbothnear (hknear.mul_const _)
          intro r hr
          exact mul_le_mul_of_nonneg_left (hm ⟨hb0.trans hr.1, hr.2.trans hs.2⟩)
            (Real.rpow_nonneg (sub_nonneg.mpr hr.2) _)
        _ = (2 * Real.sqrt (s - b)) * e s := by
          rw [intervalIntegral.integral_mul_const]
          change (∫ r in b..s, (s-r) ^ (-(1 / 2) : ℝ)) * e s = _
          rw [half_kernel_integral]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hclose) (by norm_num)) (hnonneg s hsT)
    have he_s := ineq s hsT
    change e s ≤ M + C * ∫ r in (0:ℝ)..s, k r * e r at he_s
    rw [← intervalIntegral.integral_add_adjacent_intervals hbothfar hbothnear] at he_s
    have sum := mul_le_mul_of_nonneg_left (add_le_add far near) hC
    have room := mul_le_mul_of_nonneg_right half (hnonneg s hsT)
    have leMax : e t ≤ e s := hm (show t ∈ Icc 0 t from ⟨ht.1, le_rfl⟩)
    nlinarith only [he_s, sum, room, leMax]
  let g := fun r ↦ e (max 0 (min r T))
  have hg : Continuous g := by
    rw [← continuousOn_univ]
    exact hcont.comp ((continuous_const.max (continuous_id.min continuous_const)).continuousOn)
      (fun r _ ↦ ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩)
  let D := 2 * C * L
  let F := fun x ↦ 2 * M + D * ∫ r in (0:ℝ)..x, g r
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hDeriv (x : ℝ) : HasDerivAt F (D * g x) x := by
    have h := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 x)
      hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
    exact (h.const_mul D).const_add (2 * M)
  have hOn (x : ℝ) (hx : x ∈ Icc 0 T) : g x = e x := by
    dsimp [g]
    rw [min_eq_left hx.2, max_eq_right hx.1]
  have hUpper (x : ℝ) (hx : x ∈ Icc 0 T) : e x ≤ F x := by
    have id : (∫ r in (0:ℝ)..x, e r) = ∫ r in (0:ℝ)..x, g r := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hx.1]
      exact fun r hr ↦ (hOn r ⟨hr.1, hr.2.trans hx.2⟩).symm
    simpa only [F, D, ← id] using simple x hx
  have hG := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := F) (f' := fun x ↦ D * g x) (a := 0) (b := T) (δ := 2 * M) (K := D) (ε := 0)
    (fun x _ ↦ (hDeriv x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hDeriv x).hasDerivWithinAt)
    (by simp [F, Real.norm_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hM)])
    (fun x hx ↦ by
      have hx' : x ∈ Icc 0 T := ⟨hx.1, hx.2.le⟩
      change ‖D * g x‖ ≤ D * ‖F x‖ + 0
      rw [hOn x hx', norm_mul, Real.norm_of_nonneg hD, Real.norm_of_nonneg (hnonneg x hx'), add_zero]
      exact mul_le_mul_of_nonneg_left ((hUpper x hx').trans (Real.le_norm_self _)) hD)
  intro t ht
  have h := (hUpper t ht).trans ((Real.le_norm_self _).trans (hG t ht))
  have hcoe : D = 8 * C * (C + 1) := by dsimp [D, L]; ring
  simpa only [gronwallBound_ε0, sub_zero, hcoe] using h

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The Galerkin mild error relative to the continuous velocity. The linear
defect `a` includes the initial term and common-force term. The integrand `b` is
the smoothed nonlinear force difference. A linear defect bound `C₀ h²` and the
half-power smoothing estimate give a uniform `O(h²)` mass error. -/
theorem spatial_mild_l2_bound (e a : ℝ → H) (b : ℝ → ℝ → H)
    {T C₀ C₁ h : ℝ} (hT : 0 ≤ T) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hcont : ContinuousOn e (Icc 0 T))
    (mild : ∀ t ∈ Icc 0 T, e t = a t - ∫ r in (0:ℝ)..t, b t r)
    (linear : ∀ t ∈ Icc 0 T, ‖a t‖ ≤ C₀ * h ^ 2)
    (semigroup : ∀ t ∈ Icc 0 T, ∀ r ∈ Ioo 0 t,
      ‖b t r‖ ≤ C₁ * ((t - r) ^ (-(1 / 2) : ℝ) * ‖e r‖)) :
    ∀ t ∈ Icc 0 T, ‖e t‖ ≤ (2 * C₀ * Real.exp (8 * C₁ * (C₁ + 1) * T)) * h ^ 2 := by
  have continuousNorm : ContinuousOn (fun t ↦ ‖e t‖) (Icc 0 T) := hcont.norm
  have bound (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖e t‖ ≤ C₀ * h ^ 2 + C₁ * ∫ r in (0:ℝ)..t, (t - r) ^ (-(1 / 2) : ℝ) * ‖e r‖ := by
    have hint : IntervalIntegrable (fun r ↦ (t - r) ^ (-(1 / 2) : ℝ) * ‖e r‖) volume 0 t :=
      (half_kernel_integrable 0 t).mul_continuousOn <| by
        rw [uIcc_of_le ht.1]
        exact continuousNorm.mono (Icc_subset_Icc_right ht.2)
    have hn : ∀ᵐ r : ℝ ∂volume, r ≠ t := by rw [ae_iff]; simp
    have hnorm : ‖∫ r in (0:ℝ)..t, b t r‖ ≤
        ∫ r in (0:ℝ)..t, C₁ * ((t - r) ^ (-(1 / 2) : ℝ) * ‖e r‖) :=
      intervalIntegral.norm_integral_le_of_norm_le ht.1
        (hn.mono fun r hrt hr ↦ semigroup t ht r ⟨hr.1, lt_of_le_of_ne hr.2 hrt⟩) (hint.const_mul C₁)
    rw [intervalIntegral.integral_const_mul] at hnorm
    rw [mild t ht]
    exact (norm_sub_le _ _).trans (add_le_add (linear t ht) hnorm)
  intro t ht
  refine (spatial_half_kernel_gronwall (fun s ↦ ‖e s‖) hT (mul_nonneg hC₀ (sq_nonneg h))
    hC₁ continuousNorm (fun s _ ↦ norm_nonneg (e s)) bound t ht).trans ?_
  calc
    _ ≤ 2 * (C₀ * h ^ 2) * Real.exp (8 * C₁ * (C₁ + 1) * T) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
      exact mul_le_mul_of_nonneg_left ht.2 (by positivity)
    _ = _ := by ring

end SpatialGronwall

section SpatialEnergy

variable {H V : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The `O(h)` energy-space error follows from the `O(h²)` mass error and
Ritz approximation. The inverse inequality is applied to the Galerkin velocity
minus its Ritz reference, both in the conforming subspace `S`. -/
theorem spatial_energy_from_mass (J : V →L[ℝ] H) (S : Submodule ℝ V)
    [S.HasOrthogonalProjection] (U u : V) (hU : U ∈ S)
    {h Cᵢ C₀ Cᵣ C₁ : ℝ} (hh : 0 < h) (hCᵢ : 0 ≤ Cᵢ)
    (inverse : ∀ v ∈ S, ‖v‖ ≤ (Cᵢ / h) * ‖J v‖)
    (massError : ‖J (U - u)‖ ≤ C₀ * h ^ 2)
    (ritzMass : ‖J (u - S.starProjection u)‖ ≤ Cᵣ * h ^ 2)
    (ritzEnergy : ‖u - S.starProjection u‖ ≤ C₁ * h) :
    ‖U - u‖ ≤ (Cᵢ * (C₀ + Cᵣ) + C₁) * h := by
  have hmem : U - S.starProjection u ∈ S := S.sub_mem hU (S.starProjection_apply_mem u)
  have id : U - S.starProjection u = (U - u) + (u - S.starProjection u) := by abel
  have hmass : ‖J (U - S.starProjection u)‖ ≤ (C₀ + Cᵣ) * h ^ 2 := by
    rw [id, map_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add massError ritzMass)
  have hinv := (inverse _ hmem).trans
    (mul_le_mul_of_nonneg_left hmass (div_nonneg hCᵢ hh.le))
  have hsplit : U - u = (U - S.starProjection u) - (u - S.starProjection u) := by abel
  rw [hsplit]
  calc
    _ ≤ ‖U - S.starProjection u‖ + ‖u - S.starProjection u‖ := norm_sub_le _ _
    _ ≤ (Cᵢ / h) * ((C₀ + Cᵣ) * h ^ 2) + C₁ * h := add_le_add hinv ritzEnergy
    _ = _ := by field_simp

end SpatialEnergy

section SpatialConvection

variable {W H V : Type*} [AddCommGroup W] [Module ℝ W]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The tested difference of two quadratic convection loads. `W` is the
common solenoidal space, `i` and `j` include the energy test space in `W` and
in the mass Hilbert space, and `inc` is the mass map on `W`. The skew identity
places the derivative on the energy test. The Hölder premise then bounds the load
using a velocity mass norm and the other velocity's essential supremum. -/
theorem convection_pairing_bound (B : W →ₗ[ℝ] W →ₗ[ℝ] H) (inc : W →ₗ[ℝ] H)
    (i : V →ₗ[ℝ] W) (j : V →L[ℝ] H) (linf : W → ℝ)
    (skew : ∀ a b c, ⟪B a b, inc c⟫_ℝ = -⟪B a c, inc b⟫_ℝ)
    (commute : ∀ χ, j χ = inc (i χ))
    (holder : ∀ a χ c, |⟪B a (i χ), inc c⟫_ℝ| ≤
      (‖inc a‖ * linf c) * ‖χ‖ ∧
      |⟪B a (i χ), inc c⟫_ℝ| ≤ (linf a * ‖inc c‖) * ‖χ‖)
    (Y Z : W) (χ : V) :
    |⟪B Y Y - B Z Z, j χ⟫_ℝ| ≤ (linf Y + linf Z) * ‖inc (Y - Z)‖ * ‖χ‖ := by
  have expand : B Y Y - B Z Z = B (Y - Z) Y + B Z (Y - Z) := by
    simp only [map_sub, LinearMap.sub_apply]; abel
  rw [expand, inner_add_left, commute, skew (Y - Z) Y, skew Z (Y - Z)]
  calc
    _ ≤ |(-⟪B (Y - Z) (i χ), inc Y⟫_ℝ)| + |(-⟪B Z (i χ), inc (Y - Z)⟫_ℝ)| :=
      abs_add_le _ _
    _ ≤ (‖inc (Y - Z)‖ * linf Y) * ‖χ‖ + (linf Z * ‖inc (Y - Z)‖) * ‖χ‖ := by
      rw [abs_neg, abs_neg]
      exact add_le_add (holder (Y - Z) χ Y).1 (holder Z χ (Y - Z)).2
    _ = _ := by ring

variable [CompleteSpace H] [CompleteSpace V]

/-- Bounds the mass-pairing dual norm of the nonlinear force difference,
represented by the adjoint of the energy-space inclusion. The pairing lemma supplies
the estimate for every test vector. Testing with the adjoint vector realizes its norm. -/
theorem convection_dual_bound (B : W →ₗ[ℝ] W →ₗ[ℝ] H) (inc : W →ₗ[ℝ] H)
    (i : V →ₗ[ℝ] W) (j : V →L[ℝ] H) (linf : W → ℝ) (nonneg : ∀ a, 0 ≤ linf a)
    (skew : ∀ a b c, ⟪B a b, inc c⟫_ℝ = -⟪B a c, inc b⟫_ℝ)
    (commute : ∀ χ, j χ = inc (i χ))
    (holder : ∀ a χ c, |⟪B a (i χ), inc c⟫_ℝ| ≤
      (‖inc a‖ * linf c) * ‖χ‖ ∧
      |⟪B a (i χ), inc c⟫_ℝ| ≤ (linf a * ‖inc c‖) * ‖χ‖)
    (Y Z : W) :
    ‖j.adjoint (B Y Y - B Z Z)‖ ≤ (linf Y + linf Z) * ‖inc (Y - Z)‖ := by
  let f := B Y Y - B Z Z
  let g := j.adjoint f
  change ‖g‖ ≤ _
  have pair := convection_pairing_bound B inc i j linf skew commute holder Y Z g
  change |⟪f, j g⟫_ℝ| ≤ _ at pair
  rw [← j.adjoint_inner_left, show j.adjoint f = g from rfl, real_inner_self_eq_norm_sq,
    abs_of_nonneg (sq_nonneg _)] at pair
  by_cases hg : ‖g‖ = 0
  · rw [hg]
    exact mul_nonneg (add_nonneg (nonneg Y) (nonneg Z)) (norm_nonneg _)
  · exact (mul_le_mul_iff_left₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hg))).mp <|
      by simpa only [pow_two] using pair

end SpatialConvection

end LRISAV
