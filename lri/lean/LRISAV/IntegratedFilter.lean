import LRISAV.Complexification
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Integration of the Stokes semigroup defined by continuous functional
calculus of the inverse Stokes operator. The zero spectral value is
included, as required for Galerkin operators extended by zero. -/

namespace LRISAV

open MeasureTheory Set
open scoped Topology ContinuousFunctionalCalculus

/-- The inverse-spectrum exponential has the exact scalar primitive on
nonnegative spectrum. The value at time zero does not affect the integral. -/
theorem inverse_heat_scalar_primitive {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) :
    (∫ s in (0 : ℝ)..t, inverseHeat s x) = x - inverseHeat t x * x := by
  rcases hx.eq_or_lt with hx | hx
  · have hz (s : ℝ) : inverseHeat s 0 = 0 := by simp [inverseHeat]
    simp [← hx, hz]
  have hval : (∫ s in (0 : ℝ)..t, inverseHeat s x) = ∫ s in (0 : ℝ)..t, Real.exp (-s / x) := by
    rw [intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le]
    apply integral_congr_ae
    exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs => (inverse_heat_values hs.1 hx).1
  rw [hval, (inverse_heat_values ht hx).1]
  have hd (s : ℝ) : HasDerivAt (fun r => -Real.exp (-r / x) * x) (Real.exp (-s / x)) s := by
    have h := (Real.hasDerivAt_exp (-s / x)).comp s
      (((hasDerivAt_id s).neg).div_const x)
    convert (h.neg.mul_const x) using 1
    simp only [neg_div]
    field_simp
  have hc : Continuous (fun s => Real.exp (-s / x)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hc.intervalIntegrable 0 t)]
  simp
  ring

section FunctionalCalculus

variable {A : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℝ A]
  [IsometricContinuousFunctionalCalculus ℝ A IsSelfAdjoint]

/-- The heat multiplier as a compact-spectrum continuous function. -/
noncomputable def inverseHeatSymbol (K : A) (t : ℝ) : C(spectrum ℝ K, ℝ) :=
  ⟨fun x => inverseHeat t x,
    (expNegInvGlue.contDiff (n := 0)).continuous.comp (continuous_subtype_val.div_const t)⟩

omit [StarRing A] [IsometricContinuousFunctionalCalculus ℝ A IsSelfAdjoint] in
/-- The inverse spectrum symbol is continuous in time in the uniform
norm for positive times, including when the spectrum contains zero. -/
theorem inverse_heat_symbol_continuousOn (K : A) :
    ContinuousOn (inverseHeatSymbol K) (Ioi 0) := by
  apply ContinuousMap.continuousOn_of_continuousOn_uncurry
  change ContinuousOn (fun p : ℝ × spectrum ℝ K => expNegInvGlue ((p.2 : ℝ) / p.1))
    (Ioi 0 ×ˢ univ)
  apply (expNegInvGlue.contDiff (n := 0)).continuous.comp_continuousOn
  exact (continuous_subtype_val.comp continuous_snd).continuousOn.div continuous_fst.continuousOn
    (fun _ hp => (mem_Ioi.mp hp.1).ne')

/-- Uniform contraction of the scalar heat multiplier on the nonnegative
inverse spectrum. -/
theorem inverse_heat_symbol_norm_le_one (K : A)
    (hs : ∀ x ∈ spectrum ℝ K, 0 ≤ x) {t : ℝ} (ht : 0 < t) :
    ‖inverseHeatSymbol K t‖ ≤ 1 := by
  apply (ContinuousMap.norm_le _ zero_le_one).mpr
  intro x
  change ‖inverseHeat t (x : ℝ)‖ ≤ 1
  rcases (hs x x.2).eq_or_lt with hx | hx
  · simp [← hx, inverseHeat]
  · rw [(inverse_heat_values ht hx).1, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) hx.le)

/-- The time-dependent heat symbol is Bochner integrable against ordinary
time measure despite the possible loss of norm continuity at zero. -/
theorem inverse_heat_symbol_integrable (K : A)
    (hs : ∀ x ∈ spectrum ℝ K, 0 ≤ x) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (inverseHeatSymbol K) volume 0 t := by
  rw [intervalIntegrable_iff, uIoc_of_le ht]
  have hc := (inverse_heat_symbol_continuousOn K).mono
    (show Ioc (0 : ℝ) t ⊆ Ioi 0 from fun _ h => h.1)
  have hb : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 t) :=
    integrableOn_const (measure_Ioc_lt_top.ne)
  exact hb.mono' (hc.aestronglyMeasurable measurableSet_Ioc)
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs' =>
      inverse_heat_symbol_norm_le_one K hs hs'.1)

/-- The operator heat filter is norm-continuous at positive times. The
statement allows either the identity or a Galerkin projection at time zero. -/
theorem inverse_cfc_heat_continuousOn (K : A) (hK : IsSelfAdjoint K)
    (E : ℝ → A) (hE : ∀ t > 0, E t = cfc (inverseHeat t) K) :
    ContinuousOn E (Ioi 0) := by
  refine ((cfcL hK).continuous.comp_continuousOn (inverse_heat_symbol_continuousOn K)).congr ?_
  intro s hs
  rw [hE s hs, cfc_eq_cfcL hK (inverse_heat_continuous hs).1.continuousOn]
  rfl

variable [CompleteSpace A]

/-- The inverse-spectrum heat family has a Bochner integral in the
operator norm. The primitive is the inverse Stokes operator minus its
composition with the heat filter. At time zero it suffices that the
specified zero-time filter fixes the inverse operator. -/
theorem inverse_cfc_heat_integral (K : A) (hK : IsSelfAdjoint K)
    (hs : ∀ x ∈ spectrum ℝ K, 0 ≤ x) (E : ℝ → A) (hE : ∀ t > 0, E t = cfc (inverseHeat t) K)
    (hzero : E 0 * K = K) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable E volume 0 t ∧
      (∫ s in (0 : ℝ)..t, E s) = K - E t * K := by
  rcases ht.eq_or_lt with ht | ht
  · subst t
    simp [hzero]
  let F := inverseHeatSymbol K
  let L : C(spectrum ℝ K, ℝ) →L[ℝ] A := cfcL hK
  have hf := inverse_heat_symbol_integrable K hs ht.le
  have hjoin (s : ℝ) (hs : s ∈ Ioc 0 t) : L (F s) = E s := by
    rw [hE s hs.1, cfc_eq_cfcL hK (inverse_heat_continuous hs.1).1.continuousOn]
    rfl
  refine ⟨(show IntervalIntegrable (fun s => L (F s)) volume 0 t from
    ⟨L.integrable_comp hf.1, L.integrable_comp hf.2⟩).congr (by
      rw [uIoc_of_le ht.le]
      exact hjoin), ?_⟩
  have hshift : (∫ s in (0 : ℝ)..t, E s) = ∫ s in (0 : ℝ)..t, L (F s) := by
    rw [intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le]
    exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => (hjoin s hs).symm)
  let I : C(spectrum ℝ K, ℝ) := (ContinuousMap.id ℝ).restrict (spectrum ℝ K)
  have hsymbol : (∫ s in (0 : ℝ)..t, F s) = I - F t * I := by
    ext x
    let ev : C(spectrum ℝ K, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ x
    change ev (∫ s in (0 : ℝ)..t, F s) = ev (I - F t * I)
    rw [← ev.intervalIntegral_comp_comm hf]
    exact inverse_heat_scalar_primitive ht (hs x x.2)
  rw [hshift, L.intervalIntegral_comp_comm hf, hsymbol]
  have hId : (cfcHom (R := ℝ) hK) I = K := cfcHom_id hK
  change (cfcHom (R := ℝ) hK) (I - F t * I) = _
  rw [map_sub, map_mul, hId, hE t ht, cfc_eq_cfcL hK (inverse_heat_continuous ht).1.continuousOn]
  rfl

end FunctionalCalculus

/-- An integrable force remains integrable under a uniformly bounded
positive-time convolution. Norm-continuity of the heat operator is
used only on the open interval, which excludes its zero-time value. -/
theorem positive_time_convolution_integrable {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (E : ℝ → H →L[ℝ] H) (f : ℝ → H) {t C : ℝ} (ht : 0 ≤ t)
    (hc : ContinuousOn E (Ioi 0)) (hbound : ∀ s > 0, ‖E s‖ ≤ C)
    (hf : IntervalIntegrable f volume 0 t) :
    IntervalIntegrable (fun r => E (t - r) (f r)) volume 0 t := by
  rw [intervalIntegrable_iff, uIoc_of_le ht, integrableOn_Ioc_iff_integrableOn_Ioo]
  have hforce : IntegrableOn f (Ioo 0 t) := hf.1.mono_set Ioo_subset_Ioc_self
  have hheat : ContinuousOn (fun r => E (t - r)) (Ioo 0 t) :=
    hc.comp (continuous_const.sub continuous_id).continuousOn
      (fun _ hr => sub_pos.mpr hr.2)
  have hmeas := (ContinuousLinearMap.apply ℝ H).aestronglyMeasurable_comp₂
    hforce.aestronglyMeasurable (hheat.aestronglyMeasurable measurableSet_Ioo)
  refine (hforce.norm.const_mul C).mono' hmeas ?_
  exact (ae_restrict_mem (μ := volume) measurableSet_Ioo).mono fun r hr =>
    ((E (t - r)).le_opNorm (f r)).trans
      (mul_le_mul_of_nonneg_right (hbound _ (sub_pos.mpr hr.2)) (norm_nonneg _))

section RealOperators

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable (b : HilbertBasis ι ℝ H)

private theorem complexified_spectrum_nonnegative (K : H →L[ℝ] H) (hK : K.IsPositive) :
    ∀ x ∈ spectrum ℝ (complexifyOperator b K), 0 ≤ x := by
  intro x hx
  exact spectrum_nonneg_of_nonneg
    ((ContinuousLinearMap.nonneg_iff_isPositive _).mpr (complexifyOperator_positive b hK)) hx

/-- Positive-time operator norm continuity of inverse-Stokes heat on
the real Hilbert space. The common complex chart transports the real
functional calculus without changing the operator norm. -/
theorem real_inverse_heat_continuousOn (K : H →L[ℝ] H) (hK : K.IsPositive)
    (E : ℝ → H →L[ℝ] H) (hE : ∀ t > 0, E t = realOperatorCfc b (inverseHeat t) K) :
    ContinuousOn E (Ioi 0) := by
  let J := restrictComplexOperator b
  have hc := inverse_cfc_heat_continuousOn (complexifyOperator b K)
    (complexifyOperator_positive b hK).isSelfAdjoint
    (fun t => cfc (inverseHeat t) (complexifyOperator b K)) (fun _ _ => rfl)
  exact (J.continuous.comp_continuousOn hc).congr (fun t ht => hE t ht)

/-- The real inverse-Stokes heat filter is contractive at every positive
time. The estimate is uniform in the continuum and Galerkin spectra. -/
theorem real_inverse_heat_contractive (K : H →L[ℝ] H) (hK : K.IsPositive) {t : ℝ}
    (ht : 0 < t) : ‖realOperatorCfc b (inverseHeat t) K‖ ≤ 1 := by
  rw [← complexifyOperator_norm b, complexify_realOperatorCfc]
  exact inverse_stokes_filter_contraction ht (complexified_spectrum_nonnegative b K hK)

/-- The mild-solution convolution of the actual real inverse-Stokes
heat filter is Bochner integrable for every locally integrable force. -/
theorem real_inverse_heat_convolution_integrable (K : H →L[ℝ] H) (hK : K.IsPositive)
    (E : ℝ → H →L[ℝ] H) (hE : ∀ s > 0, E s = realOperatorCfc b (inverseHeat s) K)
    (f : ℝ → H) {t : ℝ} (ht : 0 ≤ t) (hf : IntervalIntegrable f volume 0 t) :
    IntervalIntegrable (fun r => E (t - r) (f r)) volume 0 t :=
  positive_time_convolution_integrable E f (C := 1) ht
    (real_inverse_heat_continuousOn b K hK E hE)
    (fun s hs => by rw [hE s hs]; exact real_inverse_heat_contractive b K hK hs) hf

/-- The real inverse-Stokes heat filter integrates in the operator norm.
The result uses the projected initial value when the inverse has an
orthogonal null-space extension and the identity otherwise. -/
theorem real_inverse_heat_integral (K : H →L[ℝ] H) (hK : K.IsPositive)
    (E : ℝ → H →L[ℝ] H) (hE : ∀ t > 0, E t = realOperatorCfc b (inverseHeat t) K)
    (hzero : E 0 * K = K) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable E volume 0 t ∧ (∫ s in (0 : ℝ)..t, E s) = K - E t * K := by
  let φ := complexifyOperatorHom b
  let ψ := restrictComplexOperator b
  let G := fun s => φ (E s)
  have hG (s : ℝ) (hs : 0 < s) : G s = cfc (inverseHeat s) (φ K) := by
    change complexifyOperator b (E s) = cfc (inverseHeat s) (complexifyOperator b K)
    rw [hE s hs, complexify_realOperatorCfc]
  have hG0 : G 0 * φ K = φ K := by
    change φ (E 0) * φ K = φ K
    rw [← map_mul, hzero]
  have hpos := complexifyOperator_positive b hK
  obtain ⟨hint, hprim⟩ := inverse_cfc_heat_integral (complexifyOperator b K) hpos.isSelfAdjoint
    (complexified_spectrum_nonnegative b K hK) G hG hG0 ht
  have hEq (s : ℝ) : ψ (G s) = E s := restrict_complexifyOperator b (E s)
  refine ⟨(show IntervalIntegrable (fun s => ψ (G s)) volume 0 t from
    ⟨ψ.integrable_comp hint.1, ψ.integrable_comp hint.2⟩).congr (fun s _ => hEq s), ?_⟩
  calc
    _ = ψ (∫ s in (0 : ℝ)..t, G s) := by
      rw [← ψ.intervalIntegral_comp_comm hint]
      simp only [hEq]
    _ = _ := by
      rw [hprim, map_sub]
      change ψ (φ K) - ψ (φ (E t) * φ K) = _
      rw [← map_mul]
      exact congrArg₂ (· - ·) (restrict_complexifyOperator b K)
        (restrict_complexifyOperator b (E t * K))

/-- The integrated filter vanishes continuously at zero in operator
norm, even when the heat filter itself is only strongly continuous there. -/
theorem real_inverse_heat_primitive_norm (K : H →L[ℝ] H) (hK : K.IsPositive)
    (E : ℝ → H →L[ℝ] H) (hE : ∀ t > 0, E t = realOperatorCfc b (inverseHeat t) K)
    (hzero : E 0 * K = K) {t : ℝ} (ht : 0 ≤ t) :
    ‖K - E t * K‖ ≤ t := by
  rw [← (real_inverse_heat_integral b K hK E hE hzero ht).2]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
    (f := E) (C := 1) (fun s hs => by
      rw [uIoc_of_le ht] at hs
      rw [hE s hs.1]
      exact real_inverse_heat_contractive b K hK hs.1)
  simpa only [one_mul, sub_zero, abs_of_nonneg ht] using h

/-- The difference of two inverse-Stokes heat filters has the exact
operator primitive used in the common-force convolution estimate. The
difference is Bochner integrable on the whole observation interval. -/
theorem real_inverse_heat_difference_integral (Kh K : H →L[ℝ] H)
    (hKh : Kh.IsPositive) (hK : K.IsPositive)
    (Eh E : ℝ → H →L[ℝ] H)
    (hEh : ∀ t > 0, Eh t = realOperatorCfc b (inverseHeat t) Kh)
    (hE : ∀ t > 0, E t = realOperatorCfc b (inverseHeat t) K)
    (hzeroₕ : Eh 0 * Kh = Kh) (hzero : E 0 * K = K) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s => Eh s - E s) volume 0 t ∧
      (∫ s in (0 : ℝ)..t, Eh s - E s) = (Kh - Eh t * Kh) - (K - E t * K) := by
  obtain ⟨hih, hph⟩ := real_inverse_heat_integral b Kh hKh Eh hEh hzeroₕ ht
  obtain ⟨hi, hp⟩ := real_inverse_heat_integral b K hK E hE hzero ht
  exact ⟨hih.sub hi, by rw [intervalIntegral.integral_sub hih hi, hph, hp]⟩

end RealOperators

end LRISAV
