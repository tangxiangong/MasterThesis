import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Geometry of the inverse Laplace contour. Scaling the contour radius
by the observation time eliminates that time from its total mass. -/

namespace LRISAV
open MeasureTheory Set
open scoped Real

/-- The sector contour point with scaled radius `r` and angle `a` at time `t`. -/
noncomputable def sectorPoint (t r a : ℝ) : ℂ :=
  ((r / t : ℝ) : ℂ) * Complex.exp (a * Complex.I)

/-- Oriented radial contour weight in the outward direction, omitting the
common inverse Laplace constant. The inward ray uses its negative. -/
noncomputable def rayWeight (r a : ℝ) : ℂ :=
  Complex.exp ((r : ℂ) * Complex.exp (a * Complex.I)) / r

/-- Weight on the unit scaled arc when the angular parameter increases. -/
noncomputable def arcWeight (a : ℝ) : ℂ :=
  Complex.I * Complex.exp (Complex.exp (a * Complex.I))

/-- The sector point has radius `r/t` and satisfies the sector inequality
everywhere between the lower and upper rays. -/
theorem scaled_sector {t r a θ : ℝ} (ht : 0 < t) (hr : 0 ≤ r)
    (ha : |a| ≤ θ) (hθ : θ ≤ Real.pi) :
    ‖sectorPoint t r a‖ = r/t ∧
    Real.cos θ * ‖sectorPoint t r a‖ ≤ (sectorPoint t r a).re := by
  have h : 0 ≤ r/t := div_nonneg hr ht.le
  have hn : ‖sectorPoint t r a‖ = r/t := by
    simp [sectorPoint, Complex.norm_exp_ofReal_mul_I, abs_of_nonneg hr, abs_of_pos ht]
  refine ⟨hn, ?_⟩
  rw [hn, sectorPoint, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, mul_comm]
  apply mul_le_mul_of_nonneg_left _ h
  simpa using Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg a) hθ ha

/-- Scaling each ray by time cancels the time and direction in
`exp(t z) dz/z`. This equality includes the complex phase. -/
theorem scaled_ray_weight {t r a : ℝ} (ht : 0 < t) (hr : 0 < r) :
    Complex.exp ((t : ℂ) * sectorPoint t r a) *
      (Complex.exp (a * Complex.I) / t) / sectorPoint t r a = rayWeight r a := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have harg : (t : ℂ) * sectorPoint t r a = (r : ℂ) * Complex.exp (a * Complex.I) := by
    unfold sectorPoint
    push_cast
    field_simp
  rw [harg]
  simp only [sectorPoint, Complex.ofReal_div, rayWeight]
  field_simp [ht', hr', Complex.exp_ne_zero]

/-- The circular arc gives the corresponding angular weight. -/
theorem scaled_arc_weight {t a : ℝ} (ht : 0 < t) :
    Complex.exp ((t : ℂ) * sectorPoint t 1 a) *
      (Complex.I * sectorPoint t 1 a) / sectorPoint t 1 a = arcWeight a := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have harg : (t : ℂ) * sectorPoint t 1 a = Complex.exp (a * Complex.I) := by
    unfold sectorPoint
    push_cast
    field_simp
  have hz : sectorPoint t 1 a ≠ 0 := by
    simp [sectorPoint, ht.ne', Complex.exp_ne_zero]
  rw [harg, arcWeight]
  field_simp

/-- On either ray the absolute integrand is `exp(r cos a)/r`,
so its integral is dominated by a decaying real exponential. -/
theorem ray_weight_budget (a : ℝ) (ha : Real.cos a < 0) :
    IntegrableOn (fun r => ‖rayWeight r a‖) (Ioi 1) ∧
    (∫ r in Ioi (1 : ℝ), ‖rayWeight r a‖) ≤ -Real.exp (Real.cos a) / Real.cos a := by
  have hdom : ∀ r ∈ Ioi (1 : ℝ), ‖rayWeight r a‖ ≤ Real.exp (Real.cos a * r) := by
    intro r hr
    have hr' : 1 < r := hr
    rw [rayWeight, norm_div, Complex.norm_exp, Complex.re_ofReal_mul,
      Complex.exp_ofReal_mul_I_re, Complex.norm_real, Real.norm_of_nonneg (by linarith),
      mul_comm r]
    exact div_le_self (Real.exp_pos _).le hr'.le
  have he := integrableOn_exp_mul_Ioi ha 1
  have hi : IntegrableOn (fun r => ‖rayWeight r a‖) (Ioi 1) := by
    have hm : Measurable (fun r => ‖rayWeight r a‖) := by
      unfold rayWeight
      apply Measurable.norm
      apply Measurable.div <;> fun_prop
    apply he.mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    simpa only [Real.norm_eq_abs, abs_norm] using hdom r hr
  refine ⟨hi, ?_⟩
  have := integral_mono_ae hi he ((ae_restrict_mem measurableSet_Ioi).mono hdom)
  simpa [integral_exp_mul_Ioi ha] using this

/-- The arc length weight has absolute value at most `exp 1`; the
integration interval has length `2θ`. -/
theorem arc_weight_budget {θ : ℝ} (hθ : 0 ≤ θ) :
    (∫ a in -θ..θ, ‖arcWeight a‖) ≤ 2 * θ * Real.exp 1 := by
  have hf : Continuous (fun a => ‖arcWeight a‖) := by unfold arcWeight; fun_prop
  calc
    _ ≤ ∫ _a in -θ..θ, Real.exp 1 := by
      apply intervalIntegral.integral_mono_on (by linarith) (hf.intervalIntegrable _ _) intervalIntegrable_const
      intro a _
      simpa [arcWeight, Complex.norm_exp, Complex.exp_ofReal_mul_I_re]
        using Real.exp_le_exp.mpr (Real.cos_le_one a)
    _ = _ := by simp; ring

/-- The ray also integrates the individual-resolvent majorant, which
contains an additional reciprocal radius. Both signs of the ray satisfy
the same estimate since the real part depends only on its cosine. -/
theorem ray_extra_integrable {t a : ℝ} (ht : 0 < t) (ha : Real.cos a < 0) :
    IntegrableOn (fun r => ‖rayWeight r a‖ / ‖sectorPoint t r a‖) (Ioi 1) := by
  have hi := (ray_weight_budget a ha).1
  apply (hi.const_mul t).mono'
  · apply Measurable.aestronglyMeasurable
    apply Measurable.div
    · unfold rayWeight
      apply Measurable.norm
      apply Measurable.div <;> fun_prop
    · unfold sectorPoint
      fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr' : 1 < r := hr
    have hn : ‖sectorPoint t r a‖ = r / t := by
      simp [sectorPoint, abs_of_pos (zero_lt_one.trans hr'), abs_of_pos ht]
    rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)), hn,
      div_le_iff₀ (div_pos (zero_lt_one.trans hr') ht)]
    calc
      ‖rayWeight r a‖ ≤ ‖rayWeight r a‖ * r := le_mul_of_one_le_right (norm_nonneg _) hr'.le
      _ = _ := by field_simp

/-- The compact arc has nonzero radius, hence integrates both absolute
weights appearing in the individual and difference resolvent bounds. -/
theorem arc_extra_integrable {t θ : ℝ} (ht : 0 < t) :
    IntegrableOn (fun a => ‖arcWeight a‖) (Icc (-θ) θ) ∧
    IntegrableOn (fun a => ‖arcWeight a‖ / ‖sectorPoint t 1 a‖) (Icc (-θ) θ) := by
  have hc : Continuous (fun a => ‖arcWeight a‖) := by unfold arcWeight; fun_prop
  refine ⟨hc.integrableOn_Icc, Continuous.integrableOn_Icc ?_⟩
  apply hc.div
  · unfold sectorPoint
    fun_prop
  · intro a
    simp [sectorPoint, ht.ne']

end LRISAV
