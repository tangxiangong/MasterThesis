import LRISAV.ContourGeometry
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Scalar inversion of the integrated Stokes resolvent. -/

namespace LRISAV
open Complex Filter MeasureTheory Set
open scoped Interval Topology Real

/-- The rational resolvent multiplier at a nonnegative eigenvalue of the
inverse Stokes operator. The value at the null mode is zero. -/
noncomputable def scalarStokesResolvent (μ z : ℂ) : ℂ := μ / (1 + z * μ)

/-- The integrated Stokes semigroup multiplier at inverse eigenvalue `μ`.
This formula extends by zero to `μ = 0`. -/
noncomputable def scalarIntegratedSemigroup (t μ : ℝ) : ℂ :=
  (μ : ℂ) * (1 - Complex.exp (-(t : ℂ) / μ))

/-- The primitive equals the integral of the scalar Stokes semigroup.
The extended semigroup acts by zero on the kernel of the inverse operator. -/
theorem scalarIntegratedSemigroup_interval (t μ : ℝ) :
    scalarIntegratedSemigroup t μ =
      ∫ s in (0 : ℝ)..t, if μ = 0 then 0 else Complex.exp (-(s : ℂ) / μ) := by
  by_cases hμ : μ = 0
  · simp [hμ, scalarIntegratedSemigroup]
  have hμ' : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ
  have hderiv (s : ℝ) :
      HasDerivAt (fun r : ℝ => -(μ : ℂ) * Complex.exp (-(r : ℂ) / μ))
        (Complex.exp (-(s : ℂ) / μ)) s := by
    have h := (((hasDerivAt_id (s : ℂ)).neg.div_const (μ : ℂ)).cexp.const_mul (-(μ : ℂ)))
    convert h.comp_ofReal using 1
    field_simp [hμ']
    simp only [Pi.neg_apply, id_eq, neg_div]
  have hcont : Continuous (fun s : ℝ => Complex.exp (-(s : ℂ) / μ)) := by fun_prop
  simp only [if_neg hμ]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
    (hcont.intervalIntegrable _ _)]
  simp [scalarIntegratedSemigroup]
  ring

private noncomputable def scalarRay (t μ a r : ℝ) : ℂ :=
  rayWeight r a * scalarStokesResolvent μ (sectorPoint t r a)

private noncomputable def scalarArc (t μ r a : ℝ) : ℂ :=
  Complex.I * Complex.exp ((r : ℂ) * Complex.exp (a * Complex.I)) *
    scalarStokesResolvent μ (sectorPoint t r a)

/-- The oriented scalar contour integral for the integrated Stokes semigroup,
before multiplication by the inverse Laplace constant. -/
noncomputable def scaledScalarStokesContour (t θ μ : ℝ) : ℂ :=
  -(∫ r in Ioi (1 : ℝ), scalarRay t μ (-θ) r) +
    (∫ a in Icc (-θ) θ, arcWeight a * scalarStokesResolvent μ (sectorPoint t 1 a)) +
    ∫ r in Ioi (1 : ℝ), scalarRay t μ θ r

/-- The zero inverse eigenvalue contributes zero to the contour integral and
to the integrated semigroup. -/
theorem scalarInversion_zero (t θ : ℝ) :
    scaledScalarStokesContour t θ 0 = (2 * (Real.pi : ℂ) * Complex.I) * scalarIntegratedSemigroup t 0 := by
  simp [scaledScalarStokesContour, scalarRay, scalarStokesResolvent, scalarIntegratedSemigroup]

/-- Partial fractions for the rational contour multiplier. The right-hand
side is the difference of the two kernels centered at its simple poles. -/
theorem scalarStokesResolvent_partialFractions {t μ z : ℂ}
    (ht : t ≠ 0) (hμ : μ ≠ 0) (hz : z ≠ 0) (hpole : z + t / μ ≠ 0) :
    scalarStokesResolvent μ (z / t) / z =
      μ * (z⁻¹ - (z + t / μ)⁻¹) := by
  have heq : μ * (z + t / μ) = t + μ * z := by field_simp; ring
  have hden : t + μ * z ≠ 0 := heq ▸ mul_ne_zero hμ hpole
  unfold scalarStokesResolvent
  field_simp [hden]
  ring_nf
  linear_combination (μ * z) * (mul_inv_cancel₀ hden)

private noncomputable def scalarPoleIntegrand (c z : ℂ) : ℂ := (z - c)⁻¹ * Complex.exp z

private theorem circleIntegral_pole_eq {R : ℝ} {c : ℂ} (hc : ‖c‖ < R) :
    circleIntegral (scalarPoleIntegrand c) 0 R = (2 * (Real.pi : ℂ) * Complex.I) * Complex.exp c := by
  have := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
    (f := Complex.exp) (s := ∅) (c := 0) Set.countable_empty
    (show c ∈ Metric.ball (0 : ℂ) R from by simpa [Metric.mem_ball, dist_zero_right] using hc)
    Complex.continuous_exp.continuousOn (fun z _ => Complex.differentiable_exp z)
  exact this

private noncomputable def scaledScalarIntegrand (t μ : ℝ) (z : ℂ) : ℂ :=
  Complex.exp z * (scalarStokesResolvent μ (z / t) / z)

private theorem pole_circleIntegrable {c : ℂ} {R : ℝ} (hc : ‖c‖ < R) :
    CircleIntegrable (scalarPoleIntegrand c) 0 R := by
  refine ContinuousOn.circleIntegrable ((norm_nonneg c).trans_lt hc).le ?_
  apply ContinuousOn.mul
  · exact (continuous_id.sub continuous_const).continuousOn.inv₀ (fun z hz => by
        have hz' : ‖z‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hz
        intro heq
        have h : z = c := sub_eq_zero.mp heq
        exact (ne_of_lt hc) (h ▸ hz'))
  · exact Complex.continuous_exp.continuousOn

/-- For a circle enclosing both poles, Cauchy's formula evaluates the contour
integral of the integrated scalar resolvent. The radius is in the scaled
variable `z`, where the poles are `0` and `-t/μ`. -/
theorem scaledScalar_circle_integral {t μ R : ℝ} (ht : 0 < t) (hμ : 0 < μ)
    (hR : t / μ < R) :
    circleIntegral (scaledScalarIntegrand t μ) 0 R =
      (2 * (Real.pi : ℂ) * Complex.I) * scalarIntegratedSemigroup t μ := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hμ' : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
  have hR₀ : 0 < R := (div_pos ht hμ).trans hR
  let c : ℂ := -(t : ℂ) / μ
  have hcnorm : ‖c‖ = t / μ := by simp [c, abs_of_pos ht, abs_of_pos hμ]
  have hc : ‖c‖ < R := hcnorm ▸ hR
  have h0 : ‖(0 : ℂ)‖ < R := by simpa using hR₀
  calc
    _ = circleIntegral (fun z => (μ : ℂ) • (scalarPoleIntegrand 0 z - scalarPoleIntegrand c z))
        0 R := by
      apply circleIntegral.integral_congr hR₀.le
      intro z hz
      have hz' : ‖z‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hz
      have hz₀ : z ≠ 0 := by rw [← norm_ne_zero_iff, hz']; exact hR₀.ne'
      have hzc : z - c ≠ 0 := by
        intro heq
        have h : z = c := sub_eq_zero.mp heq
        exact (ne_of_lt hc) (h ▸ hz')
      have hz₁ : z + (t : ℂ) / μ ≠ 0 := by simpa [c, neg_div] using hzc
      rw [scaledScalarIntegrand, scalarStokesResolvent_partialFractions ht' hμ' hz₀ hz₁]
      simp only [scalarPoleIntegrand, smul_eq_mul, sub_zero, c, neg_div, sub_neg_eq_add]
      ring
    _ = _ := by
      rw [circleIntegral.integral_smul, circleIntegral.integral_sub (pole_circleIntegrable h0)
        (pole_circleIntegrable hc), circleIntegral_pole_eq h0, circleIntegral_pole_eq hc]
      simp only [smul_eq_mul, exp_zero, mul_one, scalarIntegratedSemigroup, c]
      ring

private theorem denominator_norm_sq (μ : ℝ) (z : ℂ) :
    ‖1 + z * (μ : ℂ)‖ ^ 2 = 1 + (μ * ‖z‖) ^ 2 + 2 * μ * z.re := by
  rw [add_comm 1, Complex.sq_norm, Complex.normSq_add, Complex.normSq_mul,
    Complex.normSq_ofReal, Complex.normSq_one, ← Complex.sq_norm z]
  simp [Complex.mul_re]
  ring

private theorem sector_denominator_bound {t r a θ μ : ℝ} (ht : 0 < t) (hr : 0 ≤ r)
    (hθ : θ < Real.pi) (ha : |a| ≤ θ) (hμ : 0 ≤ μ) :
    Real.sin θ ≤ ‖1 + sectorPoint t r a * (μ : ℂ)‖ := by
  have hθ₀ : 0 ≤ θ := (abs_nonneg a).trans ha
  have h := (scaled_sector ht hr ha hθ.le).2
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hθ₀ hθ.le
  apply (sq_le_sq₀ hsin (norm_nonneg _)).mp
  rw [denominator_norm_sq]
  nlinarith [Real.sin_sq_add_cos_sq θ,
    sq_nonneg (μ * ‖sectorPoint t r a‖ + Real.cos θ), mul_le_mul_of_nonneg_left h hμ]

private theorem sector_denominator_ne_zero {t r a θ μ : ℝ} (ht : 0 < t) (hr : 0 ≤ r)
    (hθ₀ : 0 < θ) (hθ : θ < Real.pi) (ha : |a| ≤ θ) (hμ : 0 ≤ μ) :
    1 + sectorPoint t r a * (μ : ℂ) ≠ 0 :=
  norm_pos_iff.mp ((Real.sin_pos_of_pos_of_lt_pi hθ₀ hθ).trans_le
    (sector_denominator_bound ht hr hθ ha hμ))

private theorem continuous_sectorPoint_ray (t a : ℝ) : Continuous (fun r => sectorPoint t r a) := by
  unfold sectorPoint
  fun_prop

private theorem continuous_sectorPoint_arc (t r : ℝ) : Continuous (sectorPoint t r) := by
  unfold sectorPoint
  fun_prop

private theorem scalarRay_continuous {t μ θ a : ℝ}
    (ht : 0 < t) (hμ : 0 ≤ μ) (hθ₀ : 0 < θ) (hθ : θ < Real.pi) (ha : |a| ≤ θ) :
    ContinuousOn (scalarRay t μ a) (Ioi 0) := by
  unfold scalarRay rayWeight scalarStokesResolvent
  apply ContinuousOn.mul
  · have hc : Continuous (fun r : ℝ => Complex.exp ((r : ℂ) * Complex.exp (a * Complex.I))) := by
      fun_prop
    exact hc.continuousOn.div Complex.continuous_ofReal.continuousOn
      (fun r hr => Complex.ofReal_ne_zero.mpr (show 0 < r from hr).ne')
  · exact continuous_const.continuousOn.div
      (continuous_const.add ((continuous_sectorPoint_ray t a).mul continuous_const)).continuousOn
      (fun r hr => sector_denominator_ne_zero ht (show 0 ≤ r from le_of_lt hr) hθ₀ hθ ha hμ)

private noncomputable def logIntegrand (t μ : ℝ) (w : ℂ) : ℂ :=
  Complex.exp (Complex.exp w) * scalarStokesResolvent μ (Complex.exp w / t)

private theorem exp_strip (t x a : ℝ) :
    Complex.exp ((x : ℂ) + a * Complex.I) / t = sectorPoint t (Real.exp x) a := by
  rw [Complex.exp_add, ← Complex.ofReal_exp, sectorPoint, Complex.ofReal_div]
  ring

private theorem logIntegrand_differentiable {t μ θ : ℝ} {w : ℂ}
    (ht : 0 < t) (hμ : 0 ≤ μ) (hθ₀ : 0 < θ) (hθ : θ < Real.pi) (hw : |w.im| ≤ θ) :
    DifferentiableAt ℂ (logIntegrand t μ) w := by
  have hn : 1 + Complex.exp w / (t : ℂ) * μ ≠ 0 := by
    rw [← Complex.re_add_im w, exp_strip]
    exact sector_denominator_ne_zero ht (Real.exp_pos _).le hθ₀ hθ hw hμ
  unfold logIntegrand scalarStokesResolvent
  fun_prop (disch := assumption)

private theorem logIntegrand_eq {t μ x a : ℝ} :
    logIntegrand t μ ((x : ℂ) + a * Complex.I) =
      Complex.exp (((Real.exp x : ℝ) : ℂ) * Complex.exp (a * Complex.I)) *
        scalarStokesResolvent μ (sectorPoint t (Real.exp x) a) := by
  unfold logIntegrand
  rw [exp_strip, Complex.exp_add, Complex.ofReal_exp]

private theorem radial_log_change {t μ θ a R : ℝ}
    (ht : 0 < t) (hμ : 0 ≤ μ) (hθ₀ : 0 < θ) (hθ : θ < Real.pi) (ha : |a| ≤ θ) (hR : 0 < R) :
    (∫ x in (0 : ℝ)..Real.log R, logIntegrand t μ ((x : ℂ) + a * Complex.I)) =
      ∫ r in (1 : ℝ)..R, scalarRay t μ a r := by
  have hsub := intervalIntegral.integral_comp_smul_deriv'
    (f := Real.exp) (g := scalarRay t μ a)
    (fun x (_ : x ∈ uIcc 0 (Real.log R)) => Real.hasDerivAt_exp x)
    Real.continuous_exp.continuousOn
    ((scalarRay_continuous ht hμ hθ₀ hθ ha).mono (by
      rintro x ⟨y, _, rfl⟩
      exact Real.exp_pos y))
  rw [Real.exp_zero, Real.exp_log hR] at hsub
  rw [← hsub]
  apply intervalIntegral.integral_congr
  intro x _
  change logIntegrand t μ ((x : ℂ) + a * Complex.I) = Real.exp x • scalarRay t μ a (Real.exp x)
  rw [logIntegrand_eq, scalarRay, rayWeight, Complex.real_smul]
  field_simp [Complex.ofReal_ne_zero.mpr (Real.exp_pos x).ne']

private theorem angular_log_eq {t μ r a : ℝ} (hr : 0 < r) :
    Complex.I • logIntegrand t μ ((Real.log r : ℂ) + a * Complex.I) = scalarArc t μ r a := by
  rw [logIntegrand_eq, Real.exp_log hr, scalarArc, smul_eq_mul, mul_assoc]

private theorem log_rectangle {t μ θ R : ℝ}
    (ht : 0 < t) (hμ : 0 ≤ μ) (hθ₀ : 0 < θ) (hθ : θ < Real.pi) (hR : 0 < R) :
    (∫ r in (1 : ℝ)..R, scalarRay t μ (-θ) r) -
      (∫ r in (1 : ℝ)..R, scalarRay t μ θ r) +
      (∫ a in -θ..θ, scalarArc t μ R a) - (∫ a in -θ..θ, scalarArc t μ 1 a) = 0 := by
  let z : ℂ := ⟨0, -θ⟩
  let w : ℂ := ⟨Real.log R, θ⟩
  have hc := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (logIntegrand t μ) z w
    (fun p hp => (logIntegrand_differentiable ht hμ hθ₀ hθ (by
      have hi := (Complex.mem_reProdIm.mp hp).2
      change p.im ∈ uIcc (-θ) θ at hi
      rw [uIcc_of_le (by linarith)] at hi
      exact abs_le.mpr hi)).differentiableWithinAt)
  change (∫ x in (0 : ℝ)..Real.log R, logIntegrand t μ ((x : ℂ) + (-θ : ℝ) * Complex.I)) -
      (∫ x in (0 : ℝ)..Real.log R, logIntegrand t μ ((x : ℂ) + θ * Complex.I)) +
      Complex.I • (∫ a in -θ..θ, logIntegrand t μ ((Real.log R : ℂ) + a * Complex.I)) -
      Complex.I • (∫ a in -θ..θ, logIntegrand t μ ((0 : ℝ) + a * Complex.I)) = 0 at hc
  rw [radial_log_change ht hμ hθ₀ hθ (by rw [abs_neg, abs_of_pos hθ₀]) hR,
    radial_log_change ht hμ hθ₀ hθ (by rw [abs_of_pos hθ₀]) hR] at hc
  have hinner (a : ℝ) :
      Complex.I • logIntegrand t μ ((0 : ℝ) + a * Complex.I) = scalarArc t μ 1 a := by
    simpa only [Real.log_one, Complex.ofReal_zero] using angular_log_eq (t := t) (μ := μ)
      (a := a) zero_lt_one
  simp_rw [← intervalIntegral.integral_smul, angular_log_eq hR, hinner] at hc
  exact hc

private theorem tail_denominator_bound {t μ R : ℝ} (ht : 0 < t) (hμ : 0 < μ)
    (hR : 2 * t / μ ≤ R) (a : ℝ) :
    1 ≤ ‖1 + sectorPoint t R a * (μ : ℂ)‖ := by
  have hR₀ : 0 < R := (div_pos (mul_pos (by norm_num) ht) hμ).trans_le hR
  have hnorm : ‖sectorPoint t R a * (μ : ℂ)‖ = (R / t) * μ := by
    simp [sectorPoint, Complex.norm_exp_ofReal_mul_I, abs_of_pos ht, abs_of_pos hμ, abs_of_pos hR₀]
  have htwo : 2 ≤ R / t * μ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ht]
    exact (div_le_iff₀ hμ).mp hR
  have htri := norm_sub_le (1 + sectorPoint t R a * (μ : ℂ)) (1 : ℂ)
  rw [add_sub_cancel_left, norm_one, hnorm] at htri
  linarith

private theorem scalarArc_circle {t μ R a : ℝ} (hR : 0 < R) :
    deriv (circleMap 0 R) a • scaledScalarIntegrand t μ (circleMap 0 R a) = scalarArc t μ R a := by
  have hc : circleMap 0 R a ≠ 0 := by
    simp [circleMap_zero, hR.ne', Complex.exp_ne_zero]
  have hs : circleMap 0 R a / t = sectorPoint t R a := by
    rw [circleMap_zero, sectorPoint, Complex.ofReal_div, div_mul_eq_mul_div]
  rw [deriv_circleMap, scaledScalarIntegrand, smul_eq_mul, hs, scalarArc,
    ← circleMap_zero]
  field_simp [hc]

private theorem scalarArc_periodic (t μ R : ℝ) :
    Function.Periodic (scalarArc t μ R) (2 * Real.pi) := by
  intro a
  have h := (periodic_circleMap 0 1) a
  simp only [circleMap_zero, Complex.ofReal_one, one_mul] at h
  simp only [scalarArc, sectorPoint, h]

private theorem scalarArc_continuous_tail {t μ R : ℝ} (ht : 0 < t) (hμ : 0 < μ)
    (hR : 2 * t / μ ≤ R) : Continuous (scalarArc t μ R) := by
  unfold scalarArc scalarStokesResolvent
  apply Continuous.mul
  · fun_prop
  · exact continuous_const.div
      (continuous_const.add ((continuous_sectorPoint_arc t R).mul continuous_const))
      (fun a => norm_pos_iff.mp (zero_lt_one.trans_le (tail_denominator_bound ht hμ hR a)))

private theorem scalarArc_split_circle {t μ R θ : ℝ}
    (ht : 0 < t) (hμ : 0 < μ) (hR : 2 * t / μ ≤ R) :
    circleIntegral (scaledScalarIntegrand t μ) 0 R =
      (∫ a in -θ..θ, scalarArc t μ R a) +
        (∫ a in θ..(2 * Real.pi - θ), scalarArc t μ R a) := by
  have hR₀ : 0 < R := (div_pos (mul_pos (by norm_num) ht) hμ).trans_le hR
  have hc := scalarArc_continuous_tail ht hμ hR
  unfold circleIntegral
  simp_rw [scalarArc_circle hR₀]
  have hp := (scalarArc_periodic t μ R).intervalIntegral_add_eq 0 (-θ)
  rw [zero_add, add_comm (-θ), ← sub_eq_add_neg] at hp
  rw [hp, intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]

private theorem truncated_scalar_contour {t μ θ R : ℝ}
    (ht : 0 < t) (hμ : 0 < μ) (hθ₀ : 0 < θ) (hθ : θ < Real.pi)
    (hR : 2 * t / μ ≤ R) :
    -(∫ r in (1 : ℝ)..R, scalarRay t μ (-θ) r) + (∫ a in -θ..θ, scalarArc t μ 1 a) +
      (∫ r in (1 : ℝ)..R, scalarRay t μ θ r) +
      (∫ a in θ..(2 * Real.pi - θ), scalarArc t μ R a) =
    (2 * (Real.pi : ℂ) * Complex.I) * scalarIntegratedSemigroup t μ := by
  have hR₀ : 0 < R := (div_pos (mul_pos (by norm_num) ht) hμ).trans_le hR
  have hR₁ : t / μ < R := by
    apply lt_of_lt_of_le _ hR
    exact (div_lt_div_iff_of_pos_right hμ).mpr (by linarith)
  rw [← scaledScalar_circle_integral ht hμ hR₁, scalarArc_split_circle ht hμ hR]
  have h := log_rectangle ht hμ.le hθ₀ hθ hR₀
  linear_combination -h

private theorem scalarRay_integrable {t μ θ a : ℝ} (ht : 0 < t) (hμ : 0 ≤ μ)
    (hθ₀ : 0 < θ) (hθ : θ < Real.pi) (ha : |a| ≤ θ) (hcos : Real.cos a < 0) :
    IntegrableOn (scalarRay t μ a) (Ioi 1) := by
  apply ((ray_weight_budget a hcos).1.const_mul (μ / Real.sin θ)).mono'
  · apply Measurable.aestronglyMeasurable
    unfold scalarRay rayWeight scalarStokesResolvent sectorPoint
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr₀ : 0 ≤ r := zero_le_one.trans (show 1 < r from hr).le
    simp only [scalarRay, scalarStokesResolvent, norm_mul, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hμ]
    rw [mul_comm (‖rayWeight r a‖)]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hμ (Real.sin_pos_of_pos_of_lt_pi hθ₀ hθ)
        (sector_denominator_bound ht hr₀ hθ ha hμ)) (norm_nonneg _)

private theorem left_arc_cos_le {θ a : ℝ} (hθ₀ : 0 < θ)
    (ha₁ : θ ≤ a) (ha₂ : a ≤ 2 * Real.pi - θ) : Real.cos a ≤ Real.cos θ := by
  by_cases haπ : a ≤ Real.pi
  · exact Real.cos_le_cos_of_nonneg_of_le_pi hθ₀.le haπ ha₁
  · rw [← Real.cos_two_pi_sub a]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hθ₀.le (by linarith) (by linarith)

private theorem outer_arc_tendsto_zero {t μ θ : ℝ}
    (ht : 0 < t) (hμ : 0 < μ) (hθ₁ : Real.pi / 2 < θ) (hθ₂ : θ < Real.pi) :
    Tendsto (fun R : ℝ => ∫ a in θ..(2 * Real.pi - θ), scalarArc t μ R a) atTop (𝓝 0) := by
  have hθ₀ : 0 < θ := by linarith [Real.pi_pos]
  have hcos := Real.cos_neg_of_pi_div_two_lt_of_lt hθ₁ (by linarith [Real.pi_pos])
  have hlim : Tendsto (fun R : ℝ => Real.exp (Real.cos θ * R)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg hcos).mpr tendsto_id)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  refine squeeze_zero' (Eventually.of_forall (fun R => norm_nonneg _)) ?_
    (g := fun R => (μ * Real.exp (Real.cos θ * R)) * |(2 * Real.pi - θ) - θ|)
    (by simpa only [mul_zero, zero_mul] using (hlim.const_mul μ).mul_const |(2 * Real.pi - θ) - θ|)
  filter_upwards [eventually_ge_atTop (2 * t / μ)] with R hR
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro a ha
  rw [uIoc_of_le (show θ ≤ 2 * Real.pi - θ by linarith)] at ha
  have hR₀ : 0 < R := (div_pos (mul_pos (by norm_num) ht) hμ).trans_le hR
  have hRational : ‖scalarStokesResolvent μ (sectorPoint t R a)‖ ≤ μ := by
    rw [scalarStokesResolvent, norm_div, Complex.norm_real, Real.norm_of_nonneg hμ.le]
    exact div_le_self hμ.le (tail_denominator_bound ht hμ hR a)
  have hexp : Real.exp (R * Real.cos a) ≤ Real.exp (Real.cos θ * R) := by
    rw [Real.exp_le_exp, mul_comm (Real.cos θ)]
    exact mul_le_mul_of_nonneg_left (left_arc_cos_le hθ₀ ha.1.le ha.2) hR₀.le
  rw [scalarArc, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_exp,
    Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, mul_comm μ]
  exact mul_le_mul hexp hRational (norm_nonneg _) (Real.exp_pos _).le

/-- The scalar inverse-Laplace contour is obtained by Cauchy's formula on a
large circle, Cauchy–Goursat on a rectangle under the logarithmic coordinates,
and exponential decay on the left closing arc. This gives the integrated
semigroup value at every nonnegative spectrum point, including zero. -/
theorem scaledScalarStokesContour_eq {t θ μ : ℝ}
    (ht : 0 < t) (hθ₁ : Real.pi / 2 < θ) (hθ₂ : θ < Real.pi) (hμ : 0 ≤ μ) :
    scaledScalarStokesContour t θ μ =
      (2 * (Real.pi : ℂ) * Complex.I) * scalarIntegratedSemigroup t μ := by
  rcases eq_or_lt_of_le hμ with hzero | hμ₀
  · subst μ
    exact scalarInversion_zero t θ
  have hθ₀ : 0 < θ := by linarith [Real.pi_pos]
  have hcos := Real.cos_neg_of_pi_div_two_lt_of_lt hθ₁ (by linarith [Real.pi_pos])
  have hLow := scalarRay_integrable ht hμ hθ₀ hθ₂ (a := -θ)
    (by rw [abs_neg, abs_of_pos hθ₀]) (by rwa [Real.cos_neg])
  have hHigh := scalarRay_integrable ht hμ hθ₀ hθ₂ (a := θ)
    (by rw [abs_of_pos hθ₀]) hcos
  have hLower := (intervalIntegral_tendsto_integral_Ioi 1 hLow tendsto_id).neg
  have hUpper := intervalIntegral_tendsto_integral_Ioi 1 hHigh tendsto_id
  have hLimit := ((hLower.add (tendsto_const_nhds (x :=
    (∫ a in -θ..θ, scalarArc t μ 1 a)))).add hUpper).add
    (outer_arc_tendsto_zero ht hμ₀ hθ₁ hθ₂)
  have hEquality := tendsto_nhds_unique hLimit (tendsto_const_nhds.congr' (by
    filter_upwards [eventually_ge_atTop (2 * t / μ)] with R hR
    exact (truncated_scalar_contour ht hμ₀ hθ₀ hθ₂ hR).symm))
  simp only [add_zero] at hEquality
  rw [intervalIntegral.integral_of_le (by linarith : -θ ≤ θ),
    setIntegral_congr_set (Ioc_ae_eq_Icc (μ := volume)),
    show scalarArc t μ 1 =
      (fun a => arcWeight a * scalarStokesResolvent μ (sectorPoint t 1 a)) by
        funext a
        simp [scalarArc, arcWeight]
    ] at hEquality
  exact hEquality

end LRISAV
