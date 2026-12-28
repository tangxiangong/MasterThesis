import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Angular integrals of the convective pairing and squared norm for the annular tests. -/

namespace CNSAV.Rough

open Real MeasureTheory intervalIntegral
open scoped Topology

/-- The polar convective pairing with the common radius factor removed. The velocity is
`(f cos θ, -(f-g) sin θ)`, with `f, g, k` the profile and its first two derivatives in
logarithmic radius. The scaled test velocity is `(2a cos (2θ), d sin (2θ))`. -/
noncomputable def polarPair (f g k a d θ : ℝ) : ℝ :=
  let ur := f * cos θ
  let ut := -(f - g) * sin θ
  let radial := ur * (-g * cos θ) + ut * (-f * sin θ) - ut ^ 2
  let tangential := ur * ((g - k) * sin θ) + ut * (-(f - g) * cos θ) + ur * ut
  radial * (2 * a * cos (2 * θ)) + tangential * (d * sin (2 * θ))

/-- The logarithmic coordinate `1 + log (R/r)` for positive radii. -/
noncomputable def logRadius (R r : ℝ) : ℝ :=
  1 + log R - log r

/-- The logarithmic coordinate agrees with the form using the quotient of radii. -/
theorem logRadius_eq {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    logRadius R r = 1 + log (R / r) := by
  rw [logRadius, log_div hR.ne' hr.ne']
  ring

private theorem hasDerivAt_logRadius (R : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (logRadius R) (-r⁻¹) r :=
  (hasDerivAt_log hr.ne').const_sub (1 + log R)

/-- The datum stream function in polar coordinates. -/
noncomputable def datumStream (F : ℝ → ℝ) (R r θ : ℝ) : ℝ :=
  r * sin θ * F (logRadius R r)

/-- The radial component of the datum velocity in polar coordinates. -/
noncomputable def datumRadial (F : ℝ → ℝ) (R r θ : ℝ) : ℝ :=
  F (logRadius R r) * cos θ

/-- The tangential component of the datum velocity in polar coordinates. -/
noncomputable def datumTangential (F : ℝ → ℝ) (R r θ : ℝ) : ℝ :=
  -(F (logRadius R r) - deriv F (logRadius R r)) * sin θ

/-- The velocity components obtained from the stream function by the angular and radial
derivatives, respectively, using the convention `∇⊥ψ = (∂₂ψ, -∂₁ψ)`. -/
theorem datum_stream_components (F : ℝ → ℝ) (R : ℝ) {r : ℝ} (θ : ℝ)
    (hr : 0 < r) (hF : DifferentiableAt ℝ F (logRadius R r)) :
    r⁻¹ * deriv (datumStream F R r) θ = datumRadial F R r θ ∧
      -deriv (fun x => datumStream F R x θ) r = datumTangential F R r θ := by
  have hθ :
      HasDerivAt (datumStream F R r) (r * cos θ * F (logRadius R r)) θ :=
    (((hasDerivAt_sin θ).const_mul r).mul_const (F (logRadius R r)))
  have hrad := ((hasDerivAt_id r).mul_const (sin θ)).mul
    (hF.hasDerivAt.comp r (hasDerivAt_logRadius R hr))
  have hr' :
      HasDerivAt (fun x => datumStream F R x θ)
        ((F (logRadius R r) - deriv F (logRadius R r)) * sin θ) r := by
    convert hrad using 1
    dsimp
    field_simp
    ring
  rw [hθ.deriv, hr'.deriv, datumRadial, datumTangential]
  constructor
  · field_simp
  · ring

/-- The test stream function with an arbitrary profile shifted in logarithmic radius. -/
noncomputable def annularStream (ρ : ℝ → ℝ) (R j r θ : ℝ) : ℝ :=
  ρ (logRadius R r - j) * sin (2 * θ)

/-- The radial and tangential components of the annular test velocity, scaled by the radius. -/
theorem annular_stream_components (ρ : ℝ → ℝ) (R j : ℝ) {r : ℝ} (θ : ℝ)
    (hr : 0 < r) (hρ : DifferentiableAt ℝ ρ (logRadius R r - j)) :
    deriv (annularStream ρ R j r) θ = 2 * ρ (logRadius R r - j) * cos (2 * θ) ∧
      -(r * deriv (fun x => annularStream ρ R j x θ) r) =
        deriv ρ (logRadius R r - j) * sin (2 * θ) := by
  have hangle : HasDerivAt (fun x : ℝ => 2 * x) 2 θ := by
    simpa only [id, mul_one] using (hasDerivAt_id θ).const_mul (2 : ℝ)
  have hθ := (((hasDerivAt_sin (2 * θ)).comp θ hangle).const_mul (ρ (logRadius R r - j)))
  have hrad := (hρ.hasDerivAt.comp r ((hasDerivAt_logRadius R hr).sub_const j)).mul_const
    (sin (2 * θ))
  change HasDerivAt (annularStream ρ R j r) _ θ at hθ
  change HasDerivAt (fun x => annularStream ρ R j x θ) _ r at hrad
  rw [hθ.deriv, hrad.deriv]
  constructor
  · ring
  · field_simp

/-- The datum's polar convective acceleration, multiplied by radius. The two components use
the polar radial and angular derivatives and the derivatives of the polar basis. -/
noncomputable def scaledPolarAcceleration (F : ℝ → ℝ) (R r θ : ℝ) : ℝ × ℝ :=
  let ur := datumRadial F R r θ
  let ut := datumTangential F R r θ
  (ur * (r * deriv (fun x => datumRadial F R x θ) r) +
      ut * deriv (datumRadial F R r) θ - ut ^ 2,
    ur * (r * deriv (fun x => datumTangential F R x θ) r) +
      ut * deriv (datumTangential F R r) θ + ur * ut)

/-- The scaled convective acceleration paired with the scaled annular test velocity is
`polarPair` evaluated at the datum and test profiles and their derivatives. -/
theorem polar_pair_from_stream (F ρ : ℝ → ℝ) (R j : ℝ) {r : ℝ} (θ : ℝ)
    (hr : 0 < r) (hF : DifferentiableAt ℝ F (logRadius R r))
    (hF' : DifferentiableAt ℝ (deriv F) (logRadius R r))
    (hρ : DifferentiableAt ℝ ρ (logRadius R r - j)) :
    (scaledPolarAcceleration F R r θ).1 * deriv (annularStream ρ R j r) θ +
        (scaledPolarAcceleration F R r θ).2 *
          (-(r * deriv (fun x => annularStream ρ R j x θ) r)) =
      polarPair (F (logRadius R r)) (deriv F (logRadius R r))
        (deriv (deriv F) (logRadius R r)) (ρ (logRadius R r - j))
        (deriv ρ (logRadius R r - j)) θ := by
  have hlog := hasDerivAt_logRadius R hr
  have hFlog := hF.hasDerivAt.comp r hlog
  have hF'log := hF'.hasDerivAt.comp r hlog
  have hrr := hFlog.mul_const (cos θ)
  have hrt := ((hasDerivAt_cos θ).const_mul (F (logRadius R r)))
  have htr := (hFlog.sub hF'log).neg.mul_const (sin θ)
  have htt := ((hasDerivAt_sin θ).const_mul (-(F (logRadius R r) - deriv F (logRadius R r))))
  change HasDerivAt (fun x => datumRadial F R x θ) _ r at hrr
  change HasDerivAt (datumRadial F R r) _ θ at hrt
  change HasDerivAt (fun x => datumTangential F R x θ) _ r at htr
  change HasDerivAt (datumTangential F R r) _ θ at htt
  obtain ⟨ha, hd⟩ := annular_stream_components ρ R j θ hr hρ
  rw [ha, hd]
  unfold scaledPolarAcceleration
  dsimp only
  rw [hrr.deriv, hrt.deriv, htr.deriv, htt.deriv]
  unfold datumRadial datumTangential polarPair
  field_simp
  ring

private theorem polarPair_harmonics (f g k a d θ : ℝ) :
    polarPair f g k a d θ =
      (a * (-2 * f * g + g ^ 2) * cos (2 * θ) ^ 2 +
        (-a * g ^ 2) * cos (2 * θ)) + (d * ((g ^ 2 - f * k) / 2)) * sin (2 * θ) ^ 2 := by
  unfold polarPair
  rw [cos_two_mul', sin_two_mul]
  have h := sin_sq_add_cos_sq θ
  linear_combination
    (a * g ^ 2 * sin θ ^ 2 - a * g ^ 2 * cos θ ^ 2) * h

private theorem sin_four_pi : sin (2 * (2 * π)) = 0 := by
  have h : sin ((4 : ℕ) * π) = 0 := sin_nat_mul_pi 4
  convert h using 2
  push_cast
  ring

private theorem integral_cos_double : (∫ θ in (0 : ℝ)..(2 * π), cos (2 * θ)) = 0 := by
  rw [integral_comp_mul_left cos two_ne_zero]
  simp [integral_cos, sin_four_pi]

private theorem integral_cos_double_sq :
    (∫ θ in (0 : ℝ)..(2 * π), cos (2 * θ) ^ 2) = π := by
  change (∫ θ in (0 : ℝ)..(2 * π), (fun x : ℝ => cos x ^ 2) (2 * θ)) = π
  rw [integral_comp_mul_left (fun x => cos x ^ 2) two_ne_zero, integral_cos_sq]
  simp [sin_four_pi]

private theorem integral_sin_double_sq :
    (∫ θ in (0 : ℝ)..(2 * π), sin (2 * θ) ^ 2) = π := by
  change (∫ θ in (0 : ℝ)..(2 * π), (fun x : ℝ => sin x ^ 2) (2 * θ)) = π
  rw [integral_comp_mul_left (fun x => sin x ^ 2) two_ne_zero, integral_sin_sq]
  simp [sin_four_pi]

/-- The full angular integral of the convective pairing equals the radial and tangential
profile coefficients multiplied by the corresponding test profile values. -/
theorem angular_pair (f g k a d : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * π), polarPair f g k a d θ) =
      π * (a * (-2 * f * g + g ^ 2) + d * ((g ^ 2 - f * k) / 2)) := by
  simp_rw [polarPair_harmonics]
  have hcos : Continuous (fun θ : ℝ => cos (2 * θ)) := by fun_prop
  have hsin : Continuous (fun θ : ℝ => sin (2 * θ)) := by fun_prop
  have h₁ := ((hcos.pow 2).intervalIntegrable (μ := volume) 0 (2 * π)).const_mul (a * (-2 * f * g + g ^ 2))
  have h₂ := (hcos.intervalIntegrable (μ := volume) 0 (2 * π)).const_mul (-a * g ^ 2)
  have h₃ := ((hsin.pow 2).intervalIntegrable (μ := volume) 0 (2 * π)).const_mul (d * ((g ^ 2 - f * k) / 2))
  rw [integral_add (h₁.add h₂) h₃, integral_add h₁ h₂]
  simp only [intervalIntegral.integral_const_mul, integral_cos_double_sq, integral_cos_double,
    integral_sin_double_sq, mul_zero, add_zero]
  ring

/-- The squared length of the scaled test velocity integrates to the radial energy density. -/
theorem angular_norm (a d : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * π), (2 * a * cos (2 * θ)) ^ 2 + (d * sin (2 * θ)) ^ 2) =
      π * (4 * a ^ 2 + d ^ 2) := by
  simp_rw [mul_pow]
  have hcos : Continuous (fun θ : ℝ => cos (2 * θ)) := by fun_prop
  have hsin : Continuous (fun θ : ℝ => sin (2 * θ)) := by fun_prop
  rw [integral_add (((hcos.pow 2).intervalIntegrable _ _).const_mul (2 ^ 2 * a ^ 2))
    (((hsin.pow 2).intervalIntegrable _ _).const_mul (d ^ 2))]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_cos_double_sq, integral_sin_double_sq]
  ring

/-- Integrating the pairing computed from the given stream profiles gives the two
coefficients for radial integration. The radius factors cancel in the logarithmic coordinate. -/
theorem angular_pair_from_stream (F ρ : ℝ → ℝ) (R j : ℝ) {r : ℝ}
    (hr : 0 < r) (hF : DifferentiableAt ℝ F (logRadius R r))
    (hF' : DifferentiableAt ℝ (deriv F) (logRadius R r))
    (hρ : DifferentiableAt ℝ ρ (logRadius R r - j)) :
    let s := logRadius R r
    let f := F s
    let g := deriv F s
    let k := deriv (deriv F) s
    let a := ρ (s - j)
    let d := deriv ρ (s - j)
    (∫ θ in (0 : ℝ)..(2 * π),
      (scaledPolarAcceleration F R r θ).1 * deriv (annularStream ρ R j r) θ +
        (scaledPolarAcceleration F R r θ).2 *
          (-(r * deriv (fun x => annularStream ρ R j x θ) r))) =
      π * (a * (-2 * f * g + g ^ 2) + d * ((g ^ 2 - f * k) / 2)) := by
  dsimp only
  have hpair (θ : ℝ) := polar_pair_from_stream F ρ R j θ hr hF hF' hρ
  simp_rw [hpair]
  exact angular_pair _ _ _ _ _

/-- The angular integral of the two scaled derivatives of the test stream function is the
integrand of its squared norm in the logarithmic radial coordinate. -/
theorem angular_norm_from_stream (ρ : ℝ → ℝ) (R j : ℝ) {r : ℝ}
    (hr : 0 < r) (hρ : DifferentiableAt ℝ ρ (logRadius R r - j)) :
    (∫ θ in (0 : ℝ)..(2 * π), (deriv (annularStream ρ R j r) θ) ^ 2 +
        (-(r * deriv (fun x => annularStream ρ R j x θ) r)) ^ 2) =
      π * (4 * ρ (logRadius R r - j) ^ 2 + deriv ρ (logRadius R r - j) ^ 2) := by
  have hrad (θ : ℝ) := (annular_stream_components ρ R j θ hr hρ).1
  have htan (θ : ℝ) := (annular_stream_components ρ R j θ hr hρ).2
  simp_rw [hrad, htan]
  exact angular_norm _ _

end CNSAV.Rough
