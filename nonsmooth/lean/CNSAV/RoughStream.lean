import CNSAV.RoughMoment

/-! Integration of the differentiated stream functions in logarithmic radial coordinates. -/

namespace CNSAV.Rough

open Real Set

noncomputable section

/-- Physical radius for the coordinate `x` on the annulus at index `j`. -/
def annularRadius (R : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  R * exp (1 - ((j : ℝ) + 2 + x))

private theorem annularRadius_pos {R : ℝ} (hR : 0 < R) (j : ℕ) (x : ℝ) :
    0 < annularRadius R j x := by
  unfold annularRadius
  positivity

private theorem logRadius_annularRadius {R : ℝ} (hR : 0 < R) (j : ℕ) (x : ℝ) :
    logRadius R (annularRadius R j x) = (j : ℝ) + 2 + x := by
  unfold logRadius annularRadius
  rw [log_mul hR.ne' (exp_ne_zero _), log_exp]
  ring

/-- Reversing the physical radial coordinate gives unit logarithmic radial measure.
The integrand in physical radius contains the remaining factor `1/r` after the
two scaled polar components are paired against the polar area element. -/
theorem integral_log_annulus {R : ℝ} (hR : 0 < R) (j : ℕ) (g : ℝ → ℝ)
    (hg : ContinuousOn g (Icc (annularRadius R j 1) (annularRadius R j 0))) :
    (∫ x in (0 : ℝ)..1, g (annularRadius R j x)) =
      ∫ r in annularRadius R j 1..annularRadius R j 0, g r / r := by
  have hanti : Antitone (annularRadius R j) := fun a b hab => by
    apply mul_le_mul_of_nonneg_left _ hR.le
    exact exp_le_exp.mpr (by linarith : 1 - ((j : ℝ) + 2 + b) ≤ 1 - ((j : ℝ) + 2 + a))
  have hder (x : ℝ) : HasDerivAt (annularRadius R j) (-(annularRadius R j x)) x := by
    have hx : HasDerivAt (fun y : ℝ => 1 - ((j : ℝ) + 2 + y)) (-1) x :=
      (((hasDerivAt_id x).const_add ((j : ℝ) + 2)).const_sub 1)
    simpa [annularRadius] using hx.exp.const_mul R
  have hcont : Continuous (fun x => -(annularRadius R j x)) := by
    unfold annularRadius
    fun_prop
  have hsubset : annularRadius R j '' uIcc (0 : ℝ) 1 ⊆
      Icc (annularRadius R j 1) (annularRadius R j 0) := by
    rw [uIcc_of_le zero_le_one]
    rintro y ⟨x, hx, rfl⟩
    exact ⟨hanti hx.2, hanti hx.1⟩
  have hint : ContinuousOn (fun r => g r / r)
      (annularRadius R j '' uIcc (0 : ℝ) 1) :=
    (hg.mono hsubset).div continuousOn_id
      (by rintro y ⟨x, _, rfl⟩; exact (annularRadius_pos hR j x).ne')
  have h := intervalIntegral.integral_comp_mul_deriv' (fun x _ => hder x) hcont.continuousOn hint
  rw [intervalIntegral.integral_symm (annularRadius R j 1) (annularRadius R j 0)] at h
  have hintegrand (x : ℝ) :
      (g (annularRadius R j x) / annularRadius R j x) * -(annularRadius R j x) =
        -(g (annularRadius R j x)) := by
    rw [mul_neg, div_mul_cancel₀ _ (annularRadius_pos hR j x).ne']
  simpa only [Function.comp_apply, hintegrand, intervalIntegral.integral_neg, neg_inj] using h

/-- The convective pairing integrated in logarithmic radius and angle, with both polar
factors built directly from the initial and test stream profiles. -/
def streamMoment (R : ℝ) (j : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..2 * π,
    let r := annularRadius R j x
    let test := annularStream bump R ((j : ℝ) + 2)
    let acc := scaledPolarAcceleration profile R r θ
    acc.1 * deriv (test r) θ + acc.2 * (-(r * deriv (fun y => test y θ) r))

/-- The squared mass of an annular test expressed through derivatives of its stream function
in logarithmic radius and angle. -/
def streamMass (R : ℝ) (j : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..2 * π,
    let r := annularRadius R j x
    let test := annularStream bump R ((j : ℝ) + 2)
    (deriv (test r) θ) ^ 2 + (-(r * deriv (fun y => test y θ) r)) ^ 2

/-- The differentiated polar stream functions give the moment of the model annular test. -/
theorem stream_moment {R : ℝ} (hR : 0 < R) (j : ℕ) : streamMoment R j = moment j := by
  unfold streamMoment moment
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le zero_le_one] at hx
  let r := annularRadius R j x
  have hr : 0 < r := annularRadius_pos hR j x
  have hs : logRadius R r = (j : ℝ) + 2 + x := logRadius_annularRadius hR j x
  have hshift : logRadius R r - ((j : ℝ) + 2) = x := by rw [hs]; ring
  have hF := profile_smooth (s := logRadius R r) (by
    rw [hs]
    linarith [hx.1, Nat.cast_nonneg (α := ℝ) j])
  have hF' : ContDiffAt ℝ 1 (deriv profile) (logRadius R r) :=
    (hF.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℝ)))
  have hρ : DifferentiableAt ℝ bump (logRadius R r - ((j : ℝ) + 2)) :=
    (bump_deriv _).differentiableAt
  dsimp only
  rw [angular_pair_from_stream profile bump R _ hr (hF.differentiableAt (by norm_num))
    (hF'.differentiableAt (by norm_num)) hρ, angular_pair]
  rw [(bump_deriv _).deriv, hshift, hs]

/-- Every differentiated test has the same squared mass. -/
theorem stream_mass {R : ℝ} (hR : 0 < R) (j : ℕ) : streamMass R j = annulusMass := by
  unfold streamMass annulusMass
  apply intervalIntegral.integral_congr
  intro x _
  let r := annularRadius R j x
  have hr : 0 < r := annularRadius_pos hR j x
  have hshift : logRadius R r - ((j : ℝ) + 2) = x := by
    rw [logRadius_annularRadius hR j x]
    ring
  dsimp only
  rw [angular_norm_from_stream bump R _ hr (bump_deriv _).differentiableAt, angular_norm]
  rw [(bump_deriv _).deriv, hshift]

end
end CNSAV.Rough
