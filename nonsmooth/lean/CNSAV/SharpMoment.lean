import CNSAV.RoughStream
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Annular moments for the family attaining logarithmic growth on the bounded-energy ball. -/

namespace CNSAV.Rough

open Filter MeasureTheory Set
open scoped Topology

/-- The rescaled radial profile indexed by the number of annular tests. -/
noncomputable def bandProfile (H : ℝ → ℝ) (m : ℕ) (s : ℝ) : ℝ :=
  Real.sqrt (m : ℝ) * H (s / m)

/-- Convective pairing of the rescaled profile with the unnormalized annular test. -/
noncomputable def bandMoment (H : ℝ → ℝ) (m j : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..2 * Real.pi,
    polarPair (bandProfile H m (j + 2 + x)) (deriv (bandProfile H m) (j + 2 + x))
      (deriv (deriv (bandProfile H m)) (j + 2 + x)) (bump x) (slope x) θ

private theorem band_profile_eventuallyEq (H : ℝ → ℝ) (m : ℕ) (hm : 0 < m) {s : ℝ}
    (hlin : H =ᶠ[𝓝 (s / m)] id) :
    bandProfile H m =ᶠ[𝓝 s] fun y => y / Real.sqrt (m : ℝ) := by
  have hpos : 0 < (m : ℝ) := by exact_mod_cast hm
  have hsq := Real.sq_sqrt hpos.le
  have hsqrt := (Real.sqrt_pos.2 hpos).ne'
  have hdiv : ContinuousAt (fun y : ℝ => y / (m : ℝ)) s :=
    continuousAt_id.div_const _
  filter_upwards [hlin.comp_tendsto hdiv] with y hy
  change H (y / m) = y / m at hy
  rw [bandProfile, hy]
  field_simp [hpos.ne', hsqrt]
  rw [hsq]
  ring

private theorem band_profile_values (H : ℝ → ℝ) (m : ℕ) (hm : 0 < m) {s : ℝ}
    (hlin : H =ᶠ[𝓝 (s / m)] id) :
    bandProfile H m s = s / Real.sqrt (m : ℝ) ∧
      deriv (bandProfile H m) s = 1 / Real.sqrt (m : ℝ) ∧
      deriv (deriv (bandProfile H m)) s = 0 := by
  have h := band_profile_eventuallyEq H m hm hlin
  have h' : deriv (bandProfile H m) =ᶠ[𝓝 s] fun _ => 1 / Real.sqrt (m : ℝ) :=
    h.deriv.trans (Eventually.of_forall fun y =>
      ((hasDerivAt_id y).div_const (Real.sqrt (m : ℝ))).deriv)
  exact ⟨h.eq_of_nhds, h'.eq_of_nhds, h'.deriv_eq.trans (deriv_const _ _)⟩

private theorem band_angular_pair (H : ℝ → ℝ)
    (linear : ∀ y ∈ Icc (1 : ℝ) 3, H =ᶠ[𝓝 y] id)
    (m : ℕ) (hm : 2 ≤ m) (j : ℕ) (hj : j ∈ Finset.Ico m (m + m)) (x : ℝ)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    (∫ θ in (0 : ℝ)..2 * Real.pi,
      polarPair (bandProfile H m (j + 2 + x)) (deriv (bandProfile H m) (j + 2 + x))
        (deriv (deriv (bandProfile H m)) (j + 2 + x)) (bump x) (slope x) θ) =
      Real.pi * (bump x * ((1 - 2 * (j + 2 + x)) / m) + (1 / (2 * m)) * slope x) := by
  have hm2 : 2 ≤ (m : ℝ) := by exact_mod_cast hm
  have hmpos : 0 < (m : ℝ) := by linarith
  have hj₀ : (m : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Ico.mp hj).1
  have hj₁ : (j : ℝ) + 1 ≤ m + m := by
    exact_mod_cast (Finset.mem_Ico.mp hj).2
  let s := (j : ℝ) + 2 + x
  have hs : s / m ∈ Icc (1 : ℝ) 3 := by
    constructor
    · exact (le_div_iff₀ hmpos).2 (by dsimp [s]; linarith [hx.1])
    · exact (div_le_iff₀ hmpos).2 (by dsimp [s]; linarith [hx.2])
  obtain ⟨h, h', h''⟩ := band_profile_values H m (by omega) (linear _ hs)
  rw [angular_pair, h, h', h'', mul_zero, sub_zero]
  have hsq := Real.sq_sqrt hmpos.le
  have hne := (Real.sqrt_pos.2 hmpos).ne'
  have hrad : -2 * (s / Real.sqrt (m : ℝ)) * (1 / Real.sqrt (m : ℝ)) +
      (1 / Real.sqrt (m : ℝ)) ^ 2 = (1 - 2 * s) / m := by
    calc
      _ = (1 - 2 * s) / Real.sqrt (m : ℝ) ^ 2 := by
        field_simp
        ring
      _ = _ := by rw [hsq]
  have htan : (1 / Real.sqrt (m : ℝ)) ^ 2 / 2 = 1 / (2 * (m : ℝ)) := by
    rw [div_pow, one_pow, hsq]
    field_simp
  rw [hrad, htan]
  dsimp [s]
  ring

private theorem integral_slope : (∫ x in (0 : ℝ)..1, slope x) = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => bump_deriv x)
    (Continuous.intervalIntegrable (by unfold slope; fun_prop) _ _)]
  norm_num [bump]

/-- Every test in the linear part of the profile detects a convective pairing bounded
away from zero, with a common lower bound independent of the number of tests. -/
theorem band_moment_lower (H : ℝ → ℝ)
    (linear : ∀ y ∈ Icc (1 : ℝ) 3, H =ᶠ[𝓝 y] id)
    (m : ℕ) (hm : 2 ≤ m) (j : ℕ) (hj : j ∈ Finset.Ico m (m + m)) :
    Real.pi * (∫ x in (0 : ℝ)..1, bump x) ≤ |bandMoment H m j| := by
  let f (x : ℝ) := bump x * ((1 - 2 * ((j : ℝ) + 2 + x)) / m)
  let g (x : ℝ) := (1 / (2 * (m : ℝ))) * slope x
  have hf : Continuous f := by unfold f bump; fun_prop
  have hg : Continuous g := by unfold g slope; fun_prop
  have hb : Continuous bump := by unfold bump; fun_prop
  have heq : bandMoment H m j = (∫ x in (0 : ℝ)..1, Real.pi * (f x + g x)) := by
    unfold bandMoment
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    exact fun x hx => band_angular_pair H linear m hm j hj x hx
  rw [heq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  have hg₀ : (∫ x in (0 : ℝ)..1, g x) = 0 := by
    simp [g, intervalIntegral.integral_const_mul, integral_slope]
  rw [hg₀, add_zero]
  have hm2 : 2 ≤ (m : ℝ) := by exact_mod_cast hm
  have hmpos : 0 < (m : ℝ) := by linarith
  have hj₀ : (m : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Ico.mp hj).1
  have hcompare : (∫ x in (0 : ℝ)..1, f x) ≤ ∫ x in (0 : ℝ)..1, -bump x := by
    apply intervalIntegral.integral_mono_on zero_le_one
      (hf.intervalIntegrable _ _) (hb.neg.intervalIntegrable _ _)
    intro x hx
    have hbₓ : 0 ≤ bump x := by
      unfold bump
      exact mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg (sub_nonneg.mpr hx.2) _)
    have hc : (1 - 2 * ((j : ℝ) + 2 + x)) / m ≤ -1 :=
      (div_le_iff₀ hmpos).2 (by linarith [hx.1])
    simpa [f] using mul_le_mul_of_nonneg_left hc hbₓ
  rw [intervalIntegral.integral_neg] at hcompare
  apply le_trans _ (neg_le_abs _)
  rw [← mul_neg]
  exact mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le

/-- A smooth, compactly supported profile that agrees locally with the identity on the
whole interval `[1,3]`. -/
noncomputable def bandCutoff (y : ℝ) : ℝ :=
  y * Real.smoothTransition (8 * y - 5) * Real.smoothTransition (15 / 2 - 2 * y)

/-- The chosen cutoff has derivatives of every order. -/
theorem band_cutoff_smooth : ContDiff ℝ (⊤ : ℕ∞) bandCutoff := by
  unfold bandCutoff
  fun_prop

/-- The topological support of the cutoff stays strictly inside `(1/2,4)`. -/
theorem band_cutoff_support : tsupport bandCutoff ⊆ Icc ((5 : ℝ) / 8) (15 / 4) := by
  apply closure_minimal _ isClosed_Icc
  intro y hy
  constructor
  · by_contra! hl
    have hz := Real.smoothTransition.zero_of_nonpos (show 8 * y - 5 ≤ 0 by linarith)
    exact hy (by simp [bandCutoff, hz])
  · by_contra! hr
    have hz := Real.smoothTransition.zero_of_nonpos (show 15 / 2 - 2 * y ≤ 0 by linarith)
    exact hy (by simp [bandCutoff, hz])

/-- The compact cutoff supplies the linearity hypothesis for the annular moment bound. -/
theorem band_cutoff_linear (y : ℝ) (hy : y ∈ Icc (1 : ℝ) 3) :
    bandCutoff =ᶠ[𝓝 y] id := by
  have hl : (3 : ℝ) / 4 < y := by linarith [hy.1]
  have hr : y < (13 : ℝ) / 4 := by linarith [hy.2]
  filter_upwards [Ioo_mem_nhds hl hr] with x hx
  have h₁ := Real.smoothTransition.one_of_one_le (show 1 ≤ 8 * x - 5 by linarith [hx.1])
  have h₂ := Real.smoothTransition.one_of_one_le (show 1 ≤ 15 / 2 - 2 * x by linarith [hx.2])
  simp [bandCutoff, h₁, h₂]

private theorem deriv_bandProfile (H : ℝ → ℝ) (hH : Differentiable ℝ H) (m : ℕ) (s : ℝ) :
    deriv (bandProfile H m) s = Real.sqrt (m : ℝ) / m * deriv H (s / m) := by
  have hdiv := (hasDerivAt_id s).div_const (m : ℝ)
  have hd := ((hH (s / m)).hasDerivAt.comp s hdiv).const_mul (Real.sqrt (m : ℝ))
  convert hd.deriv using 1
  dsimp
  ring

private theorem deriv_deriv_bandProfile (H : ℝ → ℝ) (hH : ContDiff ℝ 2 H) (m : ℕ) (s : ℝ) :
    deriv (deriv (bandProfile H m)) s =
      Real.sqrt (m : ℝ) / (m : ℝ)^2 * deriv (deriv H) (s / m) := by
  rw [show deriv (bandProfile H m) = fun x => Real.sqrt (m : ℝ) / m * deriv H (x / m) from
    funext (deriv_bandProfile H (hH.differentiable (by norm_num)) m)]
  have hdiv := (hasDerivAt_id s).div_const (m : ℝ)
  have hd := ((hH.differentiable_deriv_two (s / m)).hasDerivAt.comp s hdiv).const_mul
    (Real.sqrt (m : ℝ) / m)
  convert hd.deriv using 1
  simp only [pow_two, div_eq_mul_inv, mul_inv_rev]
  ring

private theorem integral_band_rescale (m : ℕ) (hm : 0 < m) (g : ℝ → ℝ) :
    (∫ s in (m : ℝ) / 2..(4 * m : ℝ), g (s / m)) =
      (m : ℝ) * ∫ y in (1 / 2 : ℝ)..4, g y := by
  have hpos : 0 < (m : ℝ) := by exact_mod_cast hm
  rw [intervalIntegral.integral_comp_div g hpos.ne', smul_eq_mul, div_right_comm,
    div_self hpos.ne', mul_div_cancel_right₀ _ hpos.ne']

/-- Scaling preserves the integral of the squared first derivative and multiplies the integral
of the squared second derivative by the inverse square of the scale. -/
theorem band_derivative_energy (H : ℝ → ℝ) (hH : ContDiff ℝ 2 H) (m : ℕ) (hm : 0 < m) :
    (∫ s in (m : ℝ) / 2..(4 * m : ℝ), (deriv (bandProfile H m) s)^2) =
        (∫ y in (1 / 2 : ℝ)..4, (deriv H y)^2) ∧
      (∫ s in (m : ℝ) / 2..(4 * m : ℝ), (deriv (deriv (bandProfile H m)) s)^2) =
        (m : ℝ)⁻¹^2 * ∫ y in (1 / 2 : ℝ)..4, (deriv (deriv H) y)^2 := by
  have hpos : 0 < (m : ℝ) := by exact_mod_cast hm
  constructor
  · simp_rw [deriv_bandProfile H (hH.differentiable (by norm_num)) m, mul_pow]
    rw [intervalIntegral.integral_const_mul, integral_band_rescale m hm (fun y => (deriv H y)^2)]
    rw [div_pow, Real.sq_sqrt hpos.le]
    field_simp
  · simp_rw [deriv_deriv_bandProfile H hH m, mul_pow]
    rw [intervalIntegral.integral_const_mul, integral_band_rescale m hm
      (fun y => (deriv (deriv H) y)^2)]
    rw [div_pow, Real.sq_sqrt hpos.le]
    field_simp

/-- Dirichlet energy in logarithmic radius after angular integration.
For g = F′ and k = F″, the angular integral is π times 3g² + (g−k)². -/
noncomputable def bandGradientEnergy (m : ℕ) : ℝ :=
  let g := deriv (bandProfile bandCutoff m)
  Real.pi * ∫ s in (m : ℝ) / 2..(4 * m : ℝ), 3 * (g s)^2 + (g s - deriv g s)^2

/-- Separated radial integrals controlling the Dirichlet energy. -/
noncomputable def bandGradientBound (m : ℕ) : ℝ :=
  5 * Real.pi * ((∫ s in (m : ℝ) / 2..(4 * m : ℝ), (deriv (bandProfile bandCutoff m) s)^2) +
    ∫ s in (m : ℝ) / 2..(4 * m : ℝ), (deriv (deriv (bandProfile bandCutoff m)) s)^2)

/-- A single unscaled integral bounds the energies of all dilated profiles. -/
theorem band_gradient_bound {m : ℕ} (hm : 2 ≤ m) :
    bandGradientEnergy m ≤ bandGradientBound 1 := by
  have smooth : ContDiff ℝ 2 bandCutoff := band_cutoff_smooth.of_le (by norm_cast)
  have scaled : ContDiff ℝ 2 (bandProfile bandCutoff m) :=
    contDiff_const.mul (smooth.comp (contDiff_id.div_const _))
  let g := deriv (bandProfile bandCutoff m)
  have cg : Continuous g := scaled.continuous_deriv (by norm_num)
  have ck : Continuous (deriv g) := (ContDiff.deriv' (n := 1) scaled).continuous_deriv_one
  apply le_trans (b := bandGradientBound m)
  · have h : (m : ℝ) / 2 ≤ 4 * m := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have gi := (cg.pow 2).intervalIntegrable (μ := volume) ((m : ℝ)/2) (4*m)
    have ki := (ck.pow 2).intervalIntegrable (μ := volume) ((m : ℝ)/2) (4*m)
    unfold bandGradientBound
    rw [← intervalIntegral.integral_add gi ki, mul_comm 5, mul_assoc,
      ← intervalIntegral.integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
    apply intervalIntegral.integral_mono_on h
      ((gi.const_mul 3).add (((cg.sub ck).pow 2).intervalIntegrable _ _)) ((gi.add ki).const_mul 5)
    intro s _
    nlinarith only [sq_nonneg (g s + deriv g s), sq_nonneg (deriv g s)]
  have pos : 0 < m := by omega
  obtain ⟨first, second⟩ := band_derivative_energy bandCutoff smooth m pos
  obtain ⟨base₁, base₂⟩ := band_derivative_energy bandCutoff smooth 1 (by decide)
  have small : ((m : ℝ)⁻¹)^2 ≤ 1 := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast pos
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hm1)
  unfold bandGradientBound
  rw [first, second, base₁, base₂, Nat.cast_one, inv_one, one_pow, one_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add le_rfl
  exact mul_le_of_le_one_left
    (intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => sq_nonneg _)) small

end CNSAV.Rough
