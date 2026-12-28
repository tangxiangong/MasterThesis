import CNSAV.SharpIntegrals
import CNSAV.SharpProfile
import CNSAV.SharpCutoff

/-! Radial costs for the capped profile with a logarithmic singularity. -/

namespace CNSAV.Rough
open Filter MeasureTheory Set intervalIntegral
noncomputable section

/-- Absolute sum of the first three profile derivatives. These control
Cartesian velocity derivatives after recovering the radial factors. -/
def jet (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  |deriv f s| + |deriv (deriv f) s| + |deriv (deriv (deriv f)) s|

/-- Scaled Hessian cost, including a term for the smooth outer annulus. -/
def bend (f : ℝ → ℝ) (L : ℝ) : ℝ :=
  Real.exp (-2*L) + ∫ s in (2 : ℝ)..(L+1), Real.exp (2*(s-L)) * (jet f s)^2

/-- Radial contribution to the squared norm of the convective acceleration. -/
def workCost (f : ℝ → ℝ) (L : ℝ) : ℝ :=
  1 + ∫ s in (2 : ℝ)..(L+1), ((|f s| + jet f s) * jet f s)^2

/-- The squared velocity changes from the original profile, integrated with
the inner-disk area weight and scaled by the squared cutoff radius. -/
def tailCost (f : ℝ → ℝ) (L : ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), Real.exp (-2*x) *
    (|profile (L+x) - f (L+x)| + |deriv profile (L+x) - deriv f (L+x)|)^2

private theorem jet_nonneg (f : ℝ → ℝ) (s : ℝ) : 0 ≤ jet f s := by
  unfold jet
  positivity

private theorem jet_continuous {f : ℝ → ℝ} (smooth : ContDiffOn ℝ 3 f (Ioi (1 : ℝ))) :
    ContinuousOn (jet f) (Ioi (1 : ℝ)) := by
  have hd₁ : ContDiffOn ℝ 2 (deriv f) (Ioi (1 : ℝ)) := smooth.deriv_of_isOpen isOpen_Ioi le_rfl
  have hd₂ : ContDiffOn ℝ 1 (deriv (deriv f)) (Ioi (1 : ℝ)) := hd₁.deriv_of_isOpen isOpen_Ioi le_rfl
  have hd₃ := hd₂.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
  exact (hd₁.continuousOn.abs.add hd₂.continuousOn.abs).add hd₃.abs

private theorem power_sq {s p : ℝ} (hs : 0 < s) : (s ^ p)^2 = s ^ (2*p) := by
  rw [pow_two, ← Real.rpow_add hs, two_mul]

private theorem tail_le {f : ℝ → ℝ} {K L : ℝ} (hL : 4 ≤ L)
    (smooth : ContDiffOn ℝ 3 f (Ioi (1 : ℝ)))
    (difference : ∀ s ≥ L,
      |profile s - f s| + |deriv profile s - deriv f s| ≤ K * (1+s-L) * L ^ (-2/3 : ℝ)) :
    tailCost f L ≤ (5/4 * K^2) * L ^ (-4/3 : ℝ) := by
  let d (x : ℝ) := |profile (L+x) - f (L+x)| + |deriv profile (L+x) - deriv f (L+x)|
  let g (x : ℝ) := Real.exp (-2*x) * (d x)^2
  let P : ℝ := K^2 * L ^ (-4/3 : ℝ)
  have hp : ContDiffOn ℝ 3 profile (Ioi (1 : ℝ)) :=
    fun s hs => (profile_smooth_three hs).contDiffWithinAt
  have shift : Continuous (fun x : ℝ => L+x) := by fun_prop
  have maps : MapsTo (fun x : ℝ => L+x) (Ioi 0) (Ioi 1) := by
    intro x hx
    exact mem_Ioi.mpr (by linarith [mem_Ioi.mp hx])
  have cd : ContinuousOn d (Ioi 0) := by
    have h₀ := hp.continuousOn.sub smooth.continuousOn
    have h₁ := (hp.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)).sub
      (smooth.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num))
    exact (h₀.abs.add h₁.abs).comp shift.continuousOn maps
  have ce : Continuous (fun x : ℝ => Real.exp (-2*x)) := by fun_prop
  have cg : ContinuousOn g (Ioi 0) := ce.continuousOn.mul (cd.pow 2)
  have integrable := center_integrable.const_mul P
  have compare : ∀ᵐ x ∂volume.restrict (Ioi 0), g x ≤ P * (Real.exp (-2*x) * (1+x)^2) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with x hx
    have hx0 : 0 ≤ x := hx.le
    have hd : d x ≤ (K * L ^ (-2/3 : ℝ)) * (1+x) := by
      refine (difference (L+x) (by linarith)).trans_eq ?_
      ring
    calc
      _ ≤ Real.exp (-2*x) * ((K * L ^ (-2/3 : ℝ)) * (1+x))^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold d; positivity) hd 2)
          (Real.exp_nonneg _)
      _ = _ := by
        rw [mul_pow, mul_pow, power_sq (show 0 < L by linarith),
          show (2 : ℝ)*(-2/3) = -4/3 by norm_num]
        unfold P
        ring
  have hi : IntegrableOn g (Ioi 0) volume := by
    refine integrable.mono' (cg.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [compare] with x hx
    rwa [Real.norm_of_nonneg (show 0 ≤ g x by unfold g; positivity)]
  calc
    tailCost f L ≤ ∫ x in Ioi (0 : ℝ), P * (Real.exp (-2*x) * (1+x)^2) :=
      MeasureTheory.integral_mono_ae hi integrable compare
    _ = _ := by
      rw [MeasureTheory.integral_const_mul, center_integral]
      unfold P
      ring

private theorem bend_le {H K L : ℝ} {f : ℝ → ℝ} (hL : 4 ≤ L)
    (smooth : ContinuousOn (jet f) (Ioi (1 : ℝ)))
    (Hbound : Real.exp (-2*L) +
      (∫ s in (2 : ℝ)..(L+1), Real.exp (2*(s-L)) * s ^ (-4/3 : ℝ)) ≤ H * L ^ (-4/3 : ℝ))
    (jets : ∀ s, 2 ≤ s → s ≤ L+1 → jet f s ≤ K * s ^ (-2/3 : ℝ)) :
    bend f L ≤ (1+K^2) * H * L ^ (-4/3 : ℝ) := by
  let q (s : ℝ) := Real.exp (2*(s-L)) * s ^ (-4/3 : ℝ)
  let J : ℝ := 1+K^2
  have hab : (2 : ℝ) ≤ L+1 := by linarith
  have he : Continuous (fun s : ℝ => Real.exp (2*(s-L))) := by fun_prop
  have cq : ContinuousOn q (Icc 2 (L+1)) := by
    exact he.continuousOn.mul (continuousOn_id.rpow_const
      (fun s hs => Or.inl (show 0 < s by linarith [hs.1]).ne'))
  have qi : IntervalIntegrable q volume 2 (L+1) := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le hab]
  have hi : IntervalIntegrable (fun s : ℝ => Real.exp (2*(s-L)) * (jet f s)^2) volume 2 (L+1) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact he.continuousOn.mul ((smooth.mono (fun _ hs => mem_Ioi.mpr (by linarith [hs.1]))).pow 2)
  have hb : (∫ s in (2 : ℝ)..(L+1), Real.exp (2*(s-L)) * (jet f s)^2) ≤
      J * ∫ s in (2 : ℝ)..(L+1), q s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab hi (qi.const_mul J) (fun s hs => ?_)
    have hp : 0 < s := by linarith [hs.1]
    have hj := pow_le_pow_left₀ (jet_nonneg f s) (jets s hs.1 hs.2) 2
    rw [mul_pow, power_sq hp, show (2 : ℝ)*(-2/3) = -4/3 by norm_num] at hj
    calc
      _ ≤ Real.exp (2*(s-L)) * (K^2 * s^(-4/3 : ℝ)) :=
        mul_le_mul_of_nonneg_left hj (Real.exp_nonneg _)
      _ = K^2 * q s := by unfold q; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [J]; linarith) (by unfold q; positivity)
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have he : Real.exp (-2*L) ≤ J * Real.exp (-2*L) := by
    have positive := mul_nonneg (sq_nonneg K) (Real.exp_nonneg (-2*L))
    dsimp [J]
    linarith only [positive]
  calc
    bend f L ≤ J * Real.exp (-2*L) + J * (∫ s in (2 : ℝ)..(L+1), q s) :=
      add_le_add he hb
    _ = J * (Real.exp (-2*L) + ∫ s in (2 : ℝ)..(L+1), q s) := by ring
    _ ≤ J * (H * L ^ (-4/3 : ℝ)) := mul_le_mul_of_nonneg_left Hbound hJ
    _ = _ := by unfold J; ring

private theorem work_le {W K L : ℝ} {f : ℝ → ℝ} (hK : 0 ≤ K) (hL : 4 ≤ L)
    (smooth : ContinuousOn f (Ioi (1 : ℝ))) (smoothJet : ContinuousOn (jet f) (Ioi (1 : ℝ)))
    (Wbound : (∫ s in (2 : ℝ)..(L+1), s ^ (-2/3 : ℝ)) ≤ W * L ^ (1/3 : ℝ))
    (bounds : ∀ s, 2 ≤ s → s ≤ L+1 → |f s| ≤ K * s ^ (1/3 : ℝ) ∧ jet f s ≤ K * s ^ (-2/3 : ℝ)) :
    workCost f L ≤ (1 + (2*K^2)^2 * W) * L ^ (1/3 : ℝ) := by
  let q (s : ℝ) := s ^ (-2/3 : ℝ)
  let P : ℝ := (2*K^2)^2
  have hab : (2 : ℝ) ≤ L+1 := by linarith
  have hP : 0 ≤ P := sq_nonneg _
  have qi : IntervalIntegrable q volume 2 (L+1) := intervalIntegrable_rpow' (by norm_num)
  have hi : IntervalIntegrable (fun s : ℝ => ((|f s| + jet f s) * jet f s)^2) volume 2 (L+1) := by
    have hc := ((smooth.abs.add smoothJet).mul smoothJet).pow 2
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact hc.mono (fun _ hs => mem_Ioi.mpr (by linarith [hs.1]))
  have hw : (∫ s in (2 : ℝ)..(L+1), ((|f s| + jet f s) * jet f s)^2) ≤
      P * ∫ s in (2 : ℝ)..(L+1), q s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab hi (qi.const_mul P) (fun s hs => ?_)
    obtain ⟨hf, hj⟩ := bounds s hs.1 hs.2
    have hp : 0 < s := by linarith [hs.1]
    have hq : s ^ (-2/3 : ℝ) ≤ s ^ (1/3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [hs.1]) (by norm_num)
    have hk := mul_le_mul_of_nonneg_left hq hK
    have hs₁ : |f s| + jet f s ≤ 2 * K * s ^ (1/3 : ℝ) := by
      linarith only [hf, hj, hk]
    have hs₂ : (|f s| + jet f s) * jet f s ≤ 2 * K^2 * s ^ (-1/3 : ℝ) := by
      calc
        _ ≤ (2 * K * s ^ (1/3 : ℝ)) * (K * s ^ (-2/3 : ℝ)) :=
          mul_le_mul hs₁ hj (jet_nonneg f s) (by positivity)
        _ = _ := by
          rw [show (-1/3 : ℝ) = 1/3 + (-2/3) by norm_num, Real.rpow_add hp]
          ring
    calc
      _ ≤ (2 * K^2 * s ^ (-1/3 : ℝ))^2 :=
        pow_le_pow_left₀ (mul_nonneg (add_nonneg (abs_nonneg _) (jet_nonneg f s)) (jet_nonneg f s)) hs₂ 2
      _ = _ := by rw [mul_pow, power_sq hp, show (2 : ℝ)*(-1/3) = -2/3 by norm_num]
  calc
    workCost f L ≤ L ^ (1/3 : ℝ) + P * (∫ s in (2 : ℝ)..(L+1), q s) :=
      add_le_add (Real.one_le_rpow (by linarith) (by norm_num)) hw
    _ ≤ L ^ (1/3 : ℝ) + P * (W * L ^ (1/3 : ℝ)) :=
      add_le_add_left (mul_le_mul_of_nonneg_left Wbound hP) _
    _ = _ := by unfold P; ring

/-- One constant controls the inner-disk error, the squared scaled Hessian
norm, and the squared convective norm of the capped profile for every
logarithmic cutoff radius L ≥ 4. -/
theorem cap_energy {χ : ℝ → ℝ} {A : ℝ} (hc : Cutoff χ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 4 ≤ L →
      let f := cappedProfile profile χ L
      tailCost f L ≤ C * L ^ (-4/3 : ℝ) ∧
        bend f L ≤ C * L ^ (-4/3 : ℝ) ∧ workCost f L ≤ C * L ^ (1/3 : ℝ) := by
  obtain ⟨K, hK, hprofile⟩ := profile_bounds
  obtain ⟨M, hM, hcap⟩ := capped_bounds hK (fun _ hs => profile_smooth_three hs) hprofile hc
  obtain ⟨H, hH, hHbound⟩ := hessian_integral_full
  obtain ⟨W, hW, hWbound⟩ := convection_integral
  let T : ℝ := 5/4 * M^2
  let B : ℝ := (1+M^2) * H
  let V : ℝ := 1 + (2*M^2)^2 * W
  let C : ℝ := T + B + V
  have t0 : 0 ≤ T := by unfold T; positivity
  have b0 : 0 ≤ B := by unfold B; positivity
  have v0 : 0 < V := by unfold V; positivity
  refine ⟨C, by unfold C; linarith, fun L hL => ?_⟩
  have p0 := Real.rpow_nonneg (show 0 ≤ L by linarith) (-4/3 : ℝ)
  have p1 := Real.rpow_nonneg (show 0 ≤ L by linarith) (1/3 : ℝ)
  obtain ⟨ht, hb⟩ := hcap L hL
  have smooth : ContDiffOn ℝ 3 (cappedProfile profile χ L) (Ioi (1 : ℝ)) :=
    fun s hs => (capped_smooth hc (profile_smooth_three hs)).contDiffWithinAt
  have smoothJet := jet_continuous smooth
  exact ⟨(tail_le hL smooth ht).trans (mul_le_mul_of_nonneg_right (show T ≤ C by unfold C; linarith) p0),
    (bend_le hL smoothJet (hHbound L hL) (fun s hl hr => (hb s hl hr).2)).trans
      (mul_le_mul_of_nonneg_right (show B ≤ C by unfold C; linarith) p0),
    (work_le hM.le hL smooth.continuousOn smoothJet (hWbound L hL) hb).trans
      (mul_le_mul_of_nonneg_right (show V ≤ C by unfold C; linarith) p1)⟩

end
end CNSAV.Rough
