import CNSAV.External
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Spatial comparison by the integrated Galerkin error equation. -/

namespace CNSAV

open Set MeasureTheory Filter intervalIntegral
open scoped Topology Interval

set_option maxHeartbeats 600000 in
private theorem spatial_kernel_bound {t : ℝ} (ht : 0 < t) :
    let g := fun s ↦ (t - s) ^ (-(5 / 8) : ℝ) * s ^ (-(3 / 4) : ℝ)
    IntervalIntegrable g volume 0 t ∧ (∫ s in 0..t, g s) ≤ 16 * t ^ (-(3 / 8) : ℝ) := by
  let g := fun s ↦ (t - s) ^ (-(5 / 8) : ℝ) * s ^ (-(3 / 4) : ℝ)
  let b := t / 2
  have hb : 0 < b := by dsimp [b]; positivity
  have hbt : b < t := by dsimp [b]; linarith
  have ha : t - b = b := by dsimp [b]; ring
  have il : IntervalIntegrable (fun s : ℝ ↦ s ^ (-(3 / 4) : ℝ)) volume 0 b :=
    intervalIntegrable_rpow' (by norm_num)
  have ir : IntervalIntegrable (fun s ↦ (t - s) ^ (-(5 / 8) : ℝ)) volume b t := by
    have power : IntervalIntegrable (fun s : ℝ ↦ s ^ (-(5 / 8) : ℝ)) volume 0 (t - b) :=
      intervalIntegrable_rpow' (by norm_num)
    simpa using (power.comp_sub_left t).symm
  have hl : IntervalIntegrable g volume 0 b := by
    have continuous : ContinuousOn (fun s ↦ (t - s) ^ (-(5 / 8) : ℝ)) ([[0, b]]) := by
      rw [uIcc_of_le hb.le]
      exact (continuous_const.sub continuous_id).continuousOn.rpow_const
        (fun s hs ↦ Or.inl (ne_of_gt (show 0 < t-s by linarith only [hs.2, hbt])))
    simpa only [g, mul_comm] using il.mul_continuousOn continuous
  have hr : IntervalIntegrable g volume b t := by
    apply ir.mul_continuousOn
    rw [uIcc_of_le hbt.le]
    exact continuousOn_id.rpow_const (fun s hs ↦ Or.inl (ne_of_gt (hb.trans_le hs.1)))
  refine ⟨hl.trans hr, ?_⟩
  have lp : (∫ s in 0..b, s ^ (-(3 / 4) : ℝ)) = 4 * b ^ (1 / 4 : ℝ) := by
    rw [integral_rpow (Or.inl (by norm_num : -1 < (-(3 / 4) : ℝ)))]
    norm_num [Real.zero_rpow]
    ring
  have rp : (∫ s in b..t, (t - s) ^ (-(5 / 8) : ℝ)) = (8 / 3) * b ^ (3 / 8 : ℝ) := by
    rw [integral_comp_sub_left (fun s : ℝ ↦ s ^ (-(5 / 8) : ℝ)), sub_self, ha,
      integral_rpow (Or.inl (by norm_num : -1 < (-(5 / 8) : ℝ)))]
    norm_num [Real.zero_rpow]
    ring
  have lbound : (∫ s in 0..b, g s) ≤ 4 * b ^ (-(3 / 8) : ℝ) := by
    calc
      _ ≤ ∫ s in 0..b, b ^ (-(5 / 8) : ℝ) * s ^ (-(3 / 4) : ℝ) := by
        apply integral_mono_on_of_le_Ioo hb.le hl (il.const_mul _)
        intro s hs
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hb (by linarith [hs.2]) (by norm_num))
          (Real.rpow_nonneg hs.1.le _)
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, lp, ← mul_left_comm, ← Real.rpow_add hb]
        norm_num
  have rbound : (∫ s in b..t, g s) ≤ (8 / 3) * b ^ (-(3 / 8) : ℝ) := by
    calc
      _ ≤ ∫ s in b..t, (t - s) ^ (-(5 / 8) : ℝ) * b ^ (-(3 / 4) : ℝ) := by
        apply integral_mono_on_of_le_Ioo hbt.le hr (ir.mul_const _)
        intro s hs
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hb hs.1.le (by norm_num))
          (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
      _ = _ := by rw [intervalIntegral.integral_mul_const, rp, mul_assoc, ← Real.rpow_add hb]; norm_num
  change (∫ s in 0..t, g s) ≤ _
  rw [← integral_add_adjacent_intervals hl hr]
  have scaling : b ^ (-(3 / 8) : ℝ) ≤ 2 * t ^ (-(3 / 8) : ℝ) := by
    have b_eq : b = t * (2 : ℝ)⁻¹ := by dsimp [b]; ring
    rw [b_eq, Real.mul_rpow ht.le (by norm_num), Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg, mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (3 / 8 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
      (Real.rpow_nonneg ht.le _)
  linarith only [lbound, rbound, scaling, Real.rpow_nonneg ht.le (-(3 / 8) : ℝ)]

private theorem exp_neg_power {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) ≤ x ^ (-(1 / 8) : ℝ) := by
  rw [Real.exp_neg, Real.rpow_neg hx.le]
  apply inv_anti₀ (Real.rpow_pos_of_pos hx _)
  by_cases h : x ≤ 1
  · exact (Real.rpow_le_one hx.le h (by norm_num)).trans (Real.one_le_exp hx.le)
  · exact ((Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h)
        (by norm_num : (1 / 8 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _) ).trans (by linarith only [Real.add_one_le_exp x])

section WeightedKernel

variable {H V : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

set_option maxHeartbeats 600000 in
omit [NormedSpace ℝ H] [CompleteSpace H] [CompleteSpace V] in
/-- A half-power smoothing kernel with coefficient of order s^(-1/4)
preserves a forcing bound of order t^(-1/2). An exponential weight makes
the convolution contractive in the weighted uniform norm. -/
theorem spatial_weighted_kernel_gronwall {T B : ℝ} (hT : 0 < T) (hB : 0 ≤ B) :
    ∀ (e : ℝ → H) (f : ℝ → ℝ → V) (A : ℝ), 0 ≤ A →
      ContinuousOn e (Icc 0 T) →
      (∀ t ∈ Ioc 0 T, ‖e t‖ ≤ A * t ^ (-(1 / 2) : ℝ) + ‖∫ s in 0..t, f t s‖) →
      (∀ t ∈ Ioc 0 T, ∀ s ∈ Ioo 0 t,
        ‖f t s‖ ≤ B * ((t - s) ^ (-(1 / 2) : ℝ) * (s ^ (-(1 / 4) : ℝ) * ‖e s‖))) →
      ∀ t ∈ Ioc 0 T, ‖e t‖ ≤
        2 * Real.exp ((1 + 32*B*T^(1/8 : ℝ))^8*T) * A * t ^ (-(1 / 2) : ℝ) := by
  let k := 1 + 32 * B * T ^ (1 / 8 : ℝ)
  have hk : 0 < k := by dsimp [k]; positivity
  let rate : ℝ := k ^ (8 : ℕ)
  have hRate : 0 < rate := by dsimp [rate]; positivity
  have ratePow : rate ^ (-(1 / 8) : ℝ) = k⁻¹ := by
    rw [Real.rpow_neg hRate.le]
    congr 1
    dsimp [rate]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hk.le]
    norm_num
  intro e f A hA hcont inequality nonlinear
  let F := fun t : ℝ ↦ t ^ (1 / 2 : ℝ) * Real.exp (-rate * t) * ‖e t‖
  have cf : ContinuousOn F (Icc 0 T) :=
    (continuousOn_id.rpow_const (fun _ _ ↦ Or.inr (by norm_num))).mul
      ((Real.continuous_exp.comp ((continuous_const : Continuous (fun _ : ℝ ↦ -rate)).mul
        continuous_id)).continuousOn) |>.mul hcont.norm
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, le_rfl, hT.le⟩ : (Icc 0 T).Nonempty) cf
  have hmpos : 0 ≤ F m :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hm.1 _) (Real.exp_pos _).le) (norm_nonneg _)
  have AB (t : ℝ) (ht : t ∈ Ioc 0 T) : F t ≤ A + F m / 2 := by
    let w := t ^ (1 / 2 : ℝ) * Real.exp (-rate * t)
    let g := fun s ↦ (t - s) ^ (-(5 / 8) : ℝ) * s ^ (-(3 / 4) : ℝ)
    have hw : 0 < w := mul_pos (Real.rpow_pos_of_pos ht.1 _) (Real.exp_pos _)
    obtain ⟨ig, kg⟩ := spatial_kernel_bound ht.1
    let q := B * F m * t ^ (1 / 2 : ℝ) * k⁻¹
    have hq : 0 ≤ q :=
      mul_nonneg (mul_nonneg (mul_nonneg hB hmpos) (Real.rpow_nonneg ht.1.le _)) (inv_nonneg.mpr hk.le)
    have part (s : ℝ) (hs : s ∈ Ioo 0 t) : ‖w • f t s‖ ≤ q * g s := by
      have hst : 0 < t - s := sub_pos.mpr hs.2
      have he : ‖e s‖ = F s * (s ^ (-(1 / 2) : ℝ) * Real.exp (rate * s)) := by
        dsimp [F]
        rw [show -rate * s = -(rate * s) by ring, Real.exp_neg, Real.rpow_neg hs.1.le]
        field_simp [(Real.rpow_pos_of_pos hs.1 (1 / 2 : ℝ)).ne', Real.exp_ne_zero]
        rw [mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hs.1 (1 / 2 : ℝ)).ne']
      have decay : Real.exp (-rate * (t - s)) ≤ k⁻¹ * (t - s) ^ (-(1 / 8) : ℝ) := by
        have hs' := exp_neg_power (mul_pos hRate hst)
        rw [Real.mul_rpow hRate.le hst.le, ratePow] at hs'
        simpa only [neg_mul] using hs'
      rw [norm_smul, Real.norm_of_nonneg hw.le]
      calc
        _ ≤ w * (B * ((t - s) ^ (-(1 / 2) : ℝ) * (s ^ (-(1 / 4) : ℝ) * ‖e s‖))) :=
          mul_le_mul_of_nonneg_left (nonlinear t ht s hs) hw.le
        _ = B * t ^ (1 / 2 : ℝ) * F s *
            ((t - s) ^ (-(1 / 2) : ℝ) * s ^ (-(3 / 4) : ℝ)) * Real.exp (-rate * (t - s)) := by
          rw [he, show s ^ (-(3 / 4) : ℝ) = s ^ (-(1 / 4) : ℝ) * s ^ (-(1 / 2) : ℝ) by
            rw [← Real.rpow_add hs.1]; norm_num, show -rate * (t - s) = -rate * t + rate * s by ring,
            Real.exp_add]
          dsimp only [w]
          ring
        _ ≤ B * t ^ (1 / 2 : ℝ) * F m *
            ((t - s) ^ (-(1 / 2) : ℝ) * s ^ (-(3 / 4) : ℝ)) *
              (k⁻¹ * (t - s) ^ (-(1 / 8) : ℝ)) := by
          have hx : F s ≤ F m := hmax (show s ∈ Icc 0 T from ⟨hs.1.le, hs.2.le.trans ht.2⟩)
          have a0 : 0 ≤ B * t ^ (1 / 2 : ℝ) := mul_nonneg hB (Real.rpow_nonneg ht.1.le _)
          have b0 : 0 ≤ (t - s) ^ (-(1 / 2) : ℝ) * s ^ (-(3 / 4) : ℝ) :=
            mul_nonneg (Real.rpow_nonneg hst.le _) (Real.rpow_nonneg hs.1.le _)
          exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx a0) b0)
            decay (Real.exp_pos _).le (mul_nonneg (mul_nonneg a0 hmpos) b0)
        _ = _ := by
          dsimp [q, g]
          rw [show (t - s) ^ (-(5 / 8) : ℝ) =
            (t - s) ^ (-(1 / 2) : ℝ) * (t - s) ^ (-(1 / 8) : ℝ) by
              rw [← Real.rpow_add hst]; norm_num]
          ring
    have hne : ∀ᵐ s : ℝ ∂volume, s ≠ t := by rw [ae_iff]; simp
    have normInt := norm_integral_le_of_norm_le ht.1.le
      (hne.mono fun s hst hs ↦ part s ⟨hs.1, lt_of_le_of_ne hs.2 hst⟩) (ig.const_mul q)
    rw [intervalIntegral.integral_smul, norm_smul, Real.norm_of_nonneg hw.le, intervalIntegral.integral_const_mul] at normInt
    have intBound : w * ‖∫ s in 0..t, f t s‖ ≤ F m / 2 := by
      refine normInt.trans ((mul_le_mul_of_nonneg_left kg hq).trans ?_)
      have split : t ^ (1 / 2 : ℝ) * t ^ (-(3 / 8) : ℝ) = t ^ (1 / 8 : ℝ) := by
        rw [← Real.rpow_add ht.1]; norm_num
      have polar : q * (16 * t ^ (-(3 / 8) : ℝ)) = F m * (16 * B * t ^ (1 / 8 : ℝ) / k) := by
        rw [← split]; dsimp [q]; ring
      rw [polar, div_eq_mul_inv (F m) 2]
      apply mul_le_mul_of_nonneg_left _ hmpos
      apply (div_le_iff₀ hk).mpr
      have hpow := Real.rpow_le_rpow ht.1.le ht.2 (by norm_num : (0 : ℝ) ≤ 1/8)
      have hmul := mul_le_mul_of_nonneg_left hpow (show 0 ≤ 16 * B by positivity)
      dsimp [k]; linarith only [hmul]
    have forcing : w * (A * t ^ (-(1 / 2) : ℝ)) ≤ A := by
      have hexp := Real.exp_le_one_iff.mpr
        (show -rate * t ≤ 0 from mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hRate.le) ht.1.le)
      have eq : w * (A * t ^ (-(1 / 2) : ℝ)) = Real.exp (-rate * t) * A := by
        dsimp [w]
        rw [Real.rpow_neg ht.1.le]
        field_simp [(Real.rpow_pos_of_pos ht.1 (1 / 2 : ℝ)).ne']
        rw [mul_comm, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos ht.1 (1 / 2 : ℝ)).ne']
      rw [eq]
      exact mul_le_of_le_one_left hA hexp
    exact (mul_le_mul_of_nonneg_left (inequality t ht) hw.le).trans <| by
      rw [mul_add]; exact add_le_add forcing intBound
  have hmBd : F m ≤ 2 * A := by
    rcases hm.1.eq_or_lt with h | h
    · have hz : F m = 0 := by rw [← h]; simp [F, Real.zero_rpow]
      rw [hz]; positivity
    · linarith only [AB m ⟨h, hm.2⟩]
  intro t ht
  have hmax' := (hmax (show t ∈ Icc 0 T from ⟨ht.1.le, ht.2⟩)).trans hmBd
  have transfer : ‖e t‖ = F t * (Real.exp (rate * t) * t ^ (-(1 / 2) : ℝ)) := by
    dsimp [F]
    rw [show -rate * t = -(rate * t) by ring, Real.exp_neg, Real.rpow_neg ht.1.le]
    field_simp [(Real.rpow_pos_of_pos ht.1 (1 / 2 : ℝ)).ne', Real.exp_ne_zero]
    rw [mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos ht.1 (1 / 2 : ℝ)).ne']
  rw [transfer]
  apply (mul_le_mul hmax'
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hRate.le))
      (Real.rpow_nonneg ht.1.le _)) (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht.1.le _))
      (mul_nonneg (by norm_num) hA)).trans_eq
  ring

end WeightedKernel

section ProjectedFlow

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- A Stokes propagator and its spatial error estimates on the discrete velocity
space. The generator includes the viscosity. The bounds are only needed for
nonnegative lags. -/
structure SpatialPropagator (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (C : ℝ) where
  /-- The discrete Stokes generator. -/
  generator : V →L[ℝ] V
  /-- The solution operator at each time lag. -/
  flow : ℝ → V →L[ℝ] V
  /-- The solution operator is the identity at lag zero. -/
  zero : flow 0 = ContinuousLinearMap.id ℝ V
  /-- The derivative with respect to the lag. -/
  deriv : ∀ a, HasDerivAt flow (-(generator.comp (flow a))) a
  /-- The solution operator commutes with the generator. -/
  commute : ∀ a v, flow a (generator v) = generator (flow a v)
  /-- Contractivity at nonnegative lags. -/
  contraction : ∀ a ≥ 0, ‖flow a‖ ≤ 1
  /-- One full derivative of parabolic smoothing. -/
  smoothing : ∀ a > 0, ‖generator.comp (flow a)‖ ≤ C / a

omit [CompleteSpace V] in
private theorem clm_flow_right {C : ℝ} (p : SpatialPropagator V C) (t s : ℝ) :
    HasDerivAt (fun x ↦ p.flow (t - x)) (p.generator.comp (p.flow (t-s))) s := by
  have hs : HasDerivAt (fun x : ℝ ↦ t - x) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub t
  simpa only [Function.comp_apply, neg_smul, one_smul, neg_neg] using (p.deriv (t-s)).scomp s hs

private theorem positive_power_norm {t R C : ℝ} (p : SpatialPropagator V C)
    {r dr : ℝ → V} (ht : 0 < t) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (deriv : ∀ s ∈ Icc (t/2) t, HasDerivAt r (dr s) s)
    (cdr : ContinuousOn dr (Icc (t/2) t))
    (value : ∀ s ∈ Ioc 0 t, ‖r s‖ ≤ R * s ^ (-(1/2) : ℝ))
    (slope : ∀ s ∈ Icc (t/2) t, ‖dr s‖ ≤ R * s ^ (-(3/2) : ℝ))
    (integ : IntervalIntegrable (fun s ↦ p.generator (p.flow (t-s) (r s))) volume 0 t) :
    ‖∫ s in 0..t, p.generator (p.flow (t-s) (r s))‖ ≤
      (4*C+5)*R*t ^ (-(1/2) : ℝ) := by
  let b := t / 2
  let L := fun s ↦ p.generator (p.flow (t-s) (r s))
  let R' := fun s ↦ p.flow (t-s) (dr s)
  have hb : 0 < b := by dsimp [b]; positivity
  have hbt : b ≤ t := by dsimp [b]; linarith
  have hδ : t - b = b := by dsimp [b]; ring
  have hcf : Continuous p.flow := continuous_iff_continuousAt.mpr (fun s ↦ (p.deriv s).continuousAt)
  have hl := integ.mono_set (show uIcc 0 b ⊆ uIcc 0 t by
    rw [uIcc_of_le hb.le, uIcc_of_le ht.le]; exact Icc_subset_Icc_right hbt)
  have hr := integ.mono_set (show uIcc b t ⊆ uIcc 0 t by
    rw [uIcc_of_le hbt, uIcc_of_le ht.le]; exact Icc_subset_Icc_left hb.le)
  have hcR : ContinuousOn R' (Icc b t) :=
    (hcf.comp (continuous_const.sub continuous_id)).continuousOn.clm_apply cdr
  have hir : IntervalIntegrable R' volume b t := by
    exact hcR.intervalIntegrable_of_Icc hbt
  have ip : (∫ s in b..t, L s) = r t - p.flow (t-b) (r b) - ∫ s in b..t, R' s := by
    have fundamental := integral_eq_sub_of_hasDerivAt_of_le hbt
      ((hcf.comp (continuous_const.sub continuous_id)).continuousOn.clm_apply
        (fun s hs ↦ (deriv s hs).continuousAt.continuousWithinAt))
      (fun s hs ↦ (clm_flow_right p t s).clm_apply (deriv s ⟨hs.1.le, hs.2.le⟩))
      (hr.add hir)
    change (∫ s in b..t, L s + R' s) = p.flow (t-t) (r t) - p.flow (t-b) (r b) at fundamental
    rw [integral_add hr hir, sub_self, p.zero, ContinuousLinearMap.id_apply] at fundamental
    rw [← fundamental]; abel
  have early : ‖∫ s in 0..b, L s‖ ≤ 4*C*R*t ^ (-(1/2) : ℝ) := by
    have im : IntervalIntegrable (fun s : ℝ ↦ s ^ (-(1/2) : ℝ)) volume 0 b :=
      intervalIntegrable_rpow' (by norm_num)
    have point (s : ℝ) (hs : s ∈ Ioc 0 b) :
        ‖L s‖ ≤ (2*C*R/t) * s ^ (-(1/2) : ℝ) := by
      have hsLag : 0 < t-s := by linarith [hs.2, hδ]
      have sem : ‖p.generator.comp (p.flow (t-s))‖ ≤ 2*C/t := by
        apply (p.smoothing _ hsLag).trans
        apply (div_le_div_iff₀ hsLag ht).mpr
        have slip : t ≤ 2 * (t-s) := by linarith only [hδ,hs.2]
        nlinarith only [mul_le_mul_of_nonneg_left slip hC]
      exact (((p.generator.comp (p.flow (t-s))).le_opNorm _).trans
        (mul_le_mul sem (value s ⟨hs.1, hs.2.trans hbt⟩) (norm_nonneg _) (by positivity))).trans_eq
        (by ring)
    have K := norm_integral_le_of_norm_le hb.le (Eventually.of_forall point)
      (im.const_mul (2*C*R/t))
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num : -1 < (-(1/2) : ℝ)))] at K
    norm_num [Real.zero_rpow] at K
    refine K.trans ?_
    have ratio : t ^ (1/2 : ℝ) / t = t ^ (-(1/2) : ℝ) := by
      nth_rw 2 [← Real.rpow_one t]
      rw [← Real.rpow_sub ht]; norm_num
    have hbpow := Real.rpow_le_rpow hb.le hbt (by norm_num : (0 : ℝ) ≤ 1/2)
    calc
      _ ≤ 2*C*R/t * (t ^ (1/2 : ℝ) / (1/2)) := by gcongr
      _ = _ := by rw [← ratio]; ring
  have scale : b ^ (-(1/2) : ℝ) ≤ 2 * t ^ (-(1/2) : ℝ) := by
    rw [show b = t * (2:ℝ)⁻¹ by dsimp [b]; ring,
      Real.mul_rpow ht.le (by norm_num), Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), neg_neg, mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (by norm_num : (1/2:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)) (Real.rpow_nonneg ht.le _)
  have earlyEndpoint : ‖p.flow (t-b) (r b)‖ ≤ 2 * R * t ^ (-(1/2) : ℝ) := by
    calc
      _ ≤ ‖r b‖ := ((p.flow (t-b)).le_opNorm _).trans <|
        mul_le_of_le_one_left (norm_nonneg _) (p.contraction _ (sub_nonneg.mpr hbt))
      _ ≤ R * b ^ (-(1/2) : ℝ) := value b ⟨hb,hbt⟩
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left scale hR]
  have late : ‖∫ s in b..t, R' s‖ ≤ 2 * R * t ^ (-(1/2) : ℝ) := by
    have point (s : ℝ) (hs : s ∈ uIoc b t) : ‖R' s‖ ≤ R * b ^ (-(3/2) : ℝ) := by
      rw [uIoc_of_le hbt] at hs
      calc
        _ ≤ ‖dr s‖ := ((p.flow (t-s)).le_opNorm _).trans <|
          mul_le_of_le_one_left (norm_nonneg _) (p.contraction _ (sub_nonneg.mpr hs.2))
        _ ≤ R * s ^ (-(3/2) : ℝ) := slope s ⟨hs.1.le,hs.2⟩
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hb hs.1.le (by norm_num)) hR
    have out := norm_integral_le_of_norm_le_const point
    rw [abs_of_nonneg (sub_nonneg.mpr hbt), hδ, mul_assoc,
      show b ^ (-(3/2) : ℝ) * b = b ^ (-(1/2) : ℝ) by
        calc
          _ = b ^ (-(3/2) : ℝ) * b ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hb]; norm_num] at out
    norm_num at out
    exact out.trans (by linarith only [mul_le_mul_of_nonneg_left scale hR])
  change ‖∫ s in 0..t, L s‖ ≤ _
  rw [← integral_add_adjacent_intervals hl hr, ip]
  have bd := (norm_add_le _ _).trans (add_le_add early
    ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add (value t ⟨ht,le_rfl⟩) earlyEndpoint)) late)))
  exact bd.trans_eq (by ring)

end ProjectedFlow

section SpatialError

variable {H V : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- Quantitative data for Galerkin comparison on the time interval [0,T].
The map j embeds the discrete velocity in the continuous mass space.
The Stokes load is the full load, including the contribution that pairs
with the pressure on weakly solenoidal elements. All bounds use the
common constant C and the actual mesh parameter h. -/
structure SpatialEvolutionData (u : ℝ → H) (U : ℝ → V) (j : V →ₗᵢ[ℝ] H)
    (g₁ : Seminorm ℝ H) (h T C : ℝ) where
  /-- Mass projection into the discrete velocity space. -/
  project : H →L[ℝ] V
  /-- The mass projection fixes discrete velocities. -/
  project_id : ∀ x, project (j x) = x
  /-- Contractivity of the mass projection. -/
  project_contract : ‖project‖ ≤ 1
  /-- A divergence-preserving approximation of the exact velocity. -/
  approx : ℝ → V
  /-- Its mass and energy approximation orders on positive times. -/
  approx_bound : ∀ t ∈ Ioc 0 T, ‖u t - j (approx t)‖ + h * g₁ (u t - j (approx t)) ≤
    C * h^2 * t ^ (-(1/2) : ℝ)
  /-- Discrete inverse estimate for the gradient seminorm. -/
  inverse_bound : ∀ z, h * g₁ (j z) ≤ C * ‖z‖
  /-- The discrete Stokes propagator. -/
  propagator : SpatialPropagator V C
  /-- Continuous Stokes reconstruction from a mass-space load. -/
  stokes : H →L[ℝ] H
  /-- Mixed discrete Stokes reconstruction on the same load space. -/
  stokesDiscrete : H →L[ℝ] V
  /-- Mixed reconstruction is the inverse discrete Stokes operator on projected loads. -/
  stokes_discrete_eq : propagator.generator.comp stokesDiscrete = project
  /-- The difference of the discrete and projected continuous Stokes inverses. -/
  stokes_approx : ‖stokesDiscrete - project.comp stokes‖ ≤ C * h^2
  /-- Full Stokes load and its derivative on strictly positive times. -/
  force : ℝ → H
  /-- Derivative of the full Stokes load. -/
  forceDeriv : ℝ → H
  /-- The continuous velocity is recovered by the Stokes equation. -/
  stokes_eq : ∀ t ∈ Ioc 0 T, u t = stokes (force t)
  /-- The load is differentiable away from zero. -/
  force_deriv : ∀ t ∈ Ioc 0 T, HasDerivAt force (forceDeriv t) t
  /-- Enough positive-time regularity of the load derivative for integration by parts. -/
  force_deriv_cont : ∀ a ∈ Ioc 0 T, ContinuousOn forceDeriv (Icc a T)
  /-- Initial-layer norm bounds for the two loads. -/
  force_bounds : ∀ t ∈ Ioc 0 T, ‖force t‖ ≤ C * t ^ (-(1/2) : ℝ) ∧
    ‖forceDeriv t‖ ≤ C * t ^ (-(3/2) : ℝ)
  /-- Difference of the projected exact and discrete convection forces. -/
  nonlinear : ℝ → V
  /-- The projected exact velocity and discrete velocity have the same initial value. -/
  initial : U 0 = project (u 0)
  /-- The exact and discrete velocities are continuous in mass. -/
  continuous_exact : ContinuousOn u (Icc 0 T)
  /-- The semidiscrete trajectory is continuous in mass. -/
  continuous_galerkin : ContinuousOn U (Icc 0 T)
  /-- Subtracting the two momentum equations gives the projected error
  equation with the full Stokes load. -/
  equation : ∀ t ∈ Ioo 0 T, HasDerivAt (fun s ↦ U s - project (u s))
    (project (force t) - propagator.generator (U t) + nonlinear t) t
  /-- Integrability of the propagated projection difference. -/
  linear_integrable : ∀ t ∈ Ioc 0 T, IntervalIntegrable
    (fun s ↦ propagator.generator (propagator.flow (t-s)
      ((stokesDiscrete - project.comp stokes) (force s)))) volume 0 t
  /-- Integrability of the propagated convection difference. -/
  nonlinear_integrable : ∀ t ∈ Ioc 0 T,
    IntervalIntegrable (fun s ↦ propagator.flow (t-s) (nonlinear s)) volume 0 t
  /-- Half-order smoothing and the trilinear estimate on convection differences. -/
  nonlinear_bound : ∀ t ∈ Ioc 0 T, ∀ s ∈ Ioo 0 t,
    ‖propagator.flow (t-s) (nonlinear s)‖ ≤
      C * ((t-s) ^ (-(1/2) : ℝ) * (s ^ (-(1/4) : ℝ) * ‖u s - j (U s)‖))

omit [CompleteSpace H] in
private theorem projected_mild (u : ℝ → H) (U : ℝ → V) (j : V →ₗᵢ[ℝ] H)
    (g₁ : Seminorm ℝ H) {h T C : ℝ} (D : SpatialEvolutionData u U j g₁ h T C)
    (t : ℝ) (ht : t ∈ Ioc 0 T) :
    U t - D.project (u t) =
      (∫ s in 0..t, D.propagator.generator (D.propagator.flow (t-s)
        ((D.stokesDiscrete - D.project.comp D.stokes) (D.force s)))) +
      ∫ s in 0..t, D.propagator.flow (t-s) (D.nonlinear s) := by
  let p := D.propagator
  let d := fun s ↦ U s - D.project (u s)
  let r := fun s ↦ (D.stokesDiscrete - D.project.comp D.stokes) (D.force s)
  let linear := fun s ↦ p.generator (p.flow (t-s) (r s))
  let nonlinear := fun s ↦ p.flow (t-s) (D.nonlinear s)
  have hc := (continuous_iff_continuousAt.mpr (fun x ↦ (p.deriv x).continuousAt)).comp
    (continuous_const.sub continuous_id : Continuous (fun x : ℝ ↦ t - x))
  have dc : ContinuousOn d (Icc 0 T) :=
    D.continuous_galerkin.sub (D.project.continuous.comp_continuousOn D.continuous_exact)
  have point (s : ℝ) (hs : s ∈ Ioo 0 t) :
      HasDerivAt (fun x ↦ p.flow (t-x) (d x)) (linear s + nonlinear s) s := by
    have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_le ht.2⟩
    have w := (clm_flow_right p t s).clm_apply (D.equation s hsT)
    convert w using 1
    have inverse : p.generator (D.stokesDiscrete (D.force s)) = D.project (D.force s) :=
      DFunLike.congr_fun D.stokes_discrete_eq (D.force s)
    simp only [linear, nonlinear, r, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
      map_sub, map_add, ← p.commute, inverse, ← D.stokes_eq s ⟨hs.1,hsT.2.le⟩]
    abel
  have integral_eq := integral_eq_sub_of_hasDerivAt_of_le ht.1.le
    (hc.continuousOn.clm_apply (dc.mono (Icc_subset_Icc_right ht.2))) point
    ((D.linear_integrable t ht).add (D.nonlinear_integrable t ht))
  rw [integral_add (D.linear_integrable t ht) (D.nonlinear_integrable t ht),
    Function.comp_apply, sub_self, p.zero, ContinuousLinearMap.id_apply,
    show d 0 = 0 by dsimp [d]; rw [D.initial, sub_self], map_zero, sub_zero] at integral_eq
  exact integral_eq.symm

set_option maxHeartbeats 800000 in
/-- Derives the weighted L² and gradient estimate from the mixed Stokes
approximation, the projected evolution equation and the force estimates.
The error constant precedes the spaces, trajectories and spatial mesh.
The result has the comparison shape used by the fully discrete theorem. -/
theorem spatial_evolution_error {T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C) :
    ∃ Csp ≥ 0, ∀ {H V : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
      [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      (u : ℝ → H) (U : ℝ → V) (j : V →ₗᵢ[ℝ] H) (g₁ : Seminorm ℝ H) (h : ℝ),
      0 ≤ h → SpatialEvolutionData u U j g₁ h T C →
      HillSuliSpatialError u (fun t ↦ j (U t)) g₁ h Csp T := by
  let A := 2*C + (4*C + 5)*C^2
  let k := 1 + 32*C*T^(1/8 : ℝ)
  let M := 2 * Real.exp (k^8*T) * A
  refine ⟨M+C+C*(M+C), by dsimp [M,A]; positivity, ?_⟩
  intro H V _ _ _ _ _ _ u U j g₁ h hh D
  let e := fun t ↦ u t - j (U t)
  let f := fun t s ↦ D.propagator.flow (t-s) (D.nonlinear s)
  let R := C * h^2 * C
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have bound (t : ℝ) (ht : t ∈ Ioc 0 T) :
      ‖e t‖ ≤ (A*h^2) * t ^ (-(1/2) : ℝ) + ‖∫ s in 0..t, f t s‖ := by
    let B := D.stokesDiscrete - D.project.comp D.stokes
    have forceVal (s : ℝ) (hs : s ∈ Ioc 0 T) : ‖B (D.force s)‖ ≤ R * s ^ (-(1/2) : ℝ) :=
      ((B.le_opNorm _).trans (mul_le_mul D.stokes_approx (D.force_bounds s hs).1
        (norm_nonneg _) (by positivity))).trans_eq (by dsimp [R]; ring)
    have forceDeriv (s : ℝ) (hs : s ∈ Ioc 0 T) : ‖B (D.forceDeriv s)‖ ≤ R * s ^ (-(3/2) : ℝ) :=
      ((B.le_opNorm _).trans (mul_le_mul D.stokes_approx (D.force_bounds s hs).2
        (norm_nonneg _) (by positivity))).trans_eq (by dsimp [R]; ring)
    have hb (s : ℝ) (hs : s ∈ Icc (t/2) t) : s ∈ Ioc 0 T :=
      ⟨(by linarith [ht.1, hs.1]), hs.2.trans ht.2⟩
    have integralBd := positive_power_norm D.propagator ht.1 hR hC
      (fun s hs ↦ B.hasFDerivAt.comp_hasDerivAt s (D.force_deriv s (hb s hs)))
      (B.continuous.comp_continuousOn ((D.force_deriv_cont _ ⟨by linarith only [ht.1], by linarith only [ht.2,ht.1]⟩).mono
        (Icc_subset_Icc_right ht.2)))
      (fun s hs ↦ forceVal s ⟨hs.1,hs.2.trans ht.2⟩)
      (fun s hs ↦ forceDeriv s (hb s hs)) (D.linear_integrable t ht)
    have massApprox : ‖u t - j (D.approx t)‖ ≤ C*h^2*t ^ (-(1/2) : ℝ) := by
      have a := D.approx_bound t ht
      exact (le_add_of_nonneg_right (mul_nonneg hh (apply_nonneg g₁ _))).trans a
    have projectMass : ‖D.project (u t - j (D.approx t))‖ ≤ ‖u t - j (D.approx t)‖ :=
      (D.project.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) D.project_contract)
    have eqProj : u t - j (D.project (u t)) =
        (u t - j (D.approx t)) - j (D.project (u t - j (D.approx t))) := by
      rw [map_sub, D.project_id, map_sub]; abel
    have spatialMass : ‖u t - j (D.project (u t))‖ ≤ 2*C*h^2*t ^ (-(1/2) : ℝ) := by
      rw [eqProj]
      have pm : ‖j (D.project (u t - j (D.approx t)))‖ ≤ C*h^2*t ^ (-(1/2) : ℝ) := by
        rw [j.norm_map]; exact projectMass.trans massApprox
      have tri := (norm_sub_le (u t - j (D.approx t)) (j (D.project (u t - j (D.approx t))))).trans
        (add_le_add massApprox pm)
      exact tri.trans_eq (by ring)
    have massDiff : ‖D.project (u t) - U t‖ ≤ (4*C+5)*R*t ^ (-(1/2) : ℝ) +
        ‖∫ s in 0..t, f t s‖ := by
      rw [norm_sub_rev, projected_mild u U j g₁ D t ht]
      exact (norm_add_le _ _).trans (add_le_add integralBd le_rfl)
    have decomp : e t = (u t - j (D.project (u t))) + j (D.project (u t) - U t) := by
      dsimp only [e]; rw [map_sub]; abel
    rw [decomp]
    have md : ‖j (D.project (u t) - U t)‖ ≤ (4*C+5)*R*t ^ (-(1/2) : ℝ) +
        ‖∫ s in 0..t, f t s‖ := by rw [j.norm_map]; exact massDiff
    have sum := (norm_add_le (u t - j (D.project (u t))) (j (D.project (u t) - U t))).trans
      (add_le_add spatialMass md)
    apply sum.trans_eq
    dsimp [R,A]
    ring
  have err := spatial_weighted_kernel_gronwall hT hC e f (A*h^2) (by dsimp [A]; positivity)
    (D.continuous_exact.sub (j.continuous.comp_continuousOn D.continuous_galerkin))
    bound D.nonlinear_bound
  intro t ht
  -- Reuse the explicit Gronwall constant for this velocity space.
  have herr : ‖e t‖ ≤ M*h^2*t ^ (-(1/2) : ℝ) := by
    exact (err t ht).trans_eq (by dsimp [M,k]; ring)
  let d := fun t ↦ u t - j (D.approx t)
  have eq : e t = d t + j (D.approx t - U t) := by
    dsimp only [e,d]; rw [map_sub]; abel
  have eq' : j (D.approx t - U t) = e t - d t := by rw [eq]; abel
  have inv := D.inverse_bound (D.approx t - U t)
  rw [← j.norm_map, eq'] at inv
  have energy : g₁ (e t) ≤ g₁ (d t) + g₁ (j (D.approx t - U t)) := by
    rw [eq]; exact map_add_le_add g₁ _ _
  have app := D.approx_bound t ht
  have mass : ‖d t‖ ≤ C*h^2*t ^ (-(1/2) : ℝ) :=
    (le_add_of_nonneg_right (mul_nonneg hh (apply_nonneg g₁ _))).trans app
  have I := inv.trans (mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans (add_le_add herr mass)) hC)
  have S := mul_le_mul_of_nonneg_left energy hh
  rw [eq'] at S
  change ‖d t‖ + h * g₁ (d t) ≤ _ at app
  change ‖e t‖ + h * g₁ (e t) ≤ _
  nlinarith only [herr, I, S, app, norm_nonneg (d t)]

end SpatialError
end CNSAV
