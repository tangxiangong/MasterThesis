import LRISAV.IntegratedFilter
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Variation of constants for the continuous Stokes equation. The generator
acts only on its domain, expressed as the range of the bounded inverse. -/

namespace LRISAV

open MeasureTheory Set Filter
open scoped Interval Topology

private theorem derivative_of_moving_operator {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (A : ℝ → H →L[ℝ] H) (u : ℝ → H) {s : ℝ} {du dA : H}
    (hc : ContinuousAt A s) (hu : HasDerivAt u du s)
    (ha : HasDerivAt (fun r => A r (u s)) dA s) :
    HasDerivAt (fun r => A r (u r)) (A s du + dA) s := by
  rw [hasDerivAt_iff_tendsto_slope] at hu ha ⊢
  have hApply : Continuous fun p : (H →L[ℝ] H) × H => p.1 p.2 :=
    continuous_fst.clm_apply continuous_snd
  have hA : Tendsto A (𝓝[≠] s) (𝓝 (A s)) := hc.mono_left nhdsWithin_le_nhds
  have h1 := (hApply.tendsto (A s, du)).comp (hA.prodMk_nhds hu)
  apply (h1.add ha).congr'
  exact Eventually.of_forall (fun r => by
    change A r (slope u s r) + slope (fun x => A x (u s)) s r =
      slope (fun x => A x (u x)) s r
    simp only [slope, vsub_eq_sub, map_smul, map_sub]
    rw [← smul_add]
    congr 1
    abel)

section InverseHeat

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- At positive time the heat flow differentiated on a vector in the
range of the bounded inverse has derivative given by minus the flow
applied to the corresponding Stokes load. -/
theorem real_inverse_heat_derivative_on_range (b : HilbertBasis ι ℝ H)
    (K : H →L[ℝ] H) (hK : K.IsPositive) (E : ℝ → H →L[ℝ] H)
    (hE : ∀ t > 0, E t = realOperatorCfc b (inverseHeat t) K) (hzero : E 0 * K = K)
    (a : H) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r => E r (K a)) (-(E t a)) t := by
  have hc := real_inverse_heat_continuousOn b K hK E hE
  have hprim := real_inverse_heat_integral b K hK E hE hzero ht.le
  have hd := intervalIntegral.integral_hasDerivAt_right hprim.1
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hc t ht)
    ((hc t ht).continuousAt (Ioi_mem_nhds ht))
  have h : HasDerivAt (fun r => E r * K) (-E t) t := by
    apply (hd.const_sub K).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds ht] with r hr
    rw [(real_inverse_heat_integral b K hK E hE hzero hr.le).2, sub_sub_cancel]
  have hEval := (ContinuousLinearMap.apply ℝ H a).hasFDerivAt.comp_hasDerivAt t h
  simpa [ContinuousLinearMap.mul_apply] using hEval

/-- The continuous Stokes mild formula follows from the differential
equation, reconstruction of the velocity by the inverse Stokes operator,
and time integrability of the force. Differentiation uses the heat flow
at positive time on a fixed domain vector. At the terminal endpoint
the integrated-filter bound gives the needed strong continuity. -/
theorem real_inverse_heat_mild (b : HilbertBasis ι ℝ H)
    (K : H →L[ℝ] H) (hK : K.IsPositive)
    (E : ℝ → H →L[ℝ] H) (hE : ∀ t > 0, E t = realOperatorCfc b (inverseHeat t) K)
    (hzero : E 0 = 1) (u Au f : ℝ → H) {T : ℝ}
    (hdom : ∀ s ∈ Icc 0 T, K (Au s) = u s)
    (hODE : ∀ s ∈ Icc 0 T, HasDerivWithinAt u (-Au s - f s) (Icc 0 T) s)
    (hf : IntervalIntegrable f volume 0 T) :
    ∀ t ∈ Icc 0 T, u t = E t (u 0) - ∫ s in (0 : ℝ)..t, E (t-s) (f s) := by
  intro t ht
  let A := fun r : ℝ => E (t-r)
  let F := fun r : ℝ => A r (u r)
  have h0K : E 0 * K = K := by rw [hzero, one_mul]
  have hEC := real_inverse_heat_continuousOn b K hK E hE
  have huC : ContinuousOn u (Icc 0 t) := fun r hr =>
    ((hODE r ⟨hr.1, hr.2.trans ht.2⟩).mono (Icc_subset_Icc_right ht.2)).continuousWithinAt
  have hAc (s : ℝ) (hs : s < t) : ContinuousAt A s :=
    ((hEC (t-s) (sub_pos.mpr hs)).continuousAt (Ioi_mem_nhds (sub_pos.mpr hs))).comp
      (continuous_const.sub continuous_id).continuousAt
  have hFt : F t = u t := by simp [F, A, hzero]
  have hF0 : F 0 = E t (u 0) := by simp [F, A]
  have hcont : ContinuousOn F (Icc 0 t) := by
    intro s hs
    rcases hs.2.eq_or_lt with hst | hst
    · subst s
      rw [ContinuousWithinAt, hFt, ← tendsto_sub_nhds_zero_iff]
      have huT : Tendsto (fun r => ‖u r - u t‖) (𝓝[Icc 0 t] t) (𝓝 0) := by
        have hc : ContinuousWithinAt (fun _ : ℝ => u t) (Icc 0 t) t := continuousWithinAt_const
        simpa only [ContinuousWithinAt, sub_self, norm_zero] using ((huC t ⟨ht.1, le_rfl⟩).sub hc).norm
      have htT : Tendsto (fun r : ℝ => (t-r) * ‖Au t‖) (𝓝[Icc 0 t] t) (𝓝 0) := by
        have hc : Continuous (fun r : ℝ => (t-r) * ‖Au t‖) :=
          (continuous_const.sub continuous_id).mul continuous_const
        simpa only [ContinuousWithinAt, sub_self, zero_mul] using
          hc.continuousWithinAt (s := Icc 0 t) (x := t)
      apply squeeze_zero_norm' _ (by simpa only [zero_add] using huT.add htT)
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hr₀ := sub_nonneg.mpr hr.2
      have hA : ‖A r‖ ≤ 1 := by
        rcases hr₀.eq_or_lt with hz | hp
        · dsimp [A]
          rw [← hz, hzero]
          exact ContinuousLinearMap.norm_id_le
        · dsimp [A]; rw [hE _ hp]; exact real_inverse_heat_contractive b K hK hp
      have htemp : ‖A r (u t) - u t‖ ≤ (t-r) * ‖Au t‖ := by
        rw [← hdom t ht, norm_sub_rev]
        change ‖(K - E (t-r) * K) (Au t)‖ ≤ _
        exact ((K - E (t-r)*K).le_opNorm (Au t)).trans (mul_le_mul_of_nonneg_right
          (real_inverse_heat_primitive_norm b K hK E hE h0K hr₀) (norm_nonneg _))
      calc
        ‖F r - u t‖ ≤ ‖A r (u r) - A r (u t)‖ + ‖A r (u t) - u t‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ ‖u r - u t‖ + (t-r)*‖Au t‖ := by
          apply add_le_add _ htemp
          rw [← (A r).map_sub]
          have hsmall := mul_le_mul_of_nonneg_right hA (norm_nonneg (u r - u t))
          exact ((A r).le_opNorm _).trans (by simpa only [one_mul] using hsmall)
    · exact (hAc s hst).continuousWithinAt.clm_apply (huC s hs)
  have hderiv (s : ℝ) (hs : s ∈ Ioo 0 t) : HasDerivAt F (-(A s (f s))) s := by
    have hsI : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
    have huh := (hODE s hsI).hasDerivAt (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
    have hk := real_inverse_heat_derivative_on_range b K hK E hE h0K (Au s) (sub_pos.mpr hs.2)
    have htime : HasDerivAt (fun r : ℝ => t-r) (-1) s := by
      simpa using (hasDerivAt_const s t).sub (hasDerivAt_id s)
    have hA : HasDerivAt (fun r => A r (u s)) (A s (Au s)) s := by
      rw [← hdom s hsI]
      simpa [A] using hk.scomp s htime
    convert derivative_of_moving_operator A u (hAc s hs.2) huh hA using 1
    simp only [map_sub, map_neg]
    abel
  have hft : IntervalIntegrable f volume 0 t := by
    apply hf.mono_set
    rw [uIcc_of_le ht.1, uIcc_of_le (ht.1.trans ht.2)]
    exact Icc_subset_Icc_right ht.2
  have hint := real_inverse_heat_convolution_integrable b K hK E hE f ht.1 hft
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hcont hderiv hint.neg
  rw [intervalIntegral.integral_neg, hFt, hF0] at heq
  change - (∫ s in (0 : ℝ)..t, E (t-s) (f s)) = u t - E t (u 0) at heq
  calc
    u t = E t (u 0) + (u t - E t (u 0)) := by abel
    _ = _ := by rw [← heq]; abel

end InverseHeat
end LRISAV
