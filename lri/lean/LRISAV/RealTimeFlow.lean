import LRISAV.ContinuousMild
import LRISAV.SpatialConvection
import Mathlib.Analysis.Calculus.MeanValue

/-! The time-uniform linear Stokes comparison obtained directly on the
real time interval. Ritz approximation enters through the operator norm
of the difference of the two Stokes inverses. -/

namespace LRISAV.FiniteElement

open Filter MeasureTheory Set NormedSpace
open scoped ContinuousFunctionalCalculus Interval Topology

noncomputable section

variable {V H ι : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem scalar_graph_bound {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    ‖inverseHeatGraph s x‖ ≤ 1 / s := by
  rcases hx.eq_or_lt with hz | hp
  · simpa [← hz, inverseHeatGraph] using (by positivity : 0 ≤ 1 / s)
  rw [(inverse_heat_values hs hp).2.1, Real.norm_of_nonneg (by positivity)]
  have h := spectral_decay (div_pos hs hp) (θ := 1) zero_le_one le_rfl
  rw [Real.rpow_one, ← neg_div] at h
  apply (le_div_iff₀ hs).mpr
  calc
    _ = s / x * Real.exp (-s / x) := by ring
    _ ≤ _ := h

private theorem scalar_filter_difference {s t x : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (hx : 0 ≤ x) : ‖inverseHeat t x - inverseHeat s x‖ ≤ (t-s)/s := by
  rcases hx.eq_or_lt with hz | hp
  · simpa [← hz, inverseHeat] using (div_nonneg (sub_nonneg.mpr hst) hs.le)
  let f := fun r : ℝ => Real.exp (-r / x)
  let d := fun r : ℝ => -(x⁻¹ * f r)
  have hd (r) : HasDerivAt f (d r) r := by
    convert (Real.hasDerivAt_exp (-r / x)).comp r (((hasDerivAt_id r).neg).div_const x) using 1
    simp [f, d, div_eq_mul_inv, mul_comm]
  have bound (r : ℝ) (hr : r ∈ Ico s t) : ‖d r‖ ≤ 1 / s := by
    have hrp := hs.trans_le hr.1
    rw [show d r = -inverseHeatGraph r x by rw [(inverse_heat_values hrp hp).2.1], norm_neg]
    exact (scalar_graph_bound hrp hp.le).trans (one_div_le_one_div_of_le hs hr.1)
  have hb := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun r (_ : r ∈ Icc s t) => (hd r).hasDerivWithinAt) bound t ⟨hst, le_rfl⟩
  rw [(inverse_heat_values (hs.trans_le hst) hp).1, (inverse_heat_values hs hp).1]
  simpa [f, div_eq_mul_inv, mul_comm] using hb

private theorem cfc_norm_difference (b : HilbertBasis ι ℝ H) (K : H →L[ℝ] H)
    (hK : K.IsPositive) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    ‖realOperatorCfc b (inverseHeat t) K - realOperatorCfc b (inverseHeat s) K‖ ≤ (t-s)/s := by
  rw [← complexifyOperator_norm b]
  change ‖complexifyOperatorHom b (_ - _)‖ ≤ _
  rw [map_sub]
  change ‖complexifyOperator b (realOperatorCfc b (inverseHeat t) K) -
    complexifyOperator b (realOperatorCfc b (inverseHeat s) K)‖ ≤ _
  rw [complexify_realOperatorCfc, complexify_realOperatorCfc, ← cfc_sub _ _ _
    (inverse_heat_continuous (hs.trans_le hst)).1.continuousOn
    (inverse_heat_continuous hs).1.continuousOn]
  apply norm_cfc_le (div_nonneg (sub_nonneg.mpr hst) hs.le)
  intro x hx
  exact scalar_filter_difference hs hst
    (spectrum_nonneg_of_nonneg ((ContinuousLinearMap.nonneg_iff_isPositive _).mpr
      (complexifyOperator_positive b hK)) hx)

private theorem cfc_graph_bound (b : HilbertBasis ι ℝ H) (K : H →L[ℝ] H)
    (hK : K.IsPositive) {s : ℝ} (hs : 0 < s) :
    ‖realOperatorCfc b (inverseHeatGraph s) K‖ ≤ 1 / s := by
  rw [← complexifyOperator_norm b, complexify_realOperatorCfc]
  apply norm_cfc_le (by positivity)
  intro x hx
  exact scalar_graph_bound hs
    (spectrum_nonneg_of_nonneg ((ContinuousLinearMap.nonneg_iff_isPositive _).mpr
      (complexifyOperator_positive b hK)) hx)

private theorem inverse_commutes_heat (b : HilbertBasis ι ℝ H) (K : H →L[ℝ] H)
    (hK : K.IsPositive) (f : ℝ → ℝ) :
    Commute K (realOperatorCfc b f K) := by
  apply (complexifyOperator_isometry b).injective
  change complexifyOperatorHom b (_ * _) = complexifyOperatorHom b (_ * _)
  simp only [map_mul]
  change complexifyOperator b K * complexifyOperator b (realOperatorCfc b f K) =
    complexifyOperator b (realOperatorCfc b f K) * complexifyOperator b K
  rw [complexify_realOperatorCfc]
  let Kc := complexifyOperator b K
  have hId : cfc id Kc = Kc := cfc_id ℝ Kc (complexifyOperator_positive b hK).isSelfAdjoint
  simpa only [hId] using (cfc_commute_cfc id f Kc).eq

private theorem heat_inverse_hasDerivAt (b : HilbertBasis ι ℝ H) (K : H →L[ℝ] H)
    (hK : K.IsPositive) (E : ℝ → H →L[ℝ] H)
    (hE : ∀ s > 0, E s = realOperatorCfc b (inverseHeat s) K)
    (hzero : E 0 * K = K) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun r => E r * K) (-E s) s := by
  have hc := real_inverse_heat_continuousOn b K hK E hE
  have hprim := real_inverse_heat_integral b K hK E hE hzero hs.le
  have hd := intervalIntegral.integral_hasDerivAt_right hprim.1
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hc s hs)
    ((hc s hs).continuousAt (Ioi_mem_nhds hs))
  apply (hd.const_sub K).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hs] with r hr
  rw [(real_inverse_heat_integral b K hK E hE hzero hr.le).2, sub_sub_cancel]

variable (J : V →L[ℝ] H) (S : Submodule ℝ V) [FiniteDimensional ℝ S]
  (hJ : Function.Injective J)

omit [CompleteSpace V] [CompleteSpace H] in
private theorem reverse_ambient_heat_hasDerivAt (t s : ℝ) :
    HasDerivAt (fun r => ambientGalerkinFlow J S hJ (t-r))
      (ambientGalerkinGraph J S hJ (t-s)) s := by
  letI : NormedRing (massSpace J S →L[ℝ] massSpace J S) := ContinuousLinearMap.toNormedRing
  let A := massStokes J S hJ
  let P := (massSpace J S).orthogonalProjection
  let incl := (massSpace J S).subtypeL
  have h := (hasDerivAt_exp_smul_const' A (s-t)).scomp s ((hasDerivAt_id s).sub_const t)
  have hc : HasDerivAt (fun r => incl.comp ((exp ℝ ((r-t) • A)).comp P))
      (incl.comp ((A * exp ℝ ((s-t) • A)).comp P)) s := by
    simpa only [id_eq, one_smul, ContinuousLinearMap.zero_comp,
      ContinuousLinearMap.comp_zero, zero_add, add_zero] using
      (hasDerivAt_const s incl).clm_comp (h.clm_comp (hasDerivAt_const s P))
  convert hc using 1
  · simp [ambientGalerkinFlow, A, P, incl, neg_sub]
  · ext v
    simp [ambientGalerkinGraph, A, P, incl, neg_sub]

set_option maxHeartbeats 6000000 in
/-- The projected and continuous Stokes trajectories with common
graph-domain initial data differ by at most five times the Ritz inverse
error times the norm of the initial Stokes load. The second conclusion
bounds the integrated Stokes difference on every mass-space vector in
operator norm. The factors are independent of the discretization and of
the positive observation time. -/
theorem real_time_stokes_comparison (b : HilbertBasis ι ℝ H) (E : ℝ → H →L[ℝ] H)
    (hE₀ : E 0 = 1)
    (hEE : ∀ s > 0, E s = realOperatorCfc b (inverseHeat s) (continuousInverse J))
    {t : ℝ} (ht₀ : 0 ≤ t) :
    ‖(ambientGalerkinFlow J S hJ t - E t) * continuousInverse J‖ ≤
      5 * ‖discreteInverse J S - continuousInverse J‖ ∧
    ‖(discreteInverse J S - ambientGalerkinFlow J S hJ t * discreteInverse J S) -
      (continuousInverse J - E t * continuousInverse J)‖ ≤
      7 * ‖discreteInverse J S - continuousInverse J‖ := by
  let Kh := discreteInverse J S
  let K := continuousInverse J
  let Eh := ambientGalerkinFlow J S hJ
  let Gh := ambientGalerkinGraph J S hJ
  let P := (massSpace J S).starProjection
  let C := ‖Kh-K‖
  let B := P * K - Kh
  have hC : 0 ≤ C := norm_nonneg _
  have hP : ‖P‖ ≤ 1 := (massSpace J S).starProjection_norm_le
  have hPK : P * Kh = Kh := mass_projection_discrete_inverse J S
  have hEh₀ : Eh 0 = P := ambient_galerkin_flow_zero J S hJ
  obtain ⟨hK, hKh⟩ := variational_inverses_positive J S
  have hEK₀ : E 0 * K = K := by simp [hE₀]
  have hB : ‖B‖ ≤ C := by
    have hb : B = P * (K-Kh) := by dsimp [B]; rw [mul_sub,hPK]
    rw [hb]
    calc
      _ ≤ ‖P‖ * ‖K-Kh‖ := norm_mul_le _ _
      _ ≤ ‖K-Kh‖ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hP (norm_nonneg _)
      _ = C := norm_sub_rev _ _

  have hDiff : ‖P*K-K‖ ≤ C := by
    apply ContinuousLinearMap.opNorm_le_bound _ hC
    intro f
    have hmem : Kh f ∈ massSpace J S := by
      change Kh f ∈ massSpace J S
      exact ⟨S.orthogonalProjection (J.adjoint f),rfl⟩
    change ‖P (K f) - K f‖ ≤ C * ‖f‖
    rw [norm_sub_rev]
    have app := (Kh-K).le_opNorm f
    rw [ContinuousLinearMap.sub_apply, norm_sub_rev] at app
    exact (projection_error_le (massSpace J S) (K f) hmem).trans app
  have hEh (s) (hs : 0 ≤ s) : ‖Eh s‖ ≤ 1 := ambient_galerkin_flow_contraction J S hJ b hs
  have hLinear : ‖(Eh t-E t)*K‖ ≤ 5*C := by
    rcases ht₀.eq_or_lt with hz | ht
    · subst t
      rw [hEh₀,hE₀,sub_mul,one_mul]
      linarith only [hDiff,hC]
    let m := t/2
    have hm : 0 < m := by dsimp [m]; positivity
    have hmt : m ≤ t := by dsimp [m]; linarith
    have hEcontract (s) (hs : 0 < s) : ‖E s‖ ≤ 1 := by
      rw [hEE s hs]; exact real_inverse_heat_contractive b K hK hs
    have hEcont := real_inverse_heat_continuousOn b K hK E hEE
    have hEKcont : ContinuousOn (fun s => E s * K) (Icc 0 t) := by
      have hp := intervalIntegral.continuousOn_primitive_interval'
        (real_inverse_heat_integral b K hK E hEE hEK₀ ht.le).1
        (left_mem_uIcc : (0:ℝ) ∈ uIcc 0 t)
      rw [uIcc_of_le ht.le] at hp
      refine (show ContinuousOn (fun s => K - ∫ r in (0:ℝ)..s, E r) (Icc 0 t) from
        continuousOn_const.sub hp).congr ?_
      intro s hs
      change E s * K = K - ∫ r in (0:ℝ)..s, E r
      rw [(real_inverse_heat_integral b K hK E hEE hEK₀ hs.1).2, sub_sub_cancel]
    have hGh (r) (hr : 0 < r) : ‖Gh r‖ ≤ 1 / r := by
      change ‖ambientGalerkinGraph J S hJ r‖ ≤ 1/r
      rw [ambient_galerkin_graph_eq_cfc J S hJ b hr]
      exact cfc_graph_bound b Kh hKh hr
    have hGhKh (r) (hr : 0 < r) : Gh r * Kh = Eh r := by
      change ambientGalerkinGraph J S hJ r * Kh = ambientGalerkinFlow J S hJ r
      rw [ambient_galerkin_graph_eq_cfc J S hJ b hr, ambient_galerkin_flow_eq_cfc J S hJ b hr]
      rw [← (inverse_commutes_heat b Kh hKh (inverseHeatGraph r)).eq]
      exact real_inverse_stokes_filter_reconstruction b hr hKh
    have hGhP (r) : Gh r * P = Gh r := by
      ext f
      let Pₘ := (massSpace J S).orthogonalProjection
      have hp : Pₘ (P f) = Pₘ f := (massSpace J S).orthogonalProjection_mem_subspace_eq_self (Pₘ f)
      simp only [ContinuousLinearMap.mul_apply, Gh, ambientGalerkinGraph,
        ContinuousLinearMap.comp_apply, show (massSpace J S).orthogonalProjection = Pₘ from rfl, hp]
    have hGc : Continuous (fun s : ℝ => Gh (t-s)) := by
      have hEq (r : ℝ) : Gh r = Gh 0 * Eh r := by
        letI : NormedRing (massSpace J S →L[ℝ] massSpace J S) := ContinuousLinearMap.toNormedRing
        let I := (massSpace J S).subtypeL
        let Pₘ := (massSpace J S).orthogonalProjection
        let A := massStokes J S hJ
        let F := exp ℝ ((-r) • A)
        ext f
        change I (A (F (Pₘ f))) = I (A (exp ℝ ((-(0:ℝ)) • A) (Pₘ (I (F (Pₘ f))))))
        rw [show Pₘ (I (F (Pₘ f))) = F (Pₘ f) from
          (massSpace J S).orthogonalProjection_mem_subspace_eq_self (F (Pₘ f))]
        rw [neg_zero, zero_smul, NormedSpace.exp_zero, ContinuousLinearMap.one_apply]
      have hrev : Continuous (fun s : ℝ => Eh (t-s)) :=
        (ambient_galerkin_flow_continuous J S hJ).comp (continuous_const.sub continuous_id)
      exact (continuous_const.mul hrev).congr (fun s => (hEq (t-s)).symm)
    let Q := fun s : ℝ => Gh (t-s) * B * E s
    have hQcont : ContinuousOn Q (Ioi 0) := hGc.continuousOn.mul continuousOn_const |>.mul hEcont
    have hQint : IntervalIntegrable Q volume 0 t := by
      have hGnorm : IntervalIntegrable (fun s => ‖Gh (t-s)‖) volume 0 t :=
        hGc.norm.continuousOn.intervalIntegrable_of_Icc ht.le
      rw [intervalIntegrable_iff,uIoc_of_le ht.le] at hGnorm ⊢
      refine (hGnorm.const_mul ‖B‖).mono' ?_ ?_
      · have hc : ContinuousOn Q (Ioc 0 t) :=
          hQcont.mono (fun _ hr => hr.1)
        exact hc.aestronglyMeasurable measurableSet_Ioc
      · exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs =>
          (norm_mul_le _ _).trans ((mul_le_mul (norm_mul_le _ _) (hEcontract s hs.1)
            (norm_nonneg _) (by positivity)).trans_eq (by ring))
    let F := fun s : ℝ => Eh (t-s) * (E s * K)
    have hFc : ContinuousOn F (Icc 0 t) :=
      (((ambient_galerkin_flow_continuous J S hJ).comp (continuous_const.sub continuous_id)).continuousOn.mul hEKcont)
    have hFd (s) (hs : s ∈ Ioo 0 t) : HasDerivAt F (Q s) s := by
      have hcomm : K * E s = E s * K := by
        rw [hEE s hs.1]
        exact (inverse_commutes_heat b K hK (inverseHeat s)).eq
      have hvalue : Gh (t-s) * (E s * K) + Eh (t-s) * (-E s) = Q s := by
        calc
          _ = (Gh (t-s)*K-Gh (t-s)*Kh)*E s := by
            rw [← hcomm, ← hGhKh _ (sub_pos.mpr hs.2)]
            noncomm_ring
          _ = _ := by
            dsimp only [Q,B]
            rw [mul_sub, ← mul_assoc (Gh (t-s)) P K, hGhP]
      exact hvalue ▸ (reverse_ambient_heat_hasDerivAt J S hJ t s).mul
        (heat_inverse_hasDerivAt b K hK E hEE hEK₀ hs.1)
    have hEq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le hFc hFd hQint
    have hf0 : F 0 = Eh t * K := by simp [F,hEK₀]
    have hft : F t = P * (E t * K) := by simp [F,hEh₀]
    rw [hf0,hft] at hEq
    let Q₂ := fun s : ℝ => Gh (t-s) * B * (E s - E t)
    have hQ₂int : IntervalIntegrable Q₂ volume m t := by
      have he : ContinuousOn E (Icc m t) :=
        hEcont.mono (fun _ hs => hm.trans_le hs.1)
      have h : ContinuousOn Q₂ (Icc m t) :=
        (hGc.continuousOn.mul continuousOn_const).mul (he.sub continuousOn_const)
      exact h.intervalIntegrable_of_Icc hmt
    have hQ₁int := hQint.mono_set (show uIcc 0 m ⊆ uIcc 0 t by
      rw [uIcc_of_le hm.le,uIcc_of_le ht.le]; exact Icc_subset_Icc_right hmt)
    have hconstInt : IntervalIntegrable (fun s => Gh (t-s)*B*E t) volume m t := by
      exact ((hGc.mul continuous_const).mul continuous_const).intervalIntegrable _ _
    have hsplit : (∫ s in (0:ℝ)..t, Q s) = (∫ s in (0:ℝ)..m, Q s) +
        (∫ s in m..t, Q₂ s) + ((P-Eh (t-m))*B*E t) := by
      have hD (s : ℝ) (_ : s ∈ Ioo m t) :
          HasDerivAt (fun r => Eh (t-r)*B*E t) (Gh (t-s)*B*E t) s := by
        simpa only [mul_zero,add_zero] using
          (((reverse_ambient_heat_hasDerivAt J S hJ t s).mul (hasDerivAt_const s B)).mul
            (hasDerivAt_const s (E t)))
      have hc : Continuous (fun r : ℝ => Eh (t-r)*B*E t) :=
        (((ambient_galerkin_flow_continuous J S hJ).comp
          (continuous_const.sub continuous_id)).mul continuous_const).mul continuous_const
      have hh : (∫ s in m..t, Gh (t-s)*B*E t) =
          Eh (t-t)*B*E t-Eh (t-m)*B*E t :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hmt hc.continuousOn hD hconstInt
      have hqi : (∫ s in m..t, Q s) = ∫ s in m..t, Q₂ s + Gh (t-s)*B*E t := by
        apply intervalIntegral.integral_congr
        intro s _
        simp [Q,Q₂,mul_sub,sub_add_cancel]
      have hi : IntervalIntegrable Q volume m t := hQint.mono_set (by
        rw [uIcc_of_le hmt, uIcc_of_le ht.le]
        exact Icc_subset_Icc_left hm.le)
      rw [← intervalIntegral.integral_add_adjacent_intervals hQ₁int hi, hqi,
        intervalIntegral.integral_add hQ₂int hconstInt, hh, sub_self, hEh₀]
      noncomm_ring
    have hi₁ : ‖∫ s in (0:ℝ)..m, Q s‖ ≤ C := by
      have hn (s) (hs : s ∈ Ioc 0 m) : ‖Q s‖ ≤ C / m := by
        have lag : m ≤ t-s := by dsimp [m] at *; linarith [hs.2]
        have hk := (hGh _ (hm.trans_le lag)).trans (one_div_le_one_div_of_le hm lag)
        have ap := (norm_mul_le (Gh (t-s)*B) (E s)).trans
          (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul hk hB (norm_nonneg _) (by positivity)))
            (hEcontract s hs.1) (norm_nonneg _) (by positivity))
        simpa [Q,div_eq_mul_inv,mul_comm] using ap
      have hn' := intervalIntegral.norm_integral_le_of_norm_le_const (C := C / m)
        (a := 0) (b := m) (f := Q) (fun s hs => hn s (by rwa [uIoc_of_le hm.le] at hs))
      rwa [sub_zero,abs_of_nonneg hm.le,div_mul_cancel₀ _ hm.ne'] at hn'
    have hi₂ : ‖∫ s in m..t, Q₂ s‖ ≤ C := by
      have hn (s) (hs : s ∈ Ioc m t) : ‖Q₂ s‖ ≤ C / m := by
        rcases hs.2.eq_or_lt with he | he
        · subst s; simpa [Q₂] using (by positivity : 0 ≤ C/m)
        have lag := sub_pos.mpr he
        have hc := cfc_norm_difference b K hK (hm.trans hs.1) hs.2
        rw [← hEE _ (hm.trans hs.1), ← hEE _ ht,norm_sub_rev] at hc
        have hp := (one_div_le_one_div_of_le hm hs.1.le)
        have hd : (t-s)/s ≤ (t-s)/m := by
          simpa [div_eq_mul_inv,mul_comm] using mul_le_mul_of_nonneg_right hp lag.le
        refine (norm_mul_le _ _).trans ((mul_le_mul ((norm_mul_le _ _).trans
          (mul_le_mul (hGh _ lag) hB (norm_nonneg _) (by positivity))) (hc.trans hd)
          (norm_nonneg _) (by positivity)).trans_eq ?_)
        field_simp [lag.ne', hm.ne']
      have hn' := intervalIntegral.norm_integral_le_of_norm_le_const (C := C / m)
        (a := m) (b := t) (f := Q₂) (fun s hs => hn s (by rwa [uIoc_of_le hmt] at hs))
      rw [show t-m = m by dsimp [m]; ring,abs_of_nonneg hm.le,div_mul_cancel₀ _ hm.ne'] at hn'
      exact hn'
    have hbdy : ‖(P-Eh (t-m))*B*E t‖ ≤ 2*C := by
      have hPE : ‖P-Eh (t-m)‖ ≤ 2 := (norm_sub_le _ _).trans
        ((add_le_add hP (hEh _ (sub_nonneg.mpr hmt))).trans_eq (by norm_num))
      exact (norm_mul_le _ _).trans ((mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul hPE hB (norm_nonneg _) (by norm_num))) (hEcontract t ht)
        (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have hD : ‖(P*K-K)*E t‖ ≤ C := (norm_mul_le _ _).trans
      ((mul_le_mul hDiff (hEcontract t ht) (norm_nonneg _) hC).trans_eq (mul_one _))
    have hId : (Eh t-E t)*K = (P*K-K)*E t - ∫ s in (0:ℝ)..t, Q s := by
      rw [hEq,sub_mul,sub_mul, mul_assoc, (show K*E t = E t*K by
        rw [hEE t ht]; exact (inverse_commutes_heat b K hK _).eq)]
      abel
    rw [hId,hsplit]
    have hsum := norm_add_le (∫ s in (0:ℝ)..m, Q s) (∫ s in m..t, Q₂ s)
    have hsum' := norm_add_le ((∫ s in (0:ℝ)..m, Q s)+(∫ s in m..t, Q₂ s))
      ((P-Eh (t-m))*B*E t)
    linarith only [norm_sub_le ((P*K-K)*E t)
      ((∫ s in (0:ℝ)..m, Q s)+(∫ s in m..t, Q₂ s)+((P-Eh (t-m))*B*E t)),
      hD,hsum,hsum',hi₁,hi₂,hbdy]
  refine ⟨hLinear, ?_⟩
  change ‖(Kh-Eh t*Kh)-(K-E t*K)‖ ≤ 7*C
  have heq : (Kh-Eh t*Kh)-(K-E t*K) = (Kh-K)-Eh t*(Kh-K)-(Eh t-E t)*K := by
    simp only [mul_sub,sub_mul]
    abel
  have hex : ‖Eh t*(Kh-K)‖ ≤ C :=
    (norm_mul_le _ _).trans (by simpa [C] using mul_le_mul_of_nonneg_right (hEh t ht₀) hC)
  rw [heq]
  linarith only [norm_sub_le ((Kh-K)-Eh t*(Kh-K)) ((Eh t-E t)*K),
    norm_sub_le (Kh-K) (Eh t*(Kh-K)), hex, hLinear]

end

end LRISAV.FiniteElement
