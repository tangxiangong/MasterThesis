import LRISAV.Galerkin
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.Compact
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Passage of uniform Galerkin estimates to a strong solution.
The identification of the pointwise weak limits with the given
strong solution is kept as an explicit convergence premise. -/

namespace LRISAV

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Convergence against every vector of a real inner product space. -/
def WeaklyTends {ι : Type*} (x : ι → H) (l : Filter ι) (y : H) : Prop :=
  ∀ v : H, Tendsto (fun i => ⟪x i, v⟫) l (𝓝 ⟪y, v⟫)

/-- A common norm bound passes to a weak limit by testing with the limit. -/
theorem WeaklyTends.norm_le {ι : Type*} {l : Filter ι} [NeBot l]
    {x : ι → H} {y : H} (hx : WeaklyTends x l y) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ᶠ i in l, ‖x i‖ ≤ M) : ‖y‖ ≤ M := by
  have hs : ‖y‖ ^ 2 ≤ M * ‖y‖ := by
    rw [← real_inner_self_eq_norm_sq]
    exact le_of_tendsto (hx y) (hb.mono fun i hi =>
      (real_inner_le_norm (x i) y).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _)))
  rcases (norm_nonneg y).eq_or_lt with hzero | hpos
  · rwa [← hzero]
  · exact le_of_mul_le_mul_right (by simpa [pow_two] using hs) hpos

/-- A bounded linear map between Hilbert spaces preserves weak
convergence. The adjoint sends each target-space test vector to
the corresponding source-space test vector. -/
theorem WeaklyTends.map [CompleteSpace H]
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    {ι : Type*} {l : Filter ι} {x : ι → H} {y : H} (hx : WeaklyTends x l y)
    (L : H →L[ℝ] G) : WeaklyTends (L ∘ x) l (L y) := by
  intro v
  simpa only [Function.comp_apply, L.adjoint_inner_right] using hx (L.adjoint v)

/-- Weak limits are unique on a nontrivial filter, because the inner
product against every fixed vector distinguishes the limit. -/
theorem WeaklyTends.unique {ι : Type*} {l : Filter ι} [NeBot l] {x : ι → H} {a b : H}
    (ha : WeaklyTends x l a) (hb : WeaklyTends x l b) : a = b :=
  ext_inner_right ℝ (fun v => tendsto_nhds_unique (ha v) (hb v))

/-- A bounded family in a real Hilbert space has a weak limit along
any fixed ultrafilter. The proof uses weak-star compactness of the
closed dual ball and the Riesz representation theorem. -/
theorem weak_limit_of_bounded [CompleteSpace H] {ι : Type*} (l : Ultrafilter ι)
    (x : ι → H) {M : ℝ} (hx : ∀ i, ‖x i‖ ≤ M) :
    ∃ z, WeaklyTends x (l : Filter ι) z ∧ ‖z‖ ≤ M := by
  let J := InnerProductSpace.toDual ℝ H
  let v := fun i => StrongDual.toWeakDual (J (x i))
  let C : Set (WeakDual ℝ H) := WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 M
  have hc : IsCompact C := WeakDual.isCompact_closedBall ℝ (0 : StrongDual ℝ H) M
  have hv : C ∈ l.map v := by
    change v ⁻¹' C ∈ (l : Filter ι)
    refine Filter.Eventually.of_forall (fun i => ?_)
    change J (x i) ∈ Metric.closedBall 0 M
    rw [Metric.mem_closedBall, dist_zero_right, J.norm_map]
    exact hx i
  obtain ⟨g, hg, hlim⟩ := hc.ultrafilter_le_nhds' (l.map v) hv
  let z := J.symm (WeakDual.toStrongDual g)
  have hJz : J z = WeakDual.toStrongDual g := J.apply_symm_apply _
  refine ⟨z, fun w => ?_, ?_⟩
  · have h := (tendsto_iff_forall_eval_tendsto_topDualPairing.mp
      (show Tendsto v (l : Filter ι) (𝓝 g) from hlim)) w
    change Tendsto (fun i => J (x i) w) (l : Filter ι)
      (𝓝 ((WeakDual.toStrongDual g) w)) at h
    rw [← hJz] at h
    simpa only [J, InnerProductSpace.toDual_apply] using h
  · change WeakDual.toStrongDual g ∈ Metric.closedBall 0 M at hg
    rw [Metric.mem_closedBall, dist_zero_right, ← hJz, J.norm_map] at hg
    exact hg

/-- The continuous inverse Stokes map identifies the weak limit of a
bounded family of approximating Stokes images. Its injectivity gives
uniqueness after the reconstructed velocities have converged weakly. -/
theorem weak_galerkin_stokes_image [CompleteSpace H] {ι : Type*} (l : Ultrafilter ι)
    (K : H →L[ℝ] H) (hK : Function.Injective K) (A : ι → H) (u Au : H) {M : ℝ}
    (hbound : ∀ i, ‖A i‖ ≤ M) (hAu : K Au = u)
    (hweak : WeaklyTends (K ∘ A) (l : Filter ι) u) :
    WeaklyTends A (l : Filter ι) Au := by
  obtain ⟨z, hz, _⟩ := weak_limit_of_bounded l A hbound
  have hi : K z = K Au := (hz.map K |>.unique hweak).trans hAu.symm
  rw [← hK hi]
  exact hz

/-- Compact Stokes reconstruction strengthens identified weak velocity
convergence to strong mass convergence when the Stokes images are
bounded. The compactness assumption applies to the inverse operator. -/
theorem strong_galerkin_mass_limit {ι : Type*} (l : Ultrafilter ι)
    (K : H →L[ℝ] H) (hK : IsCompactOperator K.toLinearMap) (A : ι → H) (u : H)
    {M : ℝ} (hbound : ∀ i, ‖A i‖ ≤ M)
    (hweak : WeaklyTends (K ∘ A) (l : Filter ι) u) :
    Tendsto (K ∘ A) (l : Filter ι) (𝓝 u) := by
  let C := closure (K '' Metric.closedBall 0 M)
  have hc : IsCompact C := hK.isCompact_closure_image_closedBall M
  have hm : C ∈ l.map (K ∘ A) := by
    change (K ∘ A) ⁻¹' C ∈ (l : Filter ι)
    exact Eventually.of_forall (fun i => subset_closure ⟨A i, by
      simpa [Metric.mem_closedBall] using hbound i, rfl⟩)
  obtain ⟨z, _, hz⟩ := hc.ultrafilter_le_nhds' (l.map (K ∘ A)) hm
  have htendsto : Tendsto (K ∘ A) (l : Filter ι) (𝓝 z) := hz
  have hzw : WeaklyTends (K ∘ A) (l : Filter ι) z :=
    fun v => htendsto.inner tendsto_const_nhds
  rwa [hzw.unique hweak] at htendsto

/-- Uniformly bounded real Hilbert-space vectors converge weakly if
their pairings converge on a dense test set. Weak compactness supplies
a limit and the density of the tests identifies it. -/
theorem weak_limit_from_dense_tests [CompleteSpace H] {ι G : Type*} (l : Ultrafilter ι)
    (j : G → H) (hj : DenseRange j) (x : ι → H) (y : H)
    {M : ℝ} (hb : ∀ i, ‖x i‖ ≤ M)
    (htest : ∀ z, Tendsto (fun i => ⟪x i, j z⟫) (l : Filter ι) (𝓝 ⟪y, j z⟫)) :
    WeaklyTends x (l : Filter ι) y := by
  obtain ⟨a, ha, _⟩ := weak_limit_of_bounded l x hb
  have heq : (fun v : H => ⟪a, v⟫) = (fun v : H => ⟪y, v⟫) :=
    hj.equalizer (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
      (funext fun z => tendsto_nhds_unique (ha (j z)) (htest z))
  rwa [show a = y from ext_inner_right ℝ (congr_fun heq)] at ha

/-- Lebesgue measure restricted to the time interval (0,T]. -/
noncomputable def timeMeasure (T : ℝ) : Measure ℝ :=
  volume.restrict (Ioc 0 T)

instance (T : ℝ) : IsFiniteMeasure (timeMeasure T) :=
  ⟨by rw [timeMeasure, Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩

/-- Square-integrable time-dependent vectors on (0,T]. -/
noncomputable abbrev TimeL2 (H : Type*) [NormedAddCommGroup H] (T : ℝ) :=
  Lp H 2 (timeMeasure T)

private theorem timeMeasure_restrict_interval {T a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ T) :
    (timeMeasure T).restrict (Ioc a b) = volume.restrict (Ioc a b) :=
  Measure.restrict_restrict_of_subset (Ioc_subset_Ioc ha hb)

omit [InnerProductSpace ℝ H] in
private theorem intervalIntegrable_timeL2 {T : ℝ} (g : TimeL2 H T) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) : IntervalIntegrable (fun s => g s) volume a b := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
  have hi := integrableOn_Lp_of_measure_ne_top g (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (measure_ne_top (timeMeasure T) (Ioc a b))
  rwa [IntegrableOn, timeMeasure_restrict_interval ha hb] at hi

/-- The unnormalized Lebesgue integral of the squared pointwise norm
is the squared norm of its time L² class. -/
theorem timeL2_norm_sq {T : ℝ} (hT : 0 ≤ T) (g : TimeL2 H T) :
    (∫ s in (0 : ℝ)..T, ‖g s‖ ^ 2) = ‖g‖ ^ 2 := by
  rw [intervalIntegral.integral_of_le hT, ← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq, timeMeasure]

/-- Testing time L² weak convergence by the constant vector on a
subinterval passes the integral of a derivative to the limit. -/
theorem timeL2_weak_integral {ι : Type*} {l : Filter ι} {T a b : ℝ}
    {g : ι → TimeL2 H T} {gLimit : TimeL2 H T} [CompleteSpace H]
    (h : WeaklyTends g l gLimit) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) (v : H) :
    Tendsto (fun i => ⟪∫ s in a..b, g i s, v⟫) l (𝓝 ⟪∫ s in a..b, gLimit s, v⟫) := by
  let c := indicatorConstLp 2 (μ := timeMeasure T) measurableSet_Ioc
    (measure_ne_top (timeMeasure T) (Ioc a b)) v
  have hs (q : TimeL2 H T) : ⟪q, c⟫ = ⟪∫ s in a..b, q s, v⟫ := by
    rw [real_inner_comm c q]
    rw [show c = indicatorConstLp 2 (μ := timeMeasure T) measurableSet_Ioc
      (measure_ne_top (timeMeasure T) (Ioc a b)) v from rfl]
    rw [L2.inner_indicatorConstLp_eq_inner_setIntegral ℝ _ _ v q, real_inner_comm,
      intervalIntegral.integral_of_le hab]
    change ⟪∫ s, q s ∂(timeMeasure T).restrict (Ioc a b), v⟫ = _
    rw [timeMeasure_restrict_interval ha hb]
  simpa only [hs] using h c

omit [InnerProductSpace ℝ H] in
private theorem continuousOn_memLp_time {T : ℝ} (hT : 0 ≤ T) {g : ℝ → H}
    (hg : ContinuousOn g (Icc 0 T)) : MemLp g 2 (timeMeasure T) := by
  obtain ⟨a, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT) hg.norm
  exact MemLp.of_bound ((hg.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (‖g a‖) (by
      rw [timeMeasure, ae_restrict_iff' measurableSet_Ioc]
      exact Filter.Eventually.of_forall (fun t ht => hmax (Ioc_subset_Icc_self ht)))

private theorem intervalIntegral_toLp_eq {T a b : ℝ} {g : ℝ → H}
    (hg : MemLp g 2 (timeMeasure T)) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    (∫ s in a..b, (hg.toLp g) s) = ∫ s in a..b, g s := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  apply integral_congr_ae
  rw [← timeMeasure_restrict_interval ha hb]
  exact ae_restrict_of_ae (MemLp.coeFn_toLp hg)

private theorem timeL2_toLp_norm_sq {T : ℝ} (hT : 0 ≤ T) {g : ℝ → H}
    (hg : MemLp g 2 (timeMeasure T)) :
    ‖hg.toLp g‖ ^ 2 = ∫ s in (0 : ℝ)..T, ‖g s‖ ^ 2 := by
  rw [← timeL2_norm_sq hT, intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
  exact integral_congr_ae ((MemLp.coeFn_toLp hg).mono fun s hs => by simp only [hs])

omit [InnerProductSpace ℝ H] in
set_option maxHeartbeats 1000000 in
private theorem timeL2_l1_bound {T : ℝ} (hT : 0 ≤ T) (g : TimeL2 H T) :
    (∫ s in (0 : ℝ)..T, ‖g s‖) ≤ Real.sqrt T * ‖g‖ := by
  let h := (Lp.memLp g).norm
  let q : TimeL2 ℝ T := h.toLp (fun s => ‖g s‖)
  let c := indicatorConstLp 2 (μ := timeMeasure T) MeasurableSet.univ
    (measure_ne_top (timeMeasure T) univ) (1 : ℝ)
  have hq : ‖q‖ = ‖g‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp h), eLpNorm_norm]
  have hc : ‖c‖ = Real.sqrt T := by
    dsimp only [c]
    rw [norm_indicatorConstLp (by norm_num) (by simp), Measure.real_def, timeMeasure, Measure.restrict_apply_univ,
      Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hT, norm_one, one_mul,
      Real.sqrt_eq_rpow]
    norm_num
  have hpair : ⟪c, q⟫ = ∫ s in (0 : ℝ)..T, ‖g s‖ := by
    rw [show c = indicatorConstLp 2 (μ := timeMeasure T) MeasurableSet.univ
      (measure_ne_top (timeMeasure T) univ) (1 : ℝ) from rfl,
      L2.inner_indicatorConstLp_one, Measure.restrict_univ, intervalIntegral.integral_of_le hT]
    exact integral_congr_ae (MemLp.coeFn_toLp h)
  rw [← hpair, ← hc, ← hq]
  exact real_inner_le_norm c q

/-- A weak limit of uniformly controlled differentiable curves
admits the integral representation of a Sobolev time derivative.
Weak compactness supplies the time derivative as a limit of bounded
time-L² derivatives, mapped into the weaker topology by J. The conclusion includes its squared time-L²
norm and time-L¹ variation bounds. -/
theorem weak_galerkin_primitive_limit [CompleteSpace H]
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G] {ι : Type*}
    (l : Ultrafilter ι) (J : G →L[ℝ] H) (F : ι → ℝ → H) (DF : ι → ℝ → G) (f : ℝ → H)
    {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hcont : ∀ i, ContinuousOn (DF i) (Icc 0 T))
    (hFTC : ∀ i a b, 0 ≤ a → a ≤ b → b ≤ T → F i b - F i a = J (∫ s in a..b, DF i s))
    (hL2 : ∀ i, (∫ s in (0 : ℝ)..T, ‖DF i s‖ ^ 2) ≤ M ^ 2)
    (hweak : ∀ t ∈ Icc 0 T, WeaklyTends (fun i => F i t) (l : Filter ι) (f t)) :
    ∃ df : TimeL2 G T,
      ‖df‖ ≤ M ∧
      (∀ a b, 0 ≤ a → a ≤ b → b ≤ T →
        IntervalIntegrable (fun s => df s) volume a b ∧ f b - f a = J (∫ s in a..b, df s)) ∧
      (∫ s in (0 : ℝ)..T, ‖df s‖ ^ 2) ≤ M ^ 2 ∧
      (∫ s in (0 : ℝ)..T, ‖df s‖) ≤ Real.sqrt T * M := by
  let hp i := continuousOn_memLp_time hT (hcont i)
  let g := fun i => (hp i).toLp (DF i)
  have hg i : ‖g i‖ ≤ M := by
    have hh : ‖g i‖ ^ 2 ≤ M ^ 2 := by rw [timeL2_toLp_norm_sq hT (hp i)]; exact hL2 i
    exact le_of_pow_le_pow_left₀ (n := 2) (by decide) hM hh
  obtain ⟨df, hw, hnorm⟩ := weak_limit_of_bounded l g hg
  refine ⟨df, hnorm, ?_, ?_, ?_⟩
  · intro a b ha hab hb
    refine ⟨intervalIntegrable_timeL2 df ha hab hb, ?_⟩
    apply ext_inner_left ℝ (fun v => ?_)
    have h1 := (hweak b ⟨ha.trans hab, hb⟩ v).sub (hweak a ⟨ha, hab.trans hb⟩ v)
    have h2 := timeL2_weak_integral hw ha hab hb (J.adjoint v)
    simp only [J.adjoint_inner_right] at h2
    have hID i : ⟪F i b, v⟫ - ⟪F i a, v⟫ = ⟪J (∫ s in a..b, g i s), v⟫ := by
      rw [← inner_sub_left, hFTC i a b ha hab hb, intervalIntegral_toLp_eq (hp i) ha hab hb]
    simp_rw [hID] at h1
    rw [real_inner_comm (f b - f a) v, real_inner_comm (J (∫ s in a..b, df s)) v, inner_sub_left]
    exact tendsto_nhds_unique h1 h2
  · rw [timeL2_norm_sq hT]
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  · exact (timeL2_l1_bound hT df).trans (mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg T))


/-- A weak limit of uniformly controlled differentiable force curves
admits the integral representation of a Sobolev time derivative.
Weak compactness supplies the time derivative as a limit of bounded
time-L² derivatives. The conclusion includes its squared time-L²
norm and time-L¹ variation bounds. -/
theorem weak_galerkin_force_limit [CompleteSpace H] {ι : Type*}
    (l : Ultrafilter ι) (F DF : ι → ℝ → H) (f : ℝ → H)
    {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hcont : ∀ i, ContinuousOn (DF i) (Icc 0 T))
    (hFTC : ∀ i a b, 0 ≤ a → a ≤ b → b ≤ T → F i b - F i a = ∫ s in a..b, DF i s)
    (hL2 : ∀ i, (∫ s in (0 : ℝ)..T, ‖DF i s‖ ^ 2) ≤ M ^ 2)
    (hweak : ∀ t ∈ Icc 0 T, WeaklyTends (fun i => F i t) (l : Filter ι) (f t)) :
    ∃ df : TimeL2 H T,
      ‖df‖ ≤ M ∧
      (∀ a b, 0 ≤ a → a ≤ b → b ≤ T →
        IntervalIntegrable (fun s => df s) volume a b ∧ f b - f a = ∫ s in a..b, df s) ∧
      (∫ s in (0 : ℝ)..T, ‖df s‖ ^ 2) ≤ M ^ 2 ∧
      (∫ s in (0 : ℝ)..T, ‖df s‖) ≤ Real.sqrt T * M := by
  simpa only [ContinuousLinearMap.id_apply] using
    weak_galerkin_primitive_limit l (ContinuousLinearMap.id ℝ H) F DF f hT hM hcont hFTC hL2 hweak

set_option maxHeartbeats 1500000 in
/-- Reference bounds for a strong solution identified by a Galerkin
convergence theorem. The weak convergence hypotheses identify the
velocity, its time derivative and its Stokes image. The force
convergence is deduced from the Galerkin equation and the strong
equation. Its time derivative and bounded variation then follow from
weak compactness and the exact Galerkin force derivatives. -/
theorem continuum_galerkin_reference [CompleteSpace H] {ι : Type*} (l : Ultrafilter ι)
    (V : ι → Type*) [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
    [∀ i, CompleteSpace (V i)] (j : ∀ i, V i →ₗᵢ[ℝ] H)
    (A : ∀ i, V i →L[ℝ] V i) (B : ∀ i, V i →L[ℝ] V i →L[ℝ] V i)
    (U : ∀ i, ℝ → V i) (u w Au f : ℝ → H)
    {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hU : ∀ i t, t ∈ Icc 0 T →
      HasDerivWithinAt (U i) (galerkinField (A i) (B i) (U i t)) (Icc 0 T) t) :
    let W := fun i t => galerkinField (A i) (B i) (U i t)
    (∀ i t, t ∈ Icc 0 T → ‖U i t‖ ≤ M ∧ ‖W i t‖ ≤ M ∧
      ‖A i (U i t)‖ ≤ M ∧ ‖B i (U i t) (U i t)‖ ≤ M) →
    (∀ i, (∫ s in (0 : ℝ)..T, ‖B i (U i s) (W i s) + B i (W i s) (U i s)‖ ^ 2) ≤ M ^ 2) →
    (∀ t ∈ Icc 0 T, WeaklyTends (fun i => j i (U i t)) (l : Filter ι) (u t)) →
    (∀ t ∈ Icc 0 T, WeaklyTends (fun i => j i (W i t)) (l : Filter ι) (w t)) →
    (∀ t ∈ Icc 0 T, WeaklyTends (fun i => j i (A i (U i t))) (l : Filter ι) (Au t)) →
    (∀ t ∈ Icc 0 T, f t = -w t - Au t) →
    (∀ t ∈ Icc 0 T, ‖u t‖ ≤ M ∧ ‖w t‖ ≤ M ∧ ‖Au t‖ ≤ M ∧ ‖f t‖ ≤ M) ∧
    ∃ df : TimeL2 H T,
      (∀ a b, 0 ≤ a → a ≤ b → b ≤ T →
        IntervalIntegrable (fun s => df s) volume a b ∧ f b - f a = ∫ s in a..b, df s) ∧
      (∫ s in (0 : ℝ)..T, ‖df s‖ ^ 2) ≤ M ^ 2 ∧
      (∫ s in (0 : ℝ)..T, ‖df s‖) ≤ Real.sqrt T * M := by
  dsimp only
  intro hbound hL2 hu hw hAu hPDE
  let W := fun i t => galerkinField (A i) (B i) (U i t)
  let F := fun i t => j i (B i (U i t) (U i t))
  let DF := fun i t => j i (B i (U i t) (W i t) + B i (W i t) (U i t))
  have hFweak t (ht : t ∈ Icc 0 T) : WeaklyTends (fun i => F i t) (l : Filter ι) (f t) := by
    have eqn i : F i t = -(j i (W i t)) - j i (A i (U i t)) := by
      dsimp only [F, W, galerkinField]
      rw [map_sub, map_neg]
      abel
    intro v
    simp only [eqn, hPDE t ht, inner_sub_left, inner_neg_left]
    exact ((hw t ht v).neg).sub (hAu t ht v)
  have hDFc i : ContinuousOn (DF i) (Icc 0 T) := by
    have hu : ContinuousOn (U i) (Icc 0 T) := fun t ht => (hU i t ht).continuousWithinAt
    have hw : ContinuousOn (W i) (Icc 0 T) := by dsimp [W, galerkinField]; fun_prop
    have h : ContinuousOn (fun t => B i (U i t) (W i t) + B i (W i t) (U i t))
        (Icc 0 T) := by fun_prop
    exact (j i).continuous.comp_continuousOn h
  have hFTC i a b (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
      F i b - F i a = ∫ s in a..b, DF i s := by
    have hint : IntervalIntegrable (fun s => B i (U i s) (W i s) + B i (W i s) (U i s))
        volume a b := by
      apply ContinuousOn.intervalIntegrable_of_Icc hab
      have hu : ContinuousOn (U i) (Icc a b) := fun t ht =>
        (hU i t ((Icc_subset_Icc ha hb) ht)).continuousWithinAt.mono (Icc_subset_Icc ha hb)
      have hw : ContinuousOn (W i) (Icc a b) := by dsimp [W, galerkinField]; fun_prop
      fun_prop
    change F i b - F i a = ∫ s in a..b, (j i).toContinuousLinearMap
      (B i (U i s) (W i s) + B i (W i s) (U i s))
    rw [(j i).toContinuousLinearMap.intervalIntegral_comp_comm hint,
      galerkin_force_fundamental_theorem (A i) (B i) (U i) ha hab hb (hU i), map_sub]
    rfl
  refine ⟨fun t ht => ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · apply (hu t ht).norm_le hM
    exact Eventually.of_forall (fun i => by simpa using (hbound i t ht).1)
  · apply (hw t ht).norm_le hM
    exact Eventually.of_forall (fun i => by simpa only [(j i).norm_map] using (hbound i t ht).2.1)
  · apply (hAu t ht).norm_le hM
    exact Eventually.of_forall (fun i => by simpa only [(j i).norm_map] using (hbound i t ht).2.2.1)
  · apply (hFweak t ht).norm_le hM
    exact Eventually.of_forall (fun i => by simpa only [F, (j i).norm_map] using (hbound i t ht).2.2.2)
  · obtain ⟨df, _, hdf⟩ := weak_galerkin_force_limit l F DF f hT hM hDFc hFTC
      (fun i => by simpa only [DF, W, (j i).norm_map] using hL2 i) hFweak
    exact ⟨df, hdf⟩


/-- An integrable time derivative identifies the continuous
representative of its primitive on the closed time interval. -/
theorem continuousOn_of_time_primitive {T : ℝ} {f df : ℝ → H} [CompleteSpace H]
    (hT : 0 ≤ T) (hint : IntervalIntegrable df volume 0 T)
    (hf : ∀ t ∈ Icc 0 T, f t - f 0 = ∫ s in (0 : ℝ)..t, df s) :
    ContinuousOn f (Icc 0 T) := by
  have h := intervalIntegral.continuousOn_primitive_interval' hint
    (left_mem_uIcc : (0 : ℝ) ∈ uIcc 0 T)
  rw [uIcc_of_le hT] at h
  have hconst : ContinuousOn (fun _ : ℝ => f 0) (Icc 0 T) := continuousOn_const
  refine (hconst.add h).congr (fun t ht => ?_)
  change f t = f 0 + ∫ s in (0 : ℝ)..t, df s
  rw [← hf t ht]
  abel

/-- If all Galerkin velocities take values in the energy space with
compatible mass embeddings, the integrated energy bound for their
time derivatives passes to the limiting velocity. Weak compactness
constructs an energy-space L² derivative whose primitive is the
limiting mass-space velocity. -/
theorem continuum_galerkin_energy_derivative [CompleteSpace H] {ι : Type*}
    (l : Ultrafilter ι) {G : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G] (J : G →L[ℝ] H)
    (V : ι → Type*) [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
    [∀ i, CompleteSpace (V i)] (j : ∀ i, V i →ₗᵢ[ℝ] H) (D : ∀ i, V i →L[ℝ] G)
    (hcompat : ∀ i v, J (D i v) = j i v)
    (A : ∀ i, V i →L[ℝ] V i) (B : ∀ i, V i →L[ℝ] V i →L[ℝ] V i)
    (U : ∀ i, ℝ → V i) (u : ℝ → H)
    {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hU : ∀ i t, t ∈ Icc 0 T →
      HasDerivWithinAt (U i) (galerkinField (A i) (B i) (U i t)) (Icc 0 T) t)
    (hL2 : ∀ i, (∫ t in (0 : ℝ)..T, ‖D i (galerkinField (A i) (B i) (U i t))‖ ^ 2) ≤ M ^ 2)
    (hweak : ∀ t ∈ Icc 0 T, WeaklyTends (fun i => j i (U i t)) (l : Filter ι) (u t)) :
    ∃ du : TimeL2 G T,
      (∀ a b, 0 ≤ a → a ≤ b → b ≤ T →
        IntervalIntegrable (fun s => du s) volume a b ∧ u b - u a = J (∫ s in a..b, du s)) ∧
      (∫ t in (0 : ℝ)..T, ‖du t‖ ^ 2) ≤ M ^ 2 := by
  let W := fun i t => galerkinField (A i) (B i) (U i t)
  have hw i : ContinuousOn (W i) (Icc 0 T) := by
    have hc : ContinuousOn (U i) (Icc 0 T) := fun t ht => (hU i t ht).continuousWithinAt
    dsimp [W, galerkinField]
    fun_prop
  have hcont i : ContinuousOn (fun t => D i (W i t)) (Icc 0 T) :=
    (D i).continuous.comp_continuousOn (hw i)
  have hFTC i a b (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
      j i (U i b) - j i (U i a) = J (∫ s in a..b, D i (W i s)) := by
    have hsub := Icc_subset_Icc ha hb
    rw [← J.intervalIntegral_comp_comm ((hcont i).mono hsub |>.intervalIntegrable_of_Icc hab)]
    simp_rw [hcompat]
    change j i (U i b) - j i (U i a) =
      ∫ s in a..b, (j i).toContinuousLinearMap (W i s)
    rw [(j i).toContinuousLinearMap.intervalIntegral_comp_comm
      ((hw i).mono hsub |>.intervalIntegrable_of_Icc hab),
      galerkin_velocity_fundamental_theorem (A i) (B i) (U i) ha hab hb (hU i), map_sub]
    rfl
  obtain ⟨du, _, h, hsq, _⟩ := weak_galerkin_primitive_limit l J
    (fun i t => j i (U i t)) (fun i t => D i (W i t)) u hT hM hcont hFTC hL2 hweak
  exact ⟨du, h, hsq⟩

end LRISAV
