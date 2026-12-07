import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Green identities for the harmonic moment in Appendix A. -/

namespace LRISAV.HarmonicMoment
open Filter MeasureTheory Set
open scoped Interval Topology

/-- The closed unit square. The boundary has planar Lebesgue measure zero. -/
def square : Set (ℝ × ℝ) := Icc ((0, 0) : ℝ × ℝ) (1, 1)

/-- The horizontal partial derivative of a differentiable scalar function. -/
noncomputable def partialX (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ f p (1, 0)

/-- The vertical partial derivative of a differentiable scalar function. -/
noncomputable def partialY (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ f p (0, 1)

private theorem compact_square : IsCompact square := isCompact_Icc
private theorem measurable_square : MeasurableSet square := measurableSet_Icc

private theorem continuous_partialX {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (partialX f) := by
  exact (hf.contDiff_fderiv_apply (m := 0) (by norm_num)).continuous.comp
    (continuous_id.prodMk continuous_const)

private theorem continuous_partialY {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (partialY f) := by
  exact (hf.contDiff_fderiv_apply (m := 0) (by norm_num)).continuous.comp
    (continuous_id.prodMk continuous_const)

private theorem partialX_mul {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialX (fun z => f z * g z) p = partialX f p * g p + f p * partialX g p := by
  unfold partialX
  have h := hf.hasFDerivAt.mul hg.hasFDerivAt
  change HasFDerivAt (fun z => f z * g z) _ p at h
  rw [h.fderiv]
  simp [smul_eq_mul, mul_comm, add_comm]

private theorem partialY_mul {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialY (fun z => f z * g z) p = partialY f p * g p + f p * partialY g p := by
  unfold partialY
  have h := hf.hasFDerivAt.mul hg.hasFDerivAt
  change HasFDerivAt (fun z => f z * g z) _ p at h
  rw [h.fderiv]
  simp [smul_eq_mul, mul_comm, add_comm]

private theorem integrable_mul_continuous {f g : ℝ × ℝ → ℝ}
    (hf : IntegrableOn f square) (hg : Continuous g) :
    IntegrableOn (fun p => f p * g p) square := by
  obtain ⟨C, hC⟩ := compact_square.exists_bound_of_continuousOn hg.continuousOn
  simpa only [mul_comm] using
    hf.bdd_mul' hg.aestronglyMeasurable (ae_restrict_of_forall_mem measurable_square hC)

private theorem integrable_continuous {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn f square :=
  hf.continuousOn.integrableOn_compact compact_square

/-- A scalar field takes value zero on all four sides of the square. -/
structure VanishesOnSides (f : ℝ × ℝ → ℝ) : Prop where
  left : ∀ y ∈ Icc (0 : ℝ) 1, f (0, y) = 0
  right : ∀ y ∈ Icc (0 : ℝ) 1, f (1, y) = 0
  bottom : ∀ x ∈ Icc (0 : ℝ) 1, f (x, 0) = 0
  top : ∀ x ∈ Icc (0 : ℝ) 1, f (x, 1) = 0

/-- The field and its weak derivatives are integrable. Their Green identities
hold for continuously differentiable tests on the closed square, with zero
boundary terms. -/
structure ZeroTraceGradient (f fx fy : ℝ × ℝ → ℝ) : Prop where
  integrable : IntegrableOn f square
  integrableX : IntegrableOn fx square
  integrableY : IntegrableOn fy square
  greenX : ∀ φ, ContDiff ℝ 1 φ →
    (∫ p in square, fx p * φ p) = -(∫ p in square, f p * partialX φ p)
  greenY : ∀ φ, ContDiff ℝ 1 φ →
    (∫ p in square, fy p * φ p) = -(∫ p in square, f p * partialY φ p)

/-- The sum of two fields with zero-trace Green identities has the sum of
their weak derivatives and the same zero boundary term. -/
theorem ZeroTraceGradient.add {f fx fy g gx gy : ℝ × ℝ → ℝ}
    (hf : ZeroTraceGradient f fx fy) (hg : ZeroTraceGradient g gx gy) :
    ZeroTraceGradient (fun p => f p + g p) (fun p => fx p + gx p) (fun p => fy p + gy p) := by
  refine ⟨hf.integrable.add hg.integrable, hf.integrableX.add hg.integrableX,
    hf.integrableY.add hg.integrableY, ?_, ?_⟩
  · intro φ hφ
    simp_rw [add_mul]
    have hφx := continuous_partialX hφ
    rw [integral_add (integrable_mul_continuous hf.integrableX hφ.continuous)
      (integrable_mul_continuous hg.integrableX hφ.continuous),
      integral_add (integrable_mul_continuous hf.integrable hφx)
        (integrable_mul_continuous hg.integrable hφx),
      hf.greenX φ hφ, hg.greenX φ hφ]
    ring
  · intro φ hφ
    simp_rw [add_mul]
    have hφy := continuous_partialY hφ
    rw [integral_add (integrable_mul_continuous hf.integrableY hφ.continuous)
      (integrable_mul_continuous hg.integrableY hφ.continuous),
      integral_add (integrable_mul_continuous hf.integrable hφy)
        (integrable_mul_continuous hg.integrable hφy),
      hf.greenY φ hφ, hg.greenY φ hφ]
    ring

/-- The zero-trace Green identities depend only on the field's area-measure class. -/
theorem ZeroTraceGradient.congr_field {f g fx fy : ℝ × ℝ → ℝ}
    (hf : ZeroTraceGradient f fx fy) (h : f =ᵐ[volume.restrict square] g) :
    ZeroTraceGradient g fx fy := by
  refine ⟨hf.integrable.congr h, hf.integrableX, hf.integrableY, ?_, ?_⟩
  · intro φ hφ
    rw [hf.greenX φ hφ, integral_congr_ae (h.mono fun p hp => congrArg (· * partialX φ p) hp)]
  · intro φ hφ
    rw [hf.greenY φ hφ, integral_congr_ae (h.mono fun p hp => congrArg (· * partialY φ p) hp)]

/-- The difference of two fields satisfying the zero-trace Green identities
satisfies the same identities with the differences of their weak derivatives. -/
theorem ZeroTraceGradient.sub {f fx fy g gx gy : ℝ × ℝ → ℝ}
    (hf : ZeroTraceGradient f fx fy) (hg : ZeroTraceGradient g gx gy) :
    ZeroTraceGradient (fun p => f p - g p) (fun p => fx p - gx p) (fun p => fy p - gy p) := by
  refine ⟨hf.integrable.sub hg.integrable, hf.integrableX.sub hg.integrableX,
    hf.integrableY.sub hg.integrableY, ?_, ?_⟩
  · intro φ hφ
    simp_rw [sub_mul]
    have hφx := continuous_partialX hφ
    rw [integral_sub (integrable_mul_continuous hf.integrableX hφ.continuous)
      (integrable_mul_continuous hg.integrableX hφ.continuous),
      integral_sub (integrable_mul_continuous hf.integrable hφx)
        (integrable_mul_continuous hg.integrable hφx),
      hf.greenX φ hφ, hg.greenX φ hφ]
    ring
  · intro φ hφ
    simp_rw [sub_mul]
    have hφy := continuous_partialY hφ
    rw [integral_sub (integrable_mul_continuous hf.integrableY hφ.continuous)
      (integrable_mul_continuous hg.integrableY hφ.continuous),
      integral_sub (integrable_mul_continuous hf.integrable hφy)
        (integrable_mul_continuous hg.integrable hφy),
      hf.greenY φ hφ, hg.greenY φ hφ]
    ring

private theorem integral_divergence_zero {f g : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hL : ∀ y ∈ Icc (0 : ℝ) 1, f (0, y) = 0)
    (hR : ∀ y ∈ Icc (0 : ℝ) 1, f (1, y) = 0)
    (hB : ∀ x ∈ Icc (0 : ℝ) 1, g (x, 0) = 0)
    (hT : ∀ x ∈ Icc (0 : ℝ) 1, g (x, 1) = 0) :
    (∫ p in square, partialX f p + partialY g p) = 0 := by
  have hdiv := integral_divergence_prod_Icc_of_hasFDerivAt_off_countable_of_le
    f g (fderiv ℝ f) (fderiv ℝ g) (0, 0) (1, 1)
    (show ((0, 0) : ℝ × ℝ) ≤ (1, 1) from ⟨zero_le_one, zero_le_one⟩)
    ∅ Set.countable_empty hf.continuous.continuousOn hg.continuous.continuousOn
    (fun p _ => (hf.differentiable le_rfl p).hasFDerivAt)
    (fun p _ => (hg.differentiable le_rfl p).hasFDerivAt)
    (integrable_continuous ((continuous_partialX hf).add (continuous_partialY hg)))
  have onSide (h : ℝ → ℝ) (hz : ∀ x ∈ Icc (0 : ℝ) 1, h x = 0) :
      (∫ x in (0 : ℝ)..1, h x) = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_).trans ?_
    · simpa only [uIcc_of_le zero_le_one] using hz
    · simp
  change (∫ p in square, partialX f p + partialY g p) =
    (((∫ x in (0 : ℝ)..1, g (x, 1)) - ∫ x in (0 : ℝ)..1, g (x, 0)) +
      ∫ y in (0 : ℝ)..1, f (1, y)) - ∫ y in (0 : ℝ)..1, f (0, y) at hdiv
  simpa only [onSide _ hL, onSide _ hR, onSide _ hB, onSide _ hT,
    sub_zero, add_zero] using hdiv

/-- A continuously differentiable field with vanishing boundary values satisfies
the weak Green identities. -/
theorem zeroTraceGradient_of_vanishes {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (ht : VanishesOnSides f) : ZeroTraceGradient f (partialX f) (partialY f) := by
  have fx := continuous_partialX hf
  have fy := continuous_partialY hf
  refine ⟨integrable_continuous hf.continuous, integrable_continuous fx,
    integrable_continuous fy, ?_, ?_⟩
  · intro φ hφ
    have hmul : ContDiff ℝ 1 (fun p => f p * φ p) := hf.mul hφ
    have h0 := integral_divergence_zero hmul
      (contDiff_const : ContDiff ℝ 1 fun _ : ℝ × ℝ => (0 : ℝ))
      (fun y hy => by simp [ht.left y hy]) (fun y hy => by simp [ht.right y hy])
      (fun _ _ => rfl) (fun _ _ => rfl)
    have hprod (p : ℝ × ℝ) :=
      partialX_mul (hf.differentiable le_rfl p) (hφ.differentiable le_rfl p)
    simp_rw [hprod, partialY, fderiv_const_apply, ContinuousLinearMap.zero_apply, add_zero] at h0
    change (∫ p in square, partialX f p * φ p + f p * partialX φ p) = 0 at h0
    rw [integral_add (integrable_continuous (fx.mul hφ.continuous))
      (integrable_continuous (hf.continuous.mul (continuous_partialX hφ)))] at h0
    linarith
  · intro φ hφ
    have hmul : ContDiff ℝ 1 (fun p => f p * φ p) := hf.mul hφ
    have h0 := integral_divergence_zero
      (contDiff_const : ContDiff ℝ 1 fun _ : ℝ × ℝ => (0 : ℝ)) hmul
      (fun _ _ => rfl) (fun _ _ => rfl)
      (fun x hx => by simp [ht.bottom x hx]) (fun x hx => by simp [ht.top x hx])
    have hprod (p : ℝ × ℝ) :=
      partialY_mul (hf.differentiable le_rfl p) (hφ.differentiable le_rfl p)
    simp_rw [hprod, partialX, fderiv_const_apply, ContinuousLinearMap.zero_apply, zero_add] at h0
    change (∫ p in square, partialY f p * φ p + f p * partialY φ p) = 0 at h0
    rw [integral_add (integrable_continuous (fy.mul hφ.continuous))
      (integrable_continuous (hf.continuous.mul (continuous_partialY hφ)))] at h0
    linarith

/-- A product of two continuously differentiable fields has the usual weak
product derivatives and zero trace when the first factor vanishes on the sides. -/
theorem zeroTraceGradient_mul_of_vanishes {f g : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (ht : VanishesOnSides f) :
    ZeroTraceGradient (fun p => f p * g p)
      (fun p => partialX f p * g p + f p * partialX g p)
      (fun p => partialY f p * g p + f p * partialY g p) := by
  have hmul : ContDiff ℝ 1 (fun p => f p * g p) := hf.mul hg
  have htrace : VanishesOnSides (fun p => f p * g p) :=
    ⟨fun y hy => by simp [ht.left y hy], fun y hy => by simp [ht.right y hy],
      fun x hx => by simp [ht.bottom x hx], fun x hx => by simp [ht.top x hx]⟩
  have h := zeroTraceGradient_of_vanishes hmul htrace
  have hX (p : ℝ × ℝ) := partialX_mul (hf.differentiable le_rfl p) (hg.differentiable le_rfl p)
  have hY (p : ℝ × ℝ) := partialY_mul (hf.differentiable le_rfl p) (hg.differentiable le_rfl p)
  rwa [funext hX, funext hY] at h

private theorem tendsto_weighted_integral {F : ℕ → ℝ × ℝ → ℝ} {f φ : ℝ × ℝ → ℝ}
    (hFi : ∀ n, IntegrableOn (F n) square) (hfi : IntegrableOn f square) (hφ : Continuous φ)
    (hF : Tendsto (fun n => ∫ p in square, ‖F n p - f p‖) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ p in square, F n p * φ p) atTop (𝓝 (∫ p in square, f p * φ p)) := by
  obtain ⟨C, hC⟩ := compact_square.exists_bound_of_continuousOn hφ.continuousOn
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (g := fun n => C * ∫ p in square, ‖F n p - f p‖)
    (fun n => norm_nonneg _) (fun n => ?_) ?_
  · rw [← integral_sub (integrable_mul_continuous (hFi n) hφ)
      (integrable_mul_continuous hfi hφ)]
    apply (norm_integral_le_integral_norm _).trans
    change _ ≤ C * ∫ p in square, ‖F n p - f p‖
    rw [← integral_const_mul]
    refine integral_mono_ae ((integrable_mul_continuous (hFi n) hφ).sub
      (integrable_mul_continuous hfi hφ)).norm (((hFi n).sub hfi).norm.const_mul C) ?_
    filter_upwards [ae_restrict_mem measurable_square] with p hp
    change ‖F n p * φ p - f p * φ p‖ ≤ C * ‖F n p - f p‖
    rw [← sub_mul, norm_mul, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC p hp) (norm_nonneg _)
  · simpa using (tendsto_const_nhds (x := C)).mul hF

/-- The zero-trace Green identities pass from approximants to their limits
under L¹ convergence of the fields and both derivatives. In particular,
these identities extend from smooth zero-trace fields by Sobolev approximation
whenever the functions and their derivatives converge in L¹. -/
theorem zeroTraceGradient_of_l1_limit {F FX FY : ℕ → ℝ × ℝ → ℝ} {f fx fy : ℝ × ℝ → ℝ}
    (h : ∀ n, ZeroTraceGradient (F n) (FX n) (FY n))
    (hfi : IntegrableOn f square) (hfxi : IntegrableOn fx square) (hfyi : IntegrableOn fy square)
    (hf : Tendsto (fun n => ∫ p in square, ‖F n p - f p‖) atTop (𝓝 0))
    (hx : Tendsto (fun n => ∫ p in square, ‖FX n p - fx p‖) atTop (𝓝 0))
    (hy : Tendsto (fun n => ∫ p in square, ‖FY n p - fy p‖) atTop (𝓝 0)) :
    ZeroTraceGradient f fx fy := by
  refine ⟨hfi, hfxi, hfyi, ?_, ?_⟩
  · intro φ hφ
    have hLeft := tendsto_weighted_integral (fun n => (h n).integrableX) hfxi hφ.continuous hx
    have hRight := tendsto_weighted_integral (fun n => (h n).integrable) hfi
      (continuous_partialX hφ) hf
    exact tendsto_nhds_unique hLeft (hRight.neg.congr (fun n => ((h n).greenX φ hφ).symm))
  · intro φ hφ
    have hLeft := tendsto_weighted_integral (fun n => (h n).integrableY) hfyi hφ.continuous hy
    have hRight := tendsto_weighted_integral (fun n => (h n).integrable) hfi
      (continuous_partialY hφ) hf
    exact tendsto_nhds_unique hLeft (hRight.neg.congr (fun n => ((h n).greenY φ hφ).symm))

private noncomputable abbrev area := volume.restrict square

private instance : IsFiniteMeasure area :=
  ⟨by simpa using compact_square.measure_lt_top (μ := volume)⟩

/-- The measurable representatives converge in the Lᵖ space of the square. -/
structure LpConverges (p : ENNReal) [Fact (1 ≤ p)] (F : ℕ → ℝ × ℝ → ℝ)
    (f : ℝ × ℝ → ℝ) : Prop where
  mem_seq : ∀ n, MemLp (F n) p area
  mem_limit : MemLp f p area
  converges : Tendsto (fun n => (mem_seq n).toLp (F n)) atTop (𝓝 (mem_limit.toLp f))

private theorem LpConverges.addL1 {F G : ℕ → ℝ × ℝ → ℝ} {f g : ℝ × ℝ → ℝ}
    (hF : LpConverges 1 F f) (hG : LpConverges 1 G g) :
    LpConverges 1 (fun n p => F n p + G n p) (fun p => f p + g p) :=
  ⟨fun n => (hF.mem_seq n).add (hG.mem_seq n), hF.mem_limit.add hG.mem_limit,
    hF.converges.add hG.converges⟩

private noncomputable def mulL2L1 :
    Lp ℝ 2 area →L[ℝ] Lp ℝ 2 area →L[ℝ] Lp ℝ 1 area :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL area 2 2 1

private theorem mulL2L1_toLp {f g : ℝ × ℝ → ℝ}
    (hf : MemLp f 2 area) (hg : MemLp g 2 area) :
    mulL2L1 (hf.toLp f) (hg.toLp g) =
      (hg.mul' (r := 1) hf).toLp (fun p => f p * g p) := by
  apply Lp.ext
  have hmul := (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 1) (hf.toLp f) (hg.toLp g)
  filter_upwards [hmul, hf.coeFn_toLp, hg.coeFn_toLp, (hg.mul' (r := 1) hf).coeFn_toLp]
    with p hp hfp hgp hp'
  change (mulL2L1 (hf.toLp f) (hg.toLp g)) p = _ at hp
  rw [hp, hp', hfp, hgp]
  rfl

private theorem LpConverges.mulL2 {F G : ℕ → ℝ × ℝ → ℝ} {f g : ℝ × ℝ → ℝ}
    (hF : LpConverges 2 F f) (hG : LpConverges 2 G g) :
    LpConverges 1 (fun n p => F n p * G n p) (fun p => f p * g p) := by
  refine ⟨fun n => (hG.mem_seq n).mul' (hF.mem_seq n), hG.mem_limit.mul' hF.mem_limit, ?_⟩
  have hc : Continuous (fun fg : Lp ℝ 2 area × Lp ℝ 2 area => mulL2L1 fg.1 fg.2) :=
    (mulL2L1.continuous.comp continuous_fst).clm_apply continuous_snd
  have ht := (hc.tendsto (hF.mem_limit.toLp f, hG.mem_limit.toLp g)).comp
    (hF.converges.prodMk_nhds hG.converges)
  change Tendsto (fun n => mulL2L1 ((hF.mem_seq n).toLp (F n)) ((hG.mem_seq n).toLp (G n)))
    atTop (𝓝 (mulL2L1 (hF.mem_limit.toLp f) (hG.mem_limit.toLp g))) at ht
  simpa only [mulL2L1_toLp] using ht

private theorem LpConverges.one_of_two {F : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (hF : LpConverges 2 F f) : LpConverges 1 F f := by
  have h1 : MemLp (fun _ : ℝ × ℝ => (1 : ℝ)) 2 area := memLp_const 1
  have hOne : LpConverges 2 (fun (_ : ℕ) (_ : ℝ × ℝ) => (1 : ℝ)) (fun _ => 1) :=
    ⟨fun _ => h1, h1, tendsto_const_nhds⟩
  simpa only [mul_one] using hF.mulL2 hOne

private theorem LpConverges.tendsto_integral_norm {F : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (hF : LpConverges 1 F f) :
    Tendsto (fun n => ∫ p in square, ‖F n p - f p‖) atTop (𝓝 0) := by
  have hNorm (n : ℕ) : ‖(hF.mem_seq n).toLp (F n) - hF.mem_limit.toLp f‖ =
      ∫ p in square, ‖F n p - f p‖ := by
    rw [L1.norm_eq_integral_norm]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub ((hF.mem_seq n).toLp (F n)) (hF.mem_limit.toLp f),
      (hF.mem_seq n).coeFn_toLp, hF.mem_limit.coeFn_toLp] with p hd hp hfp
    simp only [hd, Pi.sub_apply, hp, hfp]
  have hConverges := tendsto_iff_norm_sub_tendsto_zero.mp hF.converges
  simpa only [hNorm] using hConverges

/-- Strong L² approximation of a field and its two weak first derivatives
by continuously differentiable fields, with no trace requirement. -/
structure GradientApprox (F : ℕ → ℝ × ℝ → ℝ) (f fx fy : ℝ × ℝ → ℝ) : Prop where
  smooth : ∀ n, ContDiff ℝ 1 (F n)
  field : LpConverges 2 F f
  horizontal : LpConverges 2 (fun n => partialX (F n)) fx
  vertical : LpConverges 2 (fun n => partialY (F n)) fy

/-- Sobolev approximation specified by convergence of a field and its two
derivatives in L², with continuously differentiable zero-trace approximants. -/
structure ZeroTraceApprox (F : ℕ → ℝ × ℝ → ℝ) (f fx fy : ℝ × ℝ → ℝ) : Prop where
  smooth : ∀ n, ContDiff ℝ 1 (F n)
  trace : ∀ n, VanishesOnSides (F n)
  field : LpConverges 2 F f
  horizontal : LpConverges 2 (fun n => partialX (F n)) fx
  vertical : LpConverges 2 (fun n => partialY (F n)) fy

/-- A zero-trace Sobolev approximation implies the weak Green identities. -/
theorem ZeroTraceApprox.green {F : ℕ → ℝ × ℝ → ℝ} {f fx fy : ℝ × ℝ → ℝ}
    (h : ZeroTraceApprox F f fx fy) : ZeroTraceGradient f fx fy :=
  zeroTraceGradient_of_l1_limit (fun n => zeroTraceGradient_of_vanishes (h.smooth n) (h.trace n))
    (memLp_one_iff_integrable.mp h.field.one_of_two.mem_limit)
    (memLp_one_iff_integrable.mp h.horizontal.one_of_two.mem_limit)
    (memLp_one_iff_integrable.mp h.vertical.one_of_two.mem_limit)
    h.field.one_of_two.tendsto_integral_norm h.horizontal.one_of_two.tendsto_integral_norm
    h.vertical.one_of_two.tendsto_integral_norm

/-- Strong L² Sobolev approximation gives the weak product rule for a
product with one zero-trace factor. The products of fields and derivatives converge in L¹
by the Hölder bilinear map. -/
theorem ZeroTraceApprox.mul_grad_green {F G : ℕ → ℝ × ℝ → ℝ}
    {f fx fy g gx gy : ℝ × ℝ → ℝ}
    (hF : ZeroTraceApprox F f fx fy) (hG : GradientApprox G g gx gy) :
    ZeroTraceGradient (fun p => f p * g p)
      (fun p => fx p * g p + f p * gx p) (fun p => fy p * g p + f p * gy p) := by
  have hfg := hF.field.mulL2 hG.field
  have hx := (hF.horizontal.mulL2 hG.field).addL1 (hF.field.mulL2 hG.horizontal)
  have hy := (hF.vertical.mulL2 hG.field).addL1 (hF.field.mulL2 hG.vertical)
  exact zeroTraceGradient_of_l1_limit
    (fun n => zeroTraceGradient_mul_of_vanishes (hF.smooth n) (hG.smooth n) (hF.trace n))
    (memLp_one_iff_integrable.mp hfg.mem_limit) (memLp_one_iff_integrable.mp hx.mem_limit)
    (memLp_one_iff_integrable.mp hy.mem_limit) hfg.tendsto_integral_norm
    hx.tendsto_integral_norm hy.tendsto_integral_norm


/-- The weak product rule with two no-slip factors, specialized from the
rule that only needs the first factor to have zero trace. -/
theorem ZeroTraceApprox.mul_green {F G : ℕ → ℝ × ℝ → ℝ}
    {f fx fy g gx gy : ℝ × ℝ → ℝ}
    (hF : ZeroTraceApprox F f fx fy) (hG : ZeroTraceApprox G g gx gy) :
    ZeroTraceGradient (fun p => f p * g p)
      (fun p => fx p * g p + f p * gx p) (fun p => fy p * g p + f p * gy p) :=
  hF.mul_grad_green ⟨hG.smooth, hG.field, hG.horizontal, hG.vertical⟩

/-- The harmonic test polynomial. -/
def harmonic (p : ℝ × ℝ) : ℝ := p.1 ^ 2 - p.2 ^ 2

private def conjugate (p : ℝ × ℝ) : ℝ := 2 * p.1 * p.2
private def testX (p : ℝ × ℝ) : ℝ := 2 * p.1
private def testY (p : ℝ × ℝ) : ℝ := -2 * p.2

private theorem smooth_harmonic : ContDiff ℝ 1 harmonic := by unfold harmonic; fun_prop
private theorem smooth_conjugate : ContDiff ℝ 1 conjugate := by unfold conjugate; fun_prop
private theorem smooth_testX : ContDiff ℝ 1 testX := by unfold testX; fun_prop
private theorem smooth_testY : ContDiff ℝ 1 testY := by unfold testY; fun_prop

private theorem partialX_harmonic (p : ℝ × ℝ) : partialX harmonic p = testX p := by
  have h := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).pow 2).sub
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).pow 2)
  change HasFDerivAt harmonic _ p at h
  rw [partialX, h.fderiv]
  norm_num [testX, smul_eq_mul]

private theorem partialY_harmonic (p : ℝ × ℝ) : partialY harmonic p = testY p := by
  have h := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).pow 2).sub
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).pow 2)
  change HasFDerivAt harmonic _ p at h
  rw [partialY, h.fderiv]
  norm_num [testY, smul_eq_mul]

/-- The harmonic polynomial's gradient has coefficients 2x and −2y. -/
theorem partial_harmonic (p : ℝ × ℝ) :
    partialX harmonic p = 2 * p.1 ∧ partialY harmonic p = -2 * p.2 :=
  ⟨partialX_harmonic p, partialY_harmonic p⟩

private theorem partialX_conjugate (p : ℝ × ℝ) : partialX conjugate p = -testY p := by
  have h := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_mul 2).mul
    (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  change HasFDerivAt conjugate _ p at h
  rw [partialX, h.fderiv]
  norm_num [testY, smul_eq_mul]
  ring

private theorem partialY_conjugate (p : ℝ × ℝ) : partialY conjugate p = testX p := by
  have h := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_mul 2).mul
    (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  change HasFDerivAt conjugate _ p at h
  rw [partialY, h.fderiv]
  norm_num [testX, smul_eq_mul]

private theorem partialX_testX (p : ℝ × ℝ) : partialX testX p = 2 := by
  unfold partialX testX
  rw [((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_mul 2).fderiv]
  norm_num [smul_eq_mul]

private theorem partialY_testX (p : ℝ × ℝ) : partialY testX p = 0 := by
  unfold partialY testX
  rw [((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_mul 2).fderiv]
  norm_num [smul_eq_mul]

private theorem partialX_testY (p : ℝ × ℝ) : partialX testY p = 0 := by
  unfold partialX testY
  rw [((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).const_mul (-2)).fderiv]
  norm_num [smul_eq_mul]

private theorem partialY_testY (p : ℝ × ℝ) : partialY testY p = -2 := by
  unfold partialY testY
  rw [((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).const_mul (-2)).fderiv]
  norm_num [smul_eq_mul]

/-- The negative pairing of a two-component field with the harmonic gradient.
For an integrable divergence and zero boundary flux this equals the
harmonic moment of the divergence. -/
noncomputable def gradientMoment (f g : ℝ × ℝ → ℝ) : ℝ :=
  -(∫ p in square, f p * testX p) - (∫ p in square, g p * testY p)

/-- The divergence moment equals the negative weak pairing with the harmonic gradient. -/
theorem divergence_moment {f fx fy g gx gy : ℝ × ℝ → ℝ}
    (hf : ZeroTraceGradient f fx fy) (hg : ZeroTraceGradient g gx gy) :
    (∫ p in square, (fx p + gy p) * harmonic p) = gradientMoment f g := by
  unfold gradientMoment
  simp_rw [add_mul]
  rw [integral_add (integrable_mul_continuous hf.integrableX smooth_harmonic.continuous)
    (integrable_mul_continuous hg.integrableY smooth_harmonic.continuous),
    hf.greenX harmonic smooth_harmonic, hg.greenY harmonic smooth_harmonic]
  simp_rw [partialX_harmonic, partialY_harmonic, sub_eq_add_neg]

/-- A zero-trace curl-free vector field has zero harmonic divergence moment.
The integration by parts uses the harmonic conjugate 2xy, whose rotated
gradient is the gradient of x² − y². -/
theorem curl_free_moment_zero {f fx fy g gx gy : ℝ × ℝ → ℝ}
    (hf : ZeroTraceGradient f fx fy) (hg : ZeroTraceGradient g gx gy)
    (hcurl : fy =ᵐ[volume.restrict square] gx) :
    (∫ p in square, (fx p + gy p) * harmonic p) = 0 := by
  rw [divergence_moment hf hg, gradientMoment]
  have hF := hf.greenY conjugate smooth_conjugate
  have hG := hg.greenX conjugate smooth_conjugate
  simp_rw [partialY_conjugate] at hF
  simp_rw [partialX_conjugate, mul_neg, integral_neg, neg_neg] at hG
  have hm : (∫ p in square, fy p * conjugate p) = ∫ p in square, gx p * conjugate p :=
    integral_congr_ae (hcurl.mono fun p hp => congrArg (· * conjugate p) hp)
  linarith

/-- The harmonic gradient pairing of a zero-trace curl-free correction is zero. -/
theorem curl_free_gradient_moment_zero {f fx fy g gx gy : ℝ × ℝ → ℝ}
    (hf : ZeroTraceGradient f fx fy) (hg : ZeroTraceGradient g gx gy)
    (hcurl : fy =ᵐ[volume.restrict square] gx) : gradientMoment f g = 0 :=
  (divergence_moment hf hg).symm.trans (curl_free_moment_zero hf hg hcurl)

private theorem pair_sum_of_ae_eq {f a b φ : ℝ × ℝ → ℝ}
    (h : f =ᵐ[volume.restrict square] fun p => a p + b p)
    (ha : IntegrableOn a square) (hb : IntegrableOn b square) (hφ : Continuous φ) :
    (∫ p in square, f p * φ p) =
      (∫ p in square, a p * φ p) + (∫ p in square, b p * φ p) := by
  calc
    _ = ∫ p in square, (a p + b p) * φ p :=
      integral_congr_ae (h.mono fun p hp => congrArg (· * φ p) hp)
    _ = _ := by
      simp_rw [add_mul]
      exact integral_add (integrable_mul_continuous ha hφ) (integrable_mul_continuous hb hφ)

/-- For the weak divergence of the zero-trace stress tensor of a velocity,
the harmonic gradient pairing equals the integrated Hessian contraction.
The mixed term vanishes and the two diagonal coefficients are 2 and −2. -/
theorem stress_gradient_moment {u v xx xy yx yy zx zy f g : ℝ × ℝ → ℝ}
    (huu : ZeroTraceGradient (fun p => u p ^ 2) xx xy)
    (huv : ZeroTraceGradient (fun p => u p * v p) yx yy)
    (hvv : ZeroTraceGradient (fun p => v p ^ 2) zx zy)
    (hf : f =ᵐ[volume.restrict square] fun p => xx p + yy p)
    (hg : g =ᵐ[volume.restrict square] fun p => yx p + zy p) :
    gradientMoment f g =
      2 * ((∫ p in square, u p ^ 2) - (∫ p in square, v p ^ 2)) := by
  rw [gradientMoment, pair_sum_of_ae_eq hf huu.integrableX huv.integrableY smooth_testX.continuous,
    pair_sum_of_ae_eq hg huv.integrableX hvv.integrableY smooth_testY.continuous,
    huu.greenX testX smooth_testX, huv.greenY testX smooth_testX,
    huv.greenX testY smooth_testY, hvv.greenY testY smooth_testY]
  simp_rw [partialX_testX, partialY_testX, partialX_testY, partialY_testY,
    mul_zero, integral_zero, neg_zero, add_zero, zero_add, integral_mul_const]
  ring

/-- For weak derivatives satisfying the product rules for the three stress
entries, incompressibility converts stress divergence to advective convection.
The harmonic moment then depends only on the two component energies. -/
theorem convection_gradient_moment {u v ux uy vx vy : ℝ × ℝ → ℝ}
    (huu : ZeroTraceGradient (fun p => u p ^ 2)
      (fun p => u p * ux p + u p * ux p) (fun p => u p * uy p + u p * uy p))
    (huv : ZeroTraceGradient (fun p => u p * v p)
      (fun p => ux p * v p + u p * vx p) (fun p => uy p * v p + u p * vy p))
    (hvv : ZeroTraceGradient (fun p => v p ^ 2)
      (fun p => v p * vx p + v p * vx p) (fun p => v p * vy p + v p * vy p))
    (hdiv : ∀ᵐ p ∂volume.restrict square, ux p + vy p = 0) :
    gradientMoment (fun p => u p * ux p + v p * uy p) (fun p => u p * vx p + v p * vy p) =
      2 * ((∫ p in square, u p ^ 2) - (∫ p in square, v p ^ 2)) := by
  apply stress_gradient_moment huu huv hvv
  · filter_upwards [hdiv] with p hd
    linear_combination -(u p) * hd
  · filter_upwards [hdiv] with p hd
    linear_combination -(v p) * hd

/-- A continuously differentiable divergence-free no-slip velocity has the
harmonic convection pairing from Appendix A. Its stress derivatives follow
from the product rule and the zero-trace Green identity. -/
theorem smooth_convection_gradient_moment {u v : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hut : VanishesOnSides u) (hvt : VanishesOnSides v)
    (hdiv : ∀ᵐ p ∂volume.restrict square, partialX u p + partialY v p = 0) :
    gradientMoment (fun p => u p * partialX u p + v p * partialY u p)
      (fun p => u p * partialX v p + v p * partialY v p) =
      2 * ((∫ p in square, u p ^ 2) - (∫ p in square, v p ^ 2)) := by
  have huu := zeroTraceGradient_mul_of_vanishes hu hu hut
  have huv := zeroTraceGradient_mul_of_vanishes hu hv hut
  have hvv := zeroTraceGradient_mul_of_vanishes hv hv hvt
  apply convection_gradient_moment _ huv _ hdiv
  · simpa only [pow_two, mul_comm (partialX u _) (u _), mul_comm (partialY u _) (u _)] using huu
  · simpa only [pow_two, mul_comm (partialX v _) (v _), mul_comm (partialY v _) (v _)] using hvv

/-- The convection moment extends to no-slip velocities defined by strong L²
Sobolev approximation. Incompressibility is required of the limit velocity. -/
theorem approx_convection_gradient_moment {U V : ℕ → ℝ × ℝ → ℝ}
    {u v ux uy vx vy : ℝ × ℝ → ℝ}
    (hu : ZeroTraceApprox U u ux uy) (hv : ZeroTraceApprox V v vx vy)
    (hdiv : ∀ᵐ p ∂volume.restrict square, ux p + vy p = 0) :
    gradientMoment (fun p => u p * ux p + v p * uy p) (fun p => u p * vx p + v p * vy p) =
      2 * ((∫ p in square, u p ^ 2) - (∫ p in square, v p ^ 2)) := by
  have huu := hu.mul_green hu
  have huv := hu.mul_green hv
  have hvv := hv.mul_green hv
  apply convection_gradient_moment _ huv _ hdiv
  · simpa only [pow_two, mul_comm (ux _) (u _), mul_comm (uy _) (u _)] using huu
  · simpa only [pow_two, mul_comm (vx _) (v _), mul_comm (vy _) (v _)] using hvv

/-- The integral of the divergence of the convection force against the
harmonic polynomial equals twice the difference of the component energies.
The force components have the indicated zero-trace weak derivatives. -/
theorem convection_divergence_moment {U V : ℕ → ℝ × ℝ → ℝ}
    {u v ux uy vx vy fx fy gx gy : ℝ × ℝ → ℝ}
    (hu : ZeroTraceApprox U u ux uy) (hv : ZeroTraceApprox V v vx vy)
    (hdiv : ∀ᵐ p ∂volume.restrict square, ux p + vy p = 0)
    (hf : ZeroTraceGradient (fun p => u p * ux p + v p * uy p) fx fy)
    (hg : ZeroTraceGradient (fun p => u p * vx p + v p * vy p) gx gy) :
    (∫ p in square, (fx p + gy p) * harmonic p) =
      2 * ((∫ p in square, u p ^ 2) - (∫ p in square, v p ^ 2)) :=
  (divergence_moment hf hg).trans (approx_convection_gradient_moment hu hv hdiv)

end LRISAV.HarmonicMoment
