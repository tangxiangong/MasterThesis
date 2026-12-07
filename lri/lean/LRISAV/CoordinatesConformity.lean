import LRISAV.Coordinates
import LRISAV.HarmonicMoment
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Conformity of the piecewise polynomial tensor space

Cell boundaries have zero volume. The piecewise derivatives are assembled on
disjoint half-open cells, and integration by parts cancels the interface traces.
-/

namespace LRISAV.Coordinates

open MeasureTheory Set Polynomial
open LRISAV.HarmonicMoment
open scoped BigOperators Interval Topology

/-- Lebesgue measure on the closed unit interval. -/
noncomputable def unitMeasure : Measure ℝ := volume.restrict (Icc 0 1)

private instance : IsFiniteMeasure unitMeasure := by
  unfold unitMeasure
  infer_instance

/-- Assemble the derivatives of the piece polynomials on disjoint cells
using the right endpoint convention. -/
noncomputable def brokenDerivative (cells : ℕ) (node : ℕ → ℝ) (p : ℕ → ℝ[X]) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range cells,
    (Ioc (node i) (node (i + 1))).indicator (fun t => (p i).derivative.eval t) x

private theorem brokenDerivative_eval (cells : ℕ) (node : ℕ → ℝ) (hnode : Monotone node)
    (p : ℕ → ℝ[X]) {i : ℕ} (hi : i < cells) {x : ℝ} (hx : x ∈ Ioc (node i) (node (i + 1))) :
    brokenDerivative cells node p x = (p i).derivative.eval x := by
  classical
  rw [brokenDerivative, Finset.sum_eq_single i, indicator_of_mem hx]
  · intro j _ hji
    apply indicator_of_notMem
    intro hj
    rcases lt_or_gt_of_ne hji with hlt | hgt
    · exact (not_lt_of_ge (hj.2.trans (hnode hlt))) hx.1
    · exact (not_lt_of_ge (hx.2.trans (hnode hgt))) hj.1
  · exact fun h => (h (Finset.mem_range.mpr hi)).elim

private theorem polynomial_continuous (p : ℝ[X]) : Continuous p.eval :=
  continuous_iff_continuousAt.mpr fun x => (p.hasDerivAt x).continuousAt

private theorem continuousOn_pieces (node : ℕ → ℝ) (hnode : Monotone node) (cells : ℕ)
    (f : ℝ → ℝ) (p : ℕ → ℝ[X])
    (hp : ∀ i < cells, EqOn f (p i).eval (Icc (node i) (node (i + 1)))) :
    ContinuousOn f (Icc (node 0) (node cells)) := by
  induction cells with
  | zero => simpa only [Icc_self] using continuousOn_singleton f (node 0)
  | succ cells ih =>
    rw [← Icc_union_Icc_eq_Icc (hnode cells.zero_le) (hnode (Nat.le_succ cells))]
    exact (ih (fun i hi => hp i (Nat.lt_succ_of_lt hi))).union_of_isClosed
      ((polynomial_continuous (p cells)).continuousOn.congr (hp cells cells.lt_succ_self))
      isClosed_Icc isClosed_Icc

private theorem hasDerivWithinAt_of_outside_closed {f : ℝ → ℝ} {s : Set ℝ} {d x : ℝ}
    (hs : IsClosed s) (hx : x ∉ s) : HasDerivWithinAt f d s x := by
  exact HasFDerivWithinAt.of_notMem_closure (by rwa [hs.closure_eq])

/-- Matching values and slopes of the piece polynomials on the closed cells
gives a continuously differentiable interval field, including at internal
nodes. The derivative at an outer endpoint is taken within the interval. -/
theorem piecewise_polynomial_c1 (cells : ℕ) (node : ℕ → ℝ) (hnode : Monotone node)
    (f d : ℝ → ℝ) (p : ℕ → ℝ[X])
    (hp : ∀ i < cells, EqOn f (p i).eval (Icc (node i) (node (i + 1))))
    (hd : ∀ i < cells, EqOn d (p i).derivative.eval (Icc (node i) (node (i + 1)))) :
    ContinuousOn d (Icc (node 0) (node cells)) ∧
      ∀ x, HasDerivWithinAt f (d x) (Icc (node 0) (node cells)) x := by
  refine ⟨continuousOn_pieces node hnode cells d _ hd, ?_⟩
  intro x
  induction cells with
  | zero =>
      rw [Icc_self]
      by_cases h : x = node 0
      · subst x
        apply HasFDerivWithinAt.of_not_accPt
        rw [accPt_principal_iff_nhdsWithin]
        simp
      · exact hasDerivWithinAt_of_outside_closed isClosed_singleton (by simpa using h)
  | succ n ih =>
      rw [← Icc_union_Icc_eq_Icc (hnode n.zero_le) (hnode (Nat.le_succ n))]
      refine (ih (fun i hi => hp i (Nat.lt_succ_of_lt hi)) (fun i hi => hd i (Nat.lt_succ_of_lt hi))).union ?_
      by_cases h : x ∈ Icc (node n) (node (n + 1))
      · rw [hd n (Nat.lt_succ_self n) h]
        exact ((p n).hasDerivAt x).hasDerivWithinAt.congr_of_mem (hp n (Nat.lt_succ_self n)) h
      · exact hasDerivWithinAt_of_outside_closed isClosed_Icc h

private theorem memLp_continuousOn_unit {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    MemLp f 2 unitMeasure := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact MemLp.of_bound (hf.aestronglyMeasurable measurableSet_Icc) C
    (ae_restrict_of_forall_mem measurableSet_Icc hC)

/-- Any polynomial pieces agreeing with the same field on their closed cells
have an assembled weak derivative in `L²`. The boundary formula includes
only the two outer endpoint traces. -/
theorem piecewise_polynomial_weak_derivative
    (cells : ℕ) (node : ℕ → ℝ) (hnode : Monotone node)
    (hstart : node 0 = 0) (hstop : node cells = 1)
    (f : ℝ → ℝ) (p : ℕ → ℝ[X])
    (hp : ∀ i < cells, EqOn f (p i).eval (Icc (node i) (node (i + 1)))) :
    let d := brokenDerivative cells node p
    MemLp f 2 unitMeasure ∧ MemLp d 2 unitMeasure ∧
    ∀ (test test' : ℝ → ℝ), (∀ x, HasDerivAt test (test' x) x) → Continuous test' →
      (∫ x in (0 : ℝ)..1, d x * test x) =
        f 1 * test 1 - f 0 * test 0 - (∫ x in (0 : ℝ)..1, f x * test' x) := by
  intro d
  have hfcont : ContinuousOn f (Icc (0 : ℝ) 1) := by
    simpa only [hstart, hstop] using continuousOn_pieces node hnode cells f p hp
  refine ⟨memLp_continuousOn_unit hfcont, ?_, ?_⟩
  · unfold d brokenDerivative
    apply memLp_finset_sum
    intro i _
    exact MemLp.indicator measurableSet_Ioc
      (memLp_continuousOn_unit (polynomial_continuous (p i).derivative).continuousOn)
  · intro test test' ht ht'
    have htcont : Continuous test := continuous_iff_continuousAt.mpr fun x => (ht x).continuousAt
    have hle (i : ℕ) : node i ≤ node (i + 1) := hnode (Nat.le_succ i)
    have hd_eq (i : ℕ) (hi : i < cells) :
        (fun x => (p i).derivative.eval x * test x) =ᵐ[volume.restrict (Ι (node i) (node (i + 1)))]
          (fun x => d x * test x) := by
      rw [uIoc_of_le (hle i)]
      exact ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => by
        change (p i).derivative.eval x * test x = brokenDerivative cells node p x * test x
        rw [brokenDerivative_eval cells node hnode p hi hx]
    have hf_eq (i : ℕ) (hi : i < cells) :
        (fun x => (p i).eval x * test' x) =ᵐ[volume.restrict (Ι (node i) (node (i + 1)))]
          (fun x => f x * test' x) := by
      rw [uIoc_of_le (hle i)]
      exact ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => by
        change (p i).eval x * test' x = f x * test' x
        rw [hp i hi (Ioc_subset_Icc_self hx)]
    have h₁ (i : ℕ) (hi : i < cells) :
        IntervalIntegrable (fun x => d x * test x) volume (node i) (node (i + 1)) :=
      (((polynomial_continuous (p i).derivative).mul htcont).intervalIntegrable _ _).congr_ae (hd_eq i hi)
    have h₂ (i : ℕ) (hi : i < cells) :
        IntervalIntegrable (fun x => f x * test' x) volume (node i) (node (i + 1)) :=
      (((polynomial_continuous (p i)).mul ht').intervalIntegrable _ _).congr_ae (hf_eq i hi)
    have hparts (i : ℕ) (hi : i < cells) :
        ((∫ x in node i..node (i + 1), d x * test x) +
          (∫ x in node i..node (i + 1), f x * test' x)) =
          f (node (i + 1)) * test (node (i + 1)) - f (node i) * test (node i) := by
      rw [← intervalIntegral.integral_congr_ae_restrict (hd_eq i hi),
        ← intervalIntegral.integral_congr_ae_restrict (hf_eq i hi),
        ← intervalIntegral.integral_add
          (((polynomial_continuous (p i).derivative).mul htcont).intervalIntegrable _ _)
          (((polynomial_continuous (p i)).mul ht').intervalIntegrable _ _),
        intervalIntegral.integral_deriv_mul_eq_sub (fun x _ => (p i).hasDerivAt x) (fun x _ => ht x)
          ((polynomial_continuous (p i).derivative).intervalIntegrable _ _) (ht'.intervalIntegrable _ _),
        hp i hi ⟨hle i, le_rfl⟩, hp i hi ⟨le_rfl, hle i⟩]
    have hsum : (∫ x in node 0..node cells, d x * test x) +
        (∫ x in node 0..node cells, f x * test' x) =
        f (node cells) * test (node cells) - f (node 0) * test (node 0) := by
      rw [← intervalIntegral.sum_integral_adjacent_intervals h₁,
        ← intervalIntegral.sum_integral_adjacent_intervals h₂, ← Finset.sum_add_distrib]
      calc
        _ = ∑ i ∈ Finset.range cells,
            (f (node (i + 1)) * test (node (i + 1)) - f (node i) * test (node i)) :=
          Finset.sum_congr rfl fun i hi => hparts i (Finset.mem_range.mp hi)
        _ = _ := by
          let flux := fun i => f (node i) * test (node i)
          change ∑ i ∈ Finset.range cells, (flux (i + 1) - flux i) = flux cells - flux 0
          clear hnode hstart hstop hp hfcont hle hd_eq hf_eq h₁ h₂ hparts
          induction cells with
          | zero => simp
          | succ cells ih => rw [Finset.sum_range_succ, ih]; ring
    rw [hstart, hstop] at hsum
    linarith only [hsum]

/-- A continuous scalar field with zero endpoint traces, square-integrable
weak derivative, and no boundary contribution to integration by parts. -/
structure ZeroTraceIntervalGradient (f d : ℝ → ℝ) : Prop where
  /-- The univariate field is square integrable. -/
  valueLp : MemLp f 2 unitMeasure
  /-- Its weak derivative is square integrable. -/
  derivativeLp : MemLp d 2 unitMeasure
  /-- The assembled field is continuous, including at cell interfaces. -/
  continuous : ContinuousOn f (Icc 0 1)
  /-- The left endpoint trace vanishes. -/
  left : f 0 = 0
  /-- The right endpoint trace vanishes. -/
  right : f 1 = 0
  /-- The weak derivative identity for smooth tests on the interval. -/
  green : ∀ (test test' : ℝ → ℝ), (∀ x, HasDerivAt test (test' x) x) → Continuous test' →
      (∫ x, d x * test x ∂unitMeasure) = -(∫ x, f x * test' x ∂unitMeasure)

private theorem intervalIntegral_eq_unit (f : ℝ → ℝ) :
    (∫ x in (0 : ℝ)..1, f x) = ∫ x, f x ∂unitMeasure := by
  rw [unitMeasure, intervalIntegral.integral_of_le zero_le_one, restrict_Ioc_eq_restrict_Icc]

private theorem clamped_piecewise (cells : ℕ) (node : ℕ → ℝ) (hnode : Monotone node)
    (hstart : node 0 = 0) (hstop : node cells = 1) (f : ℝ → ℝ) (p : ℕ → ℝ[X])
    (hp : ∀ i < cells, EqOn f (p i).eval (Icc (node i) (node (i + 1))))
    (hleft : f 0 = 0) (hright : f 1 = 0) :
    ZeroTraceIntervalGradient f (brokenDerivative cells node p) := by
  obtain ⟨hLp, hdLp, hgreen⟩ :=
    piecewise_polynomial_weak_derivative cells node hnode hstart hstop f p hp
  refine ⟨hLp, hdLp, ?_, hleft, hright, ?_⟩
  · simpa only [hstart, hstop] using continuousOn_pieces node hnode cells f p hp
  · intro test test' ht ht'
    simpa only [intervalIntegral_eq_unit, hleft, hright, zero_mul, sub_self, zero_sub] using
      hgreen test test' ht ht'

private theorem interval_cells_cover (node : ℕ → ℝ) (cells : ℕ) {x : ℝ}
    (hx : x ∈ Ioc (node 0) (node cells)) :
    ∃ i < cells, x ∈ Ioc (node i) (node (i + 1)) := by
  induction cells with
  | zero => exact (not_lt_of_ge hx.2 hx.1).elim
  | succ n ih =>
    by_cases h : x ≤ node n
    · obtain ⟨i, hi, hix⟩ := ih ⟨hx.1, h⟩
      exact ⟨i, Nat.lt_succ_of_lt hi, hix⟩
    · exact ⟨n, Nat.lt_succ_self n, lt_of_not_ge h, hx.2⟩

/-- Matching values and first derivatives on the closed cells, with both
traces clamped at the outer endpoints, give two consecutive weak derivatives
in `L²`. The second is the assembled broken second derivative. -/
theorem clamped_spline_first_second (cells : ℕ) (node : ℕ → ℝ) (hnode : Monotone node)
    (hstart : node 0 = 0) (hstop : node cells = 1) (f d : ℝ → ℝ) (p : ℕ → ℝ[X])
    (hp : ∀ i < cells, EqOn f (p i).eval (Icc (node i) (node (i + 1))))
    (hd : ∀ i < cells, EqOn d (p i).derivative.eval (Icc (node i) (node (i + 1))))
    (hleft : f 0 = 0 ∧ d 0 = 0) (hright : f 1 = 0 ∧ d 1 = 0) :
    ZeroTraceIntervalGradient f d ∧
      ZeroTraceIntervalGradient d (brokenDerivative cells node (fun i => (p i).derivative)) := by
  have hd₁ := clamped_piecewise cells node hnode hstart hstop f p hp hleft.1 hright.1
  have hd₂ := clamped_piecewise cells node hnode hstart hstop d _ hd hleft.2 hright.2
  have hmatch : brokenDerivative cells node p =ᵐ[unitMeasure] d := by
    unfold unitMeasure
    rw [← restrict_Ioc_eq_restrict_Icc]
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => ?_
    have hx' : x ∈ Ioc (node 0) (node cells) := by simpa only [hstart, hstop] using hx
    obtain ⟨i, hi, hix⟩ := interval_cells_cover node cells hx'
    exact (brokenDerivative_eval cells node hnode p hi hix).trans (hd i hi (Ioc_subset_Icc_self hix)).symm
  refine ⟨⟨hd₁.valueLp, hd₂.valueLp, hd₁.continuous, hleft.1, hright.1, ?_⟩, hd₂⟩
  intro test test' ht ht'
  exact (integral_congr_ae (hmatch.mono fun x hx => congrArg (· * test x) hx.symm)).trans
    (hd₁.green test test' ht ht')

/-- A scalar component of a conforming no-slip velocity has an `L²` field
and two `L²` weak derivatives, is continuous on the closed square, and has
zero trace on the four sides. -/
structure ConformingSquareComponent (f fx fy : ℝ × ℝ → ℝ) : Prop where
  /-- Integration by parts identifies the two weak derivatives. -/
  weak : ZeroTraceGradient f fx fy
  /-- The component is square integrable. -/
  valueLp : MemLp f 2 (volume.restrict square)
  /-- Its first weak partial derivative is square integrable. -/
  dxLp : MemLp fx 2 (volume.restrict square)
  /-- Its second weak partial derivative is square integrable. -/
  dyLp : MemLp fy 2 (volume.restrict square)
  /-- The component has no jumps on the closed square. -/
  continuous : ContinuousOn f square
  /-- The component vanishes on all four sides. -/
  trace : VanishesOnSides f

private theorem square_measure_product :
    volume.restrict square = unitMeasure.prod unitMeasure := by
  rw [unitMeasure, Measure.prod_restrict]
  congr 1
  ext p
  constructor
  · exact fun hp => ⟨⟨hp.1.1, hp.2.1⟩, ⟨hp.1.2, hp.2.2⟩⟩
  · exact fun hp => ⟨⟨hp.1.1, hp.2.1⟩, ⟨hp.1.2, hp.2.2⟩⟩

private instance : IsFiniteMeasure (volume.restrict square) := by
  rw [square_measure_product]
  infer_instance

private theorem memLp_product {a b : ℝ → ℝ} (ha : MemLp a 2 unitMeasure)
    (hb : MemLp b 2 unitMeasure) :
    MemLp (fun p : ℝ × ℝ => a p.1 * b p.2) 2 (volume.restrict square) := by
  rw [square_measure_product]
  exact (memLp_two_iff_integrable_sq
    (ha.aestronglyMeasurable.comp_fst.mul hb.aestronglyMeasurable.comp_snd)).mpr
      (by simpa only [Pi.mul_apply, mul_pow] using ha.integrable_sq.mul_prod hb.integrable_sq)

private theorem square_integrable_mul {f φ : ℝ × ℝ → ℝ}
    (hf : IntegrableOn f square) (hφ : Continuous φ) :
    IntegrableOn (fun p => f p * φ p) square := by
  have hk : IsCompact square := isCompact_Icc
  have hm : MeasurableSet square := measurableSet_Icc
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn hφ.continuousOn
  simpa only [mul_comm] using
    hf.bdd_mul' hφ.aestronglyMeasurable (ae_restrict_of_forall_mem hm hC)

private theorem continuous_partial {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (e : ℝ × ℝ) :
    Continuous (fun p => fderiv ℝ φ p e) :=
  (hφ.contDiff_fderiv_apply (m := 0) (by norm_num)).continuous.comp
    (continuous_id.prodMk continuous_const)

/-- A product of two clamped interval factors is conforming on the square.
Fubini and the interval Green identities give the two weak partials. -/
theorem conforming_tensor_product {a a' b b' : ℝ → ℝ}
    (ha : ZeroTraceIntervalGradient a a') (hb : ZeroTraceIntervalGradient b b') :
    ConformingSquareComponent (fun p => a p.1 * b p.2)
      (fun p => a' p.1 * b p.2) (fun p => a p.1 * b' p.2) := by
  have hval := memLp_product ha.valueLp hb.valueLp
  have hdx := memLp_product ha.derivativeLp hb.valueLp
  have hdy := memLp_product ha.valueLp hb.derivativeLp
  have hcont : ContinuousOn (fun p : ℝ × ℝ => a p.1 * b p.2) square :=
    (ha.continuous.comp continuousOn_fst (fun _ hp => ⟨hp.1.1, hp.2.1⟩)).mul
      (hb.continuous.comp continuousOn_snd (fun _ hp => ⟨hp.1.2, hp.2.2⟩))
  have htrace : VanishesOnSides (fun p => a p.1 * b p.2) := by
    exact ⟨fun _ _ => by simp only [ha.left, zero_mul], fun _ _ => by simp only [ha.right, zero_mul],
      fun _ _ => by simp only [hb.left, mul_zero], fun _ _ => by simp only [hb.right, mul_zero]⟩
  refine ⟨⟨hval.integrable (by norm_num), hdx.integrable (by norm_num),
    hdy.integrable (by norm_num), ?_, ?_⟩, hval, hdx, hdy, hcont, htrace⟩
  · intro φ hφ
    have hL := square_integrable_mul (hdx.integrable (by norm_num)) hφ.continuous
    have hR := square_integrable_mul (hval.integrable (by norm_num))
      (show Continuous (partialX φ) from continuous_partial hφ (1, 0))
    unfold IntegrableOn at hL hR
    rw [square_measure_product] at hL hR
    rw [square_measure_product, integral_prod_symm _ hL, integral_prod_symm _ hR, ← integral_neg]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun y => ?_
    have ht (x : ℝ) : HasDerivAt (fun t => φ (t, y)) (partialX φ (x, y)) x := by
      exact (hφ.differentiable le_rfl (x, y)).hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
    have htcont : Continuous (fun x => partialX φ (x, y)) :=
      (continuous_partial hφ (1, 0)).comp (continuous_id.prodMk continuous_const)
    simp only
    simp_rw [show ∀ x, a' x * b y * φ (x, y) = b y * (a' x * φ (x, y)) from fun x => by ring,
      show ∀ x, a x * b y * partialX φ (x, y) = b y * (a x * partialX φ (x, y)) from fun x => by ring,
      integral_const_mul, ha.green _ _ ht htcont, mul_neg]
  · intro φ hφ
    have hL := square_integrable_mul (hdy.integrable (by norm_num)) hφ.continuous
    have hR := square_integrable_mul (hval.integrable (by norm_num))
      (show Continuous (partialY φ) from continuous_partial hφ (0, 1))
    unfold IntegrableOn at hL hR
    rw [square_measure_product] at hL hR
    rw [square_measure_product, integral_prod _ hL, integral_prod _ hR, ← integral_neg]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun x => ?_
    have ht (y : ℝ) : HasDerivAt (fun t => φ (x, t)) (partialY φ (x, y)) y := by
      exact (hφ.differentiable le_rfl (x, y)).hasFDerivAt.comp_hasDerivAt y
        ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
    have htcont : Continuous (fun y => partialY φ (x, y)) :=
      (continuous_partial hφ (0, 1)).comp (continuous_const.prodMk continuous_id)
    simp only
    simp_rw [mul_assoc, integral_const_mul, hb.green _ _ ht htcont, mul_neg]

private theorem conforming_add {f fx fy g gx gy : ℝ × ℝ → ℝ}
    (hf : ConformingSquareComponent f fx fy) (hg : ConformingSquareComponent g gx gy) :
    ConformingSquareComponent (fun p => f p + g p) (fun p => fx p + gx p) (fun p => fy p + gy p) := by
  refine ⟨⟨hf.weak.integrable.add hg.weak.integrable, hf.weak.integrableX.add hg.weak.integrableX,
    hf.weak.integrableY.add hg.weak.integrableY, ?_, ?_⟩,
    hf.valueLp.add hg.valueLp, hf.dxLp.add hg.dxLp, hf.dyLp.add hg.dyLp,
    hf.continuous.add hg.continuous, ?_⟩
  · intro φ hφ
    simp only [add_mul]
    rw [integral_add (square_integrable_mul hf.weak.integrableX hφ.continuous)
      (square_integrable_mul hg.weak.integrableX hφ.continuous),
      integral_add (square_integrable_mul hf.weak.integrable
        (show Continuous (partialX φ) from continuous_partial hφ (1, 0)))
        (square_integrable_mul hg.weak.integrable
          (show Continuous (partialX φ) from continuous_partial hφ (1, 0))),
      hf.weak.greenX φ hφ, hg.weak.greenX φ hφ]
    ring
  · intro φ hφ
    simp only [add_mul]
    rw [integral_add (square_integrable_mul hf.weak.integrableY hφ.continuous)
      (square_integrable_mul hg.weak.integrableY hφ.continuous),
      integral_add (square_integrable_mul hf.weak.integrable
        (show Continuous (partialY φ) from continuous_partial hφ (0, 1)))
        (square_integrable_mul hg.weak.integrable
          (show Continuous (partialY φ) from continuous_partial hφ (0, 1))),
      hf.weak.greenY φ hφ, hg.weak.greenY φ hφ]
    ring
  · exact ⟨fun y hy => by simp only [hf.trace.left y hy, hg.trace.left y hy, add_zero],
      fun y hy => by simp only [hf.trace.right y hy, hg.trace.right y hy, add_zero],
      fun x hx => by simp only [hf.trace.bottom x hx, hg.trace.bottom x hx, add_zero],
      fun x hx => by simp only [hf.trace.top x hx, hg.trace.top x hx, add_zero]⟩

private theorem conforming_const_mul {f fx fy : ℝ × ℝ → ℝ}
    (hf : ConformingSquareComponent f fx fy) (c : ℝ) :
    ConformingSquareComponent (fun p => c * f p) (fun p => c * fx p) (fun p => c * fy p) := by
  refine ⟨⟨hf.weak.integrable.const_mul c, hf.weak.integrableX.const_mul c,
    hf.weak.integrableY.const_mul c, ?_, ?_⟩,
    hf.valueLp.const_mul c, hf.dxLp.const_mul c, hf.dyLp.const_mul c,
    continuousOn_const.mul hf.continuous, ?_⟩
  · intro φ hφ
    simp_rw [mul_assoc, integral_const_mul, hf.weak.greenX φ hφ, mul_neg]
  · intro φ hφ
    simp_rw [mul_assoc, integral_const_mul, hf.weak.greenY φ hφ, mul_neg]
  · exact ⟨fun y hy => by simp only [hf.trace.left y hy, mul_zero],
      fun y hy => by simp only [hf.trace.right y hy, mul_zero],
      fun x hx => by simp only [hf.trace.bottom x hx, mul_zero],
      fun x hx => by simp only [hf.trace.top x hx, mul_zero]⟩

private theorem conforming_sum {ι : Type*} (s : Finset ι) (f fx fy : ι → ℝ × ℝ → ℝ)
    (h : ∀ i ∈ s, ConformingSquareComponent (f i) (fx i) (fy i)) :
    ConformingSquareComponent (fun p => ∑ i ∈ s, f i p)
      (fun p => ∑ i ∈ s, fx i p) (fun p => ∑ i ∈ s, fy i p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨⟨integrable_zero _ _ _, integrable_zero _ _ _, integrable_zero _ _ _,
      fun _ _ => by simp, fun _ _ => by simp⟩,
      MemLp.zero, MemLp.zero, MemLp.zero, continuousOn_const,
      ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using conforming_add (h i (Finset.mem_insert_self i s))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- Each tensor field built from clamped interval factors has square-integrable
weak partials obtained by differentiating its corresponding tensor factor. -/
theorem conforming_tensor_field {ι κ : Type*} [Fintype ι] [Fintype κ] (c : Matrix ι κ ℝ)
    (a a' : ι → ℝ → ℝ) (b b' : κ → ℝ → ℝ)
    (ha : ∀ i, ZeroTraceIntervalGradient (a i) (a' i))
    (hb : ∀ j, ZeroTraceIntervalGradient (b j) (b' j)) :
    ConformingSquareComponent (fun p => tensorField c a b p.1 p.2)
      (fun p => tensorField c a' b p.1 p.2) (fun p => tensorField c a b' p.1 p.2) := by
  unfold tensorField
  refine conforming_sum Finset.univ _ _ _ fun i _ => conforming_sum Finset.univ _ _ _ fun j _ => ?_
  simpa only [mul_assoc] using conforming_const_mul (conforming_tensor_product (ha i) (hb j)) (c i j)

/-- The clamped tensor curl is a no-slip field in `H¹` in the sense of
continuous zero traces and square-integrable weak derivatives. The two
mixed partials in its weak divergence cancel pointwise. -/
theorem conforming_curl_tensor {ι κ : Type*} [Fintype ι] [Fintype κ] (c : Matrix ι κ ℝ)
    (a a' a'' : ι → ℝ → ℝ) (b b' b'' : κ → ℝ → ℝ)
    (ha : ∀ i, ZeroTraceIntervalGradient (a i) (a' i))
    (ha' : ∀ i, ZeroTraceIntervalGradient (a' i) (a'' i))
    (hb : ∀ j, ZeroTraceIntervalGradient (b j) (b' j))
    (hb' : ∀ j, ZeroTraceIntervalGradient (b' j) (b'' j)) :
    let u := fun p : ℝ × ℝ => tensorField c a b' p.1 p.2
    let v := fun p : ℝ × ℝ => -tensorField c a' b p.1 p.2
    let ux := fun p : ℝ × ℝ => tensorField c a' b' p.1 p.2
    let uy := fun p : ℝ × ℝ => tensorField c a b'' p.1 p.2
    let vx := fun p : ℝ × ℝ => -tensorField c a'' b p.1 p.2
    let vy := fun p : ℝ × ℝ => -tensorField c a' b' p.1 p.2
    ConformingSquareComponent u ux uy ∧ ConformingSquareComponent v vx vy ∧ ∀ p, ux p + vy p = 0 := by
  dsimp only
  refine ⟨conforming_tensor_field c a a' b' b'' ha hb', ?_, fun _ => add_neg_cancel _⟩
  simpa only [neg_one_mul] using
    conforming_const_mul (conforming_tensor_field c a' a'' b b' ha' hb) (-1)

/-- The scalar streamfunction derivative bounds transfer to velocity
`L²` and gradient error bounds. An interpolation estimate for the streamfunction
supplies the two hypotheses on the first- and second-derivative errors. -/
theorem curl_interpolation_rates
    (dx dy dxx dxy dyy : ℝ × ℝ → ℝ) (h C₁ C₂ : ℝ)
    (hh : 0 ≤ h) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hxx : MemLp dxx 2 (volume.restrict square))
    (hxy : MemLp dxy 2 (volume.restrict square))
    (hyy : MemLp dyy 2 (volume.restrict square))
    (h₁ : (∫ p in square, dx p ^ 2 + dy p ^ 2) ≤ (C₁ * h ^ 3) ^ 2)
    (h₂ : (∫ p in square, dxx p ^ 2 + dxy p ^ 2 + dyy p ^ 2) ≤ (C₂ * h ^ 2) ^ 2) :
    Real.sqrt (∫ p in square, dy p ^ 2 + (-dx p) ^ 2) ≤ C₁ * h ^ 3 ∧
      Real.sqrt (∫ p in square, dxy p ^ 2 + dyy p ^ 2 + (-dxx p) ^ 2 + (-dxy p) ^ 2)
        ≤ Real.sqrt 2 * C₂ * h ^ 2 := by
  constructor
  · have hform (p : ℝ × ℝ) : dy p ^ 2 + (-dx p) ^ 2 = dx p ^ 2 + dy p ^ 2 := by ring
    simp_rw [hform]
    exact (Real.sqrt_le_sqrt h₁).trans_eq (Real.sqrt_sq (by positivity))
  · have hnorm (p : ℝ × ℝ) :
        dxy p ^ 2 + dyy p ^ 2 + (-dxx p) ^ 2 + (-dxy p) ^ 2 =
          dxy p ^ 2 + dyy p ^ 2 + dxx p ^ 2 + dxy p ^ 2 := by ring
    simp_rw [hnorm]
    have hle :
        (∫ p in square, dxy p ^ 2 + dyy p ^ 2 + dxx p ^ 2 + dxy p ^ 2) ≤
          2 * (∫ p in square, dxx p ^ 2 + dxy p ^ 2 + dyy p ^ 2) := by
      rw [← integral_const_mul]
      apply integral_mono
        (((hxy.integrable_sq.add hyy.integrable_sq).add hxx.integrable_sq).add hxy.integrable_sq)
        (((hxx.integrable_sq.add hxy.integrable_sq).add hyy.integrable_sq).const_mul 2)
      intro p
      change dxy p ^ 2 + dyy p ^ 2 + dxx p ^ 2 + dxy p ^ 2 ≤
        2 * (dxx p ^ 2 + dxy p ^ 2 + dyy p ^ 2)
      nlinarith only [sq_nonneg (dxx p), sq_nonneg (dyy p)]
    calc
      _ ≤ Real.sqrt (2 * (C₂ * h ^ 2) ^ 2) :=
        Real.sqrt_le_sqrt (hle.trans (mul_le_mul_of_nonneg_left h₂ (by norm_num)))
      _ = _ := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity), mul_assoc]

end LRISAV.Coordinates
