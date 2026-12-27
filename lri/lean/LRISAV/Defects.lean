import LRISAV.Consistency
import LRISAV.Step
import LRISAV.Smoothing
import LRISAV.KernelMass
import LRISAV.Mild
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Accumulated consistency of the two LRI-SAV placements. The switched
force rectangle kernel controls the mass error. The fractional graph
estimates use the frozen rectangle bound and integrable time smoothing. -/

namespace LRISAV
open scoped BigOperators
open MeasureTheory Set intervalIntegral

/-- The integration kernel of the last interval has the largest total mass
among equal-length backward lags. The estimate is uniform in the lag. -/
theorem fractional_interval_mass {τ lag ω : ℝ} (hτ : 0 < τ) (hlag : 0 ≤ lag)
    (hω₀ : 0 ≤ ω) (hω₁ : ω < 1) :
    (∫ r in (0 : ℝ)..τ, (lag + τ - r) ^ (-ω)) ≤ τ ^ (1 - ω) / (1 - ω) := by
  have hp : IntervalIntegrable (fun x : ℝ => x ^ (-ω)) volume 0 τ :=
    intervalIntegrable_rpow' (by linarith)
  have hi : IntervalIntegrable (fun r : ℝ => (lag + τ - r) ^ (-ω)) volume 0 τ := by
    have hw : IntervalIntegrable (fun x : ℝ => x ^ (-ω)) volume
        (lag + τ - τ) (lag + τ - 0) := intervalIntegrable_rpow' (by linarith)
    simpa using (hw.comp_sub_left (lag + τ)).symm
  have hj : IntervalIntegrable (fun r : ℝ => (τ - r) ^ (-ω)) volume 0 τ := by
    simpa using (hp.comp_sub_left τ).symm
  calc
    (∫ r in (0 : ℝ)..τ, (lag + τ - r) ^ (-ω))
      ≤ ∫ r in (0 : ℝ)..τ, (τ - r) ^ (-ω) := by
        apply integral_mono_on_of_le_Ioo hτ.le hi hj
        intro r hr
        exact Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hr.2) (by linarith) (by linarith)
    _ = τ ^ (1 - ω) / (1 - ω) := smoothing_integral hω₁

section ForceVariation

variable {H G : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A force increment on a step is bounded by the total variation on the
whole step. The derivative is taken in the ordinary Hilbert-space norm. -/
theorem force_increment_bound (f df : ℝ → H) {t τ r : ℝ} (hr : 0 ≤ r) (hrτ : r ≤ τ)
    (hderiv : ∀ s ∈ Icc t (t + τ), HasDerivWithinAt f (df s) (Icc t (t + τ)) s)
    (hint : IntervalIntegrable df volume t (t + τ)) :
    ‖f (t + r) - f t‖ ≤ ∫ s in t..t + τ, ‖df s‖ := by
  have hi : IntervalIntegrable df volume t (t + r) :=
    hint.mono_set (by
      rw [uIcc_of_le (by linarith : t ≤ t + r), uIcc_of_le (by linarith : t ≤ t + τ)]
      exact Icc_subset_Icc_right (by linarith))
  have hsub : Icc t (t + r) ⊆ Icc t (t + τ) := Icc_subset_Icc_right (by linarith)
  have hlocal : ∀ s ∈ Icc t (t + r), HasDerivWithinAt f (df s) (Icc t (t + r)) s :=
    fun s hs => (hderiv s (hsub hs)).mono hsub
  have eq := integral_eq_sub_of_hasDerivAt_of_le (show t ≤ t + r by linarith)
    (fun s hs => (hlocal s hs).continuousWithinAt)
    (fun s hs => (hlocal s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)) hi
  rw [← eq]
  refine (intervalIntegral.norm_integral_le_integral_norm (by linarith : t ≤ t + r)).trans ?_
  apply integral_mono_interval (le_refl t) (by linarith : t ≤ t + r) (by linarith : t + r ≤ t + τ)
  · exact Filter.Eventually.of_forall fun _ => norm_nonneg _
  · exact hint.norm

/-- The variation part of a propagated defect on a step of length τ.
The time kernel maps unweighted forces into the desired graph or physical
norm. The last spectral endpoint is excluded in the pointwise smoothing
estimate and has measure zero. -/
theorem variation_integral_bound (K : ℝ → H →L[ℝ] G) (f df : ℝ → H)
    {τ t lag ω C : ℝ} (hτ : 0 < τ) (hlag : 0 ≤ lag)
    (hω₀ : 0 ≤ ω) (hω₁ : ω < 1) (hC : 0 ≤ C)
    (hderiv : ∀ s ∈ Icc t (t + τ), HasDerivWithinAt f (df s) (Icc t (t + τ)) s)
    (hint : IntervalIntegrable df volume t (t + τ))
    (hsmooth : ∀ s > 0, ∀ v, ‖K s v‖ ≤ C * s ^ (-ω) * ‖v‖)
    (hinput : IntervalIntegrable (fun r => K (lag + τ - r) (f (t + r) - f t))
        volume 0 τ) :
    ‖∫ r in (0 : ℝ)..τ, K (lag + τ - r) (f (t + r) - f t)‖ ≤
      (C * (τ ^ (1 - ω) / (1 - ω))) * (∫ s in t..t + τ, ‖df s‖) := by
  let V := ∫ s in t..t + τ, ‖df s‖
  have hV : 0 ≤ V := integral_nonneg (by linarith) (fun _ _ => norm_nonneg _)
  have hp : IntervalIntegrable (fun x : ℝ => x ^ (-ω)) volume
      (lag + τ - τ) (lag + τ - 0) := intervalIntegrable_rpow' (by linarith)
  have hc : IntervalIntegrable (fun r : ℝ => (lag + τ - r) ^ (-ω)) volume 0 τ := by
    simpa using (hp.comp_sub_left (lag + τ)).symm
  have hi := (hc.const_mul C).mul_const V
  calc
    _ ≤ ∫ r in (0 : ℝ)..τ, ‖K (lag + τ - r) (f (t + r) - f t)‖ :=
      intervalIntegral.norm_integral_le_integral_norm hτ.le
    _ ≤ ∫ r in (0 : ℝ)..τ, C * (lag + τ - r) ^ (-ω) * V := by
      apply integral_mono_on_of_le_Ioo hτ.le hinput.norm hi
      intro r hr
      refine (hsmooth _ (by linarith [hr.2]) _).trans ?_
      exact mul_le_mul_of_nonneg_left
        (force_increment_bound f df hr.1.le hr.2.le hderiv hint)
        (mul_nonneg hC (Real.rpow_nonneg (by linarith [hr.2]) _))
    _ = (C * (∫ r in (0 : ℝ)..τ, (lag + τ - r) ^ (-ω))) * V := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
    _ ≤ (C * (τ ^ (1 - ω) / (1 - ω))) * V :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (fractional_interval_mass hτ hlag hω₀ hω₁) hC) hV

/-- Positive-time smoothing gives a graph-space representative of the
variation integral. The inclusion J embeds the complete graph space in
the velocity space. Continuity is needed on the open integration
interval, and the singular endpoint needs no graph-valued force trace. -/
theorem variation_integral_lift [CompleteSpace G] (J : G →L[ℝ] H)
    (E : ℝ → H →L[ℝ] H) (K : ℝ → H →L[ℝ] G) (f df : ℝ → H)
    {τ t lag ω C : ℝ} (hτ : 0 < τ) (hlag : 0 ≤ lag)
    (hω₀ : 0 ≤ ω) (hω₁ : ω < 1) (hC : 0 ≤ C)
    (hderiv : ∀ s ∈ Icc t (t + τ), HasDerivWithinAt f (df s) (Icc t (t + τ)) s)
    (hint : IntervalIntegrable df volume t (t + τ))
    (hsmooth : ∀ s > 0, ∀ v, ‖K s v‖ ≤ C * s ^ (-ω) * ‖v‖)
    (hcompat : ∀ s > 0, ∀ v, J (K s v) = E s v)
    (hcont : ContinuousOn (fun r => K (lag + τ - r) (f (t + r) - f t)) (Ioo 0 τ)) :
    let V := fun r => K (lag + τ - r) (f (t + r) - f t)
    IntervalIntegrable V volume 0 τ ∧
    J (∫ r in (0 : ℝ)..τ, V r) =
      (∫ r in (0 : ℝ)..τ, E (lag + τ - r) (f (t + r) - f t)) ∧
    ‖∫ r in (0 : ℝ)..τ, V r‖ ≤
      (C * (τ ^ (1 - ω) / (1 - ω))) * (∫ s in t..t + τ, ‖df s‖) := by
  let V := fun r => K (lag + τ - r) (f (t + r) - f t)
  let D := ∫ s in t..t + τ, ‖df s‖
  let major := fun r : ℝ => C * (lag + τ - r) ^ (-ω) * D
  have hpower : IntervalIntegrable (fun x : ℝ => x ^ (-ω)) volume
      (lag + τ - τ) (lag + τ - 0) := intervalIntegrable_rpow' (by linarith)
  have hbase : IntervalIntegrable (fun r : ℝ => (lag + τ - r) ^ (-ω)) volume 0 τ := by
    simpa using (hpower.comp_sub_left (lag + τ)).symm
  have hmajor : IntervalIntegrable major volume 0 τ := (hbase.const_mul C).mul_const D
  have hintGraph : IntervalIntegrable V volume 0 τ := by
    rw [intervalIntegrable_iff, uIoc_of_le hτ.le, integrableOn_Ioc_iff_integrableOn_Ioo]
    have hi : IntegrableOn major (Ioo 0 τ) :=
      hmajor.1.mono_set Ioo_subset_Ioc_self
    apply hi.mono' (hcont.aestronglyMeasurable measurableSet_Ioo)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with r hr
    refine (hsmooth _ (by linarith [hr.2]) _).trans ?_
    exact mul_le_mul_of_nonneg_left
      (force_increment_bound f df hr.1.le hr.2.le hderiv hint)
      (mul_nonneg hC (Real.rpow_nonneg (by linarith [hr.2]) _))
  refine ⟨hintGraph, ?_, variation_integral_bound K f df hτ hlag hω₀ hω₁ hC hderiv hint hsmooth hintGraph⟩
  rw [← J.intervalIntegral_comp_comm hintGraph]
  apply integral_congr_ae_restrict
  rw [uIoc_of_le hτ.le, ← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with r hr
  exact hcompat _ (by linarith [hr.2]) _

end ForceVariation

section Accumulation

variable {H G : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Apply the Abel estimate from lag order to chronologically indexed force
data, with a separate initial force and sum of forward increments. -/
theorem chronological_abel_bound (K : ℕ → H →ₗ[ℝ] G) (f : ℕ → H) (n : ℕ)
    {C : ℝ} (hC : 0 ≤ C) (hK : ∀ i v, ‖kernelPrefix K i v‖ ≤ C * ‖v‖) :
    ‖∑ i ∈ Finset.range n, K (n - 1 - i) (f i)‖ ≤
      C * (‖f 0‖ + ∑ i ∈ Finset.range (n - 1), ‖f (i + 1) - f i‖) := by
  cases n with
  | zero => simpa using mul_nonneg hC (norm_nonneg (f 0))
  | succ m =>
    simp only [Nat.succ_sub_one]
    have hrev :
        (∑ i ∈ Finset.range (m + 1), K (m - i) (f i)) =
        ∑ i ∈ Finset.range (m + 1), K i (f (m - i)) := by
      rw [← Finset.sum_range_reflect (fun i => K i (f (m - i))) (m + 1)]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Nat.add_sub_cancel]
      have hi' := Finset.mem_range.mp hi
      rw [Nat.sub_sub_self (show i ≤ m by omega)]
    rw [hrev]
    have h := abel_variation_bound K (fun i => f (m - i)) m C hK
    simp only [Nat.sub_self] at h
    refine h.trans_eq ?_
    congr 1
    congr 1
    rw [← Finset.sum_range_reflect (fun i => ‖f (i + 1) - f i‖)]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [show m - i = m - 1 - i + 1 by omega, show m - (i + 1) = m - 1 - i by omega]

/-- Abel summation lifts the frozen-force defect to a graph space
from uniform graph bounds of the kernel prefixes. The unsummed
quadrature kernel may take values only in the physical space. -/
theorem abel_prefix_graph_lift (J : G →L[ℝ] H) (Q : ℕ → H →ₗ[ℝ] H)
    (P : ℕ → H →L[ℝ] G) (f : ℕ → H) (n : ℕ) {C : ℝ}
    (hP : ∀ k v, J (P k v) = kernelPrefix Q k v)
    (hbound : ∀ k v, ‖P k v‖ ≤ C * ‖v‖) :
    ∃ V : G, J V = (∑ i ∈ Finset.range (n + 1), Q i (f i)) ∧
      ‖V‖ ≤ C * (‖f n‖ + ∑ i ∈ Finset.range n, ‖f i - f (i + 1)‖) := by
  refine ⟨P (n + 1) (f n) + ∑ k ∈ Finset.range n, P (k + 1) (f k - f (k + 1)), ?_, ?_⟩
  · simp only [map_add, map_sum, hP]
    exact (abel_sum Q f n).symm
  · rw [mul_add, Finset.mul_sum]
    apply (norm_add_le _ _).trans
    exact add_le_add (hbound _ _) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => hbound _ _))

variable [CompleteSpace H] (f df : ℝ → H) (t : ℕ → ℝ) (n : ℕ)

/-- The sum of the force increments at the ordered grid nodes is bounded
by the integral of the force derivative over the whole grid. -/
theorem nodal_force_variation {τ : ℝ} (hτ : 0 ≤ τ)
    (hstep : ∀ i < n, t (i + 1) = t i + τ)
    (hderiv : ∀ i < n, ∀ s ∈ Icc (t i) (t (i + 1)), HasDerivWithinAt f (df s) (Icc (t i) (t (i + 1))) s)
    (hint : ∀ i < n, IntervalIntegrable df volume (t i) (t (i + 1))) :
    (∑ i ∈ Finset.range n, ‖f (t (i + 1)) - f (t i)‖) ≤
      ∫ s in t 0..t n, ‖df s‖ := by
  rw [← intervalIntegral.sum_integral_adjacent_intervals (f := fun s => ‖df s‖) (a := t)
    (fun i hi => (hint i hi).norm)]
  apply Finset.sum_le_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [hstep i hi']
  apply force_increment_bound f df hτ le_rfl
  · simpa only [← hstep i hi'] using hderiv i hi'
  · simpa only [← hstep i hi'] using hint i hi'

/-- Sum the variation defects over all the mesh intervals using the bound
on one backward lag. The result depends on the total variation, uniformly
in the number of intervals. -/
theorem accumulated_variation_bound (K : ℝ → H →L[ℝ] G) (lag : ℕ → ℝ)
    {τ ω C : ℝ} (hτ : 0 < τ) (hlag : ∀ i < n, 0 ≤ lag i)
    (hω₀ : 0 ≤ ω) (hω₁ : ω < 1) (hC : 0 ≤ C)
    (hstep : ∀ i < n, t (i + 1) = t i + τ)
    (hderiv : ∀ i < n, ∀ s ∈ Icc (t i) (t (i + 1)), HasDerivWithinAt f (df s) (Icc (t i) (t (i + 1))) s)
    (hint : ∀ i < n, IntervalIntegrable df volume (t i) (t (i + 1)))
    (hsmooth : ∀ s > 0, ∀ v, ‖K s v‖ ≤ C * s ^ (-ω) * ‖v‖)
    (hinput : ∀ i < n, IntervalIntegrable
      (fun r => K (lag i + τ - r) (f (t i + r) - f (t i))) volume 0 τ) :
    ‖∑ i ∈ Finset.range n, ∫ r in (0 : ℝ)..τ, K (lag i + τ - r) (f (t i + r) - f (t i))‖ ≤
      (C * (τ ^ (1 - ω) / (1 - ω))) * (∫ s in t 0..t n, ‖df s‖) := by
  rw [← intervalIntegral.sum_integral_adjacent_intervals (f := fun s => ‖df s‖) (a := t)
    (fun i hi => (hint i hi).norm), Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [hstep i hi']
  apply variation_integral_bound K f df hτ (hlag i hi') hω₀ hω₁ hC
  · simpa only [← hstep i hi'] using hderiv i hi'
  · simpa only [← hstep i hi'] using hint i hi'
  · exact hsmooth
  · exact hinput i hi'

/-- Accumulate graph-valued variation integrals through their continuous
inclusion into the physical space. Each lifting follows from smoothing
at positive lags, so the endpoint uses only physical-space force data. -/
theorem accumulated_variation_lift [CompleteSpace G] (J : G →L[ℝ] H)
    (E : ℝ → H →L[ℝ] H) (K : ℝ → H →L[ℝ] G) (lag : ℕ → ℝ)
    {τ ω C : ℝ} (hτ : 0 < τ) (hlag : ∀ i < n, 0 ≤ lag i)
    (hω₀ : 0 ≤ ω) (hω₁ : ω < 1) (hC : 0 ≤ C)
    (hstep : ∀ i < n, t (i + 1) = t i + τ)
    (hderiv : ∀ i < n, ∀ s ∈ Icc (t i) (t (i + 1)),
      HasDerivWithinAt f (df s) (Icc (t i) (t (i + 1))) s)
    (hint : ∀ i < n, IntervalIntegrable df volume (t i) (t (i + 1)))
    (hsmooth : ∀ s > 0, ∀ v, ‖K s v‖ ≤ C * s ^ (-ω) * ‖v‖)
    (hcompat : ∀ s > 0, ∀ v, J (K s v) = E s v)
    (hcont : ∀ i < n,
      ContinuousOn (fun r => K (lag i + τ - r) (f (t i + r) - f (t i))) (Ioo 0 τ)) :
    ∃ V : G, J V =
      (∑ i ∈ Finset.range n,
        ∫ r in (0 : ℝ)..τ, E (lag i + τ - r) (f (t i + r) - f (t i))) ∧
      ‖V‖ ≤ (C * (τ ^ (1 - ω) / (1 - ω))) * (∫ s in t 0..t n, ‖df s‖) := by
  have hlocal (i) (hi : i < n) :=
    variation_integral_lift J E K f df hτ (hlag i hi) hω₀ hω₁ hC
      (by simpa only [← hstep i hi] using hderiv i hi)
      (by simpa only [← hstep i hi] using hint i hi) hsmooth hcompat (hcont i hi)
  refine ⟨∑ i ∈ Finset.range n, ∫ r in (0 : ℝ)..τ, K (lag i + τ - r)
    (f (t i + r) - f (t i)), ?_, ?_⟩
  · rw [map_sum]
    exact Finset.sum_congr rfl fun i hi => (hlocal i (Finset.mem_range.mp hi)).2.1
  · exact accumulated_variation_bound f df t n K lag hτ hlag hω₀ hω₁ hC hstep hderiv hint
      hsmooth (fun i hi => (hlocal i hi).1)

end Accumulation

section Semigroup

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

omit [CompleteSpace H] in
/-- The powers of a single-step linear filter evaluate the semigroup at the
integer multiples of the step. -/
theorem semigroup_linear_power (E : ℝ → H →L[ℝ] H) (τ : ℝ) (hτ : 0 ≤ τ)
    (hzero : E 0 = ContinuousLinearMap.id ℝ H)
    (hadd : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → E (s + t) = (E s).comp (E t))
    (k : ℕ) :
    (E τ).toLinearMap ^ k = (E ((k : ℝ) * τ)).toLinearMap := by
  induction k with
  | zero => simp [hzero]; rfl
  | succ k ih =>
    rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, hadd _ _ (by positivity) hτ]
    rfl

omit [CompleteSpace H] in
/-- Separate the frozen force and its time variation in the exact-input
LRIa defect. The mild equation and the integrated constant-force
semigroup determine the two contributions. -/
theorem lria_mild_defect (E : ℝ → H →L[ℝ] H) (P : H →L[ℝ] H) (f : ℝ → H)
    (U V : H) (t τ : ℝ)
    (exactStep : V = E τ U - (∫ r in (0 : ℝ)..τ, E (τ - r) (f (t + r))))
    (frozenIntegral : (∫ r in (0 : ℝ)..τ, E (τ - r) (f t)) = P (f t))
    (hf : IntervalIntegrable (fun r => E (τ - r) (f (t + r))) volume 0 τ)
    (hc : IntervalIntegrable (fun r => E (τ - r) (f t)) volume 0 τ) :
    V - velocity (E τ U) (E τ (f t)) τ 1 =
      (τ • E τ - P) (f t) - (∫ r in (0 : ℝ)..τ, E (τ - r) (f (t + r) - f t)) := by
  simp only [velocity, mul_one, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply]
  simp_rw [map_sub (E _)]
  rw [intervalIntegral.integral_sub hf hc, frozenIntegral, exactStep]
  abel

/-- Accumulated LRIa consistency. The only norm input for frozen
quadrature is the uniform prefix multiplier bound, and the only input
for the varying force is the positive-time smoothing estimate.
The norm is taken after the bounded graph-weight map W. -/
theorem lria_accumulated_from_mild (E : ℝ → H →L[ℝ] H) (P : H →L[ℝ] H)
    (W : H →L[ℝ] G) (f df : ℝ → H) (U : ℕ → H) (t : ℕ → ℝ) (n : ℕ)
    {τ ω C : ℝ} (hτ : 0 < τ) (hω₀ : 0 ≤ ω) (hω₁ : ω < 1) (hC : 0 ≤ C)
    (hzero : E 0 = ContinuousLinearMap.id ℝ H)
    (hadd : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → E (a + b) = (E a).comp (E b))
    (hstep : ∀ i < n, t (i + 1) = t i + τ)
    (hderiv : ∀ i < n, ∀ s ∈ Icc (t i) (t (i + 1)), HasDerivWithinAt f (df s) (Icc (t i) (t (i + 1))) s)
    (hint : ∀ i < n, IntervalIntegrable df volume (t i) (t (i + 1)))
    (hmild : ∀ i < n, U (i + 1) = E τ (U i) -
      (∫ r in (0 : ℝ)..τ, E (τ - r) (f (t i + r))))
    (hfreeze : ∀ i < n, (∫ r in (0 : ℝ)..τ, E (τ - r) (f (t i))) = P (f (t i)))
    (hf : ∀ i < n, IntervalIntegrable (fun r => E (τ - r) (f (t i + r))) volume 0 τ)
    (hc : ∀ i < n, IntervalIntegrable (fun r => E (τ - r) (f (t i))) volume 0 τ)
    (hprefix : ∀ m v, ‖kernelPrefix (fun k =>
      W.toLinearMap.comp (((E τ).toLinearMap ^ k).comp (τ • E τ - P).toLinearMap)) m v‖ ≤
        τ ^ (1 - ω) * ‖v‖)
    (hsmooth : ∀ s > 0, ∀ v, ‖W (E s v)‖ ≤ C * s ^ (-ω) * ‖v‖) :
    ‖W (∑ i ∈ Finset.range n, ((E τ).toLinearMap ^ (n - 1 - i))
      (U (i + 1) - velocity (E τ (U i)) (E τ (f (t i))) τ 1))‖ ≤
      τ ^ (1 - ω) * (‖f (t 0)‖ + ∫ s in t 0..t n, ‖df s‖) +
        (C * (τ ^ (1 - ω) / (1 - ω))) * (∫ s in t 0..t n, ‖df s‖) := by
  let Q := τ • E τ - P
  let K : ℕ → H →ₗ[ℝ] G := fun k =>
    W.toLinearMap.comp (((E τ).toLinearMap ^ k).comp Q.toLinearMap)
  let lag : ℕ → ℝ := fun i => ((n - 1 - i : ℕ) : ℝ) * τ
  let KW := fun s => W.comp (E s)
  have localInt (i : ℕ) (hi : i < n) :
      IntervalIntegrable (fun r => E (τ - r) (f (t i + r) - f (t i))) volume 0 τ := by
    simpa only [map_sub] using (hf i hi).sub (hc i hi)
  have integrateProp (i : ℕ) (hi : i < n) :
      W (((E τ).toLinearMap ^ (n - 1 - i))
        (∫ r in (0 : ℝ)..τ, E (τ - r) (f (t i + r) - f (t i)))) =
      ∫ r in (0 : ℝ)..τ, KW (lag i + τ - r) (f (t i + r) - f (t i)) := by
    rw [semigroup_linear_power E τ hτ.le hzero hadd]
    change (W.comp (E (lag i))) (∫ r in (0 : ℝ)..τ, E (τ - r) (f (t i + r) - f (t i))) = _
    rw [← (W.comp (E (lag i))).intervalIntegral_comp_comm (localInt i hi)]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hτ.le] at hr
    dsimp only [KW]
    rw [show lag i + τ - r = lag i + (τ - r) by ring, hadd (lag i) _ (by dsimp only [lag]; positivity)
      (sub_nonneg.mpr hr.2)]
    rfl
  have hsplit :
      W (∑ i ∈ Finset.range n, ((E τ).toLinearMap ^ (n - 1 - i))
        (U (i + 1) - velocity (E τ (U i)) (E τ (f (t i))) τ 1)) =
      (∑ i ∈ Finset.range n, K (n - 1 - i) (f (t i))) -
        ∑ i ∈ Finset.range n,
          ∫ r in (0 : ℝ)..τ, KW (lag i + τ - r) (f (t i + r) - f (t i)) := by
    rw [map_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [lria_mild_defect E P f _ _ _ _ (hmild i hi') (hfreeze i hi') (hf i hi') (hc i hi'),
      map_sub, map_sub, integrateProp i hi']
    rfl
  rw [hsplit]
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · have hkernel := chronological_abel_bound K (f ∘ t) n
      (Real.rpow_nonneg hτ.le (1 - ω)) hprefix
    apply hkernel.trans
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hτ.le _)
    apply add_le_add_left
    have hcut := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.sub_le n 1)) (fun i _ _ => norm_nonneg (f (t (i + 1)) - f (t i)))
    exact hcut.trans (nodal_force_variation f df t n hτ.le hstep hderiv hint)
  · apply accumulated_variation_bound f df t n KW lag hτ
      (fun _ _ => by dsimp [lag]; positivity) hω₀ hω₁ hC hstep hderiv hint hsmooth
    intro i hi
    let A := W.comp (E (lag i))
    have hI := localInt i hi
    have hin : IntervalIntegrable (fun r => A (E (τ - r) (f (t i + r) - f (t i))))
        volume 0 τ := ⟨A.integrable_comp hI.1, A.integrable_comp hI.2⟩
    apply hin.congr
    intro r hr
    rw [uIoc_of_le hτ.le] at hr
    dsimp only [KW]
    rw [show lag i + τ - r = lag i + (τ - r) by ring, hadd (lag i) _
      (by dsimp only [lag]; positivity) (sub_nonneg.mpr hr.2)]
    rfl

end Semigroup

section FilteredDefects

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A sequence smoothed by at least one time step has a bounded weakly
singular convolution, uniformly in the number of nodes for fixed final
time. The amplitude τ^p is preserved. -/
theorem smoothed_force_sum (F : ℕ → G) (n : ℕ) {τ C β p : ℝ}
    (hτ : 0 < τ) (hC : 0 ≤ C) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hF : ∀ i < n, ‖F i‖ ≤ C * ((((n - 1 - i : ℕ) : ℝ) + 1) * τ) ^ (-β) * τ ^ p) :
    ‖τ • (∑ i ∈ Finset.range n, F i)‖ ≤
      C * (((n : ℝ) * τ) ^ (1 - β) / (1 - β)) * τ ^ p := by
  rw [norm_smul, Real.norm_of_nonneg hτ.le]
  calc
    _ ≤ τ * (∑ i ∈ Finset.range n, ‖F i‖) :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) hτ.le
    _ ≤ ∑ i ∈ Finset.range n, weakSingularKernel τ C β (n - 1 - i) * τ ^ p := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have h := mul_le_mul_of_nonneg_left (hF i (Finset.mem_range.mp hi)) hτ.le
      convert h using 1
      unfold weakSingularKernel
      ring
    _ = (∑ i ∈ Finset.range n, weakSingularKernel τ C β i) * τ ^ p := by
      rw [← Finset.sum_mul, Finset.sum_range_reflect]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (weak_singular_kernel_mass hτ hC hβ₀ hβ₁ n) (Real.rpow_nonneg hτ.le _)

/-- The raw LRIb defect is the LRIa defect plus the change in the
evaluation of the force. -/
theorem lrib_defect_relation (w v f g : H) (E : H →ₗ[ℝ] H) (τ : ℝ) :
    v - velocity w g τ 1 = (v - velocity w (E f) τ 1) + τ • (g - E f) := by
  simp only [velocity, mul_one, smul_sub]
  abel

/-- The raw one-step LRIb error for exact input is bounded by the step
times the sum of the two force bounds. This uses only physical-space
contractivity along the mild integral. -/
theorem lrib_raw_defect_from_mild (E : ℝ → H →L[ℝ] H) (f : ℝ → H) (u v g : H)
    {τ t M₁ M₂ : ℝ} (hτ : 0 ≤ τ)
    (exactStep : v = E τ u - (∫ r in (0 : ℝ)..τ, E (τ - r) (f (t + r))))
    (contractive : ∀ s ≥ 0, ∀ x, ‖E s x‖ ≤ ‖x‖)
    (hforce : ∀ r ∈ Icc 0 τ, ‖f (t + r)‖ ≤ M₁) (hfiltered : ‖g‖ ≤ M₂) :
    ‖v - velocity (E τ u) g τ 1‖ ≤ (M₁ + M₂) * τ := by
  have heq : v - velocity (E τ u) g τ 1 =
      τ • g - (∫ r in (0 : ℝ)..τ, E (τ - r) (f (t + r))) := by
    rw [exactStep, velocity, mul_one]
    abel
  rw [heq]
  calc
    _ ≤ ‖τ • g‖ + ‖∫ r in (0 : ℝ)..τ, E (τ - r) (f (t + r))‖ := norm_sub_le _ _
    _ ≤ τ * M₂ + M₁ * τ := by
      apply add_le_add
      · rw [norm_smul, Real.norm_of_nonneg hτ]
        exact mul_le_mul_of_nonneg_left hfiltered hτ
      · simpa only [sub_zero, abs_of_nonneg hτ] using
          (norm_integral_le_of_norm_le_const (a := 0) (b := τ)
            (f := fun r => E (τ - r) (f (t + r)))
            (fun r hr => by
              rw [uIoc_of_le hτ] at hr
              exact (contractive _ (sub_nonneg.mpr hr.2) _).trans (hforce r (Ioc_subset_Icc_self hr))))
    _ = _ := by ring

/-- The contribution of the frozen-force change in LRIb, in lag order.
The filter is applied once before the lag powers, in addition to the
filter increment in the force. -/
def lribFrozenKernel (E : H →ₗ[ℝ] H) (W : H →ₗ[ℝ] G) (τ : ℝ) (k : ℕ) :
    H →ₗ[ℝ] G :=
  τ • W.comp ((E ^ k).comp (E.comp (LinearMap.id - E)))

/-- The exact LRIb split into the filtered LRIa defect, the geometric
filter increment against the frozen force, and the change in convection.
Here R contains the exact-input LRIa defects. -/
theorem accumulated_lrib_split (E : H →ₗ[ℝ] H) (W : H →ₗ[ℝ] G)
    (R f g : ℕ → H) (τ : ℝ) (n : ℕ) :
    W (∑ i ∈ Finset.range n, (E ^ (n - 1 - i)) (E (R i + τ • (g i - E (f i))))) =
      W (E (∑ i ∈ Finset.range n, (E ^ (n - 1 - i)) (R i))) +
      (∑ i ∈ Finset.range n, lribFrozenKernel E W τ (n - 1 - i) (f i)) +
      τ • (∑ i ∈ Finset.range n, W ((E ^ (n - 1 - i)) (E (g i - f i)))) := by
  simp only [map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hcomm (k : ℕ) (v : H) : (E ^ k) (E v) = E ((E ^ k) v) := by
    rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply]
  simp only [map_add, map_smul, map_sub, lribFrozenKernel, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, ← hcomm, smul_sub]
  abel

/-- Accumulated LRIb consistency from LRIa consistency and the two
additional force contributions. The parameter ω is the exponent of the
frozen-force prefix and β is the smoothing exponent used for the
convection difference. In the physical norm p = 1 and β = 1/2. In the
fractional norm p = 1/2 and β is the fraction defining the norm. -/
theorem lrib_accumulated_from_lria (E : H →ₗ[ℝ] H) (W : H →ₗ[ℝ] G)
    (R f g : ℕ → H) (n : ℕ) {τ ω β p C A : ℝ} (hτ : 0 < τ) (hC : 0 ≤ C)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hcontractive : ∀ v, ‖W (E v)‖ ≤ ‖W v‖)
    (hprefix : ∀ k v, ‖kernelPrefix (lribFrozenKernel E W τ) k v‖ ≤ τ ^ (1 - ω) * ‖v‖)
    (hA : ‖W (∑ i ∈ Finset.range n, (E ^ (n - 1 - i)) (R i))‖ ≤ A)
    (hF : ∀ i < n, ‖W ((E ^ (n - 1 - i)) (E (g i - f i)))‖ ≤
      C * ((((n - 1 - i : ℕ) : ℝ) + 1) * τ) ^ (-β) * τ ^ p) :
    ‖W (∑ i ∈ Finset.range n, (E ^ (n - 1 - i)) (E (R i + τ • (g i - E (f i)))))‖ ≤
      A + τ ^ (1 - ω) * (‖f 0‖ + ∑ i ∈ Finset.range (n - 1), ‖f (i + 1) - f i‖) +
      C * (((n : ℝ) * τ) ^ (1 - β) / (1 - β)) * τ ^ p := by
  rw [accumulated_lrib_split]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · apply (norm_add_le _ _).trans
    exact add_le_add ((hcontractive _).trans hA)
      (chronological_abel_bound _ _ _ (Real.rpow_nonneg hτ.le _) hprefix)
  · exact smoothed_force_sum _ n hτ hC hβ₀ hβ₁ hF

end FilteredDefects

section DiagonalSemigroup

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype ι]

/-- The finite Stokes semigroup starts at the identity. -/
theorem diagonalHeat_zero (b : OrthonormalBasis ι ℝ H) (μ : ι → ℝ) :
    spectralFlow b μ 0 = ContinuousLinearMap.id ℝ H := by
  ext v
  apply b.repr.injective
  ext i
  simp [spectralFlow]

/-- Time addition composes the finite Stokes semigroup. -/
theorem diagonalHeat_add (b : OrthonormalBasis ι ℝ H) (μ : ι → ℝ) (s t : ℝ) :
    spectralFlow b μ (s + t) = (spectralFlow b μ s).comp (spectralFlow b μ t) := by
  ext v
  apply b.repr.injective
  ext i
  simp only [spectralFlow, spectralOperator_apply, multiplier_repr, ContinuousLinearMap.comp_apply]
  rw [add_mul, neg_add, Real.exp_add, mul_assoc]

/-- The pointwise coordinate of the k-th power of a diagonal map. -/
theorem diagonalMap_power_repr (b : OrthonormalBasis ι ℝ H) (m : ι → ℝ) (k : ℕ)
    (v : H) (i : ι) :
    b.repr (((spectralOperator b m).toLinearMap ^ k) v) i = m i ^ k * b.repr v i := by
  induction k with
  | zero => simp only [pow_zero, Module.End.one_apply, one_mul]
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, pow_succ']
    change b.repr (spectralOperator b m (((spectralOperator b m).toLinearMap ^ k) v)) i = _
    rw [spectralOperator_apply, multiplier_repr, ih, mul_assoc]

/-- The exact time integral of a frozen exponential mode gives the
constant-force quadrature weight. -/
theorem frozen_mode_integral {τ μ : ℝ} (hμ : 0 < μ) :
    (∫ r in (0 : ℝ)..τ, Real.exp (-((τ - r) * μ))) = (1 - Real.exp (-(τ * μ))) / μ := by
  have hder (r : ℝ) :
      HasDerivAt (fun r => Real.exp (-((τ - r) * μ)) / μ)
        (Real.exp (-((τ - r) * μ))) r := by
    have hd := (Real.hasDerivAt_exp (-((τ - r) * μ))).comp r
      ((((hasDerivAt_const r τ).sub (hasDerivAt_id r)).mul_const μ).neg)
    convert hd.div_const μ using 1
    simp only [zero_sub, neg_mul, one_mul, neg_neg]
    field_simp
  have hcont : Continuous (fun r => Real.exp (-((τ - r) * μ))) := by fun_prop
  rw [integral_eq_sub_of_hasDerivAt (fun r _ => hder r) (hcont.intervalIntegrable 0 τ)]
  simp only [sub_self, zero_mul, neg_zero, Real.exp_zero, sub_zero]
  ring

private theorem represented_sum (b : OrthonormalBasis ι ℝ H) {α : Type*}
    (p : Finset α) (x : α → H) (i : ι) :
    b.repr (∑ k ∈ p, x k) i = ∑ k ∈ p, b.repr (x k) i := by
  let ev := (PiLp.projₗ 2 (fun _ : ι => ℝ) i).comp b.repr.toLinearEquiv.toLinearMap
  exact map_sum ev x p

/-- Lift the frozen-force rectangle bounds to the discrete Stokes graph
norm by applying them to each mode. -/
theorem diagonal_lria_prefix_bound (b : OrthonormalBasis ι ℝ H) (μ : ι → ℝ)
    (hμ : ∀ i, 0 < μ i) {τ ω : ℝ} (hτ : 0 < τ) (hω₀ : 0 ≤ ω) (hω₁ : ω ≤ 1)
    (n : ℕ) (v : H) :
    ‖kernelPrefix (fun k =>
        (spectralOperator b (fun i => μ i ^ ω)).toLinearMap.comp
          (((spectralFlow b μ τ).toLinearMap ^ k).comp
            (τ • spectralFlow b μ τ -
              spectralOperator b (fun i => (1 - Real.exp (-(τ * μ i))) / μ i)).toLinearMap)) n v‖ ≤
      τ ^ (1 - ω) * ‖v‖ := by
  let M := fun i => μ i ^ ω * frozenRectangleError τ (μ i) n
  have heq :
      (kernelPrefix (fun k =>
        (spectralOperator b (fun i => μ i ^ ω)).toLinearMap.comp
          (((spectralFlow b μ τ).toLinearMap ^ k).comp
            (τ • spectralFlow b μ τ -
              spectralOperator b (fun i => (1 - Real.exp (-(τ * μ i))) / μ i)).toLinearMap)) n) v =
        spectralMultiplier b M v := by
    apply b.repr.injective
    ext i
    simp only [kernelPrefix, LinearMap.sum_apply, represented_sum, LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe, spectralFlow, spectralOperator_apply, multiplier_repr,
      diagonalMap_power_repr, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      map_sub, PiLp.sub_apply, map_smul, PiLp.smul_apply, smul_eq_mul]
    calc
      _ = μ i ^ ω * (∑ k ∈ Finset.range n, Real.exp (-(τ * μ i)) ^ k *
          (τ * Real.exp (-(τ * μ i)) - (1 - Real.exp (-(τ * μ i))) / μ i)) * b.repr v i := by
        rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = _ := rfl
  rw [heq]
  apply multiplier_bound b M v _ (Real.rpow_nonneg hτ.le _)
  intro i
  rw [abs_mul, show M i = _ from rfl, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (hμ i).le _)]
  exact mul_le_mul_of_nonneg_right (frozen_rectangle_weighted_bound hτ (hμ i) hω₀ hω₁ n) (abs_nonneg _)

/-- The LRIb frozen increment prefix is bounded by one positive-time
smoothing step times the step length. This lifts its telescoping
geometric series to the finite Galerkin norm. -/
theorem diagonal_lrib_prefix_bound (b : OrthonormalBasis ι ℝ H) (μ : ι → ℝ)
    (hμ : ∀ i, 0 < μ i) {τ ω : ℝ} (hτ : 0 < τ) (hω₀ : 0 ≤ ω) (hω₁ : ω ≤ 1)
    (n : ℕ) (v : H) :
    ‖kernelPrefix (lribFrozenKernel (spectralFlow b μ τ).toLinearMap
        (spectralOperator b (fun i => μ i ^ ω)).toLinearMap τ) n v‖ ≤
      τ ^ (1 - ω) * ‖v‖ := by
  let m := fun i => Real.exp (-(τ * μ i))
  have hm (i : ι) : 0 ≤ m i := (Real.exp_pos _).le
  have hm₁ (i : ι) : m i ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos hτ (hμ i)).le)
  let M := fun i => μ i ^ ω * (τ * m i * (1 - m i ^ n))
  have heq :
      kernelPrefix (lribFrozenKernel (spectralFlow b μ τ).toLinearMap
          (spectralOperator b (fun i => μ i ^ ω)).toLinearMap τ) n v =
        spectralMultiplier b M v := by
    apply b.repr.injective
    ext i
    simp only [kernelPrefix, LinearMap.sum_apply, represented_sum, lribFrozenKernel,
      LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      ContinuousLinearMap.coe_coe, spectralFlow, spectralOperator_apply, multiplier_repr,
      diagonalMap_power_repr, map_sub, PiLp.sub_apply, map_smul, PiLp.smul_apply, smul_eq_mul]
    calc
      _ = (∑ k ∈ Finset.range n, τ * m i ^ (k + 1) * (1 - m i)) *
          (μ i ^ ω * b.repr v i) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        rw [pow_succ]
        ring
      _ = _ := by rw [lrib_kernel_identity]; simp only [M]; ring
  rw [heq]
  apply multiplier_bound b M v _ (Real.rpow_nonneg hτ.le _)
  intro i
  have hp₀ : 0 ≤ 1 - m i ^ n := sub_nonneg.mpr (pow_le_one₀ (hm i) (hm₁ i))
  have hp₁ : 1 - m i ^ n ≤ 1 := sub_le_self _ (pow_nonneg (hm i) _)
  rw [abs_mul, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hμ i).le _)
    (mul_nonneg (mul_nonneg hτ.le (hm i)) hp₀))]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  calc
    M i = τ * (μ i ^ ω * m i) * (1 - m i ^ n) := by simp only [M]; ring
    _ ≤ τ * (μ i ^ ω * m i) * 1 := mul_le_mul_of_nonneg_left hp₁
      (mul_nonneg hτ.le (mul_nonneg (Real.rpow_nonneg (hμ i).le _) (hm i)))
    _ ≤ τ * (τ ^ (-ω)) := by
      rw [mul_one]
      apply mul_le_mul_of_nonneg_left _ hτ.le
      have h := spectral_decay (mul_pos hτ (hμ i)) hω₀ hω₁
      rw [Real.mul_rpow hτ.le (hμ i).le, mul_assoc,
        ← le_div_iff₀' (Real.rpow_pos_of_pos hτ _)] at h
      simpa [m, Real.rpow_neg hτ.le, one_div] using h
    _ = τ ^ (1 - ω) := by
      rw [Real.rpow_sub hτ, Real.rpow_one, Real.rpow_neg hτ.le, div_eq_mul_inv]

private noncomputable def diagonalRingHom (b : OrthonormalBasis ι ℝ H) :
    (ι → ℝ) →+* (H →L[ℝ] H) where
  toFun := spectralOperator b
  map_one' := by
    ext v
    apply b.repr.injective
    ext i
    simp
  map_mul' x y := by
    ext v
    apply b.repr.injective
    ext i
    simp [ContinuousLinearMap.mul_apply, mul_assoc]
  map_zero' := by
    ext v
    apply b.repr.injective
    ext i
    simp
  map_add' x y := by
    ext v
    apply b.repr.injective
    ext i
    simp [add_mul]

private noncomputable def diagonalOperatorMap (b : OrthonormalBasis ι ℝ H) :
    (ι → ℝ) →L[ℝ] (H →L[ℝ] H) := by
  let L : (ι → ℝ) →ₗ[ℝ] (H →L[ℝ] H) := {
    __ := (diagonalRingHom b).toAddHom
    map_smul' := by
      intro a v
      ext x
      apply b.repr.injective
      ext i
      change b.repr (spectralOperator b (a • v) x) i = b.repr (a • spectralOperator b v x) i
      simp [mul_assoc]
  }
  exact ⟨L, L.continuous_of_finiteDimensional⟩

private theorem diagonalRingHom_continuous (b : OrthonormalBasis ι ℝ H) :
    Continuous (diagonalRingHom b) :=
  (diagonalOperatorMap b).continuous

private theorem switched_rectangle_hasDerivAt {τ μ : ℝ} (hμ : 0 < μ)
    (m : ℕ) (r : ℝ) :
    HasDerivAt (switchedRectangleError τ μ m)
      (Real.exp (-((((m : ℝ) + 1) * τ - r) * μ))) r := by
  have hd := (Real.hasDerivAt_exp (-((τ - r) * μ))).comp r
    ((((hasDerivAt_const r τ).sub (hasDerivAt_id r)).mul_const μ).neg)
  have hd' := (((hd.const_sub 1).div_const μ).const_mul
    (Real.exp (-(τ * μ)) ^ m)).const_sub (frozenRectangleError τ μ m)
  convert hd' using 1
  simp only [zero_sub, neg_mul, one_mul, neg_neg, ← Real.exp_nat_mul]
  rw [show Real.exp (-(((↑m + 1) * τ - r) * μ)) =
    Real.exp (↑m * -(τ * μ)) * Real.exp (-((τ - r) * μ)) by
      rw [← Real.exp_add]; congr 1; ring]
  field_simp

private noncomputable def switchedRectangleOperator (b : OrthonormalBasis ι ℝ H)
    (μ : ι → ℝ) (τ : ℝ) (m : ℕ) (r : ℝ) : H →L[ℝ] H :=
  spectralOperator b (fun i => switchedRectangleError τ (μ i) m r)

private theorem switched_operator_hasDerivAt (b : OrthonormalBasis ι ℝ H) (μ : ι → ℝ)
    (hμ : ∀ i, 0 < μ i) (τ : ℝ) (m : ℕ) (r : ℝ) :
    HasDerivAt (switchedRectangleOperator b μ τ m)
      (spectralFlow b μ (((m : ℝ) + 1) * τ - r)) r := by
  have h : HasDerivAt (fun s i => switchedRectangleError τ (μ i) m s)
      (fun i => Real.exp (-((((m : ℝ) + 1) * τ - r) * μ i))) r :=
    hasDerivAt_pi.mpr (fun i => switched_rectangle_hasDerivAt (hμ i) m r)
  exact (diagonalOperatorMap b).hasFDerivAt.comp_hasDerivAt r h

private theorem switched_operator_bound (b : OrthonormalBasis ι ℝ H)
    (μ : ι → ℝ) (hμ : ∀ i, 0 < μ i) {τ : ℝ} (hτ : 0 < τ) (m : ℕ)
    {r : ℝ} (hr : r ∈ Icc 0 τ) (v : H) :
    ‖switchedRectangleOperator b μ τ m r v‖ ≤ τ * ‖v‖ := by
  simpa only [switchedRectangleOperator, spectralOperator_apply] using multiplier_bound b
    (fun i => switchedRectangleError τ (μ i) m r) v τ hτ.le (fun i => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (switched_rectangle_bound hτ (hμ i) hr.1 hr.2 m)
        (abs_nonneg _))

variable [CompleteSpace H]

omit [CompleteSpace H] in
/-- The eigen-coordinate filter is the bounded-operator exponential of
the diagonalized generator. -/
theorem diagonalHeat_eq_exp (b : OrthonormalBasis ι ℝ H) (μ : ι → ℝ) (t : ℝ) :
    spectralFlow b μ t = NormedSpace.exp ℝ ((-t) • spectralOperator b μ) := by
  have hs : diagonalRingHom b ((-t) • μ) = (-t) • spectralOperator b μ := by
    ext x
    apply b.repr.injective
    ext i
    change b.repr (spectralOperator b ((-t) • μ) x) i = b.repr ((-t) • spectralOperator b μ x) i
    simp [mul_assoc]
  rw [← hs, ← NormedSpace.map_exp ℝ (diagonalRingHom b) (diagonalRingHom_continuous b)]
  ext x
  apply b.repr.injective
  ext i
  change b.repr (spectralFlow b μ t x) i = b.repr (spectralOperator b _ x) i
  simp only [spectralFlow, spectralOperator_apply, multiplier_repr, Pi.coe_exp, ← Real.exp_eq_exp_ℝ,
    Pi.smul_apply, smul_eq_mul, neg_mul]

omit [CompleteSpace H] in
/-- The finite Stokes semigroup is continuous in time in the operator norm. -/
theorem continuous_diagonalHeat (b : OrthonormalBasis ι ℝ H) (μ : ι → ℝ) :
    Continuous (spectralFlow b μ) := by
  have h : Continuous (fun t : ℝ => fun i : ι => Real.exp (-(t * μ i))) := by
    apply continuous_pi
    intro i
    fun_prop
  exact (diagonalRingHom_continuous b).comp h

/-- The exact constant-force convolution for the diagonal finite Stokes
semigroup, in the same coordinates used to prove the prefix estimates. -/
theorem diagonal_frozen_integral (b : OrthonormalBasis ι ℝ H) (μ : ι → ℝ)
    (hμ : ∀ i, 0 < μ i) (τ : ℝ) (v : H) :
    (∫ r in (0 : ℝ)..τ, spectralFlow b μ (τ - r) v) =
      spectralOperator b (fun i => (1 - Real.exp (-(τ * μ i))) / μ i) v := by
  apply b.repr.injective
  ext i
  let ev : H →L[ℝ] ℝ := (PiLp.proj 2 (fun _ : ι => ℝ) i).comp
    b.repr.toContinuousLinearEquiv.toContinuousLinearMap
  change ev (∫ r in (0 : ℝ)..τ, spectralFlow b μ (τ - r) v) = ev _
  have hc : Continuous (fun r => spectralFlow b μ (τ - r) v) :=
    ((continuous_diagonalHeat b μ).comp (continuous_const.sub continuous_id)).clm_apply continuous_const
  rw [← ev.intervalIntegral_comp_comm (hc.intervalIntegrable 0 τ)]
  change (∫ r in (0 : ℝ)..τ, b.repr (spectralFlow b μ (τ - r) v) i) =
    b.repr (spectralOperator b (fun j => (1 - Real.exp (-(τ * μ j))) / μ j) v) i
  simp only [spectralFlow, spectralOperator_apply, multiplier_repr]
  rw [intervalIntegral.integral_mul_const, frozen_mode_integral (hμ i)]

/-- The exact Galerkin differential equation implies the normalized
step integral used in the two consistency estimates. -/
theorem diagonal_mild_step (b : OrthonormalBasis ι ℝ H) (μ : ι → ℝ)
    (f U : ℝ → H) {t τ : ℝ} (hτ : 0 ≤ τ) (hf : ContinuousOn f (Icc t (t + τ)))
    (hU : ∀ s ∈ Icc t (t + τ),
      HasDerivWithinAt U (-spectralOperator b μ (U s) - f s) (Icc t (t + τ)) s) :
    U (t + τ) = spectralFlow b μ τ (U t) -
      (∫ r in (0 : ℝ)..τ, spectralFlow b μ (τ - r) (f (t + r))) := by
  have hx := mild_galerkin (spectralOperator b μ) f U (show t ≤ t + τ by linarith) hf hU
  rw [hx, show t - (t + τ) = -τ by ring, ← diagonalHeat_eq_exp]
  congr 1
  have hshift := intervalIntegral.integral_comp_add_right (a := 0) (b := τ)
    (f := fun s => NormedSpace.exp ℝ ((s - (t + τ)) • spectralOperator b μ) (f s)) t
  rw [zero_add, add_comm τ t] at hshift
  rw [← hshift]
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only []
  rw [show r + t - (t + τ) = -(τ - r) by ring, ← diagonalHeat_eq_exp, add_comm r t]

private theorem switched_rectangle_interval (b : OrthonormalBasis ι ℝ H) (μ : ι → ℝ)
    (hμ : ∀ i, 0 < μ i) {τ : ℝ} (hτ : 0 < τ) (m : ℕ) (f df : ℝ → H)
    (hf : ∀ r ∈ Icc 0 τ, HasDerivWithinAt f (df r) (Icc 0 τ) r)
    (hint : IntervalIntegrable df volume 0 τ) :
    let K := fun m => spectralOperator b (fun i => frozenRectangleError τ (μ i) m)
    let D := switchedRectangleOperator b μ τ m
    let E := fun r => spectralFlow b μ (((m : ℝ) + 1) * τ - r)
    τ • E 0 (f 0) - (∫ r in (0 : ℝ)..τ, E r (f r)) =
      K (m + 1) (f 0) - K m (f τ) + (∫ r in (0 : ℝ)..τ, D r (df r)) ∧
    ‖∫ r in (0 : ℝ)..τ, D r (df r)‖ ≤ τ * (∫ r in (0 : ℝ)..τ, ‖df r‖) := by
  let K := fun m => spectralOperator b (fun i => frozenRectangleError τ (μ i) m)
  let D := switchedRectangleOperator b μ τ m
  let E := fun r => spectralFlow b μ (((m : ℝ) + 1) * τ - r)
  dsimp only
  have hd (r) : HasDerivAt D (E r) r :=
    switched_operator_hasDerivAt b μ hμ τ m r
  have hcD : Continuous D := continuous_iff_continuousAt.mpr (fun r => (hd r).continuousAt)
  have hcE : Continuous E :=
    (continuous_diagonalHeat b μ).comp (continuous_const.sub continuous_id)
  have hcF : ContinuousOn f (Icc 0 τ) := fun r hr => (hf r hr).continuousWithinAt
  have hiE : IntervalIntegrable (fun r => E r (f r)) volume 0 τ :=
    (hcE.continuousOn.clm_apply hcF).intervalIntegrable_of_Icc hτ.le
  have hbound (r) (hr : r ∈ Icc 0 τ) : ‖D r (df r)‖ ≤ τ * ‖df r‖ :=
    switched_operator_bound b μ hμ hτ m hr (df r)
  have hmajor := hint.norm.const_mul τ
  have hiD : IntervalIntegrable (fun r => D r (df r)) volume 0 τ := by
    rw [intervalIntegrable_iff, uIoc_of_le hτ.le]
    apply hmajor.1.mono'
    · exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        (hcD.aestronglyMeasurable.prodMk hint.1.aestronglyMeasurable)
    · exact (ae_restrict_mem measurableSet_Ioc).mono (fun r hr =>
        hbound r ⟨hr.1.le, hr.2⟩)
  have hparts : (∫ r in (0 : ℝ)..τ, E r (f r)) + (∫ r in (0 : ℝ)..τ, D r (df r))
      = D τ (f τ) - D 0 (f 0) := by
    rw [← intervalIntegral.integral_add hiE hiD]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ.le
      (hcD.continuousOn.clm_apply hcF)
      (fun r hr => (hd r).clm_apply ((hf r (Ioo_subset_Icc_self hr)).hasDerivAt
        (Icc_mem_nhds hr.1 hr.2))) (hiE.add hiD)
  have hright (v : H) : D τ v = K m v := by
    apply b.repr.injective
    ext i
    simp [D, K, switchedRectangleOperator, switched_rectangle_right]
  have hleft (v : H) : τ • E 0 v + D 0 v = K (m + 1) v := by
    apply b.repr.injective
    ext i
    simp only [E, D, K, spectralFlow, switchedRectangleOperator, spectralOperator_apply,
      map_add, PiLp.add_apply, map_smul, PiLp.smul_apply, smul_eq_mul, multiplier_repr, sub_zero]
    rw [← mul_assoc, ← add_mul]
    congr 1
    rw [show -(((m : ℝ) + 1) * τ * μ i) = (↑(m + 1) : ℝ) * -(τ * μ i) by
      push_cast; ring, Real.exp_nat_mul]
    exact switched_rectangle_left τ (μ i) m
  change τ • E 0 (f 0) - (∫ r in (0 : ℝ)..τ, E r (f r)) = _ ∧ _
  constructor
  · rw [← hleft, ← hright]
    calc
      _ = τ • E 0 (f 0) + (∫ r in (0 : ℝ)..τ, D r (df r)) -
          ((∫ r in (0 : ℝ)..τ, E r (f r)) + (∫ r in (0 : ℝ)..τ, D r (df r))) := by abel
      _ = _ := by rw [hparts]; abel
  · rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.norm_integral_le_of_norm_le hτ.le _ hmajor
    exact Filter.Eventually.of_forall (fun r hr => hbound r ⟨hr.1.le, hr.2⟩)

/-- The switched-force rectangle identity yields a first-order accumulated
mass defect for the unfiltered reference trajectory. Integration by parts
on each time step makes the frozen endpoint contributions telescope.
The force derivative is measured in the ordinary velocity norm. -/
theorem diagonal_switched_rectangle_consistency (b : OrthonormalBasis ι ℝ H) (μ : ι → ℝ)
    (f df U : ℝ → H) (t : ℕ → ℝ) (n : ℕ) {τ : ℝ} (hμ : ∀ i, 0 < μ i) (hτ : 0 < τ)
    (hstep : ∀ i < n, t (i + 1) = t i + τ)
    (hderiv : ∀ i < n, ∀ s ∈ Icc (t i) (t (i + 1)),
      HasDerivWithinAt f (df s) (Icc (t i) (t (i + 1))) s)
    (hint : ∀ i < n, IntervalIntegrable df volume (t i) (t (i + 1)))
    (hU : ∀ i < n, ∀ s ∈ Icc (t i) (t (i + 1)), HasDerivWithinAt U
      (-spectralOperator b μ (U s) - f s) (Icc (t i) (t (i + 1))) s) :
    ‖∑ i ∈ Finset.range n, ((spectralFlow b μ τ).toLinearMap ^ (n - 1 - i))
        (U (t (i + 1)) - velocity (spectralFlow b μ τ (U (t i)))
          (spectralFlow b μ τ (f (t i))) τ 1)‖ ≤
      τ * (‖f (t 0)‖ + ∫ s in t 0..t n, ‖df s‖) := by
  let E := spectralFlow b μ
  let K := fun m => spectralOperator b (fun j => frozenRectangleError τ (μ j) m)
  let lag := fun i => n - 1 - i
  let A := fun i => K (n - i) (f (t i))
  let R := fun i => ∫ r in (0 : ℝ)..τ, switchedRectangleOperator b μ τ (lag i) r (df (t i + r))
  have hlocal (i : ℕ) (hi : i < n) :
      ((E τ).toLinearMap ^ (lag i))
        (U (t (i + 1)) - velocity (E τ (U (t i))) (E τ (f (t i))) τ 1) =
      A i - A (i + 1) + R i ∧ ‖R i‖ ≤ τ * (∫ s in t i..t (i + 1), ‖df s‖) := by
    let L := fun r : ℝ => E ((((lag i : ℕ) : ℝ) + 1) * τ - r)
    let fᵢ := fun r : ℝ => f (t i + r)
    let dfᵢ := fun r : ℝ => df (t i + r)
    have hdomain : MapsTo (fun r : ℝ => t i + r) (Icc 0 τ) (Icc (t i) (t (i + 1))) := by
      intro r hr
      rw [hstep i hi]
      exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hfᵢ (r) (hr : r ∈ Icc 0 τ) :
        HasDerivWithinAt fᵢ (dfᵢ r) (Icc 0 τ) r := by
      simpa only [fᵢ, dfᵢ, Function.comp_apply, zero_add, one_smul] using
        ((hderiv i hi _ (hdomain hr)).scomp r
          ((hasDerivAt_const r (t i)).add (hasDerivAt_id r)).hasDerivWithinAt hdomain)
    have hiᵢ : IntervalIntegrable dfᵢ volume 0 τ := by
      have h := (hint i hi).comp_add_left (t i)
      simpa [dfᵢ, hstep i hi, add_comm, add_sub_cancel_right] using h
    have hc : ContinuousOn f (Icc (t i) (t (i + 1))) :=
      fun r hr => (hderiv i hi r hr).continuousWithinAt
    have hmild := diagonal_mild_step b μ f U (t := t i) hτ.le
      (by simpa only [← hstep i hi] using hc)
      (by simpa only [← hstep i hi] using hU i hi)
    rw [← hstep i hi] at hmild
    have hsrc : IntervalIntegrable (fun r => E (τ - r) (fᵢ r)) volume 0 τ :=
      (((continuous_diagonalHeat b μ).comp (continuous_const.sub continuous_id)).continuousOn
        |>.clm_apply (fun r hr => (hfᵢ r hr).continuousWithinAt)).intervalIntegrable_of_Icc hτ.le
    have hprop (v r) : E (((lag i : ℕ) : ℝ) * τ) (E (τ - r) v) = L r v := by
      rw [← spectral_flow_add, show ((lag i : ℕ) : ℝ) * τ + (τ - r) =
        (((lag i : ℕ) : ℝ) + 1) * τ - r by ring]
    have hconvolve : E (((lag i : ℕ) : ℝ) * τ) (∫ r in (0 : ℝ)..τ, E (τ - r) (fᵢ r)) =
        ∫ r in (0 : ℝ)..τ, L r (fᵢ r) := by
      rw [← (E (((lag i : ℕ) : ℝ) * τ)).intervalIntegral_comp_comm hsrc]
      exact intervalIntegral.integral_congr (fun r _ => hprop _ r)
    have hpart := switched_rectangle_interval b μ hμ hτ (lag i) fᵢ dfᵢ hfᵢ hiᵢ
    change τ • L 0 (fᵢ 0) - (∫ r in (0 : ℝ)..τ, L r (fᵢ r)) =
      K (lag i + 1) (fᵢ 0) - K (lag i) (fᵢ τ) + R i ∧ _ at hpart
    have htranslate :
        (∫ r in (0 : ℝ)..τ, ‖dfᵢ r‖) = ∫ s in t i..t (i + 1), ‖df s‖ := by
      simpa only [dfᵢ, add_zero, ← hstep i hi] using
        (intervalIntegral.integral_comp_add_left (a := 0) (b := τ)
          (f := fun s => ‖df s‖) (t i))
    refine ⟨?_, hpart.2.trans_eq (congrArg (fun x : ℝ => τ * x) htranslate)⟩
    rw [spectral_flow_pow, hmild, velocity, mul_one]
    have hdiff :
        E τ (U (t i)) - (∫ r in (0 : ℝ)..τ, E (τ - r) (fᵢ r)) -
          (E τ (U (t i)) - τ • E τ (f (t i))) =
        τ • E τ (f (t i)) - (∫ r in (0 : ℝ)..τ, E (τ - r) (fᵢ r)) := by abel
    have hprop₀ := hprop (f (t i)) 0
    simp only [sub_zero] at hprop₀
    rw [hdiff, map_sub, map_smul, hconvolve, hprop₀]
    have hleft : lag i + 1 = n - i := by dsimp [lag]; omega
    have hright : lag i = n - (i + 1) := by dsimp [lag]; omega
    have heq := hpart.1
    rw [hleft, hright] at heq
    simpa only [A, fᵢ, add_zero, ← hstep i hi] using heq
  change ‖∑ i ∈ Finset.range n, ((E τ).toLinearMap ^ (lag i))
        (U (t (i + 1)) - velocity (E τ (U (t i))) (E τ (f (t i))) τ 1)‖ ≤ _
  have hsplit : (∑ i ∈ Finset.range n, ((E τ).toLinearMap ^ (lag i))
        (U (t (i + 1)) - velocity (E τ (U (t i))) (E τ (f (t i))) τ 1)) =
        A 0 + ∑ i ∈ Finset.range n, R i := by
    have htel (k : ℕ) : (∑ i ∈ Finset.range k, (A i - A (i + 1))) = A 0 - A k := by
      induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih]; abel
    have hAn : A n = 0 := by
      apply b.repr.injective
      ext j
      simp [A, K, frozenRectangleError]
    calc
      _ = ∑ i ∈ Finset.range n, (A i - A (i + 1) + R i) :=
        Finset.sum_congr rfl fun i hi => (hlocal i (Finset.mem_range.mp hi)).1
      _ = _ := by rw [Finset.sum_add_distrib, htel, hAn, sub_zero]
  rw [hsplit]
  have hA₀ : ‖A 0‖ ≤ τ * ‖f (t 0)‖ := by
    have h := switched_operator_bound b μ hμ hτ n ⟨hτ.le, le_rfl⟩ (f (t 0))
    simpa [A, K, switchedRectangleOperator, switched_rectangle_right] using h
  rw [mul_add, ← intervalIntegral.sum_integral_adjacent_intervals (a := t)
    (fun i hi => (hint i hi).norm), Finset.mul_sum]
  exact (norm_add_le _ _).trans (add_le_add hA₀ ((norm_sum_le _ _).trans
    (Finset.sum_le_sum (fun i hi => (hlocal i (Finset.mem_range.mp hi)).2))))

/-- The LRIa accumulated consistency estimate in the finite Stokes
eigenbasis, using the actual differential equation. Only ordinary
Hilbert-space differentiability and bounded variation of the force are
required. The result holds for physical or fractional graph norms. -/
theorem diagonal_lria_consistency (b : OrthonormalBasis ι ℝ H) (μ : ι → ℝ)
    (f df U : ℝ → H) (t : ℕ → ℝ) (n : ℕ) {τ ω : ℝ}
    (hμ : ∀ i, 0 < μ i) (hτ : 0 < τ) (hω₀ : 0 ≤ ω) (hω₁ : ω < 1)
    (hstep : ∀ i < n, t (i + 1) = t i + τ)
    (hderiv : ∀ i < n, ∀ s ∈ Icc (t i) (t (i + 1)),
      HasDerivWithinAt f (df s) (Icc (t i) (t (i + 1))) s)
    (hint : ∀ i < n, IntervalIntegrable df volume (t i) (t (i + 1)))
    (hU : ∀ i < n, ∀ s ∈ Icc (t i) (t (i + 1)), HasDerivWithinAt U
      (-spectralOperator b μ (U s) - f s) (Icc (t i) (t (i + 1))) s) :
    ‖spectralOperator b (fun j => μ j ^ ω)
      (∑ i ∈ Finset.range n, ((spectralFlow b μ τ).toLinearMap ^ (n - 1 - i))
        (U (t (i + 1)) - velocity (spectralFlow b μ τ (U (t i)))
          (spectralFlow b μ τ (f (t i))) τ 1))‖ ≤
      τ ^ (1 - ω) * (‖f (t 0)‖ + ∫ s in t 0..t n, ‖df s‖) +
        (τ ^ (1 - ω) / (1 - ω)) * (∫ s in t 0..t n, ‖df s‖) := by
  let W := spectralOperator b (fun j => μ j ^ ω)
  let P := spectralOperator b (fun j => (1 - Real.exp (-(τ * μ j))) / μ j)
  have hf (i : ℕ) (hi : i < n) : ContinuousOn f (Icc (t i) (t (i + 1))) :=
    fun r hr => (hderiv i hi r hr).continuousWithinAt
  have hintF (i : ℕ) (hi : i < n) :
      IntervalIntegrable (fun r => spectralFlow b μ (τ - r) (f (t i + r))) volume 0 τ := by
    have hComp : ContinuousOn (fun r => f (t i + r)) (Icc 0 τ) :=
      (hf i hi).comp (continuous_const.add continuous_id).continuousOn
        (fun r hr => ⟨by linarith [hr.1], by linarith [hr.2, hstep i hi]⟩)
    exact (((continuous_diagonalHeat b μ).comp (continuous_const.sub continuous_id)).continuousOn
      |>.clm_apply hComp).intervalIntegrable_of_Icc hτ.le
  have hintFrozen (i : ℕ) :
      IntervalIntegrable (fun r => spectralFlow b μ (τ - r) (f (t i))) volume 0 τ :=
    (((continuous_diagonalHeat b μ).comp (continuous_const.sub continuous_id)).clm_apply
      continuous_const).intervalIntegrable _ _
  have hsmooth (s : ℝ) (hs : 0 < s) (v : H) : ‖W (spectralFlow b μ s v)‖ ≤ s ^ (-ω) * ‖v‖ := by
    simpa only [W, spectralFlow, spectralOperator_apply, multiplier_comp] using
      spectral_smoothing b μ v hs hμ hω₀ hω₁.le
  have h := lria_accumulated_from_mild (spectralFlow b μ) P W f df (U ∘ t) t n
    hτ hω₀ hω₁ zero_le_one (diagonalHeat_zero b μ) (fun s r _ _ => diagonalHeat_add b μ s r)
    hstep hderiv hint
    (fun i hi => by
      have hh := diagonal_mild_step b μ f U (t := t i) hτ.le
        (by simpa only [← hstep i hi] using hf i hi)
        (by simpa only [← hstep i hi] using hU i hi)
      simpa only [Function.comp_apply, ← hstep i hi] using hh)
    (fun i _ => diagonal_frozen_integral b μ hμ τ (f (t i))) hintF (fun i _ => hintFrozen i)
    (fun m v => diagonal_lria_prefix_bound b μ hμ hτ hω₀ hω₁.le m v)
    (fun s hs v => by simpa only [one_mul] using hsmooth s hs v)
  simpa only [W, Function.comp_apply, one_mul] using h

omit [CompleteSpace H]
open scoped RealInnerProductSpace

/-- Contractivity of the Stokes filter in each spectral graph norm. -/
theorem filter_weighted_contract (b : OrthonormalBasis ι ℝ H) (μ : ι → ℝ)
    (ω : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (hμ : ∀ i, 0 ≤ μ i) (v : H) :
    ‖spectralOperator b (fun i => μ i ^ ω) (spectralFlow b μ τ v)‖ ≤
      ‖spectralOperator b (fun i => μ i ^ ω) v‖ := by
  have h := spectral_flow_contract b μ (spectralOperator b (fun i => μ i ^ ω) v) hτ hμ
  simp only [spectralFlow, spectralOperator_apply, multiplier_comp] at h ⊢
  simpa only [mul_comm] using h

private theorem filter_increment_half (b : OrthonormalBasis ι ℝ H) (μ : ι → ℝ)
    (hμ : ∀ i, 0 < μ i) {τ : ℝ} (hτ : 0 < τ) (v : H) :
    ‖spectralOperator b (fun i => μ i ^ (1 / 2 : ℝ)) (spectralFlow b μ τ v - v)‖ ≤
      τ ^ (1 / 2 : ℝ) * ‖spectralOperator b μ v‖ := by
  have h := spectral_increment_bound b μ v (θ := 1 / 2) (ρ := 1 / 2) hτ hμ
    (by norm_num) (by norm_num)
  have heq : spectralOperator b (fun i => μ i ^ (1 / 2 : ℝ)) (spectralFlow b μ τ v - v) =
      spectralMultiplier b (fun i => μ i ^ (1 / 2 : ℝ) *
        (Real.exp (-(τ * μ i)) - 1)) v := by
    apply b.repr.injective
    ext i
    simp [spectralFlow, map_sub, PiLp.sub_apply, mul_sub]
    ring
  rw [heq]
  norm_num [Real.rpow_one] at h
  exact h

private theorem dual_weight_bound (b : OrthonormalBasis ι ℝ H) (μ : ι → ℝ)
    (hμ : ∀ i, 0 < μ i) (z : H) {K : ℝ} (hK : 0 ≤ K)
    (hp : ∀ y, |⟪z, y⟫| ≤ K * ‖spectralOperator b (fun i => μ i ^ (1/2 : ℝ)) y‖) :
    ‖spectralOperator b (fun i => μ i ^ (-(1/2 : ℝ))) z‖ ≤ K := by
  let N := spectralOperator b (fun i => μ i ^ (-(1/2 : ℝ)))
  let L := spectralOperator b (fun i => μ i ^ (1/2 : ℝ))
  let y := N z
  have hi : L (N y) = y := by
    simp only [L, N, spectralOperator_apply, multiplier_comp]
    have hm : (fun i => μ i ^ (1/2 : ℝ) * μ i ^ (-(1/2 : ℝ))) = fun _ => 1 := by
      funext i
      rw [← Real.rpow_add (hμ i), add_neg_cancel, Real.rpow_zero]
    rw [hm, spectral_multiplier_one]
  have heq : ‖y‖ ^ 2 = ⟪z, N y⟫ := by
    exact (real_inner_self_eq_norm_sq y).symm.trans
      (spectral_operator_symmetric b (fun i => μ i ^ (-(1/2 : ℝ))) z y)
  have h := (le_abs_self ⟪z, N y⟫).trans (hp (N y))
  change ⟪z, N y⟫ ≤ K * ‖L (N y)‖ at h
  rw [hi, ← heq] at h
  change ‖y‖ ≤ K
  by_cases hzero : ‖y‖ = 0
  · rwa [hzero]
  · have hy : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    apply le_of_mul_le_mul_right _ hy
    simpa only [pow_two] using h

/-- The LRIb change of evaluation point has first-order size in the
energy dual and half-order size in the ordinary velocity norm. The
hypotheses are the one-sided strong and skew trilinear bounds with
one factor in the full Stokes graph norm. -/
theorem filtered_force_difference (b : OrthonormalBasis ι ℝ H) (μ : ι → ℝ)
    (B : H →ₗ[ℝ] H →ₗ[ℝ] H) (u : H) {τ C M : ℝ}
    (hμ : ∀ i, 0 < μ i) (hτ : 0 < τ) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hgraph : ‖spectralOperator b μ u‖ ≤ M)
    (strongLeft : ∀ a v, ‖B a v‖ ≤ C * ‖spectralOperator b (fun i => μ i ^ (1/2 : ℝ)) a‖ *
      ‖spectralOperator b μ v‖)
    (strongRight : ∀ a v, ‖B a v‖ ≤ C * ‖spectralOperator b μ a‖ *
      ‖spectralOperator b (fun i => μ i ^ (1/2 : ℝ)) v‖)
    (weakLeft : ∀ a v q, |⟪B a v, q⟫| ≤ C * ‖a‖ * ‖spectralOperator b μ v‖ *
      ‖spectralOperator b (fun i => μ i ^ (1/2 : ℝ)) q‖)
    (weakRight : ∀ a v q, |⟪B a v, q⟫| ≤ C * ‖spectralOperator b μ a‖ * ‖v‖ *
      ‖spectralOperator b (fun i => μ i ^ (1/2 : ℝ)) q‖) :
    let w := spectralFlow b μ τ u
    let D := B w w - B u u
    ‖spectralOperator b (fun i => μ i ^ (-(1/2 : ℝ))) D‖ ≤ 2 * C * M ^ 2 * τ ∧
    ‖D‖ ≤ 2 * C * M ^ 2 * τ ^ (1/2 : ℝ) := by
  let w := spectralFlow b μ τ u
  let δ := w - u
  let L := spectralOperator b μ
  let J := spectralOperator b (fun i => μ i ^ (1/2 : ℝ))
  have hw : ‖L w‖ ≤ M := by
    have hh := filter_weighted_contract b μ 1 hτ.le (fun j => (hμ j).le) u
    exact (by simpa only [Real.rpow_one] using hh : ‖L w‖ ≤ ‖L u‖).trans hgraph
  have hδ : ‖δ‖ ≤ τ * M :=
    (spectral_flow_increment b μ u hτ hμ).trans (mul_le_mul_of_nonneg_left hgraph hτ.le)
  have hδJ : ‖J δ‖ ≤ τ ^ (1/2 : ℝ) * M :=
    (filter_increment_half b μ hμ hτ u).trans
      (mul_le_mul_of_nonneg_left hgraph (Real.rpow_nonneg hτ.le _))
  have hsplit : B w w - B u u = B δ w + B u δ := by
    simp only [δ, map_sub, LinearMap.sub_apply]
    abel
  dsimp only []
  change ‖spectralOperator b (fun i => μ i ^ (-(1/2 : ℝ))) (B w w - B u u)‖ ≤ _ ∧
    ‖B w w - B u u‖ ≤ _
  rw [hsplit]
  constructor
  · apply dual_weight_bound b μ hμ _ (by positivity)
    intro q
    calc
      _ ≤ |⟪B δ w, q⟫| + |⟪B u δ, q⟫| := by rw [inner_add_left]; exact abs_add_le _ _
      _ ≤ C * ‖δ‖ * ‖L w‖ * ‖J q‖ + C * ‖L u‖ * ‖δ‖ * ‖J q‖ :=
        add_le_add (weakLeft _ _ _) (weakRight _ _ _)
      _ ≤ C * (τ * M) * M * ‖J q‖ + C * M * (τ * M) * ‖J q‖ := by gcongr
      _ = _ := by ring
  · calc
      _ ≤ ‖B δ w‖ + ‖B u δ‖ := norm_add_le _ _
      _ ≤ C * ‖J δ‖ * ‖L w‖ + C * ‖L u‖ * ‖J δ‖ :=
        add_le_add (strongLeft _ _) (strongRight _ _)
      _ ≤ C * (τ ^ (1/2 : ℝ) * M) * M + C * M * (τ ^ (1/2 : ℝ) * M) := by gcongr
      _ = _ := by ring

end DiagonalSemigroup

end LRISAV
