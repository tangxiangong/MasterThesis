import LRISAV.Smoothing
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Smoothing in the spectral measure of a continuous-space Stokes
operator, and passage from finite dyadic sums to the full fractional
embedding. The spectral representation and Sobolev realization supply
the measures and band vectors. -/

namespace LRISAV

open MeasureTheory
open scoped BigOperators

private theorem sqrt_integral_multiplier {α : Type*} [MeasurableSpace α] {σ : Measure α}
    (p q : α → ℝ) (hpm : AEMeasurable p σ) (hq : Integrable (fun x => (q x)^2) σ)
    {C : ℝ} (hC : 0 ≤ C) (hdom : ∀ᵐ x ∂σ, |p x| ≤ C * |q x|) :
    Integrable (fun x => (p x)^2) σ ∧
    Real.sqrt (∫ x, (p x)^2 ∂σ) ≤ C * Real.sqrt (∫ x, (q x)^2 ∂σ) := by
  have hbound : ∀ᵐ x ∂σ, (p x)^2 ≤ C^2 * (q x)^2 := by
    filter_upwards [hdom] with x hx
    simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hmw := hq.const_mul (C^2)
  have hin : Integrable (fun x => (p x)^2) σ :=
    hmw.mono' (hpm.pow_const _).aestronglyMeasurable <| by
      filter_upwards [hbound] with x hx
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (p x))] using hx
  refine ⟨hin, ?_⟩
  have h := integral_mono_ae hin hmw hbound
  rw [integral_const_mul] at h
  exact (Real.sqrt_le_sqrt h).trans_eq (by rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC])

private theorem aemeasurable_spectral_power {α : Type*} [MeasurableSpace α] {σ : Measure α}
    {μ : α → ℝ} (hm : AEMeasurable μ σ) (hμ : ∀ᵐ x ∂σ, 0 < μ x) (θ : ℝ) :
    AEMeasurable (fun x => μ x ^ θ) σ := by
  apply (Real.continuous_exp.measurable.comp_aemeasurable
    ((Real.measurable_log.comp_aemeasurable hm).mul aemeasurable_const :
      AEMeasurable (fun x => Real.log (μ x) * θ) σ)).congr
  filter_upwards [hμ] with x hx
  exact (Real.rpow_def_of_pos hx θ).symm

/-- A nonnegative fractional Stokes power followed by the flow maps the
velocity norm to itself with bound `t⁻θ`. This form uses the positive
spectral measure of a continuous-space velocity and its spectral
representative. Integrability of the initial squared coefficient is enough. -/
theorem spectral_measure_smoothing {α : Type*} [MeasurableSpace α] {σ : Measure α}
    (μ y : α → ℝ) (hm : AEMeasurable μ σ) (hy : AEMeasurable y σ)
    (hμ : ∀ᵐ x ∂σ, 0 < μ x) (hy₂ : Integrable (fun x => (y x)^2) σ)
    {t θ : ℝ} (ht : 0 < t) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    Integrable (fun x => (μ x ^ θ * Real.exp (-(t * μ x)) * y x)^2) σ ∧
    Real.sqrt (∫ x, (μ x ^ θ * Real.exp (-(t * μ x)) * y x)^2 ∂σ) ≤
      t ^ (-θ) * Real.sqrt (∫ x, (y x)^2 ∂σ) := by
  have he := Real.continuous_exp.measurable.comp_aemeasurable ((aemeasurable_const.mul hm).neg : AEMeasurable
    (fun x => -(t * μ x)) σ)
  apply sqrt_integral_multiplier _ y (((aemeasurable_spectral_power hm hμ _).mul he).mul hy) hy₂
    (Real.rpow_nonneg ht.le (-θ))
  filter_upwards [hμ] with x hx
  change |μ x ^ θ * Real.exp (-(t * μ x)) * y x| ≤ t ^ (-θ) * |y x|
  rw [abs_mul, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hx.le _) (Real.exp_pos _).le)]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have h := spectral_decay (mul_pos ht hx) hθ₀ hθ₁
  rw [Real.mul_rpow ht.le hx.le, mul_assoc, ← le_div_iff₀' (Real.rpow_pos_of_pos ht _)] at h
  simpa [Real.rpow_neg ht.le, one_div] using h

/-- The continuous spectral integration also gives the negative-graph to
velocity smoothing bound, taking the input in the domain of the
negative fractional power. -/
theorem spectral_measure_smoothing_dual {α : Type*} [MeasurableSpace α] {σ : Measure α}
    (μ y : α → ℝ) (hm : AEMeasurable μ σ) (hy : AEMeasurable y σ)
    (hμ : ∀ᵐ x ∂σ, 0 < μ x) {t θ : ℝ} (ht : 0 < t) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hy₂ : Integrable (fun x => (μ x ^ (-θ) * y x)^2) σ) :
    Integrable (fun x => (Real.exp (-(t * μ x)) * y x)^2) σ ∧
    Real.sqrt (∫ x, (Real.exp (-(t * μ x)) * y x)^2 ∂σ) ≤
      t ^ (-θ) * Real.sqrt (∫ x, (μ x ^ (-θ) * y x)^2 ∂σ) := by
  have h := spectral_measure_smoothing μ (fun x => μ x ^ (-θ) * y x) hm
    ((aemeasurable_spectral_power hm hμ _).mul hy) hμ hy₂ ht hθ₀ hθ₁
  have hmode : (fun x => (μ x ^ θ * Real.exp (-(t * μ x)) * (μ x ^ (-θ) * y x)) ^ 2)
      =ᵐ[σ] (fun x => (Real.exp (-(t * μ x)) * y x)^2) := by
    filter_upwards [hμ] with x hx
    have hm : μ x ^ θ * μ x ^ (-θ) = 1 := by
      rw [← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero]
    calc
      _ = ((μ x ^ θ * μ x ^ (-θ)) * (Real.exp (-(t * μ x)) * y x)) ^ 2 := by ring
      _ = _ := by rw [hm, one_mul]
  rw [integral_congr_ae hmode] at h
  exact ⟨h.1.congr hmode, h.2⟩

/-- A lower bound on the continuous Stokes spectrum also bounds a weaker
graph norm by a stronger graph norm on its domain. This gives the
continuous energy comparison for the fractional embedding. -/
theorem spectral_measure_graph_comparison {α : Type*} [MeasurableSpace α] {σ : Measure α}
    (μ y : α → ℝ) (hm : AEMeasurable μ σ) (hy : AEMeasurable y σ)
    {lower θ β : ℝ} (hlower : 0 < lower) (hμ : ∀ᵐ x ∂σ, lower ≤ μ x) (hθβ : θ ≤ β)
    (hgraph : Integrable (fun x => (μ x ^ β * y x)^2) σ) :
    Integrable (fun x => (μ x ^ θ * y x)^2) σ ∧
    Real.sqrt (∫ x, (μ x ^ θ * y x)^2 ∂σ) ≤
      lower ^ (θ - β) * Real.sqrt (∫ x, (μ x ^ β * y x)^2 ∂σ) := by
  have hpos := hμ.mono (fun x hx => hlower.trans_le hx)
  apply sqrt_integral_multiplier _ _ ((aemeasurable_spectral_power hm hpos θ).mul hy)
    hgraph (Real.rpow_nonneg hlower.le _)
  filter_upwards [hμ] with x hx
  have hx₀ := hlower.trans_le hx
  change |μ x ^ θ * y x| ≤ lower ^ (θ - β) * |μ x ^ β * y x|
  rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hx₀.le θ),
    abs_of_nonneg (Real.rpow_nonneg hx₀.le β), ← mul_assoc, ← sub_add_cancel θ β,
    Real.rpow_add hx₀, sub_add_cancel]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_nonpos hlower hx (sub_nonpos.mpr hθβ))
    (Real.rpow_nonneg hx₀.le β)) (abs_nonneg _)

/-- On a single continuous spectral band the generator has size at most
twice the lower edge of that band. This bound combines with the lower
edge graph comparison for the dyadic argument. -/
theorem spectral_measure_band_upper {α : Type*} [MeasurableSpace α] {σ : Measure α}
    (μ y : α → ℝ) (hm : AEMeasurable μ σ) (hy : AEMeasurable y σ)
    {d : ℝ} (hd : 0 < d) (hband : ∀ᵐ x ∂σ, d ≤ μ x ∧ μ x ≤ 2*d)
    (hy₂ : Integrable (fun x => (y x)^2) σ) :
    Integrable (fun x => (μ x * y x)^2) σ ∧
    Real.sqrt (∫ x, (μ x * y x)^2 ∂σ) ≤ 2*d * Real.sqrt (∫ x, (y x)^2 ∂σ) := by
  apply sqrt_integral_multiplier _ y (hm.mul hy) hy₂ (by positivity)
  filter_upwards [hband] with x hx
  rw [abs_mul, abs_of_nonneg (hd.le.trans hx.1)]
  exact mul_le_mul_of_nonneg_right hx.2 (abs_nonneg _)

/-- Agmon's inequality on a spectral band gives the dyadic weight
`d^(1/2-β)` times the fractional graph norm of that band. The spectrum
of the band lies between `d` and `2d`. -/
theorem spectral_measure_band_agmon {α : Type*} [MeasurableSpace α] {σ : Measure α}
    (μ y : α → ℝ) (hm : AEMeasurable μ σ) (hy : AEMeasurable y σ)
    {d β A p : ℝ} (hd : 0 < d) (hβ : 0 ≤ β) (hA : 0 ≤ A)
    (hband : ∀ᵐ x ∂σ, d ≤ μ x ∧ μ x ≤ 2*d)
    (hgraph : Integrable (fun x => (μ x ^ β * y x)^2) σ)
    (hAgmon : p ≤ A * Real.sqrt (Real.sqrt (∫ x, (y x)^2 ∂σ) *
      Real.sqrt (∫ x, (μ x * y x)^2 ∂σ))) :
    p ≤ A * Real.sqrt 2 * d ^ (1/2-β) * Real.sqrt (∫ x, (μ x ^ β * y x)^2 ∂σ) := by
  have hmass := spectral_measure_graph_comparison μ y hm hy hd
    (hband.mono fun _ hx => hx.1) hβ hgraph
  simp only [Real.rpow_zero, one_mul, zero_sub] at hmass
  have hload := spectral_measure_band_upper μ y hm hy hd hband hmass.1
  let mass := Real.sqrt (∫ x, (y x)^2 ∂σ)
  let load := Real.sqrt (∫ x, (μ x * y x)^2 ∂σ)
  let graph := Real.sqrt (∫ x, (μ x ^ β * y x)^2 ∂σ)
  have hmass₀ : 0 ≤ mass := Real.sqrt_nonneg _
  have hload' : load ≤ 2*d*mass := hload.2
  have hgraph' : mass ≤ d ^ (-β) * graph := hmass.2
  have hs : Real.sqrt (mass * load) ≤ Real.sqrt 2 * d ^ (1/2 : ℝ) * mass := by
    calc
      _ ≤ Real.sqrt ((2*d) * mass^2) :=
        Real.sqrt_le_sqrt (by linarith only [mul_le_mul_of_nonneg_left hload' hmass₀])
      _ = _ := by
        rw [Real.sqrt_mul (by positivity : 0 ≤ 2*d), Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ)),
          Real.sqrt_sq hmass₀, Real.sqrt_eq_rpow d]
  have hp : d ^ (1/2 : ℝ) * d ^ (-β) = d ^ (1/2-β) := (Real.rpow_add hd _ _).symm
  calc
    p ≤ A * Real.sqrt (mass * load) := hAgmon
    _ ≤ A * (Real.sqrt 2 * d ^ (1/2 : ℝ) * mass) := mul_le_mul_of_nonneg_left hs hA
    _ ≤ A * (Real.sqrt 2 * d ^ (1/2 : ℝ) * (d ^ (-β) * graph)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgraph' (by positivity)) hA
    _ = _ := by rw [← hp]; ring

/-- Pass the dyadic Agmon estimate to an infinite sum in a complete
stronger space `W` continuously embedded in the physical space `H`.
The individual band estimate is the bound by the dyadic weight times
the band's fractional graph size. The input spectral representation
gives the sum in `H` and the square-summability of those graph sizes. -/
theorem dyadic_embedding_limit {W H : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (inc : W →L[ℝ] H) (bands : ℕ → W) (sizes : ℕ → ℝ) (v : H)
    {lower β C : ℝ} (hlower : 0 < lower) (hβ : (1 / 2 : ℝ) < β) (hC : 0 ≤ C)
    (hsquares : Summable (fun k => (sizes k)^2))
    (hband : ∀ k, ‖bands k‖ ≤ C * ((2 : ℝ)^k * lower) ^ (1 / 2 - β) * sizes k)
    (hsum : HasSum (fun k => inc (bands k)) v) :
    ∃ w : W, inc w = v ∧
      ‖w‖ ≤ C * Real.sqrt ((lower ^ (1 / 2 - β)) ^ 2 * (1 - ((2 : ℝ) ^ (1 / 2 - β)) ^ 2)⁻¹) *
        Real.sqrt (∑' k, (sizes k)^2) := by
  let G := (lower ^ (1 / 2 - β)) ^ 2 * (1 - ((2 : ℝ) ^ (1 / 2 - β)) ^ 2)⁻¹
  let weight : ℕ → ℝ := fun k => ((2 : ℝ)^k * lower) ^ (1 / 2 - β)
  let bound := C * Real.sqrt G * Real.sqrt (∑' k, (sizes k)^2)
  have hp (k : ℕ) : ∑ i ∈ Finset.range k, ‖bands i‖ ≤ bound := by
    have h₁ := dyadic_weight_sum_bound (Finset.range k) hlower (sub_neg.mpr hβ)
    have h₂ := hsquares.sum_le_tsum (Finset.range k) (fun i _ => sq_nonneg (sizes i))
    calc
      _ ≤ C * (∑ i ∈ Finset.range k, weight i * sizes i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => (hband i).trans_eq (mul_assoc _ _ _)
      _ ≤ C * (Real.sqrt (∑ i ∈ Finset.range k, (weight i)^2) *
          Real.sqrt (∑ i ∈ Finset.range k, (sizes i)^2)) :=
        mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) hC
      _ ≤ bound := by
        dsimp only [bound]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (Real.sqrt_le_sqrt h₁) (Real.sqrt_le_sqrt h₂)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hC
  have hN := summable_of_sum_range_le (fun k => norm_nonneg (bands k)) hp
  have hW := hN.of_norm
  refine ⟨∑' k, bands k, (inc.hasSum hW.hasSum).unique hsum, ?_⟩
  exact (norm_tsum_le_tsum_norm hN).trans (hN.tsum_le_of_sum_range_le hp)

end LRISAV
