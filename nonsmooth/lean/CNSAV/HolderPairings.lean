import CNSAV.SpatialAssembly
import Mathlib.Data.ENNReal.Inv

namespace CNSAV
open MeasureTheory
open scoped ENNReal RealInnerProductSpace

theorem holder_triple_of_real {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (h : p⁻¹+q⁻¹=r⁻¹) :
    ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal q) (ENNReal.ofReal r) := by
  constructor
  rw [← ENNReal.ofReal_inv_of_pos hp,← ENNReal.ofReal_inv_of_pos hq,← ENNReal.ofReal_inv_of_pos hr,
    ← ENNReal.ofReal_add (inv_nonneg.mpr hp.le) (inv_nonneg.mpr hq.le),h]

private theorem holder_2_4_43 :
    ENNReal.HolderTriple 2 4 (ENNReal.ofReal (4/3)) := by
  simpa only [show ENNReal.ofReal (2:ℝ)=2 by norm_num,show ENNReal.ofReal (4:ℝ)=4 by norm_num] using
    holder_triple_of_real (p := 2) (q := 4) (r := 4/3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem holder_43_4_1 :
    ENNReal.HolderConjugate (ENNReal.ofReal (4/3)) 4 := by
  simpa only [show ENNReal.ofReal (4:ℝ)=4 by norm_num,ENNReal.ofReal_one] using
    holder_triple_of_real (p := 4/3) (q := 4) (r := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem holder_4_4_2 :
    ENNReal.HolderTriple 4 4 2 := by
  simpa only [show ENNReal.ofReal (4:ℝ)=4 by norm_num,show ENNReal.ofReal (2:ℝ)=2 by norm_num] using
    holder_triple_of_real (p := 4) (q := 4) (r := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

variable {Ω E V : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The extended-real Hölder estimate gives the real pairing bound for
velocity and gradient fields with finite Lᵖ bounds. -/
theorem advect_real_holder (μ : Measure Ω) (a z : Ω → E) (D : Ω → E →L[ℝ] E)
    (p q r s : ℝ≥0∞) [ENNReal.HolderTriple p q r] [ENNReal.HolderConjugate r s]
    (ha : AEStronglyMeasurable a μ) (hd : AEStronglyMeasurable D μ)
    (hz : AEStronglyMeasurable z μ)
    {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (ap : eLpNorm a q μ ≤ ENNReal.ofReal A) (dp : eLpNorm D p μ ≤ ENNReal.ofReal B)
    (zp : eLpNorm z s μ ≤ ENNReal.ofReal C) :
    |advect μ a D z| ≤ A*B*C := by
  have raw := advect_holder μ a z D p q r s ha hd hz
  have fin := (raw.trans (mul_le_mul' (mul_le_mul' dp ap) zp))
  have real := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top) fin
  rw [Real.enorm_eq_ofReal_abs,ENNReal.toReal_ofReal (abs_nonneg _),ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hA,ENNReal.toReal_ofReal hB,ENNReal.toReal_ofReal hC] at real
  linarith only [real]

/-- Representations of the finite-element fields with their L², L⁴ and
L∞ norm identifications. The divergence terms arise from the matrix
trace. The bounds for divOp follow from |trace D|≤2‖D‖ in dimension two,
and green is the Sobolev integration-by-parts identity for H₀¹ fields. -/
structure VelocityFields [NormedAddCommGroup V] (μ : Measure Ω)
    (e l4 g4 linf : V → ℝ) where
  field : V → Ω → E
  gradient : V → Ω → E →L[ℝ] E
  divergence : V → Ω → ℝ
  measurable_field : ∀ v, AEStronglyMeasurable (field v) μ
  measurable_gradient : ∀ v, AEStronglyMeasurable (gradient v) μ
  measurable_divergence : ∀ v, AEStronglyMeasurable (divergence v) μ
  energy_nonneg : ∀ v, 0 ≤ e v
  l4_nonneg : ∀ v, 0 ≤ l4 v
  g4_nonneg : ∀ v, 0 ≤ g4 v
  linf_nonneg : ∀ v, 0 ≤ linf v
  l2 : ∀ v,eLpNorm (field v) 2 μ ≤ ENNReal.ofReal ‖v‖
  l4_bound : ∀ v,eLpNorm (field v) 4 μ ≤ ENNReal.ofReal (l4 v)
  linf_bound : ∀ v,eLpNorm (field v) ∞ μ ≤ ENNReal.ofReal (linf v)
  energy_bound : ∀ v,eLpNorm (gradient v) 2 μ ≤ ENNReal.ofReal (e v)
  gradient_bound : ∀ v,eLpNorm (gradient v) 4 μ ≤ ENNReal.ofReal (g4 v)
  trace_bound : ∀ v,∀ᵐ x ∂μ,‖divergence v x‖ ≤ 2*‖gradient v x‖
  green : ∀ a v z,
    advect μ (field a) (gradient v) (field z)+advect μ (field a) (gradient z) (field v)+
      (∫ x, divergence a x*⟪field v x,field z x⟫ ∂μ)=0

namespace VelocityFields

variable [NormedAddCommGroup V] {μ : Measure Ω} {e l4 g4 linf : V → ℝ}
variable (F : VelocityFields (E := E) μ e l4 g4 linf)

noncomputable def advective (a v z : V) :=
  advect μ (F.field a) (F.gradient v) (F.field z)

noncomputable def divOp (a : V) (x : Ω) : E →L[ℝ] E :=
  F.divergence a x • ContinuousLinearMap.id ℝ E

noncomputable def divergencePairing (a v z : V) :=
  advect μ (F.field v) (F.divOp a) (F.field z)

theorem div_eq_integral (a v z : V) :
    F.divergencePairing a v z = ∫ x,F.divergence a x*⟪F.field v x,F.field z x⟫ ∂μ := by
  simp only [divergencePairing,advect,divOp,ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,real_inner_smul_left]

theorem div_measurable (v : V) : AEStronglyMeasurable (F.divOp v) μ :=
  (continuous_id.smul continuous_const).comp_aestronglyMeasurable (F.measurable_divergence v)

theorem div_bound (v : V) (p : ℝ≥0∞) (A : ℝ)
    (h : eLpNorm (F.gradient v) p μ ≤ ENNReal.ofReal A) :
    eLpNorm (F.divOp v) p μ ≤ ENNReal.ofReal (2*A) := by
  have mark : ∀ᵐ x ∂μ, ‖F.divOp v x‖ ≤ ‖((2:ℝ) • F.gradient v) x‖ := by
    filter_upwards [F.trace_bound v] with x hx
    rw [divOp,norm_smul,Pi.smul_apply,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤2)]
    have h := mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le : ‖ContinuousLinearMap.id ℝ E‖ ≤ 1)
      (norm_nonneg (F.divergence v x))
    linarith only [h,hx]
  have h' := eLpNorm_mono_ae (p := p) mark
  rw [eLpNorm_const_smul (2:ℝ) (F.gradient v) p μ,
    Real.enorm_of_nonneg (by norm_num : (0:ℝ)≤2)] at h'
  exact h'.trans ((mul_le_mul_left' h _).trans_eq (ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)).symm)

theorem derive_pairings : AdvectivePairings e l4 g4 linf F.advective F.divergencePairing := by
  letI := holder_2_4_43
  letI := holder_43_4_1
  letI := holder_4_4_2
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro a v z
    simpa only [advective,F.div_eq_integral] using F.green a v z
  · intro a v z
    exact advect_real_holder μ _ _ _ 2 4 (ENNReal.ofReal (4/3)) 4
      (F.measurable_field a) (F.measurable_gradient v) (F.measurable_field z)
      (F.l4_nonneg a) (F.energy_nonneg v) (F.l4_nonneg z) (F.l4_bound a) (F.energy_bound v) (F.l4_bound z)
  · intro a v z
    exact advect_real_holder μ _ _ _ 4 2 (ENNReal.ofReal (4/3)) 4
      (F.measurable_field a) (F.measurable_gradient v) (F.measurable_field z)
      (norm_nonneg a) (F.g4_nonneg v) (F.l4_nonneg z) (F.l2 a) (F.gradient_bound v) (F.l4_bound z)
  · intro a v z
    exact advect_real_holder μ _ _ _ 4 4 2 2
      (F.measurable_field a) (F.measurable_gradient v) (F.measurable_field z)
      (F.l4_nonneg a) (F.g4_nonneg v) (norm_nonneg z) (F.l4_bound a) (F.gradient_bound v) (F.l2 z)
  · intro a v z
    exact advect_real_holder μ _ _ _ 2 2 1 ∞
      (F.measurable_field a) (F.measurable_gradient v) (F.measurable_field z)
      (norm_nonneg a) (F.energy_nonneg v) (F.linf_nonneg z) (F.l2 a) (F.energy_bound v) (F.linf_bound z)
  · intro a v z
    exact advect_real_holder μ _ _ _ 2 ∞ 2 2
      (F.measurable_field a) (F.measurable_gradient v) (F.measurable_field z)
      (F.linf_nonneg a) (F.energy_nonneg v) (norm_nonneg z) (F.linf_bound a) (F.energy_bound v) (F.l2 z)
  · intro a v z
    have h := advect_real_holder μ _ _ _ 2 ∞ 2 2
      (F.measurable_field v) (F.div_measurable a) (F.measurable_field z)
      (F.linf_nonneg v) (mul_nonneg (by norm_num) (F.energy_nonneg a)) (norm_nonneg z)
      (F.linf_bound v) (F.div_bound a 2 (e a) (F.energy_bound a)) (F.l2 z)
    simpa only [divergencePairing,mul_comm (linf v) (2*e a)] using h
  · intro a v z
    have h := advect_real_holder μ _ _ _ 4 4 2 2
      (F.measurable_field v) (F.div_measurable a) (F.measurable_field z)
      (F.l4_nonneg v) (mul_nonneg (by norm_num) (F.g4_nonneg a)) (norm_nonneg z)
      (F.l4_bound v) (F.div_bound a 4 (g4 a) (F.gradient_bound a)) (F.l2 z)
    simpa only [divergencePairing,mul_comm (l4 v) (2*g4 a)] using h

/-- The additional finite Holder exponents for the weakly solenoidal case
are conjugate with the L² gradient by the identity in the manuscript. -/
theorem weak_holder (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1/2)
    (lr lq : V → ℝ) (hr : ∀ v,0 ≤ lr v) (hq : ∀ v,0 ≤ lq v)
    (rnorm : ∀ v,eLpNorm (F.field v) (ENNReal.ofReal (2/(1-ε))) μ ≤ ENNReal.ofReal (lr v))
    (qnorm : ∀ v,eLpNorm (F.field v) (ENNReal.ofReal (2/ε)) μ ≤ ENNReal.ofReal (lq v))
    (a z : V) :
    |F.advective a a z| ≤ lr a*e a*lq z := by
  let r := (2:ℝ)/(1-ε)
  let q := (2:ℝ)/ε
  let p := ((2:ℝ)⁻¹+r⁻¹)⁻¹
  have rp : 0 < r := div_pos (by norm_num) (by linarith)
  have qp : 0 < q := div_pos (by norm_num) hε
  have pp : 0 < p := inv_pos.mpr (add_pos (by norm_num) (inv_pos.mpr rp))
  have sum : p⁻¹+q⁻¹=1 := by
    dsimp only [p]; rw [inv_inv]
    have h := holder_exponents ε
    simp only [one_div] at h
    change r⁻¹+(2:ℝ)⁻¹+q⁻¹=1 at h
    linarith only [h]
  haveI : ENNReal.HolderTriple 2 (ENNReal.ofReal r) (ENNReal.ofReal p) := by
    simpa only [show ENNReal.ofReal (2:ℝ)=2 by norm_num] using
      holder_triple_of_real (by norm_num : (0:ℝ)<2) rp pp (by dsimp only [p]; rw [inv_inv])
  haveI : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q) := by
    simpa only [ENNReal.ofReal_one] using
      holder_triple_of_real pp qp (by norm_num : (0:ℝ)<1) (by rw [sum,inv_one])
  exact advect_real_holder μ _ _ _ 2 (ENNReal.ofReal r) (ENNReal.ofReal p) (ENNReal.ofReal q)
    (F.measurable_field a) (F.measurable_gradient a) (F.measurable_field z)
    (hr a) (F.energy_nonneg a) (hq z) (rnorm a) (F.energy_bound a) (qnorm z)

theorem exact_reverse (h : ∀ a,F.divergence a =ᵐ[μ] 0) (a z : V) :
    F.advective a a z = -F.advective a z a := by
  have eq := F.green a a z
  have zero : (∫ x,F.divergence a x*⟪F.field a x,F.field z x⟫ ∂μ)=0 := by
    rw [← integral_zero Ω ℝ]
    apply integral_congr_ae
    filter_upwards [h a] with x hx
    simp [hx]
  rw [zero,add_zero] at eq
  exact eq_neg_of_add_eq_zero_left eq

end VelocityFields
end CNSAV
