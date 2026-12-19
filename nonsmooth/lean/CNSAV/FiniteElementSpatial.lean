import CNSAV.StokesLift
import CNSAV.HolderPairings
import CNSAV.ConvectionControl

namespace CNSAV
open MeasureTheory
open scoped ENNReal

variable {H V X E Ω F : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace Ω] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

noncomputable def interpolationConstant (C : ℝ) :=
  let D := C*(1+C)
  max C (max 1 (D^2+2*D^2*Real.sqrt D))

omit [CompleteSpace E] in
/-- Given a discrete Stokes lift, the continuous Sobolev constants and
the mesh estimates, derive both discrete interpolation bounds by
cell averaging with the uniform constant `interpolationConstant C`. -/
theorem spatial_norms_from_lift (J : H ≃L[ℝ] V) (mass : V →ₗᵢ[ℝ] E) (energy : H →ₗᵢ[ℝ] X)
    (inc : X →L[ℝ] E) (S : Submodule ℝ X) (grad4 : Seminorm ℝ X)
    (l4 : V → ℝ) (linf : Seminorm ℝ V) (h C : ℝ) (hh : 0 < h) (hc : 1 ≤ C)
    (data : StokesLiftData J mass energy inc S grad4 h C)
    (poincare : ∀ x,‖inc x‖ ≤ C*‖x‖) (nonneg4 : ∀ v,0 ≤ l4 v)
    (embed4 : ∀ v,l4 v ≤ C*energyNorm J v)
    (interpolate4 : ∀ v,l4 v ≤ C*Real.sqrt (‖v‖*energyNorm J v))
    (continuousGN : ∀ v,(linf v)^6 ≤ C*‖v‖^2*(grad4 (energy (J.symm v)))^4) :
    SpatialNorms J l4 (fun v => grad4 (energy (J.symm v))) linf (interpolationConstant C) := by
  let K := interpolationConstant C
  have K1 : 1 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hCK : C ≤ K := le_max_left _ _
  have hG v : grad4 (energy (J.symm v)) ≤ K*Real.sqrt (energyNorm J v*‖stokesOperator J v‖) :=
    (gradient_from_stokes_lift J mass energy inc S grad4 h C hh hc data v).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (Real.sqrt_nonneg _))
  refine ⟨nonneg4,fun v => apply_nonneg grad4 _,?_,?_,?_,hG,?_⟩
  · intro v
    have w := poincare (energy (J.symm v))
    rw [data.commuting,ContinuousLinearEquiv.apply_symm_apply,mass.norm_map,energy.norm_map] at w
    exact w.trans (mul_le_mul_of_nonneg_right hCK (norm_nonneg _))
  · intro v
    exact (embed4 v).trans (mul_le_mul_of_nonneg_right hCK (norm_nonneg (J.symm v)))
  · intro v
    exact (interpolate4 v).trans (mul_le_mul_of_nonneg_right hCK (Real.sqrt_nonneg _))
  · intro v
    apply agmon_from_gradient J linf (fun v => grad4 (energy (J.symm v))) K K1
      (fun v => apply_nonneg grad4 _) hG (fun z => ?_) v
    exact (continuousGN z).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCK (sq_nonneg _))
        (pow_nonneg (apply_nonneg grad4 _) 4))

/-- Additional Sobolev interpolation required by the weakly solenoidal
branch. The strong branch instead uses a.e. zero divergence. -/
structure WeakSobolev {Ω F V : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [NormedAddCommGroup V] {μ : Measure Ω} {e l4 g4 linf : V → ℝ}
    (fields : VelocityFields (E := F) μ e l4 g4 linf) (ε C : ℝ) where
  lr : V → ℝ
  lq : V → ℝ
  hr : ∀ v,0 ≤ lr v
  hq : ∀ v,0 ≤ lq v
  rnorm : ∀ v,eLpNorm (fields.field v) (ENNReal.ofReal (2/(1-ε))) μ ≤ ENNReal.ofReal (lr v)
  qnorm : ∀ v,eLpNorm (fields.field v) (ENNReal.ofReal (2/ε)) μ ≤ ENNReal.ofReal (lq v)
  interpolate : ∀ v,lr v ≤ C*‖v‖^(1-ε)*(e v)^ε
  embed : ∀ v,lq v ≤ C*e v

/-- Exact incompressibility gives χ=1. General weak incompressibility
uses a fixed ε and χ=1+ε. These are the same conditions in the theorem. -/
def DivergenceRegime {μ : Measure Ω} {e l4 g4 linf : V → ℝ}
    (fields : VelocityFields (E := F) μ e l4 g4 linf) (ε C χ : ℝ) : Prop :=
  (χ=1 ∧ ∀ v,fields.divergence v =ᵐ[μ] 0) ∨
  (χ=1+ε ∧ Nonempty (WeakSobolev fields ε C))

omit [InnerProductSpace ℝ V] [CompleteSpace V] in
theorem divergence_exponent {μ : Measure Ω} {e l4 g4 linf : V → ℝ}
    {fields : VelocityFields (E := F) μ e l4 g4 linf} {ε C χ : ℝ}
    (hp : 0 ≤ ε) (regime : DivergenceRegime fields ε C χ) : 1 ≤ χ := by
  rcases regime with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> linarith

omit [CompleteSpace H] [CompleteSpace V] in
/-- For exactly solenoidal velocity fields, interpolation with constant
`C` and the skew representation of `b` control its quadratic difference
on the predictor error `d` tested against `v`, with no inverse factor. -/
theorem exact_quadratic_energy (J : H ≃L[ℝ] V)
    (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H) {μ : Measure Ω} {l4 g4 linf : V → ℝ}
    (fields : VelocityFields (E := F) μ (energyNorm J) l4 g4 linf) {C : ℝ}
    (exactDiv : ∀ v, fields.divergence v =ᵐ[μ] 0)
    (interp : ∀ v, l4 v ≤ C*Real.sqrt (‖v‖*energyNorm J v))
    (skew : ∀ a v z, convectionForm J b a v z=(fields.advective a v z-fields.advective a z v)/2)
    (d v : V) :
    |convectionForm J b d d v| ≤ C^2*‖d‖*energyNorm J d*energyNorm J v := by
  rw [skew,fields.exact_reverse exactDiv d v,
    show (-fields.advective d v d-fields.advective d v d)/2 = -fields.advective d v d by ring,
    abs_neg]
  have sq := pow_le_pow_left₀ (fields.l4_nonneg d) (interp d) 2
  rw [mul_pow,Real.sq_sqrt (mul_nonneg (norm_nonneg d) (show 0 ≤ energyNorm J d from norm_nonneg _))] at sq
  nlinarith only [fields.derive_pairings.l4_l2_l4 d v d,
    mul_le_mul_of_nonneg_right sq (show 0 ≤ energyNorm J v from norm_nonneg _)]

noncomputable def quadraticConstant (C ε : ℝ) :=
  let D := C^2
  D^2*D^ε*D+D^2

set_option maxHeartbeats 1000000 in
omit [CompleteSpace H] [CompleteSpace V] in
theorem quadratic_from_incompressibility (J : H ≃L[ℝ] V)
    (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H) {μ : Measure Ω} (l4 g4 linf : V → ℝ)
    (fields : VelocityFields (E := F) μ (energyNorm J) l4 g4 linf)
    (C h ε χ : ℝ) (hc : 1 ≤ C) (hh : 0 < h) (hh1 : h ≤ 1) (he : 0 < ε) (he1 : ε ≤ 1/2)
    (regime : DivergenceRegime fields ε C χ)
    (inverse : ∀ v,energyNorm J v ≤ C/h*‖v‖)
    (interp : ∀ v,l4 v ≤ C*Real.sqrt (‖v‖*energyNorm J v))
    (skew : ∀ a v z,convectionForm J b a v z=(fields.advective a v z-fields.advective a z v)/2) :
    ∀ d v, |convectionForm J b d d v| ≤ (quadraticConstant C ε*h^(-χ)*‖d‖^2)*energyNorm J v := by
  let D := C^2
  let Q := quadraticConstant C ε
  have c0 := zero_le_one.trans hc
  have d0 : 0 ≤ D := sq_nonneg _
  have dc : C ≤ D := by
    dsimp [D]; nlinarith only [mul_nonneg c0 (sub_nonneg.mpr hc)]
  have en v : 0 ≤ energyNorm J v := norm_nonneg _
  have vinv v : energyNorm J v ≤ D/h*‖v‖ := (inverse v).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right dc hh.le) (norm_nonneg _))
  intro d v
  have sq := pow_le_pow_left₀ (fields.l4_nonneg d) (interp d) 2
  rw [mul_pow,Real.sq_sqrt (mul_nonneg (norm_nonneg d) (en d))] at sq
  have sq' : (l4 d)^2 ≤ D*‖d‖*energyNorm J d := by dsimp [D]; linarith only [sq]
  have v₁ : |fields.advective d v d| ≤ (l4 d)^2*energyNorm J v := by
    have h := fields.derive_pairings.l4_l2_l4 d v d
    linarith only [h]
  rw [skew]
  change _ ≤ (Q*h^(-χ)*‖d‖^2)*energyNorm J v
  rcases regime with ⟨rfl,exactDiv⟩ | ⟨rfl,⟨weak⟩⟩
  · have id := fields.exact_reverse exactDiv d v
    rw [id,show (-fields.advective d v d-fields.advective d v d)/2 =
      -fields.advective d v d by ring,abs_neg]
    have sharp : |fields.advective d v d| ≤ D^2*h⁻¹*‖d‖^2*energyNorm J v := by
      have q := v₁.trans (mul_le_mul_of_nonneg_right sq' (en v))
      have i := mul_le_mul_of_nonneg_left (vinv d)
        (mul_nonneg (mul_nonneg d0 (norm_nonneg d)) (en v))
      simp only [div_eq_mul_inv] at i
      linarith only [q,i]
    rw [Real.rpow_neg_one]
    refine sharp.trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (mul_nonneg (mul_nonneg (sq_nonneg D) (Real.rpow_nonneg d0 _)) d0))
        (inv_nonneg.mpr hh.le)) (sq_nonneg _)) (en v)
  · have bound := quadratic_form_estimates fields.advective (energyNorm J) l4 weak.lr weak.lq d v
      hh hh1 he he1 d0 (en d) (en v) (weak.hq v) (vinv d) sq'
      ((weak.interpolate d).trans (by
        have p := mul_nonneg (Real.rpow_nonneg (norm_nonneg d) (1-ε)) (Real.rpow_nonneg (en d) ε)
        nlinarith only [mul_le_mul_of_nonneg_right dc p]))
      ((weak.embed v).trans (mul_le_mul_of_nonneg_right dc (en v)))
      (fields.weak_holder ε he he1 weak.lr weak.lq weak.hr weak.hq weak.rnorm weak.qnorm d v) v₁
    exact bound.2

end CNSAV
