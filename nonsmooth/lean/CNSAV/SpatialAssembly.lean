import CNSAV.StrongLoad
import CNSAV.Trilinear

namespace CNSAV
open scoped RealInnerProductSpace

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Unscaled H¹ norm of an FE velocity in its L² coordinates. -/
noncomputable def energyNorm (J : H ≃L[ℝ] V) (v : V) := ‖J.symm v‖

/-- These are single Holder inequalities for the unskewed advective and
divergence integrands. The integration-by-parts identity includes the
divergence of the advector even for weakly solenoidal velocities.
Sources for these inputs are the Sobolev Green formula and advect_holder. -/
structure AdvectivePairings (e l4 g4 linf : V → ℝ)
    (adv div : V → V → V → ℝ) : Prop where
  parts : ∀ a v z, adv a v z+adv a z v+div a v z=0
  l4_l2_l4 : ∀ a v z, |adv a v z| ≤ l4 a*e v*l4 z
  l2_l4_l4 : ∀ a v z, |adv a v z| ≤ ‖a‖*g4 v*l4 z
  l4_l4_l2 : ∀ a v z, |adv a v z| ≤ l4 a*g4 v*‖z‖
  l2_l2_linf : ∀ a v z, |adv a v z| ≤ ‖a‖*e v*linf z
  linf_l2_l2 : ∀ a v z, |adv a v z| ≤ linf a*e v*‖z‖
  div_l2_linf_l2 : ∀ a v z, |div a v z| ≤ 2*e a*linf v*‖z‖
  div_l4_l4_l2 : ∀ a v z, |div a v z| ≤ 2*g4 a*l4 v*‖z‖

/-- Continuous Sobolev embeddings restricted to the FE functions.
Only the gradient and maximum norm Stokes interpolation are discrete. -/
structure SpatialNorms (J : H ≃L[ℝ] V) (l4 g4 : V → ℝ) (linf : Seminorm ℝ V) (C : ℝ) : Prop where
  l4_nonneg : ∀ v, 0 ≤ l4 v
  g4_nonneg : ∀ v, 0 ≤ g4 v
  poincare : ∀ v : V, ‖v‖ ≤ C*energyNorm J v
  embed : ∀ v, l4 v ≤ C*energyNorm J v
  ladyzhenskaya : ∀ v, l4 v ≤ C*Real.sqrt (‖v‖*energyNorm J v)
  gradient : ∀ v, g4 v ≤ C*Real.sqrt (energyNorm J v*‖stokesOperator J v‖)
  agmon : ∀ v, linf v ≤ C*Real.sqrt (‖v‖*‖stokesOperator J v‖)

theorem stokes_inverse (J : H ≃L[ℝ] V) (C : ℝ) (hC : 0 ≤ C)
    (hinv : ∀ v, energyNorm J v ≤ C*‖v‖) (v : V) :
    ‖stokesOperator J v‖ ≤ C*energyNorm J v := by
  apply riesz_norm_from_tests _ (mul_nonneg hC (norm_nonneg _))
  intro z
  rw [test_stokesOperator]
  have p := (abs_real_inner_le_norm (J.symm v) (J.symm z)).trans
    (mul_le_mul_of_nonneg_left (hinv z) (norm_nonneg _))
  unfold energyNorm at *
  nlinarith only [p]

omit [InnerProductSpace ℝ V] [CompleteSpace V] in
theorem skew_pairing_strong (e l4 g4 linf : V → ℝ) (adv div : V → V → V → ℝ)
    (a : AdvectivePairings e l4 g4 linf adv div) (x y z : V) :
    |(adv x y z-adv x z y)/2| ≤ (l4 x*g4 y+e x*linf y)*‖z‖ ∧
    |(adv y x z-adv y z x)/2| ≤ (l4 x*g4 y+e x*linf y)*‖z‖ := by
  have id x y z : (adv x y z-adv x z y)/2=adv x y z+div x y z/2 := by
    linarith [a.parts x y z]
  rw [id x y z,id y x z]
  constructor
  · have t := abs_add_le (adv x y z) (div x y z/2)
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at t
    linarith only [t,a.l4_l4_l2 x y z,a.div_l2_linf_l2 x y z]
  · have t := abs_add_le (adv y x z) (div y x z/2)
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at t
    linarith only [t,a.linf_l2_l2 y x z,a.div_l4_l4_l2 y x z]

omit [CompleteSpace H] in
theorem convection_pairing (J : H ≃L[ℝ] V) (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H) (u v z : V) :
    ⟪convectionOperator J b u v,z⟫=convectionForm J b u v z :=
  test_convectionOperator J b u v z

/-- The actual mass Riesz loads satisfy the strong L² convection estimate. -/
theorem convection_strong_from_holder (J : H ≃L[ℝ] V) (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H)
    (l4 g4 : V → ℝ) (linf : Seminorm ℝ V) (adv div : V → V → V → ℝ) {C : ℝ}
    (hC : 1 ≤ C) (norms : SpatialNorms J l4 g4 linf C)
    (holder : AdvectivePairings (energyNorm J) l4 g4 linf adv div)
    (skew : ∀ a v z,convectionForm J b a v z=(adv a v z-adv a z v)/2)
    (u v : V) :
    ‖convectionOperator J b u v‖+‖convectionOperator J b v u‖ ≤
      (2*C^2)*(Real.sqrt (‖u‖*energyNorm J u)*Real.sqrt (energyNorm J v)+
        energyNorm J u*Real.sqrt ‖v‖)*Real.sqrt ‖stokesOperator J v‖ := by
  have cp := zero_le_one.trans hC
  let Q := l4 u*g4 v+energyNorm J u*linf v
  have Qp : 0 ≤ Q := add_nonneg (mul_nonneg (norms.l4_nonneg _) (norms.g4_nonneg _))
    (mul_nonneg (norm_nonneg _) (apply_nonneg linf _))
  have huv := riesz_norm_from_tests (convectionOperator J b u v) Qp (fun z => by
    rw [convection_pairing,skew]; exact (skew_pairing_strong _ _ _ _ _ _ holder u v z).1)
  have hvu := riesz_norm_from_tests (convectionOperator J b v u) Qp (fun z => by
    rw [convection_pairing,skew]; exact (skew_pairing_strong _ _ _ _ _ _ holder u v z).2)
  have both : ‖convectionOperator J b u v‖+‖convectionOperator J b v u‖ ≤ 2*Q := by
    linarith only [huv,hvu]
  have p := strong_convection (norm_nonneg (J.symm u)) (norm_nonneg v) (norm_nonneg (J.symm v))
    (norms.g4_nonneg v) cp (show (0:ℝ) ≤ 2 by norm_num) (norms.ladyzhenskaya u)
    (norms.gradient v) (norms.agmon v) both
  have ext := mul_nonneg (mul_nonneg (norm_nonneg (J.symm u)) (Real.sqrt_nonneg ‖v‖))
    (Real.sqrt_nonneg ‖stokesOperator J v‖)
  unfold energyNorm
  nlinarith only [p,mul_nonneg (mul_nonneg cp (sub_nonneg.mpr hC)) ext]

/-- The L∞ inverse and discrete Agmon estimates use a single constant
after expressing the Stokes operator in viscosity units. -/
theorem inverse_control_from_estimates (J : H ≃L[ℝ] V) (linf : Seminorm ℝ V)
    (h ν C : ℝ) (hh : 0 < h) (hv : 0 < ν) (hc : 0 ≤ C)
    (energy : ∀ v,energyNorm J v ≤ C/h*‖v‖)
    (maximum : ∀ v,linf v ≤ C/h*‖v‖)
    (agmon : ∀ v,linf v ≤ C*Real.sqrt (‖v‖*‖stokesOperator J v‖)) :
    InverseControl J linf h ν (C*(1+ν+1/Real.sqrt ν)) := by
  let s := Real.sqrt ν
  let K := C*(1+ν+1/s)
  have hp : 0 < s := Real.sqrt_pos.mpr hv
  have C1 : C ≤ K := by dsimp [K]; nlinarith [mul_nonneg hc hv.le,mul_nonneg hc (one_div_nonneg.mpr hp.le)]
  have C2 : C*ν ≤ K := by dsimp [K]; nlinarith [mul_nonneg hc (one_div_nonneg.mpr hp.le)]
  have C3 : C/s ≤ K := by dsimp [K]; simp only [div_eq_mul_inv]; nlinarith [mul_nonneg hc hv.le]
  refine ⟨?_,?_,?_,?_⟩
  · intro v
    exact (energy v).trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right C1 hh.le) (norm_nonneg _))
  · intro v
    have p := stokes_inverse J (C/h) (div_nonneg hc hh.le) energy v
    rw [norm_smul,Real.norm_of_nonneg hv.le]
    have q := mul_le_mul_of_nonneg_left p hv.le
    change _ ≤ K/h*energyNorm J v
    have r := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right C2 hh.le) (norm_nonneg (J.symm v))
    simp only [div_eq_mul_inv] at r q ⊢
    unfold energyNorm at q ⊢
    linarith only [r,q]
  · intro v
    exact (maximum v).trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right C1 hh.le) (norm_nonneg _))
  · intro v
    rw [norm_smul,Real.norm_of_nonneg hv.le, mul_left_comm,Real.sqrt_mul hv.le]
    refine (agmon v).trans ?_
    have hfac : C ≤ K*s := (div_le_iff₀ hp).mp C3
    change C*Real.sqrt (‖v‖*‖stokesOperator J v‖) ≤
      K*(s*Real.sqrt (‖v‖*‖stokesOperator J v‖))
    simpa only [s,mul_assoc] using mul_le_mul_of_nonneg_right hfac (Real.sqrt_nonneg (‖v‖*‖stokesOperator J v‖))

end CNSAV
