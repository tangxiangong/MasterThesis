import CNSAV.Convergence
import CNSAV.ExactSteps

namespace CNSAV
open scoped RealInnerProductSpace
variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The same stiffness and convection tested in the L² copy of V_h.
These are the bilinear and trilinear maps consumed by the error theorem. -/
noncomputable def stiffnessForm (J : H ≃L[ℝ] V) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v => ⟪J.symm u,J.symm v⟫)
    (by intros; simp [inner_add_left]) (by intros; simp [real_inner_smul_left])
    (by intros; simp [inner_add_right]) (by intros; simp [real_inner_smul_right])

noncomputable def convectionForm (J : H ≃L[ℝ] V) (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H) :
    V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v => ((b (J.symm u) (J.symm v)).comp J.symm.toContinuousLinearMap).toLinearMap)
    (by intros; ext z; simp) (by intros; ext z; simp)
    (by intros; ext z; simp) (by intros; ext z; simp)

theorem stiffnessForm_norm (J : H ≃L[ℝ] V) (u : V) :
    stiffnessForm J u u=‖J.symm u‖^2 := real_inner_self_eq_norm_sq _

/-- Test a computed dual residual against the mass-space vector with the
correct energy norm. No spatial inverse constant is lost in this step. -/
theorem pull_residual (J : H ≃L[ℝ] V) (r : StrongDual ℝ H) (v : V) {ρ : ℝ}
    (h : ‖r‖ ≤ ρ) :
    |(r.comp J.symm.toContinuousLinearMap) v| ≤ ρ*‖J.symm v‖ :=
  (r.le_opNorm _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

/-- This weak velocity test is an identity at every exact trajectory
once the residual has been defined. Its norm is estimated separately
by exact_cn_velocity (or the startup residual lemma). -/
theorem weak_residual_step [CompleteSpace H] [CompleteSpace V]
    (J : H ≃L[ℝ] V) (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H)
    (U old Q X : H) (k ν β S : ℝ) (hk : 0 < k) (v : V) :
    let rv := (1/k) • massDual J (J (U-old))+ν • innerSL ℝ Q+(β*S) • b X X
    ⟪J U-J old,v⟫+k*ν*stiffnessForm J (J Q) v+
      k*β*S*convectionForm J b (J X) (J X) v = k*rv (J.symm v) := by
  dsimp only
  change ⟪J U-J old,v⟫+k*ν*⟪J.symm (J Q),J.symm v⟫+
    k*β*S*b (J.symm (J X)) (J.symm (J X)) (J.symm v) = _
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    test_massDual,ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.symm_apply_apply,
    innerSL_apply,map_sub,ContinuousLinearMap.sub_apply,inner_sub_left]
  field_simp

theorem predictor_embed (J : H ≃L[ℝ] V) (r : ℝ) (w : ℕ → H) (i : ℕ) :
    predictor r (fun n => J (w n)) i=J (predictor r w i) := by simp [predictor]
theorem midpoint_embed (J : H ≃L[ℝ] V) (w : ℕ → H) (i : ℕ) :
    midpoint (fun n => J (w n)) i=J (midpoint w i) := by simp [midpoint,stage]

/-- Recover the strong velocity and scalar update from the weak FE
step by testing the L² Riesz equality against arbitrary v. -/
theorem strong_step [CompleteSpace H] [CompleteSpace V] (J : H ≃L[ℝ] V)
    (B : H →L[ℝ] H →L[ℝ] StrongDual ℝ H) (Y U old : V) (s prev θ k ν γ β : ℝ)
    (h : Step θ k ν γ β (fun v z => stiffnessForm J v z) (convectionForm J B Y Y) U old s prev) :
    let Q := stage θ U old
    let Z := θ*s+(1-θ)*prev
    let G := convectionOperator J B Y Y
    U-old+k • (ν • stokesOperator J Q+(β*Z) • G)=0 ∧ s-prev=k*(-γ*Z+β*⟪G,Q⟫) := by
  let Q := stage θ U old
  let Z := θ*s+(1-θ)*prev
  let G := convectionOperator J B Y Y
  constructor
  · apply ext_inner_right ℝ
    intro v
    have equation := h.momentum v
    change ⟪U-old,v⟫+k*ν*⟪J.symm Q,J.symm v⟫+k*β*Z*B (J.symm Y) (J.symm Y) (J.symm v)=0 at equation
    simp only [inner_add_left,real_inner_smul_left,inner_zero_left,test_stokesOperator,test_convectionOperator]
    dsimp only [Q,Z] at equation
    linarith only [equation]
  · have hh := h.scalar
    rw [test_convectionOperator]
    change s-prev+k*γ*Z=k*β*B (J.symm Y) (J.symm Y) (J.symm Q) at hh
    change s-prev=k*(-γ*Z+β*B (J.symm Y) (J.symm Y) (J.symm Q))
    linarith

end CNSAV
