import CNSAV.GalerkinSteps

namespace CNSAV
open scoped RealInnerProductSpace

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

def regK (t : ℕ → ℝ) (i : ℕ) := t (i+3)-t (i+2)
noncomputable def regRatio (t : ℕ → ℝ) (i : ℕ) := regK t i/(t (i+2)-t (i+1))
def sampleNodes {E : Type*} (t : ℕ → ℝ) (f : ℝ → E) (i : ℕ) := f (t (i+1))
noncomputable def sampleScalar (t : ℕ → ℝ) (γ : ℝ) := sampleNodes t (fun x => Real.exp (-γ*x))

/-- Residual of the exact nodes, in the energy dual. Index zero is
the first regular step, from the second startup endpoint to the third node. -/
noncomputable def sampledVelocityResidual (J : H ≃L[ℝ] V)
    (B : H →L[ℝ] H →L[ℝ] StrongDual ℝ H) (t : ℕ → ℝ) (w : ℝ → H) (ν γ : ℝ) (i : ℕ) :=
  let u := sampleNodes t w
  let X := predictor (regRatio t i) u i
  let W := midpoint u i
  let c := beta γ t (i+2)*midpointS (sampleScalar t γ) i
  (1/regK t i) • massDual J (J (u (i+2)-u (i+1)))+ν • innerSL ℝ W+c • B X X

noncomputable def sampledScalarResidual (B : H →L[ℝ] H →L[ℝ] StrongDual ℝ H)
    (t : ℕ → ℝ) (w : ℝ → H) (γ : ℝ) (i : ℕ) :=
  let u := sampleNodes t w
  let X := predictor (regRatio t i) u i
  let s := sampleScalar t γ
  (s (i+2)-s (i+1))/regK t i+γ*midpointS s i-beta γ t (i+2)*B X X (midpoint u i)

/-- The exact-node residuals and the BE/CN numerical trajectory satisfy
the regular error theorem's weak equations, with the original indexing. -/
theorem sampled_regular_steps (J : H ≃L[ℝ] V) (B : H →L[ℝ] H →L[ℝ] StrongDual ℝ H)
    (w : ℝ → H) (t : ℕ → ℝ) (ν γ : ℝ) (N : ℕ) (U : ℕ → V) (S : ℕ → ℝ) (u₀ : V)
    (sol : Trajectory (N+2) t ν γ u₀ (fun v z => stiffnessForm J v z)
      (fun a b c => convectionForm J B a b c) U S) :
    RegularSteps N (fun i => J (sampleNodes t w i)) (fun i => U (i+1))
      (sampleScalar t γ) (fun i => S (i+1)) (regK t) (regRatio t)
      (fun i => beta γ t (i+2)) ν γ (stiffnessForm J) (convectionForm J B)
      (fun i => ((sampledVelocityResidual J B t w ν γ i).comp J.symm.toContinuousLinearMap).toLinearMap)
      (sampledScalarResidual B t w γ) := by
  constructor
  · intro i hi
    have hh := sol.weak_step (i+2) (by omega)
    simpa [theta,history,regK,regRatio,predictor,midpointS,midpoint,show ¬i+2<2 by omega] using hh.scalar
  · intro i hi v
    let u := sampleNodes t w
    have h := weak_residual_step J B (u (i+2)) (u (i+1)) (midpoint u i)
      (predictor (regRatio t i) u i) (regK t i) ν (beta γ t (i+2)) (midpointS (sampleScalar t γ) i)
      (sub_pos.mpr (sol.increasing (i+2) (by omega))) v
    dsimp only at h
    have num : ⟪U (i+3)-U (i+2),v⟫+regK t i*ν*stiffnessForm J (midpoint (fun j => U (j+1)) i) v+
        regK t i*beta γ t (i+2)*midpointS (fun j => S (j+1)) i*
          convectionForm J B (predictor (regRatio t i) (fun j => U (j+1)) i)
            (predictor (regRatio t i) (fun j => U (j+1)) i) v=0 := by
      simpa [theta,history,regK,regRatio,predictor,midpointS,midpoint,show ¬i+2<2 by omega]
        using (sol.weak_step (i+2) (by omega)).momentum v
    rw [num,sub_zero]
    simpa only [midpoint_embed,predictor_embed,sampledVelocityResidual,
      ContinuousLinearMap.coe_coe,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe] using h
  · intro i hi
    let s := sampleScalar t γ
    let u := sampleNodes t w
    let X := predictor (regRatio t i) u i
    have hk : 0 < regK t i := sub_pos.mpr (sol.increasing (i+2) (by omega))
    rw [predictor_embed,midpoint_embed]
    change s (i+2)-s (i+1)+regK t i*γ*midpointS s i =
      regK t i*(((s (i+2)-s (i+1))/regK t i+γ*midpointS s i -
      beta γ t (i+2)*B X X (midpoint u i))+
      beta γ t (i+2)*B (J.symm (J X)) (J.symm (J X)) (J.symm (J (midpoint u i))))
    simp only [ContinuousLinearEquiv.symm_apply_apply]
    field_simp
    ring

theorem sampled_midpoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (t : ℕ → ℝ) (w : ℝ → E) (i : ℕ) :
    midpoint (sampleNodes t w) i=(1/2:ℝ) • (w (t (i+2))+w (t (i+3))) := by
  simp only [midpoint,stage,sampleNodes,smul_add]
  rw [show (1:ℝ)-1/2=1/2 by norm_num,add_comm]

theorem sampled_midpoint_scalar (t : ℕ → ℝ) (γ : ℝ) (i : ℕ) :
    midpointS (sampleScalar t γ) i =
      (Real.exp (-γ*t (i+2))+Real.exp (-γ*t (i+3)))/2 := by
  dsimp [midpointS,sampleScalar,sampleNodes]; ring

theorem regular_beta (t : ℕ → ℝ) (γ : ℝ) (i : ℕ) :
    beta γ t (i+2)=Real.exp (γ*((t (i+2)+t (i+3))/2)) := by
  simp [beta,add_comm (t (i+3)),show ¬i+2<2 by omega]

set_option maxHeartbeats 800000 in
/-- One local consistency constant for both residuals used in
sampled_regular_steps. No numerical velocity occurs in the bound. -/
theorem sampled_consistency (J : H ≃L[ℝ] V) (B : H →L[ℝ] H →L[ℝ] StrongDual ℝ H)
    (t : ℕ → ℝ) (w y η : ℝ → H) {T ν γ K L inv R P : ℝ} (i : ℕ)
    (hc : t (i+1)<t (i+2)) (ha : t (i+2)<t (i+3)) (ha₀ : 0 ≤ t (i+2)) (hT : t (i+3) ≤ T)
    (hγ : 0 ≤ γ) (hν : 0 ≤ ν) (hK : 0 ≤ K) (hL : 0 ≤ L) (hI : 1 ≤ inv)
    (ratio : regRatio t i/2 ≤ R) (patch : t (i+3)-t (i+1) ≤ P*regK t i)
    (skew : ∀ v, B v v v=0) (conv : ∀ u v, ‖B u v‖ ≤ L*‖u‖*‖v‖)
    (hw : ∀ t, HasDerivAt w (y t) t) (hy : ∀ t, HasDerivAt y (η t) t) (cη : Continuous η)
    (ode : ∀ x ∈ Set.Icc (t (i+2)) (t (i+3)), J (y x)+ν • stokesOperator J (J (w x))+
      convectionOperator J B (J (w x)) (J (w x))=0)
    (smooth : ∀ x ∈ Set.Icc (t (i+1)) (t (i+3)),
      ‖w x‖ ≤ K ∧ ‖y x‖ ≤ K*inv ∧ ‖η x‖ ≤ K*inv^2) :
    let Kx := (1+2*R)*K
    let Cv := ν*K/2+Real.exp (γ*T)*γ^2*(L*Kx^2)+(2*L*Kx*((1+R)*K*P^2)+6*L*K^2)
    let Cs := γ^3/2+Real.exp (γ*T)*L*Kx^2*(K+(1+R)*K*P^2)
    ‖sampledVelocityResidual J B t w ν γ i‖ ≤ Cv*(regK t i*inv)^2 ∧
      |sampledScalarResidual B t w γ i| ≤ Cs*(regK t i*inv)^2 := by
  let a := t (i+2)
  let z := t (i+3)
  let c := t (i+1)
  let r := (z-a)/(2*(a-c))
  let X := (1+r) • w a-r • w c
  let W := (1/2:ℝ) • (w a+w z)
  have rdef : regRatio t i/2=r := by dsimp [regRatio,regK,r,z,a,c]; field_simp [ne_of_gt (sub_pos.mpr hc)]
  have xdef : predictor (regRatio t i) (sampleNodes t w) i=X := by
    unfold predictor; rw [rdef]; rfl
  rw [rdef] at ratio
  have vel := exact_cn_velocity J B w y η hc ha ha₀ hT hγ hν hK hL hI ratio patch
    conv hw hy cη ode smooth
  have sc := cn_scalar_residual w y η (fun u v q => B u v q) hc ha ha₀ hT hγ hK hL hI
    ratio patch hw hy (fun x hx => ⟨(smooth x hx).1,(smooth x hx).2.2⟩)
    (fun u v q => ((B u v).le_opNorm q).trans (mul_le_mul_of_nonneg_right (conv u v) (norm_nonneg q)))
  constructor
  · dsimp only [sampledVelocityResidual]
    rw [xdef,sampled_midpoint,sampled_midpoint_scalar,regular_beta]
    exact vel
  · dsimp only [sampledScalarResidual]
    rw [xdef,sampled_midpoint,sampled_midpoint_scalar,regular_beta]
    let ss := fun x : ℝ => Real.exp (-γ*x)
    have id := exact_scalar_residual B X W a z γ (Real.exp (γ*((a+z)/2))) ((ss a+ss z)/2) (skew X)
    change |(ss z-ss a)/(z-a)+γ*((ss a+ss z)/2)-Real.exp (γ*((a+z)/2))*B X X W| ≤ _
    rw [id]; exact sc

end CNSAV
