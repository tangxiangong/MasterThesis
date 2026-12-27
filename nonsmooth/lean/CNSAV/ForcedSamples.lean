import CNSAV.BodyForce
import CNSAV.StartupSamples

/-! Exact cancellation of the integrated load before estimating Taylor
remainders, and its use in the regular-step error theorems. -/
namespace CNSAV
open Set MeasureTheory
open scoped RealInnerProductSpace

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The integrated Galerkin equation with a weak interval average. This
form does not require a derivative or a point value of the load at zero. -/
def IntervalBalance (J : H ≃L[ℝ] V) (B : H →L[ℝ] H →L[ℝ] StrongDual ℝ H)
    (w : ℝ → H) (a b : ℝ) (F : V) : Prop :=
  massDual J (J (w b-w a)) =
    (b-a) • massDual J F - innerSL ℝ (∫ t in a..b,w t) - (∫ t in a..b,B (w t) (w t))

/-- In the weak velocity residual the interval average cancels exactly.
Both the Euler sample and the extrapolated midpoint sample use this identity. -/
theorem forced_averaged_residual (J : H ≃L[ℝ] V) (B : H →L[ℝ] H →L[ℝ] StrongDual ℝ H)
    (w : ℝ → H) (a b c : ℝ) (W X : H) (F : V) (hab : a < b)
    (balance : IntervalBalance J B w a b F) :
    let k := b-a
    (1/k) • massDual J (J (w b-w a))+innerSL ℝ W+c • B X X-massDual J F =
      innerSL ℝ (W-(1/k) • (∫ t in a..b,w t))+
      (c-1) • B X X+(B X X-(1/k) • (∫ t in a..b,B (w t) (w t))) := by
  dsimp only
  unfold IntervalBalance at balance
  rw [balance,smul_sub,smul_sub,smul_smul,one_div,inv_mul_cancel₀ (sub_pos.mpr hab).ne',
    one_smul,map_sub,map_smul]
  module

/-- At startup a bounded Galerkin energy norm controls both corrected
residuals uniformly in the magnitude of the averaged force. -/
theorem forced_startup_consistency (J : H ≃L[ℝ] V) (B : H →L[ℝ] H →L[ℝ] StrongDual ℝ H)
    (w : ℝ → H) (F : V) {a b T γ K L : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T)
    (hγ : 0 ≤ γ) (hL : 0 ≤ L) (bounded : ∀ x ∈ Icc a b, ‖w x‖ ≤ K)
    (skew : ∀ v, B v v v=0) (conv : ∀ u v, ‖B u v‖ ≤ L*‖u‖*‖v‖)
    (balance : IntervalBalance J B w a b F) :
    ‖beVelocityResidual J B w a b 1 γ-massDual J F‖ ≤ 2*K+2*L*K^2 ∧
    |beScalarResidual B w a b γ| ≤ 2*γ+Real.exp (γ*T)*L*K^3 := by
  have vel := forced_averaged_residual J B w a b 1 (w b) (w a) F hab balance
  have bv := startup_velocity_residual (innerSL ℝ) B w hab zero_le_one hL bounded
    (fun v => (innerSL_apply_norm ℝ v).le) conv
  have bs := startup_scalar_residual w (fun u v z => B u v z) ha hab hb hγ hL bounded
    (fun u v z => ((B u v).le_opNorm z).trans (mul_le_mul_of_nonneg_right (conv u v) (norm_nonneg _)))
  constructor
  · unfold beVelocityResidual
    dsimp only at vel bv
    rw [startup_scalar_factor,one_smul,vel]
    simpa using bv
  · have h := exact_scalar_residual B (w a) (w b) a b γ (Real.exp (γ*b)) (Real.exp (-γ*b)) (skew _)
    dsimp only at h bs
    unfold beScalarResidual
    rw [h,map_sub,skew,sub_zero]
    exact bs

/-- A computed forced trajectory satisfies the common error equations
used by the mixed and exact-divergence convergence estimates. The
velocity residual is corrected in the energy dual, before taking norms. -/
theorem forced_regular_steps (J : H ≃L[ℝ] V) (B : H →L[ℝ] H →L[ℝ] StrongDual ℝ H)
    (w : ℝ → H) (t : ℕ → ℝ) (γ : ℝ) (F : ℕ → V) (N : ℕ) (U : ℕ → V) (S : ℕ → ℝ) (u₀ : V)
    (sol : ForcedTrajectory (N+2) t γ u₀ (fun v z => stiffnessForm J v z)
      (fun a b c => convectionForm J B a b c) F U S) :
    RegularSteps N (fun i => J (sampleNodes t w i)) (fun i => U (i+1))
      (sampleScalar t γ) (fun i => S (i+1)) (regK t) (regRatio t)
      (fun i => beta γ t (i+2)) 1 γ (stiffnessForm J) (convectionForm J B)
      (fun i => ((sampledVelocityResidual J B t w 1 γ i-massDual J (F (i+2))).comp J.symm.toContinuousLinearMap).toLinearMap)
      (sampledScalarResidual B t w γ) := by
  constructor
  · intro i hi
    have hh := sol.weak_step (i+2) (by omega)
    simpa [theta,history,regK,regRatio,predictor,midpointS,midpoint,stepSize,show ¬i+2<2 by omega] using hh.scalar
  · intro i hi v
    let u := sampleNodes t w
    have h := weak_residual_step J B (u (i+2)) (u (i+1)) (midpoint u i)
      (predictor (regRatio t i) u i) (regK t i) 1 (beta γ t (i+2)) (midpointS (sampleScalar t γ) i)
      (sub_pos.mpr (sol.increasing (i+2) (by omega))) v
    dsimp only at h
    have num : ⟪U (i+3)-U (i+2),v⟫+regK t i*1*stiffnessForm J (midpoint (fun j => U (j+1)) i) v+
        regK t i*beta γ t (i+2)*midpointS (fun j => S (j+1)) i*
          convectionForm J B (predictor (regRatio t i) (fun j => U (j+1)) i)
            (predictor (regRatio t i) (fun j => U (j+1)) i) v=regK t i*⟪F (i+2),v⟫ := by
      simpa [theta,history,regK,regRatio,predictor,midpointS,midpoint,stepSize,show ¬i+2<2 by omega]
        using (sol.weak_step (i+2) (by omega)).momentum v
    rw [num,ContinuousLinearMap.coe_coe,ContinuousLinearMap.comp_apply,ContinuousLinearMap.sub_apply,
      ContinuousLinearEquiv.coe_coe,test_massDual,ContinuousLinearEquiv.apply_symm_apply,mul_sub]
    apply congrArg (fun x => x-regK t i*⟪F (i+2),v⟫)
    simpa only [midpoint_embed,predictor_embed,sampledVelocityResidual] using h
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

end CNSAV
