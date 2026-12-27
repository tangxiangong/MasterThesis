import CNSAV.Sampled
import CNSAV.Startup

namespace CNSAV
open Set MeasureTheory
open scoped RealInnerProductSpace

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

noncomputable def beVelocityResidual (J : H ≃L[ℝ] V) (B : H →L[ℝ] H →L[ℝ] StrongDual ℝ H)
    (w : ℝ → H) (a b ν γ : ℝ) :=
  (1/(b-a)) • massDual J (J (w b-w a))+ν • innerSL ℝ (w b)+
    (Real.exp (γ*b)*Real.exp (-γ*b)) • B (w a) (w a)

noncomputable def beScalarResidual (B : H →L[ℝ] H →L[ℝ] StrongDual ℝ H)
    (w : ℝ → H) (a b γ : ℝ) :=
  (Real.exp (-γ*b)-Real.exp (-γ*a))/(b-a)+γ*Real.exp (-γ*b)-
    Real.exp (γ*b)*B (w a) (w a) (w b)

theorem exact_startup_consistency (J : H ≃L[ℝ] V) (B : H →L[ℝ] H →L[ℝ] StrongDual ℝ H)
    (w : ℝ → H) {a b T ν γ K L : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T)
    (hν : 0 ≤ ν) (hγ : 0 ≤ γ) (hL : 0 ≤ L) (hw : Continuous w)
    (bounded : ∀ x ∈ Icc a b, ‖w x‖ ≤ K)
    (skew : ∀ v, B v v v=0) (conv : ∀ u v, ‖B u v‖ ≤ L*‖u‖*‖v‖)
    (ode : ∀ x ∈ Icc a b, HasDerivAt (fun t => massDual J (J (w t)))
      (-(ν • innerSL ℝ (w x)+B (w x) (w x))) x) :
    ‖beVelocityResidual J B w a b ν γ‖ ≤ 2*ν*K+2*L*K^2 ∧
    |beScalarResidual B w a b γ| ≤ 2*γ+Real.exp (γ*T)*L*K^3 := by
  let mass := (massDual J).comp J.toContinuousLinearMap
  have vel := exact_velocity_residual mass (innerSL ℝ) B w (w b) (w a) a b ν 1 hw
    (fun x hx => ode x (by simpa [min_eq_left hab.le,max_eq_right hab.le] using hx))
  have bv := startup_velocity_residual (innerSL ℝ) B w hab hν hL bounded
    (fun v => (innerSL_apply_norm ℝ v).le) conv
  have bs := startup_scalar_residual w (fun u v z => B u v z) ha hab hb hγ hL bounded
    (fun u v z => ((B u v).le_opNorm z).trans (mul_le_mul_of_nonneg_right (conv u v) (norm_nonneg _)))
  constructor
  · unfold beVelocityResidual; rw [startup_scalar_factor]
    dsimp only at vel bv
    change ‖(1/(b-a)) • mass (w b-w a)+ν • innerSL ℝ (w b)+(1:ℝ) • B (w a) (w a)‖ ≤ _
    rw [vel]; simpa using bv
  · have h := exact_scalar_residual B (w a) (w b) a b γ (Real.exp (γ*b)) (Real.exp (-γ*b)) (skew _)
    dsimp only at h bs
    unfold beScalarResidual
    rw [h,map_sub,skew,sub_zero]; exact bs

set_option maxHeartbeats 800000 in
/-- Both startup endpoints, now with the actual continuous trajectory
and the article's initial projection equality. Uniform constants use
only the H¹ bound and the spatial trilinear bound, never y(0). -/
theorem sampled_startup_error (T ν γ K L : ℝ) (hν : 0 < ν) (hγ : 0 < γ)
    (hK : 0 ≤ K) (hL : 0 ≤ L) :
    ∃ C ≥ 0, ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      (J : H ≃L[ℝ] V) (B : H →L[ℝ] H →L[ℝ] StrongDual ℝ H)
      (t : ℕ → ℝ) (w : ℝ → H) (N : ℕ) (U : ℕ → V) (S : ℕ → ℝ),
      t 0=0 → t 1=t 2-t 1 → t 2 ≤ T → Continuous w →
      (∀ x ∈ Icc 0 T, ‖w x‖ ≤ K) → (∀ v,B v v v=0) →
      (∀ u v, ‖B u v‖ ≤ L*‖u‖*‖v‖) →
      (∀ x ∈ Icc 0 T, HasDerivAt (fun s => massDual J (J (w s)))
        (-(ν • innerSL ℝ (w x)+B (w x) (w x))) x) →
      Trajectory (N+2) t ν γ (J (w 0)) (fun u v => stiffnessForm J u v)
        (fun u v z => convectionForm J B u v z) U S →
      let E := fun i => ‖J (w (t i))-U i‖^2+(Real.exp (-γ*t i)-S i)^2
      let diss := fun i => t 1*(ν*‖J.symm (J (w (t i))-U i)‖^2+γ*(Real.exp (-γ*t i)-S i)^2)
      E 1+E 2+diss 1+diss 2 ≤ C*t 1 := by
  let F := Real.exp (γ*T)
  let Kv := 2*ν*K+2*L*K^2
  let Ks := 2*γ+F*L*K^3
  let C₀ := 1+K+F*K+Kv+Ks
  have f₀ : 0 ≤ F := (Real.exp_pos _).le
  have kv₀ : 0 ≤ Kv := by dsimp [Kv]; positivity
  have ks₀ : 0 ≤ Ks := by dsimp [Ks]; positivity
  have c₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have kval : K ≤ C₀ := by dsimp [C₀]; nlinarith [mul_nonneg f₀ hK]
  have fk : F*K ≤ C₀ := by dsimp [C₀]; linarith
  obtain ⟨C,hc,starts⟩ := euler_startup_bound ν γ C₀ L hν hγ c₀ hL
  refine ⟨C,hc,?_⟩
  intro H normH innerH completeH V normV innerV completeV J B t w N U S zero equal last cw bounded skew conv ode sol
  let δ := t 1
  let W := fun i => J (w (t i))
  let s := fun i => Real.exp (-γ*t i)
  let β := fun i => Real.exp (γ*t (i+1))
  let Rv := fun i => beVelocityResidual J B w (t i) (t (i+1)) ν γ
  let rv := fun i => ((Rv i).comp J.symm.toContinuousLinearMap).toLinearMap
  let rs := fun i => beScalarResidual B w (t i) (t (i+1)) γ
  have posδ : 0 < δ := by have h := sol.increasing 0 (by omega); simpa [zero,δ] using h
  have geo (i) (hi : i < 2) : 0 ≤ t i ∧ t i < t (i+1) ∧ t (i+1) ≤ T ∧ t (i+1)-t i=δ := by
    have t12 : t 1 < t 2 := sol.increasing 1 (by omega)
    rcases (show i=0 ∨ i=1 by omega) with rfl | rfl
    · exact ⟨zero.ge,by rw [zero]; exact posδ,t12.le.trans last,by simp [zero,δ]⟩
    · exact ⟨posδ.le,t12,last,equal.symm⟩
  have data i (hi : i < 2) := exact_startup_consistency J B w (geo i hi).1 (geo i hi).2.1
    (geo i hi).2.2.1 hν.le hγ.le hL cw (fun x hx => bounded x
      ⟨(geo i hi).1.trans hx.1,hx.2.trans (geo i hi).2.2.1⟩)
    skew conv (fun x hx => ode x ⟨(geo i hi).1.trans hx.1,hx.2.trans (geo i hi).2.2.1⟩)
  have pos₁ : t 1 ∈ Icc 0 T := ⟨posδ.le,(geo 0 (by decide)).2.2.1⟩
  apply starts δ (stiffnessForm J) (convectionForm J B) W U s S β rs rv (fun v => ‖J.symm v‖)
    posδ (by simp [W,zero,sol.initialU]) (by simp [s,zero,sol.initialS])
    (fun _ => norm_nonneg _) (fun v u => by
      have h := dist_triangle (J.symm u) (J.symm v) 0
      simpa [dist_eq_norm,norm_sub_rev (J.symm u) (J.symm v),add_comm] using h)
    (stiffnessForm_norm J) (fun u v z => by
      exact ((B (J.symm u) (J.symm v)).le_opNorm _).trans (mul_le_mul_of_nonneg_right (conv _ _) (norm_nonneg _)))
    (by simpa [W] using (bounded _ pos₁).trans kval)
  · intro i hi
    have ib := (geo i hi).2.2.1
    have eb := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ib hγ.le)
    have wb := bounded (t (i+1)) ⟨(geo i hi).1.trans (geo i hi).2.1.le,ib⟩
    constructor
    · simp only [β,s,startup_scalar_factor,abs_one]; dsimp [C₀]; nlinarith [mul_nonneg f₀ hK]
    · simp only [W,β,ContinuousLinearEquiv.symm_apply_apply,abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul eb wb (norm_nonneg _) f₀).trans fk
  · intro i hi
    have bounds := data i hi
    have vv : ‖Rv i‖ ≤ C₀ := bounds.1.trans (by change Kv ≤ C₀; dsimp [C₀]; nlinarith [mul_nonneg f₀ hK])
    exact ⟨bounds.2.trans (by change Ks ≤ C₀; dsimp [C₀]; nlinarith [mul_nonneg f₀ hK]),
      fun v => pull_residual J _ _ vv⟩
  · intro i hi
    have h := sol.weak_step i (by omega)
    simpa [theta,beta,history,hi,(geo i hi).2.2.2,β,stage] using h.scalar
  · intro i hi v
    have h := weak_residual_step J B (w (t (i+1))) (w (t i)) (w (t (i+1))) (w (t i))
      (t (i+1)-t i) ν (β i) (s (i+1)) (sub_pos.mpr (geo i hi).2.1) v
    change _= (t (i+1)-t i)*rv i v at h
    have num := (sol.weak_step i (by omega)).momentum v
    simp [theta,beta,history,hi,(geo i hi).2.2.2,stage] at num
    rw [num,sub_zero]
    simpa only [(geo i hi).2.2.2] using h
  · intro i hi
    have d := (geo i hi).2.2.2
    change s (i+1)-s i+δ*γ*s (i+1)=δ*(((s (i+1)-s i)/(t (i+1)-t i)+γ*s (i+1)-
      β i*B (w (t i)) (w (t i)) (w (t (i+1))))+β i*B (J.symm (W i)) (J.symm (W i)) (J.symm (W (i+1))))
    simp only [W,ContinuousLinearEquiv.symm_apply_apply,d]
    field_simp; ring

end CNSAV
