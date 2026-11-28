import CNSAV.StartupSamples
import CNSAV.ResidualBudget

namespace CNSAV
open Set
open scoped BigOperators RealInnerProductSpace
variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

set_option maxHeartbeats 1500000 in
/-- Temporal error theorem with no assumed residuals, startup errors or
error recurrences. The exact trajectory supplies the weighted regularity
from the appendix and the geometry supplies the two spatial convection
estimates. The bound includes both BE dissipations and all CN midpoint
dissipations. Constants precede the mesh and the numerical trajectory. -/
theorem temporal_from_smoothing (T ν γ K L G D R P α Cx Cq Cδ : ℝ)
    (hT : 0 < T) (hν : 0 < ν) (hγ : 0 < γ) (hK : 0 ≤ K) (hL : 0 ≤ L) (hG : 0 ≤ G)
    (hα : 3/4 < α) (hR : 0 ≤ R) (hx : 0 ≤ Cx) (hq : 0 ≤ Cq) (hd : 0 ≤ Cδ) :
    ∃ c > 0, ∃ M ≥ 0, ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      (N : ℕ) (τ h χ : ℝ) (t : ℕ → ℝ) (J : H ≃L[ℝ] V)
      (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H) (w y η : ℝ → H) (U : ℕ → V) (S : ℕ → ℝ),
      let W := fun i => J (w (t i))
      let s := fun i => Real.exp (-γ*t i)
      let E := fun i => ‖W i-U i‖^2+(s i-S i)^2
      let h1 := fun v : V => ‖J.symm v‖
      let B := convectionForm J b
      0 < h → 0 ≤ τ → τ^2 ≤ c*h^χ → MeshBounds N t T τ α G D R P →
      t 1=t 2-t 1 → t 1 ≤ Cδ*τ^4 →
      (∀ v,b v v v=0) → (∀ u v,‖b u v‖ ≤ L*‖u‖*‖v‖) →
      (∀ i < N, ∀ d v, let X := predictor (regRatio t i) (fun n => W (n+1)) i
        |B d X v+B X d v| ≤ Cx*weightAt t i*‖d‖*h1 v) →
      (∀ d v, |B d d v| ≤ (Cq*h^(-χ)*‖d‖^2)*h1 v) →
      (∀ x, HasDerivAt w (y x) x) → (∀ x, HasDerivAt y (η x) x) → Continuous η →
      (∀ x ∈ Icc 0 T,J (y x)+ν • stokesOperator J (J (w x))+
        convectionOperator J b (J (w x)) (J (w x))=0) →
      (∀ x ∈ Icc 0 T,‖w x‖^2 ≤ K^2 ∧ x^2*‖y x‖^2 ≤ K^2 ∧ x^4*‖η x‖^2 ≤ K^2) →
      Trajectory (N+2) t ν γ (J (w 0)) (fun u v => stiffnessForm J u v)
        (fun u v z => B u v z) U S →
      (∀ i ≤ N+2,E i ≤ M*τ^4) ∧
      (t 1*(ν*(h1 (W 1-U 1))^2+γ*(s 1-S 1)^2)+
       t 1*(ν*(h1 (W 2-U 2))^2+γ*(s 2-S 2)^2)+
       ∑ i ∈ Finset.range N,regK t i*
         (ν*(h1 (midpoint (fun n => W (n+1)-U (n+1)) i))^2+
          γ*(midpointS (fun n => s (n+1)-S (n+1)) i)^2)) ≤ M*τ^4 := by
  let F := Real.exp (γ*T)
  let B₀ := 1+F*(1+K)
  have fpos : 0 ≤ F := (Real.exp_pos _).le
  have b₀ : 1 ≤ B₀ := by dsimp [B₀]; nlinarith [mul_nonneg fpos hK]
  obtain ⟨C₀,c₀,be⟩ := sampled_startup_error T ν γ K L hν hγ hK hL
  obtain ⟨Rtot,rt,Atot,atot,est⟩ := trajectory_budgets
    T ν γ K L G D R P α Cx hT hν.le hγ.le hK hL hG hα
  obtain ⟨c,hc,M,hM,cn⟩ := graded_cn_convergence ν γ (2*R) Cx Cq B₀ Atot
    (C₀*Cδ) Rtot hν hγ (by positivity) hx hq b₀ (mul_nonneg c₀ hd) rt
  refine ⟨c,hc,M+C₀*Cδ,by positivity,?_⟩
  intro H normH innerH completeH V normV innerV completeV N τ h χ t J b w y η U S W s E h1 B hh hτ coupling mesh eq small skew conv linear quad
    hw hy cη ode smooth sol
  let Vn := fun i => W (i+1)
  let Un := fun i => U (i+1)
  let sn := sampleScalar t γ
  let Sn := fun i => S (i+1)
  let k := regK t
  let r := regRatio t
  let ρ := residualSize J b w t ν γ
  let rv := fun i => ((sampledVelocityResidual J b t w ν γ i).comp J.symm.toContinuousLinearMap).toLinearMap
  let rs := sampledScalarResidual b t w γ
  let β := fun i => beta γ t (i+2)
  have cw := continuous_iff_continuousAt.mpr (fun x => (hw x).continuousAt)
  have wbd x (ht : x ∈ Icc 0 T) : ‖w x‖ ≤ K :=
    (sq_le_sq₀ (norm_nonneg _) hK).mp (smooth x ht).1
  have budgets := est N τ t J b w y η hτ mesh skew conv hw hy cη ode smooth
  have first := be J b t w N U S mesh.zero eq (by rw [← mesh.endTime]; exact mesh.increasing.monotone (by omega))
    cw wbd skew conv (fun x ht => weak_evolution J b w ν x (J (y x))
      (J.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x (hw x)) (ode x ht)) sol
  let dbe := fun i => t 1*(ν*(h1 (W i-U i))^2+γ*(s i-S i)^2)
  change E 1+E 2+dbe 1+dbe 2 ≤ C₀*t 1 at first
  have zeroT i : 0 ≤ t i := by rw [← mesh.zero]; exact mesh.increasing.monotone (Nat.zero_le i)
  have tT i (hi : i ≤ N+2) : t i ≤ T := by rw [← mesh.endTime]; exact mesh.increasing.monotone hi
  have dpos i : 0 ≤ dbe i := mul_nonneg (zeroT 1)
    (add_nonneg (mul_nonneg hν.le (sq_nonneg _)) (mul_nonneg hγ.le (sq_nonneg _)))
  have epos i : 0 ≤ E i := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have start : max (E 1) (E 2) ≤ C₀*Cδ*τ^4 := by
    apply max_le <;> nlinarith [dpos 1,dpos 2,epos 1,epos 2,mul_le_mul_of_nonneg_left small c₀]
  have eb i (hi : i < N) : 0 < β i ∧ β i ≤ F := by
    rw [show β i=Real.exp (γ*((t (i+2)+t (i+3))/2)) from regular_beta _ _ _]
    exact ⟨Real.exp_pos _,Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (by linarith [tT (i+2) (by omega),tT (i+3) (by omega)] : (t (i+2)+t (i+3))/2 ≤ T) hγ.le)⟩
  have sb i : 0 ≤ s i ∧ s i ≤ 1 := ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr
    (by nlinarith [mul_nonneg hγ.le (zeroT i)])⟩
  have stages i (hi : i < N) : |β i*midpointS sn i| ≤ B₀ ∧ |β i| *h1 (midpoint Vn i) ≤ B₀ := by
    have eβ := eb i hi
    have s₁ := sb (i+2)
    have s₂ := sb (i+3)
    have ms : 0 ≤ midpointS sn i ∧ midpointS sn i ≤ 1 := by
      change 0 ≤ 1/2*s (i+3)+(1-1/2)*s (i+2) ∧ _
      change _ ∧ 1/2*s (i+3)+(1-1/2)*s (i+2) ≤ 1
      constructor <;> linarith
    have w₁ := wbd _ ⟨zeroT _,tT (i+2) (by omega)⟩
    have w₂ := wbd _ ⟨zeroT _,tT (i+3) (by omega)⟩
    have midbd : h1 (midpoint Vn i) ≤ K := by
      change ‖J.symm (midpoint (fun j => J (sampleNodes t w j)) i)‖ ≤ K
      rw [midpoint_embed,ContinuousLinearEquiv.symm_apply_apply,sampled_midpoint,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
      linarith [norm_add_le (w (t (i+2))) (w (t (i+3)))]
    constructor
    · rw [abs_of_nonneg (mul_nonneg eβ.1.le ms.1)]
      have h := mul_le_mul eβ.2 ms.2 ms.1 fpos
      dsimp only [B₀]; nlinarith [mul_nonneg fpos hK]
    · rw [abs_of_pos eβ.1]
      exact (mul_le_mul eβ.2 midbd (norm_nonneg _) fpos).trans (by dsimp [B₀]; linarith)
  have result := cn N τ h χ Vn Un sn Sn k r β (stiffnessForm J) B h1 rv rs ρ (weightAt t)
    hh coupling (sampled_regular_steps J b w t ν γ N U S _ sol)
    (fun v => norm_nonneg _) (stiffnessForm_norm J)
    (fun i => sub_nonneg.mpr (mesh.increasing (by omega : i+2 < i+3)).le)
    (fun i => Real.sqrt_nonneg _) (fun i => add_nonneg (norm_nonneg _) (abs_nonneg _))
    (fun i hi => ⟨div_nonneg (sub_nonneg.mpr (mesh.increasing (by omega : i+2 < i+3)).le)
      (sub_nonneg.mpr (mesh.increasing (by omega : i+1 < i+2)).le),by have := mesh.ratio i hi; dsimp only [r]; linarith⟩)
    (fun i _ v => pull_residual J _ _ (le_add_of_nonneg_right (abs_nonneg _)))
    (fun i _ => le_add_of_nonneg_left (norm_nonneg _)) (fun i hi => (stages i hi).1)
    (fun i hi => (stages i hi).2) linear quad (fun j hj => (budgets j hj).2)
    start (fun j hj => (budgets j hj).1)
  have more : M*τ^4 ≤ (M+C₀*Cδ)*τ^4 :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg c₀ hd)) (by positivity)
  constructor
  · intro i hi
    cases i with
    | zero =>
      simp only [E,W,s,sol.initialU,sol.initialS,mesh.zero,mul_zero,Real.exp_zero,sub_self,
        norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero]
      positivity
    | succ i =>
      by_cases early : i ≤ N
      · exact ((le_max_left _ _).trans (result.1 i early)).trans more
      · have idx : i=N+1 := by omega
        subst i
        exact ((le_max_right _ _).trans (result.1 N le_rfl)).trans more
  · change dbe 1+dbe 2+_ ≤ _
    have reg := result.2
    change (∑ i ∈ Finset.range N,regK t i*(ν*(h1 (midpoint (fun n => W (n+1)-U (n+1)) i))^2+
      γ*(midpointS (fun n => s (n+1)-S (n+1)) i)^2)) ≤ M*τ^4 at reg
    nlinarith [epos 1,epos 2,mul_le_mul_of_nonneg_left small c₀]

end CNSAV
