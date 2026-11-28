import CNSAV.GalerkinSteps
import CNSAV.Smoothing

namespace CNSAV
open Set
open scoped RealInnerProductSpace
variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Norm inequalities for arbitrary spatial vectors, in fixed-viscosity
units. The four convection tests are those used in the appendix. No
trajectory, time derivative or error occurs in this interface. -/
structure SpatialControl (J : H ≃L[ℝ] V) (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H)
    (ν K : ℝ) : Prop where
  poincare : ∀ v : H, ‖J v‖ ≤ K*‖v‖
  skew : ∀ u v, b u v v=0
  energyDual : ∀ u v, ‖b u v‖ ≤ K*‖u‖*‖v‖
  diagonal : ∀ v, let A := ν • stokesOperator J
    ‖convectionOperator J b v v‖^2 ≤ K*‖v‖*⟪A v,v⟫*‖A v‖
  symmetricLoad : ∀ u v, let A := ν • stokesOperator J
    let B := convectionOperator J b
    ‖B u v+B v u‖^2 ≤ K*⟪A u,u⟫*Real.sqrt ⟪A v,v⟫*‖A v‖
  energyTest : ∀ u v, let A := ν • stokesOperator J
    let g := fun a => ⟪A a,a⟫
    |⟪convectionOperator J b v u,v⟫| ≤ K*Real.sqrt (g u)*
      (‖v‖*Real.sqrt (g v)+Real.sqrt ‖v‖*(Real.sqrt (Real.sqrt (g v)))^3)
  dualTest : ∀ u v, let A := ν • stokesOperator J
    let g := fun a => ⟪A a,a⟫
    |⟪convectionOperator J b u u,v⟫| ≤ Real.sqrt (K*(‖u‖*(Real.sqrt (g u))^3+‖u‖^2*g u))*Real.sqrt (g v)
  linearTest : ∀ x d v, let B := convectionForm J b
    let A := ν • stokesOperator J
    |B d x v+B x d v| ≤ K*(Real.sqrt (‖x‖*‖A x‖)+Real.sqrt (‖J.symm x‖*‖A x‖))*‖d‖*‖J.symm v‖

set_option maxHeartbeats 900000 in
/-- Apply the weighted ODE proof to the FE operators. This supplies all
regularity inputs of sampled_consistency and also the Stokes-image bound
used to estimate convection at an extrapolated exact velocity. -/
theorem fe_smoothing (T ν K L : ℝ) (hT : 0 ≤ T) (hν : 0 < ν) (hK : 0 ≤ K) (hL : 0 ≤ L) :
    ∃ M ≥ 1, ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      (J : H ≃L[ℝ] V) (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H)
      (w y η ξ : ℝ → H),
      SpatialControl J b ν K →
      (∀ x,HasDerivAt w (y x) x) → (∀ x,HasDerivAt y (η x) x) → (∀ x,HasDerivAt η (ξ x) x) →
      Continuous ξ → (∀ x,J (y x)+ν • stokesOperator J (J (w x))+convectionOperator J b (J (w x)) (J (w x))=0) →
      ‖J (w 0)‖^2 ≤ L → ν*‖w 0‖^2 ≤ L →
      ∀ x ∈ Icc 0 T,
        (‖w x‖^2 ≤ M ∧ x^2*‖y x‖^2 ≤ M ∧ x^4*‖η x‖^2 ≤ M) ∧
        x*‖ν • stokesOperator J (J (w x))‖^2 ≤ M := by
  obtain ⟨Z,z1,main⟩ := semidiscrete_smoothing hT hK hL
  let M := max Z (Z/ν)
  refine ⟨M,z1.trans (le_max_left _ _),?_⟩
  intro H normH innerH completeH V normV innerV completeV J b w y η ξ space hw hy hη cξ ode e₀ h₀
  let A := ν • stokesOperator J
  let B := convectionOperator J b
  have sym u v : ⟪A u,v⟫=⟪u,A v⟫ := by
    change ⟪ν • stokesOperator J u,v⟫=⟪u,ν • stokesOperator J v⟫
    rw [real_inner_smul_left,real_inner_smul_right,stokesOperator_symmetric]
  have energy v : ⟪A v,v⟫=ν*‖J.symm v‖^2 := by
    change ⟪ν • stokesOperator J v,v⟫=_
    rw [real_inner_smul_left,stokesOperator_energy]
  have sol := main A B (fun x => J (w x)) (fun x => J (y x)) (fun x => J (η x)) (fun x => J (ξ x))
    sym (fun v => by change 0 ≤ ⟪A v,v⟫; rw [energy]; positivity)
    (fun u v => (test_convectionOperator J b u v v).trans (space.skew _ _))
    space.diagonal space.symmetricLoad space.energyTest space.dualTest
    (fun x => J.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x (hw x))
    (fun x => J.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x (hy x))
    (fun x => J.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x (hη x))
    (J.continuous.comp cξ) ode e₀ (by simpa [energy] using h₀)
  intro x hx
  obtain ⟨a,aa,_,c,d⟩ := sol x hx
  simp only [energy,ContinuousLinearEquiv.symm_apply_apply] at a c d
  have drop (q : ℝ) (h : ν*q ≤ Z) : q ≤ M :=
    ((le_div_iff₀ hν).mpr (by linarith)).trans (le_max_right _ _)
  exact ⟨⟨drop _ a,drop _ (by linarith only [c]),drop _ (by linarith only [d])⟩,
    aa.trans (le_max_left _ _)⟩

end CNSAV
