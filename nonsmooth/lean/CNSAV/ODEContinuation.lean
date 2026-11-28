import CNSAV.Galerkin
import CNSAV.Evolution
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace CNSAV
open Set
open scoped RealInnerProductSpace ContDiff

/-- Every restriction of a solution through u₀ to a bounded time
interval stays in a ball whose radius does not depend on that restriction. -/
def NoFiniteEscape {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : V → V) (u₀ : V) : Prop :=
  ∀ T ≥ (0:ℝ), ∃ R ≥ 0, ∀ a b : ℝ, -T ≤ a → a ≤ 0 → 0 ≤ b → b ≤ T →
    ∀ w : ℝ → V, w 0=u₀ → (∀ t ∈ Icc a b,HasDerivAt w (F (w t)) t) →
    ∀ t ∈ Icc a b, ‖w t‖^2 ≤ R

/-- External finite-dimensional ODE theorem: local Picard–Lindelöf,
uniqueness and the maximal-solution escape criterion; e.g. Teschl,
Ordinary Differential Equations and Dynamical Systems, §2.6,
Corollary 2.16 (also applied to reversed time). This named proposition
is supplied as a hypothesis, not introduced as a Lean axiom. -/
def FiniteODEContinuation (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] : Prop :=
  ∀ (F : V → V) (u₀ : V), ContDiff ℝ ∞ F → NoFiniteEscape F u₀ →
    ∃! w : ℝ → V, w 0=u₀ ∧ ∀ t, HasDerivAt w (F (w t)) t

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Forward kinetic energy decreases. For reversed time at a *fixed*
mesh, the operator norm of A bounds growth exponentially. This latter
bound need not be uniform in h: it is used only for ODE continuation. -/
theorem galerkins_no_finite_escape (A : V →L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] V)
    (u₀ : V) (positive : ∀ v, 0 ≤ ⟪A v,v⟫) (skew : ∀ v, ⟪B v v,v⟫=0) :
    NoFiniteEscape (fun v => -(A v)-B v v) u₀ := by
  intro T hT
  let K := 2*‖A‖
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨‖u₀‖^2*Real.exp (K*T),by positivity,?_⟩
  intro a b ha a0 b0 hb w init ode t ht
  let I := Icc a b
  let e := fun x => ‖w x‖^2
  let de := fun x => -2*⟪A (w x),w x⟫
  have he (x) (hx : x ∈ I) : HasDerivAt e (de x) x := by
    have hh := (ode x hx).norm_sq
    have hz := (real_inner_comm _ _).trans (skew (w x))
    change HasDerivAt (fun y => ‖w y‖^2) (-2*⟪A (w x),w x⟫) x
    simpa [inner_sub_right,inner_neg_right,hz,real_inner_comm (A (w x)) (w x)] using hh
  have decrease : AntitoneOn e I :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      (fun x hx => (he x hx).continuousAt.continuousWithinAt)
      (fun x hx => (he x (interior_subset hx)).hasDerivWithinAt)
      (fun x _ => by dsimp [de]; linarith [positive (w x)])
  let E := fun x => Real.exp (K*x)*e x
  let dE := fun x => (Real.exp (K*x)*K)*e x+Real.exp (K*x)*de x
  have dEproof (x) (hx : x ∈ I) : HasDerivAt E (dE x) x := by
    convert ((((hasDerivAt_id' x).const_mul K).exp).mul (he x hx)) using 1
    dsimp [dE]; ring
  have increase : MonotoneOn E I := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun x hx => (dEproof x hx).continuousAt.continuousWithinAt)
      (fun x hx => (dEproof x (interior_subset hx)).hasDerivWithinAt)
    intro x hx
    have cs := (le_abs_self ⟪A (w x),w x⟫).trans (abs_real_inner_le_norm _ _)
    have norm := mul_le_mul_of_nonneg_right (A.le_opNorm (w x)) (norm_nonneg (w x))
    have nonneg : 0 ≤ K*e x+de x := by dsimp [K,e,de]; linarith
    dsimp only [dE]
    nlinarith [mul_nonneg (Real.exp_pos (K*x)).le nonneg]
  have hz : (0:ℝ) ∈ I := ⟨a0,b0⟩
  by_cases h : 0 ≤ t
  · have diff := decrease hz ht h
    change ‖w t‖^2 ≤ ‖w 0‖^2 at diff
    rw [init] at diff
    exact diff.trans (le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_exp_iff.mpr (mul_nonneg hK hT)))
  · have diff := increase ht hz (le_of_not_ge h)
    change Real.exp (K*t)*‖w t‖^2 ≤ Real.exp (K*0)*‖w 0‖^2 at diff
    simp only [mul_zero,Real.exp_zero,one_mul,init] at diff
    have ee : Real.exp (-(K*t)) ≤ Real.exp (K*T) := Real.exp_le_exp.mpr
      (by nlinarith [mul_nonneg hK (show 0 ≤ T+t by linarith [ht.1])])
    have bb : ‖w t‖^2 ≤ ‖u₀‖^2 / Real.exp (K*t) :=
      (le_div_iff₀ (Real.exp_pos _)).mpr (by linarith only [diff])
    rw [div_eq_mul_inv,← Real.exp_neg] at bb
    exact bb.trans (mul_le_mul_of_nonneg_left ee (sq_nonneg _))

/-- Derivative curves used in the appendix exist for the prescribed
initial vector. Only the general ODE continuation theorem is external. -/
theorem global_semidiscrete_trajectory [FiniteDimensional ℝ V]
    (continuation : FiniteODEContinuation V) (A : V →L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] V)
    (u₀ : V) (positive : ∀ v, 0 ≤ ⟪A v,v⟫) (skew : ∀ v, ⟪B v v,v⟫=0) :
    ∃ w y η ξ : ℝ → V, w 0=u₀ ∧ (∀ t,HasDerivAt w (y t) t) ∧
      (∀ t,HasDerivAt y (η t) t) ∧ (∀ t,HasDerivAt η (ξ t) t) ∧ Continuous ξ ∧
      (∀ t,y t+A (w t)+B (w t) (w t)=0) ∧
      (∀ v : ℝ → V, v 0=u₀ → (∀ t,HasDerivAt v (-(A (v t))-B (v t) (v t)) t) → v=w) := by
  let F := fun x : V => -(A x)-B x x
  have smooth : ContDiff ℝ ∞ F := by dsimp [F]; fun_prop
  obtain ⟨w,⟨w₀,dw⟩,unique⟩ := continuation F u₀ smooth (galerkins_no_finite_escape A B u₀ positive skew)
  let y := fun t => F (w t)
  let η := fun t => -(A (y t))-(B (w t) (y t)+B (y t) (w t))
  let ξ := fun t => -(A (η t))-((B (w t) (η t)+B (y t) (y t))+(B (y t) (y t)+B (η t) (w t)))
  have dy t : HasDerivAt y (η t) t :=
    (A.hasFDerivAt.comp_hasDerivAt t (dw t)).neg.sub (B.hasDerivAt_of_bilinear (dw t) (dw t))
  have dη t : HasDerivAt η (ξ t) t :=
    (A.hasFDerivAt.comp_hasDerivAt t (dy t)).neg.sub
      ((B.hasDerivAt_of_bilinear (dw t) (dy t)).add (B.hasDerivAt_of_bilinear (dy t) (dw t)))
  have cw := continuous_iff_continuousAt.mpr (fun x => (dw x).continuousAt)
  have cy := continuous_iff_continuousAt.mpr (fun x => (dy x).continuousAt)
  have cη := continuous_iff_continuousAt.mpr (fun x => (dη x).continuousAt)
  exact ⟨w,y,η,ξ,w₀,dw,dy,dη,by dsimp only [ξ]; fun_prop,fun t => by dsimp [y,F]; abel,
    fun v h hv => unique v ⟨h,hv⟩⟩

/-- Instantiate the exact three derivative curves supplied to the CN–SAV
error theorem, for each fixed mesh and positive viscosity. -/
theorem semidiscrete_existence {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [CompleteSpace V] [FiniteDimensional ℝ V]
    (continuation : FiniteODEContinuation V) (J : H ≃L[ℝ] V)
    (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H) (u₀ : H) (ν : ℝ) (hν : 0 ≤ ν)
    (skew : ∀ v, b v v v=0) :
    ∃ w y η ξ : ℝ → H, w 0=u₀ ∧ (∀ x,HasDerivAt w (y x) x) ∧
      (∀ x,HasDerivAt y (η x) x) ∧ (∀ x,HasDerivAt η (ξ x) x) ∧ Continuous ξ ∧
      ∀ x,J (y x)+ν • stokesOperator J (J (w x))+convectionOperator J b (J (w x)) (J (w x))=0 := by
  let A := ν • stokesOperator J
  have positive v : 0 ≤ ⟪A v,v⟫ := by
    change 0 ≤ ⟪ν • stokesOperator J v,v⟫
    rw [real_inner_smul_left,stokesOperator_energy]
    positivity
  obtain ⟨w,y,η,ξ,w₀,hw,hy,hη,cξ,ode,_⟩ := global_semidiscrete_trajectory continuation
    A (convectionOperator J b) (J u₀) positive (fun v => (test_convectionOperator _ _ _ _ _).trans (skew _))
  refine ⟨J.symm ∘ w,J.symm ∘ y,J.symm ∘ η,J.symm ∘ ξ,by simp [w₀],?_,?_,?_,
    J.symm.continuous.comp cξ,?_⟩
  · exact fun t => J.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hw t)
  · exact fun t => J.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hy t)
  · exact fun t => J.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hη t)
  · intro x; simpa [Function.comp_apply,A] using ode x

end CNSAV
