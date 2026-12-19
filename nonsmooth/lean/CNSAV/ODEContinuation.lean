import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.ContDiff.RCLike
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

/-- Smooth autonomous fields with a uniform bound on every bounded
time interval admit a unique global solution through the given datum. -/
def FiniteODEContinuation (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] : Prop :=
  ∀ (F : V → V) (u₀ : V), ContDiff ℝ ∞ F → NoFiniteEscape F u₀ →
    ∃! w : ℝ → V, w 0=u₀ ∧ ∀ t, HasDerivAt w (F (w t)) t

section Continuation
open Filter Topology
open scoped NNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [CompleteSpace V]

/-- A smooth autonomous vector field on a finite-dimensional real inner product
space has a unique global solution through every initial value satisfying the
no-escape condition. The cutoff depends on the finite time interval only. -/
theorem finite_ode_continuation : FiniteODEContinuation V := by
  intro F u₀ smooth safe
  have segment (T : ℝ) (hT : 0 < T) :
      ∃ w : ℝ → V, w 0 = u₀ ∧
        (∀ t ∈ Ioo (-T) T, HasDerivAt w (F (w t)) t) ∧
        ∀ v : ℝ → V, v 0 = u₀ → (∀ t ∈ Ioo (-T) T, HasDerivAt v (F (v t)) t) →
          EqOn w v (Ioo (-T) T) := by
    obtain ⟨R,hR,bound⟩ := safe T hT.le
    let radius := Real.sqrt R + ‖u₀‖ + 1
    have hr : 0 < radius := by dsimp [radius]; positivity
    have hr₀ : ‖u₀‖ < radius := by dsimp [radius]; linarith [Real.sqrt_nonneg R]
    have hrR : Real.sqrt R < radius := by dsimp [radius]; linarith [norm_nonneg u₀]
    let φ : ContDiffBump (0 : V) := ⟨radius,radius+1,hr,by linarith⟩
    let G : V → V := (φ : V → ℝ) • F
    have compact : HasCompactSupport G := φ.hasCompactSupport.smul_right
    have regular : ContDiff ℝ ∞ G := φ.contDiff.smul smooth
    have same x (hx : ‖x‖ ≤ radius) : G x = F x := by
      have mem : x ∈ Metric.closedBall (0 : V) φ.rIn := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hx
      change φ x • F x = _
      rw [φ.one_of_mem_closedBall mem, one_smul]
    obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport compact regular (by simp)
    obtain ⟨L,hL⟩ := compact.exists_bound_of_continuous regular.continuous
    let M : ℝ≥0 := ⟨L,(norm_nonneg _).trans (hL 0)⟩
    let r : ℝ≥0 := ⟨T+1,by positivity⟩
    let t₀ : Icc (-(T+1)) (T+1) := ⟨0,by constructor <;> linarith⟩
    have picard : IsPicardLindelof (fun _ => G) t₀ u₀ (M*r) 0 M K := by
      apply IsPicardLindelof.of_time_independent (fun x _ => hL x) hK.lipschitzOnWith
      change L * max (T+1-0) (0 - -(T+1)) ≤ L*(T+1)-0
      simp
    obtain ⟨w,init,dw⟩ := picard.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    change w 0 = u₀ at init
    have deriv t (ht : t ∈ Icc (-T) T) : HasDerivAt w (G (w t)) t := by
      have h : t ∈ Ioo (-(T+1)) (T+1) := by constructor <;> linarith [ht.1,ht.2]
      exact (dw t (Ioo_subset_Icc_self h)).hasDerivAt (Icc_mem_nhds h.1 h.2)
    have cont : ContinuousOn (fun t => ‖w t‖) (Icc (-T) T) :=
      fun t ht => (deriv t ht).continuousAt.norm.continuousWithinAt
    -- Up to the earliest exit in either time direction the two fields agree.
    have inside : ∀ t ∈ Icc (-T) T, ‖w t‖ < radius := by
      by_contra! bad
      let S := {t ∈ Icc (-T) T | radius ≤ ‖w t‖}
      have closed : IsClosed S := isClosed_Icc.isClosed_le continuousOn_const cont
      have cs : IsCompact S := isCompact_Icc.of_isClosed_subset closed fun _ ht => ht.1
      obtain ⟨s,hs,hmin⟩ := cs.exists_isMinOn bad continuous_abs.continuousOn
      have ds : |s| ≤ T := abs_le.mpr hs.1
      have ps : 0 < |s| := abs_pos.mpr (by
        intro h
        have hbad := hs.2
        rw [h,init] at hbad
        exact hr₀.not_ge hbad)
      have sub : Icc (-|s|) |s| ⊆ Icc (-T) T := Icc_subset_Icc (neg_le_neg ds) ds
      have small (x) (hx : x ∈ Ioo (-|s|) |s|) : ‖w x‖ ≤ radius := by
        apply le_of_not_gt
        intro badx
        exact (abs_lt.mpr hx).not_ge (hmin (show x ∈ S from ⟨sub (Ioo_subset_Icc_self hx),badx.le⟩))
      have cl : closure (Ioo (-|s|) |s|) = Icc (-|s|) |s| :=
        closure_Ioo (by linarith)
      have lim := le_on_closure (g := fun _ => radius) small
        (by rw [cl]; exact cont.mono sub) continuousOn_const
      rw [cl] at lim
      have orig (x) (hx : x ∈ Icc (-|s|) |s|) : HasDerivAt w (F (w x)) x := by
        rw [← same _ (lim hx)]
        exact deriv x (sub hx)
      have b := bound (-|s|) |s| (neg_le_neg ds) (neg_nonpos.mpr ps.le)
        ps.le ds w init orig s (abs_le.mp le_rfl)
      exact hrR.not_ge (hs.2.trans (Real.le_sqrt_of_sq_le b))
    have sol (t) (ht : t ∈ Ioo (-T) T) : HasDerivAt w (F (w t)) t := by
      rw [← same _ (inside t (Ioo_subset_Icc_self ht)).le]
      exact deriv t (Ioo_subset_Icc_self ht)
    refine ⟨w,init,sol,?_⟩
    intro v hv dv
    apply ODE_solution_unique_of_mem_Ioo (v := fun _ => G) (s := fun _ => Set.univ)
      (fun _ _ => hK.lipschitzOnWith) (show (0:ℝ) ∈ Ioo (-T) T from ⟨neg_lt_zero.mpr hT,hT⟩)
      (fun t ht => ⟨deriv t (Ioo_subset_Icc_self ht),trivial⟩) _ (init.trans hv.symm)
    intro t ht
    have dt := abs_lt.mpr ht
    have b := bound (-|t|) |t| (neg_le_neg dt.le) (neg_nonpos.mpr (abs_nonneg _))
      (abs_nonneg _) dt.le v hv (fun x hx => dv x ⟨(neg_lt_neg dt).trans_le hx.1,hx.2.trans_lt dt⟩)
      t (abs_le.mp le_rfl)
    refine ⟨?_,trivial⟩
    change HasDerivAt v (G (v t)) t
    rw [same _ ((Real.le_sqrt_of_sq_le b).trans hrR.le)]
    exact dv t ht
  -- The solutions on nested intervals agree near each observation time.
  choose u initial sol uniq using segment
  let w := fun t => u (|t|+1) (by positivity) t
  have agree (T : ℝ) (hT : 0 < T) : EqOn w (u T hT) (Ioo (-T) T) := by
    intro t ht
    let r := min T (|t|+1)
    have tr : |t| < r := lt_min (abs_lt.mpr ht) (by linarith)
    have pr := (abs_nonneg _).trans_lt tr
    have sub₁ := Ioo_subset_Ioo (neg_le_neg (min_le_left T (|t|+1))) (min_le_left T (|t|+1))
    have sub₂ := Ioo_subset_Ioo (neg_le_neg (min_le_right T (|t|+1))) (min_le_right T (|t|+1))
    exact (uniq r pr _ (initial _ (by positivity)) (fun s hs => sol _ _ s (sub₂ hs)) (abs_lt.mp tr)).symm.trans
      (uniq r pr _ (initial _ hT) (fun s hs => sol _ _ s (sub₁ hs)) (abs_lt.mp tr))
  refine ⟨w,⟨initial _ _,?_⟩,?_⟩
  · intro t
    have ht : 0 < |t|+1 := by positivity
    have mem : t ∈ Ioo (-(|t|+1)) (|t|+1) := abs_lt.mp (by linarith)
    exact (sol _ ht t mem).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioo_mem_nhds mem.1 mem.2) (agree _ ht))
  · rintro v ⟨hv,dv⟩
    funext t
    exact (uniq (|t|+1) (by positivity) v hv (fun x _ => dv x)
      (show t ∈ Ioo (-(|t|+1)) (|t|+1) from abs_lt.mp (by linarith))).symm
end Continuation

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

/-- A positive linear operator and a bilinear load with zero diagonal
energy pairing give a unique global trajectory through `u₀` and the
three derivative curves used in the smoothing argument. -/
theorem global_semidiscrete_trajectory [FiniteDimensional ℝ V]
    (A : V →L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] V)
    (u₀ : V) (positive : ∀ v, 0 ≤ ⟪A v,v⟫) (skew : ∀ v, ⟪B v v,v⟫=0) :
    ∃ w y η ξ : ℝ → V, w 0=u₀ ∧ (∀ t,HasDerivAt w (y t) t) ∧
      (∀ t,HasDerivAt y (η t) t) ∧ (∀ t,HasDerivAt η (ξ t) t) ∧ Continuous ξ ∧
      (∀ t,y t+A (w t)+B (w t) (w t)=0) ∧
      (∀ v : ℝ → V, v 0=u₀ → (∀ t,HasDerivAt v (-(A (v t))-B (v t) (v t)) t) → v=w) := by
  let F := fun x : V => -(A x)-B x x
  have smooth : ContDiff ℝ ∞ F := by dsimp [F]; fun_prop
  letI := FiniteDimensional.complete ℝ V
  obtain ⟨w,⟨w₀,dw⟩,unique⟩ := finite_ode_continuation F u₀ smooth
    (galerkins_no_finite_escape A B u₀ positive skew)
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

/-- Construct the semidiscrete velocity through `u₀` and its first three
derivatives from the mass embedding, nonnegative viscosity and skew load. -/
theorem semidiscrete_existence {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [CompleteSpace V] [FiniteDimensional ℝ V]
    (J : H ≃L[ℝ] V)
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
  obtain ⟨w,y,η,ξ,w₀,hw,hy,hη,cξ,ode,_⟩ := global_semidiscrete_trajectory
    A (convectionOperator J b) (J u₀) positive (fun v => (test_convectionOperator _ _ _ _ _).trans (skew _))
  refine ⟨J.symm ∘ w,J.symm ∘ y,J.symm ∘ η,J.symm ∘ ξ,by simp [w₀],?_,?_,?_,
    J.symm.continuous.comp cξ,?_⟩
  · exact fun t => J.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hw t)
  · exact fun t => J.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hy t)
  · exact fun t => J.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hη t)
  · intro x; simpa [Function.comp_apply,A] using ode x

end CNSAV
