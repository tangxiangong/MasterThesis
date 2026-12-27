import CNSAV.Cascade

namespace CNSAV
open Set
open scoped RealInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Squared L² energy of an actual differentiable velocity. -/
noncomputable def massCurve (v dv : ℝ → V) (der : ∀ x, HasDerivAt v (dv x) x)
    (cd : Continuous dv) : EnergyCurve where
  val t := ‖v t‖^2
  slope t := 2*⟪v t,dv t⟫
  derivative := fun t => (der t).norm_sq
  continuousSlope := by
    have cv := continuous_iff_continuousAt.mpr (fun x => (der x).continuousAt)
    fun_prop
  nonneg _ := sq_nonneg _

/-- Squared energy norm of the same velocity, with fixed viscosity
absorbed into the self-adjoint positive stiffness operator A. -/
noncomputable def stiffnessCurve (A : V →L[ℝ] V)
    (symm : ∀ x y, ⟪A x,y⟫ = ⟪x,A y⟫) (pos : ∀ v, 0 ≤ ⟪A v,v⟫)
    (v dv : ℝ → V) (der : ∀ x, HasDerivAt v (dv x) x) (cd : Continuous dv) : EnergyCurve where
  val t := ⟪A (v t),v t⟫
  slope t := 2*⟪A (v t),dv t⟫
  derivative t := stiffness_energy A symm v (der t)
  continuousSlope := by
    have cv := continuous_iff_continuousAt.mpr (fun x => (der x).continuousAt)
    fun_prop
  nonneg t := pos (v t)

/-- Test the linearized ODE with v and with Av. Returns the two local
differential estimates without assuming either inequality. D measures
the dual norm of the forcing F. -/
theorem two_ode_tests (A : V →L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] V)
    (w v dv F : V) (D K : ℝ) (positive : 0 ≤ ⟪A v,v⟫)
    (ode : dv+A v+B w v+B v w=F) (skew : ⟪B w v,v⟫=0)
    (cross : |⟪B v w,v⟫| ≤ ⟪A v,v⟫/4+K*‖v‖^2)
    (lin : ‖B w v+B v w‖^2 ≤ K*Real.sqrt ⟪A v,v⟫*‖A v‖)
    (dual : |⟪F,v⟫| ≤ D*Real.sqrt ⟪A v,v⟫) :
    (2*⟪v,dv⟫+⟪A v,v⟫ ≤ 2*K*‖v‖^2+2*D^2) ∧
    (2*⟪A v,dv⟫+‖A v‖^2 ≤ 32*K^2*⟪A v,v⟫+2*‖F‖^2) := by
  have scaled : dv+(1:ℝ) • A v+B w v+B v w=F := by simpa using ode
  have h := linearized_energy A B w v dv F 1 K scaled skew (by linarith only [cross])
    (r := D^2) (by
      nlinarith [sq_nonneg (Real.sqrt ⟪A v,v⟫-2*D),Real.sq_sqrt positive])
  have s := forced_linearized_h1 dv (A v) (B w v+B v w) F K ⟪A v,v⟫ positive
    (by simpa [add_assoc] using ode) lin
  rw [real_inner_comm v dv] at h
  rw [real_inner_comm (A v) dv] at s
  exact ⟨by simpa using h,s⟩

/-- Base of the smoothing cascade, directly from the unforced ODE and
the equal-argument convection inequality. The fixed viscosity is
absorbed in A. The constant is chosen independently of the space. -/
theorem ode_base {T K L : ℝ} (hL : 0 ≤ L) :
    ∃ M ≥ 0, ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (A : V →L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] V) (w y : ℝ → V),
      (∀ v u, ⟪A v,u⟫=⟪v,A u⟫) → (∀ v, 0 ≤ ⟪A v,v⟫) →
      (∀ v, ⟪B v v,v⟫=0) → (∀ t, HasDerivAt w (y t) t) → Continuous y →
      (∀ t, y t+A (w t)+B (w t) (w t)=0) →
      (∀ v, ‖B v v‖^2 ≤ K*‖v‖*⟪A v,v⟫*‖A v‖) →
      ‖w 0‖^2 ≤ L → ⟪A (w 0),w 0⟫ ≤ L →
      ∀ t ∈ Icc 0 T, ‖w t‖^2 ≤ L ∧ ⟪A (w t),w t⟫ ≤ M ∧
        (∫ s in (0:ℝ)..t, ‖A (w s)‖^2) ≤ M ∧ (∫ s in (0:ℝ)..t, ‖y s‖^2) ≤ M := by
  let C := 4*K^2
  let H := L*Real.exp (C*L*(L/2))
  let D := L+C*L*H*(L/2)
  let Y := 3*D+K^2*L*H^2*T
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨max H (max D Y),hH.trans (le_max_left _ _),?_⟩
  intro V normV innerV A B w y symm pos skew hw cy ode conv e₀ g₀
  let g := fun t => ⟪A (w t),w t⟫
  let dg := fun t => 2*⟪A (w t),y t⟫
  have cw := continuous_iff_continuousAt.mpr (fun x => (hw x).continuousAt)
  have cg : Continuous g := by dsimp [g]; fun_prop
  have cdg : Continuous dg := by dsimp [dg]; fun_prop
  have deriv (x) : HasDerivAt g (dg x) x := stiffness_energy A symm w (hw x)
  have budget t (ht : 0 ≤ t) : ‖w t‖^2 ≤ L ∧ (∫ x in (0:ℝ)..t,g x) ≤ L/2 := by
    have h := kinetic_budget (fun x => ‖w x‖^2) g 1 t ht (by norm_num)
      (fun x => by
        have h := semidiscrete_energy w (fun v => A v) (fun v => B v v) (y x) x (hw x)
          (by have hh := ode x; linear_combination (norm := abel) hh)
          (by rw [real_inner_comm (B (w x) (w x)) (w x)]; exact skew _)
        simpa [g,← symm] using h) cg (fun s _ => pos _) (sq_nonneg _)
    exact ⟨h.1.trans e₀,by linarith [h.2]⟩
  have test t : dg t+‖A (w t)‖^2 ≤ C*‖w t‖^2*(g t)^2 := by
    have hh := ode_h1_inequality (y t) (A (w t)) (B (w t) (w t)) (by norm_num : (0:ℝ)<1)
      (by simpa using ode t) (conv (w t))
    change 2*⟪A (w t),y t⟫+_ ≤ _
    rw [real_inner_comm (y t) (A (w t))]
    dsimp [g,C]; linarith
  have gbound t (ht : 0 ≤ t) : g t ≤ H := by
    have hh := h1_from_energy g dg (fun x => ‖w x‖^2) (fun x => ‖A (w x)‖^2)
      ht hC hL (by fun_prop) cg deriv (pos _) (fun x _ => pos _)
      (fun x hx => (budget x hx.1).1) (budget t ht).2 (fun x _ => sq_nonneg _)
      (fun x _ => test x)
    exact hh.trans (mul_le_mul_of_nonneg_right g₀ (Real.exp_pos _).le)
  intro t ht
  have d_bound : (∫ x in (0:ℝ)..t, ‖A (w x)‖^2) ≤ D := by
    have hh := stokes_budget g dg (fun x => ‖w x‖^2) (fun x => ‖A (w x)‖^2)
      ht.1 hC hL hH deriv cdg (by fun_prop) (fun x hx => ⟨pos _,gbound x hx.1⟩)
      (fun x hx => (budget x hx.1).1) (budget t ht.1).2 (fun x _ => test x)
    exact hh.trans (add_le_add_right g₀ _)
  have y_bound (x) (hx : x ∈ Icc 0 t) : ‖y x‖^2 ≤ 3*‖A (w x)‖^2+K^2*L*H^2 := by
    have eq : y x= -(A (w x)+B (w x) (w x)) := by
      rw [eq_neg_iff_add_eq_zero,← add_assoc]; exact ode x
    have tr : ‖y x‖ ≤ ‖A (w x)‖+‖B (w x) (w x)‖ := by rw [eq,norm_neg]; apply norm_add_le
    have hP := mul_le_mul (budget x hx.1).1
      (pow_le_pow_left₀ (pos (w x)) (gbound x hx.1) 2) (sq_nonneg _) hL
    have load := conv (w x)
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) tr 2,
      sq_nonneg (‖A (w x)‖-‖B (w x) (w x)‖),
      sq_nonneg (‖A (w x)‖-K*‖w x‖*⟪A (w x),w x⟫),
      mul_le_mul_of_nonneg_left hP (sq_nonneg K)]
  have inty := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) ht.1
    ((show Continuous (fun x => ‖y x‖^2) by fun_prop).intervalIntegrable 0 t)
    ((show Continuous (fun x => 3*‖A (w x)‖^2+K^2*L*H^2) by fun_prop).intervalIntegrable 0 t) y_bound
  rw [intervalIntegral.integral_add ((show Continuous (fun x => 3*‖A (w x)‖^2) by fun_prop).intervalIntegrable 0 t)
    (intervalIntegral.intervalIntegrable_const (c := K^2*L*H^2)),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul] at inty
  have ty : (∫ x in (0:ℝ)..t, ‖y x‖^2) ≤ Y := by
    dsimp [Y]; nlinarith [mul_le_mul_of_nonneg_left ht.2 (by positivity : 0 ≤ K^2*L*H^2)]
  exact ⟨(budget t ht.1).1,(gbound t ht.1).trans (le_max_left _ _),
    d_bound.trans ((le_max_left D Y).trans (le_max_right H _)),
    ty.trans ((le_max_right D Y).trans (le_max_right H _))⟩

/-- Both differentiated ODEs pass into the four-layer energy argument.
The bound is uniform over trajectories, operators and finite-dimensional
spaces with the same constants. The outputs include the weighted integrals
of the energy norms of w' and w''. No norm of either initial derivative
is an input. -/
theorem ode_smoothing_with_integrals {T K L : ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K) (hL : 0 ≤ L) :
    ∃ M ≥ 1, ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (A : V →L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] V)
      (w y η ξ : ℝ → V) (D : ℝ → ℝ),
      (∀ x y, ⟪A x,y⟫=⟪x,A y⟫) → (∀ v, 0 ≤ ⟪A v,v⟫) →
      (∀ u v, ⟪B u v,v⟫=0) →
      (∀ t, HasDerivAt w (y t) t) → (∀ t, HasDerivAt y (η t) t) →
      (∀ t, HasDerivAt η (ξ t) t) → Continuous ξ → Continuous D →
      (∀ t, y t+A (w t)+B (w t) (w t)=0) →
      (∀ t ∈ Icc 0 T, (∫ x in (0:ℝ)..t, ‖y x‖^2) ≤ L) →
      (∀ t ∈ Icc 0 T, ∀ v, |⟪B v (w t),v⟫| ≤ ⟪A v,v⟫/4+K*‖v‖^2) →
      (∀ t ∈ Icc 0 T, ∀ v, ‖B (w t) v+B v (w t)‖^2 ≤ K*Real.sqrt ⟪A v,v⟫*‖A v‖) →
      (∀ t ∈ Icc 0 T, ∀ v, |⟪B (y t) (y t),v⟫| ≤ D t*Real.sqrt ⟪A v,v⟫) →
      (∀ t ∈ Icc 0 T, (D t)^2 ≤ K*(‖y t‖*(Real.sqrt ⟪A (y t),y t⟫)^3+‖y t‖^2*⟪A (y t),y t⟫)) →
      (∀ t ∈ Icc 0 T, ‖B (y t) (y t)‖^2 ≤ K*‖y t‖*⟪A (y t),y t⟫*‖A (y t)‖) →
      ∀ t ∈ Icc 0 T, t*‖y t‖^2 ≤ M ∧ t^2*⟪A (y t),y t⟫ ≤ M ∧
        t^3*‖η t‖^2 ≤ M ∧ t^4*⟪A (η t),η t⟫ ≤ M ∧
        (∫ x in (0:ℝ)..t,x*⟪A (y x),y x⟫) ≤ M ∧ (∫ x in (0:ℝ)..t,x^3*⟪A (η x),η x⟫) ≤ M := by
  let C := 64*(1+K)^2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  obtain ⟨M,m1,main⟩ := four_layer_smoothing_with_integrals T C L hT hC hL
  refine ⟨M,m1,?_⟩
  intro V normV innerV A B w y η ξ D symm pos skew hw hy hη cξ cD ode integral cross lin dual dualSize strong
  have cy := continuous_iff_continuousAt.mpr (fun x => (hy x).continuousAt)
  have cη := continuous_iff_continuousAt.mpr (fun x => (hη x).continuousAt)
  let Y := massCurve y η hy cη
  let H := stiffnessCurve A symm pos y η hy cη
  let Z := massCurve η ξ hη cξ
  let J := stiffnessCurve A symm pos η ξ hη cξ
  let ay := fun t => ‖A (y t)‖^2
  let az := fun t => ‖A (η t)‖^2
  let G := fun t => 8*(D t)^2
  let F := fun t => 8*‖B (y t) (y t)‖^2
  have diff := differentiate_ode A B w y η ξ univ isOpen_univ (fun x _ => hw x)
    (fun x _ => hy x) (fun x _ => hη x) (fun x _ => ode x)
  have one t (ht : t ∈ Icc 0 T) := two_ode_tests A B (w t) (y t) (η t) 0 0 K
    (pos _) (diff.1 t trivial) (skew _ _) (cross t ht _) (lin t ht _) (by simp)
  have two t (ht : t ∈ Icc 0 T) := two_ode_tests A B (w t) (η t) (ξ t)
    (-(2:ℝ) • B (y t) (y t)) (2*D t) K (pos _) (diff.2 t trivial) (skew _ _)
    (cross t ht _) (lin t ht _) (by
      rw [real_inner_smul_left,abs_mul]; norm_num
      linarith [dual t ht (η t)])
  have enlarge₁ : 2*K ≤ C := by dsimp [C]; nlinarith [sq_nonneg K]
  have enlarge₂ : 32*K^2 ≤ C := by dsimp [C]; nlinarith [sq_nonneg K]
  apply main Y H Z J ay az G F (by dsimp [ay]; fun_prop) (by dsimp [az]; fun_prop)
    (by dsimp [G]; fun_prop) (by dsimp [F]; fun_prop)
    (fun t _ => ⟨sq_nonneg _,sq_nonneg _,by dsimp [G]; positivity⟩) integral
  · intro t ht
    have h := (one t ht).1
    change 2*⟪y t,η t⟫+⟪A (y t),y t⟫ ≤ C*‖y t‖^2
    nlinarith [mul_le_mul_of_nonneg_right enlarge₁ (sq_nonneg ‖y t‖)]
  · intro t ht
    have h := (one t ht).2
    simp only [norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right enlarge₂ (pos _))
  · intro t ht
    have h := (two t ht).1
    change 2*⟪η t,ξ t⟫+⟪A (η t),η t⟫ ≤ C*‖η t‖^2+8*(D t)^2
    nlinarith [mul_le_mul_of_nonneg_right enlarge₁ (sq_nonneg ‖η t‖)]
  · intro t ht
    have h := (two t ht).2
    rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h
    change 2*⟪A (η t),ξ t⟫+‖A (η t)‖^2 ≤ C*⟪A (η t),η t⟫+8*‖B (y t) (y t)‖^2
    nlinarith [mul_le_mul_of_nonneg_right enlarge₂ (pos (η t))]
  · intro t ht
    have b := derivative_stokes_bridge (η t) (A (y t)) (B (w t) (y t)+B (y t) (w t))
      K ⟪A (y t),y t⟫ (pos _) (by simpa [add_assoc] using diff.1 t trivial) (lin t ht _)
    constructor
    · exact b.1.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; nlinarith [sq_nonneg K])
        (add_nonneg (sq_nonneg _) (pos _)))
    · exact b.2.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; nlinarith [sq_nonneg K])
        (add_nonneg (sq_nonneg _) (pos _)))
  · intro t ht
    change 8*(D t)^2 ≤ C*(Real.sqrt (‖y t‖^2)*(Real.sqrt ⟪A (y t),y t⟫)^3+
      ‖y t‖^2*⟪A (y t),y t⟫)
    rw [Real.sqrt_sq (norm_nonneg _)]
    have rhs := add_nonneg (mul_nonneg (norm_nonneg (y t)) (pow_nonneg (Real.sqrt_nonneg ⟪A (y t),y t⟫) 3))
      (mul_nonneg (sq_nonneg ‖y t‖) (pos (y t)))
    nlinarith [dualSize t ht,mul_le_mul_of_nonneg_right
      (show 8*K ≤ C by dsimp [C]; nlinarith [sq_nonneg K]) rhs]
  · intro t ht
    change 8*‖B (y t) (y t)‖^2 ≤ C*Real.sqrt (‖y t‖^2)*⟪A (y t),y t⟫*Real.sqrt (‖A (y t)‖^2)
    rw [Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)]
    nlinarith [strong t ht,mul_le_mul_of_nonneg_right
      (show 8*K ≤ C by dsimp [C]; nlinarith [sq_nonneg K])
      (mul_nonneg (mul_nonneg (norm_nonneg (y t)) (pos (y t))) (norm_nonneg (A (y t))))]

/-- Pointwise uniform smoothing for the differentiated ODEs. -/
theorem ode_smoothing {T K L : ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K) (hL : 0 ≤ L) :
    ∃ M ≥ 1, ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (A : V →L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] V)
      (w y η ξ : ℝ → V) (D : ℝ → ℝ),
      (∀ x y, ⟪A x,y⟫=⟪x,A y⟫) → (∀ v, 0 ≤ ⟪A v,v⟫) →
      (∀ u v, ⟪B u v,v⟫=0) →
      (∀ t, HasDerivAt w (y t) t) → (∀ t, HasDerivAt y (η t) t) →
      (∀ t, HasDerivAt η (ξ t) t) → Continuous ξ → Continuous D →
      (∀ t, y t+A (w t)+B (w t) (w t)=0) →
      (∀ t ∈ Icc 0 T, (∫ x in (0:ℝ)..t, ‖y x‖^2) ≤ L) →
      (∀ t ∈ Icc 0 T, ∀ v, |⟪B v (w t),v⟫| ≤ ⟪A v,v⟫/4+K*‖v‖^2) →
      (∀ t ∈ Icc 0 T, ∀ v, ‖B (w t) v+B v (w t)‖^2 ≤ K*Real.sqrt ⟪A v,v⟫*‖A v‖) →
      (∀ t ∈ Icc 0 T, ∀ v, |⟪B (y t) (y t),v⟫| ≤ D t*Real.sqrt ⟪A v,v⟫) →
      (∀ t ∈ Icc 0 T, (D t)^2 ≤ K*(‖y t‖*(Real.sqrt ⟪A (y t),y t⟫)^3+‖y t‖^2*⟪A (y t),y t⟫)) →
      (∀ t ∈ Icc 0 T, ‖B (y t) (y t)‖^2 ≤ K*‖y t‖*⟪A (y t),y t⟫*‖A (y t)‖) →
      ∀ t ∈ Icc 0 T, t*‖y t‖^2 ≤ M ∧ t^2*⟪A (y t),y t⟫ ≤ M ∧
        t^3*‖η t‖^2 ≤ M ∧ t^4*⟪A (η t),η t⟫ ≤ M := by
  obtain ⟨M,hM,bounds⟩ := ode_smoothing_with_integrals hT hK hL
  refine ⟨M,hM,?_⟩
  intro V _ _ A B w y η ξ D symm pos skew hw hy hη cξ cD ode integral cross lin dual dualSize strong t ht
  obtain ⟨y₁,y₂,y₃,y₄,_,_⟩ := bounds A B w y η ξ D symm pos skew hw hy hη cξ cD ode integral cross lin dual dualSize strong t ht
  exact ⟨y₁,y₂,y₃,y₄⟩

end CNSAV
