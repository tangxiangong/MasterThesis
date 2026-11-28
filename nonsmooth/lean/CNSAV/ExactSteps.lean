import CNSAV.Galerkin
import CNSAV.Residuals

namespace CNSAV
open Set MeasureTheory intervalIntegral
open scoped RealInnerProductSpace
variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Transport the actual L² Galerkin ODE to the energy dual used in
the residual analysis. All three operators refer to the same velocity space. -/
theorem weak_evolution (J : H ≃L[ℝ] V) (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H)
    (w : ℝ → H) (ν t : ℝ) (y : V) (dy : HasDerivAt (fun x => J (w x)) y t)
    (ode : y+ν • stokesOperator J (J (w t))+convectionOperator J b (J (w t)) (J (w t))=0) :
    HasDerivAt (fun x => massDual J (J (w x))) (-(ν • innerSL ℝ (w t)+b (w t) (w t))) t := by
  have eq := congrArg (massDual J) ode
  simp only [map_add,map_smul,map_zero,mass_stokes_is_stiffness,mass_convection_is_form] at eq
  have rate := (massDual J).hasFDerivAt.comp_hasDerivAt t dy
  have h : massDual J y= -(ν • innerSL ℝ (w t)+b (w t) (w t)) := by
    rw [eq_neg_iff_add_eq_zero,← add_assoc]; exact eq
  rwa [h] at rate

omit [CompleteSpace H] in
/-- Exact scalar residual after integrating s'=-γs and removing
b(X,X,X). The same statement applies with a nodal or midpoint test W. -/
theorem exact_scalar_residual (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H)
    (X W : H) (a z γ β Sstage : ℝ) (skew : b X X X=0) :
    let s := fun t : ℝ => Real.exp (-γ*t)
    (s z-s a)/(z-a)+γ*Sstage-β*b X X W =
      γ*(Sstage-(∫ t in a..z,s t)/(z-a))-β*b X X (W-X) := by
  let s := fun t : ℝ => Real.exp (-γ*t)
  have cs : Continuous s := by dsimp [s]; fun_prop
  have ds (x) : HasDerivAt s (-γ*s x) x := by
    simpa [s,mul_comm] using (((hasDerivAt_id' x).const_mul (-γ)).exp)
  have int := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => ds t)
    (((continuous_const (y := -γ)).mul cs).intervalIntegrable a z)
  rw [intervalIntegral.integral_const_mul] at int
  change (s z-s a)/(z-a)+γ*Sstage-β*b X X W =
    γ*(Sstage-(∫ t in a..z,s t)/(z-a))-β*b X X (W-X)
  rw [map_sub,skew,sub_zero,← int]; ring

/-- The *weak equation's* velocity residual obeys the consistency
bound. This composes the integrated semidiscrete equation, the scalar
cosh identity, and the two-interval kernel bounds without assuming a
bound for the residual. -/
theorem exact_cn_velocity (J : H ≃L[ℝ] V) (B : H →L[ℝ] H →L[ℝ] StrongDual ℝ H)
    (w y η : ℝ → H) {c a z T γ ν K L inv R P : ℝ}
    (hc : c < a) (haz : a < z) (ha : 0 ≤ a) (hT : z ≤ T)
    (hγ : 0 ≤ γ) (hν : 0 ≤ ν) (hK : 0 ≤ K) (hL : 0 ≤ L) (hi : 1 ≤ inv)
    (ratio : (z-a)/(2*(a-c)) ≤ R) (patch : z-c ≤ P*(z-a))
    (conv : ∀ u v, ‖B u v‖ ≤ L*‖u‖*‖v‖)
    (hw : ∀ t, HasDerivAt w (y t) t) (hy : ∀ t, HasDerivAt y (η t) t) (cη : Continuous η)
    (ode : ∀ t ∈ Icc a z, J (y t)+ν • stokesOperator J (J (w t))+
      convectionOperator J B (J (w t)) (J (w t))=0)
    (smooth : ∀ t ∈ Icc c z, ‖w t‖ ≤ K ∧ ‖y t‖ ≤ K*inv ∧ ‖η t‖ ≤ K*inv^2) :
    let k := z-a
    let β := Real.exp (γ*((a+z)/2))
    let Sstage := (Real.exp (-γ*a)+Real.exp (-γ*z))/2
    let X := (1+k/(2*(a-c))) • w a-(k/(2*(a-c))) • w c
    let W := (1/2:ℝ) • (w a+w z)
    let Kx := (1+2*R)*K
    ‖(1/k) • massDual J (J (w z-w a))+ν • innerSL ℝ W+(β*Sstage) • B X X‖ ≤
      (ν*K/2+Real.exp (γ*T)*γ^2*(L*Kx^2)+(2*L*Kx*((1+R)*K*P^2)+6*L*K^2))*(k*inv)^2 := by
  let k := z-a
  let X := (1+k/(2*(a-c))) • w a-(k/(2*(a-c))) • w c
  let W := (1/2:ℝ) • (w a+w z)
  let Jm := (massDual J).comp J.toContinuousLinearMap
  have cw := continuous_iff_continuousAt.mpr (fun t => (hw t).continuousAt)
  have id := exact_velocity_residual Jm (innerSL ℝ) B w W X a z ν (Real.cosh (γ*k/2)) cw
    (fun t ht => weak_evolution J B w ν t (J (y t))
      (J.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hw t))
      (ode t (by simpa [min_eq_left haz.le,max_eq_right haz.le] using ht)))
  have bd := cn_velocity_residual (innerSL ℝ) B w y η hc haz ha hT hγ hν hK hL hi ratio
    patch (fun v => (innerSL_apply_norm ℝ v).le) conv hw hy cη smooth
  dsimp only at id bd ⊢
  rw [scalar_factor]
  change ‖(1/k) • Jm (w z-w a)+ν • innerSL ℝ W+Real.cosh (γ*k/2) • B X X‖ ≤ _
  rw [id]
  convert bd using 2

end CNSAV
