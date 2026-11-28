import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

namespace CNSAV
open Set MeasureTheory intervalIntegral
open scoped RealInnerProductSpace

/-- Testing the semidiscrete ODE with its velocity. A represents νA_h,
and B represents the quadratic convective load. -/
theorem semidiscrete_energy {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (w : ℝ → V) (A B : V → V) (dw : V) (t : ℝ) (hw : HasDerivAt w dw t)
    (ode : dw = -(A (w t))-B (w t)) (skew : ⟪w t,B (w t)⟫ = 0) :
    HasDerivAt (fun r => ‖w r‖^2) (-2*⟪w t,A (w t)⟫) t := by
  simpa [ode,inner_sub_right,inner_neg_right,skew] using hw.norm_sq

/-- Continuous Gronwall with a variable coefficient, needed at the
first H¹ estimate; ∫f is bounded by the basic L² energy identity. -/
theorem integrating_factor (g dg f : ℝ → ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hg : ∀ x, HasDerivAt g (dg x) x) (hf : Continuous f)
    (ineq : ∀ x ∈ Icc 0 T, dg x ≤ f x * g x) :
    g T ≤ g 0 * Real.exp (∫ x in (0:ℝ)..T, f x) := by
  let F := fun t : ℝ => ∫ x in (0:ℝ)..t, f x
  have hF (x : ℝ) : HasDerivAt F (f x) x :=
    integral_hasDerivAt_right (hf.intervalIntegrable 0 x)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hprod (x : ℝ) := ((hF x).neg.exp).mul (hg x)
  have hm := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0:ℝ) T)
    (fun x _ => (hprod x).continuousAt.continuousWithinAt)
    (fun x _ => (hprod x).hasDerivWithinAt) (fun x hx => by
      have hi := ineq x (interior_subset hx)
      dsimp
      nlinarith [mul_nonneg (Real.exp_pos (-F x)).le (sub_nonneg.mpr hi)])
  have h := hm (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  change Real.exp (-F T)*g T ≤ Real.exp (-F 0)*g 0 at h
  have hzero : F 0 = 0 := integral_same
  rw [hzero,neg_zero,Real.exp_zero,one_mul,Real.exp_neg,← div_eq_inv_mul] at h
  exact (div_le_iff₀ (Real.exp_pos _)).mp h

/-- Integrate y' + D ≤ G after multiplication by any nonnegative C¹
weight. The derivative of the weight is retained on the right. -/
theorem weighted_energy (y dy D G p dp : ℝ → ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hy : ∀ x, HasDerivAt y (dy x) x) (hp : ∀ x, HasDerivAt p (dp x) x)
    (hdy : Continuous dy) (hdp : Continuous dp) (hD : Continuous D) (hG : Continuous G)
    (nonneg : ∀ x ∈ Icc 0 T, 0 ≤ p x)
    (bound : ∀ x ∈ Icc 0 T, dy x + D x ≤ G x) :
    p T*y T + (∫ x in (0:ℝ)..T, p x*D x) ≤
      p 0*y 0 + (∫ x in (0:ℝ)..T, dp x*y x) + ∫ x in (0:ℝ)..T, p x*G x := by
  have cp : Continuous p := continuous_iff_continuousAt.mpr (fun x => (hp x).continuousAt)
  have cy : Continuous y := continuous_iff_continuousAt.mpr (fun x => (hy x).continuousAt)
  have hi := intervalIntegral.integral_mono_on (μ := volume) hT ((cp.mul (hdy.add hD)).intervalIntegrable 0 T)
    ((cp.mul hG).intervalIntegrable 0 T) (fun x hx => mul_le_mul_of_nonneg_left
      (bound x hx) (nonneg x hx))
  change (∫ x in (0:ℝ)..T, p x*(dy x+D x)) ≤ (∫ x in (0:ℝ)..T, p x*G x) at hi
  simp_rw [mul_add] at hi
  rw [intervalIntegral.integral_add ((cp.mul hdy).intervalIntegrable 0 T)
    ((cp.mul hD).intervalIntegrable 0 T),
    integral_mul_deriv_eq_deriv_mul_of_hasDerivAt cp.continuousOn cy.continuousOn
      (fun x _ => hp x) (fun x _ => hy x) (hdp.intervalIntegrable 0 T)
      (hdy.intervalIntegrable 0 T)] at hi
  linarith
/-- One weighted initial-layer step for p(t)=t^(j+1). It bounds the
new pointwise and integrated energies by the previous weighted energy
integral and the forcing integral, with no term involving y(0). -/
theorem power_weight (j : ℕ) (y dy D G : ℝ → ℝ) {C T : ℝ}
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hy0 : ∀ x ∈ Icc 0 T, 0 ≤ y x)
    (hy : ∀ x, HasDerivAt y (dy x) x)
    (hdy : Continuous dy) (hD : Continuous D) (hG : Continuous G)
    (bound : ∀ x ∈ Icc 0 T, dy x+D x ≤ C*y x+G x) :
    T^(j+1)*y T + (∫ x in (0:ℝ)..T, x^(j+1)*D x) ≤
      ((j+1:ℕ)+C*T)*(∫ x in (0:ℝ)..T, x^j*y x) + ∫ x in (0:ℝ)..T, x^(j+1)*G x := by
  have cy : Continuous y := continuous_iff_continuousAt.mpr (fun x => (hy x).continuousAt)
  have hp (x : ℝ) : HasDerivAt (fun t : ℝ => t^(j+1)) ((j+1:ℕ)*x^j) x := by
    simpa using hasDerivAt_pow (j+1) x
  have h := weighted_energy y dy D (fun x => C*y x+G x) (fun x => x^(j+1))
    (fun x => (j+1:ℕ)*x^j) hT hy hp hdy (by fun_prop) hD (by fun_prop)
    (fun x hx => pow_nonneg hx.1 _) bound
  have ci : Continuous (fun x : ℝ => x^j*y x) := by fun_prop
  have hj : Continuous (fun x : ℝ => x^(j+1)*(C*y x)) := by fun_prop
  have hk : Continuous (fun x : ℝ => x^(j+1)*G x) := by fun_prop
  have hi := intervalIntegral.integral_mono_on (μ := volume) hT (hj.intervalIntegrable 0 T)
    (((continuous_const (y := C*T)).mul ci).intervalIntegrable 0 T) (fun x hx => by
      rw [pow_succ]
      nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hC (sub_nonneg.mpr hx.2))
        (pow_nonneg hx.1 j)) (hy0 x hx)])
  simp only [zero_pow (Nat.succ_ne_zero j),zero_mul,zero_add] at h
  simp_rw [mul_add] at h
  rw [intervalIntegral.integral_add (hj.intervalIntegrable 0 T) (hk.intervalIntegrable 0 T)] at h
  simp_rw [mul_assoc] at h
  rw [intervalIntegral.integral_const_mul] at h
  change (∫ x in (0:ℝ)..T, x^(j+1)*(C*y x)) ≤ ∫ x in (0:ℝ)..T, (C*T)*(x^j*y x) at hi
  rw [intervalIntegral.integral_const_mul] at hi
  linarith

end CNSAV
