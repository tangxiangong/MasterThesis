import CNSAV.Weighted
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

namespace CNSAV
open scoped RealInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Differentiating the semidiscrete ODE. Viscosity is included in A.
The derivative identities are needed at positive times only; I is open. -/
theorem differentiate_ode (A : V →L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] V)
    (w y η ξ : ℝ → V) (I : Set ℝ) (hI : IsOpen I)
    (hw : ∀ t ∈ I, HasDerivAt w (y t) t)
    (hy : ∀ t ∈ I, HasDerivAt y (η t) t)
    (hη : ∀ t ∈ I, HasDerivAt η (ξ t) t)
    (ode : ∀ t ∈ I, y t+A (w t)+B (w t) (w t) = 0) :
    (∀ t ∈ I, η t+A (y t)+B (w t) (y t)+B (y t) (w t) = 0) ∧
    (∀ t ∈ I, ξ t+A (η t)+B (w t) (η t)+B (η t) (w t) = -(2:ℝ) • B (y t) (y t)) := by
  have first (t) (ht : t ∈ I) := ((hy t ht).add
    (A.hasFDerivAt.comp_hasDerivAt t (hw t ht))).add
    (B.hasDerivAt_of_bilinear (hw t ht) (hw t ht))
  have linearized (t) (ht : t ∈ I) :
      η t+A (y t)+B (w t) (y t)+B (y t) (w t) = 0 := by
    have hzero := (first t ht).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hI.mem_nhds ht) (fun s hs => (ode s hs).symm))
    simpa [add_assoc] using hzero.unique (hasDerivAt_const t (0:V))
  refine ⟨linearized, ?_⟩
  intro t ht
  have h := ((((hη t ht).add (A.hasFDerivAt.comp_hasDerivAt t (hy t ht))).add
    (B.hasDerivAt_of_bilinear (hw t ht) (hy t ht))).add
    (B.hasDerivAt_of_bilinear (hy t ht) (hw t ht))).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hI.mem_nhds ht) (fun s hs => (linearized s hs).symm))
  have hh := h.unique (hasDerivAt_const t (0:V))
  rw [neg_smul,two_smul]
  abel_nf at hh ⊢
  linear_combination (norm := abel) hh

/-- Semidiscrete H¹ energy derivative for a self-adjoint stiffness
operator: differentiating the two factors gives the same pairing. -/
theorem stiffness_energy (A : V →L[ℝ] V)
    (symm : ∀ u v, ⟪A u,v⟫ = ⟪u,A v⟫) (w : ℝ → V) {t : ℝ} {y : V}
    (h : HasDerivAt w y t) :
    HasDerivAt (fun s => ⟪A (w s),w s⟫) (2*⟪A (w t),y⟫) t := by
  have hd := (A.hasFDerivAt.comp_hasDerivAt t h).inner ℝ h
  convert hd using 1
  simp only [Function.comp_apply]
  rw [symm y (w t),real_inner_comm y (A (w t))]
  ring

/-- Exact bilinear decomposition used to separate the error-only term
from the terms involving the regularized exact trajectory. -/
theorem convection_difference (B : V →L[ℝ] V →L[ℝ] V) (X d : V) :
    B X X - B (X-d) (X-d) = B d X + B X d - B d d := by
  simp only [map_sub,ContinuousLinearMap.sub_apply]
  abel

/-- Test a differentiated ODE by v. The advecting w term vanishes
by skew symmetry even for a weakly divergence-free space. The other
linearized term is bounded by the paper's interpolation/Young estimate. -/
theorem linearized_energy (A : V →L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] V)
    (w v dv F : V) (ν C : ℝ)
    (ode : dv+ν • A v+B w v+B v w=F)
    (skew : ⟪B w v,v⟫=0)
    (cross : |⟪B v w,v⟫| ≤ (ν/4)*⟪A v,v⟫+C*‖v‖^2)
    {r : ℝ} (forcing : |⟪F,v⟫| ≤ (ν/4)*⟪A v,v⟫+r) :
    2*⟪dv,v⟫+ν*⟪A v,v⟫ ≤ 2*C*‖v‖^2+2*r := by
  have h := congrArg (fun z : V => ⟪z,v⟫) ode
  simp only [inner_add_left,real_inner_smul_left,skew,add_zero] at h
  linarith [(abs_le.mp cross).1,(abs_le.mp forcing).2]

/-- Purely algebraic absorption for the discrete Stokes bounds in the
appendix: νa ≤ b + C√d√a implies a ≤ 2b/ν + C²d/ν². -/
theorem absorb_stokes {ν a b c d : ℝ} (hν : 0 < ν) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (bound : ν*a ≤ b+c*Real.sqrt d*Real.sqrt a) :
    ν^2*a ≤ 2*ν*b+c^2*d := by
  have h := mul_le_mul_of_nonneg_left bound hν.le
  have hh := sq_nonneg (ν*Real.sqrt a-c*Real.sqrt d)
  nlinarith [Real.sq_sqrt ha,Real.sq_sqrt hd,
    show (ν*Real.sqrt a)^2 = ν^2*a by rw [mul_pow,Real.sq_sqrt ha],
    show (c*Real.sqrt d)^2 = c^2*d by rw [mul_pow,Real.sq_sqrt hd]]

/-- Pointwise weighted dual forcing in the second differentiated equation.
Taking t=s² makes all powers integral and exposes the t^(-1/2) term. -/
theorem dual_forcing_weight {s Y Y₁ F C K : ℝ} (hs : 0 < s)
    (hY : 0 ≤ Y) (hY₁ : 0 ≤ Y₁) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (first : s*Y ≤ K) (firstH : s^2*Y₁ ≤ K)
    (dual : F^2 ≤ C*(Y*Y₁^3+Y^2*Y₁^2)) :
    s^6*F^2 ≤ C*K^4*(1/s+1) := by
  have hy0 : 0 ≤ s*Y := by positivity
  have hy1 : 0 ≤ s^2*Y₁ := by positivity
  have h1 := mul_le_mul first (pow_le_pow_left₀ hy1 firstH 3)
    (pow_nonneg hy1 3) hK
  have h2 := mul_le_mul (pow_le_pow_left₀ hy0 first 2) (pow_le_pow_left₀ hy1 firstH 2)
    (sq_nonneg _) (sq_nonneg K)
  have b1 : s^6*Y*Y₁^3 ≤ K^4/s := by
    apply (le_div_iff₀ hs).mpr
    linarith only [h1]
  have b2 : s^6*Y^2*Y₁^2 ≤ K^4 := by linarith only [h2]
  simp only [div_eq_mul_inv] at b1 ⊢
  nlinarith [mul_le_mul_of_nonneg_left dual (by positivity : 0 ≤ s^6),
    mul_le_mul_of_nonneg_left b1 hC,mul_le_mul_of_nonneg_left b2 hC]

end CNSAV
