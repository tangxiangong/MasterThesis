import LRISAV.FiniteElement
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Energy and force variation for the semidiscrete Galerkin trajectory. -/

namespace LRISAV

open Set MeasureTheory Filter
open scoped RealInnerProductSpace NNReal Topology

variable {H G X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The autonomous vector field of the pressure-free semidiscrete system. -/
def galerkinField (A : H →L[ℝ] H) (B : H →L[ℝ] H →L[ℝ] H) (u : H) : H :=
  -A u - B u u

/-- The Ritz identity, inverse estimate and contractive mass projection
give the initial graph bound for the projected velocity. Here `u` and
`Au` are the continuous initial velocity and its Stokes load, `J` embeds
the discrete space, and `P` and `R` are the mass and Ritz projections. -/
theorem galerkin_initial_graph (A : H →L[ℝ] H) (P : X →L[ℝ] H) (J : H →L[ℝ] X)
    (u Au : X) (Ru : H) {h Cᵢ Cᵣ M : ℝ} (hh : 0 < h) (hCi : 0 ≤ Cᵢ)
    (hPJ : P (J Ru) = Ru)
    (hproject : ∀ x, ‖P x‖ ≤ ‖x‖)
    (hRitz : A Ru = P Au)
    (hinverse : ∀ v, ‖A v‖ ≤ (Cᵢ / h ^ 2) * ‖v‖)
    (happrox : ‖u - J Ru‖ ≤ Cᵣ * h ^ 2 * M) :
    ‖A (P u)‖ ≤ ‖Au‖ + Cᵢ * Cᵣ * M := by
  have split : A (P u) = P Au + A (P (u - J Ru)) := by
    rw [map_sub, hPJ, map_sub, hRitz]
    abel
  calc
    ‖A (P u)‖ ≤ ‖P Au‖ + ‖A (P (u - J Ru))‖ := by
      rw [split]
      exact norm_add_le _ _
    _ ≤ ‖Au‖ + (Cᵢ / h ^ 2) * (Cᵣ * h ^ 2 * M) :=
      add_le_add (hproject Au) ((hinverse _).trans (mul_le_mul_of_nonneg_left
        ((hproject _).trans happrox) (div_nonneg hCi (sq_nonneg h))))
    _ = _ := by field_simp

variable (A : H →L[ℝ] H) (B : H →L[ℝ] H →L[ℝ] H) (D : H →L[ℝ] G)

/-- Testing the Galerkin equation with its velocity kills the convection
term. The derivative formula holds within the solution interval. -/
theorem galerkin_energy_derivative {U : ℝ → H} {I : Set ℝ} {t ν : ℝ}
    (hA : ∀ u, ⟪A u, u⟫ = ν * ‖D u‖ ^ 2)
    (hskew : ∀ a b, ⟪B a b, b⟫ = 0)
    (hU : HasDerivWithinAt U (galerkinField A B (U t)) I t) :
    HasDerivWithinAt (fun x => ‖U x‖ ^ 2) (-2 * ν * ‖D (U t)‖ ^ 2) I t := by
  simpa only [galerkinField, inner_sub_right, inner_neg_right,
    real_inner_comm (A (U t)) (U t), real_inner_comm (B (U t) (U t)) (U t),
    hskew, hA, sub_zero, neg_mul, mul_neg, mul_assoc] using hU.norm_sq

/-- Differentiating the bilinear nonlinear force uses one derivative of
the velocity. The equality gives its derivative within the interval. -/
theorem galerkin_force_derivative {U : ℝ → H} {v : H} {I : Set ℝ} {t : ℝ}
    (hU : HasDerivWithinAt U v I t) :
    HasDerivWithinAt (fun x => B (U x) (U x)) (B (U t) v + B v (U t)) I t :=
  B.hasDerivWithinAt_of_bilinear hU hU

/-- Differentiate the Galerkin equation and test with its time derivative
`w`. Skew convection removes the term `B(U,w)` from the energy. -/
theorem galerkin_differentiated_energy {U : ℝ → H} {I : Set ℝ} {t ν : ℝ}
    (hA : ∀ u, ⟪A u, u⟫ = ν * ‖D u‖ ^ 2)
    (hskew : ∀ a b, ⟪B a b, b⟫ = 0)
    (hU : HasDerivWithinAt U (galerkinField A B (U t)) I t) :
    let w := fun x => galerkinField A B (U x)
    HasDerivWithinAt (fun x => ‖w x‖ ^ 2)
      (-2 * ν * ‖D (w t)‖ ^ 2 - 2 * ⟪B (w t) (U t), w t⟫) I t := by
  let w := fun x => galerkinField A B (U x)
  have hw : HasDerivWithinAt w (-(A (w t)) - (B (U t) (w t) + B (w t) (U t))) I t :=
    (A.hasFDerivAt.comp_hasDerivWithinAt t hU).neg.sub (galerkin_force_derivative B hU)
  have equality : 2 * ⟪w t, -(A (w t)) - (B (U t) (w t) + B (w t) (U t))⟫ =
      -2 * ν * ‖D (w t)‖ ^ 2 - 2 * ⟪B (w t) (U t), w t⟫ := by
    rw [inner_sub_right, inner_neg_right, inner_add_right,
      real_inner_comm (A (w t)) (w t), real_inner_comm (B (U t) (w t)) (w t),
      real_inner_comm (B (w t) (U t)) (w t), hA, hskew, zero_add]
    ring
  dsimp only
  rw [← equality]
  exact hw.norm_sq

private theorem integral_eq_sub_on_Icc [CompleteSpace X] {U W : ℝ → X} {a b : ℝ}
    (hab : a ≤ b) (hU : ∀ t ∈ Icc a b, HasDerivWithinAt U (W t) (Icc a b) t)
    (hW : ContinuousOn W (Icc a b)) :
    (∫ t in a..b, W t) = U b - U a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (fun t ht => (hU t ht).continuousWithinAt) _ (hW.intervalIntegrable_of_Icc hab)
  intro t ht
  exact (hU t (Ioo_subset_Icc_self ht)).hasDerivAt
    (mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self)

private theorem gronwall_with_dissipation {y dy c d : ℝ → ℝ} {T : ℝ}
    (hy : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (dy t) (Icc 0 T) t)
    (hdy : ContinuousOn dy (Icc 0 T)) (hc : ContinuousOn c (Icc 0 T))
    (hd : ContinuousOn d (Icc 0 T)) (hy0 : ∀ t ∈ Icc 0 T, 0 ≤ y t)
    (hcp : ∀ t ∈ Icc 0 T, 0 ≤ c t) (hdp : ∀ t ∈ Icc 0 T, 0 ≤ d t)
    (hineq : ∀ t ∈ Icc 0 T, dy t + d t ≤ c t * y t) (t : ℝ) (ht : t ∈ Icc 0 T) :
    y t ≤ y 0 * Real.exp (∫ x in (0 : ℝ)..t, c x) ∧
    (∫ x in (0 : ℝ)..t, d x) ≤ y 0 * Real.exp (∫ x in (0 : ℝ)..t, c x) := by
  let I := Icc (0 : ℝ) T
  let C := fun b : ℝ => ∫ x in (0 : ℝ)..b, c x
  have dC b (hb : b ∈ I) : HasDerivWithinAt C (c b) I b := by
    haveI : Fact (b ∈ Icc 0 T) := ⟨hb⟩
    exact intervalIntegral.integral_hasDerivWithinAt_right
      ((hc.mono (Icc_subset_Icc le_rfl hb.2)).intervalIntegrable_of_Icc hb.1)
      (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc b) (hc b hb)
  let Y := fun b => Real.exp (-C b) * y b
  let dY := fun b => Real.exp (-C b) * (dy b - c b * y b)
  have hY b (hb : b ∈ I) : HasDerivWithinAt Y (dY b) I b := by
    convert ((dC b hb).neg.exp).mul (hy b hb) using 1
    dsimp [dY]
    ring
  have hmono : MonotoneOn C I := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
      (fun b hb => (dC b hb).continuousWithinAt)
      (fun b hb => (dC b (interior_subset hb)).mono interior_subset)
    exact fun b hb => hcp b (interior_subset hb)
  have hcY : ContinuousOn (Real.exp ∘ fun b => -C b) I := by
    exact Real.continuous_exp.comp_continuousOn
      (ContinuousOn.neg (fun b hb => (dC b hb).continuousWithinAt))
  have hyc : ContinuousOn y I := fun b hb => (hy b hb).continuousWithinAt
  have hdcY : ContinuousOn dY I := hcY.mul (hdy.sub (hc.mul hyc))
  have hsub : Icc (0 : ℝ) t ⊆ I := Icc_subset_Icc le_rfl ht.2
  have integralY := integral_eq_sub_on_Icc ht.1 (fun b hb => (hY b (hsub hb)).mono hsub)
    (hdcY.mono hsub)
  have hs : (∫ b in (0 : ℝ)..t, dY b) ≤
      ∫ b in (0 : ℝ)..t, -Real.exp (-C t) * d b := by
    apply intervalIntegral.integral_mono_on ht.1 (hdcY.mono hsub |>.intervalIntegrable_of_Icc ht.1)
      ((continuousOn_const.mul (hd.mono hsub)).intervalIntegrable_of_Icc ht.1)
    intro b hb
    have hweight : Real.exp (-C t) ≤ Real.exp (-C b) :=
      Real.exp_le_exp.mpr (neg_le_neg (hmono (hsub hb) ht hb.2))
    have hin := mul_le_mul_of_nonneg_left (show dy b - c b * y b ≤ -d b by
      linarith [hineq b (hsub hb)]) (Real.exp_pos (-C b)).le
    have hh := mul_le_mul_of_nonneg_right hweight (hdp b (hsub hb))
    dsimp only [dY]
    linarith only [hin, hh]
  rw [integralY, intervalIntegral.integral_const_mul] at hs
  have hzero : C 0 = 0 := intervalIntegral.integral_same
  change Real.exp (-C t) * y t - Real.exp (-C 0) * y 0 ≤ _ at hs
  rw [hzero, neg_zero, Real.exp_zero, one_mul] at hs
  have hsum : Real.exp (-C t) * (y t + ∫ b in (0 : ℝ)..t, d b) ≤ y 0 := by
    rw [mul_add]
    linarith only [hs]
  have hbound : y t + (∫ b in (0 : ℝ)..t, d b) ≤ y 0 * Real.exp (C t) := by
    have hdiv := (le_div_iff₀ (Real.exp_pos (-C t))).mpr (by simpa [mul_comm] using hsum)
    simpa [Real.exp_neg, div_inv_eq_mul] using hdiv
  constructor
  · have hdi := intervalIntegral.integral_nonneg (μ := volume) ht.1 (fun b hb => hdp b (hsub hb))
    linarith
  · linarith only [hy0 t ht, hbound]


/-- Exact integrated velocity energy identity for an ODE trajectory.
The time integral is nonnegative, so this also bounds the velocity norm. -/
theorem galerkin_kinetic_budget {U : ℝ → H} {t ν : ℝ} (ht : 0 ≤ t)
    (hA : ∀ u, ⟪A u, u⟫ = ν * ‖D u‖ ^ 2)
    (hskew : ∀ a b, ⟪B a b, b⟫ = 0)
    (hU : ∀ s ∈ Icc 0 t, HasDerivWithinAt U (galerkinField A B (U s)) (Icc 0 t) s) :
    ‖U t‖ ^ 2 + 2 * ν * (∫ s in (0 : ℝ)..t, ‖D (U s)‖ ^ 2) = ‖U 0‖ ^ 2 := by
  have hcont : ContinuousOn U (Icc 0 t) := fun s hs => (hU s hs).continuousWithinAt
  have hdu : ContinuousOn (fun s => -2 * ν * ‖D (U s)‖ ^ 2) (Icc 0 t) := by fun_prop
  have hi := integral_eq_sub_on_Icc ht
    (fun s hs => galerkin_energy_derivative A B D hA hskew (hU s hs)) hdu
  rw [intervalIntegral.integral_const_mul] at hi
  linarith

/-- Testing the Galerkin equation gives the gradient of the velocity
directly from the velocity and its time derivative. -/
theorem galerkin_gradient_test (u : H) {ν : ℝ}
    (hA : ∀ v, ⟪A v, v⟫ = ν * ‖D v‖ ^ 2)
    (hskew : ∀ a b, ⟪B a b, b⟫ = 0) :
    ν * ‖D u‖ ^ 2 ≤ ‖galerkinField A B u‖ * ‖u‖ := by
  have hi : ⟪galerkinField A B u, u⟫ = - ν * ‖D u‖ ^ 2 := by
    simp [galerkinField, inner_sub_left, hA, hskew]
  have h := abs_real_inner_le_norm (galerkinField A B u) u
  rw [hi, neg_mul, abs_neg] at h
  exact (le_abs_self _).trans h

/-- Integrating the differentiated energy inequality requires only the
time integral of the squared velocity gradient, supplied by kinetic
energy. It bounds both the derivative norm and its integrated gradient. -/
theorem galerkin_derivative_budget {U : ℝ → H} {T ν C : ℝ}
    (hν : 0 < ν) (hA : ∀ u, ⟪A u, u⟫ = ν * ‖D u‖ ^ 2)
    (hskew : ∀ a b, ⟪B a b, b⟫ = 0)
    (hLady : ∀ a b, |⟪B a b, a⟫| ≤ C * ‖D b‖ * ‖a‖ * ‖D a‖)
    (hU : ∀ s ∈ Icc 0 T, HasDerivWithinAt U (galerkinField A B (U s)) (Icc 0 T) s)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    let w := fun s => galerkinField A B (U s)
    let M := ‖w 0‖ ^ 2 * Real.exp ((C ^ 2 / ν) * (‖U 0‖ ^ 2 / (2 * ν)))
    ‖w t‖ ^ 2 ≤ M ∧ ν * (∫ s in (0 : ℝ)..t, ‖D (w s)‖ ^ 2) ≤ M := by
  let w := fun s => galerkinField A B (U s)
  let y := fun s => ‖w s‖ ^ 2
  let c := fun s => (C ^ 2 / ν) * ‖D (U s)‖ ^ 2
  let d := fun s => ν * ‖D (w s)‖ ^ 2
  let dy := fun s => -2 * ν * ‖D (w s)‖ ^ 2 - 2 * ⟪B (w s) (U s), w s⟫
  have hcont : ContinuousOn U (Icc 0 T) := fun s hs => (hU s hs).continuousWithinAt
  have hw : ContinuousOn w (Icc 0 T) := by dsimp [w, galerkinField]; fun_prop
  have hc : ContinuousOn c (Icc 0 T) := by dsimp [c]; fun_prop
  have hd : ContinuousOn d (Icc 0 T) := by dsimp [d]; fun_prop
  have hdy : ContinuousOn dy (Icc 0 T) := by dsimp [dy]; fun_prop
  have hineq s (hs : s ∈ Icc 0 T) : dy s + d s ≤ c s * y s := by
    have hcross := (neg_le_abs ⟪B (w s) (U s), w s⟫).trans (hLady (w s) (U s))
    have hYoung : 2 * (C * ‖D (U s)‖ * ‖w s‖ * ‖D (w s)‖) ≤
        d s + c s * y s := by
      apply le_of_mul_le_mul_left _ hν
      have hCν : ν * (C ^ 2 / ν) = C ^ 2 := by field_simp
      dsimp only [d, c, y]
      simp only [mul_add, ← mul_assoc, hCν]
      nlinarith only [sq_nonneg (ν * ‖D (w s)‖ - C * ‖D (U s)‖ * ‖w s‖)]
    dsimp only [dy, d] at *
    linarith only [hcross, hYoung]
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have budget := galerkin_kinetic_budget A B D ht.1 hA hskew
    (fun s hs => (hU s (hsub hs)).mono hsub)
  have hki : (∫ s in (0 : ℝ)..t, ‖D (U s)‖ ^ 2) ≤ ‖U 0‖ ^ 2 / (2 * ν) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [budget, sq_nonneg ‖U t‖]
  have hcap : (∫ s in (0 : ℝ)..t, c s) ≤ (C ^ 2 / ν) * (‖U 0‖ ^ 2 / (2 * ν)) := by
    dsimp only [c]
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left hki (by positivity)
  have henergy := gronwall_with_dissipation
    (fun s hs => galerkin_differentiated_energy A B D hA hskew (hU s hs))
    hdy hc hd (fun _ _ => sq_nonneg _)
    (fun s _ => by dsimp [c]; positivity) (fun s _ => by dsimp [d]; positivity)
    hineq t ht
  have hbound := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hcap) (sq_nonneg ‖w 0‖)
  refine ⟨henergy.1.trans hbound, ?_⟩
  have hdb := henergy.2.trans hbound
  dsimp only [d] at hdb
  rw [intervalIntegral.integral_const_mul] at hdb
  exact hdb

private theorem sqrt_of_sq_le {x a : ℝ} (hx : 0 ≤ x) (hh : x ^ 2 ≤ a) : x ≤ Real.sqrt a := by
  rw [← Real.sqrt_sq hx]
  exact Real.sqrt_le_sqrt hh

private theorem intervalIntegral_le_sqrt_squares {g : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hg : ContinuousOn g (Icc 0 T)) :
    (∫ t in (0 : ℝ)..T, g t) ≤ Real.sqrt T * Real.sqrt (∫ t in (0 : ℝ)..T, g t ^ 2) := by
  rcases hT.eq_or_lt with hzero | hpos
  · simp [← hzero]
  let a := ∫ t in (0 : ℝ)..T, g t
  let b := ∫ t in (0 : ℝ)..T, g t ^ 2
  have h1 : ContinuousOn (fun t => T ^ 2 * g t ^ 2) (Icc 0 T) := by fun_prop
  have h2 : ContinuousOn (fun t => (2 * T * a) * g t) (Icc 0 T) := by fun_prop
  have heq : (∫ t in (0 : ℝ)..T, (T * g t - a) ^ 2) = T * (T * b - a ^ 2) := calc
    _ = ∫ t in (0 : ℝ)..T, ((T ^ 2 * g t ^ 2 - (2 * T * a) * g t) + a ^ 2) := by
      apply intervalIntegral.integral_congr
      intro t _
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add ((h1.sub h2).intervalIntegrable_of_Icc hT)
          (intervalIntegrable_const (c := a ^ 2)),
        intervalIntegral.integral_sub (h1.intervalIntegrable_of_Icc hT) (h2.intervalIntegrable_of_Icc hT),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      change T ^ 2 * b - 2 * T * a * a + T * a ^ 2 = _
      ring
  have hn : 0 ≤ ∫ t in (0 : ℝ)..T, (T * g t - a) ^ 2 :=
    intervalIntegral.integral_nonneg hT (fun _ _ => sq_nonneg _)
  rw [heq] at hn
  have hs : a ^ 2 ≤ T * b := sub_nonneg.mp (nonneg_of_mul_nonneg_right hn hpos)
  change a ≤ Real.sqrt T * Real.sqrt b
  by_cases ha : 0 ≤ a
  · rw [← Real.sqrt_mul hT, ← Real.sqrt_sq ha]
    exact Real.sqrt_le_sqrt hs
  · exact (le_of_not_ge ha).trans (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

private theorem intervalIntegral_square_bound {f g : ℝ → ℝ} {T a b : ℝ} (hT : 0 ≤ T)
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hn : ∀ t ∈ Icc 0 T, 0 ≤ f t ∧ 0 ≤ g t)
    (hp : ∀ t ∈ Icc 0 T, f t ≤ a * Real.sqrt (g t) + b * g t) :
    (∫ t in (0 : ℝ)..T, f t ^ 2) ≤
      2 * a ^ 2 * (∫ t in (0 : ℝ)..T, g t) +
        2 * b ^ 2 * (∫ t in (0 : ℝ)..T, g t ^ 2) := by
  have h1 : ContinuousOn (fun t => 2 * a ^ 2 * g t) (Icc 0 T) := by fun_prop
  have h2 : ContinuousOn (fun t => 2 * b ^ 2 * g t ^ 2) (Icc 0 T) := by fun_prop
  have h := intervalIntegral.integral_mono_on (μ := volume) hT ((hf.pow 2).intervalIntegrable_of_Icc hT)
    ((h1.add h2).intervalIntegrable_of_Icc hT) (fun t ht => by
      have h₁ := pow_le_pow_left₀ (hn t ht).1 (hp t ht) 2
      have h₂ := congrArg (fun x => a ^ 2 * x) (Real.sq_sqrt (hn t ht).2)
      nlinarith only [h₁, h₂, sq_nonneg (a * Real.sqrt (g t) - b * g t)])
  rw [intervalIntegral.integral_add (h1.intervalIntegrable_of_Icc hT)
    (h2.intervalIntegrable_of_Icc hT), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  exact h

set_option maxHeartbeats 2000000 in
/-- Uniform semidiscrete regularity and force variation. The constants
depend on `ν`, the time horizon, the common trilinear and interpolation
constants, and bounds for the initial velocity and its Stokes load.
They are chosen before the Galerkin space or any operator is introduced.
The force derivative is supplied by differentiating the actual equation. -/
theorem galerkin_uniform_regularity {T ν C L : ℝ} (hT : 0 ≤ T) (hν : 0 < ν) (hC : 0 ≤ C)
    (hL : 0 ≤ L) :
    ∃ M ≥ 0, ∀ {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [NormedAddCommGroup G] [NormedSpace ℝ G]
      (A : H →L[ℝ] H) (B : H →L[ℝ] H →L[ℝ] H) (D : H →L[ℝ] G) (U : ℝ → H),
      (∀ u, ⟪A u, u⟫ = ν * ‖D u‖ ^ 2) →
      (∀ a b, ⟪B a b, b⟫ = 0) →
      (∀ a b, |⟪B a b, a⟫| ≤ C * ‖D b‖ * ‖a‖ * ‖D a‖) →
      (∀ a b, ‖B a b‖ ≤ C * Real.sqrt (‖a‖ * ‖A a‖) * ‖D b‖) →
      (∀ a b, ‖B a b‖ ≤ C * Real.sqrt (‖a‖ * ‖D a‖) * Real.sqrt (‖D b‖ * ‖A b‖)) →
      (∀ s ∈ Icc 0 T, HasDerivWithinAt U (galerkinField A B (U s)) (Icc 0 T) s) →
      ‖U 0‖ ≤ L → ‖A (U 0)‖ ≤ L →
      let w := fun t => galerkinField A B (U t)
      let f' := fun t => B (U t) (w t) + B (w t) (U t)
      (∀ t ∈ Icc 0 T, ‖U t‖ ≤ M ∧ ‖D (U t)‖ ≤ M ∧ ‖A (U t)‖ ≤ M ∧
        ‖w t‖ ≤ M ∧ ‖B (U t) (U t)‖ ≤ M ∧
        HasDerivWithinAt (fun x => B (U x) (U x)) (f' t) (Icc 0 T) t) ∧
      (∫ t in (0 : ℝ)..T, ‖D (w t)‖ ^ 2) ≤ M ∧
      (∫ t in (0 : ℝ)..T, ‖f' t‖ ^ 2) ≤ M ∧
      (∫ t in (0 : ℝ)..T, ‖f' t‖) ≤ M := by
  let G₀ := Real.sqrt (L ^ 2 / ν)
  let W₀ := L + C * L * G₀
  let Wsq := W₀ ^ 2 * Real.exp ((C ^ 2 / ν) * (L ^ 2 / (2 * ν)))
  let W := Real.sqrt Wsq
  let Gc := Real.sqrt (W * L / ν)
  let Ac := 2 * W + (C * Real.sqrt L * Gc) ^ 2
  let Fc := C * Real.sqrt (L * Ac)
  let Fd := (C * Real.sqrt W) * Real.sqrt (Gc * Ac)
  let Fsq := 2 * Fd ^ 2 * (Real.sqrt T * Real.sqrt (Wsq / ν)) + 2 * Fc ^ 2 * (Wsq / ν)
  let Ft := Real.sqrt T * Real.sqrt Fsq
  let M := L + Gc + Ac + W + Fc * Gc + Wsq / ν + Fsq + Ft
  have hW₀ : 0 ≤ W₀ := by dsimp [W₀]; positivity
  have hWsq : 0 ≤ Wsq := by dsimp [Wsq]; positivity
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hG : 0 ≤ Gc := Real.sqrt_nonneg _
  have hAc : 0 ≤ Ac := by dsimp [Ac]; positivity
  have hFc : 0 ≤ Fc := by dsimp [Fc]; positivity
  have hFd : 0 ≤ Fd := by dsimp [Fd]; positivity
  have hFsq : 0 ≤ Fsq := by dsimp [Fsq]; positivity
  have hFt₀ : 0 ≤ Ft := by dsimp [Ft]; positivity
  have hWdiv : 0 ≤ Wsq / ν := div_nonneg hWsq hν.le
  have hF : 0 ≤ Fc * Gc := mul_nonneg hFc hG
  refine ⟨M, by dsimp [M]; positivity, ?_⟩
  intro H G _ _ _ _ A B D U hA hskew hLady hBA hB4 hU hU₀ hA₀
  let w := fun t => galerkinField A B (U t)
  let f' := fun t => B (U t) (w t) + B (w t) (U t)
  have hGc (v : H) (a b : ℝ) (h₁ : ‖A v‖ ≤ a) (h₂ : ‖v‖ ≤ b) :
      ‖D v‖ ≤ Real.sqrt (a * b / ν) := by
    have hinner := (le_abs_self ⟪A v, v⟫).trans (abs_real_inner_le_norm (A v) v)
    rw [hA] at hinner
    apply sqrt_of_sq_le (norm_nonneg _)
    apply (le_div_iff₀ hν).mpr
    rw [mul_comm]
    exact hinner.trans (mul_le_mul h₁ h₂ (norm_nonneg _) (le_trans (norm_nonneg _) h₁))
  have hD₀ : ‖D (U 0)‖ ≤ G₀ := by simpa [G₀, pow_two] using hGc (U 0) L L hA₀ hU₀
  have hB₀ : ‖B (U 0) (U 0)‖ ≤ C * L * G₀ := by
    apply (hBA _ _).trans
    have hs := Real.sqrt_le_sqrt (mul_le_mul hU₀ hA₀ (norm_nonneg _) hL)
    rw [← pow_two, Real.sqrt_sq hL] at hs
    exact mul_le_mul (mul_le_mul_of_nonneg_left hs hC) hD₀ (norm_nonneg _) (mul_nonneg hC hL)
  have hw₀ : ‖w 0‖ ≤ W₀ := by
    have eq : w 0 = -(A (U 0) + B (U 0) (U 0)) := by dsimp [w, galerkinField]; abel
    rw [eq, norm_neg]
    exact (norm_add_le _ _).trans (add_le_add hA₀ hB₀)
  have dh (t : ℝ) (ht : t ∈ Icc 0 T) :=
    galerkin_derivative_budget A B D hν hA hskew hLady hU t ht
  have hbound : ‖w 0‖ ^ 2 * Real.exp ((C ^ 2 / ν) * (‖U 0‖ ^ 2 / (2 * ν))) ≤ Wsq := by
    apply mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hw₀ 2) _ (Real.exp_pos _).le (sq_nonneg _)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) hU₀ 2) (by positivity)) (by positivity)
  have hWi : (∫ t in (0 : ℝ)..T, ‖D (w t)‖ ^ 2) ≤ Wsq / ν := by
    apply (le_div_iff₀ hν).mpr
    rw [mul_comm]
    exact (dh T (right_mem_Icc.mpr hT)).2.trans hbound
  have hWt t (ht : t ∈ Icc 0 T) : ‖w t‖ ≤ W :=
    sqrt_of_sq_le (norm_nonneg _) ((dh t ht).1.trans hbound)
  have hUt t (ht : t ∈ Icc 0 T) : ‖U t‖ ≤ L := by
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
    have hi := galerkin_kinetic_budget A B D ht.1 hA hskew
      (fun s hs => (hU s (hsub hs)).mono hsub)
    have hn := intervalIntegral.integral_nonneg (μ := volume) ht.1
      (fun s _ => sq_nonneg ‖D (U s)‖)
    have he : ‖U t‖ ^ 2 ≤ ‖U 0‖ ^ 2 := by
      nlinarith only [hi, mul_nonneg hν.le hn]
    exact (by nlinarith only [he, norm_nonneg (U t), norm_nonneg (U 0)] : ‖U t‖ ≤ ‖U 0‖).trans hU₀
  have hGt t (ht : t ∈ Icc 0 T) : ‖D (U t)‖ ≤ Gc := by
    apply sqrt_of_sq_le (norm_nonneg _)
    apply (le_div_iff₀ hν).mpr
    rw [mul_comm]
    exact (galerkin_gradient_test A B D (U t) hA hskew).trans
      (mul_le_mul (hWt t ht) (hUt t ht) (norm_nonneg _) hW)
  have hAt t (ht : t ∈ Icc 0 T) : ‖A (U t)‖ ≤ Ac := by
    let x := ‖A (U t)‖
    let k := C * Real.sqrt L * Gc
    have htr : A (U t) = -(w t + B (U t) (U t)) := by dsimp [w, galerkinField]; abel
    have hx : x ≤ W + k * Real.sqrt x := by
      have h1 : Real.sqrt (‖U t‖ * x) ≤ Real.sqrt L * Real.sqrt x := by
        rw [← Real.sqrt_mul hL]
        exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (hUt t ht) (norm_nonneg _))
      have h2 := mul_le_mul (mul_le_mul_of_nonneg_left h1 hC) (hGt t ht)
        (norm_nonneg _) (by positivity)
      calc
        x ≤ ‖w t‖ + ‖B (U t) (U t)‖ := by dsimp only [x]; rw [htr, norm_neg]; exact norm_add_le _ _
        _ ≤ W + (C * (Real.sqrt L * Real.sqrt x)) * Gc :=
          add_le_add (hWt t ht) ((hBA _ _).trans h2)
        _ = _ := by dsimp only [k]; ring
    dsimp only [Ac]
    change x ≤ 2 * W + k ^ 2
    nlinarith only [hx, sq_nonneg (Real.sqrt x - k), Real.sq_sqrt (norm_nonneg (A (U t)))]
  have hcoeff t (ht : t ∈ Icc 0 T) : C * Real.sqrt (‖U t‖ * ‖A (U t)‖) ≤ Fc := by
    apply mul_le_mul_of_nonneg_left _ hC
    exact Real.sqrt_le_sqrt (mul_le_mul (hUt t ht) (hAt t ht) (norm_nonneg _) hL)
  have hFt t (ht : t ∈ Icc 0 T) : ‖B (U t) (U t)‖ ≤ Fc * Gc :=
    (hBA _ _).trans (mul_le_mul (hcoeff t ht) (hGt t ht) (norm_nonneg _) hFc)
  have hDft t (ht : t ∈ Icc 0 T) : ‖f' t‖ ≤ Fd * Real.sqrt ‖D (w t)‖ + Fc * ‖D (w t)‖ := by
    have h1 : ‖B (U t) (w t)‖ ≤ Fc * ‖D (w t)‖ :=
      (hBA _ _).trans (mul_le_mul_of_nonneg_right (hcoeff t ht) (norm_nonneg _))
    have h2 : Real.sqrt (‖w t‖ * ‖D (w t)‖) ≤ Real.sqrt W * Real.sqrt ‖D (w t)‖ := by
      rw [← Real.sqrt_mul hW]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (hWt t ht) (norm_nonneg _))
    have h3 : Real.sqrt (‖D (U t)‖ * ‖A (U t)‖) ≤ Real.sqrt (Gc * Ac) :=
      Real.sqrt_le_sqrt (mul_le_mul (hGt t ht) (hAt t ht) (norm_nonneg _) hG)
    have h4 := (hB4 (w t) (U t)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left h2 hC) h3 (Real.sqrt_nonneg _) (by positivity))
    calc
      ‖f' t‖ ≤ ‖B (U t) (w t)‖ + ‖B (w t) (U t)‖ := norm_add_le _ _
      _ ≤ _ := by dsimp only [Fd]; linarith only [h1, h4]
  have hu : ContinuousOn U (Icc 0 T) := fun t ht => (hU t ht).continuousWithinAt
  have hw : ContinuousOn w (Icc 0 T) := by dsimp [w, galerkinField]; fun_prop
  have hf' : ContinuousOn (fun t => ‖f' t‖) (Icc 0 T) := by dsimp [f']; fun_prop
  have hg : ContinuousOn (fun t => ‖D (w t)‖) (Icc 0 T) := by fun_prop
  have hsqrt := intervalIntegral_le_sqrt_squares hT hg
  have hL1 : (∫ t in (0 : ℝ)..T, ‖D (w t)‖) ≤ Real.sqrt T * Real.sqrt (Wsq / ν) :=
    hsqrt.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hWi) (Real.sqrt_nonneg T))
  have hsq : (∫ t in (0 : ℝ)..T, ‖f' t‖ ^ 2) ≤ Fsq := by
    apply (intervalIntegral_square_bound hT hf' hg
      (fun t _ => ⟨norm_nonneg _, norm_nonneg _⟩) hDft).trans
    exact add_le_add (mul_le_mul_of_nonneg_left hL1 (by positivity))
      (mul_le_mul_of_nonneg_left hWi (by positivity))
  have htotal : (∫ t in (0 : ℝ)..T, ‖f' t‖) ≤ Ft :=
    (intervalIntegral_le_sqrt_squares hT hf').trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsq) (Real.sqrt_nonneg T))
  refine ⟨fun t ht => ⟨(hUt t ht).trans ?_, (hGt t ht).trans ?_, (hAt t ht).trans ?_,
    (hWt t ht).trans ?_, (hFt t ht).trans ?_, galerkin_force_derivative B (hU t ht)⟩,
    hWi.trans ?_, hsq.trans ?_, htotal.trans ?_⟩ <;> dsimp only [M] <;> linarith


private noncomputable def radialCut (R : ℝ) (u : H) : H :=
  (R / max ‖u‖ R) • u

private theorem radialCut_norm {R : ℝ} (hR : 0 < R) (u : H) : ‖radialCut R u‖ ≤ R := by
  have hm : 0 < max ‖u‖ R := hR.trans_le (le_max_right _ _)
  rw [radialCut, norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hm.le), div_mul_eq_mul_div]
  apply (div_le_iff₀ hm).mpr
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) hR.le

private theorem radialCut_lipschitz {R : ℝ} (hR : 0 < R) :
    LipschitzWith 2 (radialCut (H := H) R) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  simp only [dist_eq_norm, NNReal.coe_ofNat]
  let a := max ‖u‖ R
  let b := max ‖v‖ R
  have ha : 0 < a := hR.trans_le (le_max_right _ _)
  have hb : 0 < b := hR.trans_le (le_max_right _ _)
  have hr : R / a ≤ 1 := (div_le_one ha).mpr (le_max_right _ _)
  have hdiff : |b - a| ≤ ‖u - v‖ := by
    have h := (abs_max_sub_max_le_abs ‖v‖ ‖u‖ R).trans (abs_norm_sub_norm_le v u)
    rwa [norm_sub_rev] at h
  have heq : radialCut R u - radialCut R v =
      (R / a) • (u - v) + (R * (b - a) / (a * b)) • v := by
    rw [radialCut, radialCut, smul_sub]
    change (R / a) • u - (R / b) • v =
      (R / a) • u - (R / a) • v + (R * (b - a) / (a * b)) • v
    have hf : R * (b - a) / (a * b) = R / a - R / b := by field_simp
    rw [hf, sub_smul]
    abel
  have h₁ : ‖(R / a) • (u - v)‖ ≤ ‖u - v‖ := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR.le ha.le)]
    exact mul_le_of_le_one_left (norm_nonneg _) hr
  have h₂ : ‖(R * (b - a) / (a * b)) • v‖ ≤ ‖u - v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hR,
      abs_of_pos (mul_pos ha hb)]
    have hRv := mul_le_mul hr (show ‖v‖ / b ≤ 1 from (div_le_one hb).mpr (le_max_left _ _))
      (div_nonneg (norm_nonneg _) hb.le) zero_le_one
    calc
      _ = ((R / a) * (‖v‖ / b)) * |b - a| := by ring
      _ ≤ |b - a| := mul_le_of_le_one_left (abs_nonneg _) (by simpa using hRv)
      _ ≤ _ := hdiff
  rw [heq, two_mul]
  exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

private theorem galerkinField_bounded {R : ℝ} (hR : 0 ≤ R) (u : H) (hu : ‖u‖ ≤ R) :
    ‖galerkinField A B u‖ ≤ ‖A‖ * R + ‖B‖ * R ^ 2 := by
  have h₁ := (A.le_opNorm u).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg _))
  have h₂ : ‖B u u‖ ≤ ‖B‖ * R ^ 2 := by
    rw [pow_two, ← mul_assoc]
    exact (B.le_opNorm₂ u u).trans (mul_le_mul_of_nonneg_left
      hu (by positivity)) |>.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hu (norm_nonneg B)) hR)
  exact (norm_sub_le _ _).trans (by simpa [norm_neg, mul_assoc] using add_le_add h₁ h₂)

private theorem galerkinField_lipschitz (R : ℝ≥0) :
    LipschitzOnWith ⟨‖A‖ + 2 * ‖B‖ * R, by positivity⟩ (galerkinField A B)
      (Metric.closedBall 0 (R : ℝ)) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  rw [Metric.mem_closedBall, dist_zero_right] at hu hv
  simp only [dist_eq_norm, NNReal.coe_mk]
  have heq : galerkinField A B u - galerkinField A B v =
      -A (u - v) - (B u (u - v) + B (u - v) v) := by
    simp only [galerkinField, map_sub, ContinuousLinearMap.sub_apply]
    abel
  have h₁ : ‖B u (u - v)‖ ≤ ‖B‖ * R * ‖u - v‖ :=
    (B.le_opNorm₂ _ _).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hu (norm_nonneg B)) (norm_nonneg _))
  have h₂ : ‖B (u - v) v‖ ≤ ‖B‖ * ‖u - v‖ * R :=
    (B.le_opNorm₂ _ _).trans (mul_le_mul_of_nonneg_left hv (by positivity))
  rw [heq]
  calc
    _ ≤ ‖A (u - v)‖ + (‖B u (u - v)‖ + ‖B (u - v) v‖) := by
      rw [← norm_neg (A (u - v))]
      exact (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ _ := by linarith only [h₁, h₂, A.le_opNorm (u - v)]

/-- The Galerkin ODE has at most one solution through the given
initial value on the closed forward time interval. Uniqueness uses a
Lipschitz bound on a ball containing both continuous trajectories. -/
theorem galerkin_trajectory_unique {U Z : ℝ → H} {T : ℝ} (hT : 0 ≤ T)
    (hU : ∀ t ∈ Icc 0 T, HasDerivWithinAt U (galerkinField A B (U t)) (Icc 0 T) t)
    (hZ : ∀ t ∈ Icc 0 T, HasDerivWithinAt Z (galerkinField A B (Z t)) (Icc 0 T) t)
    (h₀ : U 0 = Z 0) : EqOn U Z (Icc 0 T) := by
  have hu : ContinuousOn U (Icc 0 T) := fun t ht => (hU t ht).continuousWithinAt
  have hz : ContinuousOn Z (Icc 0 T) := fun t ht => (hZ t ht).continuousWithinAt
  obtain ⟨tu, _, htu⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT) hu.norm
  obtain ⟨tz, _, htz⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT) hz.norm
  let R : ℝ≥0 := ⟨max ‖U tu‖ ‖Z tz‖, (norm_nonneg _).trans (le_max_left _ _)⟩
  have hRight t (ht : t ∈ Ico (0 : ℝ) T) : Icc 0 T ∈ 𝓝[Ici t] t := by
    have h₁ : Ici t ∈ 𝓝[Ici t] t := self_mem_nhdsWithin
    have h₂ : Iio T ∈ 𝓝[Ici t] t := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)
    exact mem_of_superset (inter_mem h₁ h₂) (fun x hx => ⟨ht.1.trans hx.1, hx.2.le⟩)
  apply ODE_solution_unique_of_mem_Icc_right
    (s := fun _ => Metric.closedBall 0 (R : ℝ))
    (v := fun _ => galerkinField A B)
    (fun _ _ => galerkinField_lipschitz A B R)
    hu _ _ hz _ _ h₀
  · exact fun t ht => (hU t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (hRight t ht)
  · intro t ht
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (htu (Ico_subset_Icc_self ht)).trans (le_max_left _ _)
  · exact fun t ht => (hZ t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (hRight t ht)
  · intro t ht
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (htz (Ico_subset_Icc_self ht)).trans (le_max_right _ _)

/-- A dissipative Galerkin ODE with bilinear skew convection has a
trajectory through every initial vector, on the entire forward
interval. Picard–Lindelöf is applied to a bounded radial truncation.
The energy identity forces the solution to stay inside the radius. -/
theorem galerkin_trajectory_exists [CompleteSpace H] (u₀ : H) {T : ℝ} (hT : 0 ≤ T)
    (hA : ∀ u, 0 ≤ ⟪A u, u⟫) (hskew : ∀ a b, ⟪B a b, b⟫ = 0) :
    ∃ U : ℝ → H, U 0 = u₀ ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt U (galerkinField A B (U t)) (Icc 0 T) t := by
  let R : ℝ≥0 := ⟨‖u₀‖ + 1, by positivity⟩
  have hR : 0 < (R : ℝ) := by dsimp [R]; positivity
  let F := galerkinField A B ∘ radialCut (R : ℝ)
  let K : ℝ≥0 := ⟨‖A‖ + 2 * ‖B‖ * R, by positivity⟩
  let L : ℝ≥0 := ⟨‖A‖ * R + ‖B‖ * (R : ℝ) ^ 2, by positivity⟩
  have hF : LipschitzOnWith (K * 2) F (univ : Set H) :=
    (galerkinField_lipschitz A B R).comp (radialCut_lipschitz hR).lipschitzOnWith (fun x _ => by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact radialCut_norm hR x)
  have hFnorm x : ‖F x‖ ≤ (L : ℝ) :=
    galerkinField_bounded A B hR.le _ (radialCut_norm hR x)
  let a : ℝ≥0 := L * ⟨T, hT⟩
  let t₀ : Icc (0 : ℝ) T := ⟨0, left_mem_Icc.mpr hT⟩
  have hpicard : IsPicardLindelof (fun _ => F) t₀ u₀ a 0 L (K * 2) := by
    apply IsPicardLindelof.of_time_independent (fun x _ => hFnorm x)
      (hF.mono (subset_univ _))
    change (L : ℝ) * max (T - 0) (0 - 0) ≤ (L : ℝ) * T - 0
    simp [max_eq_left hT]
  obtain ⟨U, hU₀, hU⟩ := hpicard.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  change U 0 = u₀ at hU₀
  have henergy t (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt (fun s => ‖U s‖ ^ 2) (2 * ⟪U t, F (U t)⟫) (Icc 0 T) t :=
    (hU t ht).norm_sq
  have htest x : ⟪x, F x⟫ ≤ 0 := by
    let q := (R : ℝ) / max ‖x‖ (R : ℝ)
    have hq : 0 < q := div_pos hR (hR.trans_le (le_max_right _ _))
    have hp : ⟪F x, radialCut (R : ℝ) x⟫ ≤ 0 := by
      change ⟪galerkinField A B (radialCut (R : ℝ) x), radialCut (R : ℝ) x⟫ ≤ 0
      simp only [galerkinField, inner_sub_left, inner_neg_left, hskew, sub_zero, neg_nonpos]
      exact hA _
    change ⟪F x, q • x⟫ ≤ 0 at hp
    rw [real_inner_smul_right] at hp
    rw [real_inner_comm]
    exact nonpos_of_mul_nonpos_right hp hq
  have hanti : AntitoneOn (fun s => ‖U s‖ ^ 2) (Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (fun t ht => (henergy t ht).continuousWithinAt)
      (fun t ht => (henergy t (interior_subset ht)).mono interior_subset)
      (fun t _ => mul_nonpos_of_nonneg_of_nonpos (by norm_num) (htest (U t)))
  refine ⟨U, hU₀, fun t ht => ?_⟩
  have hnormsq : ‖U t‖ ^ 2 ≤ ‖u₀‖ ^ 2 := by
    simpa only [hU₀] using hanti (left_mem_Icc.mpr hT) ht ht.1
  have hnorm : ‖U t‖ ≤ ‖u₀‖ := by
    nlinarith only [hnormsq, norm_nonneg (U t), norm_nonneg u₀]
  have hb : ‖U t‖ ≤ (R : ℝ) := hnorm.trans (le_add_of_nonneg_right zero_le_one)
  have heq : radialCut (R : ℝ) (U t) = U t := by
    rw [radialCut, max_eq_right hb, div_self hR.ne', one_smul]
  simpa only [F, Function.comp_apply, heq] using hU t ht


/-- Velocity increments of the Galerkin solution equal the time
integral of its pressure-free right-hand side. -/
theorem galerkin_velocity_fundamental_theorem [CompleteSpace H]
    (U : ℝ → H) {T a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hU : ∀ s ∈ Icc 0 T, HasDerivWithinAt U (galerkinField A B (U s)) (Icc 0 T) s) :
    (∫ s in a..b, galerkinField A B (U s)) = U b - U a := by
  have hu : ContinuousOn U (Icc 0 T) := fun s hs => (hU s hs).continuousWithinAt
  have hw : ContinuousOn (fun t => galerkinField A B (U t)) (Icc 0 T) := by
    unfold galerkinField
    fun_prop
  have hsub := Icc_subset_Icc ha hb
  exact integral_eq_sub_on_Icc hab
    (fun s hs => (hU s (hsub hs)).mono hsub) (hw.mono hsub)

/-- The exact force increments are the integrals of their
time derivatives. Both are evaluated along the Galerkin solution. -/
theorem galerkin_force_fundamental_theorem [CompleteSpace H]
    (U : ℝ → H) {T a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hU : ∀ s ∈ Icc 0 T, HasDerivWithinAt U (galerkinField A B (U s)) (Icc 0 T) s) :
    let w := fun s => galerkinField A B (U s)
    (∫ s in a..b, B (U s) (w s) + B (w s) (U s)) =
      B (U b) (U b) - B (U a) (U a) := by
  let w := fun s => galerkinField A B (U s)
  have hu : ContinuousOn U (Icc 0 T) := fun s hs => (hU s hs).continuousWithinAt
  have hw : ContinuousOn w (Icc 0 T) := by dsimp [w, galerkinField]; fun_prop
  have hc : ContinuousOn (fun s => B (U s) (w s) + B (w s) (U s)) (Icc 0 T) := by fun_prop
  have hsub := Icc_subset_Icc ha hb
  exact integral_eq_sub_on_Icc hab
    (fun s hs => (galerkin_force_derivative B (hU s (hsub hs))).mono hsub) (hc.mono hsub)

open scoped BigOperators in
/-- The exact Galerkin force has bounded variation along every monotone
partition of the time interval. Its summed increments are bounded by
the integral of the norm of the derivative given by the equation. -/
theorem galerkin_force_partition_variation [CompleteSpace H]
    (U : ℝ → H) {T : ℝ}
    (hU : ∀ s ∈ Icc 0 T, HasDerivWithinAt U (galerkinField A B (U s)) (Icc 0 T) s)
    (t : ℕ → ℝ) (ht : Monotone t) (N : ℕ) (hstart : 0 ≤ t 0) (hend : t N ≤ T) :
    let f := fun s => B (U s) (U s)
    let w := fun s => galerkinField A B (U s)
    let f' := fun s => B (U s) (w s) + B (w s) (U s)
    (∑ k ∈ Finset.range N, ‖f (t (k + 1)) - f (t k)‖) ≤
      ∫ s in t 0..t N, ‖f' s‖ := by
  let f := fun s => B (U s) (U s)
  let w := fun s => galerkinField A B (U s)
  let f' := fun s => B (U s) (w s) + B (w s) (U s)
  have hu : ContinuousOn U (Icc 0 T) := fun s hs => (hU s hs).continuousWithinAt
  have hw : ContinuousOn w (Icc 0 T) := by dsimp [w, galerkinField]; fun_prop
  have hc : ContinuousOn f' (Icc 0 T) := by dsimp [f']; fun_prop
  have hsub {k j : ℕ} (hj : j ≤ N) : Icc (t k) (t j) ⊆ Icc 0 T :=
    Icc_subset_Icc (hstart.trans (ht (Nat.zero_le k))) ((ht hj).trans hend)
  have hvariation (k : ℕ) (hk : k + 1 ≤ N) :
      ‖f (t (k + 1)) - f (t k)‖ ≤ ∫ s in t k..t (k + 1), ‖f' s‖ := by
    have hint := integral_eq_sub_on_Icc (ht (Nat.le_succ k))
      (fun s hs => (galerkin_force_derivative B (hU s (hsub hk hs))).mono (hsub hk))
      (hc.mono (hsub hk))
    rw [← hint]
    exact intervalIntegral.norm_integral_le_integral_norm (ht (Nat.le_succ k))
  have hsum (n : ℕ) (hn : n ≤ N) :
      (∑ k ∈ Finset.range n, ‖f (t (k + 1)) - f (t k)‖) ≤
        ∫ s in t 0..t n, ‖f' s‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hin := add_le_add (ih (Nat.le_of_succ_le hn)) (hvariation n hn)
      rw [intervalIntegral.integral_add_adjacent_intervals
        ((hc.norm.mono (hsub (Nat.le_of_succ_le hn))).intervalIntegrable_of_Icc (ht (Nat.zero_le n)))
        ((hc.norm.mono (hsub hn)).intervalIntegrable_of_Icc (ht (Nat.le_succ n)))] at hin
      exact hin
  exact hsum N le_rfl

end LRISAV

namespace LRISAV.FiniteElement

open scoped RealInnerProductSpace

variable {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace V] [CompleteSpace H]
  (J : V →L[ℝ] H) (K : Submodule ℝ V) [FiniteDimensional ℝ K] (hJ : Function.Injective J)

section RestrictedLoad

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Restrict a physical-space load to the solenoidal mass space by the
adjoint of its isometric inclusion. This is the Leray restriction of the
load, prior to its finite element projection. -/
noncomputable def restrictedConvectionLoad (i : H →ₗᵢ[ℝ] E)
    (raw : massSpace J K →L[ℝ] massSpace J K →L[ℝ] E) :
    massSpace J K →L[ℝ] massSpace J K →L[ℝ] H :=
  (ContinuousLinearMap.compL ℝ (massSpace J K) E H i.toContinuousLinearMap.adjoint).comp raw

omit [CompleteSpace V] [FiniteDimensional ℝ K] in
/-- Restricting the load gives exactly the original pairing against the
embedded solenoidal test function. -/
theorem restrictedConvectionLoad_test (i : H →ₗᵢ[ℝ] E)
    (raw : massSpace J K →L[ℝ] massSpace J K →L[ℝ] E) (a b : massSpace J K) (v : H) :
    ⟪restrictedConvectionLoad J K i raw a b, v⟫ = ⟪raw a b, i v⟫ :=
  i.toContinuousLinearMap.adjoint_inner_left v (raw a b)

omit [CompleteSpace V] [FiniteDimensional ℝ K] in
/-- The Leray restriction of a convection load is contractive in the
mass norm, since the solenoidal inclusion is isometric. -/
theorem restrictedConvectionLoad_norm (i : H →ₗᵢ[ℝ] E)
    (raw : massSpace J K →L[ℝ] massSpace J K →L[ℝ] E) (a b : massSpace J K) :
    ‖restrictedConvectionLoad J K i raw a b‖ ≤ ‖raw a b‖ := by
  let x := restrictedConvectionLoad J K i raw a b
  have hs : ‖x‖ ^ 2 ≤ ‖raw a b‖ * ‖x‖ := calc
    _ = ⟪x, x⟫ := (real_inner_self_eq_norm_sq _).symm
    _ = ⟪raw a b, i x⟫ := restrictedConvectionLoad_test J K i raw a b x
    _ ≤ _ := by simpa only [i.norm_map] using real_inner_le_norm (raw a b) (i x)
  rcases (norm_nonneg x).eq_or_lt with hzero | hpos
  · rw [← hzero]
    exact norm_nonneg _
  · exact le_of_mul_le_mul_right (by simpa [pow_two] using hs) hpos

end RestrictedLoad

/-- Project the bilinear convective load onto the mass-space finite
element velocity space. The underlying convection load is taken in the
ambient mass space. -/
noncomputable def projectedConvection
    (B : massSpace J K →L[ℝ] massSpace J K →L[ℝ] H) :
    massSpace J K →L[ℝ] massSpace J K →L[ℝ] massSpace J K :=
  (ContinuousLinearMap.compL ℝ (massSpace J K) H (massSpace J K)
    (massSpace J K).orthogonalProjection).comp B

omit [CompleteSpace V] [CompleteSpace H] in
/-- The projected convective load has the same action on every
discrete velocity test function as the ambient load. -/
theorem projectedConvection_test (B : massSpace J K →L[ℝ] massSpace J K →L[ℝ] H)
    (a b v : massSpace J K) :
    ⟪projectedConvection J K B a b, v⟫ = ⟪B a b, (v : H)⟫ :=
  (massSpace J K).inner_orthogonalProjection_eq_of_mem_right v (B a b)

omit [CompleteSpace V] [CompleteSpace H] in
/-- Projecting convection can only decrease its mass norm. -/
theorem projectedConvection_norm (B : massSpace J K →L[ℝ] massSpace J K →L[ℝ] H)
    (a b : massSpace J K) :
    ‖projectedConvection J K B a b‖ ≤ ‖B a b‖ :=
  (massSpace J K).norm_orthogonalProjection_apply_le (B a b)

/-- The common coefficient in the discrete Agmon inequality. -/
noncomputable def agmonCoefficient (C : ℝ) : ℝ :=
  let D := C ^ 2
  let R := (C ^ 2 * C + C) * C
  let M := 1 + R * D
  let B := (C * D * (1 + C) ^ 2) ^ 2 * (C ^ 4 * M) * D ^ 2
  Real.sqrt (C ^ 2 * M) + Real.sqrt (1 + B) + Real.sqrt ((C * (R + D)) ^ 2 * D)

/-- The common coefficient in the discrete gradient interpolation inequality. -/
noncomputable def gradientCoefficient (C : ℝ) : ℝ :=
  Real.sqrt (C ^ 4 * (C ^ 2 + C)) + Real.sqrt (C ^ 2 * (2 * C ^ 2) ^ 2)

set_option maxHeartbeats 1500000 in
/-- Discrete Agmon and gradient interpolation turn the ambient Hölder
bounds into the three convection bounds needed by Galerkin regularity.
The only constants come from the common Fortin, Stokes, inverse and
continuous interpolation bounds. The gradient norm is weighted by
the fixed viscosity. Finite-p Fortin stability is used on Stokes
reconstructions, and the Gagliardo–Nirenberg bound on their Fortin
errors. These estimates only evaluate the auxiliary seminorms on
the span of the reconstructed and discrete velocities. -/
theorem projectedConvection_bounds (F : V →ₗ[ℝ] K) (q : V → ℝ) (L W G Q : Seminorm ℝ V)
    (raw : massSpace J K →L[ℝ] massSpace J K →L[ℝ] H)
    {h C : ℝ} (hh : 0 < h) (hC : 0 ≤ C)
    (hq : ∀ f, 0 ≤ q (J.adjoint f)) (hreg : ∀ f, q (J.adjoint f) ≤ C * ‖f‖)
    (hFmass1 : ∀ x, ‖J (x - F x)‖ ≤ C * h * ‖x‖)
    (hFenergyStable : ∀ x, ‖F x‖ ≤ C * ‖x‖)
    (hFmass2 : ∀ f, ‖J (J.adjoint f - F (J.adjoint f))‖ ≤ C * h ^ 2 * q (J.adjoint f))
    (hFenergy2 : ∀ f, ‖J.adjoint f - F (J.adjoint f)‖ ≤ C * h * q (J.adjoint f))
    (hFstable4 : ∀ f, W (F (J.adjoint f)) ≤ C * W (J.adjoint f))
    (hInverse : ∀ w : K, ‖w‖ ≤ (C / h) * ‖J w‖)
    (hInvSup : ∀ w : K, L w ≤ (C / h) * ‖J w‖)
    (hInvGrad : ∀ w : K, G w ^ 2 ≤ (C / h) * ‖w‖ ^ 2)
    (hAgmon : ∀ f, L (J.adjoint f) ^ 2 ≤ C * ‖J (J.adjoint f)‖ * q (J.adjoint f))
    (hGN : ∀ f, L (J.adjoint f - F (J.adjoint f)) ^ 3 ≤
      C * ‖J (J.adjoint f - F (J.adjoint f))‖ * W (J.adjoint f - F (J.adjoint f)) ^ 2)
    (hInterpMass : ∀ f, W (J.adjoint f) ^ 4 ≤ C * ‖J (J.adjoint f)‖ * q (J.adjoint f) ^ 3)
    (hInterpEnergy : ∀ f, W (J.adjoint f) ^ 2 ≤ C * ‖J.adjoint f‖ * q (J.adjoint f))
    (hGradient : ∀ x, G x ≤ W x) :
    let D := energyCoordinate J K hJ
    let A := massStokes J K hJ
    let B := projectedConvection J K raw
    let Cb := C ^ 2 + C * agmonCoefficient C + C * Real.sqrt C * gradientCoefficient C
    (∀ a b, ‖raw a b‖ ≤ C * L (D a) * ‖D b‖) →
    (∀ a b, ‖raw a b‖ ≤ C * Q (D a) * G (D b)) →
    (∀ a b, |⟪raw a b, (a : H)⟫| ≤ C * (Q (D a) ^ 2 * ‖D b‖)) →
    (∀ a, Q (D a) ^ 2 ≤ C * ‖a‖ * ‖D a‖) →
    (∀ a b, |⟪B a b, a⟫| ≤ Cb * ‖D b‖ * ‖a‖ * ‖D a‖) ∧
    (∀ a b, ‖B a b‖ ≤ Cb * Real.sqrt (‖a‖ * ‖A a‖) * ‖D b‖) ∧
    (∀ a b, ‖B a b‖ ≤ Cb * Real.sqrt (‖a‖ * ‖D a‖) * Real.sqrt (‖D b‖ * ‖A b‖)) := by
  dsimp only
  let D := energyCoordinate J K hJ
  let A := massStokes J K hJ
  let B := projectedConvection J K raw
  let Cb := C ^ 2 + C * agmonCoefficient C + C * Real.sqrt C * gradientCoefficient C
  intro hprod1 hprod4 htri hLady
  have hAg : 0 ≤ agmonCoefficient C := by dsimp [agmonCoefficient]; positivity
  have hGr : 0 ≤ gradientCoefficient C := by dsimp [gradientCoefficient]; positivity
  have hAgC := mul_nonneg hC hAg
  have hGrC := mul_nonneg (mul_nonneg hC (Real.sqrt_nonneg C)) hGr
  have hs (a : massSpace J K) :
      L (D a) ≤ agmonCoefficient C * Real.sqrt (‖a‖ * ‖A a‖) ∧
      G (D a) ≤ gradientCoefficient C * Real.sqrt (‖D a‖ * ‖A a‖) := by
    have h := discrete_sobolev J K hJ F q L W G hh hC hq hreg hFmass1 hFenergyStable hFmass2
      hFenergy2 hFstable4 hInverse hInvSup hInvGrad hAgmon hGN hInterpMass hInterpEnergy hGradient (D a)
    have h₁ : J (D a) = (a : H) := energyCoordinate_coe J K hJ a
    have h₂ : discreteStokes J K hJ (D a) = A a := rfl
    simpa [agmonCoefficient, gradientCoefficient, h₁, h₂] using h
  constructor
  · intro a b
    rw [projectedConvection_test]
    calc
      _ ≤ C * (Q (D a) ^ 2 * ‖D b‖) := htri a b
      _ ≤ C * ((C * ‖a‖ * ‖D a‖) * ‖D b‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hLady a) (norm_nonneg _)) hC
      _ = C ^ 2 * ‖D b‖ * ‖a‖ * ‖D a‖ := by ring
      _ ≤ _ := by
        have hh : C ^ 2 ≤ Cb := by dsimp only [Cb]; linarith [sq_nonneg C]
        gcongr
  constructor
  · intro a b
    calc
      ‖B a b‖ ≤ C * L (D a) * ‖D b‖ := (projectedConvection_norm J K raw a b).trans (hprod1 a b)
      _ ≤ (C * (agmonCoefficient C * Real.sqrt (‖a‖ * ‖A a‖))) * ‖D b‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hs a).1 hC) (norm_nonneg _)
      _ = (C * agmonCoefficient C) * Real.sqrt (‖a‖ * ‖A a‖) * ‖D b‖ := by ring
      _ ≤ _ := by
        have hh : C * agmonCoefficient C ≤ Cb := by dsimp only [Cb]; linarith [sq_nonneg C]
        gcongr
  · intro a b
    have hQ : Q (D a) ≤ Real.sqrt C * Real.sqrt (‖a‖ * ‖D a‖) := by
      rw [← Real.sqrt_mul hC]
      apply (sqrt_of_sq_le (apply_nonneg Q _))
      simpa only [mul_assoc] using hLady a
    calc
      ‖B a b‖ ≤ C * Q (D a) * G (D b) := (projectedConvection_norm J K raw a b).trans (hprod4 a b)
      _ ≤ (C * (Real.sqrt C * Real.sqrt (‖a‖ * ‖D a‖))) *
        (gradientCoefficient C * Real.sqrt (‖D b‖ * ‖A b‖)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hQ hC) (hs b).2 (apply_nonneg G _) (by positivity)
      _ = (C * Real.sqrt C * gradientCoefficient C) *
        Real.sqrt (‖a‖ * ‖D a‖) * Real.sqrt (‖D b‖ * ‖A b‖) := by ring
      _ ≤ _ := by
        have hh : C * Real.sqrt C * gradientCoefficient C ≤ Cb := by dsimp only [Cb]; linarith [sq_nonneg C]
        gcongr


set_option maxHeartbeats 1500000 in
/-- The Galerkin trajectory through the mass projection of the initial
velocity exists on the whole time interval and satisfies the uniform
graph, time-derivative and force-variation estimates. The mesh family
supplies the Fortin and inverse inequalities with one common constant
`C`; the initial continuous velocity and Stokes load are bounded by
`L₀`. The norm of the energy coordinate includes the fixed viscosity.
The convection hypotheses are tested and norm bounds on the ambient
integral load, prior to projection onto the velocity space. The
Fortin stability and interpolation assumptions involving stronger
norms are scoped to the reconstructed and discrete velocities. -/
theorem finite_element_galerkin_uniform {T C L₀ : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C) (hL₀ : 0 ≤ L₀) :
    ∃ M ≥ 0, ∀ {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace V] [CompleteSpace H]
      (J : V →L[ℝ] H) (K : Submodule ℝ V) [FiniteDimensional ℝ K] (hJ : Function.Injective J)
      (F : V →ₗ[ℝ] K) (q : V → ℝ) (L W G Q : Seminorm ℝ V)
      (raw : massSpace J K →L[ℝ] massSpace J K →L[ℝ] H)
      (h : ℝ), 0 < h →
      (∀ f, 0 ≤ q (J.adjoint f)) → (∀ f, q (J.adjoint f) ≤ C * ‖f‖) →
      (∀ x, ‖J (x - F x)‖ ≤ C * h * ‖x‖) →
      (∀ x, ‖F x‖ ≤ C * ‖x‖) →
      (∀ f, ‖J (J.adjoint f - F (J.adjoint f))‖ ≤ C * h ^ 2 * q (J.adjoint f)) →
      (∀ f, ‖J.adjoint f - F (J.adjoint f)‖ ≤ C * h * q (J.adjoint f)) →
      (∀ f, W (F (J.adjoint f)) ≤ C * W (J.adjoint f)) →
      (∀ w : K, ‖w‖ ≤ (C / h) * ‖J w‖) →
      (∀ w : K, L w ≤ (C / h) * ‖J w‖) →
      (∀ w : K, G w ^ 2 ≤ (C / h) * ‖w‖ ^ 2) →
      (∀ f, L (J.adjoint f) ^ 2 ≤ C * ‖J (J.adjoint f)‖ * q (J.adjoint f)) →
      (∀ f, L (J.adjoint f - F (J.adjoint f)) ^ 3 ≤
        C * ‖J (J.adjoint f - F (J.adjoint f))‖ * W (J.adjoint f - F (J.adjoint f)) ^ 2) →
      (∀ f, W (J.adjoint f) ^ 4 ≤ C * ‖J (J.adjoint f)‖ * q (J.adjoint f) ^ 3) →
      (∀ f, W (J.adjoint f) ^ 2 ≤ C * ‖J.adjoint f‖ * q (J.adjoint f)) →
      (∀ x, G x ≤ W x) →
      let D := energyCoordinate J K hJ
      let A := massStokes J K hJ
      let B := projectedConvection J K raw
      (∀ a b, ⟪raw a b, (b : H)⟫ = 0) →
      (∀ a b, ‖raw a b‖ ≤ C * L (D a) * ‖D b‖) →
      (∀ a b, ‖raw a b‖ ≤ C * Q (D a) * G (D b)) →
      (∀ a b, |⟪raw a b, (a : H)⟫| ≤ C * (Q (D a) ^ 2 * ‖D b‖)) →
      (∀ a, Q (D a) ^ 2 ≤ C * ‖a‖ * ‖D a‖) →
      ∀ f₀, ‖f₀‖ ≤ L₀ → ‖J (J.adjoint f₀)‖ ≤ L₀ →
      ∃ U : ℝ → massSpace J K,
        U 0 = (massSpace J K).orthogonalProjection (J (J.adjoint f₀)) ∧
        (let w := fun t => galerkinField A B (U t)
         let f' := fun t => B (U t) (w t) + B (w t) (U t)
         (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt U (w t) (Set.Icc 0 T) t ∧
           ‖U t‖ ≤ M ∧ ‖D (U t)‖ ≤ M ∧ ‖A (U t)‖ ≤ M ∧ ‖w t‖ ≤ M ∧
           ‖B (U t) (U t)‖ ≤ M ∧ HasDerivWithinAt (fun x => B (U x) (U x)) (f' t) (Set.Icc 0 T) t) ∧
         (∫ t in (0 : ℝ)..T, ‖D (w t)‖ ^ 2) ≤ M ∧
         (∫ t in (0 : ℝ)..T, ‖f' t‖ ^ 2) ≤ M ∧
         (∫ t in (0 : ℝ)..T, ‖f' t‖) ≤ M) := by
  let Cb := C ^ 2 + C * agmonCoefficient C + C * Real.sqrt C * gradientCoefficient C
  let Cinit := 1 + C ^ 2 * ((C ^ 2 * C + C) * C)
  let K₀ := L₀ + Cinit * L₀
  have hCb : 0 ≤ Cb := by dsimp [Cb, agmonCoefficient, gradientCoefficient]; positivity
  have hCi : 0 ≤ Cinit := by dsimp [Cinit]; positivity
  have hK₀ : 0 ≤ K₀ := by dsimp [K₀]; positivity
  obtain ⟨M, hM, hγ⟩ := galerkin_uniform_regularity (ν := 1) (C := Cb) hT (by norm_num) hCb hK₀
  refine ⟨M, hM, ?_⟩
  intro V H _ _ _ _ _ _ J K _ hJ F q L W G Q raw h hh hq hreg hFmass1 hFenergyStable
    hFmass2 hFenergy2 hFstable4 hInverse hInvSup hInvGrad hAgmon hGN hInterpMass hInterpEnergy hGradient
  dsimp only
  intro hskew hprod1 hprod4 htri hLady f₀ hf₀ hu₀
  let A := massStokes J K hJ
  let D := energyCoordinate J K hJ
  let B := projectedConvection J K raw
  let u₀ := (massSpace J K).orthogonalProjection (J (J.adjoint f₀))
  have hA u : ⟪A u, u⟫ = 1 * ‖D u‖ ^ 2 := by
    simpa only [one_mul] using massStokes_inner_self J K hJ u
  have hb a b : ⟪B a b, b⟫ = 0 := (projectedConvection_test J K raw a b b).trans (hskew a b)
  obtain ⟨U, hU₀, hU⟩ := galerkin_trajectory_exists A B u₀ hT
    (fun u => by rw [hA]; positivity) hb
  have hdata := projectedConvection_bounds J K hJ F q L W G Q raw hh hC hq hreg hFmass1
    hFenergyStable hFmass2 hFenergy2 hFstable4 hInverse hInvSup hInvGrad hAgmon hGN
    hInterpMass hInterpEnergy hGradient hprod1 hprod4 htri hLady
  have hmass : ‖U 0‖ ≤ K₀ := by
    rw [hU₀]
    exact ((massSpace J K).norm_orthogonalProjection_apply_le _).trans
      (hu₀.trans (le_add_of_nonneg_right (mul_nonneg hCi hL₀)))
  have hinit : ‖A (U 0)‖ ≤ K₀ := by
    rw [hU₀]
    have heq : u₀ = massEquiv J K hJ (massProjection J K hJ (J (J.adjoint f₀))) := by
      change (massSpace J K).orthogonalProjection (J (J.adjoint f₀)) = massEquiv J K hJ
        ((massEquiv J K hJ).symm ((massSpace J K).orthogonalProjection (J (J.adjoint f₀))))
      rw [LinearEquiv.apply_symm_apply]
    rw [heq, show A = massStokes J K hJ from rfl, massStokes_massEquiv]
    have hfit := initial_discrete_graph_bound J K hJ F q hh hC hC hC hInverse hFenergy2 hreg f₀
    exact hfit.trans ((mul_le_mul_of_nonneg_left hf₀ hCi).trans (le_add_of_nonneg_left hL₀))
  have hregU := hγ A B D U hA hb hdata.1 hdata.2.1 hdata.2.2 hU hmass hinit
  exact ⟨U, hU₀, fun t ht => ⟨hU t ht, hregU.1 t ht⟩, hregU.2⟩

end LRISAV.FiniteElement
