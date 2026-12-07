import LRISAV.ContinuousLimit
import LRISAV.HarmonicMoment
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The polynomial datum and the LRIb boundary obstruction on the square.
The final divergence argument uses the Hilbert norm on the zero-trace energy space. -/

namespace LRISAV.Boundary

open Filter Set MeasureTheory
open scoped RealInnerProductSpace Topology Interval

/-- The horizontal factor of the appendix's streamfunction. -/
def polynomialX (x : ℝ) : ℝ := x ^ 2 * (1 - x) ^ 2

/-- The vertical factor of the appendix's streamfunction. -/
def polynomialY (y : ℝ) : ℝ := y ^ 3 * (1 - y) ^ 3

private def dX (x : ℝ) : ℝ := 2 * x * (1 - x) * (1 - 2 * x)

private def dY (y : ℝ) : ℝ := 3 * y ^ 2 * (1 - y) ^ 2 * (1 - 2 * y)

private theorem hasDerivAt_X (x : ℝ) : HasDerivAt polynomialX (dX x) x := by
  have hx := hasDerivAt_id x
  have h := (hx.pow 2).mul (((hasDerivAt_const x (1 : ℝ)).sub hx).pow 2)
  convert h using 1
  simp [dX]
  ring

private theorem hasDerivAt_Y (y : ℝ) : HasDerivAt polynomialY (dY y) y := by
  have hy := hasDerivAt_id y
  have h := (hy.pow 3).mul (((hasDerivAt_const y (1 : ℝ)).sub hy).pow 3)
  convert h using 1
  simp [dY]
  ring

/-- The polynomial streamfunction on the square. -/
def streamfunction (x y : ℝ) : ℝ := polynomialX x * polynomialY y

/-- The initial velocity obtained by rotating the gradient of the streamfunction. -/
def initialVelocity (x y : ℝ) : ℝ × ℝ :=
  (polynomialX x * dY y, -dX x * polynomialY y)

/-- The polynomial initial velocity is the rotated gradient written using partial derivatives. -/
theorem initialVelocity_eq (x y : ℝ) :
    initialVelocity x y =
      (deriv (streamfunction x) y, -deriv (fun t => streamfunction t y) x) := by
  unfold initialVelocity streamfunction
  rw [(HasDerivAt.const_mul (polynomialX x) (hasDerivAt_Y y)).deriv,
    ((hasDerivAt_X x).mul_const (polynomialY y)).deriv]
  congr 1
  ring

/-- Both velocity components vanish on all four sides, including their corners. -/
theorem initialVelocity_zero_trace (x y : ℝ)
    (h : (x = 0 ∨ x = 1) ∨ (y = 0 ∨ y = 1)) : initialVelocity x y = 0 := by
  rcases h with (h | h) | (h | h) <;>
    norm_num [h, initialVelocity, polynomialX, polynomialY, dX, dY]

/-- The initial velocity has zero divergence. -/
theorem initialVelocity_divergence (x y : ℝ) :
    deriv (fun t => (initialVelocity t y).1) x +
      deriv (fun t => (initialVelocity x t).2) y = 0 := by
  change deriv (fun t => polynomialX t * dY y) x +
    deriv (fun t => (-dX x) * polynomialY t) y = 0
  rw [((hasDerivAt_X x).mul_const (dY y)).deriv,
    (HasDerivAt.const_mul (-dX x) (hasDerivAt_Y y)).deriv]
  ring

/-- The pointwise polynomial velocity is smooth on the plane. -/
theorem initialVelocity_smooth :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ => initialVelocity p.1 p.2) := by
  unfold initialVelocity polynomialX polynomialY dX dY
  fun_prop

private def weight (m n : ℕ) (x : ℝ) : ℝ := x ^ m * (1 - x) ^ n

private noncomputable def betaValue : ℕ → ℕ → ℝ
  | 0, n => 1 / (n + 1)
  | m + 1, n => ((m + 1 : ℝ) / (n + 1)) * betaValue m (n + 1)

private theorem continuous_weight (m n : ℕ) : Continuous (weight m n) := by
  unfold weight
  fun_prop

private theorem integral_weight (m n : ℕ) :
    (∫ x in (0 : ℝ)..1, weight m n x) = betaValue m n := by
  induction m generalizing n with
  | zero =>
    have hd (x : ℝ) :
        HasDerivAt (fun x : ℝ => -((1 - x) ^ (n + 1)) / (n + 1 : ℝ))
          (weight 0 n x) x := by
      have h := ((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).pow (n + 1)).neg)
        |>.div_const (n + 1 : ℝ)
      convert h using 1
      simp [weight]
      have hn : (n + 1 : ℝ) ≠ 0 := by positivity
      field_simp [hn]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      ((continuous_weight 0 n).intervalIntegrable 0 1)]
    simp [betaValue, one_div, neg_div]
  | succ m ih =>
    have hd (x : ℝ) :
        HasDerivAt (weight (m + 1) (n + 1))
          ((m + 1 : ℝ) * weight m (n + 1) x - (n + 1 : ℝ) * weight (m + 1) n x) x := by
      have hx := hasDerivAt_id x
      have h := (hx.pow (m + 1)).mul
        (((hasDerivAt_const x (1 : ℝ)).sub hx).pow (n + 1))
      convert h using 1
      simp [weight]
      ring
    have hI (i j : ℕ) := (continuous_weight i j).intervalIntegrable (μ := volume) 0 1
    have hD := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (((hI m (n + 1)).const_mul (m + 1 : ℝ)).sub
        ((hI (m + 1) n).const_mul (n + 1 : ℝ)))
    rw [intervalIntegral.integral_sub ((hI m (n + 1)).const_mul (m + 1 : ℝ))
      ((hI (m + 1) n).const_mul (n + 1 : ℝ)), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, ih n.succ] at hD
    simp [weight] at hD
    change (m + 1 : ℝ) * betaValue m (n + 1) -
      (n + 1 : ℝ) * (∫ x in (0 : ℝ)..1, weight (m + 1) n x) = 0 at hD
    have hn : (n + 1 : ℝ) ≠ 0 := by positivity
    rw [betaValue]
    calc
      _ = ((n + 1 : ℝ) * (∫ x in (0 : ℝ)..1, weight (m + 1) n x)) / (n + 1) := by
        field_simp [hn]
      _ = ((m + 1 : ℝ) / (n + 1)) * betaValue m (n + 1) := by
        rw [← sub_eq_zero.mp hD]
        ring

private theorem integral_weight_quadratic (m n : ℕ) :
    (∫ x in (0 : ℝ)..1, weight m n x * (1 - 2 * x) ^ 2) =
      betaValue m n - 4 * betaValue (m + 1) n + 4 * betaValue (m + 2) n := by
  have hI (i j : ℕ) := (continuous_weight i j).intervalIntegrable (μ := volume) 0 1
  have hpoly (x : ℝ) : weight m n x * (1 - 2 * x) ^ 2 =
      weight m n x - 4 * weight (m + 1) n x + 4 * weight (m + 2) n x := by
    simp [weight, pow_succ]
    ring
  simp_rw [hpoly]
  rw [intervalIntegral.integral_add ((hI m n).sub ((hI (m + 1) n).const_mul 4))
    ((hI (m + 2) n).const_mul 4),
    intervalIntegral.integral_sub (hI m n) ((hI (m + 1) n).const_mul 4),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_weight, integral_weight, integral_weight]

/-- The four univariate squared integrals used to compute the two component energies. -/
theorem initial_factor_integrals :
    (∫ x in (0 : ℝ)..1, polynomialX x ^ 2) = 1 / 630 ∧
    (∫ x in (0 : ℝ)..1, deriv polynomialX x ^ 2) = 2 / 105 ∧
    (∫ y in (0 : ℝ)..1, polynomialY y ^ 2) = 1 / 12012 ∧
    (∫ y in (0 : ℝ)..1, deriv polynomialY y ^ 2) = 1 / 770 := by
  have hX (x : ℝ) : polynomialX x ^ 2 = weight 4 4 x := by
    unfold polynomialX weight
    ring
  have hY (x : ℝ) : polynomialY x ^ 2 = weight 6 6 x := by
    unfold polynomialY weight
    ring
  have hDX (x : ℝ) : deriv polynomialX x ^ 2 = 4 * (weight 2 2 x * (1 - 2 * x) ^ 2) := by
    rw [(hasDerivAt_X x).deriv, dX, weight]
    ring
  have hDY (x : ℝ) : deriv polynomialY x ^ 2 = 9 * (weight 4 4 x * (1 - 2 * x) ^ 2) := by
    rw [(hasDerivAt_Y x).deriv, dY, weight]
    ring
  simp_rw [hX, hY, hDX, hDY, intervalIntegral.integral_const_mul, integral_weight,
    integral_weight_quadratic]
  norm_num [betaValue]

/-- The two exact squared component energies, as iterated integrals on the unit square. -/
theorem initial_component_energies :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, (initialVelocity x y).1 ^ 2) = 1 / 485100 ∧
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, (initialVelocity x y).2 ^ 2) = 1 / 630630 := by
  obtain ⟨hx, hdx, hy, hdy⟩ := initial_factor_integrals
  simp_rw [(hasDerivAt_X _).deriv] at hdx
  simp_rw [(hasDerivAt_Y _).deriv] at hdy
  simp only [initialVelocity, mul_pow, neg_sq]
  simp_rw [intervalIntegral.integral_const_mul, hy, hdy, intervalIntegral.integral_mul_const,
    hx, hdx]
  norm_num

/-- The exact positive harmonic moment of the appendix's initial polynomial velocity. -/
theorem initial_harmonic_moment :
    2 * ((∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, (initialVelocity x y).1 ^ 2) -
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, (initialVelocity x y).2 ^ 2)) =
      1 / 1051050 := by
  rw [initial_component_energies.1, initial_component_energies.2]
  norm_num

/-- Area measure on the unit square. Its boundary has area zero. -/
noncomputable def squareMeasure : Measure (ℝ × ℝ) :=
  volume.restrict (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)

/-- Scalar L² of the unit square with ordinary area measure. -/
noncomputable abbrev SquareL2 := Lp ℝ 2 squareMeasure

/-- Real Hilbert space of two-component L² velocity fields on the square. -/
noncomputable abbrev SquareVelocityL2 := PiLp 2 (fun _ : Fin 2 => SquareL2)

private theorem memLp_on_square {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    MemLp f 2 squareMeasure :=
  (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
    ((hf.pow 2).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))

/-- The squared Hilbert norm of an L² class equals its squared integral on
the unit square. -/
theorem squareL2_norm_sq_integral (f : SquareL2) :
    ‖f‖ ^ 2 = ∫ p in Icc ((0, 0) : ℝ × ℝ) (1, 1), f p ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  rw [Icc_prod_eq]
  rfl

private theorem squareIntegral_eq_iterated {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    (∫ p in Icc ((0, 0) : ℝ × ℝ) (1, 1), f p) =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, f (x, y) := by
  rw [Icc_prod_eq, Measure.volume_eq_prod, setIntegral_prod _
    (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))]
  simp_rw [intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume))]

private theorem squareL2_norm_sq {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    ‖(memLp_on_square hf).toLp f‖ ^ 2 = ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, f (x, y) ^ 2 := by
  rw [squareL2_norm_sq_integral, ← squareIntegral_eq_iterated (hf.pow 2), Icc_prod_eq]
  apply integral_congr_ae
  filter_upwards [(memLp_on_square hf).coeFn_toLp] with p hp
  rw [hp]

/-- The initial polynomial velocity represented by its two L² classes. -/
noncomputable def initialVelocityL2 : SquareVelocityL2 :=
  WithLp.toLp 2 ![
    (memLp_on_square initialVelocity_smooth.continuous.fst).toLp
      (fun p => (initialVelocity p.1 p.2).1),
    (memLp_on_square initialVelocity_smooth.continuous.snd).toLp
      (fun p => (initialVelocity p.1 p.2).2)]

/-- The component-energy difference in the L² Hilbert space has the exact rational value. -/
theorem initial_L2_moment :
    2 * (‖initialVelocityL2 0‖ ^ 2 - ‖initialVelocityL2 1‖ ^ 2) = 1 / 1051050 := by
  simp only [initialVelocityL2, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [squareL2_norm_sq initialVelocity_smooth.continuous.fst,
    squareL2_norm_sq initialVelocity_smooth.continuous.snd]
  exact initial_harmonic_moment

private def harmonicGradientX (p : ℝ × ℝ) : ℝ := 2 * p.1

private def harmonicGradientY (p : ℝ × ℝ) : ℝ := -2 * p.2

private theorem continuous_harmonicGradientX : Continuous harmonicGradientX := by
  unfold harmonicGradientX
  fun_prop

private theorem continuous_harmonicGradientY : Continuous harmonicGradientY := by
  unfold harmonicGradientY
  fun_prop

private noncomputable def harmonicGradientL2 : SquareVelocityL2 :=
  WithLp.toLp 2 ![(memLp_on_square continuous_harmonicGradientX).toLp harmonicGradientX,
    (memLp_on_square continuous_harmonicGradientY).toLp harmonicGradientY]

/-- The negative mass pairing with ∇(x²−y²), as a linear functional
on the concrete ambient L² velocity space. -/
noncomputable def squareHarmonicTest : SquareVelocityL2 →ₗ[ℝ] ℝ :=
  -(innerSL ℝ harmonicGradientL2).toLinearMap

/-- The two component integrals for the harmonic test, using the L² representatives. -/
theorem squareHarmonicTest_apply (f : SquareVelocityL2) :
    squareHarmonicTest f =
      -(∫ p in Icc ((0, 0) : ℝ × ℝ) (1, 1), f 0 p * (2 * p.1)) -
      ∫ p in Icc ((0, 0) : ℝ × ℝ) (1, 1), f 1 p * (-2 * p.2) := by
  change -⟪harmonicGradientL2, f⟫ = _
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [harmonicGradientL2, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    MeasureTheory.L2.inner_def, Icc_prod_eq]
  have hx : (∫ p, ⟪(memLp_on_square continuous_harmonicGradientX).toLp harmonicGradientX p,
      f 0 p⟫ ∂squareMeasure) = ∫ p, f 0 p * (2 * p.1) ∂squareMeasure := by
    apply integral_congr_ae
    filter_upwards [(memLp_on_square continuous_harmonicGradientX).coeFn_toLp] with p hp
    rw [hp]
    rfl
  have hy : (∫ p, ⟪(memLp_on_square continuous_harmonicGradientY).toLp harmonicGradientY p,
      f 1 p⟫ ∂squareMeasure) = ∫ p, f 1 p * (-2 * p.2) ∂squareMeasure := by
    apply integral_congr_ae
    filter_upwards [(memLp_on_square continuous_harmonicGradientY).coeFn_toLp] with p hp
    rw [hp]
    rfl
  rw [hx, hy]
  change -((∫ p, f 0 p * (2 * p.1) ∂squareMeasure) +
      ∫ p, f 1 p * (-2 * p.2) ∂squareMeasure) =
    -(∫ p, f 0 p * (2 * p.1) ∂squareMeasure) - ∫ p, f 1 p * (-2 * p.2) ∂squareMeasure
  ring

/-- The weak integration-by-parts square carries the same measure as the L² model. -/
theorem squareMeasure_eq_restrict :
    squareMeasure = volume.restrict HarmonicMoment.square := by
  rw [squareMeasure, Icc_prod_Icc, HarmonicMoment.square]

/-- Applying the L² harmonic test to a field agrees with the weak square pairing. -/
theorem squareHarmonicTest_eq_gradientMoment (f : SquareVelocityL2) :
    squareHarmonicTest f = HarmonicMoment.gradientMoment (fun p => f 0 p) (fun p => f 1 p) :=
  squareHarmonicTest_apply f

/-- The harmonic test vanishes on a curl-free L² field with zero-trace Green
identities for both its components. This applies to the pressure correction
if both the raw and projected forces have zero trace. -/
theorem squareHarmonicTest_curl_free (f : SquareVelocityL2)
    {fx fy gx gy : ℝ × ℝ → ℝ}
    (hf : HarmonicMoment.ZeroTraceGradient (fun p => f 0 p) fx fy)
    (hg : HarmonicMoment.ZeroTraceGradient (fun p => f 1 p) gx gy)
    (hcurl : fy =ᵐ[squareMeasure] gx) : squareHarmonicTest f = 0 := by
  rw [squareMeasure_eq_restrict] at hcurl
  rw [squareHarmonicTest_eq_gradientMoment]
  exact HarmonicMoment.curl_free_gradient_moment_zero hf hg hcurl

/-- The L² harmonic test of the weak divergence of the velocity stress is the
component-energy difference. The stress components satisfy the zero-trace Green
identities and the two displayed weak divergence formulas identify the force. -/
theorem squareHarmonicTest_stress (w raw : SquareVelocityL2)
    {xx xy yx yy zx zy : ℝ × ℝ → ℝ}
    (huu : HarmonicMoment.ZeroTraceGradient (fun p => w 0 p ^ 2) xx xy)
    (huv : HarmonicMoment.ZeroTraceGradient (fun p => w 0 p * w 1 p) yx yy)
    (hvv : HarmonicMoment.ZeroTraceGradient (fun p => w 1 p ^ 2) zx zy)
    (hf : (fun p => raw 0 p) =ᵐ[squareMeasure] (fun p => xx p + yy p))
    (hg : (fun p => raw 1 p) =ᵐ[squareMeasure] (fun p => yx p + zy p)) :
    squareHarmonicTest raw = 2 * (‖w 0‖ ^ 2 - ‖w 1‖ ^ 2) := by
  rw [squareHarmonicTest_eq_gradientMoment, squareL2_norm_sq_integral, squareL2_norm_sq_integral]
  exact HarmonicMoment.stress_gradient_moment huu huv hvv
    (by rw [← squareMeasure_eq_restrict]; exact hf) (by rw [← squareMeasure_eq_restrict]; exact hg)

/-- Direct application of the weak harmonic pairing to the smooth polynomial
initial convection on the square. Its nonzero moment is the rational in Appendix A. -/
theorem initial_convection_moment :
    let u := fun p : ℝ × ℝ => (initialVelocity p.1 p.2).1
    let v := fun p : ℝ × ℝ => (initialVelocity p.1 p.2).2
    HarmonicMoment.gradientMoment
      (fun p => u p * HarmonicMoment.partialX u p + v p * HarmonicMoment.partialY u p)
      (fun p => u p * HarmonicMoment.partialX v p + v p * HarmonicMoment.partialY v p) =
      1 / 1051050 := by
  dsimp only
  let u := fun p : ℝ × ℝ => (initialVelocity p.1 p.2).1
  let v := fun p : ℝ × ℝ => (initialVelocity p.1 p.2).2
  have hu : ContDiff ℝ 1 u := initialVelocity_smooth.fst.of_le (by simp)
  have hv : ContDiff ℝ 1 v := initialVelocity_smooth.snd.of_le (by simp)
  have hut : HarmonicMoment.VanishesOnSides u := by
    refine ⟨fun y _ => ?_, fun y _ => ?_, fun x _ => ?_, fun x _ => ?_⟩
    · exact congrArg Prod.fst (initialVelocity_zero_trace 0 y (Or.inl (Or.inl rfl)))
    · exact congrArg Prod.fst (initialVelocity_zero_trace 1 y (Or.inl (Or.inr rfl)))
    · exact congrArg Prod.fst (initialVelocity_zero_trace x 0 (Or.inr (Or.inl rfl)))
    · exact congrArg Prod.fst (initialVelocity_zero_trace x 1 (Or.inr (Or.inr rfl)))
  have hvt : HarmonicMoment.VanishesOnSides v := by
    refine ⟨fun y _ => ?_, fun y _ => ?_, fun x _ => ?_, fun x _ => ?_⟩
    · exact congrArg Prod.snd (initialVelocity_zero_trace 0 y (Or.inl (Or.inl rfl)))
    · exact congrArg Prod.snd (initialVelocity_zero_trace 1 y (Or.inl (Or.inr rfl)))
    · exact congrArg Prod.snd (initialVelocity_zero_trace x 0 (Or.inr (Or.inl rfl)))
    · exact congrArg Prod.snd (initialVelocity_zero_trace x 1 (Or.inr (Or.inr rfl)))
  have hdiv : ∀ᵐ p ∂volume.restrict HarmonicMoment.square,
      HarmonicMoment.partialX u p + HarmonicMoment.partialY v p = 0 := by
    refine Eventually.of_forall (fun p => ?_)
    have hx := ((hu.differentiable le_rfl p).hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
    have hy := ((hv.differentiable le_rfl p).hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv
    change deriv (fun t => (initialVelocity t p.2).1) p.1 = HarmonicMoment.partialX u p at hx
    change deriv (fun t => (initialVelocity p.1 t).2) p.2 = HarmonicMoment.partialY v p at hy
    rw [← hx, ← hy, initialVelocity_divergence]
  have h := HarmonicMoment.smooth_convection_gradient_moment hu hv hut hvt hdiv
  simp only [HarmonicMoment.square, squareIntegral_eq_iterated (hu.continuous.pow 2),
    squareIntegral_eq_iterated (hv.continuous.pow 2)] at h
  exact h.trans initial_harmonic_moment

/-- The harmonic test polynomial used in the pressure-moment argument. -/
def harmonicPolynomial (x y : ℝ) : ℝ := x ^ 2 - y ^ 2

private theorem harmonic_dx (x y : ℝ) :
    deriv (fun t => harmonicPolynomial t y) x = 2 * x := by
  have h := ((hasDerivAt_id x).pow 2).sub (hasDerivAt_const x (y ^ 2))
  convert h.deriv using 1
  simp

private theorem harmonic_dy (x y : ℝ) :
    deriv (harmonicPolynomial x) y = -2 * y := by
  have h := (hasDerivAt_const y (x ^ 2)).sub ((hasDerivAt_id y).pow 2)
  convert h.deriv using 1
  simp

/-- The two diagonal second derivatives are 2 and −2 and the mixed derivative vanishes.
In particular, the Hessian contraction with a velocity gives twice the difference of
squared components. -/
theorem harmonic_hessian_contraction (x y a b : ℝ) :
    a ^ 2 * deriv (fun t => deriv (fun z => harmonicPolynomial z y) t) x
      + 2 * a * b * deriv (fun t => deriv (harmonicPolynomial t) y) x
      + b ^ 2 * deriv (fun t => deriv (harmonicPolynomial x) t) y =
      2 * (a ^ 2 - b ^ 2) := by
  simp_rw [harmonic_dx, harmonic_dy]
  rw [show deriv (fun t : ℝ => 2 * t) x = 2 by
    simpa using (HasDerivAt.const_mul 2 (hasDerivAt_id x)).deriv,
    deriv_const x,
    show deriv (fun t : ℝ => -2 * t) y = -2 by
      simpa using (HasDerivAt.const_mul (-2) (hasDerivAt_id y)).deriv]
  ring

section Obstruction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A nonzero harmonic moment of the raw force rules out zero trace of its projection.
The harmonic test vanishes on the projected force by the weak solenoidal constraint.
Integration by parts for the curl-free pressure correction gives its zero moment whenever
the correction has zero trace. The raw convection force belongs to the zero-trace space. -/
theorem projected_force_not_in_trace_space (V : Submodule ℝ H)
    (harmonicTest : H →ₗ[ℝ] ℝ) {raw projected : H}
    (hraw : raw ∈ V) (hprojection : harmonicTest projected = 0)
    (hpressure : raw - projected ∈ V → harmonicTest (raw - projected) = 0)
    (hmoment : harmonicTest raw ≠ 0) : projected ∉ V := by
  intro h
  have hzero := hpressure (V.sub_mem hraw h)
  rw [map_sub, hprojection, sub_zero] at hzero
  exact hmoment hzero

/-- Orthogonality to the filtered velocity makes the LRIb scalar positive.
For a positive step factor, the raw LRIb velocity inherits the force's trace obstruction. -/
theorem lrib_first_node_not_in_trace_space (V : Submodule ℝ H) {w f v : H}
    {δ α S : ℝ} (hd : 0 ≤ δ) (hα : 0 < α) (hw : w ∈ V) (hf : f ∉ V)
    (hskew : ⟪f, w⟫ = 0) (hstep : IsStep w f δ α 1 v S) : v ∉ V := by
  have hS := ((step_iff_elimination w f v hd).mp hstep).2
  rw [scalar, hskew, mul_zero, add_zero] at hS
  have hpos : 0 < S := hS ▸ div_pos zero_lt_one
    (zero_lt_one.trans_le (one_le_denominator f hd))
  have hneq : α * S ≠ 0 := (mul_pos hα hpos).ne'
  intro hv
  have hdiff := V.sub_mem hw hv
  rw [(hstep.1 : v = velocity w f α S), velocity, sub_sub_cancel] at hdiff
  apply hf
  simpa only [smul_smul, inv_mul_cancel₀ hneq, one_smul] using V.smul_mem ((α * S)⁻¹) hdiff

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Twice the difference of the two squared component norms of a velocity. -/
def componentMoment (first second : H →L[ℝ] G) (v : H) : ℝ :=
  2 * (‖first v‖ ^ 2 - ‖second v‖ ^ 2)

/-- The component-energy difference is positive for all sufficiently short positive
steps if the filtered stage tends strongly to the positive-moment initial datum. -/
theorem component_moment_pos_for_small_steps (first second : H →L[ℝ] G)
    {w : ℝ → H} {u₀ : H} (hw : Tendsto w (𝓝[>] (0 : ℝ)) (𝓝 u₀))
    (hu : 0 < componentMoment first second u₀) :
    ∃ ε > 0, ∀ τ ∈ Ioo (0 : ℝ) ε, 0 < componentMoment first second (w τ) := by
  have hcont : Continuous (componentMoment first second) := by
    unfold componentMoment
    fun_prop
  have hpos := ((hcont.tendsto u₀).comp hw).eventually (Ioi_mem_nhds hu)
  exact mem_nhdsGT_iff_exists_Ioo_subset.mp hpos

/-- For each fixed step, strong convergence of the filtered stage and force gives strong
convergence of the raw SAV velocity. The scalar denominator stays bounded below by one. -/
theorem tendsto_sav_velocity {ι : Type*} {l : Filter ι} {w f : ι → H} {W F : H}
    {δ α S₀ : ℝ} (hd : 0 ≤ δ) (hw : Tendsto w l (𝓝 W)) (hf : Tendsto f l (𝓝 F)) :
    Tendsto (fun i => velocity (w i) (f i) α (scalar (w i) (f i) δ α S₀)) l
      (𝓝 (velocity W F α (scalar W F δ α S₀))) := by
  have hden : Tendsto (fun i => denominator (f i) δ α) l (𝓝 (denominator F δ α)) := by
    exact tendsto_const_nhds.add (tendsto_const_nhds.mul (hf.norm.pow 2))
  have hnum : Tendsto (fun i => S₀ + α * ⟪f i, w i⟫) l (𝓝 (S₀ + α * ⟪F, W⟫)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul (hf.inner hw))
  have hs := hnum.div hden (zero_lt_one.trans_le (one_le_denominator F hd)).ne'
  exact hw.sub ((tendsto_const_nhds.mul hs).smul hf)

end Obstruction

/-- The first LRIb node on the square has nonzero trace for all small positive steps.
The input hypotheses describe strong continuity of the Stokes stage, the weak harmonic
identities for convection and pressure, and the skew LRIb update. -/
theorem polynomial_lrib_trace_obstruction
    (zeroTrace : Submodule ℝ SquareVelocityL2)
    {w raw f v : ℝ → SquareVelocityL2} {S : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hcontinuity : Tendsto w (𝓝[>] (0 : ℝ)) (𝓝 initialVelocityL2))
    (hw : ∀ τ > 0, w τ ∈ zeroTrace) (hraw : ∀ τ > 0, raw τ ∈ zeroTrace)
    (hprojection : ∀ τ > 0, squareHarmonicTest (f τ) = 0)
    (hpressure : ∀ τ > 0, raw τ - f τ ∈ zeroTrace →
      ∃ fx fy gx gy,
        HarmonicMoment.ZeroTraceGradient (fun p => (raw τ - f τ) 0 p) fx fy ∧
        HarmonicMoment.ZeroTraceGradient (fun p => (raw τ - f τ) 1 p) gx gy ∧
        fy =ᵐ[squareMeasure] gx)
    (hconvection : ∀ τ > 0, ∃ xx xy yx yy zx zy,
      HarmonicMoment.ZeroTraceGradient (fun p => w τ 0 p ^ 2) xx xy ∧
      HarmonicMoment.ZeroTraceGradient (fun p => w τ 0 p * w τ 1 p) yx yy ∧
      HarmonicMoment.ZeroTraceGradient (fun p => w τ 1 p ^ 2) zx zy ∧
      (fun p => raw τ 0 p) =ᵐ[squareMeasure] (fun p => xx p + yy p) ∧
      (fun p => raw τ 1 p) =ᵐ[squareMeasure] (fun p => yx p + zy p))
    (hskew : ∀ τ > 0, ⟪f τ, w τ⟫ = 0)
    (hstep : ∀ τ > 0, IsStep (w τ) (f τ) (τ / T) (τ / Real.exp (-τ / T)) 1 (v τ) (S τ)) :
    ∃ ε > 0, ∀ τ ∈ Ioo (0 : ℝ) ε, v τ ∉ zeroTrace := by
  let first : SquareVelocityL2 →L[ℝ] SquareL2 := PiLp.proj 2 _ 0
  let second : SquareVelocityL2 →L[ℝ] SquareL2 := PiLp.proj 2 _ 1
  have hmoment : 0 < componentMoment first second initialVelocityL2 := by
    change 0 < 2 * (‖initialVelocityL2 0‖ ^ 2 - ‖initialVelocityL2 1‖ ^ 2)
    rw [initial_L2_moment]
    norm_num
  obtain ⟨ε, hε, hpos⟩ := component_moment_pos_for_small_steps first second hcontinuity hmoment
  refine ⟨ε, hε, fun τ hτ => ?_⟩
  have hm := hpos τ hτ
  change 0 < 2 * (‖w τ 0‖ ^ 2 - ‖w τ 1‖ ^ 2) at hm
  obtain ⟨_, _, _, _, _, _, huu, huv, hvv, hrx, hry⟩ := hconvection τ hτ.1
  have hmoment_eq := squareHarmonicTest_stress (w τ) (raw τ) huu huv hvv hrx hry
  have hnonzero : squareHarmonicTest (raw τ) ≠ 0 := (hmoment_eq ▸ hm).ne'
  have hzero (hp : raw τ - f τ ∈ zeroTrace) : squareHarmonicTest (raw τ - f τ) = 0 := by
    obtain ⟨_, _, _, _, hx, hy, hcurl⟩ := hpressure τ hτ.1 hp
    exact squareHarmonicTest_curl_free (raw τ - f τ) hx hy hcurl
  have hf := projected_force_not_in_trace_space zeroTrace squareHarmonicTest
    (hraw τ hτ.1) (hprojection τ hτ.1) hzero hnonzero
  exact lrib_first_node_not_in_trace_space zeroTrace (div_nonneg hτ.1.le hT.le)
    (div_pos hτ.1 (Real.exp_pos _)) (hw τ hτ.1) hf (hskew τ hτ.1) (hstep τ hτ.1)

section Divergence

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

private noncomputable def weakRepresentation {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : E) : WeakDual ℝ E :=
  StrongDual.toWeakDual (InnerProductSpace.toDualMap ℝ E v)

private theorem weakRepresentation_continuous : Continuous (weakRepresentation (E := H)) :=
  WeakDual.continuous_of_continuous_eval (fun _ => continuous_inner.comp
    (continuous_id.prodMk continuous_const))

private theorem weakRepresentation_injective : Function.Injective (weakRepresentation (E := H)) :=
  StrongDual.toWeakDual.injective.comp (InnerProductSpace.toDualMap ℝ H).injective

/-- The image of an energy-space closed ball under a continuous linear embedding
is closed in the ambient norm. This uses Riesz representation and Banach–Alaoglu.
Injectivity of the linear map is unnecessary. -/
theorem isClosed_energy_ball_image (inclusion : V →L[ℝ] H) (R : ℝ) :
    IsClosed (inclusion '' Metric.closedBall (0 : V) R) := by
  let recover (z : WeakDual ℝ V) := (InnerProductSpace.toDual ℝ V).symm (WeakDual.toStrongDual z)
  let transfer (z : WeakDual ℝ V) : WeakDual ℝ H := weakRepresentation (inclusion (recover z))
  have htransfer : Continuous transfer := by
    apply WeakDual.continuous_of_continuous_eval
    intro y
    let test : StrongDual ℝ V := (InnerProductSpace.toDualMap ℝ H y).comp
      inclusion
    convert WeakDual.eval_continuous ((InnerProductSpace.toDual ℝ V).symm test) using 1
    ext z
    change ⟪inclusion (recover z), y⟫ = z ((InnerProductSpace.toDual ℝ V).symm test)
    rw [real_inner_comm, ← show test (recover z) = ⟪y, inclusion (recover z)⟫ from rfl,
      ← InnerProductSpace.toDual_symm_apply, real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  have hclosed := ((WeakDual.isCompact_closedBall ℝ (0 : StrongDual ℝ V) R).image htransfer).isClosed
    |>.preimage (weakRepresentation_continuous (H := H))
  suffices (weakRepresentation (E := H)) ⁻¹'
      (transfer '' (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ V) R)) =
      inclusion '' Metric.closedBall (0 : V) R by
    rwa [this] at hclosed
  ext x
  constructor
  · rintro ⟨z, hz, heq⟩
    refine ⟨recover z, ?_, weakRepresentation_injective heq⟩
    change WeakDual.toStrongDual z ∈ Metric.closedBall (0 : StrongDual ℝ V) R at hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz ⊢
    simpa [recover] using hz
  · rintro ⟨v, hv, rfl⟩
    refine ⟨StrongDual.toWeakDual (InnerProductSpace.toDual ℝ V v), ?_, ?_⟩
    · change (InnerProductSpace.toDual ℝ V v) ∈ Metric.closedBall (0 : StrongDual ℝ V) R
      rw [Metric.mem_closedBall, dist_zero_right] at hv ⊢
      simpa using hv
    · simp [transfer, recover]

/-- An ambient norm limit outside the energy space forces the energy norms to
diverge. In the Dirichlet setting the energy norm is the gradient norm on the
complete divergence-free subspace of H¹₀, by Poincaré's inequality. -/
theorem energy_norm_tendsto_atTop_of_limit_not_mem {ι : Type*} {l : Filter ι}
    (inclusion : V →L[ℝ] H) {v : ι → V} {vlim : H}
    (hv : Tendsto (fun i => inclusion (v i)) l (𝓝 vlim))
    (hout : vlim ∉ range inclusion) : Tendsto (fun i => ‖v i‖) l atTop := by
  refine tendsto_atTop.mpr fun R => ?_
  have hclosed := isClosed_energy_ball_image inclusion R
  have hno : vlim ∈ (inclusion '' Metric.closedBall 0 R)ᶜ := by
    exact fun h => hout (image_subset_range _ _ h)
  filter_upwards [hv.eventually (hclosed.isOpen_compl.mem_nhds hno)] with i hi
  exact (lt_of_not_ge fun h => hi ⟨v i, by simpa [Metric.mem_closedBall] using h, rfl⟩).le

/-- Subtracting the fixed conforming reference does not move an outside limit into
the energy space. The resulting gradient error still diverges. -/
theorem fixed_step_error_diverges {ι : Type*} {l : Filter ι}
    (inclusion : V →L[ℝ] H) {v : ι → V} {vlim : H} (reference : V)
    (hv : Tendsto (fun i => inclusion (v i)) l (𝓝 vlim))
    (hout : vlim ∉ range inclusion) : Tendsto (fun i => ‖v i - reference‖) l atTop := by
  apply energy_norm_tendsto_atTop_of_limit_not_mem inclusion
    (vlim := vlim - inclusion reference)
  · simpa only [map_sub] using hv.sub (tendsto_const_nhds (x := inclusion reference))
  · rintro ⟨z, hz⟩
    exact hout ⟨z + reference, by rw [map_add, hz, sub_add_cancel]⟩

/-- Fixed-step convergence and divergence for conforming SAV nodes. The spatial
limits of the filtered velocity and the force enter as hypotheses. The exact solution at
the comparison time lies in the complete energy space and the limiting raw SAV node lies
outside its image. -/
theorem fixed_step_sav_limit_and_error {ι : Type*} {l : Filter ι}
    (inclusion : V →L[ℝ] H) {w f : ι → H} {W F : H} {v : ι → V} {S : ι → ℝ}
    {δ α S₀ : ℝ} (hd : 0 ≤ δ) (hw : Tendsto w l (𝓝 W)) (hf : Tendsto f l (𝓝 F))
    (hstep : ∀ i, IsStep (w i) (f i) δ α S₀ (inclusion (v i)) (S i)) (reference : V)
    (hout : velocity W F α (scalar W F δ α S₀) ∉ range inclusion) :
    Tendsto (fun i => inclusion (v i)) l (𝓝 (velocity W F α (scalar W F δ α S₀))) ∧
      Tendsto (fun i => ‖v i - reference‖) l atTop := by
  have hraw := (tendsto_sav_velocity hd hw hf).congr (fun i => by
    obtain ⟨hv, hs⟩ := (step_iff_elimination (w i) (f i) _ hd).mp (hstep i)
    exact (hv.trans (congrArg (velocity (w i) (f i) α) hs)).symm)
  exact ⟨hraw, fixed_step_error_diverges inclusion reference hraw hout⟩

/-- The fixed-step LRIb gradient error diverges once the lifted filters and
force projections converge strongly and the limiting raw node has nonzero trace.
The input norm of the convection operator controls both factors in its product. -/
theorem lrib_gradient_limit_from_filters {ι X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {l : Filter ι} (inclusion : V →L[ℝ] H)
    (J : X →L[ℝ] H) (B : X →L[ℝ] X →L[ℝ] H)
    {Fh : ι → H →L[ℝ] X} {F : H →L[ℝ] X} {Ph : ι → H →L[ℝ] H} {P : H →L[ℝ] H}
    {uh : ι → H} {u₀ : H} {v : ι → V} {S : ι → ℝ} {δ α : ℝ}
    (hF : StrongOperatorLimit l Fh F) (hP : StrongOperatorLimit l Ph P)
    (hu : Tendsto uh l (𝓝 u₀)) (hd : 0 ≤ δ)
    (hstep : ∀ i, IsStep (J (Fh i (uh i)))
      (Ph i (B (Fh i (uh i)) (Fh i (uh i)))) δ α 1 (inclusion (v i)) (S i))
    (reference : V)
    (hout : let w := J (F u₀); let f := P (B (F u₀) (F u₀))
      velocity w f α (scalar w f δ α 1) ∉ range inclusion) :
    let w := J (F u₀); let f := P (B (F u₀) (F u₀))
    Tendsto (fun i => inclusion (v i)) l (𝓝 (velocity w f α (scalar w f δ α 1))) ∧
      Tendsto (fun i => ‖v i - reference‖) l atTop := by
  obtain ⟨hw, hf⟩ := filtered_convection_tendsto J B hF hP hu
  exact fixed_step_sav_limit_and_error inclusion hd hw hf hstep reference hout

/-- The weight from any fixed positive time step preserves divergence of the
gradient norm. The accumulated norm dominates the weighted first error. -/
theorem accumulated_error_tendsto_atTop {ι : Type*} {l : Filter ι}
    {gradient accumulated : ι → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hdiv : Tendsto gradient l atTop)
    (hfirst : ∀ i, Real.sqrt τ * gradient i ≤ accumulated i) :
    Tendsto accumulated l atTop := by
  refine tendsto_atTop.mpr fun R => ?_
  have hpos := Real.sqrt_pos.2 hτ
  filter_upwards [hdiv.eventually_ge_atTop (R / Real.sqrt τ)] with i hi
  exact ((div_le_iff₀ hpos).mp hi).trans (by simpa [mul_comm] using hfirst i)

/-- At a fixed positive time step there is no accumulated gradient bound of
the form C times (ρ + hᵐ). Here ρ is any finite real number, representing its
value at the fixed time step, and h tends to zero along the mesh family. -/
theorem no_uniform_mesh_gradient_rate {ι : Type*} {l : Filter ι} [NeBot l]
    {gradient accumulated mesh : ι → ℝ} {τ C ρ m : ℝ}
    (hτ : 0 < τ) (hC : 0 ≤ C) (hm : 0 < m)
    (hmesh : Tendsto mesh l (𝓝 0)) (hmesh_nonneg : ∀ i, 0 ≤ mesh i)
    (hdiv : Tendsto gradient l atTop)
    (hfirst : ∀ i, Real.sqrt τ * gradient i ≤ accumulated i) :
    ¬ ∀ᶠ i in l, accumulated i ≤ C * (ρ + mesh i ^ m) := by
  intro hrate
  have hlarge := (accumulated_error_tendsto_atTop hτ hdiv hfirst).eventually_gt_atTop (C * (ρ + 1))
  have hsmall : ∀ᶠ i in l, mesh i < 1 := hmesh.eventually (Iio_mem_nhds zero_lt_one)
  obtain ⟨i, hratei, hlargei, hsmalli⟩ := (hrate.and (hlarge.and hsmall)).exists
  have hpow := Real.rpow_le_one (hmesh_nonneg i) hsmalli.le hm.le
  have hcomp := mul_le_mul_of_nonneg_left (add_le_add_left hpow ρ) hC
  exact (hratei.trans hcomp).not_gt hlargei

/-- Every sufficiently short positive-step interval contains a sequence of admissible
uniform-grid time steps T/N, with positive integer N tending to infinity. -/
theorem admissible_steps_tendsto_zero {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) :
    ∃ N : ℕ → ℕ, Tendsto N atTop atTop ∧
      Tendsto (fun k => T / (N k : ℝ)) atTop (𝓝 0) ∧
      ∀ k, T / (N k : ℝ) ∈ Ioo (0 : ℝ) ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (T / ε)
  let N (k : ℕ) := k + n
  have hN := tendsto_add_atTop_nat n
  refine ⟨N, hN, (tendsto_const_div_atTop_nhds_zero_nat T).comp hN, fun k => ?_⟩
  have hnk : (n : ℝ) ≤ N k := by
    exact_mod_cast Nat.le_add_left n k
  have hpos : 0 < (N k : ℝ) := (div_pos hT hε).trans (hn.trans_le hnk)
  exact ⟨div_pos hT hpos, (div_lt_iff₀ hpos).2 (by
    rw [mul_comm]
    exact (div_lt_iff₀ hε).1 (hn.trans_le hnk))⟩

/-- From divergence at each fixed positive time step, choose a joint mesh/time
refinement with first weighted gradient error at least one. The input step sequence
may consist of admissible uniform-grid steps. -/
theorem diagonal_gradient_obstruction {τ mesh : ℕ → ℝ} {gradient accumulated : ℕ → ℕ → ℝ}
    (hτpos : ∀ k, 0 < τ k) (hτ : Tendsto τ atTop (𝓝 0))
    (hmesh : Tendsto mesh atTop (𝓝 0)) (hdiv : ∀ k, Tendsto (gradient k) atTop atTop)
    (hfirst : ∀ k n, Real.sqrt (τ k) * gradient k n ≤ accumulated k n) :
    ∃ j : ℕ → ℕ, Tendsto (fun k => mesh (j k)) atTop (𝓝 0) ∧
      Tendsto τ atTop (𝓝 0) ∧ ∀ k, 1 ≤ accumulated k (j k) := by
  choose start hstart using fun k =>
    tendsto_atTop_atTop.mp (hdiv k) (1 / Real.sqrt (τ k))
  let j (k : ℕ) := max k (start k)
  have hj : Tendsto j atTop atTop := tendsto_atTop_mono (fun k => le_max_left k _) tendsto_id
  refine ⟨j, hmesh.comp hj, hτ, fun k => ?_⟩
  have h1 := (div_le_iff₀ (Real.sqrt_pos.2 (hτpos k))).mp (hstart k (j k) (le_max_right k _))
  exact h1.trans (by rw [mul_comm]; exact hfirst k (j k))

end Divergence

end LRISAV.Boundary
