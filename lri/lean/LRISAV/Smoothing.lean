import LRISAV.Step
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Seminorm
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FunProp

/-! Spectral smoothing, fractional graph embedding and filtered gradient errors.
The spectral argument is in the orthonormal coordinates of the velocity inner
product, so no constants depend on the dimension or largest eigenvalue. -/

namespace LRISAV

open scoped BigOperators RealInnerProductSpace
open MeasureTheory

/-- A positive spectral argument raised to a power in `[0, 1]` is dominated
by its exponential. Equivalently, the damped power is at most one. -/
theorem spectral_decay {x θ : ℝ} (hx : 0 < x) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    x ^ θ * Real.exp (-x) ≤ 1 := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  by_cases h : x ≤ 1
  · exact (Real.rpow_le_one hx.le h hθ₀).trans (Real.one_le_exp_iff.mpr hx.le)
  · have hp := Real.rpow_le_rpow_of_exponent_le (le_of_lt (lt_of_not_ge h)) hθ₁
    rw [Real.rpow_one] at hp
    exact hp.trans <| by linarith only [Real.add_one_le_exp x]

/-- A semigroup increment at a positive spectral argument is controlled by
each fractional power of that argument with exponent in `[0, 1]`. -/
theorem spectral_increment {x θ : ℝ} (hx : 0 < x) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    |Real.exp (-x) - 1| ≤ x ^ θ := by
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx.le)))]
  by_cases h : x ≤ 1
  · have hp := Real.rpow_le_rpow_of_exponent_ge hx h hθ₁
    rw [Real.rpow_one] at hp
    exact (show -(Real.exp (-x) - 1) ≤ x by linarith only [Real.add_one_le_exp (-x)]).trans hp
  · have hp := Real.rpow_le_rpow_of_exponent_le (le_of_lt (lt_of_not_ge h)) hθ₀
    rw [Real.rpow_zero] at hp
    exact (show -(Real.exp (-x) - 1) ≤ 1 by linarith only [Real.exp_pos (-x)]).trans hp

section Multipliers

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Apply a real diagonal multiplier in an orthonormal basis of the velocity
space. The output has coefficient `m i * (b.repr v) i` in mode `i`. -/
noncomputable def spectralMultiplier (b : OrthonormalBasis ι ℝ H) (m : ι → ℝ) (v : H) : H :=
  b.repr.symm (WithLp.toLp 2 fun i => m i * b.repr v i)

/-- The coefficient of a diagonally weighted vector in mode `i`. -/
@[simp]
theorem multiplier_repr (b : OrthonormalBasis ι ℝ H) (m : ι → ℝ) (v : H) (i : ι) :
    b.repr (spectralMultiplier b m v) i = m i * b.repr v i := by
  simp [spectralMultiplier]

/-- A modewise bound by `C` times the input amplitudes gives the same norm
bound for this input vector. -/
theorem multiplier_bound (b : OrthonormalBasis ι ℝ H) (m : ι → ℝ) (v : H)
    (C : ℝ) (hC : 0 ≤ C) (hm : ∀ i, |m i * b.repr v i| ≤ C * |b.repr v i|) :
    ‖spectralMultiplier b m v‖ ≤ C * ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  rw [← b.repr.norm_map (spectralMultiplier b m v), ← b.repr.norm_map v, mul_pow]
  simp only [EuclideanSpace.norm_sq_eq, multiplier_repr, Real.norm_eq_abs, sq_abs, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h := pow_le_pow_left₀ (abs_nonneg _) (hm i) 2
  simpa only [sq_abs, mul_pow] using h

/-- Composition of diagonal multipliers multiplies their modal weights. -/
theorem multiplier_comp (b : OrthonormalBasis ι ℝ H) (m p : ι → ℝ) (v : H) :
    spectralMultiplier b m (spectralMultiplier b p v) =
      spectralMultiplier b (fun i => m i * p i) v := by
  apply b.repr.injective
  ext i
  simp [mul_assoc]

/-- The diagonal multiplier as a continuous linear operator on the
finite-dimensional Hilbert space. -/
noncomputable def spectralOperator (b : OrthonormalBasis ι ℝ H) (m : ι → ℝ) :
    H →L[ℝ] H := by
  let L : H →ₗ[ℝ] H :=
    { toFun := spectralMultiplier b m
      map_add' := fun u v => by
        apply b.repr.injective
        apply PiLp.ext
        intro i
        simp [map_add, PiLp.add_apply, mul_add]
      map_smul' := fun c v => by
        apply b.repr.injective
        apply PiLp.ext
        intro i
        simp [PiLp.smul_apply, mul_left_comm] }
  let C : ℝ := ∑ i, |m i|
  refine L.mkContinuous C (fun u => ?_)
  change ‖spectralMultiplier b m u‖ ≤ C * ‖u‖
  apply multiplier_bound b m u C (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  intro i
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun i _ => abs_nonneg (m i))
    (Finset.mem_univ i)) (abs_nonneg _)

/-- The operator obtained from a diagonal symbol acts by the corresponding
coordinate multiplier. -/
@[simp]
theorem spectralOperator_apply (b : OrthonormalBasis ι ℝ H) (m : ι → ℝ) (v : H) :
    spectralOperator b m v = spectralMultiplier b m v := rfl

/-- The real diagonal operator is symmetric in the velocity inner product. -/
theorem spectral_operator_symmetric (b : OrthonormalBasis ι ℝ H) (m : ι → ℝ) (u v : H) :
    ⟪spectralOperator b m u, v⟫ = ⟪u, spectralOperator b m v⟫ := by
  rw [← b.repr.inner_map_map, ← b.repr.inner_map_map u,
    EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  simp only [spectralOperator_apply, WithLp.ofLp, Pi.star_apply, star_trivial, id_eq, multiplier_repr]
  ring

/-- Multiplication by the constant symbol one is the identity. -/
@[simp]
theorem spectral_multiplier_one (b : OrthonormalBasis ι ℝ H) (v : H) :
    spectralMultiplier b (fun _ => 1) v = v := by
  apply b.repr.injective
  apply PiLp.ext
  simp

/-- Diagonal Stokes semigroup with generator spectrum `μ` in its eigenbasis. -/
noncomputable def spectralFlow (b : OrthonormalBasis ι ℝ H) (μ : ι → ℝ) (t : ℝ) :
    H →L[ℝ] H := spectralOperator b (fun i => Real.exp (-(t * μ i)))

/-- The diagonal exponential satisfies the semigroup law. -/
theorem spectral_flow_add (b : OrthonormalBasis ι ℝ H) (μ : ι → ℝ) (t s : ℝ) (v : H) :
    spectralFlow b μ (t+s) v = spectralFlow b μ t (spectralFlow b μ s v) := by
  simp only [spectralFlow, spectralOperator_apply, multiplier_comp]
  congr 1
  funext i
  rw [show -( (t+s) * μ i) = -(t*μ i) + -(s*μ i) by ring, Real.exp_add]

/-- Integer powers of the discrete step filter are the same semigroup
at integer multiples of the step. -/
theorem spectral_flow_pow (b : OrthonormalBasis ι ℝ H) (μ : ι → ℝ) (τ : ℝ) (n : ℕ)
    (v : H) : ((spectralFlow b μ τ).toLinearMap ^ n) v = spectralFlow b μ ((n : ℝ) * τ) v := by
  induction n with
  | zero => simp [spectralFlow]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, Nat.cast_succ, add_mul, one_mul, add_comm, spectral_flow_add]
    rfl

/-- The diagonal exponential is contractive at nonnegative times for a
nonnegative generator. -/
theorem spectral_flow_contract (b : OrthonormalBasis ι ℝ H) (μ : ι → ℝ) (v : H)
    {t : ℝ} (ht : 0 ≤ t) (hμ : ∀ i, 0 ≤ μ i) :
    ‖spectralFlow b μ t v‖ ≤ ‖v‖ := by
  rw [← one_mul ‖v‖]
  apply multiplier_bound b _ v _ zero_le_one
  intro i
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht (hμ i)))) (abs_nonneg _)

/-- In an eigenbasis of a positive finite-dimensional generator with
eigenvalues `μ`, the operator `L^θ exp(-t L)` has norm at most `t⁻θ`
for `t > 0` and `0 ≤ θ ≤ 1`. -/
theorem spectral_smoothing (b : OrthonormalBasis ι ℝ H) (μ : ι → ℝ) (v : H)
    {t θ : ℝ} (ht : 0 < t) (hμ : ∀ i, 0 < μ i) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    ‖spectralMultiplier b (fun i => μ i ^ θ * Real.exp (- (t * μ i))) v‖
      ≤ t ^ (-θ) * ‖v‖ := by
  apply multiplier_bound b _ v _ (Real.rpow_nonneg ht.le _)
  intro i
  rw [abs_mul, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hμ i).le _) (Real.exp_pos _).le)]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have h := spectral_decay (mul_pos ht (hμ i)) hθ₀ hθ₁
  rw [Real.mul_rpow ht.le (hμ i).le, mul_assoc, ← le_div_iff₀' (Real.rpow_pos_of_pos ht _)] at h
  simpa [Real.rpow_neg ht.le, one_div] using h

/-- The same estimate maps the negative graph norm `‖L⁻θ v‖` into the
ambient Hilbert norm. In particular, `θ = 1/2` treats the energy dual. -/
theorem spectral_smoothing_dual (b : OrthonormalBasis ι ℝ H) (μ : ι → ℝ) (v : H)
    {t θ : ℝ} (ht : 0 < t) (hμ : ∀ i, 0 < μ i) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    ‖spectralMultiplier b (fun i => Real.exp (- (t * μ i))) v‖ ≤
      t ^ (-θ) * ‖spectralMultiplier b (fun i => μ i ^ (-θ)) v‖ := by
  have h := spectral_smoothing b μ (spectralMultiplier b (fun i => μ i ^ (-θ)) v)
    ht hμ hθ₀ hθ₁
  rw [multiplier_comp] at h
  convert h using 3
  funext i
  rw [mul_right_comm, ← Real.rpow_add (hμ i), add_neg_cancel, Real.rpow_zero, one_mul]

/-- In eigen-coordinates, `L^ρ (exp(-t L) - I)` is bounded from the
`L^(ρ+θ)` graph norm to the ambient norm by `t^θ` for `0 ≤ θ ≤ 1`. -/
theorem spectral_increment_bound (b : OrthonormalBasis ι ℝ H) (μ : ι → ℝ) (v : H)
    {t θ ρ : ℝ} (ht : 0 < t) (hμ : ∀ i, 0 < μ i) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    ‖spectralMultiplier b (fun i => μ i ^ ρ * (Real.exp (- (t * μ i)) - 1)) v‖ ≤
      t ^ θ * ‖spectralMultiplier b (fun i => μ i ^ (ρ + θ)) v‖ := by
  let m := fun i => μ i ^ (-θ) * (Real.exp (- (t * μ i)) - 1)
  have h := multiplier_bound b m (spectralMultiplier b (fun i => μ i ^ (ρ + θ)) v)
    (t ^ θ) (Real.rpow_nonneg ht.le θ) (fun i => by
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (hμ i).le _)]
      calc
        _ ≤ μ i ^ (-θ) * (t * μ i) ^ θ := mul_le_mul_of_nonneg_left
          (spectral_increment (mul_pos ht (hμ i)) hθ₀ hθ₁) (Real.rpow_nonneg (hμ i).le _)
        _ = _ := by
          rw [Real.mul_rpow ht.le (hμ i).le]
          calc
            _ = (μ i ^ θ * μ i ^ (-θ)) * t ^ θ := by ring
            _ = _ := by rw [← Real.rpow_add (hμ i), add_neg_cancel, Real.rpow_zero, one_mul])
  rw [multiplier_comp] at h
  convert h using 3
  funext i
  dsimp [m]
  rw [mul_right_comm, ← Real.rpow_add (hμ i)]
  congr 2
  ring

/-- The unweighted filter increment obeys the first-order Stokes graph
bound; this applies to a positive step and spectrum. -/
theorem spectral_flow_increment (b : OrthonormalBasis ι ℝ H) (μ : ι → ℝ) (v : H)
    {t : ℝ} (ht : 0 < t) (hμ : ∀ i, 0 < μ i) :
    ‖spectralFlow b μ t v - v‖ ≤ t * ‖spectralMultiplier b μ v‖ := by
  have hid : spectralFlow b μ t v - v =
      spectralMultiplier b (fun i => Real.exp (-(t * μ i)) - 1) v := by
    apply b.repr.injective
    apply PiLp.ext
    intro i
    simp [spectralFlow, map_sub, PiLp.sub_apply, sub_mul]
  have h := spectral_increment_bound b μ v (θ := 1) (ρ := 0) ht hμ (by norm_num) le_rfl
  rw [hid]
  simpa [Real.rpow_zero, Real.rpow_one] using h

/-- A common positive lower spectral bound controls the weaker fractional
graph norm by each stronger graph norm, with a dimension-free constant. -/
theorem spectral_graph_comparison (b : OrthonormalBasis ι ℝ H) (μ : ι → ℝ) (v : H)
    {lower θ η : ℝ} (hlower : 0 < lower) (hμ : ∀ i, lower ≤ μ i) (hθη : θ ≤ η) :
    ‖spectralMultiplier b (fun i => μ i ^ θ) v‖ ≤
      lower ^ (θ - η) * ‖spectralMultiplier b (fun i => μ i ^ η) v‖ := by
  have h := multiplier_bound b (fun i => μ i ^ (θ - η))
    (spectralMultiplier b (fun i => μ i ^ η) v) (lower ^ (θ - η))
    (Real.rpow_nonneg hlower.le _) (fun i => by
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (hlower.le.trans (hμ i)) _)]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_nonpos hlower (hμ i) (sub_nonpos.mpr hθη)) (abs_nonneg _))
  rw [multiplier_comp] at h
  convert h using 3
  funext i
  rw [← Real.rpow_add (hlower.trans_le (hμ i)), sub_add_cancel]

private noncomputable def spectralBand (b : OrthonormalBasis ι ℝ H) (band : ι → ℕ)
    (v : H) (k : ℕ) : H :=
  spectralMultiplier b (fun i => if band i = k then 1 else 0) v

private theorem band_repr (b : OrthonormalBasis ι ℝ H) (band : ι → ℕ) (v : H)
    (k : ℕ) (i : ι) : b.repr (spectralBand b band v k) i =
      if band i = k then b.repr v i else 0 := by
  simp only [spectralBand, multiplier_repr, ite_mul, one_mul, zero_mul]

private theorem repr_sum {κ : Type*} (b : OrthonormalBasis ι ℝ H) (v : κ → H)
    (s : Finset κ) (i : ι) : b.repr (∑ k ∈ s, v k) i = ∑ k ∈ s, b.repr (v k) i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, map_add, PiLp.add_apply, ih]

private theorem sum_spectral_bands (b : OrthonormalBasis ι ℝ H) (band : ι → ℕ) (v : H) :
    ∑ k ∈ Finset.univ.image band, spectralBand b band v k = v := by
  apply b.repr.injective
  apply PiLp.ext
  intro i
  rw [repr_sum]
  simp only [band_repr, Finset.sum_ite_eq, Finset.mem_image_of_mem band (Finset.mem_univ i),
    if_true]

private theorem sum_spectral_bands_sq (b : OrthonormalBasis ι ℝ H) (band : ι → ℕ) (v : H) :
    ∑ k ∈ Finset.univ.image band, ‖spectralBand b band v k‖ ^ 2 = ‖v‖ ^ 2 := by
  simp_rw [← b.repr.norm_map, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, band_repr,
    apply_ite (fun x : ℝ => x ^ 2), zero_pow (by decide : (2 : ℕ) ≠ 0)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [Finset.sum_ite_eq]

/-- The squared dyadic weights are summable when the exponent is negative.
This bound is uniform over all finite sets of bands. -/
theorem dyadic_weight_sum_bound (bands : Finset ℕ) {lower α : ℝ}
    (hlower : 0 < lower) (hα : α < 0) :
    (∑ k ∈ bands, (((2 : ℝ) ^ k * lower) ^ α) ^ 2) ≤
      (lower ^ α) ^ 2 * (1 - ((2 : ℝ) ^ α) ^ 2)⁻¹ := by
  let q := (2 : ℝ) ^ α
  have hq₀ : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq₁ : q ^ 2 < 1 := (sq_lt_one_iff₀ hq₀).mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hα)
  have hgeom := (summable_geometric_of_lt_one (sq_nonneg q) hq₁).sum_le_tsum bands
    (fun i _ => pow_nonneg (sq_nonneg q) i)
  rw [tsum_geometric_of_lt_one (sq_nonneg q) hq₁] at hgeom
  simp_rw [Real.mul_rpow (by positivity : 0 ≤ (2 : ℝ) ^ _ ) hlower.le,
    ← Real.rpow_natCast_mul (by norm_num : 0 ≤ (2 : ℝ)), mul_comm (↑_ : ℝ) α,
    Real.rpow_mul_natCast (by norm_num : 0 ≤ (2 : ℝ)), mul_pow, ← pow_mul, mul_comm _ 2,
    pow_mul, mul_comm _ ((lower ^ α) ^ 2), ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hgeom (sq_nonneg _)

/-- A dimension-independent fractional graph embedding follows from a
discrete Agmon inequality. The common constant depends only on the positive
spectral lower bound, the Agmon constant and `β > 1/2`. Here `p` is the
spatial supremum seminorm and `μ` is the generator spectrum. -/
theorem spectral_fractional_embedding (b : OrthonormalBasis ι ℝ H) (μ : ι → ℝ)
    (p : Seminorm ℝ H) {lower β C : ℝ} (hlower : 0 < lower) (hμ : ∀ i, lower ≤ μ i)
    (hβ : (1 / 2 : ℝ) < β) (hC : 0 ≤ C)
    (hAgmon : ∀ v, p v ≤ C * Real.sqrt (‖v‖ * ‖spectralMultiplier b μ v‖)) (v : H) :
    p v ≤ C * Real.sqrt 2 *
      Real.sqrt ((lower ^ (1 / 2 - β)) ^ 2 * (1 - ((2 : ℝ) ^ (1 / 2 - β)) ^ 2)⁻¹) *
      ‖spectralMultiplier b (fun i => μ i ^ β) v‖ := by
  have hpos (i : ι) := hlower.trans_le (hμ i)
  have hband (i : ι) : ∃ k : ℕ, (2 : ℝ) ^ k * lower ≤ μ i ∧ μ i < 2 * ((2 : ℝ) ^ k * lower) := by
    obtain ⟨k, hk₀, hk₁⟩ := exists_nat_pow_near
      ((one_le_div hlower).mpr (hμ i)) (show (1 : ℝ) < 2 by norm_num)
    refine ⟨k, (le_div_iff₀ hlower).mp hk₀, ?_⟩
    rw [pow_succ'] at hk₁
    simpa only [mul_assoc] using (div_lt_iff₀ hlower).mp hk₁
  choose band hc₀ hc₁ using hband
  let d : ℕ → ℝ := fun k => (2 : ℝ) ^ k * lower
  let x := spectralMultiplier b (fun i => μ i ^ β) v
  let P := spectralBand b band v
  let X := spectralBand b band x
  have hd (k : ℕ) : 0 < d k := by dsimp [d]; positivity
  have hβ₀ : 0 < β := by linarith only [hβ]
  have hA (k : ℕ) :
      ‖spectralMultiplier b μ (P k)‖ ≤ (2 * d k) * ‖P k‖ := by
    apply multiplier_bound b μ (P k) _ (by positivity)
    intro i
    rw [abs_mul, abs_of_pos (hpos i)]
    by_cases hik : band i = k
    · apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      simpa [d, hik] using (hc₁ i).le
    · simp [P, band_repr, hik]
  have hX (k : ℕ) : ‖P k‖ ≤ d k ^ (-β) * ‖X k‖ := by
    have hPX : spectralMultiplier b (fun i => μ i ^ (-β)) (X k) = P k := by
      apply b.repr.injective
      apply PiLp.ext
      intro i
      by_cases hik : band i = k
      · simp only [P, X, x, multiplier_repr, band_repr, hik, if_true]
        rw [← mul_assoc, ← Real.rpow_add (hpos i), neg_add_cancel, Real.rpow_zero, one_mul]
      · simp [P, X, band_repr, hik]
    rw [← hPX]
    apply multiplier_bound b _ (X k) _ (Real.rpow_nonneg (hd k).le _)
    intro i
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (hpos i).le _)]
    by_cases hik : band i = k
    · apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      exact Real.rpow_le_rpow_of_exponent_nonpos (hd k)
        (by simpa [d, hik] using (hc₀ i)) (neg_nonpos.mpr hβ₀.le)
    · simp [X, band_repr, hik]
  have hP (k : ℕ) : p (P k) ≤
      C * Real.sqrt 2 * d k ^ (1 / 2 - β) * ‖X k‖ := by
    have hs : Real.sqrt (‖P k‖ * ‖spectralMultiplier b μ (P k)‖) ≤
        Real.sqrt 2 * d k ^ (1 / 2 : ℝ) * ‖P k‖ := by
      calc
        _ ≤ Real.sqrt ((2 * d k) * ‖P k‖ ^ 2) := Real.sqrt_le_sqrt <| by
          linarith only [mul_le_mul_of_nonneg_left (hA k) (norm_nonneg (P k))]
        _ = _ := by
          rw [Real.sqrt_mul (show 0 ≤ 2 * d k by positivity), Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ)),
            Real.sqrt_sq (norm_nonneg _), Real.sqrt_eq_rpow (d k)]
    calc
      _ ≤ _ := hAgmon (P k)
      _ ≤ C * (Real.sqrt 2 * d k ^ (1 / 2 : ℝ) * ‖P k‖) := mul_le_mul_of_nonneg_left hs hC
      _ ≤ C * (Real.sqrt 2 * d k ^ (1 / 2 : ℝ) * (d k ^ (-β) * ‖X k‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hX k) (by positivity)) hC
      _ = _ := by
        have hp : d k ^ (1 / 2 : ℝ) * d k ^ (-β) = d k ^ (1 / 2 - β) :=
          (Real.rpow_add (hd k) _ _).symm
        rw [← hp]
        ring
  let bands := Finset.univ.image band
  let weight : ℕ → ℝ := fun k => d k ^ (1 / 2 - β)
  have hweight := dyadic_weight_sum_bound bands hlower (sub_neg.mpr hβ)
  have hsum : ∑ k ∈ bands, ‖X k‖ ^ 2 = ‖x‖ ^ 2 := sum_spectral_bands_sq b band x
  calc
    p v ≤ ∑ k ∈ bands, p (P k) := by
      conv_lhs => rw [← sum_spectral_bands b band v]
      exact Finset.le_sum_of_subadditive p (map_zero _) (map_add_le_add _) bands P
    _ ≤ C * Real.sqrt 2 * (∑ k ∈ bands, weight k * ‖X k‖) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun k _ => (hP k).trans_eq (mul_assoc _ _ _))
    _ ≤ C * Real.sqrt 2 *
        (Real.sqrt (∑ k ∈ bands, weight k ^ 2) *
          Real.sqrt (∑ k ∈ bands, ‖X k‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt bands weight (fun k => ‖X k‖))
        (by positivity)
    _ ≤ _ := by
      rw [hsum, Real.sqrt_sq (norm_nonneg _), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt hweight) (by positivity)) (norm_nonneg _)

/-- The fractional graph norm controls the supremum and energy seminorms
and the convection product. The energy comparison uses the positive
spectral lower bound. The product input is the spatial Hölder estimate
(the supremum seminorm of the first argument times the energy seminorm of
the second). Constants are uniform in the spectrum above the lower bound. -/
theorem fractional_embedding_and_convection (b : OrthonormalBasis ι ℝ H) (μ : ι → ℝ)
    (supNorm energyNorm : Seminorm ℝ H) (B : H → H → H) {lower β A C₁ : ℝ}
    (hlower : 0 < lower) (hμ : ∀ i, lower ≤ μ i) (hβ : (1 / 2 : ℝ) < β)
    (hA : 0 ≤ A) (hC₁ : 0 ≤ C₁)
    (hAgmon : ∀ v, supNorm v ≤ A * Real.sqrt (‖v‖ * ‖spectralMultiplier b μ v‖))
    (henergy : ∀ v, energyNorm v ≤ C₁ * ‖spectralMultiplier b (fun i => μ i ^ (1 / 2 : ℝ)) v‖)
    (hproduct : ∀ u v, ‖B u v‖ ≤ supNorm u * energyNorm v) :
    let C := A * Real.sqrt 2 *
      Real.sqrt ((lower ^ (1 / 2 - β)) ^ 2 * (1 - ((2 : ℝ) ^ (1 / 2 - β)) ^ 2)⁻¹) +
      C₁ * lower ^ (1 / 2 - β)
    let X := fun v => ‖spectralMultiplier b (fun i => μ i ^ β) v‖
    (∀ v, supNorm v + energyNorm v ≤ C * X v) ∧
      (∀ u v, ‖B u v‖ ≤ C ^ 2 * X u * X v) := by
  let Cs := A * Real.sqrt 2 *
    Real.sqrt ((lower ^ (1 / 2 - β)) ^ 2 * (1 - ((2 : ℝ) ^ (1 / 2 - β)) ^ 2)⁻¹)
  let Cg := C₁ * lower ^ (1 / 2 - β)
  let X := fun v => ‖spectralMultiplier b (fun i => μ i ^ β) v‖
  have hsup (v : H) : supNorm v ≤ Cs * X v :=
    spectral_fractional_embedding b μ supNorm hlower hμ hβ hA hAgmon v
  have hgrad (v : H) : energyNorm v ≤ Cg * X v := by
    apply (henergy v).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (spectral_graph_comparison b μ v hlower hμ hβ.le) hC₁
  have hsum (v : H) : supNorm v + energyNorm v ≤ (Cs + Cg) * X v := by
    rw [add_mul]
    exact add_le_add (hsup v) (hgrad v)
  refine ⟨hsum, fun u v => ?_⟩
  change ‖B u v‖ ≤ (Cs + Cg) ^ 2 * X u * X v
  have hu : supNorm u ≤ (Cs + Cg) * X u := by
    linarith only [hsum u, apply_nonneg energyNorm u]
  have hv : energyNorm v ≤ (Cs + Cg) * X v := by
    linarith only [hsum v, apply_nonneg supNorm v]
  calc
    _ ≤ supNorm u * energyNorm v := hproduct u v
    _ ≤ ((Cs + Cg) * X u) * ((Cs + Cg) * X v) :=
      mul_le_mul hu hv (apply_nonneg _ _) ((apply_nonneg _ _).trans hu)
    _ = _ := by ring

/-- Stokes coercivity in the velocity inner product gives the same lower
bound on the spectrum of the symmetric finite-dimensional generator. The
eigen-coordinates realize the generator and its spectrum simultaneously. -/
theorem symmetric_generator_coordinates [FiniteDimensional ℝ H] (L : H →ₗ[ℝ] H)
    (hL : L.IsSymmetric) {lower : ℝ} (hcoercive : ∀ v, lower * ‖v‖ ^ 2 ≤ ⟪L v, v⟫) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H)
      (μ : Fin (Module.finrank ℝ H) → ℝ),
      (∀ i, lower ≤ μ i) ∧ ∀ v, L v = spectralMultiplier b μ v := by
  let b := hL.eigenvectorBasis rfl
  let μ := hL.eigenvalues rfl
  refine ⟨b, μ, ?_, ?_⟩
  · intro i
    have hi := hcoercive (b i)
    have heig : L (b i) = μ i • b i := hL.apply_eigenvectorBasis rfl i
    rw [heig, real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one,
      one_pow, mul_one, mul_one] at hi
    exact hi
  · intro v
    apply b.repr.injective
    apply PiLp.ext
    intro i
    rw [multiplier_repr]
    exact hL.eigenvectorBasis_apply_self_apply rfl v i

/-- The discrete energy norm agrees with the half-power Stokes graph norm.
This is a consequence of the identity of the stiffness form with
`ν‖G v‖²` and the positive Stokes eigenvalues. -/
theorem spectral_gradient_norm {W : Type*} [NormedAddCommGroup W]
    (b : OrthonormalBasis ι ℝ H) (μ : ι → ℝ) (G : H → W) (v : H) {ν : ℝ}
    (hν : 0 < ν) (hμ : ∀ i, 0 < μ i)
    (hform : ⟪spectralMultiplier b μ v, v⟫ = ν * ‖G v‖ ^ 2) :
    ‖G v‖ = (Real.sqrt ν)⁻¹ * ‖spectralMultiplier b (fun i => μ i ^ (1 / 2 : ℝ)) v‖ := by
  have hs : ‖spectralMultiplier b (fun i => μ i ^ (1 / 2 : ℝ)) v‖ ^ 2 =
      ⟪spectralMultiplier b μ v, v⟫ := by
    rw [← b.repr.norm_map, ← b.repr.inner_map_map, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    simp only [multiplier_repr, Real.norm_eq_abs, sq_abs, WithLp.ofLp,
      Pi.star_apply, star_trivial, mul_pow]
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (hμ i).le]
    simp only [id_eq, multiplier_repr]
    ring
  have hs' : ‖spectralMultiplier b (fun i => μ i ^ (1 / 2 : ℝ)) v‖ = Real.sqrt ν * ‖G v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [hs, hform, mul_pow, Real.sq_sqrt hν.le]
  rw [hs', ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.2 hν).ne', one_mul]

/-- The pointwise half-order smoothing estimate for the physical gradient
of the Stokes semigroup follows from the stiffness form. -/
theorem spectral_gradient_smoothing {W : Type*} [NormedAddCommGroup W]
    (b : OrthonormalBasis ι ℝ H) (μ : ι → ℝ) (G : H → W) (v : H) {ν t : ℝ}
    (hν : 0 < ν) (ht : 0 < t) (hμ : ∀ i, 0 < μ i)
    (hform : ∀ a, ⟪spectralMultiplier b μ a, a⟫ = ν * ‖G a‖ ^ 2) :
    ‖G (spectralFlow b μ t v)‖ ≤ (Real.sqrt ν)⁻¹ * t ^ (-(1 / 2 : ℝ)) * ‖v‖ := by
  rw [spectral_gradient_norm b μ G _ hν hμ (hform _), spectralFlow, spectralOperator_apply,
    multiplier_comp, mul_assoc]
  exact mul_le_mul_of_nonneg_left (spectral_smoothing b μ v ht hμ
    (by norm_num) (by norm_num)) (by positivity)

end Multipliers

/-- The singular smoothing kernel is integrable for `β < 1`, and the
integral across a step of length `t` is `t^(1-β)/(1-β)`. -/
theorem smoothing_integral {t β : ℝ} (hβ : β < 1) :
    (∫ r in (0 : ℝ)..t, (t - r) ^ (-β)) = t ^ (1 - β) / (1 - β) := by
  rw [intervalIntegral.integral_comp_sub_left (fun r : ℝ => r ^ (-β)), sub_self, sub_zero,
    integral_rpow (Or.inl (by linarith only [hβ]))]
  rw [Real.zero_rpow (by linarith only [hβ] : -β + 1 ≠ 0), sub_zero, add_comm (-β), ← sub_eq_add_neg]

private theorem smoothing_integral_forward {t β : ℝ} (hβ : β < 1) :
    (∫ r in (0 : ℝ)..t, r ^ (-β)) = t ^ (1 - β) / (1 - β) := by
  rw [← smoothing_integral hβ,
    intervalIntegral.integral_comp_sub_left (fun r : ℝ => r ^ (-β)), sub_self, sub_zero]

private theorem integral_smoothing_bound {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (f : ℝ → H) {t β M : ℝ} (ht : 0 < t) (hβ : β < 1)
    (hf : ∀ r ∈ Set.Ioc 0 t, ‖f r‖ ≤ M * r ^ (-β)) :
    ‖∫ r in (0 : ℝ)..t, f r‖ ≤ M * (t ^ (1 - β) / (1 - β)) := by
  have hi : IntervalIntegrable (fun r : ℝ => r ^ (-β)) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith only [hβ])
  rw [← smoothing_integral_forward hβ, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.norm_integral_le_of_norm_le ht.le
    (Filter.Eventually.of_forall hf) (hi.const_mul M)

section Gradient

variable {H W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem half_step_scaling {t : ℝ} (ht : 0 < t) :
    t ^ (-(1 / 2 : ℝ)) * t = Real.sqrt t := by
  conv_lhs => arg 2; rw [← Real.rpow_one t]
  rw [← Real.rpow_add ht, Real.sqrt_eq_rpow]
  norm_num

private theorem half_step_convolution (t : ℝ) :
    t ^ (1 - (1 / 2 : ℝ)) / (1 - (1 / 2 : ℝ)) = 2 * Real.sqrt t := by
  rw [Real.sqrt_eq_rpow]
  norm_num
  ring

/-- The filtered predecessor at a step has a gradient error of order
`√τ + h`. The hypotheses are the exact Galerkin mild step, its force bound,
the temporal velocity error at the previous node, the spatial gradient error
at the current node, and the half-power semigroup smoothing bound for the
gradient operator `G`. The exact PDE gradient is `gu`. -/
theorem filtered_gradient_bound [CompleteSpace W] (E : ℝ → H →L[ℝ] H) (G : H →L[ℝ] W)
    (f : ℝ → H) (v Uold Unew : H) (gu : W) {τ h Ct Cs M Csm : ℝ}
    (hτ : 0 < τ) (hCsm : 0 ≤ Csm) (hforce : ∀ r ∈ Set.Icc 0 τ, ‖f r‖ ≤ M)
    (hend : IntervalIntegrable (fun r => E (τ-r) (f r)) volume 0 τ)
    (hmild : Unew = E τ Uold - ∫ r in (0 : ℝ)..τ, E (τ-r) (f r))
    (hE : ∀ r > 0, ∀ a, ‖G (E r a)‖ ≤ Csm * r ^ (-(1 / 2 : ℝ)) * ‖a‖)
    (htime : ‖v - Uold‖ ≤ Ct * τ) (hspace : ‖G Unew - gu‖ ≤ Cs * h) :
    ‖G (E τ v) - gu‖ ≤ Csm * (Ct + 2 * M) * Real.sqrt τ + Cs * h := by
  have hforcing : ‖G (E τ Uold) - G Unew‖ ≤ 2 * Csm * M * Real.sqrt τ := by
    rw [hmild, G.map_sub, sub_sub_cancel, ← G.intervalIntegral_comp_comm hend]
    have hreorder :
        (∫ r in (0 : ℝ)..τ, G (E (τ - r) (f r))) =
          ∫ r in (0 : ℝ)..τ, G (E r (f (τ - r))) := by
      simpa using (intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := τ)
        (fun r => G (E (τ - r) (f r))) τ).symm
    rw [hreorder]
    have h := integral_smoothing_bound (fun r => G (E r (f (τ-r)))) hτ
      (by norm_num : (1 / 2 : ℝ) < 1) (M := Csm * M) (fun r hr => by
        have hp := hE r hr.1 (f (τ - r))
        have hM := hforce (τ-r) ⟨sub_nonneg.mpr hr.2, by linarith only [hr.1]⟩
        exact hp.trans <| by
          have hh := mul_le_mul_of_nonneg_left hM (mul_nonneg hCsm (Real.rpow_nonneg hr.1.le (-(1 / 2 : ℝ))))
          linarith only [hh])
    rw [half_step_convolution τ] at h
    linarith only [h]
  have hpast : ‖G (E τ v) - G (E τ Uold)‖ ≤ Csm * Ct * Real.sqrt τ := by
    rw [← G.map_sub, ← (E τ).map_sub]
    calc
      _ ≤ Csm * τ ^ (-(1 / 2 : ℝ)) * ‖v - Uold‖ := hE _ hτ _
      _ ≤ Csm * τ ^ (-(1 / 2 : ℝ)) * (Ct * τ) :=
        mul_le_mul_of_nonneg_left htime (mul_nonneg hCsm (Real.rpow_nonneg hτ.le _))
      _ = _ := by rw [← half_step_scaling hτ]; ring
  calc
    _ ≤ ‖G (E τ v) - G Unew‖ + ‖G Unew - gu‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (‖G (E τ v) - G (E τ Uold)‖ + ‖G (E τ Uold) - G Unew‖) + ‖G Unew - gu‖ :=
      add_le_add_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) _
    _ ≤ _ := by linarith only [hforcing, hpast, hspace]

omit [CompleteSpace H] in
/-- The LRIa update contributes at most `Csm * Cq * Cb * √τ` to the gradient
of the filtered predecessor. Here the normalized coefficient obeys
`|α S| ≤ Cq τ` and the convective force before filtering is bounded by
`Cb` in the ambient norm. -/
theorem lria_gradient_correction (E : ℝ → H →L[ℝ] H) (G : H →L[ℝ] W)
    (B : H → H → H) (u v : H) {τ δ α S₀ S Cq Cb Csm : ℝ}
    (hτ : 0 < τ) (hCsm : 0 ≤ Csm) (hcoef : |α * S| ≤ Cq * τ) (hforce : ‖B u u‖ ≤ Cb)
    (hE : ∀ r > 0, ∀ a, ‖G (E r a)‖ ≤ Csm * r ^ (-(1 / 2 : ℝ)) * ‖a‖)
    (hstep : IsStep (E τ u) (force (E τ) B u .a) δ α S₀ v S) :
    ‖G v - G (E τ u)‖ ≤ Csm * Cq * Cb * Real.sqrt τ := by
  rw [hstep.1, velocity, force, G.map_sub, G.map_smul, sub_sub_cancel_left, norm_neg,
      norm_smul, Real.norm_eq_abs]
  have hcoef₀ := (abs_nonneg _).trans hcoef
  have hsmooth := (hE τ hτ (B u u)).trans
    (mul_le_mul_of_nonneg_left hforce (mul_nonneg hCsm (Real.rpow_nonneg hτ.le _)))
  calc
    _ ≤ (Cq * τ) * (Csm * τ ^ (-(1 / 2 : ℝ)) * Cb) :=
      mul_le_mul hcoef hsmooth (norm_nonneg _) hcoef₀
    _ = _ := by
      calc
        _ = (Csm * Cq * Cb) * (τ ^ (-(1 / 2 : ℝ)) * τ) := by ring
        _ = _ := by rw [half_step_scaling hτ]

omit [CompleteSpace H] [NormedSpace ℝ W] in
/-- A dimension-independent nodal gradient bound `R` on `steps` intervals
also gives the time-weighted ℓ² bound `√T R` when `τ steps ≤ T`. -/
theorem gradient_accumulated_bound (gradError : ℕ → W) (steps : ℕ) {τ T R : ℝ}
    (hτ : 0 ≤ τ) (hT : τ * steps ≤ T) (hR : 0 ≤ R)
    (hnodes : ∀ n < steps, ‖gradError n‖ ≤ R) :
    Real.sqrt (τ * ∑ n ∈ Finset.range steps, ‖gradError n‖ ^ 2) ≤ Real.sqrt T * R := by
  have h := Finset.sum_le_sum (s := Finset.range steps) (fun n hn =>
    pow_le_pow_left₀ (norm_nonneg _) (hnodes n (Finset.mem_range.mp hn)) 2)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  have htotal : 0 ≤ T := (mul_nonneg hτ (Nat.cast_nonneg _)).trans hT
  calc
    _ ≤ Real.sqrt (τ * ((steps : ℝ) * R ^ 2)) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h hτ)
    _ ≤ Real.sqrt (T * R ^ 2) := by
      rw [← mul_assoc]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hT (sq_nonneg _))
    _ = _ := by rw [Real.sqrt_mul htotal, Real.sqrt_sq hR]

/-- For either SAV variant the actual filtered predecessor has the
`√τ+h` gradient rate. In LRIa, the same rate holds for the raw node.
The discrete gradient is linked to the Stokes stiffness form with
viscosity `ν`, so the smoothing constant follows from the spectral
proof. The previous-node temporal velocity and current-node spatial
gradient bounds enter explicitly. -/
theorem spectral_step_gradient_bounds [CompleteSpace W]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ H) (μ : ι → ℝ)
    (G : H →L[ℝ] W) (B : H → H → H) (j : Variant)
    (f : ℝ → H) (v vnew Uold Unew : H) (gu : W) {ν τ h Ct Cs M Cq Cb δ α S₀ S : ℝ}
    (hν : 0 < ν) (hτ : 0 < τ) (hμ : ∀ i, 0 < μ i)
    (hform : ∀ a, ⟪spectralMultiplier b μ a, a⟫ = ν * ‖G a‖ ^ 2)
    (hforce : ∀ r ∈ Set.Icc 0 τ, ‖f r‖ ≤ M)
    (hend : IntervalIntegrable (fun r => spectralFlow b μ (τ-r) (f r)) volume 0 τ)
    (hmild : Unew = spectralFlow b μ τ Uold - ∫ r in (0 : ℝ)..τ, spectralFlow b μ (τ-r) (f r))
    (htime : ‖v - Uold‖ ≤ Ct * τ) (hspace : ‖G Unew - gu‖ ≤ Cs * h)
    (hcoef : |α * S| ≤ Cq * τ) (hforceA : j = .a → ‖B v v‖ ≤ Cb)
    (hstep : IsStep (spectralFlow b μ τ v) (force (spectralFlow b μ τ) B v j) δ α S₀ vnew S) :
    let Csm := (Real.sqrt ν)⁻¹
    ‖G (spectralFlow b μ τ v) - gu‖ ≤ Csm * (Ct + 2*M) * Real.sqrt τ + Cs*h ∧
      (j = .a → ‖G vnew - gu‖ ≤ Csm * (Ct + 2*M + Cq*Cb) * Real.sqrt τ + Cs*h) := by
  let E := spectralFlow b μ
  let Csm := (Real.sqrt ν)⁻¹
  have hCsm : 0 ≤ Csm := by dsimp [Csm]; positivity
  have hE (r : ℝ) (hr : 0 < r) (a : H) :
      ‖G (E r a)‖ ≤ Csm * r ^ (-(1 / 2 : ℝ)) * ‖a‖ :=
    spectral_gradient_smoothing b μ G a hν hr hμ hform
  have hf := filtered_gradient_bound E G f v Uold Unew gu hτ hCsm hforce hend hmild hE htime hspace
  refine ⟨hf, ?_⟩
  intro hj
  have ha := lria_gradient_correction E G B v vnew hτ hCsm hcoef (hforceA hj) hE (hj ▸ hstep)
  exact (norm_sub_le_norm_sub_add_norm_sub (G vnew) (G (E τ v)) gu).trans <|
    by linarith only [ha, hf]

end Gradient

end LRISAV
