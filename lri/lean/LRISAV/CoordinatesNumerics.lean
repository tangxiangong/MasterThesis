import LRISAV.CoordinatesConformity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Polynomial and projection facts for the numerical experiment

These facts concern the specific initial data, the tensor-product trial
space and the polynomial integrands on each quadrature cell.
-/

namespace LRISAV.Coordinates

open Polynomial Matrix Set
open scoped BigOperators Matrix

/-- A cell function represented in either coordinate by a polynomial with
the stated degree bound when the other coordinate is held fixed. -/
def HasCellDegree (f : ℝ → ℝ → ℝ) (dx dy : ℕ) : Prop :=
  (∀ y, ∃ p : ℝ[X], p.natDegree ≤ dx ∧ ∀ x, f x y = p.eval x) ∧
  (∀ x, ∃ p : ℝ[X], p.natDegree ≤ dy ∧ ∀ y, f x y = p.eval y)

private theorem cellDegree_weaken {f : ℝ → ℝ → ℝ} {dx dy ex ey : ℕ}
    (hf : HasCellDegree f dx dy) (hx : dx ≤ ex) (hy : dy ≤ ey) : HasCellDegree f ex ey :=
  ⟨fun y => by obtain ⟨p, hp, heval⟩ := hf.1 y; exact ⟨p, hp.trans hx, heval⟩,
    fun x => by obtain ⟨p, hp, heval⟩ := hf.2 x; exact ⟨p, hp.trans hy, heval⟩⟩

private theorem cellDegree_add {f g : ℝ → ℝ → ℝ} {dx dy : ℕ}
    (hf : HasCellDegree f dx dy) (hg : HasCellDegree g dx dy) :
    HasCellDegree (fun x y => f x y + g x y) dx dy := by
  constructor
  · intro y
    obtain ⟨p, hp, hevalp⟩ := hf.1 y
    obtain ⟨q, hq, hevalq⟩ := hg.1 y
    exact ⟨p + q, natDegree_add_le_of_degree_le hp hq, fun x => by
      simp only [hevalp, hevalq, eval_add]⟩
  · intro x
    obtain ⟨p, hp, hevalp⟩ := hf.2 x
    obtain ⟨q, hq, hevalq⟩ := hg.2 x
    exact ⟨p + q, natDegree_add_le_of_degree_le hp hq, fun y => by
      simp only [hevalp, hevalq, eval_add]⟩

private theorem cellDegree_mul {f g : ℝ → ℝ → ℝ} {dx dy ex ey : ℕ}
    (hf : HasCellDegree f dx dy) (hg : HasCellDegree g ex ey) :
    HasCellDegree (fun x y => f x y * g x y) (dx + ex) (dy + ey) := by
  constructor
  · intro y
    obtain ⟨p, hp, hevalp⟩ := hf.1 y
    obtain ⟨q, hq, hevalq⟩ := hg.1 y
    exact ⟨p * q, natDegree_mul_le_of_le hp hq, fun x => by simp only [hevalp, hevalq, eval_mul]⟩
  · intro x
    obtain ⟨p, hp, hevalp⟩ := hf.2 x
    obtain ⟨q, hq, hevalq⟩ := hg.2 x
    exact ⟨p * q, natDegree_mul_le_of_le hp hq, fun y => by simp only [hevalp, hevalq, eval_mul]⟩

private theorem cellDegree_neg {f : ℝ → ℝ → ℝ} {dx dy : ℕ}
    (hf : HasCellDegree f dx dy) : HasCellDegree (fun x y => -f x y) dx dy := by
  constructor
  · intro y
    obtain ⟨p, hp, heval⟩ := hf.1 y
    exact ⟨-p, natDegree_neg_le_of_le hp, fun x => by simp only [heval, eval_neg]⟩
  · intro x
    obtain ⟨p, hp, heval⟩ := hf.2 x
    exact ⟨-p, natDegree_neg_le_of_le hp, fun y => by simp only [heval, eval_neg]⟩

/-- Pulling back a polynomial cell integrand by the two affine coordinate
maps preserves its two degree bounds. -/
theorem cell_degree_affine_pullback {f : ℝ → ℝ → ℝ} {dx dy : ℕ}
    (hf : HasCellDegree f dx dy) (x₀ hₓ y₀ hᵧ : ℝ) :
    HasCellDegree (fun x y => f (x₀ + hₓ * x) (y₀ + hᵧ * y)) dx dy := by
  have hdeg (a b : ℝ) : (C a + C b * X).natDegree ≤ 1 :=
    natDegree_add_le_of_degree_le (by simp)
      ((natDegree_C_mul_le _ _).trans (show (X : ℝ[X]).natDegree ≤ 1 by simp))
  have hcomp (p : ℝ[X]) (a b : ℝ) :
      (p.comp (C a + C b * X)).natDegree ≤ p.natDegree :=
    natDegree_comp_le.trans (by simpa only [mul_one] using Nat.mul_le_mul_left p.natDegree (hdeg a b))
  constructor
  · intro y
    obtain ⟨p, hp, heval⟩ := hf.1 (y₀ + hᵧ * y)
    exact ⟨p.comp (C x₀ + C hₓ * X), (hcomp p x₀ hₓ).trans hp, fun x => by
      simp only [heval, eval_comp, eval_add, eval_mul, eval_C, eval_X]⟩
  · intro x
    obtain ⟨p, hp, heval⟩ := hf.2 (x₀ + hₓ * x)
    exact ⟨p.comp (C y₀ + C hᵧ * X), (hcomp p y₀ hᵧ).trans hp, fun y => by
      simp only [heval, eval_comp, eval_add, eval_mul, eval_C, eval_X]⟩

private theorem polynomial_tensor_degree {ι κ : Type*} [Fintype ι] [Fintype κ]
    (c : Matrix ι κ ℝ) (a : ι → ℝ[X]) (b : κ → ℝ[X]) {dx dy : ℕ}
    (ha : ∀ i, (a i).natDegree ≤ dx) (hb : ∀ j, (b j).natDegree ≤ dy) :
    HasCellDegree (tensorField c (fun i => (a i).eval) (fun j => (b j).eval)) dx dy := by
  constructor
  · intro y
    refine ⟨∑ i, ∑ j, C (c i j * (b j).eval y) * a i, ?_, ?_⟩
    · exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
        natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_le _ _).trans (ha i)
    · intro x
      simp only [tensorField, eval_finset_sum, eval_mul, eval_C]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · intro x
    refine ⟨∑ i, ∑ j, C (c i j * (a i).eval x) * b j, ?_, ?_⟩
    · exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
        natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_le _ _).trans (hb j)
    · intro y
      simp only [tensorField, eval_finset_sum, eval_mul, eval_C]

/-- The two velocity components have degrees `(3,2)` and `(2,3)`.
Their four partial derivatives reduce the degrees in the differentiated
coordinates. The symbols are the reference-cell tensor polynomial factors. -/
theorem hermite_velocity_cell_degrees {ι κ : Type*} [Fintype ι] [Fintype κ]
    (c : Matrix ι κ ℝ) (a : ι → ℝ[X]) (b : κ → ℝ[X])
    (ha : ∀ i, (a i).natDegree ≤ 3) (hb : ∀ j, (b j).natDegree ≤ 3) :
    let a₀ := fun i => (a i).eval
    let a₁ := fun i => (a i).derivative.eval
    let a₂ := fun i => (a i).derivative.derivative.eval
    let b₀ := fun j => (b j).eval
    let b₁ := fun j => (b j).derivative.eval
    let b₂ := fun j => (b j).derivative.derivative.eval
    HasCellDegree (tensorField c a₀ b₁) 3 2 ∧
    HasCellDegree (fun x y => -tensorField c a₁ b₀ x y) 2 3 ∧
    HasCellDegree (tensorField c a₁ b₁) 2 2 ∧
    HasCellDegree (tensorField c a₀ b₂) 3 1 ∧
    HasCellDegree (fun x y => -tensorField c a₂ b₀ x y) 1 3 ∧
    HasCellDegree (fun x y => -tensorField c a₁ b₁ x y) 2 2 := by
  have ha' i : (a i).derivative.natDegree ≤ 2 :=
    (natDegree_derivative_le _).trans (Nat.sub_le_sub_right (ha i) 1)
  have ha'' i : (a i).derivative.derivative.natDegree ≤ 1 :=
    (natDegree_derivative_le _).trans (Nat.sub_le_sub_right (ha' i) 1)
  have hb' j : (b j).derivative.natDegree ≤ 2 :=
    (natDegree_derivative_le _).trans (Nat.sub_le_sub_right (hb j) 1)
  have hb'' j : (b j).derivative.derivative.natDegree ≤ 1 :=
    (natDegree_derivative_le _).trans (Nat.sub_le_sub_right (hb' j) 1)
  exact ⟨polynomial_tensor_degree c _ _ ha hb',
    cellDegree_neg (polynomial_tensor_degree c _ _ ha' hb),
    polynomial_tensor_degree c _ _ ha' hb',
    polynomial_tensor_degree c _ _ ha hb'',
    cellDegree_neg (polynomial_tensor_degree c _ _ ha'' hb),
    cellDegree_neg (polynomial_tensor_degree c _ _ ha' hb')⟩

/-- The polynomial convection integrand tested against a tensor curl has
degree at most eight in each cell coordinate. -/
theorem convection_cell_degree (u v ux uy vx vy w z : ℝ → ℝ → ℝ)
    (hu : HasCellDegree u 3 2) (hv : HasCellDegree v 2 3)
    (hux : HasCellDegree ux 2 2) (huy : HasCellDegree uy 3 1)
    (hvx : HasCellDegree vx 1 3) (hvy : HasCellDegree vy 2 2)
    (hw : HasCellDegree w 3 2) (hz : HasCellDegree z 2 3) :
    HasCellDegree (fun x y =>
      (u x y * ux x y + v x y * uy x y) * w x y +
      (u x y * vx x y + v x y * vy x y) * z x y) 8 8 := by
  have ha : HasCellDegree (fun x y => v x y * uy x y) 5 4 := cellDegree_mul hv huy
  have hb : HasCellDegree (fun x y => v x y * vy x y) 4 5 := cellDegree_mul hv hvy
  have h₁ := cellDegree_mul (cellDegree_add (cellDegree_mul hu hux) ha) hw
  have h₂ := cellDegree_mul (cellDegree_add (cellDegree_mul hu hvx) hb) hz
  exact cellDegree_add (cellDegree_weaken h₁ (by decide) (by decide))
    (cellDegree_weaken h₂ (by decide) (by decide))

/-- The mass integrand of two tensor curls has degree at most six in each
cell coordinate. -/
theorem velocity_mass_cell_degree (u v w z : ℝ → ℝ → ℝ)
    (hu : HasCellDegree u 3 2) (hv : HasCellDegree v 2 3)
    (hw : HasCellDegree w 3 2) (hz : HasCellDegree z 2 3) :
    HasCellDegree (fun x y => u x y * w x y + v x y * z x y) 6 6 :=
  cellDegree_add (cellDegree_weaken (cellDegree_mul hu hw) (by decide) (by decide))
    (cellDegree_weaken (cellDegree_mul hv hz) (by decide) (by decide))

/-- Testing the four velocity derivatives against derivatives in the same
tensor space gives a stiffness integrand of degree at most six per coordinate. -/
theorem velocity_stiffness_cell_degree (ux uy vx vy wx wy zx zy : ℝ → ℝ → ℝ)
    (hux : HasCellDegree ux 2 2) (huy : HasCellDegree uy 3 1)
    (hvx : HasCellDegree vx 1 3) (hvy : HasCellDegree vy 2 2)
    (hwx : HasCellDegree wx 2 2) (hwy : HasCellDegree wy 3 1)
    (hzx : HasCellDegree zx 1 3) (hzy : HasCellDegree zy 2 2) :
    HasCellDegree (fun x y =>
      ux x y * wx x y + uy x y * wy x y + vx x y * zx x y + vy x y * zy x y) 6 6 :=
  cellDegree_add (cellDegree_add
    (cellDegree_add (cellDegree_weaken (cellDegree_mul hux hwx) (by decide) (by decide))
      (cellDegree_weaken (cellDegree_mul huy hwy) (by decide) (by decide)))
    (cellDegree_weaken (cellDegree_mul hvx hzx) (by decide) (by decide)))
    (cellDegree_weaken (cellDegree_mul hvy hzy) (by decide) (by decide))

/-- The six-point product rule integrates any cell integrand whose coordinate
polynomials have degree at most eleven in each coordinate. -/
theorem gauss_six_cell_exact (nodes weights : Fin 6 → ℝ)
    (hroot : ∀ i, shiftedLegendreSix (nodes i) = 0)
    (hmoment : ∀ (n : ℕ), n < 6 → ∑ i, weights i * nodes i ^ n = 1 / ((n : ℝ) + 1))
    (f : ℝ → ℝ → ℝ) {dx dy : ℕ} (hf : HasCellDegree f dx dy) (hx : dx < 12) (hy : dy < 12) :
    (∑ j, ∑ i, weights i * weights j * f (nodes i) (nodes j)) =
      ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, f x y := by
  have exactX (y : ℝ) : (∑ i, weights i * f (nodes i) y) = ∫ x in (0 : ℝ)..1, f x y := by
    obtain ⟨p, hp, heval⟩ := hf.1 y
    simpa only [heval] using gauss_six_polynomial nodes weights hroot hmoment p (hp.trans_lt hx)
  have exactY (x : ℝ) : (∑ j, weights j * f x (nodes j)) = ∫ y in (0 : ℝ)..1, f x y := by
    obtain ⟨p, hp, heval⟩ := hf.2 x
    simpa only [heval] using gauss_six_polynomial nodes weights hroot hmoment p (hp.trans_lt hy)
  calc
    _ = ∑ i, weights i * (∑ j, weights j * f (nodes i) (nodes j)) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum, mul_assoc]
    _ = ∑ i, ∫ y in (0 : ℝ)..1, weights i * f (nodes i) y := by
      simp only [exactY, intervalIntegral.integral_const_mul]
    _ = _ := by
      rw [← intervalIntegral.integral_finset_sum]
      · simp_rw [exactX]
      · intro i _
        obtain ⟨p, _, heval⟩ := hf.2 (nodes i)
        simp_rw [heval]
        have hcont : Continuous p.eval :=
          continuous_iff_continuousAt.mpr fun x => (p.hasDerivAt x).continuousAt
        exact (continuous_const.mul hcont).intervalIntegrable _ _

/-- The horizontal polynomial factor in the benchmark initial streamfunction. -/
noncomputable def benchmarkInitialX : ℝ[X] :=
  C 64 * X ^ 2 * (1 - X) ^ 2 * (1 + C (1 / 2) * X)

/-- The vertical polynomial factor in the benchmark initial streamfunction. -/
noncomputable def benchmarkInitialY : ℝ[X] :=
  X ^ 2 * (1 - X) ^ 2

/-- The polynomial velocity used to start the numerical experiment. -/
noncomputable def benchmarkInitialVelocity (x y : ℝ) : ℝ × ℝ :=
  (benchmarkInitialX.eval x * benchmarkInitialY.derivative.eval y,
    -benchmarkInitialX.derivative.eval x * benchmarkInitialY.eval y)

/-- The specified streamfunction gives the two samples in the Julia initial
load, including the derivatives of the asymmetric horizontal factor. -/
theorem benchmark_initial_velocity_formula (x y : ℝ) :
    benchmarkInitialVelocity x y =
      (64 * (x ^ 2 * (1 - x) ^ 2) * (1 + x / 2) * (2 * y * (1 - y) * (1 - 2 * y)),
        -(64 * (2 * x * (1 - x) * (1 - 2 * x) * (1 + x / 2) + x ^ 2 * (1 - x) ^ 2 / 2)) *
          y ^ 2 * (1 - y) ^ 2) := by
  ext
  all_goals
    simp only [benchmarkInitialVelocity, benchmarkInitialX, benchmarkInitialY, derivative_mul,
      derivative_sq, derivative_sub, derivative_add, derivative_C, derivative_X, derivative_one,
      eval_mul, eval_add, eval_sub, eval_C, eval_pow, eval_X, eval_one, eval_zero]
    ring

/-- The benchmark initial velocity is the rotated gradient of the
specified polynomial streamfunction. -/
theorem benchmark_initial_is_curl (x y : ℝ) :
    benchmarkInitialVelocity x y =
      (deriv (fun s => benchmarkInitialX.eval x * benchmarkInitialY.eval s) y,
        -deriv (fun s => benchmarkInitialX.eval s * benchmarkInitialY.eval y) x) := by
  rw [(benchmarkInitialY.hasDerivAt y |>.const_mul _).deriv,
    (benchmarkInitialX.hasDerivAt x |>.mul_const _).deriv]
  simp only [benchmarkInitialVelocity, neg_mul]

/-- The benchmark initial velocity has zero trace on all four sides. -/
theorem benchmark_initial_zero_trace (x y : ℝ)
    (h : (x = 0 ∨ x = 1) ∨ (y = 0 ∨ y = 1)) : benchmarkInitialVelocity x y = 0 := by
  rcases h with (rfl | rfl) | (rfl | rfl) <;> rw [benchmark_initial_velocity_formula] <;> norm_num

/-- The initial polynomial velocity is exactly divergence free. -/
theorem benchmark_initial_divergence (x y : ℝ) :
    deriv (fun t => (benchmarkInitialVelocity t y).1) x +
      deriv (fun t => (benchmarkInitialVelocity x t).2) y = 0 := by
  have h₁ : deriv (fun t => (benchmarkInitialVelocity t y).1) x =
      benchmarkInitialX.derivative.eval x * benchmarkInitialY.derivative.eval y :=
    (benchmarkInitialX.hasDerivAt x |>.mul_const _).deriv
  have h₂ : deriv (fun t => (benchmarkInitialVelocity x t).2) y =
      -benchmarkInitialX.derivative.eval x * benchmarkInitialY.derivative.eval y :=
    (benchmarkInitialY.hasDerivAt y |>.const_mul _).deriv
  rw [h₁, h₂]
  ring

private theorem benchmark_degrees :
    benchmarkInitialX.natDegree ≤ 5 ∧ benchmarkInitialY.natDegree ≤ 4 := by
  have hLinear : ((1 : ℝ[X]) - X).natDegree ≤ 1 :=
    natDegree_sub_le_of_le (show (1 : ℝ[X]).natDegree ≤ 1 by simp)
      (show (X : ℝ[X]).natDegree ≤ 1 by simp)
  have hSquare : (((1 : ℝ[X]) - X) ^ 2).natDegree ≤ 2 := by
    rw [pow_two]
    exact natDegree_mul_le_of_le hLinear hLinear
  have hAffine : ((1 : ℝ[X]) + C (1 / 2) * X).natDegree ≤ 1 :=
    natDegree_add_le_of_degree_le (show (1 : ℝ[X]).natDegree ≤ 1 by simp)
      ((natDegree_C_mul_le _ _).trans (show (X : ℝ[X]).natDegree ≤ 1 by simp))
  refine ⟨?_, natDegree_mul_le_of_le (natDegree_X_pow_le 2) hSquare⟩
  unfold benchmarkInitialX
  exact natDegree_mul_le_of_le
    (natDegree_mul_le_of_le ((natDegree_C_mul_le _ _).trans (natDegree_X_pow_le 2)) hSquare)
    hAffine

private theorem separable_cell_degree (p q : ℝ[X]) {dx dy : ℕ}
    (hp : p.natDegree ≤ dx) (hq : q.natDegree ≤ dy) :
    HasCellDegree (fun x y => p.eval x * q.eval y) dx dy :=
  ⟨fun y => ⟨p * C (q.eval y), (natDegree_mul_C_le _ _).trans hp, fun x => by simp⟩,
    fun x => ⟨C (p.eval x) * q, (natDegree_C_mul_le _ _).trans hq, fun y => by simp⟩⟩

/-- The initial projection load tested against the two finite element
velocity components has degree at most eight in x and seven in y. -/
theorem benchmark_initial_load_degree (w z : ℝ → ℝ → ℝ)
    (hw : HasCellDegree w 3 2) (hz : HasCellDegree z 2 3) :
    HasCellDegree (fun x y =>
      (benchmarkInitialVelocity x y).1 * w x y + (benchmarkInitialVelocity x y).2 * z x y) 8 7 := by
  obtain ⟨hx, hy⟩ := benchmark_degrees
  have hx' : benchmarkInitialX.derivative.natDegree ≤ 4 :=
    (natDegree_derivative_le _).trans (Nat.sub_le_sub_right hx 1)
  have hy' : benchmarkInitialY.derivative.natDegree ≤ 3 :=
    (natDegree_derivative_le _).trans (Nat.sub_le_sub_right hy 1)
  have h₁ : HasCellDegree (fun x y => (benchmarkInitialVelocity x y).1) 5 3 :=
    separable_cell_degree _ _ hx hy'
  have h₂ : HasCellDegree (fun x y => (benchmarkInitialVelocity x y).2) 4 4 := by
    simpa only [benchmarkInitialVelocity, eval_neg] using
      separable_cell_degree _ _ (natDegree_neg_le_of_le hx') hy
  exact cellDegree_add (cellDegree_weaken (cellDegree_mul h₁ hw) (by decide) (by decide))
    (cellDegree_weaken (cellDegree_mul h₂ hz) (by decide) (by decide))

/-- The Gauss assembled load for the benchmark initial velocity equals
its ordinary unnormalized L² pairing with the test velocity on the unit cell. -/
theorem benchmark_initial_load_exact (nodes weights : Fin 6 → ℝ)
    (hroot : ∀ i, shiftedLegendreSix (nodes i) = 0)
    (hmoment : ∀ (n : ℕ), n < 6 → ∑ i, weights i * nodes i ^ n = 1 / ((n : ℝ) + 1))
    (w z : ℝ → ℝ → ℝ) (hw : HasCellDegree w 3 2) (hz : HasCellDegree z 2 3) :
    let f := fun x y =>
      (benchmarkInitialVelocity x y).1 * w x y + (benchmarkInitialVelocity x y).2 * z x y
    (∑ j, ∑ i, weights i * weights j * f (nodes i) (nodes j)) =
      ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, f x y :=
  gauss_six_cell_exact nodes weights hroot hmoment _
    (benchmark_initial_load_degree w z hw hz) (by decide) (by decide)

/-- The assembled initial load has exactly one L² projection in the
mass-orthonormal coordinates. Its coordinate vector is `Qᵀ *ᵥ c`. -/
theorem spectral_initial_projection {ι : Type*} [Fintype ι] [DecidableEq ι] (M Q : Matrix ι ι ℝ)
    (hM : IsUnit M) (hQ : Qᵀ * M * Q = 1) (c : ι → ℝ) (y : ι → ℝ) :
    (∀ v, massPair M v (Q *ᵥ y) = v ⬝ᵥ c) ↔ y = Qᵀ *ᵥ c := by
  refine ⟨?_, ?_⟩
  · intro h
    have he : M *ᵥ (Q *ᵥ y) = c := by
      funext i
      simpa only [massPair, single_dotProduct, one_mul] using h (Pi.single i 1)
    have hMq : M *ᵥ (Q *ᵥ (Qᵀ *ᵥ c)) = c := by
      rw [reconstruct_spectral_load M Q hM hQ, mulVec_mulVec,
        mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hM), one_mulVec]
    exact mulVec_injective_iff_isUnit.mpr (orthonormal_isUnit M Q hQ)
      (mulVec_injective_iff_isUnit.mpr hM (he.trans hMq.symm))
  · rintro rfl v
    rw [reconstruct_spectral_load M Q hM hQ, coefficient_load M hM]

/-- The interior degrees of freedom consist of a value and a slope at each
of the `m-1` interior nodes. The endpoints are clamped. -/
abbrev HermiteDOF (m : ℕ) := Fin (m - 1) × Fin 2

/-- The scalar Hermite nodal basis is linearly independent. Zero combination
forces the value coefficients to vanish by nodal evaluation and the slope
coefficients to vanish by differentiating within the interval. -/
theorem hermite_nodal_basis_independent (m : ℕ) (node : Fin (m - 1) → Icc (0 : ℝ) 1)
    (a d : HermiteDOF m → ℝ → ℝ) (scale : ℝ) (hscale : scale ≠ 0)
    (hD : ∀ i x, x ∈ Icc (0 : ℝ) 1 → HasDerivWithinAt (a i) (d i x) (Icc 0 1) x)
    (hval : ∀ i k, a i (node k) = if i = (k, 0) then 1 else 0)
    (hslope : ∀ i k, d i (node k) = if i = (k, 1) then scale else 0) :
    LinearIndependent ℝ (fun (i : HermiteDOF m) (x : Icc (0 : ℝ) 1) => a i x) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  have hzero (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : ∑ j, g j * a j x = 0 := by
    have h := congrFun hg ⟨x, hx⟩
    simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] using h
  obtain ⟨k, j⟩ := i
  fin_cases j
  · simpa only [hval, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      using hzero (node k) (node k).property
  · have h₁ : HasDerivWithinAt (fun x => ∑ j, g j * a j x)
        (∑ j, g j * d j (node k)) (Icc 0 1) (node k) :=
      HasDerivWithinAt.fun_sum (fun j _ => (hD j (node k) (node k).property).const_mul (g j))
    have h₂ : HasDerivWithinAt (fun x => ∑ j, g j * a j x) 0 (Icc 0 1) (node k) :=
      (hasDerivWithinAt_const (node k : ℝ) (Icc 0 1) (0 : ℝ)).congr
        hzero (hzero (node k) (node k).property)
    have h₃ := h₁.derivWithin (uniqueDiffOn_Icc_zero_one _ (node k).property)
    rw [h₂.derivWithin (uniqueDiffOn_Icc_zero_one _ (node k).property)] at h₃
    have hprod : g (k, 1) * scale = 0 := by
      simpa only [hslope, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] using h₃.symm
    exact (mul_eq_zero.mp hprod).resolve_right hscale

/-- The reconstructed tensor curl, as a linear map from coefficient matrices
to velocity fields on the closed square. -/
def tensorCurlMap {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a a' : ι → ℝ → ℝ) (b b' : κ → ℝ → ℝ) :
    Matrix ι κ ℝ →ₗ[ℝ] (Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 → ℝ × ℝ) where
  toFun c x y := (tensorField c a b' x y, -tensorField c a' b x y)
  map_add' c d := by
    ext x y <;> simp [tensorField, add_apply, add_mul, Finset.sum_add_distrib, add_comm]
  map_smul' r c := by
    ext x y <;>
      simp [tensorField, smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum, mul_neg]

private theorem tensor_curl_zero_coefficients {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a a' : ι → ℝ → ℝ) (b b' : κ → ℝ → ℝ)
    (ha : LinearIndependent ℝ (fun (i : ι) (x : Icc (0 : ℝ) 1) => a i x))
    (hb : LinearIndependent ℝ (fun (j : κ) (y : Icc (0 : ℝ) 1) => b j y))
    (hD : ∀ j y, y ∈ Icc (0 : ℝ) 1 → HasDerivWithinAt (b j) (b' j y) (Icc 0 1) y)
    (hclamp : ∀ j, b j 0 = 0) (c : Matrix ι κ ℝ)
    (hz : tensorCurlMap a a' b b' c = 0) : c = 0 := by
  let coeff := fun (x : ℝ) j => ∑ i, c i j * a i x
  have hderiv_zero (x y : Icc (0 : ℝ) 1) : ∑ j, coeff x j * b' j y = 0 := by
    have hu : tensorField c a b' x y = 0 := congrArg (fun g => (g x y).1) hz
    simp only [tensorField] at hu
    simp only [coeff, Finset.sum_mul]
    rwa [Finset.sum_comm]
  have hcoeff (x : Icc (0 : ℝ) 1) (j : κ) : coeff x j = 0 := by
    apply Fintype.linearIndependent_iff.mp hb (coeff x) _ j
    funext y
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    let f := fun t : ℝ => ∑ k, coeff x k * b k t
    have hfd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        HasDerivWithinAt f 0 (Icc 0 1) t := by
      have he : HasDerivWithinAt f (∑ k, coeff x k * b' k t) (Icc 0 1) t :=
        HasDerivWithinAt.fun_sum
        (fun k _ => (hD k t ht).const_mul (coeff x k))
      rwa [hderiv_zero x ⟨t, ht⟩] at he
    have hbnd := norm_image_sub_le_of_norm_deriv_le_segment' hfd
      (f' := fun _ => (0 : ℝ)) (C := 0) (by simp) y.val y.property
    have hf0 : f 0 = 0 := by simp [f, hclamp]
    have hnorm : ‖f y.val‖ ≤ 0 := by simpa only [hf0, sub_zero, zero_mul] using hbnd
    exact norm_le_zero_iff.mp hnorm
  ext i j
  apply Fintype.linearIndependent_iff.mp ha (fun i => c i j) _ i
  funext x
  simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] using hcoeff x j

/-- The curl has trivial kernel on the clamped nodal tensor space. Therefore
its velocity range has dimension `4 * (m - 1)^2`. -/
theorem clamped_hermite_curl_dimension (m : ℕ) (node : Fin (m - 1) → Icc (0 : ℝ) 1)
    (a d : HermiteDOF m → ℝ → ℝ) (scale : ℝ) (hscale : scale ≠ 0)
    (hD : ∀ i x, x ∈ Icc (0 : ℝ) 1 → HasDerivWithinAt (a i) (d i x) (Icc 0 1) x)
    (hval : ∀ i k, a i (node k) = if i = (k, 0) then 1 else 0)
    (hslope : ∀ i k, d i (node k) = if i = (k, 1) then scale else 0)
    (hclamp : ∀ i, a i 0 = 0) :
    Module.finrank ℝ (LinearMap.range (tensorCurlMap a d a d)) = 4 * (m - 1) ^ 2 := by
  have hb := hermite_nodal_basis_independent m node a d scale hscale hD hval hslope
  have hinj : Function.Injective (tensorCurlMap a d a d) := by
    intro c c' h
    have hz : tensorCurlMap a d a d (c - c') = 0 := by rw [map_sub, h, sub_self]
    exact sub_eq_zero.mp (tensor_curl_zero_coefficients a d a d hb hb hD hclamp _ hz)
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_matrix]
  simp only [HermiteDOF, Fintype.card_prod, Fintype.card_fin, Module.finrank_self, mul_one]
  ring

private noncomputable def uniformGrid (m i : ℕ) : ℝ := (i : ℝ) / (m : ℝ)

private theorem uniformGrid_strict {m : ℕ} (hm : 0 < m) : StrictMono (uniformGrid m) :=
  fun _ _ hij => div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) (Nat.cast_pos.mpr hm)

private noncomputable def uniformHermitePiece (m i : ℕ) (value slope : ℕ → ℝ) : ℝ[X] :=
  (∑ k, C (![value i, slope i, value (i + 1), slope (i + 1)] k) * hermiteBasis k).comp
    (C (m : ℝ) * X - C (i : ℝ))

private theorem uniformHermitePiece_jets (m i : ℕ) (hm : 0 < m) (value slope : ℕ → ℝ) :
    let p := uniformHermitePiece m i value slope
    p.eval (uniformGrid m i) = value i ∧ p.eval (uniformGrid m (i + 1)) = value (i + 1) ∧
      p.derivative.eval (uniformGrid m i) = (m : ℝ) * slope i ∧
      p.derivative.eval (uniformGrid m (i + 1)) = (m : ℝ) * slope (i + 1) := by
  let q : ℝ[X] := ∑ k, C (![value i, slope i, value (i + 1), slope (i + 1)] k) * hermiteBasis k
  let affine : ℝ[X] := C (m : ℝ) * X - C (i : ℝ)
  have hm' : (m : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hm)
  have h₀ : affine.eval (uniformGrid m i) = 0 := by
    simp only [affine, uniformGrid, eval_sub, eval_mul, eval_C, eval_X]
    field_simp
    ring
  have h₁ : affine.eval (uniformGrid m (i + 1)) = 1 := by
    simp only [affine, uniformGrid, eval_sub, eval_mul, eval_C, eval_X, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  have hD : affine.derivative = C (m : ℝ) := by simp [affine, derivative_mul]
  have hj := hermite_endpoint_data ![value i, slope i, value (i + 1), slope (i + 1)]
  change q.eval 0 = value i ∧ q.derivative.eval 0 = slope i ∧
    q.eval 1 = value (i + 1) ∧ q.derivative.eval 1 = slope (i + 1) at hj
  change (q.comp affine).eval (uniformGrid m i) = value i ∧
    (q.comp affine).eval (uniformGrid m (i + 1)) = value (i + 1) ∧
    (q.comp affine).derivative.eval (uniformGrid m i) = (m : ℝ) * slope i ∧
    (q.comp affine).derivative.eval (uniformGrid m (i + 1)) = (m : ℝ) * slope (i + 1)
  simp only [eval_comp, derivative_comp, eval_mul, hD, eval_C, h₀, h₁, hj.1, hj.2.1,
    hj.2.2.1, hj.2.2.2, mul_comm, and_self]

private noncomputable def joinedPolynomial (m : ℕ) (node : ℕ → ℝ) (p : ℕ → ℝ[X]) (x : ℝ) : ℝ :=
  if x = node 0 then (p 0).eval x
  else ∑ i ∈ Finset.range m, (Ioc (node i) (node (i + 1))).indicator (p i).eval x

private theorem joinedPolynomial_on_half_open (m : ℕ) (node : ℕ → ℝ) (hnode : Monotone node)
    (p : ℕ → ℝ[X]) {i : ℕ} (hi : i < m) {x : ℝ} (hx : x ∈ Ioc (node i) (node (i + 1))) :
    joinedPolynomial m node p x = (p i).eval x := by
  have hx₀ : x ≠ node 0 := ne_of_gt ((hnode i.zero_le).trans_lt hx.1)
  rw [joinedPolynomial, if_neg hx₀, Finset.sum_eq_single i, indicator_of_mem hx]
  · intro j _ hj
    apply indicator_of_notMem
    intro h
    rcases lt_or_gt_of_ne hj with hjl | hjg
    · exact (not_lt_of_ge (h.2.trans (hnode hjl))) hx.1
    · exact (not_lt_of_ge (hx.2.trans (hnode hjg))) h.1
  · exact fun h => (h (Finset.mem_range.mpr hi)).elim

private theorem joinedPolynomial_on_closed (m : ℕ) (node : ℕ → ℝ) (hnode : StrictMono node)
    (p : ℕ → ℝ[X]) (hjoin : ∀ i, i + 1 < m → (p i).eval (node (i + 1)) = (p (i + 1)).eval (node (i + 1)))
    (i : ℕ) (hi : i < m) :
    EqOn (joinedPolynomial m node p) (p i).eval (Icc (node i) (node (i + 1))) := by
  intro x hx
  rcases lt_or_eq_of_le hx.1 with h | h
  · exact joinedPolynomial_on_half_open m node hnode.monotone p hi ⟨h, hx.2⟩
  · subst x
    cases i with
    | zero => simp [joinedPolynomial]
    | succ i =>
      exact (joinedPolynomial_on_half_open m node hnode.monotone p (Nat.lt_of_succ_lt hi)
        ⟨hnode (Nat.lt_succ_self _), le_rfl⟩).trans (hjoin i hi)

private noncomputable def uniformHermiteCardinalPiece (m : ℕ) (i : HermiteDOF m) (k : ℕ) : ℝ[X] :=
  uniformHermitePiece m k
    (fun j => if i.1.val + 1 = j ∧ i.2 = 0 then 1 else 0)
    (fun j => if i.1.val + 1 = j ∧ i.2 = 1 then 1 else 0)

private theorem uniformHermiteCardinalPiece_at_nodes {m : ℕ} (hm : 0 < m) (i : HermiteDOF m)
    (k : ℕ) :
    let p := uniformHermiteCardinalPiece m i k
    let value := fun j => if i.1.val + 1 = j ∧ i.2 = 0 then (1 : ℝ) else 0
    let slope := fun j => if i.1.val + 1 = j ∧ i.2 = 1 then (1 : ℝ) else 0
    p.eval (uniformGrid m k) = value k ∧ p.eval (uniformGrid m (k + 1)) = value (k + 1) ∧
      p.derivative.eval (uniformGrid m k) = (m : ℝ) * slope k ∧
      p.derivative.eval (uniformGrid m (k + 1)) = (m : ℝ) * slope (k + 1) :=
  uniformHermitePiece_jets m k hm _ _

private noncomputable def uniformHermiteValue (m : ℕ) (i : HermiteDOF m) : ℝ → ℝ :=
  joinedPolynomial m (uniformGrid m) (uniformHermiteCardinalPiece m i)

private noncomputable def uniformHermiteSlope (m : ℕ) (i : HermiteDOF m) : ℝ → ℝ :=
  joinedPolynomial m (uniformGrid m) (fun k => (uniformHermiteCardinalPiece m i k).derivative)

private theorem uniformHermite_closed_pieces {m : ℕ} (hm : 0 < m)
    (i : HermiteDOF m) :
    (∀ k < m, EqOn (uniformHermiteValue m i) (uniformHermiteCardinalPiece m i k).eval
      (Icc (uniformGrid m k) (uniformGrid m (k + 1)))) ∧
    (∀ k < m, EqOn (uniformHermiteSlope m i) (uniformHermiteCardinalPiece m i k).derivative.eval
      (Icc (uniformGrid m k) (uniformGrid m (k + 1)))) := by
  refine ⟨joinedPolynomial_on_closed m _ (uniformGrid_strict hm) _ ?_,
    joinedPolynomial_on_closed m _ (uniformGrid_strict hm) _ ?_⟩
  · intro k _
    exact (uniformHermiteCardinalPiece_at_nodes hm i k).2.1.trans
      (uniformHermiteCardinalPiece_at_nodes hm i (k + 1)).1.symm
  · intro k _
    exact (uniformHermiteCardinalPiece_at_nodes hm i k).2.2.2.trans
      (uniformHermiteCardinalPiece_at_nodes hm i (k + 1)).2.2.1.symm

private theorem uniformGrid_start (m : ℕ) : uniformGrid m 0 = 0 := by simp [uniformGrid]

private theorem uniformGrid_finish {m : ℕ} (hm : 0 < m) : uniformGrid m m = 1 := by
  simp [uniformGrid, ne_of_gt (Nat.cast_pos.mpr hm : (0 : ℝ) < m)]

private theorem uniformHermite_clamped {m : ℕ} (hm : 0 < m) (i : HermiteDOF m) :
    (uniformHermiteValue m i 0 = 0 ∧ uniformHermiteSlope m i 0 = 0) ∧
      (uniformHermiteValue m i 1 = 0 ∧ uniformHermiteSlope m i 1 = 0) := by
  obtain ⟨hV, hD⟩ := uniformHermite_closed_pieces hm i
  have hgrid := (uniformGrid_strict hm).monotone
  have hx₀ : uniformGrid m 0 ∈ Icc (uniformGrid m 0) (uniformGrid m (0 + 1)) :=
    ⟨le_rfl, hgrid (Nat.zero_le _)⟩
  have hx₁ : uniformGrid m ((m - 1) + 1) ∈
      Icc (uniformGrid m (m - 1)) (uniformGrid m ((m - 1) + 1)) :=
    ⟨hgrid (Nat.le_succ _), le_rfl⟩
  have hi : i.1.val + 1 ≠ (m - 1) + 1 := by omega
  have hlast : m - 1 < m := by omega
  have hfinish : uniformGrid m ((m - 1) + 1) = 1 := by
    rw [show (m - 1) + 1 = m by omega, uniformGrid_finish hm]
  have h₀ := uniformHermiteCardinalPiece_at_nodes hm i 0
  have h₁ := uniformHermiteCardinalPiece_at_nodes hm i (m - 1)
  have hV₀ : (uniformHermiteCardinalPiece m i 0).eval (uniformGrid m 0) = 0 := by
    rw [h₀.1]
    simp
  have hD₀ : (uniformHermiteCardinalPiece m i 0).derivative.eval (uniformGrid m 0) = 0 := by
    rw [h₀.2.2.1]
    simp
  have hV₁ : (uniformHermiteCardinalPiece m i (m - 1)).eval (uniformGrid m ((m - 1) + 1)) = 0 := by
    rw [h₁.2.1]
    simp only [hi, false_and, if_false]
  have hD₁ : (uniformHermiteCardinalPiece m i (m - 1)).derivative.eval
      (uniformGrid m ((m - 1) + 1)) = 0 := by
    rw [h₁.2.2.2]
    simp only [hi, false_and, if_false, mul_zero]
  exact ⟨⟨by simpa only [uniformGrid_start] using (hV 0 hm hx₀).trans hV₀,
      by simpa only [uniformGrid_start] using (hD 0 hm hx₀).trans hD₀⟩,
    ⟨by simpa only [hfinish] using (hV (m - 1) hlast hx₁).trans hV₁,
      by simpa only [hfinish] using (hD (m - 1) hlast hx₁).trans hD₁⟩⟩

private theorem hermite_dof_eq {m : ℕ} (i : HermiteDOF m) (k : Fin (m - 1)) (b : Fin 2) :
    (i.1.val + 1 = k.val + 1 ∧ i.2 = b) ↔ i = (k, b) := by
  constructor
  · rintro ⟨h₁, h₂⟩
    exact Prod.ext (Fin.ext (Nat.succ.inj h₁)) h₂
  · rintro rfl
    exact ⟨rfl, rfl⟩

private theorem uniformHermite_cardinal {m : ℕ} (hm : 0 < m)
    (i : HermiteDOF m) (k : Fin (m - 1)) :
    uniformHermiteValue m i (uniformGrid m (k.val + 1)) = (if i = (k, 0) then 1 else 0) ∧
    uniformHermiteSlope m i (uniformGrid m (k.val + 1)) =
      (if i = (k, 1) then (m : ℝ) else 0) := by
  have hk : k.val + 1 < m := by omega
  have hx : uniformGrid m (k.val + 1) ∈
      Icc (uniformGrid m (k.val + 1)) (uniformGrid m (k.val + 1 + 1)) :=
    ⟨le_rfl, (uniformGrid_strict hm).monotone (Nat.le_succ _)⟩
  constructor
  · rw [(uniformHermite_closed_pieces hm i).1 _ hk hx]
    change (uniformHermiteCardinalPiece m i (k.val + 1)).eval (uniformGrid m (k.val + 1)) = _
    rw [(uniformHermiteCardinalPiece_at_nodes hm i (k.val + 1)).1]
    simp only [hermite_dof_eq i k 0]
  · rw [(uniformHermite_closed_pieces hm i).2 _ hk hx]
    change (uniformHermiteCardinalPiece m i (k.val + 1)).derivative.eval (uniformGrid m (k.val + 1)) = _
    rw [(uniformHermiteCardinalPiece_at_nodes hm i (k.val + 1)).2.2.1]
    simp only [hermite_dof_eq i k 1, mul_ite, mul_one, mul_zero]

private theorem tensorField_cardinal {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (c : Matrix ι κ ℝ) (a : ι → ℝ → ℝ) (b : κ → ℝ → ℝ)
    (x y A B : ℝ) (i₀ : ι) (j₀ : κ)
    (ha : ∀ i, a i x = if i = i₀ then A else 0)
    (hb : ∀ j, b j y = if j = j₀ then B else 0) :
    tensorField c a b x y = c i₀ j₀ * A * B := by
  unfold tensorField
  rw [Finset.sum_eq_single i₀]
  · rw [Finset.sum_eq_single j₀]
    · simp only [ha i₀, hb j₀, if_true]
    · intro j _ hj
      rw [hb, if_neg hj, mul_zero]
    · simp
  · intro i _ hi
    simp only [ha i, if_neg hi, mul_zero, zero_mul, Finset.sum_const_zero]
  · simp

/-- Assemble the clamped bicubic interpolant from the four interior
vertex data. The mixed derivative data may be incident-edge averages.
Reference slopes are scaled by the cell width in each differentiated
coordinate. Boundary vertex data are zero in the clamped basis. -/
noncomputable def uniformHermiteInterpolationCoefficients (m : ℕ)
    (value dx dy dxy : Fin (m - 1) → Fin (m - 1) → ℝ) :
    Matrix (HermiteDOF m) (HermiteDOF m) ℝ :=
  fun i j => if i.2 = 0 then
    if j.2 = 0 then value i.1 j.1 else dy i.1 j.1 / m
  else
    if j.2 = 0 then dx i.1 j.1 / m else dxy i.1 j.1 / (m : ℝ) ^ 2

/-- The assembled bicubic interpolant recovers the four prescribed
physical-coordinate jets at every interior vertex. -/
theorem uniformHermite_interpolation_jets {m : ℕ} (hm : 0 < m)
    (value dx dy dxy : Fin (m - 1) → Fin (m - 1) → ℝ) (i j : Fin (m - 1)) :
    let c := uniformHermiteInterpolationCoefficients m value dx dy dxy
    let a := uniformHermiteValue m
    let d := uniformHermiteSlope m
    let x := uniformGrid m (i.val + 1)
    let y := uniformGrid m (j.val + 1)
    tensorField c a a x y = value i j ∧ tensorField c d a x y = dx i j ∧
      tensorField c a d x y = dy i j ∧ tensorField c d d x y = dxy i j := by
  intro c a d x y
  have hm₀ : (m : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hm)
  have hx₀ (k : HermiteDOF m) := (uniformHermite_cardinal hm k i).1
  have hx₁ (k : HermiteDOF m) := (uniformHermite_cardinal hm k i).2
  have hy₀ (k : HermiteDOF m) := (uniformHermite_cardinal hm k j).1
  have hy₁ (k : HermiteDOF m) := (uniformHermite_cardinal hm k j).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [tensorField_cardinal c a a x y 1 1 (i, 0) (j, 0) hx₀ hy₀]
    simp [c, uniformHermiteInterpolationCoefficients]
  · rw [tensorField_cardinal c d a x y m 1 (i, 1) (j, 0) hx₁ hy₀]
    simp [c, uniformHermiteInterpolationCoefficients, hm₀]
  · rw [tensorField_cardinal c a d x y 1 m (i, 0) (j, 1) hx₀ hy₁]
    simp [c, uniformHermiteInterpolationCoefficients, hm₀]
  · rw [tensorField_cardinal c d d x y m m (i, 1) (j, 1) hx₁ hy₁]
    simp only [c, uniformHermiteInterpolationCoefficients, Fin.isValue,
      show (1 : Fin 2) ≠ 0 by decide, if_false]
    field_simp

/-- The reference bicubic interpolant reproduces every quadratic
polynomial. An incident-edge average of a quadratic's mixed derivative
returns its constant value, so this is the reproduction property for
the edge-average data as well as for the classical vertex data. -/
theorem hermite_reference_reproduces_quadratic
    (a b c d e f : ℝ) (x y : ℝ) :
    let p := fun x y : ℝ => a + b * x + c * y + d * x ^ 2 + e * x * y + f * y ^ 2
    let px := fun x y : ℝ => b + 2 * d * x + e * y
    let py := fun x y : ℝ => c + e * x + 2 * f * y
    let coeff : Matrix (Fin 4) (Fin 4) ℝ :=
      ![![p 0 0, py 0 0, p 0 1, py 0 1], ![px 0 0, e, px 0 1, e],
        ![p 1 0, py 1 0, p 1 1, py 1 1], ![px 1 0, e, px 1 1, e]]
    tensorField coeff (fun i => (hermiteBasis i).eval) (fun i => (hermiteBasis i).eval) x y =
      p x y := by
  norm_num [tensorField, Fin.sum_univ_succ, hermiteBasis]
  ring

/-- The velocity space reconstructed from the tensor products of the
clamped uniform-grid Hermite basis. -/
noncomputable def uniformHermiteVelocitySpace (m : ℕ) :
    Submodule ℝ (Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 → ℝ × ℝ) :=
  LinearMap.range (tensorCurlMap (uniformHermiteValue m) (uniformHermiteSlope m)
    (uniformHermiteValue m) (uniformHermiteSlope m))

instance (m : ℕ) : FiniteDimensional ℝ (uniformHermiteVelocitySpace m) := by
  unfold uniformHermiteVelocitySpace
  exact LinearMap.finiteDimensional_range _

/-- The rotated gradient of the clamped Hermite interpolant belongs to
the same finite element space used by the numerical discretization. -/
theorem uniformHermite_interpolant_curl_mem (m : ℕ) (c : Matrix (HermiteDOF m) (HermiteDOF m) ℝ) :
    tensorCurlMap (uniformHermiteValue m) (uniformHermiteSlope m)
      (uniformHermiteValue m) (uniformHermiteSlope m) c ∈ uniformHermiteVelocitySpace m :=
  ⟨c, rfl⟩

/-- Return the rotated gradient of a clamped Hermite interpolant in the
conforming velocity space, given its dimensionless nodal coefficients. -/
noncomputable def uniformHermiteInterpolantCurl (m : ℕ)
    (c : Matrix (HermiteDOF m) (HermiteDOF m) ℝ) : uniformHermiteVelocitySpace m :=
  ⟨_, uniformHermite_interpolant_curl_mem m c⟩

/-- The uniform-grid clamped Hermite space reconstructed by the numerical
experiment has exactly `4 * (m - 1)^2` independent velocity coefficients. -/
theorem uniformHermiteVelocitySpace_dimension (m : ℕ) (hm : 0 < m) :
    Module.finrank ℝ (uniformHermiteVelocitySpace m) = 4 * (m - 1) ^ 2 := by
  have hgrid := uniformGrid_strict hm
  have hs := uniformGrid_start m
  have he := uniformGrid_finish hm
  have hx (k : Fin (m - 1)) : k.val + 1 < m := by omega
  let node := fun k : Fin (m - 1) =>
    (⟨uniformGrid m (k.val + 1), hs ▸ he ▸
      ⟨hgrid.monotone k.val.succ.zero_le, hgrid.monotone (hx k).le⟩⟩ : Icc (0 : ℝ) 1)
  unfold uniformHermiteVelocitySpace
  refine clamped_hermite_curl_dimension m node _ _ m (ne_of_gt (Nat.cast_pos.mpr hm)) ?_ ?_ ?_ ?_
  · intro i x hxi
    have h := (piecewise_polynomial_c1 m _ hgrid.monotone _ _ _
      (uniformHermite_closed_pieces hm i).1 (uniformHermite_closed_pieces hm i).2).2 x
    simpa only [hs, he] using h
  · intro i k
    exact (uniformHermite_cardinal hm i k).1
  · intro i k
    exact (uniformHermite_cardinal hm i k).2
  · intro i
    exact (uniformHermite_clamped hm i).1.1

/-- Every field in the reconstructed velocity range, including the spectral
initial projection, has continuous zero traces and square-integrable broken
weak gradients with zero divergence. -/
theorem uniformHermiteVelocitySpace_conforming (m : ℕ) (hm : 0 < m)
    {v : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 → ℝ × ℝ} (hv : v ∈ uniformHermiteVelocitySpace m) :
    ∃ u w ux uy wx wy : ℝ × ℝ → ℝ,
      (∀ x y, v x y = (u (x, y), w (x, y))) ∧
      ConformingSquareComponent u ux uy ∧ ConformingSquareComponent w wx wy ∧
      ∀ p, ux p + wy p = 0 := by
  obtain ⟨c, rfl⟩ := hv
  let a := uniformHermiteValue m
  let d := uniformHermiteSlope m
  let d₂ := fun i => brokenDerivative m (uniformGrid m)
    (fun k => (uniformHermiteCardinalPiece m i k).derivative)
  have hweak (i : HermiteDOF m) :
      ZeroTraceIntervalGradient (a i) (d i) ∧ ZeroTraceIntervalGradient (d i) (d₂ i) :=
    clamped_spline_first_second m _ (uniformGrid_strict hm).monotone
      (uniformGrid_start m) (uniformGrid_finish hm) _ _ _
      (uniformHermite_closed_pieces hm i).1 (uniformHermite_closed_pieces hm i).2
      (uniformHermite_clamped hm i).1 (uniformHermite_clamped hm i).2
  exact ⟨_, _, _, _, _, _, fun _ _ => rfl,
    conforming_curl_tensor c a d d₂ a d d₂
      (fun i => (hweak i).1) (fun i => (hweak i).2) (fun i => (hweak i).1) (fun i => (hweak i).2)⟩

end LRISAV.Coordinates
