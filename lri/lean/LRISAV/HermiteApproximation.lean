import LRISAV.CoordinatesNumerics
import LRISAV.FiniteElement
import Mathlib.Order.Interval.Finset.Nat

/-!
# Approximation by the uniform clamped Hermite space

Linear reproduction and local Sobolev bounds reduce the interpolation error
to polynomial approximation on the vertex patches. Squaring and summing the
local estimates uses only the bounded overlap of those patches. The physical
realization, the local Sobolev trace and interpolation estimates, and the
cellwise identities for the physical Sobolev norms enter explicitly.
-/

namespace LRISAV.FiniteElement

open LRISAV.Coordinates
open scoped BigOperators

/-- The incident-edge average preserves a constant mixed derivative.
This gives the mixed data in the quadratic reproduction identity. -/
theorem edge_average_constant (a b c : ℝ) (hab : a < b) :
    (∫ _ in a..b, c) / (b - a) = c := by
  rw [intervalIntegral.integral_const, smul_eq_mul]
  exact mul_div_cancel_left₀ _ (sub_ne_zero.mpr hab.ne')

/-- A stable local interpolation error map that vanishes on the polynomial
subspace inherits the local approximation estimate on that subspace.
For Hermite interpolation, the local stability constants come from the
scaled vertex and edge-trace functionals. Use the unrestricted cell
interpolant for polynomial reproduction. Applied to a clamped field, its
boundary data already vanish. -/
theorem local_interpolation_from_reproduction
    {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (err : F →ₗ[ℝ] E) (poly : Submodule ℝ F) (q : F → ℝ)
    {Cstable Capprox h : ℝ} (hstable : 0 ≤ Cstable)
    (bound : ∀ f, ‖err f‖ ≤ Cstable * ‖f‖)
    (reproduction : ∀ p ∈ poly, err p = 0)
    (localApproximation : ∀ f : F, ∃ p : poly, ‖f - (p : F)‖ ≤ Capprox * h * q f)
    (f : F) : ‖err f‖ ≤ Cstable * Capprox * h * q f := by
  obtain ⟨p, hp⟩ := localApproximation f
  calc
    _ = ‖err (f - p)‖ := by rw [map_sub, reproduction _ p.property, sub_zero]
    _ ≤ Cstable * ‖f - p‖ := bound _
    _ ≤ Cstable * (Capprox * h * q f) := mul_le_mul_of_nonneg_left hp hstable
    _ = _ := by ring

private def adjacentSquareCells {m : ℕ} (x y : Fin m × Fin m) : Prop :=
  x.1.val ≤ y.1.val + 1 ∧ y.1.val ≤ x.1.val + 1 ∧
  x.2.val ≤ y.2.val + 1 ∧ y.2.val ≤ x.2.val + 1

/-- The patch of a square cell consists of cells sharing an edge or a
vertex and the cell itself. The boundary truncates the patch. -/
noncomputable def squareVertexPatch {m : ℕ} (x : Fin m × Fin m) : Finset (Fin m × Fin m) := by
  classical
  exact Finset.univ.filter (adjacentSquareCells x)

private theorem adjacent_square_cells_symm {m : ℕ} (x y : Fin m × Fin m) :
    adjacentSquareCells x y ↔ adjacentSquareCells y x := by
  unfold adjacentSquareCells
  constructor <;> rintro ⟨h₁,h₂,h₃,h₄⟩ <;> exact ⟨h₂,h₁,h₄,h₃⟩

private theorem squareVertexPatch_card {m : ℕ} (x : Fin m × Fin m) :
    (squareVertexPatch x).card ≤ 9 := by
  classical
  let s := Finset.Icc (x.1.val - 1) (x.1.val + 1) ×ˢ Finset.Icc (x.2.val - 1) (x.2.val + 1)
  have h : (squareVertexPatch x).card ≤ s.card := by
    apply Finset.card_le_card_of_injOn (fun y : Fin m × Fin m => (y.1.val,y.2.val))
    · intro y hy
      change y ∈ squareVertexPatch x at hy
      simp only [squareVertexPatch, Finset.mem_filter, Finset.mem_univ, true_and,
        adjacentSquareCells] at hy
      change (y.1.val,y.2.val) ∈ s
      dsimp only [s]
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      omega
    · intro a _ b _ hab
      exact Prod.ext (Fin.ext (congrArg Prod.fst hab)) (Fin.ext (congrArg Prod.snd hab))
  apply h.trans
  dsimp only [s]
  rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc]
  exact Nat.mul_le_mul (by omega : x.1.val + 1 + 1 - (x.1.val - 1) ≤ 3)
    (by omega : x.2.val + 1 + 1 - (x.2.val - 1) ≤ 3)

private theorem squareVertexPatch_overlap {m : ℕ} (q : Fin m × Fin m → ℝ)
    (hq : ∀ y, 0 ≤ q y) :
    (∑ x, ∑ y ∈ squareVertexPatch x, q y) ≤ 9 * ∑ y, q y := by
  classical
  calc
    _ = ∑ x, ∑ y, if adjacentSquareCells x y then q y else 0 := by
      simp only [squareVertexPatch, Finset.sum_filter]
    _ = ∑ y, ∑ x, if adjacentSquareCells y x then q y else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro x _
      rw [adjacent_square_cells_symm x y]
    _ = ∑ y, (squareVertexPatch y).card * q y := by
      simp only [squareVertexPatch, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_right (by exact_mod_cast squareVertexPatch_card y) (hq y)

/-- The first-order energy approximation of the Hermite velocity space
follows from its local interpolation estimates and the rotated-gradient
realization. The local estimates describe the error between the target
and the interpolant with the edge-averaged mixed derivative. The squared
cell seminorms sum to the energy error and the third-order streamfunction
seminorm. Their patches have overlap at most nine. -/
theorem hermite_energy_approximation_from_cells
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (m : ℕ) (realize : uniformHermiteVelocitySpace m →ₗ[ℝ] V)
    (v : V) (vh : uniformHermiteVelocitySpace m)
    (cellError cellRegularity : Fin m × Fin m → ℝ)
    {Cloc h q : ℝ} (hCloc : 0 ≤ Cloc) (hh : 0 ≤ h) (hq : 0 ≤ q)
    (regularity_nonneg : ∀ x, 0 ≤ cellRegularity x)
    (localBound : ∀ x, cellError x ≤ (Cloc * h) ^ 2 *
      ∑ y ∈ squareVertexPatch x, cellRegularity y)
    (energy : ‖v - realize vh‖ ^ 2 ≤ ∑ x, cellError x)
    (regularity : (∑ x, cellRegularity x) ≤ q ^ 2) :
    ∃ w : LinearMap.range realize, ‖v - w‖ ≤ (3 * Cloc) * h * q := by
  refine ⟨⟨realize vh, vh, rfl⟩, ?_⟩
  change ‖v - realize vh‖ ≤ _
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  calc
    _ ≤ ∑ x, cellError x := energy
    _ ≤ ∑ x, (Cloc * h) ^ 2 * ∑ y ∈ squareVertexPatch x, cellRegularity y :=
      Finset.sum_le_sum fun x _ => localBound x
    _ = (Cloc * h) ^ 2 * ∑ x, ∑ y ∈ squareVertexPatch x, cellRegularity y := by
      rw [Finset.mul_sum]
    _ ≤ (Cloc * h) ^ 2 * (9 * ∑ x, cellRegularity x) :=
      mul_le_mul_of_nonneg_left (squareVertexPatch_overlap cellRegularity regularity_nonneg) (sq_nonneg _)
    _ ≤ (Cloc * h) ^ 2 * (9 * q ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left regularity (by norm_num)) (sq_nonneg _)
    _ = _ := by ring

/-- The cell estimates for the Hermite interpolant supply the energy
approximation field of `DirichletFEMesh`. The linear realization embeds
the concrete coordinate space in the solenoidal energy Hilbert space.
The graph regularity bound on the streamfunction's third derivatives
and the local interpolation estimates are physical inputs. -/
theorem hermite_stokes_energy_approximation
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (J : V →L[ℝ] H) (m : ℕ) (realize : uniformHermiteVelocitySpace m →ₗ[ℝ] V)
    (coeff : H → Matrix (HermiteDOF m) (HermiteDOF m) ℝ)
    (cellError cellRegularity : H → Fin m × Fin m → ℝ) (q : V → ℝ)
    {Cloc h : ℝ} (hCloc : 0 ≤ Cloc) (hh : 0 ≤ h)
    (hq : ∀ f, 0 ≤ q (J.adjoint f))
    (regularity_nonneg : ∀ f x, 0 ≤ cellRegularity f x)
    (localBound : ∀ f x, cellError f x ≤ (Cloc * h) ^ 2 *
      ∑ y ∈ squareVertexPatch x, cellRegularity f y)
    (energy : ∀ f, ‖J.adjoint f - realize (uniformHermiteInterpolantCurl m (coeff f))‖ ^ 2 ≤
      ∑ x, cellError f x)
    (regularity : ∀ f, (∑ x, cellRegularity f x) ≤ q (J.adjoint f) ^ 2) :
    ∀ f, ∃ w : LinearMap.range realize, ‖J.adjoint f - w‖ ≤ (3 * Cloc) * h * q (J.adjoint f) :=
  fun f => hermite_energy_approximation_from_cells m realize (J.adjoint f)
    (uniformHermiteInterpolantCurl m (coeff f)) (cellError f) (cellRegularity f)
    hCloc hh (hq f) (regularity_nonneg f) (localBound f) (energy f) (regularity f)

end LRISAV.FiniteElement
