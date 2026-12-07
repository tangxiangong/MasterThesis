import LRISAV.Step
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Ring

/-!
# Finite element assembly and spectral coordinates

This module checks the real-arithmetic identities used by the Dirichlet
streamfunction experiment and its mass-orthonormal SAV implementation.
-/

namespace LRISAV.Coordinates

open Matrix
open scoped BigOperators Matrix Kronecker

section MatrixCoordinates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Pair coefficient vectors `x,y` using the matrix `M` of the velocity mass form. -/
def massPair (M : Matrix ι ι ℝ) (x y : ι → ℝ) : ℝ :=
  x ⬝ᵥ (M *ᵥ y)

omit [DecidableEq ι] in
private theorem transpose_pair (Q : Matrix ι ι ℝ) (x y : ι → ℝ) :
    (Q *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Qᵀ *ᵥ y) := by
  rw [dotProduct_comm (Q *ᵥ x), dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]

omit [DecidableEq ι] in
/-- The matrix of the same bilinear form after both vectors are expressed in the
columns of `Q` is `Qᵀ * M * Q`. -/
theorem massPair_transform (M Q : Matrix ι ι ℝ) (x y : ι → ℝ) :
    massPair M (Q *ᵥ x) (Q *ᵥ y) = massPair (Qᵀ * M * Q) x y := by
  simp only [massPair, transpose_pair, mulVec_mulVec, Matrix.mul_assoc]

/-- The mass-orthonormality equation gives the ordinary dot product exactly
for two spectral-coordinate vectors. -/
theorem massPair_orthonormal (M Q : Matrix ι ι ℝ) (hQ : Qᵀ * M * Q = 1) (x y : ι → ℝ) :
    massPair M (Q *ᵥ x) (Q *ᵥ y) = x ⬝ᵥ y := by
  rw [massPair_transform, hQ, massPair, one_mulVec]

/-- A square matrix of mass-orthonormal columns is invertible. -/
theorem orthonormal_isUnit (M Q : Matrix ι ι ℝ) (hQ : Qᵀ * M * Q = 1) :
    IsUnit Q :=
  Matrix.isUnit_of_left_inverse hQ

private theorem mass_normalizing_basis (M : Matrix ι ι ℝ) (hM : M.PosDef) :
    ∃ S : Matrix ι ι ℝ, Sᵀ * M * S = 1 := by
  let U : Matrix ι ι ℝ := hM.isHermitian.eigenvectorUnitary
  let values := hM.isHermitian.eigenvalues
  let d := fun i => (Real.sqrt (values i))⁻¹
  have hU : Uᵀ * M * U = diagonal values := by
    simpa only [U, values, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      RCLike.ofReal_real_eq_id] using hM.isHermitian.star_mul_self_mul_eq_diagonal
  refine ⟨U * diagonal d, ?_⟩
  calc
    (U * diagonal d)ᵀ * M * (U * diagonal d)
        = (diagonal d)ᵀ * (Uᵀ * M * U) * diagonal d := by
          simp only [transpose_mul, Matrix.mul_assoc]
    _ = 1 := by
      rw [hU, diagonal_transpose, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext i
      change (Real.sqrt (values i))⁻¹ * values i * (Real.sqrt (values i))⁻¹ = 1
      have hi : 0 < values i := hM.eigenvalues_pos i
      field_simp [ne_of_gt (Real.sqrt_pos.2 hi)]
      nlinarith [Real.sq_sqrt hi.le]

/-- Positive definite mass and stiffness matrices admit a full real
mass-orthonormal generalized eigenbasis with positive eigenvalues. -/
theorem exists_generalized_eigenbasis (M K : Matrix ι ι ℝ) (hM : M.PosDef) (hK : K.PosDef) :
    ∃ (Q : Matrix ι ι ℝ) (values : ι → ℝ),
      Qᵀ * M * Q = 1 ∧ K * Q = M * Q * diagonal values ∧ ∀ i, 0 < values i := by
  obtain ⟨S, hS⟩ := mass_normalizing_basis M hM
  let A := Sᵀ * K * S
  have hA : A.PosDef := by
    dsimp only [A]
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hK.conjTranspose_mul_mul_same
      ((mulVec_injective_iff_isUnit).2 (orthonormal_isUnit M S hS))
  let U : Matrix ι ι ℝ := hA.isHermitian.eigenvectorUnitary
  let Q := S * U
  let values := hA.isHermitian.eigenvalues
  have hU : Uᵀ * U = 1 := by
    simpa only [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (mem_unitaryGroup_iff').mp hA.isHermitian.eigenvectorUnitary.2
  have hAQ : Qᵀ * K * Q = diagonal values := by
    have hAU : Uᵀ * A * U = diagonal values := by
      simpa only [U, values, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
        RCLike.ofReal_real_eq_id] using hA.isHermitian.star_mul_self_mul_eq_diagonal
    simpa only [Q, A, transpose_mul, Matrix.mul_assoc] using hAU
  have hQ : Qᵀ * M * Q = 1 := calc
    Qᵀ * M * Q = Uᵀ * (Sᵀ * M * S) * U := by
      simp only [Q, transpose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [hS, mul_one, hU]
  refine ⟨Q, values, hQ, ?_, hA.eigenvalues_pos⟩
  have hdet : IsUnit Qᵀ.det := by
    rw [det_transpose]
    exact (isUnit_iff_isUnit_det _).mp (orthonormal_isUnit M Q hQ)
  have hpre : Qᵀ * (K * Q) = Qᵀ * (M * Q * diagonal values) := by
    calc
      Qᵀ * (K * Q) = diagonal values := by simpa only [Matrix.mul_assoc] using hAQ
      _ = (Qᵀ * M * Q) * diagonal values := by rw [hQ, one_mul]
      _ = Qᵀ * (M * Q * diagonal values) := by simp only [Matrix.mul_assoc]
  simpa only [← Matrix.mul_assoc Qᵀ⁻¹, nonsing_inv_mul _ hdet, one_mul] using
    congrArg (fun B : Matrix ι ι ℝ => Qᵀ⁻¹ * B) hpre

/-- The load vector `c` represents the coefficient vector `M⁻¹ *ᵥ c` in the
mass metric when the mass matrix is invertible. -/
theorem coefficient_load (M : Matrix ι ι ℝ) (hM : IsUnit M) (c v : ι → ℝ) :
    massPair M v (M⁻¹ *ᵥ c) = v ⬝ᵥ c := by
  rw [massPair, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hM), one_mulVec]

/-- Testing the load `c` against `Q *ᵥ y` gives the spectral load `Qᵀ *ᵥ c`
paired with `y` in the ordinary dot product. -/
theorem spectral_load_pair (M Q : Matrix ι ι ℝ) (hM : IsUnit M) (c y : ι → ℝ) :
    massPair M (Q *ᵥ y) (M⁻¹ *ᵥ c) = y ⬝ᵥ (Qᵀ *ᵥ c) := by
  rw [coefficient_load _ hM, transpose_pair]

/-- Reconstruction by a mass-orthonormal eigenbasis sends the spectral
load `Qᵀ *ᵥ c` to the physical coefficient vector `M⁻¹ *ᵥ c`. -/
theorem reconstruct_spectral_load (M Q : Matrix ι ι ℝ) (hM : IsUnit M)
    (hQ : Qᵀ * M * Q = 1) (c : ι → ℝ) :
    Q *ᵥ (Qᵀ *ᵥ c) = M⁻¹ *ᵥ c := by
  have hd := (isUnit_iff_isUnit_det _).mp (orthonormal_isUnit M Q hQ)
  have hMd := (isUnit_iff_isUnit_det _).mp hM
  have hleft : Qᵀ * M = Q⁻¹ := by
    have := congrArg (fun X : Matrix ι ι ℝ => X * Q⁻¹) hQ
    simpa only [mul_nonsing_inv_cancel_right _ _ hd, one_mul] using this
  have hf : Q * Qᵀ = M⁻¹ := by
    calc
      Q * Qᵀ = (Q * Qᵀ * M) * M⁻¹ := (mul_nonsing_inv_cancel_right _ _ hMd).symm
      _ = M⁻¹ := by rw [Matrix.mul_assoc Q, hleft, mul_nonsing_inv _ hd, one_mul]
  rw [mulVec_mulVec, hf]

/-- An invertible mass matrix `M` and a full mass-orthonormal generalized
eigenbasis `Q` identify `M⁻¹ * K` with the diagonal eigenvalue matrix. -/
theorem generator_diagonalization (M K Q : Matrix ι ι ℝ) (hM : IsUnit M)
    (hQ : Qᵀ * M * Q = 1) (eigenvalues : ι → ℝ) (hK : K * Q = M * Q * diagonal eigenvalues) :
    M⁻¹ * K = Q * diagonal eigenvalues * Q⁻¹ := by
  have hd := (isUnit_iff_isUnit_det _).mp (orthonormal_isUnit M Q hQ)
  have hMd := (isUnit_iff_isUnit_det _).mp hM
  have heq : M⁻¹ * K * Q = Q * diagonal eigenvalues := by
    rw [Matrix.mul_assoc, hK, Matrix.mul_assoc M,
      ← Matrix.mul_assoc M⁻¹, nonsing_inv_mul _ hMd, one_mul]
  rw [← heq, mul_nonsing_inv_cancel_right _ _ hd]

/-- The semigroup generated by `M⁻¹ * K` is diagonal in the mass-orthonormal
basis, with multipliers `exp (-τ * eigenvalues i)` for each eigenvalue `eigenvalues i`. -/
theorem exponential_coordinates (M K Q : Matrix ι ι ℝ) (hM : IsUnit M)
    (hQ : Qᵀ * M * Q = 1) (eigenvalues : ι → ℝ) (hK : K * Q = M * Q * diagonal eigenvalues)
    (τ : ℝ) (y : ι → ℝ) :
    NormedSpace.exp ℝ ((-τ) • (M⁻¹ * K)) *ᵥ (Q *ᵥ y) =
      Q *ᵥ (fun i => Real.exp (-τ * eigenvalues i) * y i) := by
  have hunit := orthonormal_isUnit M Q hQ
  have hd := (isUnit_iff_isUnit_det _).mp hunit
  rw [generator_diagonalization M K Q hM hQ eigenvalues hK, ← Matrix.smul_mul,
    ← Matrix.mul_smul, Matrix.exp_conj _ _ _ hunit]
  simp only [← mulVec_mulVec, ← diagonal_smul, Matrix.exp_diagonal]
  rw [mulVec_mulVec y Q⁻¹ Q, nonsing_inv_mul _ hd, one_mulVec]
  congr 1
  funext i
  rw [mulVec_diagonal, Real.exp_eq_exp_ℝ, Pi.coe_exp]
  simp only [Pi.smul_apply, smul_eq_mul]

/-- Expressing both test and trial vectors in the generalized eigenbasis
identifies the stiffness bilinear form with `diagonal eigenvalues`. -/
theorem stiffness_coordinates (M K Q : Matrix ι ι ℝ)
    (hQ : Qᵀ * M * Q = 1) (eigenvalues : ι → ℝ) (hK : K * Q = M * Q * diagonal eigenvalues)
    (x y : ι → ℝ) :
    massPair K (Q *ᵥ x) (Q *ᵥ y) = massPair (diagonal eigenvalues) x y := by
  rw [massPair_transform, Matrix.mul_assoc, hK, Matrix.mul_assoc M,
    ← Matrix.mul_assoc Qᵀ, ← Matrix.mul_assoc (Qᵀ * M), hQ, one_mul]

/-- A diagonal quadratic form is the eigenvalue-weighted sum of squared coordinates. -/
theorem diagonal_quadratic (d y : ι → ℝ) :
    massPair (diagonal d) y y = ∑ i, d i * y i ^ 2 := by
  simp only [massPair, dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- If the stiffness assembly includes viscosity `ν`, the squared gradient
seminorm of a coefficient difference is the spectral squared sum divided by `ν`. -/
theorem gradient_error_coordinates (M K₀ Q : Matrix ι ι ℝ) (ν : ℝ) (hν : ν ≠ 0)
    (hQ : Qᵀ * M * Q = 1) (eigenvalues : ι → ℝ) (hK : (ν • K₀) * Q = M * Q * diagonal eigenvalues)
    (y : ι → ℝ) :
    massPair K₀ (Q *ᵥ y) (Q *ᵥ y) = (∑ i, eigenvalues i * y i ^ 2) / ν := by
  have h := stiffness_coordinates M (ν • K₀) Q hQ eigenvalues hK y y
  rw [diagonal_quadratic, massPair, smul_mulVec, dotProduct_smul] at h
  apply (eq_div_iff hν).mpr
  simpa only [massPair, smul_eq_mul, mul_comm ν] using h

/-- The contraction of the Stokes filter removes a sum of modal energies
weighted by `1 - exp (-2 * τ * eigenvalues i)`. -/
theorem spectral_dissipation (M K Q : Matrix ι ι ℝ) (hM : IsUnit M)
    (hQ : Qᵀ * M * Q = 1) (eigenvalues : ι → ℝ) (hK : K * Q = M * Q * diagonal eigenvalues)
    (τ : ℝ) (y : ι → ℝ) :
    let z := NormedSpace.exp ℝ ((-τ) • (M⁻¹ * K)) *ᵥ (Q *ᵥ y)
    massPair M (Q *ᵥ y) (Q *ᵥ y) - massPair M z z =
      ∑ i, (1 - Real.exp (-2 * τ * eigenvalues i)) * y i ^ 2 := by
  dsimp only
  simp only [exponential_coordinates M K Q hM hQ eigenvalues hK τ, massPair_orthonormal M Q hQ,
    dotProduct, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [show -2 * τ * eigenvalues i = -τ * eigenvalues i + -τ * eigenvalues i by ring, Real.exp_add]
  ring

/-- The scalar-elimination quotient and velocity correction in the mass basis
give the same scalar and reconstructed velocity as their coordinate formulas. -/
theorem sav_elimination_coordinates (M Q : Matrix ι ι ℝ) (hQ : Qᵀ * M * Q = 1)
    (w f : ι → ℝ) (δ α S₀ : ℝ) :
    let S := (S₀ + α * (f ⬝ᵥ w)) / (1 + δ + α ^ 2 * (f ⬝ᵥ f))
    S = (S₀ + α * massPair M (Q *ᵥ f) (Q *ᵥ w)) /
        (1 + δ + α ^ 2 * massPair M (Q *ᵥ f) (Q *ᵥ f)) ∧
    Q *ᵥ (w - (α * S) • f) = (Q *ᵥ w) - (α * S) • (Q *ᵥ f) := by
  simp only [massPair_orthonormal M Q hQ, mulVec_sub, mulVec_smul, and_self]

/-- Each filter placement can be performed in spectral coordinates. The force
assembled from coefficients is mapped by `Qᵀ` and the filter is diagonal. -/
theorem sav_force_coordinates (M K Q : Matrix ι ι ℝ) (hM : IsUnit M)
    (hQ : Qᵀ * M * Q = 1) (eigenvalues : ι → ℝ) (hK : K * Q = M * Q * diagonal eigenvalues)
    (τ : ℝ) (load : (ι → ℝ) → (ι → ℝ)) (y : ι → ℝ) (j : Variant) :
    let E := NormedSpace.exp ℝ ((-τ) • (M⁻¹ * K))
    let filter := fun (z : ι → ℝ) i => Real.exp (-τ * eigenvalues i) * z i
    let force := fun z => Qᵀ *ᵥ load (Q *ᵥ z)
    match j with
    | .a => E *ᵥ (M⁻¹ *ᵥ load (Q *ᵥ y)) = Q *ᵥ filter (force y)
    | .b => M⁻¹ *ᵥ load (E *ᵥ (Q *ᵥ y)) = Q *ᵥ force (filter y) := by
  cases j
  · dsimp only
    rw [← reconstruct_spectral_load M Q hM hQ (load (Q *ᵥ y)),
      exponential_coordinates M K Q hM hQ eigenvalues hK]
  · dsimp only
    rw [exponential_coordinates M K Q hM hQ eigenvalues hK,
      reconstruct_spectral_load M Q hM hQ]

/-- For each spectral component of the semidiscrete reference ODE, the
integrating factor removes the stiff linear term from the differentiated equation. -/
theorem reference_integrating_factor (value : ℝ → ℝ) (eigenvalue force t : ℝ)
    (h : HasDerivAt value (-eigenvalue * value t - force) t) :
    HasDerivAt (fun s => Real.exp (s * eigenvalue) * value s)
      (-Real.exp (t * eigenvalue) * force) t := by
  have hexp := (Real.hasDerivAt_exp (t * eigenvalue)).comp t
    ((hasDerivAt_id t).mul_const eigenvalue)
  convert hexp.mul h using 1
  simp only [Function.comp_apply, id_eq, one_mul]
  ring

end MatrixCoordinates

section Hermite

open Polynomial

/-- The four cubic Hermite polynomials for the value and reference-coordinate
slope at the left and right endpoints of the unit cell. -/
noncomputable def hermiteBasis : Fin 4 → ℝ[X] :=
  ![1 - C 3 * X ^ 2 + C 2 * X ^ 3, X - C 2 * X ^ 2 + X ^ 3,
    C 3 * X ^ 2 - C 2 * X ^ 3, -X ^ 2 + X ^ 3]

/-- The Hermite basis values have degree at most three, and their first
and second derivatives have degree at most two and one, respectively. -/
theorem hermite_polynomial_degrees (i : Fin 4) :
    (hermiteBasis i).natDegree ≤ 3 ∧
    (hermiteBasis i).derivative.natDegree ≤ 2 ∧
    (hermiteBasis i).derivative.derivative.natDegree ≤ 1 := by
  have h₀ : (hermiteBasis i).natDegree ≤ 3 := by
    have hsquare (a : ℝ) : (C a * X ^ 2).natDegree ≤ 3 :=
      (natDegree_C_mul_le _ _).trans (le_trans (natDegree_X_pow_le 2) (by decide))
    have hcubic (a : ℝ) : (C a * X ^ 3).natDegree ≤ 3 :=
      (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le 3)
    have hone : (1 : ℝ[X]).natDegree ≤ 3 := by simp
    have hX : (X : ℝ[X]).natDegree ≤ 3 := by simp
    have hx3 : (X ^ 3 : ℝ[X]).natDegree ≤ 3 := natDegree_X_pow_le 3
    fin_cases i
    · exact natDegree_add_le_of_degree_le
        (natDegree_sub_le_of_le hone (hsquare 3)) (hcubic 2)
    · exact natDegree_add_le_of_degree_le (natDegree_sub_le_of_le hX (hsquare 2)) hx3
    · exact natDegree_sub_le_of_le (hsquare 3) (hcubic 2)
    · exact natDegree_add_le_of_degree_le (natDegree_neg_le_of_le
        ((natDegree_X_pow_le 2).trans (by decide))) hx3
  have h₁ : (hermiteBasis i).derivative.natDegree ≤ 2 :=
    (natDegree_derivative_le _).trans (Nat.sub_le_sub_right h₀ 1)
  exact ⟨h₀, h₁, (natDegree_derivative_le _).trans (Nat.sub_le_sub_right h₁ 1)⟩

/-- The reference-coordinate first and second derivatives equal the four
explicit derivative polynomials evaluated by the quadrature implementation. -/
theorem hermite_reference_derivatives (i : Fin 4) (s : ℝ) :
    (hermiteBasis i).derivative.eval s =
      ![-6 * s + 6 * s ^ 2, 1 - 4 * s + 3 * s ^ 2, 6 * s - 6 * s ^ 2, -2 * s + 3 * s ^ 2] i ∧
    (hermiteBasis i).derivative.derivative.eval s =
      ![-6 + 12 * s, -4 + 6 * s, 6 - 12 * s, -2 + 6 * s] i := by
  fin_cases i <;> constructor <;> simp [hermiteBasis, derivative_mul] <;> ring

/-- An affine map from a cell of nonzero width `h` to the reference
cell multiplies the physical-coordinate first derivative by `1 / h`. -/
theorem hermite_physical_derivative (i : Fin 4) (x left h : ℝ) :
    HasDerivAt (fun t => (hermiteBasis i).eval ((t - left) / h))
      ((hermiteBasis i).derivative.eval ((x - left) / h) / h) x := by
  simpa only [id_eq, mul_one_div] using ((hermiteBasis i).hasDerivAt ((x - left) / h)).comp x
    (((hasDerivAt_id x).sub_const left).div_const h)

/-- The two values and two reference-coordinate slopes of the cubic cell
interpolant are exactly its four nodal coefficients. -/
theorem hermite_endpoint_data (c : Fin 4 → ℝ) :
    let p := ∑ i, C (c i) * hermiteBasis i
    p.eval 0 = c 0 ∧ p.derivative.eval 0 = c 1 ∧
      p.eval 1 = c 2 ∧ p.derivative.eval 1 = c 3 := by
  dsimp only
  norm_num [hermiteBasis, Fin.sum_univ_succ, derivative_mul]
  rfl

/-- At an interface of two uniform cubic cells, matching value and slope
produce a genuine derivative with the common slope across the interface. -/
theorem hermite_interface (cL cR : Fin 4 → ℝ)
    (hval : cL 2 = cR 0) (hslope : cL 3 = cR 1) :
    let pL := ∑ i, C (cL i) * hermiteBasis i
    let pR := ∑ i, C (cR i) * hermiteBasis i
    HasDerivAt (fun t => if t ≤ 0 then pL.eval (t + 1) else pR.eval t) (cL 3) 0 := by
  intro pL pR
  have hl := hermite_endpoint_data cL
  have hr := hermite_endpoint_data cR
  change pL.eval 0 = _ ∧ pL.derivative.eval 0 = _ ∧
    pL.eval 1 = _ ∧ pL.derivative.eval 1 = _ at hl
  change pR.eval 0 = _ ∧ pR.derivative.eval 0 = _ ∧
    pR.eval 1 = _ ∧ pR.derivative.eval 1 = _ at hr
  have hL : HasDerivAt (fun t : ℝ => pL.eval (t + 1)) (cL 3) 0 := by
    simpa only [zero_add, id_eq, mul_one, hl.2.2.2] using
      (pL.hasDerivAt (0 + 1)).comp 0 ((hasDerivAt_id (0 : ℝ)).add_const 1)
  have hR : HasDerivAt (fun t : ℝ => pR.eval t) (cL 3) 0 := by
    simpa only [hr.2.1, hslope] using pR.hasDerivAt 0
  have H₁ : HasDerivWithinAt (fun t => if t ≤ 0 then pL.eval (t + 1) else pR.eval t)
      (cL 3) (Set.Iic 0) 0 :=
    hL.hasDerivWithinAt.congr (fun t ht => if_pos ht) (if_pos le_rfl)
  have H₂ : HasDerivWithinAt (fun t => if t ≤ 0 then pL.eval (t + 1) else pR.eval t)
      (cL 3) (Set.Ioi 0) 0 := by
    refine hR.hasDerivWithinAt.congr (fun t ht => if_neg (not_le.mpr ht)) ?_
    simpa only [le_refl, if_true, zero_add, hl.2.2.1, hr.1] using hval
  simpa only [Set.Iic_union_Ioi, hasDerivWithinAt_univ] using H₁.union H₂

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Evaluate a tensor-product streamfunction with coefficient matrix `c`
and one-dimensional basis functions `a,b` at `(x,y)`. -/
def tensorField (c : Matrix ι κ ℝ) (a : ι → ℝ → ℝ) (b : κ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  ∑ i, ∑ j, c i j * a i x * b j y

/-- The first partial derivative acts on the first tensor factor. -/
theorem tensor_deriv_x (c : Matrix ι κ ℝ) (a a₁ : ι → ℝ → ℝ) (b : κ → ℝ → ℝ)
    (x y : ℝ) (ha : ∀ i, HasDerivAt (a i) (a₁ i x) x) :
    HasDerivAt (fun t => tensorField c a b t y) (tensorField c a₁ b x y) x := by
  unfold tensorField
  exact HasDerivAt.fun_sum (fun i _ => HasDerivAt.fun_sum
    (fun j _ => ((ha i).const_mul (c i j)).mul_const (b j y)))

/-- The second partial derivative acts on the second tensor factor. -/
theorem tensor_deriv_y (c : Matrix ι κ ℝ) (a : ι → ℝ → ℝ) (b b₁ : κ → ℝ → ℝ)
    (x y : ℝ) (hb : ∀ j, HasDerivAt (b j) (b₁ j y) y) :
    HasDerivAt (fun t => tensorField c a b x t) (tensorField c a b₁ x y) y := by
  unfold tensorField
  exact HasDerivAt.fun_sum (fun i _ => HasDerivAt.fun_sum
    (fun j _ => (hb j).const_mul (c i j * a i x)))

/-- The curl of a tensor-product streamfunction has the four component
derivatives used by the convection and stiffness assembly. -/
theorem curl_tensor_gradient (c : Matrix ι κ ℝ) (a a₁ a₂ : ι → ℝ → ℝ)
    (b b₁ b₂ : κ → ℝ → ℝ) (x y : ℝ)
    (ha : ∀ i, HasDerivAt (a i) (a₁ i x) x) (ha₁ : ∀ i, HasDerivAt (a₁ i) (a₂ i x) x)
    (hb : ∀ j, HasDerivAt (b j) (b₁ j y) y) (hb₁ : ∀ j, HasDerivAt (b₁ j) (b₂ j y) y) :
    deriv (fun t => tensorField c a b₁ t y) x = tensorField c a₁ b₁ x y ∧
    deriv (fun t => tensorField c a b₁ x t) y = tensorField c a b₂ x y ∧
    deriv (fun t => -tensorField c a₁ b t y) x = -tensorField c a₂ b x y ∧
    deriv (fun t => -tensorField c a₁ b x t) y = -tensorField c a₁ b₁ x y :=
  ⟨(tensor_deriv_x c a a₁ b₁ x y ha).deriv, (tensor_deriv_y c a b₁ b₂ x y hb₁).deriv,
    (tensor_deriv_x c a₁ a₂ b x y ha₁).neg.deriv,
    (tensor_deriv_y c a₁ b b₁ x y hb).neg.deriv⟩

/-- The two partial derivatives in the divergence of the tensor curl cancel. -/
theorem curl_tensor_divergence (c : Matrix ι κ ℝ) (a a₁ : ι → ℝ → ℝ)
    (b b₁ : κ → ℝ → ℝ) (x y : ℝ)
    (ha : ∀ i, HasDerivAt (a i) (a₁ i x) x) (hb : ∀ j, HasDerivAt (b j) (b₁ j y) y) :
    deriv (fun t => tensorField c a b₁ t y) x +
    deriv (fun t => -tensorField c a₁ b x t) y = 0 := by
  have hd : deriv (fun t => -tensorField c a₁ b x t) y = -tensorField c a₁ b₁ x y :=
    (tensor_deriv_y c a₁ b b₁ x y hb).neg.deriv
  rw [(tensor_deriv_x c a a₁ b₁ x y ha).deriv, hd, add_neg_cancel]

/-- If the value and slope of each basis in the fixed edge coordinate
vanish, both components of the tensor curl vanish along that edge. -/
theorem curl_tensor_boundary (c : Matrix ι κ ℝ) (a a₁ : ι → ℝ → ℝ)
    (b b₁ : κ → ℝ → ℝ) (x y : ℝ)
    (h : (∀ i, a i x = 0 ∧ a₁ i x = 0) ∨ (∀ j, b j y = 0 ∧ b₁ j y = 0)) :
    (tensorField c a b₁ x y, -tensorField c a₁ b x y) = (0, 0) := by
  rcases h with h | h
  · simp [tensorField, fun i => (h i).1, fun i => (h i).2]
  · simp [tensorField, fun j => (h j).1, fun j => (h j).2]

end Hermite

section TensorAssembly

variable {X Y ι κ : Type*} [Fintype X] [Fintype Y]

/-- Weighted Gram matrix of basis values (or derivatives) sampled at the
one-dimensional quadrature nodes. -/
def quadratureGram (w : X → ℝ) (A : Matrix X ι ℝ) : Matrix ι ι ℝ :=
  fun a b => ∑ x, w x * A x a * A x b

/-- Weighted Gram matrix of tensor products, with the first coordinate
forming the inner index in the coefficient vector. -/
def tensorQuadratureGram (wx : X → ℝ) (wy : Y → ℝ) (A : Matrix X ι ℝ)
    (B : Matrix Y κ ℝ) : Matrix (κ × ι) (κ × ι) ℝ :=
  fun a b => ∑ y, ∑ x, (wy y * wx x) * (B y a.1 * A x a.2) * (B y b.1 * A x b.2)

/-- The Cartesian quadrature weighted Gram matrix is the Kronecker
product of the two one-dimensional Gram matrices. -/
theorem tensor_quadrature_gram (wx : X → ℝ) (wy : Y → ℝ)
    (A : Matrix X ι ℝ) (B : Matrix Y κ ℝ) :
    tensorQuadratureGram wx wy A B = quadratureGram wy B ⊗ₖ quadratureGram wx A := by
  ext ⟨aY, aX⟩ ⟨bY, bX⟩
  change (∑ y, ∑ x, (wy y * wx x) * (B y aY * A x aX) * (B y bY * A x bX)) =
    (∑ y, wy y * B y aY * B y bY) * (∑ x, wx x * A x aX * A x bX)
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

/-- Summing the two velocity-component Gram matrices yields the mass
matrix formed from the zeroth and first derivative Gram matrices. -/
theorem curl_mass_assembly (weights : X → ℝ) (A₀ A₁ : Matrix X ι ℝ) :
    tensorQuadratureGram weights weights A₀ A₁ + tensorQuadratureGram weights weights A₁ A₀ =
      quadratureGram weights A₁ ⊗ₖ quadratureGram weights A₀ +
      quadratureGram weights A₀ ⊗ₖ quadratureGram weights A₁ := by
  simp only [tensor_quadrature_gram]

/-- Summing the four partial-derivative Gram matrices yields the stiffness
assembly. The mixed derivative occurs twice and `ν` scales the sum. -/
theorem curl_stiffness_assembly (weights : X → ℝ) (A₀ A₁ A₂ : Matrix X ι ℝ) (ν : ℝ) :
    ν • (tensorQuadratureGram weights weights A₁ A₁ +
      tensorQuadratureGram weights weights A₀ A₂ + tensorQuadratureGram weights weights A₂ A₀ +
      tensorQuadratureGram weights weights A₁ A₁) =
    ν • (quadratureGram weights A₂ ⊗ₖ quadratureGram weights A₀ +
      (2 : ℝ) • (quadratureGram weights A₁ ⊗ₖ quadratureGram weights A₁) +
      quadratureGram weights A₀ ⊗ₖ quadratureGram weights A₂) := by
  simp only [tensor_quadrature_gram]
  congr 1
  ext i j
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

variable [Fintype ι] [Fintype κ]

omit [Fintype X] [Fintype Y] in
/-- A tensor coefficient matrix is evaluated at the quadrature grid by
left and right multiplication by the one-dimensional basis samples. -/
theorem tensor_evaluation_matrix (A : Matrix X ι ℝ) (B : Matrix Y κ ℝ) (c : Matrix ι κ ℝ)
    (x : X) (y : Y) :
    (A * c * Bᵀ) x y = ∑ i, ∑ j, c i j * A x i * B y j := by
  simp only [mul_apply, transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

omit [Fintype ι] [Fintype κ] in
/-- The transpose evaluations assemble the two Cartesian velocity load
terms, with the sign of the second component inherited from the curl. -/
theorem curl_load_assembly (A₀ A₁ : Matrix X ι ℝ) (B₀ B₁ : Matrix Y κ ℝ)
    (wx : X → ℝ) (wy : Y → ℝ) (g₁ g₂ : Matrix X Y ℝ) (i : ι) (j : κ) :
    (A₀ᵀ * Matrix.of (fun x y => wx x * wy y * g₁ x y) * B₁ -
      A₁ᵀ * Matrix.of (fun x y => wx x * wy y * g₂ x y) * B₀) i j =
    ∑ x, ∑ y, wx x * wy y * (g₁ x y * A₀ x i * B₁ y j - g₂ x y * A₁ x i * B₀ y j) := by
  simp only [sub_apply, mul_apply, transpose_apply, of_apply, Finset.sum_mul, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

end TensorAssembly

section GaussQuadrature

open Polynomial

/-- The degree-six shifted Legendre polynomial. Its six roots are the
Gauss–Legendre nodes scaled to the unit cell. -/
def shiftedLegendreSix (x : ℝ) : ℝ :=
  924 * x ^ 6 - 2772 * x ^ 5 + 3150 * x ^ 4 - 1680 * x ^ 3 + 420 * x ^ 2 - 42 * x + 1

/-- The symmetric tridiagonal Jacobi matrix for the six-node rule, centered
at zero and scaled so that the interval has width one. Its off-diagonal
coefficients from the recurrence are `k / (2 * sqrt (4 * k^2 - 1))`. -/
def centeredGaussJacobi (a b c d e : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![0, a, 0, 0, 0, 0; a, 0, b, 0, 0, 0; 0, b, 0, c, 0, 0;
     0, 0, c, 0, d, 0; 0, 0, 0, d, 0, e; 0, 0, 0, 0, e, 0]

private theorem gaussJacobi_action (a b c d e : ℝ) (y : Fin 6 → ℝ) :
    centeredGaussJacobi a b c d e *ᵥ y =
      ![a * y 1, a * y 0 + b * y 2, b * y 1 + c * y 3,
        c * y 2 + d * y 4, d * y 3 + e * y 5, e * y 4] := by
  funext i
  fin_cases i <;> simp [centeredGaussJacobi, mulVec, dotProduct, Fin.sum_univ_succ]

private theorem gaussJacobi_centered_moments (a b c d e : ℝ)
    (ha : a ^ 2 = 1 / 12) (hb : b ^ 2 = 1 / 15) (k : Fin 6) :
    ((centeredGaussJacobi a b c d e) ^ k.val) 0 0 = ![1, 0, 1 / 12, 0, 1 / 80, 0] k := by
  let J := centeredGaussJacobi a b c d e
  let v₀ : Fin 6 → ℝ := ![1, 0, 0, 0, 0, 0]
  let v₁ : Fin 6 → ℝ := ![0, a, 0, 0, 0, 0]
  let v₂ : Fin 6 → ℝ := ![a * a, 0, b * a, 0, 0, 0]
  let v₃ : Fin 6 → ℝ := ![0, a * (a * a) + b * (b * a), 0, c * (b * a), 0, 0]
  let v₄ : Fin 6 → ℝ :=
    ![a * (a * (a * a) + b * (b * a)), 0,
      b * (a * (a * a) + b * (b * a)) + c * (c * (b * a)), 0, d * (c * (b * a)), 0]
  have h₀ : J ^ 0 *ᵥ v₀ = v₀ := by rw [pow_zero, one_mulVec]
  have step (n : ℕ) : J ^ (n + 1) *ᵥ v₀ = J *ᵥ (J ^ n *ᵥ v₀) := by
    rw [pow_succ', mulVec_mulVec]
  have h₁ : J ^ 1 *ᵥ v₀ = v₁ := by
    rw [step 0, h₀]
    simp [J, gaussJacobi_action, v₀, v₁]
  have h₂ : J ^ 2 *ᵥ v₀ = v₂ := by
    rw [step 1, h₁]
    simp [J, gaussJacobi_action, v₁, v₂]
  have h₃ : J ^ 3 *ᵥ v₀ = v₃ := by
    rw [step 2, h₂]
    simp [J, gaussJacobi_action, v₂, v₃]
  have h₄ : J ^ 4 *ᵥ v₀ = v₄ := by
    rw [step 3, h₃]
    simp [J, gaussJacobi_action, v₃, v₄]
  have hsingle : v₀ = Pi.single 0 1 := by
    funext i
    fin_cases i <;> simp [v₀]
  have hcol (n : ℕ) : (J ^ n) 0 0 = (J ^ n *ᵥ v₀) 0 := by
    rw [hsingle, mulVec_single_one]
    rfl
  change (J ^ k.val) 0 0 = _
  rw [hcol]
  fin_cases k
  · change (J ^ 0 *ᵥ v₀) 0 = 1
    rw [h₀]
    rfl
  · change (J ^ 1 *ᵥ v₀) 0 = 0
    rw [h₁]
    rfl
  · change (J ^ 2 *ᵥ v₀) 0 = 1 / 12
    rw [h₂]
    simpa only [v₂, pow_two] using ha
  · change (J ^ 3 *ᵥ v₀) 0 = 0
    rw [h₃]
    rfl
  · change (J ^ 4 *ᵥ v₀) 0 = 1 / 80
    rw [h₄]
    change a * (a * (a * a) + b * (b * a)) = _
    rw [show a * (a * (a * a) + b * (b * a)) = a ^ 2 * (a ^ 2 + b ^ 2) by ring, ha, hb]
    norm_num
  · change (J ^ 5 *ᵥ v₀) 0 = 0
    rw [step 4, h₄]
    simp [J, gaussJacobi_action, v₄]

private theorem gaussJacobi_spectral_moment (J U : Matrix (Fin 6) (Fin 6) ℝ)
    (nodes : Fin 6 → ℝ) (hU : Uᵀ * U = 1) (hJ : J = U * diagonal nodes * Uᵀ) (k : ℕ) :
    (J ^ k) 0 0 = ∑ i, (U 0 i) ^ 2 * nodes i ^ k := by
  have hpow : J ^ k = U * (diagonal nodes) ^ k * Uᵀ := by
    induction k with
    | zero => simp only [pow_zero, Matrix.mul_one, Matrix.mul_eq_one_comm.mp hU]
    | succ k ih =>
      rw [pow_succ, ih, hJ, pow_succ]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᵀ U, hU, Matrix.one_mul]
  rw [hpow, diagonal_pow, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Pi.pow_apply]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

/-- Squared first eigenvector entries of the centered Jacobi matrix give
the exact first six moments after shifting the eigenvalues by one half. -/
theorem gaussJacobi_low_moments (a b c d e : ℝ) (ha : a ^ 2 = 1 / 12) (hb : b ^ 2 = 1 / 15)
    (U : Matrix (Fin 6) (Fin 6) ℝ) (nodes : Fin 6 → ℝ)
    (hU : Uᵀ * U = 1) (hJ : centeredGaussJacobi a b c d e = U * diagonal nodes * Uᵀ)
    (n : ℕ) (hn : n < 6) :
    ∑ i, (U 0 i) ^ 2 * (nodes i + 1 / 2) ^ n = 1 / ((n : ℝ) + 1) := by
  let M := fun k : ℕ => ∑ i, (U 0 i) ^ 2 * nodes i ^ k
  have H (k : Fin 6) : M k.val = ![1, 0, 1 / 12, 0, 1 / 80, 0] k :=
    (gaussJacobi_spectral_moment _ _ _ hU hJ k.val).symm.trans
      (gaussJacobi_centered_moments a b c d e ha hb k)
  have h0 : M 0 = 1 := H 0
  have h1 : M 1 = 0 := H 1
  have h2 : M 2 = 1 / 12 := H 2
  have h3 : M 3 = 0 := H 3
  have h4 : M 4 = 1 / 80 := H 4
  have h5 : M 5 = 0 := H 5
  have hexpand :
      (∑ i, (U 0 i) ^ 2 * (nodes i + 1 / 2) ^ n) =
        ∑ k ∈ Finset.range (n + 1), ((1 / 2 : ℝ) ^ (n - k) * n.choose k) * M k := by
    simp_rw [add_pow, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [M, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  rw [hexpand]
  obtain rfl | rfl | rfl | rfl | rfl | rfl :
      n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  all_goals norm_num [Finset.sum_range_succ, h0, h1, h2, h3, h4, h5,
    show Nat.choose 4 2 = 6 by decide, show Nat.choose 5 2 = 10 by decide]

private theorem gaussJacobi_centered_root (a b c d e : ℝ)
    (ha : a ^ 2 = 1 / 12) (hb : b ^ 2 = 1 / 15) (hc : c ^ 2 = 9 / 140)
    (hd : d ^ 2 = 4 / 63) (he : e ^ 2 = 25 / 396)
    (t : ℝ) (z : Fin 6 → ℝ) (hz : z ≠ 0)
    (h : centeredGaussJacobi a b c d e *ᵥ z = t • z) : shiftedLegendreSix (t + 1 / 2) = 0 := by
  rw [gaussJacobi_action] at h
  have h0 : a * z 1 = t * z 0 := congrFun h 0
  have h1 : a * z 0 + b * z 2 = t * z 1 := congrFun h 1
  have h2 : b * z 1 + c * z 3 = t * z 2 := congrFun h 2
  have h3 : c * z 2 + d * z 4 = t * z 3 := congrFun h 3
  have h4 : d * z 3 + e * z 5 = t * z 4 := congrFun h 4
  have h5 : e * z 4 = t * z 5 := congrFun h 5
  -- The three-term Jacobi recurrence evaluated successively on the column.
  have r2 : a * b * z 2 = (t ^ 2 - 1 / 12) * z 0 := by
    linear_combination a * h1 + t * h0 - z 0 * ha
  have r3 : a * b * c * z 3 = (t ^ 3 - (3 / 20) * t) * z 0 := by
    linear_combination a * b * h2 + t * r2 - b ^ 2 * h0 - t * z 0 * hb
  have r4 : a * b * c * d * z 4 = (t ^ 4 - (3 / 14) * t ^ 2 + 3 / 560) * z 0 := by
    linear_combination a * b * c * h3 + t * r3 - c ^ 2 * r2 - (t ^ 2 - 1 / 12) * z 0 * hc
  have r5 : a * b * c * d * e * z 5 = (t ^ 5 - (5 / 18) * t ^ 3 + (5 / 336) * t) * z 0 := by
    linear_combination a * b * c * d * h4 + t * r4 - d ^ 2 * r3 -
      (t ^ 3 - (3 / 20) * t) * z 0 * hd
  have r6 : (t ^ 6 - (15 / 44) * t ^ 4 + (5 / 176) * t ^ 2 - 5 / 14784) * z 0 = 0 := by
    linear_combination -a * b * c * d * e * h5 - t * r5 + e ^ 2 * r4 +
      (t ^ 4 - (3 / 14) * t ^ 2 + 3 / 560) * z 0 * he
  have hza : a ≠ 0 := fun h => by norm_num [h] at ha
  have hzb : b ≠ 0 := fun h => by norm_num [h] at hb
  have hzc : c ≠ 0 := fun h => by norm_num [h] at hc
  have hzd : d ≠ 0 := fun h => by norm_num [h] at hd
  have hze : e ≠ 0 := fun h => by norm_num [h] at he
  have hz0 : z 0 ≠ 0 := by
    intro hzero
    have hz1 : z 1 = 0 := (mul_eq_zero.mp (h0.trans (by simp [hzero]))).resolve_left hza
    have hz2 : z 2 = 0 := (mul_eq_zero.mp (r2.trans (by simp [hzero]))).resolve_left
      (mul_ne_zero hza hzb)
    have hz3 : z 3 = 0 := (mul_eq_zero.mp (r3.trans (by simp [hzero]))).resolve_left
      (mul_ne_zero (mul_ne_zero hza hzb) hzc)
    have hz4 : z 4 = 0 := (mul_eq_zero.mp (r4.trans (by simp [hzero]))).resolve_left
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hza hzb) hzc) hzd)
    have hz5 : z 5 = 0 := (mul_eq_zero.mp (r5.trans (by simp [hzero]))).resolve_left
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hza hzb) hzc) hzd) hze)
    apply hz
    funext i
    fin_cases i <;> first | exact hzero | exact hz1 | exact hz2 | exact hz3 | exact hz4 | exact hz5
  have hpoly := (mul_eq_zero.mp r6).resolve_right hz0
  unfold shiftedLegendreSix
  linear_combination 924 * hpoly

/-- The centered Jacobi eigensystem places its shifted eigenvalues at
the roots of the degree-six shifted Legendre polynomial. -/
theorem gaussJacobi_nodes_are_roots (a b c d e : ℝ)
    (ha : a ^ 2 = 1 / 12) (hb : b ^ 2 = 1 / 15) (hc : c ^ 2 = 9 / 140)
    (hd : d ^ 2 = 4 / 63) (he : e ^ 2 = 25 / 396)
    (U : Matrix (Fin 6) (Fin 6) ℝ) (nodes : Fin 6 → ℝ)
    (hU : Uᵀ * U = 1) (hJ : centeredGaussJacobi a b c d e = U * diagonal nodes * Uᵀ)
    (i : Fin 6) : shiftedLegendreSix (nodes i + 1 / 2) = 0 := by
  let z := U.col i
  have hnorm : z ⬝ᵥ z = 1 := by
    change (Uᵀ * U) i i = 1
    simp [hU]
  have hz : z ≠ 0 := by
    intro heq
    simp [heq] at hnorm
  have heig : centeredGaussJacobi a b c d e * U = U * diagonal nodes := by
    rw [hJ, Matrix.mul_assoc (U * diagonal nodes), hU, Matrix.mul_one]
  apply gaussJacobi_centered_root a b c d e ha hb hc hd he (nodes i) z hz
  dsimp only [z]
  rw [← mulVec_single_one U i, mulVec_mulVec, heig, ← mulVec_mulVec,
    diagonal_mulVec_single, ← smul_eq_mul, Pi.single_smul', mulVec_smul]

/-- Once the six nodes annihilate the shifted Legendre polynomial and the
weights match the first six moments, the rule integrates all eleven-degree
monomials exactly on the unit cell. -/
theorem gauss_six_monomial (nodes weights : Fin 6 → ℝ)
    (hroot : ∀ i, shiftedLegendreSix (nodes i) = 0)
    (hmoment : ∀ (n : ℕ), n < 6 → ∑ i, weights i * nodes i ^ n = 1 / ((n : ℝ) + 1))
    (n : ℕ) (hn : n < 12) :
    ∑ i, weights i * nodes i ^ n = 1 / ((n : ℝ) + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 6
    · exact hmoment n h
    let moment := fun k : ℕ => ∑ i, weights i * nodes i ^ k
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 6 ≤ n by omega)
    have hsum : ∑ i, weights i * nodes i ^ k * shiftedLegendreSix (nodes i) = 0 := by
      simp only [hroot, mul_zero, Finset.sum_const_zero]
    have hrec : 924 * moment (6 + k) - 2772 * moment (5 + k) + 3150 * moment (4 + k)
          - 1680 * moment (3 + k) + 420 * moment (2 + k) - 42 * moment (1 + k)
          + moment k = 0 := by
      calc
        _ = ∑ i, weights i * nodes i ^ k * shiftedLegendreSix (nodes i) := by
          dsimp only [moment]
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _
          simp only [shiftedLegendreSix, pow_add, pow_one]
          ring
        _ = 0 := hsum
    have hsmall : ∀ j < 6, moment (j + k) = 1 / (((j + k : ℕ) : ℝ) + 1) :=
      fun j hj => ih (j + k) (by omega) (by omega)
    change moment (6 + k) = _
    rw [hsmall 5 (by decide), hsmall 4 (by decide), hsmall 3 (by decide),
      hsmall 2 (by decide), hsmall 1 (by decide), ← zero_add k,
      hsmall 0 (by decide)] at hrec
    rw [zero_add] at hrec
    have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      norm_num at hrec ⊢
      linarith only [hrec]

/-- The six-point rule with shifted Legendre nodes and weights exact on
degrees zero through five integrates every polynomial of degree at most
eleven on the unit cell. -/
theorem gauss_six_polynomial (nodes weights : Fin 6 → ℝ)
    (hroot : ∀ i, shiftedLegendreSix (nodes i) = 0)
    (hmoment : ∀ (n : ℕ), n < 6 → ∑ i, weights i * nodes i ^ n = 1 / ((n : ℝ) + 1))
    (p : ℝ[X]) (hp : p.natDegree < 12) :
    ∑ i, weights i * p.eval (nodes i) = ∫ x in (0 : ℝ)..1, p.eval x := by
  have hexpand (x : ℝ) : p.eval x = ∑ k ∈ Finset.range 12, p.coeff k * x ^ k := by
    nth_rw 1 [p.as_sum_range_C_mul_X_pow' hp]
    simp only [eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X]
  simp only [hexpand, Finset.mul_sum]
  rw [Finset.sum_comm, intervalIntegral.integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro k hk
    rw [intervalIntegral.integral_const_mul, integral_pow]
    calc
      _ = p.coeff k * (∑ i, weights i * nodes i ^ k) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      _ = _ := by
        rw [gauss_six_monomial nodes weights hroot hmoment k (Finset.mem_range.mp hk),
          one_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]
  · intro k _
    exact (continuous_const.mul (continuous_pow k)).intervalIntegrable _ _

/-- Exactness of the product rule on a separable cell term follows by
applying the one-dimensional rule in each coordinate. -/
theorem gauss_six_tensor_polynomials (nodes weights : Fin 6 → ℝ)
    (hroot : ∀ i, shiftedLegendreSix (nodes i) = 0)
    (hmoment : ∀ (n : ℕ), n < 6 → ∑ i, weights i * nodes i ^ n = 1 / ((n : ℝ) + 1))
    (p q : ℝ[X]) (hp : p.natDegree < 12) (hq : q.natDegree < 12) :
    (∑ j, ∑ i, weights i * weights j * p.eval (nodes i) * q.eval (nodes j)) =
      ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, p.eval x * q.eval y := by
  calc
    _ = (∑ i, weights i * p.eval (nodes i)) * (∑ j, weights j * q.eval (nodes j)) := by
      rw [mul_comm, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
    _ = _ := by
      rw [gauss_six_polynomial nodes weights hroot hmoment p hp,
        gauss_six_polynomial nodes weights hroot hmoment q hq]
      simp_rw [intervalIntegral.integral_mul_const]
      rw [intervalIntegral.integral_const_mul]

/-- Exact arithmetic in the Jacobi eigensystem produces the six-point rule
used by the implementation. The shifted nodes and first-row squared weights
integrate all polynomials of degree at most eleven on the unit interval. -/
theorem gaussJacobi_polynomial_exact (a b c d e : ℝ)
    (ha : a ^ 2 = 1 / 12) (hb : b ^ 2 = 1 / 15) (hc : c ^ 2 = 9 / 140)
    (hd : d ^ 2 = 4 / 63) (he : e ^ 2 = 25 / 396)
    (U : Matrix (Fin 6) (Fin 6) ℝ) (nodes : Fin 6 → ℝ)
    (hU : Uᵀ * U = 1) (hJ : centeredGaussJacobi a b c d e = U * diagonal nodes * Uᵀ)
    (p : ℝ[X]) (hp : p.natDegree < 12) :
    ∑ i, (U 0 i) ^ 2 * p.eval (nodes i + 1 / 2) = ∫ x in (0 : ℝ)..1, p.eval x :=
  gauss_six_polynomial (fun i => nodes i + 1 / 2) (fun i => (U 0 i) ^ 2)
    (gaussJacobi_nodes_are_roots a b c d e ha hb hc hd he U nodes hU hJ)
    (gaussJacobi_low_moments a b c d e ha hb U nodes hU hJ) p hp

end GaussQuadrature

end LRISAV.Coordinates
