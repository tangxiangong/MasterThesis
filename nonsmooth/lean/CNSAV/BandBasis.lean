import CNSAV.Band
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Int.Interval

/-! Dyadic spectral projections for the finite element Stokes operator. -/

namespace CNSAV
open scoped BigOperators RealInnerProductSpace

section OrthonormalCoordinates

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Diagonal multiplication of a vector's orthonormal coordinates. -/
noncomputable def bandMultiplier (a : OrthonormalBasis ι ℝ V) (m : ι → ℝ) : V →ₗ[ℝ] V where
  toFun v := a.repr.symm (WithLp.toLp 2 (fun i => m i * a.repr v i))
  map_add' u v := by
    apply a.repr.injective
    apply PiLp.ext
    intro i
    simp [PiLp.add_apply, mul_add]
  map_smul' c v := by
    apply a.repr.injective
    apply PiLp.ext
    intro i
    simp [PiLp.smul_apply, mul_left_comm]

/-- The coefficient of the diagonally weighted vector. -/
@[simp] theorem repr_bandMultiplier (a : OrthonormalBasis ι ℝ V) (m : ι → ℝ) (v : V)
    (i : ι) :
    a.repr (bandMultiplier a m v) i = m i * a.repr v i := by
  simp [bandMultiplier]

/-- A pointwise absolute bound on coordinates gives the corresponding mass-norm bound. -/
theorem band_coordinate_norm_le (a : OrthonormalBasis ι ℝ V) (u v : V) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, |a.repr u i| ≤ C * |a.repr v i|) :
    ‖u‖ ≤ C * ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  rw [← a.repr.norm_map u, ← a.repr.norm_map v, mul_pow]
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  simpa only [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (h i) 2

/-- Express the squared mass norm in real modal coordinates. -/
theorem band_coordinate_norm_sq (a : OrthonormalBasis ι ℝ V) (v : V) :
    ‖v‖ ^ 2 = ∑ i, (a.repr v i) ^ 2 := by
  rw [← a.repr.norm_map v, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]

/-- Express the mass inner product in real modal coordinates. -/
theorem band_coordinate_inner (a : OrthonormalBasis ι ℝ V) (u v : V) :
    ⟪u, v⟫ = ∑ i, (a.repr u i) * (a.repr v i) := by
  rw [← a.sum_inner_mul_inner u v]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [a.repr_apply_apply, a.repr_apply_apply, real_inner_comm u (a i)]

end OrthonormalCoordinates

section StokesCoordinates

variable {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
private theorem stokes_isSymmetric (J : H ≃L[ℝ] V) : (stokesOperator J).toLinearMap.IsSymmetric :=
  stokesOperator_symmetric J

/-- Orthonormal eigenvectors of the unit-viscosity discrete Stokes operator. -/
noncomputable def stokesBasis (J : H ≃L[ℝ] V) :
    OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V :=
  (stokes_isSymmetric J).eigenvectorBasis rfl

/-- Eigenvalues indexed by the discrete Stokes eigenvectors. -/
noncomputable def stokesEigenvalue (J : H ≃L[ℝ] V) : Fin (Module.finrank ℝ V) → ℝ :=
  (stokes_isSymmetric J).eigenvalues rfl

/-- Applying the discrete Stokes operator scales each eigenvector by its eigenvalue. -/
theorem stokes_basis_apply (J : H ≃L[ℝ] V) (i : Fin (Module.finrank ℝ V)) :
    stokesOperator J (stokesBasis J i) = stokesEigenvalue J i • stokesBasis J i :=
  (stokes_isSymmetric J).apply_eigenvectorBasis rfl i

/-- The unit-viscosity discrete Stokes eigenvalues are strictly positive. -/
theorem stokes_eigenvalue_pos (J : H ≃L[ℝ] V) (i : Fin (Module.finrank ℝ V)) :
    0 < stokesEigenvalue J i := by
  let v := stokesBasis J i
  have hv : v ≠ 0 := (stokesBasis J).toBasis.ne_zero i
  have hJv : J.symm v ≠ 0 := fun he => hv (J.symm.injective (by simpa using he))
  have h := stokesOperator_energy J v
  have ev : stokesOperator J v = stokesEigenvalue J i • v := stokes_basis_apply J i
  rw [ev, real_inner_smul_left, (stokesBasis J).inner_eq_one i, mul_one] at h
  rw [h]
  exact pow_pos (norm_pos_iff.mpr hJv) 2

/-- Diagonal action of discrete Stokes on the coefficient of any vector. -/
@[simp] theorem stokes_basis_repr (J : H ≃L[ℝ] V) (v : V) (i : Fin (Module.finrank ℝ V)) :
    (stokesBasis J).repr (stokesOperator J v) i =
      stokesEigenvalue J i * (stokesBasis J).repr v i := by
  simpa only [stokesBasis, stokesEigenvalue, ContinuousLinearMap.coe_coe, mul_comm] using
    (stokes_isSymmetric J).eigenvectorBasis_apply_self_apply rfl v i

/-- Each coordinate contributes its Stokes eigenvalue times its squared amplitude
to the squared energy norm. -/
theorem stokes_coordinate_energy (J : H ≃L[ℝ] V) (v : V) :
    ‖J.symm v‖ ^ 2 = ∑ i, stokesEigenvalue J i * ((stokesBasis J).repr v i) ^ 2 := by
  rw [← stokesOperator_energy J v, band_coordinate_inner (stokesBasis J)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [stokes_basis_repr]; ring

/-- The index of the half-open dyadic interval containing the scaled eigenvalue. -/
noncomputable def stokesBandIndex (J : H ≃L[ℝ] V) (δ : ℝ) (i : Fin (Module.finrank ℝ V)) : ℤ :=
  ⌊Real.logb 2 (δ * stokesEigenvalue J i)⌋

/-- A discrete Stokes band projects onto the eigenmodes with the chosen index. -/
noncomputable def stokesBandProjection (J : H ≃L[ℝ] V) (δ : ℝ) (k : ℤ) : V →ₗ[ℝ] V :=
  bandMultiplier (stokesBasis J) (fun i => if stokesBandIndex J δ i = k then 1 else 0)

/-- The finite set of nonempty Stokes bands. -/
noncomputable def stokesBandSupport (J : H ≃L[ℝ] V) (δ : ℝ) : Finset ℤ :=
  Finset.univ.image (stokesBandIndex J δ)

/-- The lower endpoint of a dyadic band. -/
noncomputable def stokesBandLower (δ : ℝ) (k : ℤ) : ℝ := (2 : ℝ)^k / δ

/-- An eigenvalue in a band is between its lower endpoint and twice that endpoint. -/
theorem stokes_band_eigenvalue (J : H ≃L[ℝ] V) {δ : ℝ} (hδ : 0 < δ)
    {i : Fin (Module.finrank ℝ V)} {k : ℤ} (hi : stokesBandIndex J δ i = k) :
    stokesBandLower δ k ≤ stokesEigenvalue J i ∧ stokesEigenvalue J i < 2 * stokesBandLower δ k := by
  have hp := mul_pos hδ (stokes_eigenvalue_pos J i)
  have hlo := Int.floor_le (Real.logb 2 (δ * stokesEigenvalue J i))
  have hhi := Int.lt_floor_add_one (Real.logb 2 (δ * stokesEigenvalue J i))
  change ((stokesBandIndex J δ i : ℤ) : ℝ) ≤ _ at hlo
  change _ < ((stokesBandIndex J δ i : ℤ) : ℝ) + 1 at hhi
  rw [hi] at hlo hhi
  have hleft := (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hp).mp hlo
  have hright := (Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) hp).mp hhi
  rw [Real.rpow_intCast] at hleft
  rw [← Int.cast_one, ← Int.cast_add, Real.rpow_intCast, zpow_add_one₀] at hright
  · constructor
    · exact (div_le_iff₀ hδ).2 (by simpa only [mul_comm] using hleft)
    · rw [stokesBandLower, ← mul_div_assoc]
      exact (lt_div_iff₀ hδ).2 (by simpa only [mul_comm] using hright)
  · norm_num

/-- A band projection keeps the coordinate on the band and zeroes every other one. -/
@[simp] theorem stokes_band_repr (J : H ≃L[ℝ] V) (δ : ℝ) (k : ℤ) (v : V)
    (i : Fin (Module.finrank ℝ V)) :
    (stokesBasis J).repr (stokesBandProjection J δ k v) i =
      if stokesBandIndex J δ i = k then (stokesBasis J).repr v i else 0 := by
  by_cases hi : stokesBandIndex J δ i = k <;> simp [stokesBandProjection, hi]

/-- Every band projection is self-adjoint. -/
theorem stokes_band_symmetric (J : H ≃L[ℝ] V) (δ : ℝ) (k : ℤ) :
    (stokesBandProjection J δ k).IsSymmetric := by
  intro u v
  simp only [band_coordinate_inner (stokesBasis J), stokes_band_repr]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : stokesBandIndex J δ i = k <;> simp [hi]

/-- The projection fixes its range. -/
theorem stokes_band_idempotent (J : H ≃L[ℝ] V) (δ : ℝ) (k : ℤ) (v : V) :
    stokesBandProjection J δ k (stokesBandProjection J δ k v) = stokesBandProjection J δ k v := by
  apply (stokesBasis J).repr.injective
  apply PiLp.ext
  intro i
  by_cases hi : stokesBandIndex J δ i = k <;> simp [hi]

/-- The Stokes operator preserves the projected bands. -/
theorem stokes_band_comm (J : H ≃L[ℝ] V) (δ : ℝ) (k : ℤ) (v : V) :
    stokesOperator J (stokesBandProjection J δ k v) =
      stokesBandProjection J δ k (stokesOperator J v) := by
  apply (stokesBasis J).repr.injective
  apply PiLp.ext
  intro i
  by_cases hi : stokesBandIndex J δ i = k <;> simp [hi]

/-- A band projection contracts the mass norm. -/
theorem stokes_band_contract (J : H ≃L[ℝ] V) (δ : ℝ) (k : ℤ) (v : V) :
    ‖stokesBandProjection J δ k v‖ ≤ ‖v‖ := by
  rw [← one_mul ‖v‖]
  apply band_coordinate_norm_le (stokesBasis J) _ _ zero_le_one
  intro i
  by_cases hi : stokesBandIndex J δ i = k <;> simp [hi]

/-- A band projection contracts the energy norm. -/
theorem stokes_band_energy_contract (J : H ≃L[ℝ] V) (δ : ℝ) (k : ℤ) (v : V) :
    ‖J.symm (stokesBandProjection J δ k v)‖ ≤ ‖J.symm v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [stokes_coordinate_energy, stokes_band_repr]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : stokesBandIndex J δ i = k
  · simp [hi]
  · simpa [hi] using mul_nonneg (stokes_eigenvalue_pos J i).le
      (sq_nonneg ((stokesBasis J).repr v i))

/-- The Stokes eigenvalue band bounds the energy norm above and below. -/
theorem stokes_band_energy (J : H ≃L[ℝ] V) {δ : ℝ} (hδ : 0 < δ) (k : ℤ) (v : V) :
    let p := stokesBandProjection J δ k v
    let l := stokesBandLower δ k
    l * ‖p‖ ^ 2 ≤ ‖J.symm p‖ ^ 2 ∧ ‖J.symm p‖ ^ 2 ≤ (2*l) * ‖p‖ ^ 2 := by
  dsimp only
  rw [stokes_coordinate_energy J, band_coordinate_norm_sq (stokesBasis J), Finset.mul_sum,
    Finset.mul_sum]
  simp only [stokes_band_repr]
  constructor <;> refine Finset.sum_le_sum fun i _ => ?_ <;>
    by_cases hi : stokesBandIndex J δ i = k
  · simp only [hi, if_true]
    exact mul_le_mul_of_nonneg_right (stokes_band_eigenvalue J hδ hi).1 (sq_nonneg _)
  · simp [hi]
  · simp only [hi, if_true]
    exact mul_le_mul_of_nonneg_right (stokes_band_eigenvalue J hδ hi).2.le (sq_nonneg _)
  · simp [hi]

/-- The operator norm on a band is bounded above by the upper endpoint of the band. -/
theorem stokes_band_operator_bound (J : H ≃L[ℝ] V) {δ : ℝ} (hδ : 0 < δ) (k : ℤ) (v : V) :
    ‖stokesOperator J (stokesBandProjection J δ k v)‖ ≤
      (2 * stokesBandLower δ k) * ‖stokesBandProjection J δ k v‖ := by
  apply band_coordinate_norm_le (stokesBasis J) _ _ (by unfold stokesBandLower; positivity)
  intro i
  simp only [stokes_basis_repr, stokes_band_repr]
  by_cases hi : stokesBandIndex J δ i = k
  · rw [if_pos hi, abs_mul, abs_of_pos (stokes_eigenvalue_pos J i)]
    exact mul_le_mul_of_nonneg_right (stokes_band_eigenvalue J hδ hi).2.le (abs_nonneg _)
  · simp [hi]

/-- The lower endpoint controls the mass norm of a band by its Stokes image. -/
theorem stokes_band_operator_lower (J : H ≃L[ℝ] V) {δ : ℝ} (hδ : 0 < δ) (k : ℤ) (v : V) :
    ‖stokesBandProjection J δ k v‖ ≤
      (stokesBandLower δ k)⁻¹ * ‖stokesOperator J v‖ := by
  have hL : 0 < stokesBandLower δ k := by unfold stokesBandLower; positivity
  apply band_coordinate_norm_le (stokesBasis J) _ _ (inv_nonneg.mpr hL.le)
  intro i
  simp only [stokes_basis_repr, stokes_band_repr]
  by_cases hi : stokesBandIndex J δ i = k
  · rw [if_pos hi, abs_mul, abs_of_pos (stokes_eigenvalue_pos J i), ← mul_assoc]
    have he : 1 ≤ (stokesBandLower δ k)⁻¹ * stokesEigenvalue J i := by
      rw [← div_eq_inv_mul, le_div_iff₀ hL, one_mul]
      exact (stokes_band_eigenvalue J hδ hi).1
    simpa using mul_le_mul_of_nonneg_right he (abs_nonneg ((stokesBasis J).repr v i))
  · simp only [if_neg hi, abs_zero]
    positivity

/-- The sum of the nonempty dyadic bands reconstructs the original vector. -/
theorem stokes_band_reconstruction (J : H ≃L[ℝ] V) (δ : ℝ) (v : V) :
    ∑ k ∈ stokesBandSupport J δ, stokesBandProjection J δ k v = v := by
  apply (stokesBasis J).repr.injective
  apply PiLp.ext
  intro i
  let coord : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) →ₗ[ℝ] ℝ := PiLp.projₗ 2 _ i
  change coord ((stokesBasis J).repr
    (∑ k ∈ stokesBandSupport J δ, stokesBandProjection J δ k v)) =
    coord ((stokesBasis J).repr v)
  rw [map_sum, map_sum]
  change (∑ k ∈ stokesBandSupport J δ,
    (stokesBasis J).repr (stokesBandProjection J δ k v) i) = (stokesBasis J).repr v i
  simp [stokesBandSupport]


/-- The squared energy norms of the band projections sum to that of the full vector. -/
theorem stokes_band_energy_sum (J : H ≃L[ℝ] V) (δ : ℝ) (v : V) :
    ∑ k ∈ stokesBandSupport J δ, ‖J.symm (stokesBandProjection J δ k v)‖ ^ 2 =
      ‖J.symm v‖ ^ 2 := by
  simp only [stokes_coordinate_energy, stokes_band_repr]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  simp only [apply_ite (fun x : ℝ => x ^ 2), zero_pow (by decide : (2 : ℕ) ≠ 0),
    Finset.sum_ite_eq]
  simp [stokesBandSupport]

/-- If the energy and mass norms give a uniform positive spectral lower bound
and a finite upper bound, the number of nonempty dyadic bands grows logarithmically
in their ratio. The estimate is independent of the location of the first band. -/
theorem stokes_band_support_card (J : H ≃L[ℝ] V) {δ lower upper : ℝ} (hδ : 0 < δ)
    (hl : 0 < lower) (hlu : lower ≤ upper)
    (lower_bound : ∀ v, lower * ‖v‖ ^ 2 ≤ ‖J.symm v‖ ^ 2)
    (upper_bound : ∀ v, ‖stokesOperator J v‖ ≤ upper * ‖v‖) :
    ((stokesBandSupport J δ).card : ℝ) ≤ 2 + Real.logb 2 (upper / lower) := by
  have hp := hl.trans_le hlu
  let a := Real.logb 2 (δ * lower)
  let b := Real.logb 2 (δ * upper)
  have hmono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
      Real.logb 2 (δ*x) ≤ Real.logb 2 (δ*y) :=
    Real.logb_le_logb_of_le (by norm_num) (mul_pos hδ hx)
      (mul_le_mul_of_nonneg_left hxy hδ.le)
  have hab : a ≤ b := hmono hl hlu
  have range : stokesBandSupport J δ ⊆ Finset.Icc ⌊a⌋ ⌊b⌋ := by
    intro k hk
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
    let v := stokesBasis J i
    have hv : ‖v‖ = 1 := (stokesBasis J).norm_eq_one i
    have he : stokesOperator J v = stokesEigenvalue J i • v := stokes_basis_apply J i
    have e : ‖J.symm v‖ ^ 2 = stokesEigenvalue J i := by
      rw [← stokesOperator_energy J v, he, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hv, one_pow, mul_one]
    have ll : lower ≤ stokesEigenvalue J i := by simpa [e, hv] using lower_bound v
    have ub : stokesEigenvalue J i ≤ upper := by
      simpa only [he, norm_smul, Real.norm_eq_abs, abs_of_pos (stokes_eigenvalue_pos J i),
        hv, mul_one] using upper_bound v
    exact Finset.mem_Icc.mpr ⟨Int.floor_mono (hmono hl ll),
      Int.floor_mono (hmono (stokes_eigenvalue_pos J i) ub)⟩
  have hc : ((Finset.Icc ⌊a⌋ ⌊b⌋).card : ℝ) = (⌊b⌋ : ℤ) + 1 - (⌊a⌋ : ℤ) := by
    have hi := Int.card_Icc_of_le ⌊a⌋ ⌊b⌋ (by have := Int.floor_mono hab; omega)
    exact_mod_cast hi
  have hdiv : Real.logb 2 (upper/lower) = b-a := by
    have ratio : upper/lower = (δ*upper)/(δ*lower) := by field_simp
    rw [ratio, Real.logb_div (mul_pos hδ hp).ne' (mul_pos hδ hl).ne']
  calc
    ((stokesBandSupport J δ).card : ℝ) ≤ ((Finset.Icc ⌊a⌋ ⌊b⌋).card : ℝ) := by
      exact_mod_cast Finset.card_le_card range
    _ ≤ 2 + Real.logb 2 (upper/lower) := by
      rw [hc, hdiv]
      linarith only [Int.floor_le b, Int.lt_floor_add_one a]

/-- Discrete Agmon interpolation on each band and energy orthogonality yield
the logarithmic maximum-norm bound with constants given by the spectral range. -/
theorem stokes_band_logarithmic_bound (J : H ≃L[ℝ] V) (supNorm : Seminorm ℝ V)
    {lower upper C : ℝ} (hl : 0 < lower) (hlu : lower ≤ upper) (hC : 0 ≤ C)
    (lower_bound : ∀ v, lower * ‖v‖ ^ 2 ≤ ‖J.symm v‖ ^ 2)
    (upper_bound : ∀ v, ‖stokesOperator J v‖ ≤ upper * ‖v‖)
    (agmon : ∀ v, supNorm v ≤ C * Real.sqrt (‖v‖ * ‖stokesOperator J v‖)) (v : V) :
    supNorm v ≤ C * Real.sqrt 2 * Real.sqrt (2 + Real.logb 2 (upper/lower)) * ‖J.symm v‖ := by
  let s := stokesBandSupport J 1
  let p k := stokesBandProjection J 1 k v
  have hk (k : ℤ) : supNorm (p k) ≤ (C * Real.sqrt 2) * ‖J.symm (p k)‖ := by
    let r := stokesBandLower 1 k
    have a : ‖stokesOperator J (p k)‖ ≤ (2 * r) * ‖p k‖ :=
      stokes_band_operator_bound J zero_lt_one k v
    have b : r * ‖p k‖ ^ 2 ≤ ‖J.symm (p k)‖ ^ 2 :=
      (stokes_band_energy J zero_lt_one k v).1
    have sq : ‖p k‖ * ‖stokesOperator J (p k)‖ ≤ 2 * ‖J.symm (p k)‖ ^ 2 := by
      nlinarith only [mul_le_mul_of_nonneg_left a (norm_nonneg (p k)), b]
    calc
      supNorm (p k) ≤ C * Real.sqrt (‖p k‖ * ‖stokesOperator J (p k)‖) := agmon _
      _ ≤ C * Real.sqrt (2 * ‖J.symm (p k)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt sq) hC
      _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq (norm_nonneg _),
          mul_assoc]
  have sum_sem (ss : Finset ℤ) :
      supNorm (∑ k ∈ ss, p k) ≤ ∑ k ∈ ss, supNorm (p k) := by
    classical
    induction ss using Finset.induction_on with
    | empty => simp
    | @insert k ss hss ih =>
      simp only [Finset.sum_insert hss]
      exact (map_add_le_add supNorm _ _).trans (add_le_add_left ih _)
  have cauchy : ∑ k ∈ s, ‖J.symm (p k)‖ ≤ Real.sqrt s.card * ‖J.symm v‖ := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt s (fun _ => (1:ℝ)) (fun k => ‖J.symm (p k)‖)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
    rw [show (∑ k ∈ s, ‖J.symm (p k)‖ ^ 2) = ‖J.symm v‖ ^ 2 from
      stokes_band_energy_sum J 1 v, Real.sqrt_sq (norm_nonneg _)] at h
    exact h
  have card := stokes_band_support_card J zero_lt_one hl hlu lower_bound upper_bound
  change (s.card : ℝ) ≤ _ at card
  calc
    supNorm v = supNorm (∑ k ∈ s, p k) :=
      congrArg supNorm (stokes_band_reconstruction J 1 v).symm
    _ ≤ ∑ k ∈ s, supNorm (p k) := sum_sem s
    _ ≤ (C * Real.sqrt 2) * ∑ k ∈ s, ‖J.symm (p k)‖ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => hk k
    _ ≤ (C * Real.sqrt 2) * (Real.sqrt s.card * ‖J.symm v‖) :=
      mul_le_mul_of_nonneg_left cauchy (mul_nonneg hC (Real.sqrt_nonneg _))
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt card)
        (mul_nonneg hC (Real.sqrt_nonneg _))) (norm_nonneg _)

/-- The squared constant for the logarithmic maximum-norm estimate
under a common Poincaré, inverse and Agmon constant. -/
noncomputable def stokesMeshLogConstant (C : ℝ) : ℝ :=
  2 * C^2 * (2 + 4 * Real.logb 2 C + 2 / Real.log 2)

/-- The inverse inequality puts the spectrum below a multiple of
`h⁻²`. The maximum-norm square therefore has at most logarithmic
growth in the mesh size relative to the energy square. -/
theorem stokes_mesh_logarithmic_bound (J : H ≃L[ℝ] V) (supNorm : Seminorm ℝ V)
    {h C : ℝ} (hh : 0 < h) (hC : 1 ≤ C)
    (poincare : ∀ v, ‖v‖ ≤ C * ‖J.symm v‖)
    (inverse : ∀ v, ‖J.symm v‖ ≤ (C/h) * ‖v‖)
    (agmon : ∀ v, supNorm v ≤ C * Real.sqrt (‖v‖ * ‖stokesOperator J v‖)) (v : V) :
    (supNorm v)^2 ≤ stokesMeshLogConstant C * (1 + |Real.log h|) * ‖J.symm v‖^2 := by
  have cpos := zero_lt_one.trans_le hC
  let q : ℝ := max 1 h⁻¹
  have hq : 1 ≤ q := le_max_left _ _
  have hqp := zero_lt_one.trans_le hq
  let lower := (C⁻¹)^2
  let upper := (C*q)^2
  have hlower : 0 < lower := by dsimp [lower]; positivity
  have hlower_upper : lower ≤ upper := by
    apply pow_le_pow_left₀ (by positivity)
    exact ((inv_le_one₀ cpos).2 hC).trans (one_le_mul_of_one_le_of_one_le hC hq)
  have hl v : lower * ‖v‖ ^ 2 ≤ ‖J.symm v‖ ^ 2 := by
    have hv : C⁻¹ * ‖v‖ ≤ ‖J.symm v‖ := by
      rw [← div_eq_inv_mul, div_le_iff₀ cpos, mul_comm]
      exact poincare v
    simpa only [lower, mul_pow] using pow_le_pow_left₀ (by positivity) hv 2
  have scalar_bound (i : Fin (Module.finrank ℝ V)) : stokesEigenvalue J i ≤ upper := by
    let z := stokesBasis J i
    have hz : ‖z‖ = 1 := (stokesBasis J).norm_eq_one i
    have hc : C/h ≤ C*q := by
      apply (div_le_iff₀ hh).2
      have hq_mul := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) h⁻¹) hh.le
      rw [inv_mul_cancel₀ hh.ne'] at hq_mul
      simpa only [mul_one, ← mul_assoc] using mul_le_mul_of_nonneg_left hq_mul cpos.le
    have h := (inverse z).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
    rw [hz, mul_one] at h
    have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
    have he : stokesOperator J z = stokesEigenvalue J i • z := stokes_basis_apply J i
    rwa [← stokesOperator_energy J z, he, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hz, one_pow, mul_one] at hs
  have hu v : ‖stokesOperator J v‖ ≤ upper * ‖v‖ := by
    apply band_coordinate_norm_le (stokesBasis J) _ _ (sq_nonneg _)
    intro i
    rw [stokes_basis_repr, abs_mul, abs_of_pos (stokes_eigenvalue_pos J i)]
    exact mul_le_mul_of_nonneg_right (scalar_bound i) (abs_nonneg _)
  have raw := stokes_band_logarithmic_bound J supNorm hlower hlower_upper cpos.le hl hu agmon v
  have rp : 0 ≤ 2 + Real.logb 2 (upper/lower) :=
    (by positivity : (0 : ℝ) ≤ 2).trans (le_add_of_nonneg_right
      (Real.logb_nonneg (by norm_num) ((one_le_div hlower).2 hlower_upper)))
  have raw_sq := pow_le_pow_left₀ (apply_nonneg supNorm v) raw 2
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    Real.sq_sqrt rp] at raw_sq
  have log_ratio : Real.logb 2 (upper/lower) = 4 * Real.logb 2 C + 2 * Real.logb 2 q := by
    have r : upper/lower = (C*C*q)^2 := by
      dsimp [upper, lower]
      field_simp
    rw [r, Real.logb_pow, Real.logb_mul (mul_pos cpos cpos).ne' hqp.ne',
      Real.logb_mul cpos.ne' cpos.ne']
    norm_num
    ring
  have qlog : Real.logb 2 q ≤ |Real.log h| / Real.log 2 := by
    unfold Real.logb q
    apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
    by_cases hq' : 1 ≤ h⁻¹
    · rw [max_eq_right hq', Real.log_inv]
      exact neg_le_abs _
    · rw [max_eq_left (le_of_not_ge hq'), Real.log_one]
      exact abs_nonneg _
  have logC : 0 ≤ Real.logb 2 C := Real.logb_nonneg (by norm_num) hC
  have log2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have comp : 2 + Real.logb 2 (upper/lower) ≤
      (2 + 4 * Real.logb 2 C + 2 / Real.log 2) * (1 + |Real.log h|) := by
    rw [log_ratio]
    have qbound : 2 * Real.logb 2 q ≤ (2 / Real.log 2) * |Real.log h| := by
      convert mul_le_mul_of_nonneg_left qlog (by norm_num : (0 : ℝ) ≤ 2) using 1
      ring
    nlinarith only [qbound, div_nonneg (by norm_num : (0 : ℝ) ≤ 2) log2.le,
      abs_nonneg (Real.log h), mul_nonneg logC (abs_nonneg (Real.log h))]
  apply raw_sq.trans
  unfold stokesMeshLogConstant
  have := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left comp (by positivity : 0 ≤ C^2 * 2)) (sq_nonneg ‖J.symm v‖)
  convert this using 1
  ring

/-- If the startup step times the mesh logarithm is bounded, the
initial maximum-norm square times that step is uniformly bounded. -/
theorem stokes_weighted_initial_maximum (J : H ≃L[ℝ] V) (supNorm : Seminorm ℝ V)
    {h C δ K : ℝ} (hh : 0 < h) (hC : 1 ≤ C) (hδ : 0 ≤ δ)
    (startup : δ * (1 + |Real.log h|) ≤ K)
    (poincare : ∀ v, ‖v‖ ≤ C * ‖J.symm v‖)
    (inverse : ∀ v, ‖J.symm v‖ ≤ (C/h) * ‖v‖)
    (agmon : ∀ v, supNorm v ≤ C * Real.sqrt (‖v‖ * ‖stokesOperator J v‖)) (v : V) :
    δ * (supNorm v)^2 ≤ stokesMeshLogConstant C * K * ‖J.symm v‖^2 := by
  have hm : 0 ≤ stokesMeshLogConstant C := by
    unfold stokesMeshLogConstant
    have h := Real.logb_nonneg (by norm_num : (1:ℝ) < 2) hC
    positivity
  have max_bound := stokes_mesh_logarithmic_bound J supNorm hh hC poincare inverse agmon v
  calc
    _ ≤ δ * (stokesMeshLogConstant C * (1+|Real.log h|) * ‖J.symm v‖^2) :=
      mul_le_mul_of_nonneg_left max_bound hδ
    _ = stokesMeshLogConstant C * (δ * (1+|Real.log h|)) * ‖J.symm v‖^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left startup hm) (sq_nonneg _)

/-- Logarithmic mesh control suffices for the startup load condition whenever
the mass norm of the load is bounded by twice the advector's maximum norm
times its energy norm. -/
theorem stokes_weighted_initial_load (J : H ≃L[ℝ] V) (supNorm : Seminorm ℝ V)
    {h C δ K : ℝ} (hh : 0 < h) (hC : 1 ≤ C) (hδ : 0 ≤ δ)
    (startup : δ * (1 + |Real.log h|) ≤ K)
    (poincare : ∀ v, ‖v‖ ≤ C * ‖J.symm v‖)
    (inverse : ∀ v, ‖J.symm v‖ ≤ (C/h) * ‖v‖)
    (agmon : ∀ v, supNorm v ≤ C * Real.sqrt (‖v‖ * ‖stokesOperator J v‖))
    (v G : V) (load : ‖G‖ ≤ 2 * supNorm v * ‖J.symm v‖) :
    δ * ‖G‖ ^ 2 ≤ 4 * stokesMeshLogConstant C * K * ‖J.symm v‖ ^ 4 := by
  have hs := stokes_weighted_initial_maximum J supNorm hh hC hδ startup poincare inverse agmon v
  have g := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) load 2) hδ
  calc
    _ ≤ δ * (2 * supNorm v * ‖J.symm v‖) ^ 2 := g
    _ = 4 * (δ * (supNorm v)^2) * ‖J.symm v‖ ^ 2 := by ring
    _ ≤ 4 * (stokesMeshLogConstant C * K * ‖J.symm v‖^2) * ‖J.symm v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num)) (sq_nonneg _)
    _ = _ := by ring

/-- The spectral theorem produces the dyadic projections on every finite
element space, with no bound on the dimension or on the mesh size. -/
theorem stokes_bands (J : H ≃L[ℝ] V) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (s : Finset ℤ) (b : ∀ k : ℤ, StokesBand J ((2 : ℝ)^k / δ)),
      ∀ v, ∑ k ∈ s, (b k).P v = v := by
  let b : ∀ k : ℤ, StokesBand J ((2 : ℝ)^k / δ) := fun k =>
    { P := stokesBandProjection J δ k
      mass := stokes_band_contract J δ k
      energy := stokes_band_energy_contract J δ k
      lower := fun v => (stokes_band_energy J hδ k v).1
      upper := stokes_band_operator_bound J hδ k
      commute := fun v => (stokes_band_comm J δ k v).symm
      orth := fun v => by
        calc
          ⟪v, stokesBandProjection J δ k v⟫ =
              ⟪v, stokesBandProjection J δ k (stokesBandProjection J δ k v)⟫ :=
            congrArg (fun z => ⟪v, z⟫) (stokes_band_idempotent J δ k v).symm
          _ = ⟪stokesBandProjection J δ k v, stokesBandProjection J δ k v⟫ :=
            (stokes_band_symmetric J δ k v (stokesBandProjection J δ k v)).symm
          _ = ‖stokesBandProjection J δ k v‖ ^ 2 := real_inner_self_eq_norm_sq _ }
  exact ⟨stokesBandSupport J δ, b, stokes_band_reconstruction J δ⟩

end StokesCoordinates
end CNSAV
