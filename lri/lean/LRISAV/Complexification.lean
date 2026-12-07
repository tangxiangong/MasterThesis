import LRISAV.InverseFilter
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! A common complex Hilbert space for the real Stokes inverse operators.
A real Hilbert basis identifies the mass space with real square-summable
coordinates. The same index set is used for all complexified operators. -/

namespace LRISAV

open Filter
open scoped ComplexConjugate ENNReal RealInnerProductSpace Topology

variable {ι H : Type*}

private theorem two_toReal_pos : 0 < (2 : ℝ≥0∞).toReal := by norm_num

private theorem coordinate_norm_le {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : U →L[ℝ] V) (hf : ‖f‖ ≤ 1) (x : U) : ‖f x‖ ≤ ‖x‖ := by
  simpa only [one_mul] using (f.le_opNorm x).trans (mul_le_mul_of_nonneg_right hf (norm_nonneg x))

private theorem coordinate_mem {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : U →L[ℝ] V) (hf : ‖f‖ ≤ 1) (x : ℓ²(ι, U)) :
    Memℓp (fun i => f (x i)) 2 := by
  apply memℓp_gen
  exact Summable.of_nonneg_of_le
    (fun i => Real.rpow_nonneg (norm_nonneg _) _)
    (fun i => Real.rpow_le_rpow (norm_nonneg _) (coordinate_norm_le f hf (x i)) two_toReal_pos.le)
    ((lp.memℓp x).summable two_toReal_pos)

private noncomputable def coordinateContractingMap {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : U →L[ℝ] V) (hf : ‖f‖ ≤ 1) : ℓ²(ι, U) →L[ℝ] ℓ²(ι, V) := by
  let F : ℓ²(ι, U) →ₗ[ℝ] ℓ²(ι, V) := {
    toFun := fun x => ⟨fun i => f (x i), coordinate_mem f hf x⟩
    map_add' := by intro x y; apply lp.ext; funext i; exact f.map_add (x i) (y i)
    map_smul' := by intro r x; apply lp.ext; funext i; exact f.map_smul r (x i) }
  refine F.mkContinuous 1 ?_
  intro x
  rw [one_mul]
  apply lp.norm_le_of_tsum_le two_toReal_pos (norm_nonneg x)
  rw [lp.norm_rpow_eq_tsum two_toReal_pos]
  exact Summable.tsum_le_tsum
    (fun i => Real.rpow_le_rpow (norm_nonneg _) (coordinate_norm_le f hf (x i)) two_toReal_pos.le)
    ((coordinate_mem f hf x).summable two_toReal_pos) ((lp.memℓp x).summable two_toReal_pos)

private noncomputable def lpOfReal : ℓ²(ι, ℝ) →L[ℝ] ℓ²(ι, ℂ) :=
  coordinateContractingMap Complex.ofRealCLM Complex.ofRealCLM_norm.le

private noncomputable def lpReal : ℓ²(ι, ℂ) →L[ℝ] ℓ²(ι, ℝ) :=
  coordinateContractingMap Complex.reCLM Complex.reCLM_norm.le

private noncomputable def lpImag : ℓ²(ι, ℂ) →L[ℝ] ℓ²(ι, ℝ) :=
  coordinateContractingMap Complex.imCLM Complex.imCLM_norm.le

@[simp] private theorem lpOfReal_at (x : ℓ²(ι, ℝ)) (i : ι) : lpOfReal x i = (x i : ℂ) := rfl
@[simp] private theorem lpReal_at (x : ℓ²(ι, ℂ)) (i : ι) : lpReal x i = (x i).re := rfl
@[simp] private theorem lpImag_at (x : ℓ²(ι, ℂ)) (i : ι) : lpImag x i = (x i).im := rfl

private theorem lp_norm_sq {U : Type*} [NormedAddCommGroup U] (x : ℓ²(ι, U)) :
    ‖x‖ ^ 2 = ∑' i, ‖x i‖ ^ (2 : ℕ) := by
  calc
    ‖x‖ ^ 2 = ‖x‖ ^ (2 : ℝ≥0∞).toReal := by norm_cast
    _ = ∑' i, ‖x i‖ ^ (2 : ℝ≥0∞).toReal := lp.norm_rpow_eq_tsum two_toReal_pos x
    _ = _ := by norm_cast

private theorem lp_summable_sq {U : Type*} [NormedAddCommGroup U] (x : ℓ²(ι, U)) :
    Summable (fun i => ‖x i‖ ^ (2 : ℕ)) := by
  have h := (lp.memℓp x).summable two_toReal_pos
  convert h using 1
  funext i
  norm_cast

@[simp] private theorem lpOfReal_norm (x : ℓ²(ι, ℝ)) : ‖lpOfReal x‖ = ‖x‖ := by
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by norm_num : (2 : ℕ) ≠ 0)).mp
  rw [lp_norm_sq, lp_norm_sq]
  simp only [lpOfReal_at, Complex.norm_real]

private theorem lp_real_imag_norm_sq (z : ℓ²(ι, ℂ)) : ‖z‖ ^ 2 = ‖lpReal z‖ ^ 2 + ‖lpImag z‖ ^ 2 := by
  rw [lp_norm_sq, lp_norm_sq, lp_norm_sq, ← Summable.tsum_add
    (lp_summable_sq (lpReal z)) (lp_summable_sq (lpImag z))]
  apply tsum_congr
  intro i
  simp only [lpReal_at, lpImag_at, Real.norm_eq_abs, sq_abs, Complex.sq_norm, Complex.normSq_apply]
  ring

@[simp] private theorem lpReal_ofReal (x : ℓ²(ι, ℝ)) : lpReal (lpOfReal x) = x := by
  apply lp.ext
  funext i
  simp

@[simp] private theorem lpImag_ofReal (x : ℓ²(ι, ℝ)) : lpImag (lpOfReal x) = 0 := by
  apply lp.ext
  funext i
  simp

@[simp] private theorem lpReal_I_smul (z : ℓ²(ι, ℂ)) : lpReal (Complex.I • z) = -lpImag z := by
  apply lp.ext
  funext i
  simp [lp.coeFn_smul, Complex.mul_re]

@[simp] private theorem lpImag_I_smul (z : ℓ²(ι, ℂ)) : lpImag (Complex.I • z) = lpReal z := by
  apply lp.ext
  funext i
  simp [lp.coeFn_smul, Complex.mul_im]

private theorem lp_real_imag_sum (z : ℓ²(ι, ℂ)) : lpOfReal (lpReal z) + Complex.I • lpOfReal (lpImag z) = z := by
  apply lp.ext
  funext i
  simp [lp.coeFn_smul, mul_comm Complex.I, Complex.re_add_im]

private theorem lp_inner_ofReal (x y : ℓ²(ι, ℝ)) :
    inner ℂ (lpOfReal x) (lpOfReal y) = (inner ℝ x y : ℂ) := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  change (∑' i, inner ℂ (lpOfReal x i) (lpOfReal y i)) =
    Complex.ofRealCLM (∑' i, inner ℝ (x i) (y i))
  rw [Complex.ofRealCLM.map_tsum (lp.summable_inner x y)]
  apply tsum_congr
  intro i
  simp [RCLike.inner_apply, Complex.ofReal_mul]

end LRISAV

namespace LRISAV

open Filter
open scoped Topology

section Chart

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (b : HilbertBasis ι ℝ H)

/-- Embed the real mass space in complex square-summable coordinates using
one real Hilbert basis. -/
noncomputable def hilbertRealInclusion : H →L[ℝ] ℓ²(ι, ℂ) :=
  lpOfReal.comp b.repr.toContinuousLinearEquiv.toContinuousLinearMap

/-- Decode the real coefficients of a complex square-summable vector
using the same real Hilbert basis. -/
noncomputable def hilbertRealPart : ℓ²(ι, ℂ) →L[ℝ] H :=
  b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp lpReal

/-- Decode the imaginary coefficients of a complex square-summable vector
using the same real Hilbert basis. -/
noncomputable def hilbertImagPart : ℓ²(ι, ℂ) →L[ℝ] H :=
  b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp lpImag

@[simp] private theorem hilbertRealPart_inclusion (x : H) :
    hilbertRealPart b (hilbertRealInclusion b x) = x := by
  simp [hilbertRealPart, hilbertRealInclusion]

@[simp] private theorem hilbertImagPart_inclusion (x : H) :
    hilbertImagPart b (hilbertRealInclusion b x) = 0 := by
  simp [hilbertImagPart, hilbertRealInclusion]

@[simp] private theorem hilbertRealPart_I (z : ℓ²(ι, ℂ)) :
    hilbertRealPart b (Complex.I • z) = -hilbertImagPart b z := by
  simp [hilbertRealPart, hilbertImagPart]

@[simp] private theorem hilbertImagPart_I (z : ℓ²(ι, ℂ)) :
    hilbertImagPart b (Complex.I • z) = hilbertRealPart b z := by
  simp [hilbertRealPart, hilbertImagPart]

/-- The inclusion of the real mass space preserves its norm. -/
theorem hilbertRealInclusion_norm (x : H) : ‖hilbertRealInclusion b x‖ = ‖x‖ := by
  simp [hilbertRealInclusion]

private theorem chart_norm_sq (z : ℓ²(ι, ℂ)) :
    ‖z‖ ^ 2 = ‖hilbertRealPart b z‖ ^ 2 + ‖hilbertImagPart b z‖ ^ 2 := by
  simpa [hilbertRealPart, hilbertImagPart] using lp_real_imag_norm_sq z

private theorem chart_decomp (z : ℓ²(ι, ℂ)) :
    hilbertRealInclusion b (hilbertRealPart b z) + Complex.I •
      hilbertRealInclusion b (hilbertImagPart b z) = z := by
  simpa [hilbertRealInclusion, hilbertRealPart, hilbertImagPart] using lp_real_imag_sum z

private theorem chart_inner (x y : H) :
    inner ℂ (hilbertRealInclusion b x) (hilbertRealInclusion b y) = (inner ℝ x y : ℂ) := by
  simpa [hilbertRealInclusion, b.repr.inner_map_map] using lp_inner_ofReal (b.repr x) (b.repr y)

private noncomputable def complexifyAux (A : H →L[ℝ] H) : ℓ²(ι, ℂ) →L[ℝ] ℓ²(ι, ℂ) :=
  (hilbertRealInclusion b).comp (A.comp (hilbertRealPart b)) +
    Complex.I • (hilbertRealInclusion b).comp (A.comp (hilbertImagPart b))

private theorem complexifyAux_I (A : H →L[ℝ] H) (z : ℓ²(ι, ℂ)) :
    complexifyAux b A (Complex.I • z) = Complex.I • complexifyAux b A z := by
  simp only [complexifyAux, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, hilbertRealPart_I, hilbertImagPart_I, map_neg,
    smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, add_comm]

private theorem complex_smul_split (c : ℂ) (z : ℓ²(ι, ℂ)) :
    c • z = c.re • z + c.im • (Complex.I • z) := by
  rw [← algebraMap_smul ℂ c.re z, ← algebraMap_smul ℂ c.im (Complex.I • z),
    smul_smul, ← add_smul]
  change c • z = (↑c.re + ↑c.im * Complex.I) • z
  rw [Complex.re_add_im]

/-- Extend a real bounded operator complex-linearly in the chosen Hilbert
coordinates. The extension acts on the encoded real and imaginary parts
by the same real operator. -/
noncomputable def complexifyOperator (A : H →L[ℝ] H) : ℓ²(ι, ℂ) →L[ℂ] ℓ²(ι, ℂ) where
  toFun := complexifyAux b A
  cont := (complexifyAux b A).continuous
  map_add' := (complexifyAux b A).map_add
  map_smul' c z := by
    change complexifyAux b A (c • z) = c • complexifyAux b A z
    rw [complex_smul_split c z, map_add, map_smul, map_smul, complexifyAux_I,
      ← complex_smul_split]

private theorem complexify_apply (A : H →L[ℝ] H) (z : ℓ²(ι, ℂ)) :
    complexifyOperator b A z =
      hilbertRealInclusion b (A (hilbertRealPart b z)) +
        Complex.I • hilbertRealInclusion b (A (hilbertImagPart b z)) := rfl

@[simp] private theorem complexify_re (A : H →L[ℝ] H) (z : ℓ²(ι, ℂ)) :
    hilbertRealPart b (complexifyOperator b A z) = A (hilbertRealPart b z) := by
  simp [complexify_apply]

@[simp] private theorem complexify_im (A : H →L[ℝ] H) (z : ℓ²(ι, ℂ)) :
    hilbertImagPart b (complexifyOperator b A z) = A (hilbertImagPart b z) := by
  simp [complexify_apply]

/-- The complex extension agrees with the original real operator on
the embedded real space. -/
@[simp] theorem complexifyOperator_inclusion (A : H →L[ℝ] H) (x : H) :
    complexifyOperator b A (hilbertRealInclusion b x) = hilbertRealInclusion b (A x) := by
  simp [complexify_apply]

private theorem complexifyOperator_sub (A D : H →L[ℝ] H) :
    complexifyOperator b (A - D) = complexifyOperator b A - complexifyOperator b D := by
  apply ContinuousLinearMap.ext
  intro z
  simp only [ContinuousLinearMap.sub_apply, complexify_apply, map_sub, smul_sub]
  abel

/-- Complex extension preserves the operator norm. Both parts of a complex
input use the same real operator and satisfy the square-sum norm identity. -/
theorem complexifyOperator_norm (A : H →L[ℝ] H) : ‖complexifyOperator b A‖ = ‖A‖ := by
  apply le_antisymm
  · apply (complexifyOperator b A).opNorm_le_bound (norm_nonneg A)
    intro z
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    have ha := pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm (hilbertRealPart b z)) 2
    have hb := pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm (hilbertImagPart b z)) 2
    rw [chart_norm_sq b (complexifyOperator b A z), complexify_re, complexify_im, mul_pow,
      chart_norm_sq b z, mul_add]
    simpa only [mul_pow] using add_le_add ha hb
  · apply A.opNorm_le_bound (norm_nonneg _)
    intro x
    simpa only [complexifyOperator_inclusion, hilbertRealInclusion_norm] using
      (complexifyOperator b A).le_opNorm (hilbertRealInclusion b x)

/-- The extension into the common complex Hilbert space is isometric also
as a map between the real and complex spaces of bounded operators. -/
theorem complexifyOperator_isometry : Isometry (complexifyOperator b) := by
  apply Isometry.of_dist_eq
  intro A D
  rw [dist_eq_norm, dist_eq_norm, ← complexifyOperator_sub, complexifyOperator_norm]

private theorem chart_ext {x y : ℓ²(ι, ℂ)} (hx : hilbertRealPart b x = hilbertRealPart b y)
    (hy : hilbertImagPart b x = hilbertImagPart b y) : x = y := by
  calc
    x = _ := (chart_decomp b x).symm
    _ = _ := by rw [hx, hy, chart_decomp]

private theorem chart_inner_parts (x y : ℓ²(ι, ℂ)) :
    inner ℂ x y =
      (↑(inner ℝ (hilbertRealPart b x) (hilbertRealPart b y) +
        inner ℝ (hilbertImagPart b x) (hilbertImagPart b y)) : ℂ) +
      Complex.I * (↑(inner ℝ (hilbertRealPart b x) (hilbertImagPart b y) -
        inner ℝ (hilbertImagPart b x) (hilbertRealPart b y)) : ℂ) := by
  calc
    inner ℂ x y = inner ℂ
        (hilbertRealInclusion b (hilbertRealPart b x) + Complex.I •
          hilbertRealInclusion b (hilbertImagPart b x))
        (hilbertRealInclusion b (hilbertRealPart b y) + Complex.I •
          hilbertRealInclusion b (hilbertImagPart b y)) := by
      rw [chart_decomp, chart_decomp]
    _ = _ := by
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        chart_inner, Complex.ofReal_add, Complex.ofReal_sub]
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
      all_goals ring

variable [CompleteSpace H]

private theorem complexifyOperator_star (A : H →L[ℝ] H) :
    complexifyOperator b (star A) = star (complexifyOperator b A) := by
  rw [ContinuousLinearMap.star_eq_adjoint (complexifyOperator b A),
    ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [chart_inner_parts b (complexifyOperator b (star A) x) y,
    chart_inner_parts b x (complexifyOperator b A y)]
  simp only [complexify_re, complexify_im, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left]

/-- Complex extension is a real unital star-algebra homomorphism between
the bounded operator algebras. This preserves adjoints and composition. -/
noncomputable def complexifyOperatorHom : (H →L[ℝ] H) →⋆ₐ[ℝ] (ℓ²(ι, ℂ) →L[ℂ] ℓ²(ι, ℂ)) where
  toFun := complexifyOperator b
  map_one' := by
    apply ContinuousLinearMap.ext
    intro z
    apply chart_ext b <;> simp
  map_mul' A D := by
    apply ContinuousLinearMap.ext
    intro z
    apply chart_ext b <;> simp [ContinuousLinearMap.mul_apply]
  map_zero' := by
    apply ContinuousLinearMap.ext
    intro z
    apply chart_ext b <;> simp
  map_add' A D := by
    apply ContinuousLinearMap.ext
    intro z
    apply chart_ext b <;> simp
  commutes' r := by
    apply ContinuousLinearMap.ext
    intro z
    apply chart_ext b <;> simp [Algebra.algebraMap_eq_smul_one]
  map_star' := complexifyOperator_star b

/-- Positive real self-adjoint operators have positive complex extensions.
On a complex vector their quadratic form has real part equal to the
sum of the two real quadratic forms. -/
theorem complexifyOperator_positive {A : H →L[ℝ] H} (hA : A.IsPositive) :
    (complexifyOperator b A).IsPositive := by
  refine ⟨?_, ?_⟩
  · change star (complexifyOperator b A) = complexifyOperator b A
    rw [← complexifyOperator_star, hA.isSelfAdjoint.star_eq]
  · intro z
    change 0 ≤ (inner ℂ (complexifyOperator b A z) z).re
    rw [chart_inner_parts b (complexifyOperator b A z) z]
    simp only [complexify_re, complexify_im, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero,
      zero_mul, sub_zero, add_zero]
    exact add_nonneg (hA.re_inner_nonneg_left _) (hA.re_inner_nonneg_left _)

omit [CompleteSpace H] in
private theorem chart_real_norm_le (z : ℓ²(ι, ℂ)) : ‖hilbertRealPart b z‖ ≤ ‖z‖ := by
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (norm_nonneg _)
  rw [chart_norm_sq b z]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Restrict a complex operator to embedded real inputs and decode its
real part. On operators preserving the real space this is their exact
real restriction. The operation is bounded independently of refinement. -/
noncomputable def restrictComplexOperator :
    (ℓ²(ι, ℂ) →L[ℂ] ℓ²(ι, ℂ)) →L[ℝ] (H →L[ℝ] H) := by
  let L : (ℓ²(ι, ℂ) →L[ℂ] ℓ²(ι, ℂ)) →ₗ[ℝ] (H →L[ℝ] H) := {
    toFun T := (hilbertRealPart b).comp ((T.restrictScalars ℝ).comp (hilbertRealInclusion b))
    map_add' T U := by
      apply ContinuousLinearMap.ext
      intro x
      simp
    map_smul' c T := by
      apply ContinuousLinearMap.ext
      intro x
      simp }
  apply L.mkContinuous 1
  intro T
  rw [one_mul]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T)
  intro x
  change ‖hilbertRealPart b (T (hilbertRealInclusion b x))‖ ≤ ‖T‖ * ‖x‖
  exact (chart_real_norm_le b _).trans (by
    simpa only [hilbertRealInclusion_norm] using T.le_opNorm (hilbertRealInclusion b x))

omit [CompleteSpace H] in
/-- A real operator is recovered exactly by extending and then restricting
it through the common complex space. -/
@[simp] theorem restrict_complexifyOperator (A : H →L[ℝ] H) :
    restrictComplexOperator b (complexifyOperator b A) = A := by
  apply ContinuousLinearMap.ext
  intro x
  change hilbertRealPart b (complexifyOperator b A (hilbertRealInclusion b x)) = A x
  simp

private theorem cfc_mem_complexified_range (f : ℝ → ℝ) (A : H →L[ℝ] H) :
    cfc f (complexifyOperator b A) ∈ (complexifyOperatorHom b).range := by
  have hclosed : IsClosed ((complexifyOperatorHom b).range :
      Set (ℓ²(ι, ℂ) →L[ℂ] ℓ²(ι, ℂ))) :=
    (complexifyOperator_isometry b).isClosedEmbedding.isClosed_range
  have hself : complexifyOperator b A ∈ (complexifyOperatorHom b).range := ⟨A, rfl⟩
  exact StarAlgebra.elemental.le_of_mem hclosed hself (cfc_apply_mem_elemental _ _)

/-- Evaluate the real spectral multiplier on the common complexification
and return its action on the real mass space. -/
noncomputable def realOperatorCfc (f : ℝ → ℝ) (A : H →L[ℝ] H) : H →L[ℝ] H :=
  restrictComplexOperator b (cfc f (complexifyOperator b A))

/-- A real spectral multiplier of a complexified operator acts within the
real subspace. Its decoded operator extends back to exactly that
multiplier, since the real operator image is a closed star subalgebra. -/
theorem complexify_realOperatorCfc (f : ℝ → ℝ) (A : H →L[ℝ] H) :
    complexifyOperator b (realOperatorCfc b f A) = cfc f (complexifyOperator b A) := by
  obtain ⟨D, hD⟩ := cfc_mem_complexified_range b f A
  change complexifyOperator b D = _ at hD
  rw [realOperatorCfc, ← hD, restrict_complexifyOperator]

private theorem complexified_positive_spectrum_subset {A : H →L[ℝ] H} {M : ℝ}
    (hA : A.IsPositive) (hM : ‖A‖ ≤ M) :
    spectrum ℝ (complexifyOperator b A) ⊆ Set.Icc 0 M := by
  intro x hx
  have hnonneg := (ContinuousLinearMap.nonneg_iff_isPositive _).mpr (complexifyOperator_positive b hA)
  refine ⟨spectrum_nonneg_of_nonneg hnonneg hx, ?_⟩
  have h1 : ‖(1 : ℓ²(ι, ℂ) →L[ℂ] ℓ²(ι, ℂ))‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  calc
    x ≤ ‖x‖ := Real.le_norm_self x
    _ ≤ ‖complexifyOperator b A‖ * ‖(1 : ℓ²(ι, ℂ) →L[ℂ] ℓ²(ι, ℂ))‖ :=
      spectrum.norm_le_norm_mul_of_mem hx
    _ ≤ ‖A‖ := by
      rw [complexifyOperator_norm]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 (norm_nonneg A)
    _ ≤ M := hM

/-- Real positive inverse operators converging in norm give convergent
real heat and generator-applied heat filters at every fixed positive
step. The complex spectrum lies in one compact interval eventually. -/
theorem real_inverse_stokes_filters_tendsto {I : Type*} {l : Filter I}
    {K : I → H →L[ℝ] H} {K₀ : H →L[ℝ] H} {τ : ℝ}
    (ht : 0 < τ) (hK : Tendsto K l (𝓝 K₀)) (hp : ∀ᶠ i in l, (K i).IsPositive)
    (hp₀ : K₀.IsPositive) :
    Tendsto (fun i => realOperatorCfc b (inverseHeat τ) (K i)) l
      (𝓝 (realOperatorCfc b (inverseHeat τ) K₀)) ∧
    Tendsto (fun i => realOperatorCfc b (inverseHeatGraph τ) (K i)) l
      (𝓝 (realOperatorCfc b (inverseHeatGraph τ) K₀)) := by
  have he := ((complexifyOperator_isometry b).continuous.tendsto K₀).comp hK
  have hl : ‖K₀‖ < ‖K₀‖ + 1 := by linarith
  have hs : ∀ᶠ i in l, spectrum ℝ (complexifyOperator b (K i)) ⊆ Set.Icc 0 (‖K₀‖ + 1) := by
    filter_upwards [hp, hK.norm.eventually_le_const hl] with i hpi hi
    exact complexified_positive_spectrum_subset b hpi hi
  have hs₀ := complexified_positive_spectrum_subset b hp₀ hl.le
  obtain ⟨hheat, hgraph⟩ := inverse_stokes_filters_tendsto ht he
    (hp.mono fun i hi => (complexifyOperator_positive b hi).isSelfAdjoint)
    (complexifyOperator_positive b hp₀).isSelfAdjoint hs hs₀
  exact ⟨((restrictComplexOperator b).continuous.tendsto _).comp hheat,
    ((restrictComplexOperator b).continuous.tendsto _).comp hgraph⟩

/-- Reconstruct the real heat step by applying the inverse operator to
its generator-applied filter. The identity includes the Galerkin
operator's zero eigenvalues. -/
theorem real_inverse_stokes_filter_reconstruction {A : H →L[ℝ] H} {τ : ℝ}
    (ht : 0 < τ) (hA : A.IsPositive) :
    A * realOperatorCfc b (inverseHeatGraph τ) A = realOperatorCfc b (inverseHeat τ) A := by
  apply (complexifyOperator_isometry b).injective
  change complexifyOperatorHom b (_ * _) = _
  rw [map_mul]
  change complexifyOperator b A * complexifyOperator b (realOperatorCfc b (inverseHeatGraph τ) A) =
    complexifyOperator b (realOperatorCfc b (inverseHeat τ) A)
  rw [complexify_realOperatorCfc, complexify_realOperatorCfc]
  exact inverse_stokes_filter_reconstruction ht (complexifyOperator_positive b hA).isSelfAdjoint

/-- The real heat filter is contractive for every positive step. -/
theorem real_inverse_stokes_filter_contraction {A : H →L[ℝ] H} {τ : ℝ}
    (ht : 0 < τ) (hA : A.IsPositive) : ‖realOperatorCfc b (inverseHeat τ) A‖ ≤ 1 := by
  rw [← complexifyOperator_norm b, complexify_realOperatorCfc]
  exact inverse_stokes_filter_contraction ht fun _ hx =>
    (complexified_positive_spectrum_subset b hA le_rfl hx).1

end Chart

end LRISAV
