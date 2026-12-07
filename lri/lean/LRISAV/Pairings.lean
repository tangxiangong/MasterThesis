import LRISAV.FiniteElement
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Data.ENNReal.Inv
import Mathlib.Tactic.NormNum

/-!
# The Navier–Stokes convection forms

The finite element convection is the mass projection of a physical
pointwise load. The no-slip Green identity gives the derivative transfer.
-/

namespace LRISAV.Pairings

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (μ : Measure Ω)

/-- The integral of the unskewed convection pairing. Here D is the weak
gradient of the advected field. -/
noncomputable def advective (a : Ω → E) (D : Ω → E →L[ℝ] E) (z : Ω → E) : ℝ :=
  ∫ x, ⟪D x (a x), z x⟫ ∂μ

private theorem advective_measurable (a : Ω → E) (D : Ω → E →L[ℝ] E)
    (ha : AEStronglyMeasurable a μ) (hD : AEStronglyMeasurable D μ) :
    AEStronglyMeasurable (fun x => D x (a x)) μ := by
  have heval : Continuous (fun q : (E →L[ℝ] E) × E => q.1 q.2) := by fun_prop
  exact heval.comp_aestronglyMeasurable (hD.prodMk ha)

private theorem advective_load_holder (a : Ω → E) (D : Ω → E →L[ℝ] E)
    (p q r : ℝ≥0∞) [ENNReal.HolderTriple p q r]
    (ha : AEStronglyMeasurable a μ) (hD : AEStronglyMeasurable D μ) :
    eLpNorm (fun x => D x (a x)) r μ ≤ eLpNorm D p μ * eLpNorm a q μ := by
  simpa using (eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm (p := p) (q := q) (r := r)
    hD ha (fun f x => f x) 1 (Filter.Eventually.of_forall (fun x => by
      simpa using (D x).le_opNorm (a x))))

/-- Hölder for the integrated convection density with derivative,
advector and test exponents p, q and s. The intermediate exponent r
is Hölder conjugate to s. -/
theorem advective_holder (a : Ω → E) (D : Ω → E →L[ℝ] E) (z : Ω → E)
    (p q r s : ℝ≥0∞) [ENNReal.HolderTriple p q r] [ENNReal.HolderConjugate r s]
    (ha : AEStronglyMeasurable a μ) (hD : AEStronglyMeasurable D μ)
    (hz : AEStronglyMeasurable z μ)
    {A B Z : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hZ : 0 ≤ Z)
    (haq : eLpNorm a q μ ≤ ENNReal.ofReal A) (hDp : eLpNorm D p μ ≤ ENNReal.ofReal B)
    (hzs : eLpNorm z s μ ≤ ENNReal.ofReal Z) :
    |advective μ a D z| ≤ A * B * Z := by
  let v := fun x => D x (a x)
  have hv := advective_measurable μ a D ha hD
  have htest : eLpNorm (fun x => ⟪v x, z x⟫) 1 μ ≤ eLpNorm v r μ * eLpNorm z s μ := by
    simpa using (eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm (p := r) (q := s) (r := 1)
      hv hz (fun u w => ⟪u, w⟫) 1 (Filter.Eventually.of_forall (fun x => by
        simpa using abs_real_inner_le_norm (v x) (z x))))
  have hnorm := enorm_integral_le_lintegral_enorm (μ := μ) (fun x => ⟪v x, z x⟫)
  rw [← eLpNorm_one_eq_lintegral_enorm] at hnorm
  have h := (hnorm.trans htest).trans
    (mul_le_mul' (advective_load_holder μ a D p q r ha hD) le_rfl)
  have h' := h.trans (mul_le_mul' (mul_le_mul' hDp haq) hzs)
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top) h'
  rw [Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hA, ENNReal.toReal_ofReal hB,
    ENNReal.toReal_ofReal hZ] at hreal
  simpa only [mul_comm B A, advective, v] using hreal

private theorem holder_triple_of_real {p q r : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) (h : p⁻¹ + q⁻¹ = r⁻¹) :
    ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal q) (ENNReal.ofReal r) := by
  constructor
  rw [← ENNReal.ofReal_inv_of_pos hp, ← ENNReal.ofReal_inv_of_pos hq,
    ← ENNReal.ofReal_inv_of_pos hr, ← ENNReal.ofReal_add (inv_nonneg.mpr hp.le)
      (inv_nonneg.mpr hq.le), h]

private theorem holder_442 : ENNReal.HolderTriple 4 4 2 := by
  simpa only [show ENNReal.ofReal (4 : ℝ) = 4 by norm_num,
    show ENNReal.ofReal (2 : ℝ) = 2 by norm_num] using
    holder_triple_of_real (p := 4) (q := 4) (r := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem holder_2443 : ENNReal.HolderTriple 2 4 (ENNReal.ofReal (4 / 3)) := by
  simpa only [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num,
    show ENNReal.ofReal (4 : ℝ) = 4 by norm_num] using
    holder_triple_of_real (p := 2) (q := 4) (r := 4 / 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem holder_4341 : ENNReal.HolderConjugate (ENNReal.ofReal (4 / 3)) 4 := by
  simpa only [show ENNReal.ofReal (4 : ℝ) = 4 by norm_num, ENNReal.ofReal_one] using
    holder_triple_of_real (p := 4 / 3) (q := 4) (r := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- For an exactly divergence-free advector, the weak Green identity moves
the derivative to the test field with the opposite sign. -/
theorem advective_skew (a b z : Ω → E) (Db Dz : Ω → E →L[ℝ] E) (d : Ω → ℝ)
    (hd : d =ᵐ[μ] 0)
    (hgreen : advective μ a Db z + advective μ a Dz b +
      (∫ x, d x * ⟪b x, z x⟫ ∂μ) = 0) :
    advective μ a Db z = -advective μ a Dz b := by
  have hzero : (∫ x, d x * ⟪b x, z x⟫ ∂μ) = 0 := by
    rw [← integral_zero Ω ℝ]
    apply integral_congr_ae
    filter_upwards [hd] with x hx
    simp [hx]
  rw [hzero, add_zero] at hgreen
  exact eq_neg_of_add_eq_zero_left hgreen

/-- Green's formula for the convection pairing follows by applying the
weak divergence test to the scalar product of the two velocity fields.
For piecewise smooth fields the derivative rule is used off the element
interfaces, where the chosen gradients agree with the Fréchet derivatives.
The scalar Green identity records the boundary trace condition. -/
theorem advective_green_from_product_test [MeasurableSpace E] {μ : Measure E}
    (a b z : E → E) (Db Dz : E → E →L[ℝ] E) (d : E → ℝ)
    (hb : ∀ᵐ x ∂μ, HasFDerivAt b (Db x) x)
    (hz : ∀ᵐ x ∂μ, HasFDerivAt z (Dz x) x)
    (hbi : Integrable (fun x => ⟪Db x (a x), z x⟫) μ)
    (hzi : Integrable (fun x => ⟪Dz x (a x), b x⟫) μ)
    (hgreen : (∫ x, fderiv ℝ (fun p => ⟪b p, z p⟫) x (a x) ∂μ) =
      -(∫ x, d x * ⟪b x, z x⟫ ∂μ)) :
    advective μ a Db z + advective μ a Dz b +
      (∫ x, d x * ⟪b x, z x⟫ ∂μ) = 0 := by
  have he : (fun x => fderiv ℝ (fun p => ⟪b p, z p⟫) x (a x)) =ᵐ[μ]
      fun x => ⟪Db x (a x), z x⟫ + ⟪Dz x (a x), b x⟫ := by
    filter_upwards [hb, hz] with x hbx hzx
    rw [fderiv_inner_apply ℝ hbx.differentiableAt hzx.differentiableAt, hbx.fderiv, hzx.fderiv]
    rw [real_inner_comm (Dz x (a x)) (b x), add_comm]
  rw [integral_congr_ae he, integral_add hbi hzi] at hgreen
  unfold advective
  linarith only [hgreen]

variable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Linear physical representatives of finite element velocity fields and
their weak gradients, with integrability for the unprojected L² load. -/
structure FieldConvection where
  /-- The velocity field associated with a discrete velocity. -/
  velocity : X →ₗ[ℝ] Ω → E
  /-- The weak gradient acting pointwise on an advecting velocity. -/
  gradient : X →ₗ[ℝ] Ω → E →L[ℝ] E
  /-- The discrete velocity is essentially bounded on the domain. -/
  velocity_memLp : ∀ u, MemLp (velocity u) ∞ μ
  /-- The gradient is square-integrable. -/
  gradient_memLp : ∀ u, MemLp (gradient u) 2 μ

namespace FieldConvection

variable {μ X}
variable (F : FieldConvection (E := E) μ X)

private theorem advective_memLp (a b : X) :
    MemLp (fun x => F.gradient b x (F.velocity a x)) 2 μ := by
  have ha := F.velocity_memLp a
  have hD := F.gradient_memLp b
  refine ⟨advective_measurable μ _ _ ha.1 hD.1, ?_⟩
  exact (advective_load_holder μ _ _ 2 ∞ 2 ha.1 hD.1).trans_lt
    (ENNReal.mul_lt_top hD.2 ha.2)

/-- The unprojected advection load in the physical L² space. Its
representative is the pointwise product of the gradient and advector. -/
noncomputable def rawLoad (a b : X) : Lp E 2 μ := (F.advective_memLp a b).toLp _

/-- The quotient representative of the load agrees almost everywhere
with its pointwise formula. -/
theorem rawLoad_ae (a b : X) :
    F.rawLoad a b =ᵐ[μ] fun x => F.gradient b x (F.velocity a x) :=
  (F.advective_memLp a b).coeFn_toLp

/-- The pointwise advective formula is bilinear as an L² load. -/
noncomputable def rawLinear : X →ₗ[ℝ] X →ₗ[ℝ] Lp E 2 μ :=
  LinearMap.mk₂ ℝ F.rawLoad
    (by
      intro a a' b
      apply Lp.ext
      filter_upwards [F.rawLoad_ae (a + a') b, F.rawLoad_ae a b, F.rawLoad_ae a' b,
        Lp.coeFn_add (F.rawLoad a b) (F.rawLoad a' b)] with x hx ha ha' hadd
      rw [hx, hadd]
      simp [ha, ha'])
    (by
      intro r a b
      apply Lp.ext
      filter_upwards [F.rawLoad_ae (r • a) b, F.rawLoad_ae a b,
        Lp.coeFn_smul r (F.rawLoad a b)] with x hx ha hsmul
      rw [hx, hsmul]
      simp [ha])
    (by
      intro a b b'
      apply Lp.ext
      filter_upwards [F.rawLoad_ae a (b + b'), F.rawLoad_ae a b, F.rawLoad_ae a b',
        Lp.coeFn_add (F.rawLoad a b) (F.rawLoad a b')] with x hx hb hb' hadd
      rw [hx, hadd]
      simp [hb, hb'])
    (by
      intro r a b
      apply Lp.ext
      filter_upwards [F.rawLoad_ae a (r • b), F.rawLoad_ae a b,
        Lp.coeFn_smul r (F.rawLoad a b)] with x hx hb hsmul
      rw [hx, hsmul]
      simp [hb])

variable [FiniteDimensional ℝ X]

/-- The physical advection load as a continuous bilinear map on
finite-dimensional coefficient spaces. -/
noncomputable def rawConvection : X →L[ℝ] X →L[ℝ] Lp E 2 μ :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp F.rawLinear)

/-- Evaluate the bilinear representation to recover the physical load. -/
@[simp] theorem rawConvection_apply (a b : X) :
    F.rawConvection a b = F.rawLoad a b := rfl

omit [FiniteDimensional ℝ X] in
/-- Testing an unprojected load in the mass inner product is exactly the
integrated convection pairing. -/
theorem rawLoad_inner (a b : X) (z : Lp E 2 μ) :
    ⟪F.rawLoad a b, z⟫ = advective μ (F.velocity a) (F.gradient b) z := by
  rw [MeasureTheory.L2.inner_def, advective]
  apply integral_congr_ae
  filter_upwards [F.rawLoad_ae a b] with x hx
  rw [hx]

omit [FiniteDimensional ℝ X] in
/-- Hölder bounds the physical load in L² by the product of the
advector and gradient norms at any two exponents with product in L². -/
theorem rawLoad_norm_holder (a b : X) (p q : ℝ≥0∞) [ENNReal.HolderTriple p q 2]
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : eLpNorm (F.velocity a) q μ ≤ ENNReal.ofReal A)
    (hB' : eLpNorm (F.gradient b) p μ ≤ ENNReal.ofReal B) :
    ‖F.rawLoad a b‖ ≤ A * B := by
  rw [rawLoad, Lp.norm_toLp]
  have h := advective_load_holder μ _ _ p q 2
    (F.velocity_memLp a).1 (F.gradient_memLp b).1
  have he := h.trans (mul_le_mul' hB' ha)
  have hr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) he
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hA, ENNReal.toReal_ofReal hB,
    mul_comm B A] using hr

/-- The essential-supremum times gradient-L² load estimate. -/
theorem rawConvection_norm_sup (a b : X) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : eLpNorm (F.velocity a) ∞ μ ≤ ENNReal.ofReal A)
    (hB' : eLpNorm (F.gradient b) 2 μ ≤ ENNReal.ofReal B) :
    ‖F.rawConvection a b‖ ≤ A * B :=
  F.rawLoad_norm_holder a b 2 ∞ hA hB ha hB'

/-- The L⁴ times gradient-L⁴ load estimate. -/
theorem rawConvection_norm_four (a b : X) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : eLpNorm (F.velocity a) 4 μ ≤ ENNReal.ofReal A)
    (hB' : eLpNorm (F.gradient b) 4 μ ≤ ENNReal.ofReal B) :
    ‖F.rawConvection a b‖ ≤ A * B := by
  letI := holder_442
  exact F.rawLoad_norm_holder a b 4 4 hA hB ha hB'

omit [FiniteDimensional ℝ X] in
/-- The L⁴-L²-L⁴ form bound used in the differentiated energy estimate. -/
theorem advective_form_four_two_four (a b z : X)
    {A B Z : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hZ : 0 ≤ Z)
    (ha : eLpNorm (F.velocity a) 4 μ ≤ ENNReal.ofReal A)
    (hb : eLpNorm (F.gradient b) 2 μ ≤ ENNReal.ofReal B)
    (hz : eLpNorm (F.velocity z) 4 μ ≤ ENNReal.ofReal Z) :
    |advective μ (F.velocity a) (F.gradient b) (F.velocity z)| ≤ A * B * Z := by
  letI := holder_2443
  letI := holder_4341
  exact advective_holder μ _ _ _ 2 4 (ENNReal.ofReal (4 / 3)) 4
    (F.velocity_memLp a).1 (F.gradient_memLp b).1 (F.velocity_memLp z).1 hA hB hZ ha hb hz

omit [FiniteDimensional ℝ X] in
/-- The L²-L²-L∞ form bound used after moving the derivative to the test. -/
theorem advective_form_two_two_sup (a b z : X)
    {A B Z : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hZ : 0 ≤ Z)
    (ha : eLpNorm (F.velocity a) 2 μ ≤ ENNReal.ofReal A)
    (hb : eLpNorm (F.gradient b) 2 μ ≤ ENNReal.ofReal B)
    (hz : eLpNorm (F.velocity z) ∞ μ ≤ ENNReal.ofReal Z) :
    |advective μ (F.velocity a) (F.gradient b) (F.velocity z)| ≤ A * B * Z :=
  advective_holder μ _ _ _ 2 2 1 ∞ (F.velocity_memLp a).1 (F.gradient_memLp b).1
    (F.velocity_memLp z).1 hA hB hZ ha hb hz

omit [FiniteDimensional ℝ X] in
/-- The L∞-L²-L² form bound with the advector in L∞. -/
theorem advective_form_sup_two_two (a b z : X)
    {A B Z : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hZ : 0 ≤ Z)
    (ha : eLpNorm (F.velocity a) ∞ μ ≤ ENNReal.ofReal A)
    (hb : eLpNorm (F.gradient b) 2 μ ≤ ENNReal.ofReal B)
    (hz : eLpNorm (F.velocity z) 2 μ ≤ ENNReal.ofReal Z) :
    |advective μ (F.velocity a) (F.gradient b) (F.velocity z)| ≤ A * B * Z :=
  advective_holder μ _ _ _ 2 ∞ 2 2 (F.velocity_memLp a).1 (F.gradient_memLp b).1
    (F.velocity_memLp z).1 hA hB hZ ha hb hz

/-- A mass embedding whose representatives are the physical velocities
identifies the load test with the fully physical trilinear form. -/
theorem rawConvection_test (J : X →L[ℝ] Lp E 2 μ)
    (hJ : ∀ v, J v =ᵐ[μ] F.velocity v) (a b z : X) :
    ⟪F.rawConvection a b, J z⟫ = advective μ (F.velocity a) (F.gradient b) (F.velocity z) := by
  rw [rawConvection_apply, rawLoad_inner, advective, advective]
  apply integral_congr_ae
  filter_upwards [hJ z] with x hx
  rw [hx]

/-- Pairing physical loads with swapped trial and test arguments gives
opposite signs under the divergence constraint and no-slip Green identity. -/
theorem rawConvection_test_skew (J : X →L[ℝ] Lp E 2 μ)
    (hJ : ∀ v, J v =ᵐ[μ] F.velocity v) (a b z : X) (d : Ω → ℝ)
    (hd : d =ᵐ[μ] 0)
    (hgreen : advective μ (F.velocity a) (F.gradient b) (F.velocity z) +
      advective μ (F.velocity a) (F.gradient z) (F.velocity b) +
      (∫ x, d x * ⟪F.velocity b x, F.velocity z x⟫ ∂μ) = 0) :
    ⟪F.rawConvection a b, J z⟫ = -⟪F.rawConvection a z, J b⟫ := by
  rw [F.rawConvection_test J hJ a b z, F.rawConvection_test J hJ a z b]
  exact advective_skew μ _ _ _ _ _ d hd hgreen

/-- In the piecewise smooth situation the skew identity follows from the
scalar weak-divergence test for the product of the advected and test
velocities. The integrability of all convection terms follows from their
actual L² load and test representations. -/
theorem rawConvection_skew_from_product_test [MeasurableSpace E] {σ : Measure E}
    (F : FieldConvection (E := E) σ X)
    (J : X →L[ℝ] Lp E 2 σ) (hJ : ∀ v, J v =ᵐ[σ] F.velocity v)
    (a b z : X) (d : E → ℝ) (hd : d =ᵐ[σ] 0)
    (hb : ∀ᵐ x ∂σ, HasFDerivAt (F.velocity b) (F.gradient b x) x)
    (hz : ∀ᵐ x ∂σ, HasFDerivAt (F.velocity z) (F.gradient z x) x)
    (hgreen : (∫ x, fderiv ℝ (fun p => ⟪F.velocity b p, F.velocity z p⟫) x
      (F.velocity a x) ∂σ) = -(∫ x, d x * ⟪F.velocity b x, F.velocity z x⟫ ∂σ)) :
    ⟪F.rawConvection a b, J z⟫ = -⟪F.rawConvection a z, J b⟫ := by
  have hi (p q : X) : Integrable
      (fun x => ⟪F.gradient p x (F.velocity a x), F.velocity q x⟫) σ := by
    apply (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (F.rawLoad a p) (J q)).congr
    filter_upwards [F.rawLoad_ae a p, hJ q] with x hx hy
    rw [hx, hy]
  exact F.rawConvection_test_skew J hJ a b z d hd
    (advective_green_from_product_test _ _ _ _ _ d hb hz (hi b z) (hi z b) hgreen)

omit [FiniteDimensional ℝ X] in
/-- The physical velocity has its L² mass norm, through an isometric
mass-coordinate embedding and agreement of representatives. -/
theorem physical_velocity_mass (J : X →L[ℝ] Lp E 2 μ)
    (hJ : ∀ v, J v =ᵐ[μ] F.velocity v) (hNorm : ∀ v, ‖J v‖ = ‖v‖) (v : X) :
    eLpNorm (F.velocity v) 2 μ = ENNReal.ofReal ‖v‖ := by
  rw [← eLpNorm_congr_ae (hJ v), ← Lp.enorm_def, ← ofReal_norm_eq_enorm, hNorm]

/-- The actual physical load satisfies the Hölder bounds needed for the
Galerkin energy estimates and the negative-norm time-error argument.
The factors e, L, Q and G bound the energy, essential-supremum, L⁴ and
gradient-L⁴ norms. The factor C accounts for converting the energy norm
to the unweighted L² gradient norm. -/
theorem physical_convection_bounds
    (J : X →L[ℝ] Lp E 2 μ) (hJ : ∀ v, J v =ᵐ[μ] F.velocity v)
    (hNorm : ∀ v, ‖J v‖ = ‖v‖) (e L Q G : X → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (he₀ : ∀ v, 0 ≤ e v) (hL₀ : ∀ v, 0 ≤ L v) (hQ₀ : ∀ v, 0 ≤ Q v)
    (hG₀ : ∀ v, 0 ≤ G v)
    (hL : ∀ v, eLpNorm (F.velocity v) ∞ μ ≤ ENNReal.ofReal (L v))
    (hQ : ∀ v, eLpNorm (F.velocity v) 4 μ ≤ ENNReal.ofReal (Q v))
    (he : ∀ v, eLpNorm (F.gradient v) 2 μ ≤ ENNReal.ofReal (C * e v))
    (hG : ∀ v, eLpNorm (F.gradient v) 4 μ ≤ ENNReal.ofReal (G v)) :
    (∀ a b, ‖F.rawConvection a b‖ ≤ C * L a * e b) ∧
    (∀ a b, ‖F.rawConvection a b‖ ≤ Q a * G b) ∧
    (∀ a b, |⟪F.rawConvection a b, J a⟫| ≤ C * Q a ^ 2 * e b) ∧
    (∀ a b z, |⟪F.rawConvection a b, J z⟫| ≤ C * L a * e b * ‖z‖) ∧
    (∀ a b z, |⟪F.rawConvection a b, J z⟫| ≤ C * ‖a‖ * e b * L z) := by
  have hm : ∀ v, eLpNorm (F.velocity v) 2 μ ≤ ENNReal.ofReal ‖v‖ :=
    fun v => (F.physical_velocity_mass J hJ hNorm v).le
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    calc
      _ ≤ L a * (C * e b) := F.rawConvection_norm_sup a b (hL₀ a)
        (mul_nonneg hC (he₀ b)) (hL a) (he b)
      _ = _ := by ring
  · intro a b
    exact F.rawConvection_norm_four a b (hQ₀ a) (hG₀ b) (hQ a) (hG b)
  · intro a b
    rw [F.rawConvection_test J hJ]
    calc
      _ ≤ Q a * (C * e b) * Q a := F.advective_form_four_two_four a b a
        (hQ₀ a) (mul_nonneg hC (he₀ b)) (hQ₀ a) (hQ a) (he b) (hQ a)
      _ = _ := by ring
  · intro a b z
    rw [F.rawConvection_test J hJ]
    calc
      _ ≤ L a * (C * e b) * ‖z‖ := F.advective_form_sup_two_two a b z
        (hL₀ a) (mul_nonneg hC (he₀ b)) (norm_nonneg z) (hL a) (he b) (hm z)
      _ = _ := by ring
  · intro a b z
    rw [F.rawConvection_test J hJ]
    calc
      _ ≤ ‖a‖ * (C * e b) * L z := F.advective_form_two_two_sup a b z
        (norm_nonneg a) (mul_nonneg hC (he₀ b)) (hL₀ z) (hm a) (he b) (hL z)
      _ = _ := by ring

/-- The physical load vanishes when tested against the advected velocity,
since the convection pairing is skew in its last two slots. -/
theorem rawConvection_cancel (J : X →L[ℝ] Lp E 2 μ)
    (hJ : ∀ v, J v =ᵐ[μ] F.velocity v) (a b : X) (d : Ω → ℝ)
    (hd : d =ᵐ[μ] 0)
    (hgreen : advective μ (F.velocity a) (F.gradient b) (F.velocity b) +
      advective μ (F.velocity a) (F.gradient b) (F.velocity b) +
      (∫ x, d x * ⟪F.velocity b x, F.velocity b x⟫ ∂μ) = 0) :
    ⟪F.rawConvection a b, J b⟫ = 0 := by
  linarith only [F.rawConvection_test_skew J hJ a b b d hd hgreen]

end FieldConvection

section TestedEstimates

variable {Y X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- A Hilbert-space norm bound is equivalent to the corresponding bound
against every mass-norm test. This recovers the norm of a discrete
convection representative from its variational definition. -/
theorem mass_norm_iff_tests (f : X) {C : ℝ} (hC : 0 ≤ C) :
    ‖f‖ ≤ C ↔ ∀ z, |⟪f, z⟫| ≤ C * ‖z‖ := by
  refine ⟨fun h z => (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg z)), ?_⟩
  intro h
  rcases (norm_nonneg f).eq_or_lt with hf | hf
  · rwa [← hf]
  · have hs := h f
    rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), pow_two] at hs
    exact le_of_mul_le_mul_right hs hf

variable [CompleteSpace X] [CompleteSpace Y]

/-- Test duality for the energy norm, with the norm given by a continuous
linear equivalence D to a Hilbert realization of the energy space. The
dual norm is the norm of the adjoint of D inverse applied to the force. -/
theorem dual_norm_iff_tests (D : X ≃L[ℝ] Y) (f : X) {C : ℝ} (hC : 0 ≤ C) :
    ‖D.symm.toContinuousLinearMap.adjoint f‖ ≤ C ↔
      ∀ z, |⟪f, z⟫| ≤ C * ‖D z‖ := by
  rw [mass_norm_iff_tests _ hC]
  simp only [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearEquiv.coe_coe]
  constructor
  · intro h z
    simpa using h (D z)
  · intro h w
    simpa using h (D.symm w)

omit [CompleteSpace X] in
/-- The difference of the two diagonal convection loads is the sum of
two mixed loads with the same increment in separate slots. -/
theorem convection_difference_eq (B : X →ₗ[ℝ] X →ₗ[ℝ] X) (y v : X) :
    B y y - B v v = B (y - v) y + B v (y - v) := by
  simp only [map_sub, LinearMap.sub_apply]
  abel

omit [CompleteSpace X] in
/-- If convection is defined by its physical mass tests, the two mixed
Hölder inequalities bound the difference in the physical L² norm. -/
theorem convection_difference_mass (B : X →ₗ[ℝ] X →ₗ[ℝ] X)
    (L Q G e : X → ℝ) {C : ℝ}
    (hsup : ∀ a b, ‖B a b‖ ≤ C * L a * e b)
    (hfour : ∀ a b, ‖B a b‖ ≤ Q a * G b)
    (y v : X) :
    ‖B y y - B v v‖ ≤ Q (y - v) * G y + C * L v * e (y - v) := by
  rw [convection_difference_eq]
  exact (norm_add_le _ _).trans (add_le_add (hfour (y - v) y) (hsup v (y - v)))

omit [CompleteSpace X] in
/-- Exact skew cancellation puts the derivative on the fixed reference
test. The two Hölder estimates then use only the mass norm of the
velocity increment. -/
theorem convection_difference_test (B : X →ₗ[ℝ] X →ₗ[ℝ] X)
    (L e : X → ℝ) {C : ℝ}
    (hskew : ∀ a b z, ⟪B a b, z⟫ = -⟪B a z, b⟫)
    (hsupAdv : ∀ a b z, |⟪B a b, z⟫| ≤ C * L a * e b * ‖z‖)
    (hsupTest : ∀ a b z, |⟪B a b, z⟫| ≤ C * ‖a‖ * e b * L z)
    (y v z : X) :
    |⟪B y y - B v v, z⟫| ≤ C * (L y + L v) * ‖y - v‖ * e z := by
  rw [convection_difference_eq, inner_add_left, hskew (y - v) y z, hskew v (y - v) z]
  calc
    _ ≤ |⟪B (y - v) z, y⟫| + |⟪B v z, y - v⟫| := by
      simpa only [abs_neg] using abs_add_le (-⟪B (y - v) z, y⟫) (-⟪B v z, y - v⟫)
    _ ≤ C * ‖y - v‖ * e z * L y + C * L v * e z * ‖y - v‖ :=
      add_le_add (hsupTest (y - v) z y) (hsupAdv v z (y - v))
    _ = _ := by ring

/-- The skew difference bound gives the energy-dual norm estimate
used in the refined convergence argument. -/
theorem convection_difference_dual (B : X →ₗ[ℝ] X →ₗ[ℝ] X) (D : X ≃L[ℝ] Y)
    (L : X → ℝ) {C : ℝ} (hC : 0 ≤ C) (hL : ∀ a, 0 ≤ L a)
    (hskew : ∀ a b z, ⟪B a b, z⟫ = -⟪B a z, b⟫)
    (hsupAdv : ∀ a b z, |⟪B a b, z⟫| ≤ C * L a * ‖D b‖ * ‖z‖)
    (hsupTest : ∀ a b z, |⟪B a b, z⟫| ≤ C * ‖a‖ * ‖D b‖ * L z)
    (y v : X) :
    ‖D.symm.toContinuousLinearMap.adjoint (B y y - B v v)‖ ≤
      C * (L y + L v) * ‖y - v‖ := by
  apply (dual_norm_iff_tests D _ (mul_nonneg (mul_nonneg hC (add_nonneg (hL y) (hL v))) (norm_nonneg _))).2
  exact convection_difference_test B L (fun a => ‖D a‖) hskew hsupAdv hsupTest y v

end TestedEstimates

end LRISAV.Pairings
