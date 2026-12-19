import CNSAV.FiniteElementSpatial

/-! A convection estimate with one velocity in a finite intermediate `Lᵖ` norm. -/
namespace CNSAV
open MeasureTheory
open scoped ENNReal

variable {H V Ω F : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace Ω] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The skew convection form controls a velocity `a` in the Lebesgue
space with exponent `2 / (1 - ε)` in either argument. Integration by
parts and the divergence bound transfer derivatives off `a` in the
second argument. The two Sobolev bounds in `weak` convert the Lebesgue
norms into the displayed product of mass and energy norms. -/
theorem mixed_product_from_fields (J : H ≃L[ℝ] V)
    (B : H →L[ℝ] H →L[ℝ] StrongDual ℝ H) {μ : Measure Ω} {l4 g4 linf : V → ℝ}
    (fields : VelocityFields (E := F) μ (energyNorm J) l4 g4 linf)
    {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (hε' : ε ≤ 1/2)
    (weak : WeakSobolev fields ε C)
    (skew : ∀ a v z, convectionForm J B a v z =
      (fields.advective a v z-fields.advective a z v)/2)
    (a b z : V) :
    |convectionForm J B a b z|+|convectionForm J B b a z| ≤
      (3*C^2)*‖a‖^(1-ε)*(energyNorm J a)^ε*energyNorm J b*energyNorm J z := by
  let e := energyNorm J
  let r := (2:ℝ)/(1-ε)
  let q := (2:ℝ)/ε
  let p := ((2:ℝ)⁻¹+r⁻¹)⁻¹
  let p' := ((2:ℝ)⁻¹+q⁻¹)⁻¹
  have rp : 0 < r := div_pos (by norm_num) (by linarith)
  have qp : 0 < q := div_pos (by norm_num) hε
  have pp : 0 < p := inv_pos.mpr (add_pos (by norm_num) (inv_pos.mpr rp))
  have pp' : 0 < p' := inv_pos.mpr (add_pos (by norm_num) (inv_pos.mpr qp))
  have sum : (2:ℝ)⁻¹+r⁻¹+q⁻¹=1 := by
    have h := holder_exponents ε
    simp only [one_div] at h
    change r⁻¹+(2:ℝ)⁻¹+q⁻¹=1 at h
    linarith only [h]
  haveI : ENNReal.HolderTriple 2 (ENNReal.ofReal r) (ENNReal.ofReal p) := by
    simpa only [show ENNReal.ofReal (2:ℝ)=2 by norm_num] using
      holder_triple_of_real (by norm_num : (0:ℝ)<2) rp pp (by dsimp only [p]; rw [inv_inv])
  haveI : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q) := by
    simpa only [ENNReal.ofReal_one] using
      holder_triple_of_real pp qp (by norm_num : (0:ℝ)<1) (by dsimp only [p]; rw [inv_inv,sum,inv_one])
  haveI : ENNReal.HolderTriple 2 (ENNReal.ofReal q) (ENNReal.ofReal p') := by
    simpa only [show ENNReal.ofReal (2:ℝ)=2 by norm_num] using
      holder_triple_of_real (by norm_num : (0:ℝ)<2) qp pp' (by dsimp only [p']; rw [inv_inv])
  haveI : ENNReal.HolderConjugate (ENNReal.ofReal p') (ENNReal.ofReal r) := by
    simpa only [ENNReal.ofReal_one] using
      holder_triple_of_real pp' rp (by norm_num : (0:ℝ)<1) (by
        dsimp only [p']; rw [inv_inv,inv_one]; linarith only [sum])

  have first (v w : V) : |fields.advective a v w| ≤ weak.lr a*e v*weak.lq w :=
    advect_real_holder μ _ _ _ 2 (ENNReal.ofReal r) (ENNReal.ofReal p) (ENNReal.ofReal q)
      (fields.measurable_field a) (fields.measurable_gradient v) (fields.measurable_field w)
      (weak.hr a) (fields.energy_nonneg v) (weak.hq w)
      (weak.rnorm a) (fields.energy_bound v) (weak.qnorm w)
  have rev : |fields.advective b z a| ≤ weak.lq b*e z*weak.lr a :=
    advect_real_holder μ _ _ _ 2 (ENNReal.ofReal q) (ENNReal.ofReal p') (ENNReal.ofReal r)
      (fields.measurable_field b) (fields.measurable_gradient z) (fields.measurable_field a)
      (weak.hq b) (fields.energy_nonneg z) (weak.hr a)
      (weak.qnorm b) (fields.energy_bound z) (weak.rnorm a)
  have div : |fields.divergencePairing b a z| ≤ weak.lr a*(2*e b)*weak.lq z :=
    advect_real_holder μ _ _ _ 2 (ENNReal.ofReal r) (ENNReal.ofReal p) (ENNReal.ofReal q)
      (fields.measurable_field a) (fields.div_measurable b) (fields.measurable_field z)
      (weak.hr a) (mul_nonneg (by norm_num) (fields.energy_nonneg b)) (weak.hq z)
      (weak.rnorm a) (fields.div_bound b 2 (e b) (fields.energy_bound b)) (weak.qnorm z)
  have parts : fields.advective b a z+fields.advective b z a+
      fields.divergencePairing b a z=0 :=
    fields.derive_pairings.parts b a z
  have shift : convectionForm J B b a z = -fields.advective b z a-fields.divergencePairing b a z/2 := by
    rw [skew]
    linarith only [parts]
  let P := C*weak.lr a*e b*e z
  have f₁ : |fields.advective a b z| ≤ P := by
    have mul := mul_le_mul_of_nonneg_left (weak.embed z)
      (mul_nonneg (weak.hr a) (fields.energy_nonneg b))
    dsimp only [P]
    nlinarith only [first b z,mul]
  have f₂ : |fields.advective a z b| ≤ P := by
    have mul := mul_le_mul_of_nonneg_left (weak.embed b)
      (mul_nonneg (weak.hr a) (fields.energy_nonneg z))
    dsimp only [P]
    nlinarith only [first z b,mul]
  have f₃ : |fields.advective b z a| ≤ P := by
    have mul := mul_le_mul_of_nonneg_right (weak.embed b)
      (mul_nonneg (fields.energy_nonneg z) (weak.hr a))
    dsimp only [P]
    nlinarith only [rev,mul]
  have f₄ : |fields.divergencePairing b a z| ≤ 2*P := by
    have mul := mul_le_mul_of_nonneg_left (weak.embed z)
      (mul_nonneg (weak.hr a) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (fields.energy_nonneg b)))
    dsimp only [P]
    nlinarith only [div,mul]
  have ab : |convectionForm J B a b z| ≤ P := by
    rw [skew,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [abs_sub (fields.advective a b z) (fields.advective a z b),f₁,f₂]
  have ba : |convectionForm J B b a z| ≤ 2*P := by
    rw [shift]
    have tri := abs_sub (-fields.advective b z a) (fields.divergencePairing b a z/2)
    rw [abs_neg,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at tri
    linarith only [tri,f₃,f₄]
  calc
    _ ≤ 3*P := by linarith only [ab,ba]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (weak.interpolate a)
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : 0 ≤ (3:ℝ)) hC)
          (fields.energy_nonneg b)) (fields.energy_nonneg z))
      dsimp only [P]
      change _ ≤ (3*C^2)*‖a‖^(1-ε)*(e a)^ε*e b*e z
      nlinarith only [h]

end CNSAV
