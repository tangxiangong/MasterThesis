import CNSAV.HolderPairings

namespace CNSAV
open MeasureTheory
open scoped ENNReal RealInnerProductSpace

variable {H V E Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace Ω]

/-- The skew diagonal convection load has a mixed mass and energy pairing
bound for a test velocity in a Stokes band. Its mass norm is also bounded by
the product of the advector's maximum norm and energy norm. The divergence
correction is retained in both bounds. -/
theorem band_holder (J : H ≃L[ℝ] V)
    (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H)
    {l4 g4 : V → ℝ} {linf : Seminorm ℝ V} {C : ℝ} {μ : Measure Ω}
    (hC : 1 ≤ C)
    (F : VelocityFields (E := E) μ (energyNorm J) l4 g4 linf)
    (norms : SpatialNorms J l4 g4 linf C)
    (skew : ∀ a v z,
      convectionForm J b a v z = (F.advective a v z - F.advective a z v) / 2) :
    (∀ y z, |⟪convectionOperator J b y y,z⟫| ≤
      (2 * C^2) * ‖J.symm y‖^2 * Real.sqrt (‖z‖ * ‖J.symm z‖)) ∧
    (∀ y, ‖convectionOperator J b y y‖ ≤ 2 * linf y * ‖J.symm y‖) := by
  have hC₀ := zero_le_one.trans hC
  have pair := F.derive_pairings
  have split (y z : V) :
      |⟪convectionOperator J b y y,z⟫| ≤
        |F.advective y y z| + |F.divergencePairing y y z| / 2 := by
    rw [convection_pairing, skew]
    have identity : (F.advective y y z - F.advective y z y) / 2 =
        F.advective y y z + F.divergencePairing y y z / 2 := by
      linarith only [pair.parts y y z]
    rw [identity]
    simpa only [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] using
      abs_add_le (F.advective y y z) (F.divergencePairing y y z / 2)
  constructor
  · intro y z
    haveI : ENNReal.HolderTriple 2 4 (ENNReal.ofReal (4 / 3)) := by
      simpa only [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num,
        show ENNReal.ofReal (4 : ℝ) = 4 by norm_num] using
        holder_triple_of_real (p := 2) (q := 4) (r := 4 / 3)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    haveI : ENNReal.HolderConjugate (ENNReal.ofReal (4 / 3)) 4 := by
      simpa only [show ENNReal.ofReal (4 : ℝ) = 4 by norm_num, ENNReal.ofReal_one] using
        holder_triple_of_real (p := 4 / 3) (q := 4) (r := 1)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have divergence : |F.divergencePairing y y z| ≤
        l4 y * (2 * energyNorm J y) * l4 z :=
      advect_real_holder μ _ _ _ 2 4 (ENNReal.ofReal (4 / 3)) 4
        (F.measurable_field y) (F.div_measurable y) (F.measurable_field z)
        (F.l4_nonneg y) (mul_nonneg (by norm_num) (F.energy_nonneg y)) (F.l4_nonneg z)
        (F.l4_bound y) (F.div_bound y 2 (energyNorm J y) (F.energy_bound y)) (F.l4_bound z)
    calc
      _ ≤ 2 * (l4 y * energyNorm J y * l4 z) := by
        linarith only [split y z, pair.l4_l2_l4 y y z, divergence]
      _ ≤ 2 * (C * energyNorm J y * energyNorm J y *
          (C * Real.sqrt (‖z‖ * energyNorm J z))) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul
          (mul_le_mul_of_nonneg_right (norms.embed y) (F.energy_nonneg y))
          (norms.ladyzhenskaya z)
          (F.l4_nonneg z)
          (mul_nonneg (mul_nonneg hC₀ (F.energy_nonneg y)) (F.energy_nonneg y))
      _ = _ := by unfold energyNorm; ring
  · intro y
    apply riesz_norm_from_tests _
      (mul_nonneg (mul_nonneg (by norm_num) (F.linf_nonneg y)) (norm_nonneg _))
    intro z
    have advective := pair.linf_l2_l2 y y z
    have divergence := pair.div_l2_linf_l2 y y z
    unfold energyNorm at advective divergence
    linarith only [split y z, advective, divergence]

end CNSAV
