import LRISAV.Smoothing
import LRISAV.Temporal

/-! Instantiate the two-pass stage bounds from spectral smoothing, the
discrete Agmon estimate, and the trilinear integration-by-parts estimates. -/

namespace LRISAV

open scoped RealInnerProductSpace
open Set

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The fractional Stokes graph map defining the stage norm. -/
noncomputable def spectralStageMap (b : OrthonormalBasis ι ℝ H) (μ : ι → ℝ) (β : ℝ) :
    H →ₗ[ℝ] H :=
  (spectralOperator b (fun i => μ i ^ β)).toLinearMap

/-- The half-power Stokes map defining the energy norm. -/
noncomputable def spectralEnergyMap (b : OrthonormalBasis ι ℝ H) (μ : ι → ℝ) : H →ₗ[ℝ] H :=
  spectralStageMap b μ (1 / 2)

private noncomputable def supremumConstant (lower β A : ℝ) : ℝ :=
  A * Real.sqrt 2 *
    Real.sqrt ((lower ^ (1 / 2 - β)) ^ 2 * (1 - ((2 : ℝ) ^ (1 / 2 - β)) ^ 2)⁻¹)

/-- The common stage constant depends on the positive spectral lower bound,
fractional exponent, Agmon constant `A`, spatial pairing constant `K`,
and a nonnegative allowance `R` for the reference trajectory estimates. -/
noncomputable def spectralTemporalConstant (lower β A K R : ℝ) : ℝ :=
  let Cs := supremumConstant lower β A
  let Cg := lower ^ (1 / 2 - β)
  1 + R + lower ^ (-β) + Cg + K * Cs * Cg + K * Cs

private theorem norm_from_pairing (v : H) {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ z, |⟪v, z⟫| ≤ C * ‖z‖) : ‖v‖ ≤ C := by
  by_cases hz : v = 0
  · simpa [hz] using hC
  have hv' := hv v
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), pow_two] at hv'
  exact le_of_mul_le_mul_right hv' (norm_pos_iff.mpr hz)

/-- The positive Stokes spectrum, discrete Agmon bound and Hölder bounds
on the spatial convection pairing yield all of the stage stability inputs.
The two weak pairings are obtained by placing the derivative on the test
function using skew symmetry. The returned constant is the same for all
dimensions and spectra satisfying the given lower bound. -/
theorem build_spectral_temporal_bounds (b : OrthonormalBasis ι ℝ H) (μ : ι → ℝ)
    (q : Seminorm ℝ H) (B : H →ₗ[ℝ] H →ₗ[ℝ] H) {τ lower β A K R : ℝ}
    (hτ : 0 ≤ τ) (hlower : 0 < lower) (hμ : ∀ i, lower ≤ μ i)
    (hβ : (1 / 2 : ℝ) < β) (hA : 0 ≤ A) (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hAgmon : ∀ v, q v ≤ A * Real.sqrt (‖v‖ * ‖spectralMultiplier b μ v‖))
    (hskew : ∀ u v z, ⟪B u v, z⟫ = -⟪B u z, v⟫)
    (hHolderFirst : ∀ u v z, |⟪B u v, z⟫| ≤ K * q u * ‖spectralEnergyMap b μ v‖ * ‖z‖)
    (hHolderLast : ∀ u v z, |⟪B u v, z⟫| ≤ K * ‖u‖ * ‖spectralEnergyMap b μ v‖ * q z) :
    ∃ D : TemporalBounds (spectralFlow b μ τ).toLinearMap (spectralStageMap b μ β)
      (spectralEnergyMap b μ) B, D.M = spectralTemporalConstant lower β A K R := by
  let E := (spectralFlow b μ τ).toLinearMap
  let J := spectralStageMap b μ β
  let L := spectralEnergyMap b μ
  let Cs := supremumConstant lower β A
  let Cg := lower ^ (1 / 2 - β)
  let Cp := lower ^ (-β)
  let M := spectralTemporalConstant lower β A K R
  have hCs : 0 ≤ Cs := by dsimp [Cs, supremumConstant]; positivity
  have hCg : 0 ≤ Cg := Real.rpow_nonneg hlower.le _
  have hCp : 0 ≤ Cp := Real.rpow_nonneg hlower.le _
  have hstrong : 0 ≤ K * Cs * Cg := mul_nonneg (mul_nonneg hK hCs) hCg
  have hweak : 0 ≤ K * Cs := mul_nonneg hK hCs
  have levels : 1 ≤ M ∧ Cp ≤ M ∧ Cg ≤ M ∧ K*Cs*Cg ≤ M ∧ K*Cs ≤ M := by
    let C := 1 + R + Cp + Cg + K * Cs * Cg + K * Cs
    change 1 ≤ C ∧ Cp ≤ C ∧ Cg ≤ C ∧ K * Cs * Cg ≤ C ∧ K * Cs ≤ C
    dsimp only [C]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith only [hR, hCp, hCg, hstrong, hweak]
  have hp (v : H) : ‖v‖ ≤ Cp * ‖J v‖ := by
    have hβ₀ : (0 : ℝ) ≤ β := by linarith only [hβ]
    simpa [J, spectralStageMap, Cp, Real.rpow_zero] using
      spectral_graph_comparison b μ v hlower hμ hβ₀
  have hg (v : H) : ‖L v‖ ≤ Cg * ‖J v‖ :=
    spectral_graph_comparison b μ v hlower hμ hβ.le
  have hs (v : H) : q v ≤ Cs * ‖J v‖ :=
    spectral_fractional_embedding b μ q hlower hμ hβ hA hAgmon v
  have hB (v w : H) : ‖B v w‖ ≤ K * q v * ‖L w‖ :=
    norm_from_pairing _ (by positivity) (hHolderFirst v w)
  let D : TemporalBounds E J L B :=
    { M := M
      one_le := levels.1
      contractive := fun v => spectral_flow_contract b μ v hτ (fun i => hlower.le.trans (hμ i))
      symmetric := spectral_operator_symmetric b _
      graph_commute := fun v => by
        change spectralMultiplier b (fun i => μ i ^ β)
          (spectralMultiplier b (fun i => Real.exp (-(τ * μ i))) v) =
          spectralMultiplier b (fun i => Real.exp (-(τ * μ i)))
            (spectralMultiplier b (fun i => μ i ^ β) v)
        rw [multiplier_comp, multiplier_comp]
        congr 1
        funext i
        ring
      physical_embedding := fun v => (hp v).trans (mul_le_mul_of_nonneg_right levels.2.1 (norm_nonneg _))
      energy_embedding := fun v => (hg v).trans (mul_le_mul_of_nonneg_right levels.2.2.1 (norm_nonneg _))
      strong_convection := fun u v => by
        calc
          _ ≤ _ := hB u v
          _ ≤ K * (Cs * ‖J u‖) * (Cg * ‖J v‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hs u) hK) (hg v) (norm_nonneg _) (by positivity)
          _ = (K*Cs*Cg) * ‖J u‖ * ‖J v‖ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right levels.2.2.2.1 (norm_nonneg _)) (norm_nonneg _)
      skew := fun v => by linarith only [hskew v v v]
      weak_left := fun u v z => by
        rw [hskew, abs_neg]
        calc
          _ ≤ _ := hHolderLast u z v
          _ ≤ K * ‖u‖ * ‖L z‖ * (Cs * ‖J v‖) := mul_le_mul_of_nonneg_left (hs v) (by positivity)
          _ = (K*Cs) * ‖u‖ * ‖J v‖ * ‖L z‖ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right levels.2.2.2.2 (norm_nonneg _)) (norm_nonneg _)) (norm_nonneg _)
      weak_right := fun u v z => by
        rw [hskew, abs_neg]
        calc
          _ ≤ _ := hHolderFirst u z v
          _ ≤ K * (Cs * ‖J u‖) * ‖L z‖ * ‖v‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hs u) hK) (norm_nonneg _)) (norm_nonneg _)
          _ = (K*Cs) * ‖J u‖ * ‖v‖ * ‖L z‖ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right levels.2.2.2.2 (norm_nonneg _)) (norm_nonneg _)) (norm_nonneg _) }
  exact ⟨D, rfl⟩

/-- The positive lags in the stage convolution have the
`(m*τ)^(-β)` smoothing estimate on the actual fractional graph norm. -/
theorem spectral_stage_lag (b : OrthonormalBasis ι ℝ H) (μ : ι → ℝ) (v : H)
    {τ β : ℝ} (hτ : 0 < τ) (hμ : ∀ i, 0 < μ i) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (m : ℕ) (hm : 0 < m) :
    ‖spectralStageMap b μ β (((spectralFlow b μ τ).toLinearMap ^ m) v)‖ ≤
      ((m : ℝ) * τ) ^ (-β) * ‖v‖ := by
  rw [spectral_flow_pow]
  change ‖spectralMultiplier b (fun i => μ i ^ β)
    (spectralMultiplier b (fun i => Real.exp (-(((m : ℝ) * τ) * μ i))) v)‖ ≤ _
  rw [multiplier_comp]
  exact spectral_smoothing b μ v (mul_pos (Nat.cast_pos.mpr hm) hτ) hμ hβ₀ hβ₁

/-- The allowance for the Galerkin reference trajectory contributes
directly to the common temporal-stage bound. -/
theorem spectral_temporal_margin {lower β A K R : ℝ}
    (hlower : 0 < lower) (hA : 0 ≤ A) (hK : 0 ≤ K) :
    R ≤ spectralTemporalConstant lower β A K R := by
  have hs : 0 ≤ supremumConstant lower β A := by unfold supremumConstant; positivity
  have hg : 0 ≤ lower ^ (1 / 2 - β) := Real.rpow_nonneg hlower.le _
  have hp : 0 ≤ lower ^ (-β) := Real.rpow_nonneg hlower.le _
  have hstrong := mul_nonneg (mul_nonneg hK hs) hg
  have hweak := mul_nonneg hK hs
  dsimp only [spectralTemporalConstant]
  linarith only [hg, hp, hstrong, hweak]

/-- Derive the reference trajectory inputs used in temporal convergence
from the uniform `LU` and `U'` bounds on the time interval. Both the
ordinary reference increment and its filtered difference are controlled
over the step. -/
theorem spectral_reference_stages (b : OrthonormalBasis ι ℝ H) (μ : ι → ℝ)
    (U dU : ℝ → H) {lower β t τ T Cg Cd : ℝ} (hlower : 0 < lower)
    (hμ : ∀ i, lower ≤ μ i) (hβ : β ≤ 1)
    (hτ : 0 < τ) (ht : 0 ≤ t) (hend : t + τ ≤ T)
    (hgraph : ∀ r ∈ Icc 0 T, ‖spectralMultiplier b μ (U r)‖ ≤ Cg)
    (hderiv : ∀ r ∈ Icc 0 T, HasDerivWithinAt U (dU r) (Icc 0 T) r)
    (hdbound : ∀ r ∈ Icc 0 T, ‖dU r‖ ≤ Cd) :
    ‖spectralStageMap b μ β (U t)‖ ≤ lower ^ (β - 1) * Cg ∧
      ‖U (t+τ) - U t‖ + ‖spectralFlow b μ τ (U t) - U t‖ ≤ (Cd + Cg) * τ := by
  have htT : t ≤ T := (le_add_of_nonneg_right hτ.le).trans hend
  have ht' : t ∈ Icc 0 T := ⟨ht, htT⟩
  have hu := hgraph t ht'
  have hg := spectral_graph_comparison b μ (U t) hlower hμ hβ
  refine ⟨?_, ?_⟩
  · calc
      _ ≤ lower ^ (β - 1) * ‖spectralMultiplier b μ (U t)‖ := by
        simpa [spectralStageMap, Real.rpow_one] using hg
      _ ≤ _ := mul_le_mul_of_nonneg_left hu (Real.rpow_nonneg hlower.le _)
  · have h₀ : ‖U (t+τ) - U t‖ ≤ Cd * τ := by
      have hbound := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
        hderiv hdbound ht' ⟨by linarith only [ht, hτ], hend⟩
      simpa [show t + τ - t = τ by ring, Real.norm_eq_abs, abs_of_pos hτ] using hbound
    have h₁ := (spectral_flow_increment b μ (U t) hτ (fun i => hlower.trans_le (hμ i))).trans
      (mul_le_mul_of_nonneg_left hu hτ.le)
    linarith only [h₀, h₁]

end LRISAV
