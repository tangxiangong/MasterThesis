import CNSAV.PredictorBounds
import CNSAV.StrongTrajectory

namespace CNSAV
open Set
open scoped RealInnerProductSpace BigOperators
variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Inverse estimates are stated with one constant, which may absorb
the fixed viscosity. supNorm is the FE L∞ seminorm on velocities. -/
structure InverseControl (J : H ≃L[ℝ] V) (supNorm : Seminorm ℝ V) (h ν C : ℝ) : Prop where
  energy : ∀ v, ‖J.symm v‖ ≤ (C/h)*‖v‖
  stokes : ∀ v, ‖ν • stokesOperator J v‖ ≤ (C/h)*‖J.symm v‖
  maximum : ∀ v, supNorm v ≤ (C/h)*‖v‖
  agmon : ∀ v, supNorm v ≤ C*Real.sqrt (‖v‖*‖ν • stokesOperator J v‖)

set_option maxHeartbeats 900000 in
theorem load_of_extrapolation (J : H ≃L[ℝ] V) (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H)
    (X Y : V) {ν C Z W q I K : ℝ} (hν : 0 ≤ ν) (hC : 0 ≤ C) (hZ : 0 ≤ Z)
    (hq : 0 ≤ q) (hI : 0 ≤ I)
    (space : SpatialControl J b ν C) (mass : ‖X‖ ≤ Z) (energy : ‖J.symm X‖ ≤ Z)
    (stokes : ‖ν • stokesOperator J X‖ ≤ Z*W^2)
    (ed : ‖X-Y‖ ≤ q) (h1d : ‖J.symm (X-Y)‖ ≤ q*I)
    (ad : ‖ν • stokesOperator J (X-Y)‖ ≤ I^2*q) (coupling : q*I ≤ K) :
    ‖convectionOperator J b Y Y‖^2 ≤
      4*C*ν*(Z^4+Real.sqrt ν*K^2*Z^2+K^4)*(1+W^2) := by
  let B := convectionOperator J b
  let d := X-Y
  have ge (v : V) : ⟪ν • stokesOperator J v,v⟫=ν*‖J.symm v‖^2 := by
    rw [real_inner_smul_left,stokesOperator_energy]
  have diag v : ‖B v v‖^2 ≤ C*‖v‖*(ν*‖J.symm v‖^2)*‖ν • stokesOperator J v‖ := by
    simpa only [ContinuousLinearMap.smul_apply,ge] using space.diagonal v
  have xx : ‖B X X‖^2 ≤ C*ν*Z^4*W^2 := by
    have p := mul_le_mul (mul_le_mul mass (pow_le_pow_left₀ (norm_nonneg _) energy 2)
      (sq_nonneg _) hZ) stokes (norm_nonneg _) (by positivity)
    nlinarith [diag X,mul_le_mul_of_nonneg_left p (mul_nonneg hC hν)]
  have dd : ‖B d d‖^2 ≤ C*ν*K^4 := by
    have p := mul_le_mul (mul_le_mul ed (pow_le_pow_left₀ (norm_nonneg _) h1d 2)
      (sq_nonneg _) hq) ad (norm_nonneg _) (by positivity)
    have k := pow_le_pow_left₀ (mul_nonneg hq hI) coupling 4
    change ‖d‖*‖J.symm d‖^2*‖ν • stokesOperator J d‖ ≤ _ at p
    nlinarith [diag d,mul_le_mul_of_nonneg_left p (mul_nonneg hC hν),
      mul_le_mul_of_nonneg_left k (mul_nonneg hC hν)]
  have cross := space.symmetricLoad d X
  dsimp only [ContinuousLinearMap.smul_apply] at cross
  rw [ge,ge,Real.sqrt_mul hν,Real.sqrt_sq (norm_nonneg _)] at cross
  have pp := mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (h1d.trans coupling) 2)
    energy (norm_nonneg _) (sq_nonneg K)) stokes (norm_nonneg _) (by positivity)
  change ‖J.symm d‖^2*‖J.symm X‖*‖ν • stokesOperator J X‖ ≤ _ at pp
  have linear : ‖B d X+B X d‖^2 ≤ C*ν*Real.sqrt ν*K^2*Z^2*W^2 := by
    nlinarith [mul_le_mul_of_nonneg_left pp (mul_nonneg (mul_nonneg hC hν) (Real.sqrt_nonneg ν))]
  have eq : B Y Y=B X X-(B d X+B X d)+B d d := by
    dsimp [d]; simp only [map_sub,ContinuousLinearMap.sub_apply]; abel
  rw [show convectionOperator J b Y Y=B Y Y by rfl,eq]
  have tr := calc
    ‖B X X-(B d X+B X d)+B d d‖ ≤ ‖B X X-(B d X+B X d)‖+‖B d d‖ := norm_add_le _ _
    _ ≤ (‖B X X‖+‖B d X+B X d‖)+‖B d d‖ := add_le_add_right (norm_sub_le _ _) _
  have big : ‖B X X-(B d X+B X d)+B d d‖^2 ≤ 4*(‖B X X‖^2+‖B d X+B X d‖^2+‖B d d‖^2) := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) tr 2,
      sq_nonneg (‖B X X‖-‖B d X+B X d‖),sq_nonneg (‖B X X‖-‖B d d‖),
      sq_nonneg (‖B d X+B X d‖-‖B d d‖),sq_nonneg ‖B X X‖,sq_nonneg ‖B d X+B X d‖,sq_nonneg ‖B d d‖]
  nlinarith [show 0 ≤ C*ν*Z^4 by positivity,
    show 0 ≤ C*ν*Real.sqrt ν*K^2*Z^2 by positivity,show 0 ≤ C*ν*K^4*W^2 by positivity]

end CNSAV
