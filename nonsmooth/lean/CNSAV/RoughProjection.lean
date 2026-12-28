import CNSAV.InitialLoad
import CNSAV.FortinLift

/-! Transfer of annular pairings to the discrete Riesz representative. Only the
datum and the continuous probes need to be solenoidal. No such condition is
imposed on their projections here. -/

namespace CNSAV.Rough
open scoped RealInnerProductSpace
noncomputable section

variable {X E H V : Type}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Squared error budget for a smooth solenoidal velocity z. The mass
error is scaled by 1/h so that both contributions have the same order. -/
def SmoothApproximation (inc : X →L[ℝ] E) (z : X) (h budget : ℝ)
    (J : H ≃L[ℝ] V) (mass : V →ₗᵢ[ℝ] E) (energy : H →ₗᵢ[ℝ] X) : Prop :=
  ∃ a, (‖inc z - mass (J a)‖ / h)^2 + ‖energy a - z‖^2 ≤ budget

omit [CompleteSpace V] [CompleteSpace E] in
/-- Obtain the smooth comparison from the mixed Stokes estimate for load f.
For a smooth solenoidal z take f = −Δz, whose Stokes velocity is z.
This uses no second-order Fortin hypothesis. -/
theorem stokes_approximant {Q : Type} [AddCommGroup Q] [Module ℝ Q]
    {inc : X →L[ℝ] E} {J : H ≃L[ℝ] V} {mass : V →ₗᵢ[ℝ] E}
    {energy : H →ₗᵢ[ℝ] X} {Xh : Submodule ℝ X} {Qh : Submodule ℝ Q}
    {div : X →ₗ[ℝ] Q →ₗ[ℝ] ℝ} {grad4 : Seminorm ℝ X} {h C budget : ℝ}
    (lift : MixedStokesLiftAssumptions J mass energy inc Xh Qh div grad4 h C)
    (hh : 0 < h) (hc : 0 ≤ C) (f : E) {z : X} (velocity : lift.liftVelocity f = z)
    (bound : (C^2 * h * ‖f‖)^2 ≤ budget) :
    SmoothApproximation inc z h budget J mass energy := by
  subst z
  have mem := ritz_preserves_weak_solenoidal lift f
  rw [← lift.energyRange] at mem
  obtain ⟨a, ha⟩ := LinearMap.mem_range.mp mem
  change energy a = _ at ha
  refine ⟨a, ?_⟩
  have err := (lift.ritzApproximation f).trans
    (mul_le_mul_of_nonneg_left (lift.regularity f) (by positivity))
  rw [← ha, map_sub, lift.commuting] at err
  rw [norm_sub_rev (energy a)]
  have sum : ‖inc (lift.liftVelocity f) - mass (J a)‖ / h +
      ‖lift.liftVelocity f - energy a‖ ≤ C^2 * h * ‖f‖ := by
    rw [div_add' _ _ _ hh.ne', div_le_iff₀ hh]
    linarith only [err]
  apply le_trans _ ((pow_le_pow_left₀ (by positivity) sum 2).trans bound)
  rw [add_sq, add_assoc]
  exact add_le_add le_rfl (le_add_of_nonneg_left (by positivity))

/-- Spatial inputs for one mesh. The H¹ space X embeds into the common L² space E.
First-order Fortin approximation suffices for u. The smooth annular tests w
use the Stokes approximation above and have H² norm of order exp(2j).
K absorbs the fixed datum, domain, and approximation constants. -/
structure Approximation (inc : X →L[ℝ] E) (B : X →L[ℝ] X →L[ℝ] StrongDual ℝ X)
    (u : X) (w : ℕ → X) (K h : ℝ) (J : H ≃L[ℝ] V) (mass : V →ₗᵢ[ℝ] E)
    (energy : H →ₗᵢ[ℝ] X) (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H) : Prop where
  /-- The mass and energy coordinates describe the same velocity. -/
  commute : ∀ z, inc (energy z) = mass (J z)
  /-- The mixed discretization restricts the original skew form. -/
  restrict : ∀ x y z, b x y z = B (energy x) (energy y) (energy z)
  /-- The inverse inequality in discrete coordinates. -/
  inverse : ∀ v, energyNorm J v ≤ K / h * ‖v‖
  /-- A discrete solenoidal first-order approximant to the datum. -/
  datum : ∃ a, ‖inc u - mass (J a)‖ ≤ K * h ∧ ‖a‖ ≤ K
  /-- Discrete solenoidal approximants to the unnormalized annular tests. -/
  probes : ∀ j, SmoothApproximation inc (w j) h
    ((K * h * Real.exp (2 * (j : ℝ)))^2) J mass energy

variable {inc : X →L[ℝ] E} {B : X →L[ℝ] X →L[ℝ] StrongDual ℝ X}
  {u : X} {w : ℕ → X} {K h : ℝ} {J : H ≃L[ℝ] V} {mass : V →ₗᵢ[ℝ] E}
  {energy : H →ₗᵢ[ℝ] X} {b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H}

private theorem projected_probe (A : Approximation inc B u w K h J mass energy b)
    (hk : 0 ≤ K) (hh : 0 < h) (j : ℕ) :
    ‖energy (energyProjection J mass (inc (w j))) - w j‖ ≤
      (K^2 + K) * h * Real.exp (2 * (j : ℝ)) := by
  obtain ⟨a, both⟩ := A.probes j
  have ha := le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans both) (by positivity)
  have he := le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans both) (by positivity)
  rw [div_le_iff₀ hh] at ha
  let p := energyProjection J mass (inc (w j))
  have inv := A.inverse (J (p - a))
  rw [energyNorm, ContinuousLinearEquiv.symm_apply_apply] at inv
  have m := (projection_mass_error J mass (inc (w j)) a).trans ha
  apply (norm_sub_le_norm_sub_add_norm_sub (energy p) (energy a) (w j)).trans
  rw [← map_sub, energy.norm_map]
  apply (add_le_add (inv.trans (mul_le_mul_of_nonneg_left m (div_nonneg hk hh.le))) he).trans
  apply le_of_eq
  field_simp

/-- Energy stability and first-order mass error for the projected datum
from the inverse inequality and its solenoidal approximant. -/
theorem projected_datum (A : Approximation inc B u w K h J mass energy b)
    (hk : 0 ≤ K) (hh : 0 < h) :
    let p := energy (energyProjection J mass (inc u))
    ‖p‖ ≤ K * (1 + K) ∧ ‖inc (p - u)‖ ≤ 2 * K * h := by
  obtain ⟨a, ha, he⟩ := A.datum
  let p := energyProjection J mass (inc u)
  constructor
  · rw [energy.norm_map]
    simpa only [mul_one] using projection_energy_stable J mass (inc u) a 1 h K hh hk A.inverse
      (by simpa only [mul_one] using ha) (by simpa only [mul_one] using he)
  · rw [map_sub, A.commute, norm_sub_rev]
    apply (norm_sub_le_norm_sub_add_norm_sub (inc u) (mass (J a)) (mass (J p))).trans
    rw [norm_sub_rev (mass (J a)), ← map_sub, mass.norm_map, ← map_sub]
    exact (add_le_add ha ((projection_mass_error J mass (inc u) a).trans ha)).trans_eq (by ring)

/-- Uniform constant for the two datum differences and the probe projection error. -/
def transferConstant (K : ℝ) : ℝ :=
  K * (K * (1 + K))^2 * (K^2 + K) + 2 * K^2 * (K * (1 + K) + K)

/-- The discrete load is tested against the original continuous probes. The L²
projection in the test is inserted by orthogonality. The form estimate with a
smooth third argument only needs L² accuracy in one of its first two arguments. -/
theorem pairing_error (A : Approximation inc B u w K h J mass energy b)
    (hk : 0 ≤ K) (hh : 0 < h) (hu : ‖u‖ ≤ K)
    (bounded : ∀ x y z, |B x y z| ≤ K * ‖x‖ * ‖y‖ * ‖z‖)
    (smooth : ∀ j x y, |B x y (w j)| + |B y x (w j)| ≤
      K * Real.exp (2 * (j : ℝ)) * ‖inc x‖ * ‖y‖) (j : ℕ) :
    let p := J (energyProjection J mass (inc u))
    |⟪mass (convectionOperator J b p p), inc (w j)⟫ - B u u (w j)| ≤
      transferConstant K * h * Real.exp (2 * (j : ℝ)) := by
  intro p
  let z := energyProjection J mass (inc u)
  let q := energyProjection J mass (inc (w j))
  let P := energy z
  let W := energy q
  let M := K * (1 + K)
  let R := Real.exp (2 * (j : ℝ))
  have id : ⟪mass (convectionOperator J b p p), inc (w j)⟫ = B P P W := by
    rw [real_inner_comm, ← test_energyProjection J mass, real_inner_comm, test_convectionOperator]
    simp only [p, ContinuousLinearEquiv.symm_apply_apply, A.restrict]
    rfl
  obtain ⟨hp, he⟩ := projected_datum A hk hh
  have probe : |B P P (W - w j)| ≤ K * M * M * ((K^2 + K) * h * R) :=
    (bounded P P (W - w j)).trans (mul_le_mul
      (mul_le_mul (mul_le_mul_of_nonneg_left hp hk) hp (norm_nonneg _) (by positivity))
      (projected_probe A hk hh j) (norm_nonneg _) (by positivity))
  have first : |B (P - u) P (w j)| ≤ K * R * (2 * K * h) * M :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans ((smooth j (P - u) P).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left he (by positivity)) hp
        (norm_nonneg _) (by positivity)))
  have second : |B u (P - u) (w j)| ≤ K * R * (2 * K * h) * K :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans ((smooth j (P - u) u).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left he (by positivity)) hu
        (norm_nonneg _) (by positivity)))
  rw [id, show B P P W - B u u (w j) =
    B P P (W - w j) + B (P - u) P (w j) + B u (P - u) (w j) by
      simp only [map_sub, ContinuousLinearMap.sub_apply]
      ring]
  apply (abs_add_le _ _).trans
  apply (add_le_add ((abs_add_le _ _).trans (add_le_add probe first)) second).trans_eq
  unfold transferConstant
  dsimp [R, M]
  ring

end
end CNSAV.Rough
