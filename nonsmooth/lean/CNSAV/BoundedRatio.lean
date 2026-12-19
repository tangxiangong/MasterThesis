import CNSAV.Main
import CNSAV.LocalizedBudget
import CNSAV.StrongBounds

/-! Strong stability from temporal convergence and a bounded step-to-mesh ratio. -/

namespace CNSAV
open Set
open scoped BigOperators

set_option maxHeartbeats 1200000 in
/-- Transfer the localized joint error bound to the nodal energy norm, the
weighted maximum norm, and the square sums of Stokes and time differences.
The assumed ratio bound `τ² ≤ Kτ * h` is used only after temporal convergence.
Constants depend on the time horizon, the spatial and mesh estimates,
the initial energy bound, and the fixed ratio bound. At Crank–Nicolson
steps the Stokes norm is evaluated at the midpoint. -/
theorem bounded_ratio_stability (T ν γ K L G D R P α M Cinv Kτ startScale : ℝ)
    (hT : 0 < T) (hν : 0 < ν) (hγ : 0 ≤ γ) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hG : 0 ≤ G) (ar : 3/4 < α ∧ α < 1) (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hI : 0 ≤ Cinv) (hratio : 0 ≤ Kτ) :
    ∃ C ≥ 0, ∀ {H V : Type}
      [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      (N : ℕ) (τ h g endScale : ℝ) (t : ℕ → ℝ) (J : H ≃L[ℝ] V)
      (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H) (supNorm : Seminorm ℝ V)
      (w y η ξ : ℝ → H) (U : ℕ → V) (S : ℕ → ℝ),
      0 < h → τ ≤ 1 → τ^2 ≤ Kτ*h → TwoSidedMesh N t T τ α G D R P g startScale endScale →
      SpatialControl J b ν K → InverseControl J supNorm h ν Cinv →
      (∀ x, HasDerivAt w (y x) x) → (∀ x, HasDerivAt y (η x) x) →
      (∀ x, HasDerivAt η (ξ x) x) → Continuous ξ →
      (∀ x, J (y x)+ν • stokesOperator J (J (w x))+convectionOperator J b (J (w x)) (J (w x))=0) →
      ‖J (w 0)‖^2 ≤ L → ν*‖w 0‖^2 ≤ L →
      Trajectory (N+2) t ν γ (J (w 0)) (fun u v => stiffnessForm J u v)
        (fun u v z => convectionForm J b u v z) U S →
      (∀ i ≤ N+2, jointEnergy J w t γ U S i ≤ M*τ^4*(min 1 (t i))^(4*α-3)) →
      (∀ i ≤ N+2, ‖J.symm (U i)‖^2+(S i)^2 ≤ C) ∧
      (∀ i ≤ N+2, Real.sqrt (min 1 (t i))*(supNorm (U i))^2 ≤ C) ∧
      (∑ i ∈ Finset.range (N+2), stepSize t i*‖stokesOperator J (stepVelocity U i)‖^2) +
      (∑ i ∈ Finset.range (N+2), stepSize t i*‖(1/stepSize t i) • (U (i+1)-U i)‖^2) +
      (∑ i ∈ Finset.range (N+2), stepSize t i*((S (i+1)-S i)/stepSize t i)^2) ≤ C := by
  let scale := 1+Kτ
  have hs : 0 < scale := by dsimp [scale]; linarith
  let inverseBound := scale*Cinv
  have hInv : 0 ≤ inverseBound := mul_nonneg hs.le hI
  obtain ⟨Z,hZ,smoothing⟩ := fe_smoothing T ν K L hT.le hν hK hL
  obtain ⟨P₀,hP₀,inputs⟩ := uniform_strong_inputs T ν K (Real.sqrt M) Z inverseBound
    (startScale^4) G D R P α hT hν.le hK (Real.sqrt_nonneg _) (zero_le_one.trans hZ)
    hInv (by positivity) hR hG ar.1
  obtain ⟨Q₀,hQ₀,sums⟩ := strong_sums_for_method T ν γ (L+1) (L/ν) P₀
    hT.le hν hγ (div_nonneg hL hν.le) hP₀
  let C := P₀+(L+1)+Q₀
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro H V _ _ _ _ _ _ N τ h g endScale t J b supNorm w y η ξ U S hh small ratio mesh
    space inverse hw hy hη cξ ode initial₀ initial₁ sol time
  have hτ := mesh.tau_pos
  have delta : 0 < t 1 := by rw [← mesh.zero]; exact mesh.increasing (by decide)
  have hp : 0 ≤ 4*α-3 := by linarith [ar.1]
  have startup : t 1 ≤ startScale^4*τ^4 := by
    have split : ((t 1)^(1-α))^4*(t 1)^(4*α-3)=t 1 := by
      rw [← Real.rpow_natCast,← Real.rpow_mul delta.le,← Real.rpow_add delta,
        show (1-α)*(4:ℕ)+(4*α-3)=1 by ring,Real.rpow_one]
    have upper := pow_le_pow_left₀ (Real.rpow_nonneg delta.le _) mesh.start_upper 4
    rw [mul_pow] at upper
    have weight := Real.rpow_le_one delta.le (mesh.start_le.trans small) hp
    calc
      t 1 = ((t 1)^(1-α))^4*(t 1)^(4*α-3) := split.symm
      _ ≤ (startScale^4*τ^4)*1 := mul_le_mul upper weight (Real.rpow_nonneg delta.le _) (by positivity)
      _ = startScale^4*τ^4 := mul_one _
  have mass i (hi : i ≤ N+2) : ‖J (w (t i))-U i‖ ≤ Real.sqrt M*τ^2 := by
    have ht : 0 ≤ t i := by rw [← mesh.zero]; exact mesh.increasing.monotone (Nat.zero_le i)
    have weight := Real.rpow_le_one (le_min zero_le_one ht) (min_le_left _ _) hp
    have error := (time i hi).trans (mul_le_of_le_one_right (by positivity) weight)
    unfold jointEnergy at error
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt hM,show (τ^2)^2=τ^4 by ring]
    linarith only [error,sq_nonneg (Real.exp (-γ*t i)-S i)]
  -- Scaling both arguments keeps the inverse estimates' quotient unchanged.
  let scaledH := scale*h
  have hh' : 0 < scaledH := mul_pos hs hh
  have scaled : τ^2 ≤ scaledH := by
    exact ratio.trans (mul_le_mul_of_nonneg_right (by dsimp [scale]; linarith) hh.le)
  have factor : inverseBound/scaledH=Cinv/h := by
    exact mul_div_mul_left Cinv h hs.ne'
  have rescaled : InverseControl J supNorm scaledH ν inverseBound := {
    energy v := by simpa only [factor] using inverse.energy v
    stokes v := by simpa only [factor] using inverse.stokes v
    maximum v := by simpa only [factor] using inverse.maximum v
    agmon v := (inverse.agmon v).trans (mul_le_mul_of_nonneg_right
      (by dsimp [inverseBound,scale]; nlinarith only [mul_nonneg hratio hI])
      (Real.sqrt_nonneg _)) }
  have sigma := smoothing J b w y η ξ space hw hy hη cξ ode initial₀ initial₁
  obtain ⟨nodes,sup,load⟩ := inputs N scaledH τ t J b supNorm w U hh' hτ.le small scaled
    mesh.toMeshBounds mesh.equal_start startup space rescaled
    (fun x hx => ⟨(sigma x hx).1.1,(sigma x hx).2⟩) mass
  have init₂ : ‖J.symm (J (w 0))‖^2 ≤ L/ν := by
    rw [ContinuousLinearEquiv.symm_apply_apply,le_div_iff₀ hν]
    linarith only [initial₁]
  have strong := sums (N+2) t J b U S (J (w 0)) mesh.zero mesh.endTime mesh.increasing
    (add_le_add_right initial₀ 1) init₂ sol load
  refine ⟨fun i hi => ?_,fun i hi => (sup i hi).trans ?_,strong.trans ?_⟩
  · have energy := trajectory_stability sol hν.le hγ
      (fun v => (stiffnessForm_norm J v).symm ▸ sq_nonneg _) i hi
    dsimp [C]
    linarith only [nodes i hi, energy, initial₀, sq_nonneg ‖U i‖, hQ₀]
  · dsimp [C]; linarith
  · dsimp [C]; linarith

end CNSAV
