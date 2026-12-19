import CNSAV.ResidualBudget

/-! Graded consistency of sampled CN steps by averaging the weak equation. -/
namespace CNSAV
open Set

/-- The pointwise sum of the velocity dual residual and the absolute scalar
residual on each regular step is bounded by a constant times
`(regK t i / sigmaOld t i)^2`. The constant depends only on the time horizon,
viscosity, damping, smoothing, convection and mesh constants. The trajectory
solves the semidiscrete ODE and has the stated weighted bounds through the
continuous second derivative `η`. The consistency estimate integrates the
equation on the step and bounds the resulting averages and the two-node
extrapolate. -/
theorem averaged_sampled_residual (T ν γ K L G D R P α : ℝ)
    (hν : 0 ≤ ν) (hγ : 0 ≤ γ) (hK : 0 ≤ K) (hL : 0 ≤ L) :
    ∃ C ≥ 0, ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      (N : ℕ) (τ : ℝ) (t : ℕ → ℝ) (J : H ≃L[ℝ] V)
      (B : H →L[ℝ] H →L[ℝ] StrongDual ℝ H) (w y η : ℝ → H),
      MeshBounds N t T τ α G D R P →
      (∀ v, B v v v = 0) → (∀ u v, ‖B u v‖ ≤ L*‖u‖*‖v‖) →
      (∀ x, HasDerivAt w (y x) x) → (∀ x, HasDerivAt y (η x) x) → Continuous η →
      (∀ x, J (y x)+ν • stokesOperator J (J (w x))+convectionOperator J B (J (w x)) (J (w x)) = 0) →
      (∀ x ∈ Icc 0 T, ‖w x‖^2 ≤ K^2 ∧ x^2*‖y x‖^2 ≤ K^2 ∧ x^4*‖η x‖^2 ≤ K^2) →
      ∀ i < N, residualSize J B w t ν γ i ≤ C*(regK t i/sigmaOld t i)^2 := by
  let Kx := (1+2*R)*K
  let Cv := ν*K/2+Real.exp (γ*T)*γ^2*(L*Kx^2)+(2*L*Kx*((1+R)*K*P^2)+6*L*K^2)
  let Cs := γ^3/2+Real.exp (γ*T)*L*Kx^2*(K+(1+R)*K*P^2)
  refine ⟨max 0 (Cv+Cs), le_max_left _ _, ?_⟩
  intro H _ _ _ V _ _ _ N τ t J B w y η mesh skew conv hw hy cη ode smooth i hi
  let inv := 1/sigmaOld t i
  have ca : t (i+1) < t (i+2) := mesh.increasing (by omega)
  have az : t (i+2) < t (i+3) := mesh.increasing (by omega)
  have c0 : 0 < t (i+1) := by
    rw [← mesh.zero]
    exact mesh.increasing (by omega)
  have zT : t (i+3) ≤ T := by
    rw [← mesh.endTime]
    exact mesh.increasing.monotone (by omega)
  have patch := patch_smoothing w y η c0 (sq_nonneg K) (fun x hx =>
    smooth x ((Icc_subset_Icc c0.le zT) hx))
  rw [Real.sqrt_sq hK] at patch
  have hinv : 1 ≤ inv := (le_div_iff₀ (sigma_pos mesh i)).mpr (by
    simpa only [one_mul] using min_le_left (1:ℝ) (t (i+1)))
  obtain ⟨vel, scalar⟩ := sampled_consistency J B t w y η i ca az (c0.trans ca).le zT
    hγ hν hK hL hinv (mesh.ratio i hi) (mesh.patch i hi) skew conv hw hy cη (fun x _ => ode x) patch
  change ‖sampledVelocityResidual J B t w ν γ i‖ ≤ Cv*(regK t i*inv)^2 at vel
  change |sampledScalarResidual B t w γ i| ≤ Cs*(regK t i*inv)^2 at scalar
  unfold residualSize
  calc
    _ ≤ Cv*(regK t i*inv)^2 + Cs*(regK t i*inv)^2 := add_le_add vel scalar
    _ = (Cv+Cs)*(regK t i/sigmaOld t i)^2 := by dsimp [inv]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

end CNSAV
