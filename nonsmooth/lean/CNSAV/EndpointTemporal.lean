import CNSAV.Endpoint
import CNSAV.WeightedResidual

/-! The critical temporal estimate for the actual Galerkin and SAV evolutions. -/

namespace CNSAV
open scoped BigOperators

/-- For an exactly divergence-free velocity space, the critical grading
exponent `3/4` gives uniform nodal energy bounds and second-order temporal
convergence. The temporal threshold and constants precede all spatial
spaces, meshes and trajectories. -/
theorem temporal_at_critical_grading {T G D R P g V₀ S₀ γ K L Q : ℝ}
    (hT : 0 < T) (hG : 0 ≤ G) (hR : 0 ≤ R) (hg : 0 < g) (hγ : 0 < γ)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hQ : 0 ≤ Q) :
    ∃ M ≥ 0, ∃ τ₀ > 0, ∀ {H V : Type}
      [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      (N : ℕ) (t : ℕ → ℝ) (τ : ℝ) (J : H ≃L[ℝ] V) (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H)
      (w y η ξ : ℝ → H) (U : ℕ → V) (S : ℕ → ℝ),
      TwoSidedMesh N t T τ (3/4) G D R P g V₀ S₀ →
      τ ≤ τ₀ → SpatialControl J b 1 K →
      (∀ d z, |convectionForm J b d d z| ≤ Q*‖d‖*‖J.symm d‖*‖J.symm z‖) →
      (∀ x, HasDerivAt w (y x) x) → (∀ x, HasDerivAt y (η x) x) →
      (∀ x, HasDerivAt η (ξ x) x) → Continuous ξ →
      (∀ x, J (y x)+stokesOperator J (J (w x))+convectionOperator J b (J (w x)) (J (w x))=0) →
      ‖J (w 0)‖^2 ≤ L → ‖w 0‖^2 ≤ L →
      Trajectory (N+2) t 1 γ (J (w 0)) (fun v z => stiffnessForm J v z)
        (fun a v z => convectionForm J b a v z) U S →
      (∀ i ≤ N+2, ‖J.symm (U i)‖ ≤ M) ∧
      (∀ i ≤ N+2, jointEnergy J w t γ U S i ≤ M*τ^4) ∧
      (∀ j ≤ N+2, prefixDissipation j J w t 1 γ U S ≤ M*τ^4) := by
  obtain ⟨Cρ,hCρ,weighted⟩ := critical_sampled_residual_budget (D := D) (P := max 0 P)
    hT hγ.le hK hL hG hR (le_max_left _ _)
  obtain ⟨M,hM,τ₀,hτ₀,method⟩ := temporal_at_critical_grading_of_budget (D := D) (P := P)
    (V₀ := V₀) (S₀ := S₀) hT hG hR hg hγ hK hL hQ hCρ
  refine ⟨M,hM,τ₀,hτ₀,?_⟩
  intro H V _ _ _ _ _ _ N t τ J b w y η ξ U S mesh small space quad hw hy hη cξ ode mass energy sol
  have geometry : MeshBounds N t T τ (3/4) G D R (max 0 P) :=
    { mesh.toMeshBounds with
      patch := fun i hi => (mesh.patch i hi).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (sub_nonneg.mpr (mesh.increasing.monotone (by omega : i+2 ≤ i+3)))) }
  exact method N t τ J b w y η ξ U S mesh small space quad hw hy hη cξ ode mass energy sol
    (weighted N τ t J b w y η ξ mesh.tau_pos.le geometry space hw hy hη cξ ode mass energy)

end CNSAV
