import CNSAV.Temporal
import CNSAV.PredictorBounds

namespace CNSAV
open Set
open scoped RealInnerProductSpace BigOperators

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

noncomputable def jointEnergy (J : H ≃L[ℝ] V) (w : ℝ → H) (t : ℕ → ℝ)
    (γ : ℝ) (U : ℕ → V) (S : ℕ → ℝ) (n : ℕ) :=
  ‖J (w (t n))-U n‖^2+(Real.exp (-γ*t n)-S n)^2

noncomputable def errorDissipation (N : ℕ) (J : H ≃L[ℝ] V) (w : ℝ → H)
    (t : ℕ → ℝ) (ν γ : ℝ) (U : ℕ → V) (S : ℕ → ℝ) :=
  let e := fun n => J (w (t n))-U n
  let z := fun n => Real.exp (-γ*t n)-S n
  t 1*(ν*‖J.symm (e 1)‖^2+γ*(z 1)^2)+t 1*(ν*‖J.symm (e 2)‖^2+γ*(z 2)^2)+
    ∑ i ∈ Finset.range N,regK t i*(ν*‖J.symm (midpoint (fun j => e (j+1)) i)‖^2+
      γ*(midpointS (fun j => z (j+1)) i)^2)

set_option maxHeartbeats 1000000 in
/-- Temporal part of the main theorem from *spatial* controls and the
Galerkin ODE. There is no smoothing, residual or Gronwall hypothesis.
The initial data bounds concern only mass and stiffness energy. The
constants are uniform in h, τ, N, the ODE operators and its derivatives. -/
theorem main_temporal (T ν γ K L G D R P α Cq Cδ : ℝ)
    (hT : 0 < T) (hν : 0 < ν) (hγ : 0 < γ) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hG : 0 ≤ G) (hα : 3/4 < α) (hR : 0 ≤ R) (hq : 0 ≤ Cq) (hd : 0 ≤ Cδ) :
    ∃ c > 0, ∃ C ≥ 0, ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      (N : ℕ) (τ h χ : ℝ) (t : ℕ → ℝ) (J : H ≃L[ℝ] V)
      (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H) (w y η ξ : ℝ → H) (U : ℕ → V) (S : ℕ → ℝ),
      0 < h → 0 < τ → τ ≤ 1 → τ^2 ≤ c*h^χ → MeshBounds N t T τ α G D R P →
      t 1=t 2-t 1 → t 1 ≤ Cδ*τ^4 → SpatialControl J b ν K →
      (∀ d v, |convectionForm J b d d v| ≤ (Cq*h^(-χ)*‖d‖^2)*‖J.symm v‖) →
      (∀ x, HasDerivAt w (y x) x) → (∀ x,HasDerivAt y (η x) x) →
      (∀ x,HasDerivAt η (ξ x) x) → Continuous ξ →
      (∀ x,J (y x)+ν • stokesOperator J (J (w x))+convectionOperator J b (J (w x)) (J (w x))=0) →
      ‖J (w 0)‖^2 ≤ L → ν*‖w 0‖^2 ≤ L →
      Trajectory (N+2) t ν γ (J (w 0)) (fun u v => stiffnessForm J u v)
        (fun u v z => convectionForm J b u v z) U S →
      (∀ i ≤ N+2,jointEnergy J w t γ U S i ≤ C*τ^4) ∧
      errorDissipation N J w t ν γ U S ≤ C*τ^4 := by
  obtain ⟨Z,hZ,reg⟩ := fe_smoothing T ν K L hT.le hν hK hL
  have z0 := zero_le_one.trans hZ
  let Cx := 2*K*((1+2*R)*(1+K)*Real.sqrt Z)
  obtain ⟨c,hc,M,hM,time⟩ := temporal_from_smoothing
    T ν γ (Real.sqrt Z) K G D R P α Cx Cq Cδ hT hν hγ (Real.sqrt_nonneg _) hK hG hα hR
    (by dsimp [Cx]; positivity) hq hd
  refine ⟨c,hc,M,hM,?_⟩
  intro H normH innerH completeH V normV innerV completeV N τ h χ t J b w y η ξ U S hh hτ hτ1 couple mesh eq small space quad hw hy hη cξ ode e₀ h₀ sol
  have regularity := reg J b w y η ξ space hw hy hη cξ ode e₀ h₀
  apply time N τ h χ t J b w y η U S hh hτ.le couple mesh eq small (fun v => space.skew v v)
    space.energyDual _ quad hw hy (continuous_iff_continuousAt.mpr (fun x => (hη x).continuousAt)) (fun x _ => ode x) _ sol
  · exact fun i hi d v => predictor_linear_test J b w space hK z0 mesh
      (fun x hx => ⟨(regularity x hx).1.1,(regularity x hx).2⟩) i hi d v
  · intro x hx; rw [Real.sq_sqrt z0]; exact (regularity x hx).1

omit [CompleteSpace H] [CompleteSpace V] in
/-- The continuous velocity belongs to the ambient L² space E and may
lie outside V_h. The isometric inclusion I transports only the FE error. -/
theorem main_total {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (I : V →ₗᵢ[ℝ] E) (J : H ≃L[ℝ] V) (u : ℝ → E) (w : ℝ → H) (t : ℕ → ℝ)
    (U : ℕ → V) (S : ℕ → ℝ) (h1 : E → ℝ) {h C T γ M τ : ℝ} (n : ℕ)
    (hh : 0 ≤ h) (hC : 0 ≤ C) (hm : 0 ≤ M) (ht : t n ∈ Ioc 0 T)
    (hn : ∀ v, 0 ≤ h1 v) (spatial : HillSuliSpatialError u (fun x => I (J (w x))) h1 h C T)
    (temporal : jointEnergy J w t γ U S n ≤ M*τ^4) :
    ‖u (t n)-I (U n)‖ ≤ Real.sqrt M*τ^2+C*h^2*(min 1 (t n))^(-(1/2:ℝ)) ∧
      |Real.exp (-γ*t n)-S n| ≤ Real.sqrt M*τ^2 := by
  have rate := nodal_error (e := J (w (t n))-U n) (z := Real.exp (-γ*t n)-S n)
    (Real.sqrt_nonneg M) (τ := τ) (by simpa only [Real.sq_sqrt hm] using temporal)
  refine ⟨total_velocity_error spatial ht hh hC hn ?_,rate.2⟩
  simpa only [← I.map_sub,I.norm_map] using rate.1

end CNSAV
