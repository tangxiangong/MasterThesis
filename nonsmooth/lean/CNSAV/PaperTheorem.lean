import CNSAV.ExplicitMesh
import CNSAV.FiniteElementTheorem
import CNSAV.FortinLift
import CNSAV.ODEContinuation
import CNSAV.TrajectoryExistence

namespace CNSAV
open MeasureTheory
open scoped BigOperators

section
variable {H V X E Ω F : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace Ω] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Enlarging the uniform Sobolev constants preserves the input estimates. -/
def SobolevInputs.enlarge
    {J : H ≃L[ℝ] V} {mass : V →ₗᵢ[ℝ] E} {energy : H →ₗᵢ[ℝ] X} {inc : X →L[ℝ] E}
    {grad4 : Seminorm ℝ X} {linf : Seminorm ℝ V} {l4 : V → ℝ} {μ : Measure Ω}
    {b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H} {h C D ε χ : ℝ}
    (data : SobolevInputs (F := F) J mass energy inc grad4 linf l4 μ b h C ε χ)
    (hh : 0 < h) (hD : C ≤ D) :
    SobolevInputs (F := F) J mass energy inc grad4 linf l4 μ b h D ε χ where
  fields := data.fields
  regime := by
    rcases data.regime with ⟨he,z⟩ | ⟨hw,⟨q⟩⟩
    · exact Or.inl ⟨he,z⟩
    · exact Or.inr ⟨hw,⟨{q with
        interpolate := fun v => (q.interpolate v).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD
            (Real.rpow_nonneg (norm_nonneg v) _)) (Real.rpow_nonneg (norm_nonneg (J.symm v)) _))
        embed := fun v => (q.embed v).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _)) }⟩⟩
  poincare x := (data.poincare x).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
  embed4 v := (data.embed4 v).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg (J.symm v)))
  interpolate4 v := (data.interpolate4 v).trans (mul_le_mul_of_nonneg_right hD (Real.sqrt_nonneg _))
  maximumInverse v := (data.maximumInverse v).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hD hh.le) (norm_nonneg _))
  continuousGN v := (data.continuousGN v).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD (sq_nonneg _))
      (pow_nonneg (apply_nonneg grad4 _) 4))
  convection := data.convection

end

set_option maxHeartbeats 1400000 in
/-- End-to-end BE–CN–SAV theorem on the manuscript's explicit graded
mesh. The same projected initial datum supplies both the exact Galerkin
trajectory and the numerical solution. The only PDE-independent
existence input is the named finite-dimensional ODE continuation theorem.
Hill–Süli is used only for the total continuous-space velocity estimate. -/
theorem main_on_explicit_mixed_mesh (T κ ν γ C E₀ ε : ℝ)
    (hT : 0 < T) (hκ : 4 < κ) (hν : 0 < ν) (hγ : 0 < γ) (hC : 1 ≤ C)
    (hE : 0 ≤ E₀) (he : 0 < ε) (he₁ : ε ≤ 1/2) :
    ∃ c > 0, ∃ M ≥ 0, ∀ {H V X E Q Ω F : Type}
      [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
      [NormedAddCommGroup X] [InnerProductSpace ℝ X]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      [AddCommGroup Q] [Module ℝ Q]
      [MeasurableSpace Ω] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      (N : ℕ) (h χ : ℝ) (J : H ≃L[ℝ] V) (mass : V →ₗᵢ[ℝ] E)
      (energy : H →ₗᵢ[ℝ] X) (inc : X →L[ℝ] E)
      (Xh : Submodule ℝ X) (Qh : Submodule ℝ Q) (divergenceTest : X →ₗ[ℝ] Q →ₗ[ℝ] ℝ)
      (grad4 : Seminorm ℝ X) (linf : Seminorm ℝ V) (l4 : V → ℝ) (μ : Measure Ω)
      (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H) (u₀ : solenoidalSpace divergenceTest),
      let t := gridNode T κ N
      let τ := gridTau T κ N
      let z₀ := energyProjection J mass (inc (u₀:X))
      0 < h → h ≤ 1 → τ ≤ 1 → τ^2 ≤ c*h^χ →
      MixedStokesLiftAssumptions J mass energy inc Xh Qh divergenceTest grad4 h C →
      SobolevInputs (F := F) J mass energy inc grad4 linf l4 μ b h C ε χ →
      ‖(u₀:X)‖ ≤ E₀ → FiniteODEContinuation V →
      ∃ (w y η ξ : ℝ → H) (U : ℕ → V) (S : ℕ → ℝ),
        (w 0=z₀ ∧ (∀ x,HasDerivAt w (y x) x) ∧ (∀ x,HasDerivAt y (η x) x) ∧
          (∀ x,HasDerivAt η (ξ x) x) ∧ Continuous ξ ∧
          (∀ x,J (y x)+ν • stokesOperator J (J (w x))+convectionOperator J b (J (w x)) (J (w x))=0)) ∧
        Trajectory (N+2) t ν γ (J z₀) (fun u v => stiffnessForm J u v)
          (fun u v z => convectionForm J b u v z) U S ∧
        (∀ U' S',Trajectory (N+2) t ν γ (J z₀) (fun u v => stiffnessForm J u v)
          (fun u v z => convectionForm J b u v z) U' S' →
          ∀ i ≤ N+2,U' i=U i ∧ S' i=S i) ∧
        (∀ i ≤ N+2,jointEnergy J w t γ U S i+errorDissipation N J w t ν γ U S ≤ M*τ^4) ∧
        (∀ i ≤ N+2,‖J.symm (U i)‖^2+(S i)^2 ≤ M) ∧
        (∀ i ≤ N+2,Real.sqrt (min 1 (t i))*(linf (U i))^2 ≤ M) ∧
        strongSum (N+2) t J U S ≤ M ∧
        (∀ (u : ℝ → E) (h1 : E → ℝ) (Cs : ℝ), 0 ≤ Cs → (∀ v,0 ≤ h1 v) →
          HillSuliSpatialError u (fun x => mass (J (w x))) h1 h Cs T →
          ∀ i, 0 < i → i ≤ N+2 →
            ‖u (t i)-mass (U i)‖ ≤ Real.sqrt M*τ^2+Cs*h^2*(min 1 (t i))^(-(1/2:ℝ)) ∧
            |Real.exp (-γ*t i)-S i| ≤ Real.sqrt M*τ^2) := by
  obtain ⟨Cδ,hδ,mesh⟩ := explicit_mesh_for_time_estimates hT hκ
  let D := mixedLiftConstant C
  have C0 := zero_le_one.trans hC
  have dC : C ≤ D := by dsimp [D,mixedLiftConstant]; nlinarith only [sq_nonneg C]
  have d1 : 1 ≤ D := mixed_lift_constant_ge_one C C0
  have kp : 0 < κ := by linarith only [hκ]
  obtain ⟨c,hc,M,hM,est⟩ := main_from_finite_element_assumptions
    T ν γ D E₀ (Real.exp 1*κ*(T^(1/κ)/T)) ((1+Real.exp 1)^2) (Real.exp 1/2) 2 (gridExponent κ) Cδ ε
    hT hν hγ d1 hE (by positivity) (grid_exponent_range hκ).1 (by positivity) hδ he he₁
  refine ⟨c,hc,M,hM,?_⟩
  intro H V X E Q Ω F _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ N h χ J mass energy inc Xh Qh d grad4 linf l4 μ b u₀
    t τ z₀ hh hh₁ tau coupled mixed spatial initial continuation
  have ⟨taupos, equal, startup, grd⟩ := mesh N
  have data : FiniteElementAssumptions (F := F) J mass energy inc (solenoidalSpace d)
      grad4 linf l4 μ b h D ε χ :=
    ⟨spatial.enlarge hh dC,mixedStokesLiftData mixed hh hC⟩
  have skew (v : H) : b v v v=0 := by
    have h := data.convection (J v) (J v) (J v)
    simp [convectionForm] at h
    exact h
  obtain ⟨w,y,η,ξ,hw₀,hw,hy,hη,cξ,ode⟩ := semidiscrete_existence continuation J b z₀ ν hν.le skew
  obtain ⟨U,S,sol,unique⟩ := trajectory_exists_unique J b (N+2) t grd.increasing ν γ hν.le hγ.le (J z₀)
  have bound := est N τ h χ t J mass energy inc (solenoidalSpace d) grad4 linf l4 μ b u₀ w y η ξ U S
    hh hh₁ taupos tau coupled grd equal (startup tau) data initial hw₀ hw hy hη cξ ode (by simpa only [hw₀] using sol)
  exact ⟨w,y,η,ξ,U,S,⟨hw₀,hw,hy,hη,cξ,ode⟩,sol,unique,bound⟩

end CNSAV
