import CNSAV.ExactTemporal
import CNSAV.WeakTime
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
/-- Additional coupled strong-stability and mixed-space theorem on the manuscript's explicit graded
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

set_option maxHeartbeats 1500000 in
/-- On any two-sided graded mesh, exactly divergence-free spatial data
give uniform nodal energy norms, history, weak time differences, localized
joint error and integrated dissipation. The time threshold and all bounds
precede the spatial mesh and the number of time steps. ODE continuation
supplies the exact Galerkin trajectory; the external spatial error estimate
is used only for comparison with the continuous velocity. -/
theorem main_on_graded_exact_mesh (T α G Dg R Pg g V₀ S₀ ν γ C E₀ : ℝ)
    (hT : 0 < T) (ar : 3/4 < α ∧ α < 1) (hG : 0 ≤ G) (hR : 0 ≤ R) (hg : 0 < g) (hν : 0 < ν) (hγ : 0 < γ) (hC : 1 ≤ C) (hE : 0 ≤ E₀) :
    ∃ τ₀ > 0, ∃ M ≥ 0, ∀ {H V X E Q Ω F : Type}
      [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
      [NormedAddCommGroup X] [InnerProductSpace ℝ X]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      [AddCommGroup Q] [Module ℝ Q]
      [MeasurableSpace Ω] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      (N : ℕ) (t : ℕ → ℝ) (τ h : ℝ) (J : H ≃L[ℝ] V) (mass : V →ₗᵢ[ℝ] E)
      (energy : H →ₗᵢ[ℝ] X) (inc : X →L[ℝ] E)
      (Xh : Submodule ℝ X) (Qh : Submodule ℝ Q) (divergenceTest : X →ₗ[ℝ] Q →ₗ[ℝ] ℝ)
      (grad4 : Seminorm ℝ X) (linf : Seminorm ℝ V) (l4 : V → ℝ) (μ : Measure Ω)
      (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H) (u₀ : solenoidalSpace divergenceTest),
      let z₀ := energyProjection J mass (inc (u₀:X))
      TwoSidedMesh N t T τ α G Dg R Pg g V₀ S₀ → 0 < h → τ ≤ τ₀ →
      MixedStokesLiftAssumptions J mass energy inc Xh Qh divergenceTest grad4 h C →
      SobolevInputs (F := F) J mass energy inc grad4 linf l4 μ b h C (1/2) 1 →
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
        (∀ i ≤ N+2, ‖J.symm (U i)‖ ≤ M) ∧
        (∑ i ∈ Finset.range N, regK t i*‖J.symm (history t U (i+2))‖^2) ≤ M ∧
        (∀ i < N+2, ‖massDual J ((1/stepSize t i) • (U (i+1)-U i))‖+
           |(S (i+1)-S i)/stepSize t i| ≤ M) ∧
        (∀ i ≤ N+2, jointEnergy J w t γ U S i ≤ M*τ^4*(min 1 (t i))^(4*α-3)) ∧
        (∀ i ≤ N+2, jointEnergy J w t γ U S i+errorDissipation N J w t ν γ U S ≤ M*τ^4) ∧
        (∀ (u : ℝ → E) (h1 : E → ℝ) (Cs : ℝ), 0 ≤ Cs → (∀ v,0 ≤ h1 v) →
          HillSuliSpatialError u (fun x => mass (J (w x))) h1 h Cs T →
          ∀ i, 0 < i → i ≤ N+2 →
          ‖u (t i)-mass (U i)‖ ≤ Real.sqrt M*τ^2*(min 1 (t i))^(2*α-3/2)+
            Cs*h^2*(min 1 (t i))^(-(1/2:ℝ)) ∧
          |Real.exp (-γ*t i)-S i| ≤ Real.sqrt M*τ^2*(min 1 (t i))^(2*α-3/2)) := by
  let D := mixedLiftConstant C
  have c0 := zero_le_one.trans hC
  have dC : C ≤ D := by dsimp [D,mixedLiftConstant]; linarith only [sq_nonneg C]
  have d1 : 1 ≤ D := mixed_lift_constant_ge_one C c0
  let Cs := interpolationConstant D
  have cs1 : 1 ≤ Cs := (le_max_left _ _).trans (le_max_right _ _)
  obtain ⟨K,hK,controls⟩ := spatial_control_from_pairings ν Cs hν cs1
  let P := (1+C)*(1+(1+C))*E₀
  let L := (C*E₀)^2+ν*P^2
  have hp : 0 ≤ P := by dsimp [P]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  obtain ⟨A,hA,τ₀,ht,method⟩ := exact_temporal_on_graded_mesh (D := Dg)
    (P := Pg) (V₀ := V₀) (S₀ := S₀) hT ar hG hR hg hν hγ hK hL (sq_nonneg C)
  let Y := (1+2*R)*A
  let F := Real.exp (γ*T)
  let Z := Real.sqrt (L+1)
  let W := ν*A+F*Z*(K*Y^2)+γ*Z+F*(K*Y^2)*A
  let M := 2*A+T*Y^2+W
  have wf : 0 ≤ W := by dsimp [W,F,Z]; positivity
  have tY : 0 ≤ T*Y^2 := by positivity
  have mA : A ≤ M := by dsimp [M]; linarith
  have hm : 0 ≤ M := hA.trans mA
  refine ⟨τ₀,ht,M,hm,?_⟩
  intro H V X E Q Ω Fv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ N t τ h J mass energy inc Xh Qh d grad4 linf l4 μ b u₀
    z₀ geometry hh small mixed spatial initial continuation
  have lift := mixedStokesLiftData mixed hh hC
  have data := spatial.enlarge hh dC
  let g4 := fun v => grad4 (energy (J.symm v))
  have norms := spatial_norms_from_lift J mass energy inc (solenoidalSpace d) grad4 l4 linf h D hh d1 lift
    data.poincare data.fields.l4_nonneg data.embed4 data.interpolate4 data.continuousGN
  have space := controls J b l4 g4 linf data.fields.advective data.fields.divergencePairing norms
    data.fields.derive_pairings data.convection
  have exactDiv : ∀ v, spatial.fields.divergence v =ᵐ[μ] 0 := by
    rcases spatial.regime with h | h
    · exact h.2
    · norm_num at h
  have quad := exact_quadratic_energy J b spatial.fields exactDiv spatial.interpolate4 spatial.convection
  obtain ⟨w,y,η,ξ,hw₀,hw,hy,hη,cξ,ode⟩ := semidiscrete_existence continuation J b z₀ ν hν.le (fun v => space.skew v v)
  have mesh := geometry.toMeshBounds
  obtain ⟨U,S,sol,unique⟩ := trajectory_exists_unique J b (N+2) t mesh.increasing ν γ hν.le hγ.le (J z₀)
  have mass₀ := (projection_mass_stable J mass (inc (u₀:X))).trans
    ((spatial.poincare _).trans (mul_le_mul_of_nonneg_left initial c0))
  have energy₀ := (mixed_initial_energy_projection mixed hh c0 u₀).trans
    (mul_le_mul_of_nonneg_left initial (by positivity))
  have massSq : ‖J z₀‖^2 ≤ L := (pow_le_pow_left₀ (norm_nonneg _) mass₀ 2).trans
    (le_add_of_nonneg_right (mul_nonneg hν.le (sq_nonneg P)))
  have energySq : ν*‖z₀‖^2 ≤ L := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) energy₀ 2) hν.le).trans (le_add_of_nonneg_left (sq_nonneg _))
  obtain ⟨nodes,localE,diss⟩ := method N t τ J b w y η ξ U S geometry small space quad hw hy hη cξ ode
    (hw₀ ▸ massSq) (hw₀ ▸ energySq) (hw₀ ▸ sol)
  obtain ⟨hist,weak⟩ := history_and_weak_time mesh J b hν.le hγ.le hA hR hK sol
    (add_le_add_right massSq 1) nodes space.energyDual
  refine ⟨w,y,η,ξ,U,S,⟨hw₀,hw,hy,hη,cξ,ode⟩,sol,unique,fun i hi => (nodes i hi).trans mA,
    hist.trans (by change T*Y^2 ≤ M; dsimp [M]; linarith),
    fun i hi => (weak i hi).trans (by change W ≤ M; dsimp [M]; linarith),?_,?_,?_⟩
  · intro i hi
    exact (localE i hi).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right mA (by positivity))
      (Real.rpow_nonneg (le_min zero_le_one (by rw [← mesh.zero]; exact mesh.increasing.monotone (Nat.zero_le _))) _))
  · intro i hi
    have p : 0 ≤ 4*α-3 := by linarith [ar.1]
    have s0 : 0 ≤ min 1 (t i) := le_min zero_le_one (by rw [← mesh.zero]; exact mesh.increasing.monotone (Nat.zero_le _))
    have unit := Real.rpow_le_one s0 (min_le_left _ _) p
    have e := (localE i hi).trans (mul_le_mul_of_nonneg_left unit (mul_nonneg hA (pow_nonneg geometry.tau_pos.le 4)))
    have m2 : 2*A ≤ M := by dsimp [M]; linarith
    linarith only [e,diss,mul_le_mul_of_nonneg_right m2 (show 0 ≤ τ^4 by positivity)]
  · intro u h1 Csp cs hn spatialError i hi index
    let σ := min 1 (t i)
    let μt := 2*α-3/2
    have sp : 0 < σ := lt_min zero_lt_one (by rw [← mesh.zero]; exact mesh.increasing hi)
    have scale : (σ^μt)^2=σ^(4*α-3) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul sp.le]; congr 1; dsimp [μt]; ring
    have rate := nodal_error (e := J (w (t i))-U i) (z := Real.exp (-γ*t i)-S i)
      (mul_nonneg (Real.sqrt_nonneg M) (Real.rpow_nonneg sp.le μt)) (τ := τ) (by
        rw [mul_pow,Real.sq_sqrt hm,scale]
        have bd := (localE i index).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right mA (by positivity)) (Real.rpow_nonneg sp.le _))
        change _ ≤ M*σ^(4*α-3)*τ^4
        apply bd.trans_eq; ring)
    have dom : t i ∈ Set.Ioc 0 T := ⟨sp.trans_le (min_le_right _ _),by
      rw [← mesh.endTime]; exact mesh.increasing.monotone index⟩
    have vel := total_velocity_error (U := mass (U i)) (τ := τ) (L := Real.sqrt M*σ^μt) spatialError dom hh.le cs hn (by
      simpa only [← mass.map_sub,mass.norm_map] using rate.1)
    exact ⟨vel.trans_eq (by ring),rate.2.trans_eq (by ring)⟩

set_option maxHeartbeats 1500000 in
/-- On the explicit graded mesh, exactly divergence-free spatial data
give uniform nodal energy norms, history, weak time differences, localized
joint error and integrated dissipation. The time threshold and all bounds
precede the spatial mesh and the number of time steps. ODE continuation
supplies the exact Galerkin trajectory; the external spatial error estimate
is used only for comparison with the continuous velocity. -/
theorem main_on_explicit_exact_mesh (T κ ν γ C E₀ : ℝ)
    (hT : 0 < T) (hκ : 4 < κ) (hν : 0 < ν) (hγ : 0 < γ) (hC : 1 ≤ C) (hE : 0 ≤ E₀) :
    ∃ τ₀ > 0, ∃ M ≥ 0, ∀ {H V X E Q Ω F : Type}
      [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
      [NormedAddCommGroup X] [InnerProductSpace ℝ X]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      [AddCommGroup Q] [Module ℝ Q]
      [MeasurableSpace Ω] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      (N : ℕ) (h : ℝ) (J : H ≃L[ℝ] V) (mass : V →ₗᵢ[ℝ] E)
      (energy : H →ₗᵢ[ℝ] X) (inc : X →L[ℝ] E)
      (Xh : Submodule ℝ X) (Qh : Submodule ℝ Q) (divergenceTest : X →ₗ[ℝ] Q →ₗ[ℝ] ℝ)
      (grad4 : Seminorm ℝ X) (linf : Seminorm ℝ V) (l4 : V → ℝ) (μ : Measure Ω)
      (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H) (u₀ : solenoidalSpace divergenceTest),
      let t := gridNode T κ N
      let τ := gridTau T κ N
      let z₀ := energyProjection J mass (inc (u₀:X))
      0 < h → τ ≤ τ₀ →
      MixedStokesLiftAssumptions J mass energy inc Xh Qh divergenceTest grad4 h C →
      SobolevInputs (F := F) J mass energy inc grad4 linf l4 μ b h C (1/2) 1 →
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
        (∀ i ≤ N+2, ‖J.symm (U i)‖ ≤ M) ∧
        (∑ i ∈ Finset.range N, regK t i*‖J.symm (history t U (i+2))‖^2) ≤ M ∧
        (∀ i < N+2, ‖massDual J ((1/stepSize t i) • (U (i+1)-U i))‖+
           |(S (i+1)-S i)/stepSize t i| ≤ M) ∧
        (∀ i ≤ N+2, jointEnergy J w t γ U S i ≤ M*τ^4*(min 1 (t i))^(4*gridExponent κ-3)) ∧
        (∀ i ≤ N+2, jointEnergy J w t γ U S i+errorDissipation N J w t ν γ U S ≤ M*τ^4) ∧
        (∀ (u : ℝ → E) (h1 : E → ℝ) (Cs : ℝ), 0 ≤ Cs → (∀ v,0 ≤ h1 v) →
          HillSuliSpatialError u (fun x => mass (J (w x))) h1 h Cs T →
          ∀ i, 0 < i → i ≤ N+2 →
          ‖u (t i)-mass (U i)‖ ≤ Real.sqrt M*τ^2*(min 1 (t i))^(2*gridExponent κ-3/2)+
            Cs*h^2*(min 1 (t i))^(-(1/2:ℝ)) ∧
          |Real.exp (-γ*t i)-S i| ≤ Real.sqrt M*τ^2*(min 1 (t i))^(2*gridExponent κ-3/2)) := by

  have kp : 0 < κ := by linarith
  obtain ⟨τ₀,ht,M,hm,est⟩ := main_on_graded_exact_mesh T (gridExponent κ)
    (Real.exp 1*κ*(T^(1/κ)/T)) ((1+Real.exp 1)^2) (Real.exp 1/2) 2
    (((T/2)^(1/κ)/T)/2) (κ*(T^(1/κ)/T)) (T/(T/2)^(1/κ)) ν γ C E₀
    hT (grid_exponent_range hκ) (by positivity) (by positivity) (by positivity) hν hγ hC hE
  exact ⟨τ₀,ht,M,hm,fun N h J mass energy inc Xh Qh d grad4 linf l4 μ b u₀ =>
    est N _ _ h J mass energy inc Xh Qh d grad4 linf l4 μ b u₀ (explicit_two_sided_mesh hT hκ N)⟩

end CNSAV
