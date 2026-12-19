import CNSAV.ExactTemporal
import CNSAV.MixedProduct
import CNSAV.BoundedRatio
import CNSAV.SpatialEvolution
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

set_option maxHeartbeats 2200000 in
/-- The two-sided graded-mesh theorem for both spatial regimes. The time
threshold and the joint error bound precede all mesh choices. The index χ
selects the supplied Sobolev data only. No ratio enters the nodal, history,
weak time-difference or prefix error conclusions. A prescribed bound Kτ
on τ²/h gives the separate strong estimates. The continuous velocity
comparison follows from the evolution data with constant Cx. -/
theorem main_on_graded_mixed_mesh (T α G Dg R Pg g V₀ S₀ ν γ C E₀ : ℝ)
    (hT : 0 < T) (ar : 3/4 < α ∧ α < 1) (hG : 0 ≤ G) (hR : 0 ≤ R) (hg : 0 < g) (hν : 0 < ν) (hγ : 0 < γ) (hC : 1 ≤ C) (hE : 0 ≤ E₀) :
    ∃ τ₀ > 0, ∃ M ≥ 0, ∀ Kτ Cx : ℝ, 0 ≤ Kτ → 0 ≤ Cx →
    ∃ B ≥ 0, ∃ Csp ≥ 0, ∀ {H V X E Q Ω F : Type}
      [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
      [NormedAddCommGroup X] [InnerProductSpace ℝ X]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      [AddCommGroup Q] [Module ℝ Q]
      [MeasurableSpace Ω] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      (N : ℕ) (t : ℕ → ℝ) (τ h χ : ℝ) (J : H ≃L[ℝ] V) (mass : V →ₗᵢ[ℝ] E)
      (energy : H →ₗᵢ[ℝ] X) (inc : X →L[ℝ] E)
      (Xh : Submodule ℝ X) (Qh : Submodule ℝ Q) (divergenceTest : X →ₗ[ℝ] Q →ₗ[ℝ] ℝ)
      (grad4 : Seminorm ℝ X) (linf : Seminorm ℝ V) (l4 : V → ℝ) (μ : Measure Ω)
      (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H) (u₀ : solenoidalSpace divergenceTest),
      let z₀ := energyProjection J mass (inc (u₀:X))
      TwoSidedMesh N t T τ α G Dg R Pg g V₀ S₀ → 0 < h → τ ≤ τ₀ →
      MixedStokesLiftAssumptions J mass energy inc Xh Qh divergenceTest grad4 h C →
      SobolevInputs (F := F) J mass energy inc grad4 linf l4 μ b h C ((2*α-3/2)/4) χ →
      ‖(u₀:X)‖ ≤ E₀ →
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
        (∀ m ≤ N+2, ∀ i ≤ m,
          jointEnergy J w t γ U S i + prefixDissipation m J w t ν γ U S ≤
            M*τ^4*(min 1 (t m))^(4*α-3)) ∧
        (τ^2 ≤ Kτ*h →
          (∀ i ≤ N+2, ‖J.symm (U i)‖^2+(S i)^2 ≤ B) ∧
          (∀ i ≤ N+2, Real.sqrt (min 1 (t i))*(linf (U i))^2 ≤ B) ∧
          strongSum (N+2) t J U S ≤ B) ∧
        (∀ (u : ℝ → E) (h1 : Seminorm ℝ E),
          SpatialEvolutionData u (fun x => J (w x)) mass h1 h T Cx →
          ∀ i, 0 < i → i ≤ N+2 →
          ‖u (t i)-mass (U i)‖ ≤ Real.sqrt M*τ^2*(min 1 (t i))^(2*α-3/2)+
            Csp*h^2*(min 1 (t i))^(-(1/2:ℝ)) ∧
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
  obtain ⟨A,hA,τ₀,ht,method⟩ := temporal_on_graded_mesh (D := Dg)
    (P := Pg) (V₀ := V₀) (S₀ := S₀) hT ar hG hR hg hν hγ hK hL (show 0 ≤ 3*C^2 by positivity)
  let Y := (1+2*R)*A
  let F := Real.exp (γ*T)
  let Z := Real.sqrt (L+1)
  let W := ν*A+F*Z*(K*Y^2)+γ*Z+F*(K*Y^2)*A
  let M := 2*A+T*Y^2+W
  have wf : 0 ≤ W := by dsimp [W,F,Z]; positivity
  have tY : 0 ≤ T*Y^2 := by positivity
  have mA : A ≤ M := by dsimp [M]; linarith
  have hm : 0 ≤ M := hA.trans mA
  refine ⟨min 1 τ₀,lt_min zero_lt_one ht,M,hm,?_⟩
  intro Kτ Cx hr hx
  have cs0 := zero_le_one.trans cs1
  let Cinv := Cs*(1+ν+1/Real.sqrt ν)
  obtain ⟨B,hB,strong⟩ := bounded_ratio_stability T ν γ K L G Dg R Pg α A Cinv Kτ V₀
    hT hν hγ.le hK hL hG ar hR hA (by dsimp [Cinv]; positivity) hr
  obtain ⟨Csp,hsp,spatialComparison⟩ := spatial_evolution_error hT hx
  refine ⟨B,hB,Csp,hsp,?_⟩
  intro H V X E Q Ω Fv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ N t τ h χ J mass energy inc Xh Qh d grad4 linf l4 μ b u₀
    z₀ geometry hh small mixed spatial initial
  have lift := mixedStokesLiftData mixed hh hC
  have data := spatial.enlarge hh dC
  let g4 := fun v => grad4 (energy (J.symm v))
  have norms := spatial_norms_from_lift J mass energy inc (solenoidalSpace d) grad4 l4 linf h D hh d1 lift
    data.poincare data.fields.l4_nonneg data.embed4 data.interpolate4 data.continuousGN
  have space := controls J b l4 g4 linf data.fields.advective data.fields.divergencePairing norms
    data.fields.derive_pairings data.convection
  have quad : PredictorControl J (convectionForm J b) α (3*C^2) := by
    rcases spatial.regime with ⟨_,div⟩ | ⟨_,⟨embedding⟩⟩
    · left
      intro v z
      apply (exact_quadratic_energy J b spatial.fields div spatial.interpolate4 spatial.convection v z).trans
      unfold energyNorm
      have hq : C^2 ≤ 3*C^2 := by linarith [sq_nonneg C]
      gcongr
    · right
      exact mixed_product_from_fields J b spatial.fields c0
        (by linarith [ar.1]) (by linarith [ar.2]) embedding spatial.convection
  obtain ⟨w,y,η,ξ,hw₀,hw,hy,hη,cξ,ode⟩ := semidiscrete_existence J b z₀ ν hν.le (fun v => space.skew v v)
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
  obtain ⟨nodes,localE,diss⟩ := method N t τ J b w y η ξ U S geometry (small.trans (min_le_right _ _)) space quad hw hy hη cξ ode
    (hw₀ ▸ massSq) (hw₀ ▸ energySq) (hw₀ ▸ sol)
  obtain ⟨hist,weak⟩ := history_and_weak_time mesh J b hν.le hγ.le hA hR hK sol
    (add_le_add_right massSq 1) nodes space.energyDual
  refine ⟨w,y,η,ξ,U,S,⟨hw₀,hw,hy,hη,cξ,ode⟩,sol,unique,fun i hi => (nodes i hi).trans mA,
    hist.trans (by change T*Y^2 ≤ M; dsimp [M]; linarith),
    fun i hi => (weak i hi).trans (by change W ≤ M; dsimp [M]; linarith),?_,?_,?_,?_⟩
  · intro i hi
    exact (localE i hi).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right mA (by positivity))
      (Real.rpow_nonneg (le_min zero_le_one (by rw [← mesh.zero]; exact mesh.increasing.monotone (Nat.zero_le _))) _))
  · intro m hmN i hi
    have p : 0 ≤ 4*α-3 := by linarith [ar.1]
    have s0 : 0 ≤ min 1 (t i) :=
      le_min zero_le_one (by rw [← mesh.zero]; exact mesh.increasing.monotone (Nat.zero_le _))
    have step := Real.rpow_le_rpow s0 (min_le_min_left 1 (mesh.increasing.monotone hi)) p
    have big := mul_le_mul_of_nonneg_left step (mul_nonneg hA (pow_nonneg geometry.tau_pos.le 4))
    have m2 : 2*A ≤ M := by dsimp [M]; linarith
    have sm := s0.trans (min_le_min_left 1 (mesh.increasing.monotone hi))
    linarith only [(localE i (hi.trans hmN)).trans big,diss m hmN,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right m2 (show 0 ≤ τ^4 by positivity))
        (Real.rpow_nonneg sm (4*α-3))]
  · intro ratio
    have dCs : D ≤ Cs := le_max_left _ _
    have inv := inverse_control_from_estimates J linf h ν Cs hh hν cs0
      (fun v => (lift.inverse v).trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right dCs hh.le) (norm_nonneg _)))
      (fun v => (data.maximumInverse v).trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right dCs hh.le) (norm_nonneg _))) norms.agmon
    exact strong N τ h g S₀ t J b linf w y η ξ U S hh (small.trans (min_le_left _ _))
      ratio geometry space inv hw hy hη cξ ode (hw₀ ▸ massSq) (hw₀ ▸ energySq) (hw₀ ▸ sol) localE
  · intro u h1 evolution i hi index
    have spatialError := spatialComparison u (fun x => J (w x)) mass h1 h hh.le evolution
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
    have vel := total_velocity_error (U := mass (U i)) (τ := τ) (L := Real.sqrt M*σ^μt) spatialError dom hh.le hsp (fun v => apply_nonneg h1 v) (by
      simpa only [← mass.map_sub,mass.norm_map] using rate.1)
    exact ⟨vel.trans_eq (by ring),rate.2.trans_eq (by ring)⟩

/-- Specialization to the explicit grid with κ > 4. Both mixed and exact
divergence data give localized error and dissipation bounds. The fixed
ratio constant Kτ enters only the implication for stronger norms. The
continuous comparison uses the same Galerkin trajectory and requires
the projection, regularity and flow data in SpatialEvolutionData. -/
theorem main_on_explicit_mixed_mesh (T κ ν γ C E₀ : ℝ)
    (hT : 0 < T) (hκ : 4 < κ) (hν : 0 < ν) (hγ : 0 < γ) (hC : 1 ≤ C) (hE : 0 ≤ E₀) :
    ∃ τ₀ > 0, ∃ M ≥ 0, ∀ Kτ Cx : ℝ, 0 ≤ Kτ → 0 ≤ Cx →
    ∃ B ≥ 0, ∃ Csp ≥ 0, ∀ {H V X E Q Ω F : Type}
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
      0 < h → τ ≤ τ₀ →
      MixedStokesLiftAssumptions J mass energy inc Xh Qh divergenceTest grad4 h C →
      SobolevInputs (F := F) J mass energy inc grad4 linf l4 μ b h C ((2*gridExponent κ-3/2)/4) χ →
      ‖(u₀:X)‖ ≤ E₀ →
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
        (∀ m ≤ N+2, ∀ i ≤ m,
          jointEnergy J w t γ U S i + prefixDissipation m J w t ν γ U S ≤
            M*τ^4*(min 1 (t m))^(4*gridExponent κ-3)) ∧
        (τ^2 ≤ Kτ*h →
          (∀ i ≤ N+2, ‖J.symm (U i)‖^2+(S i)^2 ≤ B) ∧
          (∀ i ≤ N+2, Real.sqrt (min 1 (t i))*(linf (U i))^2 ≤ B) ∧
          strongSum (N+2) t J U S ≤ B) ∧
        (∀ (u : ℝ → E) (h1 : Seminorm ℝ E),
          SpatialEvolutionData u (fun x => J (w x)) mass h1 h T Cx →
          ∀ i, 0 < i → i ≤ N+2 →
          ‖u (t i)-mass (U i)‖ ≤ Real.sqrt M*τ^2*(min 1 (t i))^(2*gridExponent κ-3/2)+
            Csp*h^2*(min 1 (t i))^(-(1/2:ℝ)) ∧
          |Real.exp (-γ*t i)-S i| ≤ Real.sqrt M*τ^2*(min 1 (t i))^(2*gridExponent κ-3/2)) := by

  have kp : 0 < κ := by linarith
  obtain ⟨τ₀,ht,M,hm,est⟩ := main_on_graded_mixed_mesh T (gridExponent κ)
    (Real.exp 1*κ*(T^(1/κ)/T)) ((1+Real.exp 1)^2) (Real.exp 1/2) 2
    (((T/2)^(1/κ)/T)/2) (κ*(T^(1/κ)/T)) (T/(T/2)^(1/κ)) ν γ C E₀
    hT (grid_exponent_range hκ) (by positivity) (by positivity) (by positivity) hν hγ hC hE
  refine ⟨τ₀,ht,M,hm,?_⟩
  intro Kτ Cx hr hx
  obtain ⟨B,hB,Csp,hsp,applyGrid⟩ := est Kτ Cx hr hx
  exact ⟨B,hB,Csp,hsp,fun N h χ J mass energy inc Xh Qh d grad4 linf l4 μ b u₀ =>
    applyGrid N _ _ h χ J mass energy inc Xh Qh d grad4 linf l4 μ b u₀ (explicit_two_sided_mesh hT hκ N)⟩

end CNSAV
