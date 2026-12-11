import LRISAV.FiniteElementLimit
import LRISAV.PaperTheorem
import LRISAV.DirichletSpace

/-!
# Continuous-space LRI-SAV nodal convergence

The discrete scalar solves and velocity updates commute with the
physical mass and Sobolev realizations. Strong convergence of the
filters and mass projectors then transfers the mesh-independent
finite element time rate to the continuous-space schemes.
-/

namespace LRISAV.FiniteElement

open Filter MeasureTheory Set
open scoped RealInnerProductSpace Topology

section NumericalTransport

variable {Q H X : Type*}
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

private noncomputable def coefficientStep (E : Q →L[ℝ] Q) (B : Q →L[ℝ] Q →L[ℝ] Q)
    (j : Variant) (δ α : ℝ) (z : Q × ℝ) : Q × ℝ :=
  let w := E z.1
  let f := force E (fun a b => B a b) z.1 j
  let S := scalar w f δ α z.2
  (velocity w f α S, S)

private theorem coefficient_trajectory (E : Q →L[ℝ] Q) (B : Q →L[ℝ] Q →L[ℝ] Q)
    (j : Variant) (u₀ : Q) {δ τ : ℝ} (hδ : 0 ≤ δ) (N : ℕ) :
    let z := savTrajectory (fun k => coefficientStep E B j δ (τ / sExact δ (k + 1))) u₀
    IsTrajectory E.toLinearMap (convectionLinear B) j (fun n => (z n).1) (fun n => (z n).2) N τ δ := by
  intro z n hn
  apply (step_iff_elimination _ _ _ hδ).2
  exact ⟨rfl, rfl⟩

private theorem scalar_isometry (I : Q →ₗᵢ[ℝ] H) (w f : Q) (δ α S : ℝ) :
    scalar (I w) (I f) δ α S = scalar w f δ α S := by
  rw [scalar, scalar, denominator, denominator, I.inner_map_map, I.norm_map]

private theorem lifted_lria_step_agrees (I : Q →ₗᵢ[ℝ] H) (D : Q →L[ℝ] X)
    (J : X →L[ℝ] H) (F : H →L[ℝ] X) (P : H →L[ℝ] H)
    (E : Q →L[ℝ] Q) (Bh : Q →L[ℝ] Q →L[ℝ] Q) (B : X →L[ℝ] X →L[ℝ] H)
    (hMass : ∀ w, J (D w) = I w)
    (hStage : ∀ w, F (I w) = D (E w))
    (hLoad : ∀ a b, F (P (B (D a) (D b))) = D (E (Bh a b)))
    (δ α : ℝ) (z : Q × ℝ) :
    liftedLriaStep J F B P δ α (D z.1, z.2) =
      (D (coefficientStep E Bh .a δ α z).1, (coefficientStep E Bh .a δ α z).2) := by
  simp [liftedLriaStep, coefficientStep, force, velocity, hMass, hStage, hLoad,
    scalar_isometry I, map_sub, map_smul]

private theorem lifted_lrib_step_agrees (I : Q →ₗᵢ[ℝ] H) (D : Q →L[ℝ] X)
    (J : X →L[ℝ] H) (F : H →L[ℝ] X) (P : H →L[ℝ] H)
    (E : Q →L[ℝ] Q) (Bh : Q →L[ℝ] Q →L[ℝ] Q) (B : X →L[ℝ] X →L[ℝ] H)
    (hMass : ∀ w, J (D w) = I w)
    (hStage : ∀ w, F (I w) = D (E w))
    (hLoad : ∀ a b, P (B (D a) (D b)) = I (Bh a b))
    (δ α : ℝ) (z : Q × ℝ) :
    liftedLribStep J F B P δ α (I z.1, z.2) =
      (I (coefficientStep E Bh .b δ α z).1, (coefficientStep E Bh .b δ α z).2) := by
  simp [liftedLribStep, coefficientStep, force, velocity, hMass, hStage, hLoad,
    scalar_isometry I, map_sub, map_smul]

private theorem savTrajectory_transport {Y Z : Type*} (f : Y → Z)
    (stepY : ℕ → Y × ℝ → Y × ℝ) (stepZ : ℕ → Z × ℝ → Z × ℝ)
    (hStep : ∀ n (z : Y × ℝ), stepZ n (f z.1, z.2) =
      (f (stepY n z).1, (stepY n z).2)) (u : Y) (n : ℕ) :
    savTrajectory stepZ (f u) n =
      (f (savTrajectory stepY u n).1, (savTrajectory stepY u n).2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [savTrajectory, savTrajectory, ih, hStep]

end NumericalTransport

section Stability

variable {V H X ι : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The spatially continuous Stokes step is contractive for positive time.
Its output is the inclusion of an energy-space velocity, by the
functional calculus of the inverse Stokes operator. -/
theorem continuous_stokes_step (b : HilbertBasis ι ℝ H) (J : V →L[ℝ] H)
    {τ : ℝ} (hτ : 0 < τ) (v : H) :
    ‖continuousStokesFlow b J τ v‖ ≤ ‖v‖ ∧
      continuousStokesFlow b J τ v ∈ LinearMap.range J.toLinearMap := by
  let A := continuousInverse J
  have hA : A.IsPositive := J.isPositive_self_comp_adjoint
  have hE : continuousStokesFlow b J τ = realOperatorCfc b (inverseHeat τ) A := by
    simp [continuousStokesFlow, hτ, A]
  refine ⟨?_, ?_⟩
  · refine (ContinuousLinearMap.le_opNorm _ v).trans ?_
    rw [hE]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (real_inverse_stokes_filter_contraction b hτ hA) (norm_nonneg v)
  · refine ⟨J.adjoint (realOperatorCfc b (inverseHeatGraph τ) A v), ?_⟩
    change (A * realOperatorCfc b (inverseHeatGraph τ) A) v = continuousStokesFlow b J τ v
    rw [real_inverse_stokes_filter_reconstruction b hτ hA, hE]

/-- The two lifted continuous-space SAV trajectories obey the
unconditional energy bound. Convection is evaluated in the space `X`
of reconstructed velocities. LRIa has homogeneous trace at the raw
nodes, and LRIb has homogeneous trace at the filtered stages. -/
theorem continuous_dirichlet_sav_stability {Ω : Set Plane} {ν : ℝ} {J : V →L[ℝ] H}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {i : H →ₗᵢ[ℝ] VelocityL2 Ω} (D : DirichletEnergySpace Ω ν J i)
    (b : HilbertBasis ι ℝ H) (lift : X →L[ℝ] V) (reconstruct : H →L[ℝ] X)
    (hR : ∀ z, lift (reconstruct z) = J.adjoint z) (B : X →L[ℝ] X →L[ℝ] H)
    (u₀ : X) {T τ : ℝ} (hT : 0 < T) (hτ : 0 < τ) :
    let Jx := J.comp lift
    let F := reconstruct.comp (realOperatorCfc b (inverseHeatGraph τ) (continuousInverse J))
    let δ := τ * T⁻¹
    let α := fun k : ℕ => τ / sExact δ (k + 1)
    let za := savTrajectory (fun k => liftedLriaStep Jx F B (ContinuousLinearMap.id ℝ H) δ (α k)) u₀
    let zb := savTrajectory (fun k => liftedLribStep Jx F B (ContinuousLinearMap.id ℝ H) δ (α k))
      (Jx u₀)
    ∀ n,
      energy (Jx (za n).1) (za n).2 ≤ ‖Jx u₀‖ ^ 2 + 1 ∧
      energy (zb n).1 (zb n).2 ≤ ‖Jx u₀‖ ^ 2 + 1 ∧
      (∃ da, HasHomogeneousDirichletTrace Ω (i (Jx (za n).1)) da) ∧
      (∃ db, HasHomogeneousDirichletTrace Ω (i (continuousStokesFlow b J τ (zb n).1)) db) := by
  dsimp only
  let Jx := J.comp lift
  let G := realOperatorCfc b (inverseHeatGraph τ) (continuousInverse J)
  let F := reconstruct.comp G
  let δ := τ * T⁻¹
  let α := fun k : ℕ => τ / sExact δ (k + 1)
  let za := savTrajectory (fun k => liftedLriaStep Jx F B (ContinuousLinearMap.id ℝ H) δ (α k)) u₀
  let zb := savTrajectory (fun k => liftedLribStep Jx F B (ContinuousLinearMap.id ℝ H) δ (α k))
    (Jx u₀)
  have hδ : 0 ≤ δ := mul_nonneg hτ.le (inv_nonneg.mpr hT.le)
  have hF (w : H) : Jx (F w) = continuousStokesFlow b J τ w := by
    change J (lift (reconstruct (G w))) = _
    rw [hR]
    change (continuousInverse J * G) w = _
    rw [show continuousInverse J * G = realOperatorCfc b (inverseHeat τ) (continuousInverse J)
      from real_inverse_stokes_filter_reconstruction b hτ J.isPositive_self_comp_adjoint]
    simp [continuousStokesFlow, hτ]
  have hcontr (w : H) : ‖Jx (F w)‖ ≤ ‖w‖ := by
    rw [hF]
    exact (continuous_stokes_step b J hτ w).1
  have henergy (n : ℕ) :
      energy (Jx (za n).1) (za n).2 ≤ ‖Jx u₀‖ ^ 2 + 1 ∧
        energy (zb n).1 (zb n).2 ≤ ‖Jx u₀‖ ^ 2 + 1 := by
    induction n with
    | zero => simp [za, zb, savTrajectory, energy]
    | succ k ih =>
      have ha := liftedLriaStep_isStep Jx F B (ContinuousLinearMap.id ℝ H)
        (α := α k) hδ (za k)
      have hb := liftedLribStep_isStep Jx F B (ContinuousLinearMap.id ℝ H)
        (α := α k) hδ (zb k)
      exact ⟨(energy_nonincreasing _ _ _ _ hδ (hcontr _) ha).trans ih.1,
        (energy_nonincreasing _ _ _ _ hδ (hcontr _) hb).trans ih.2⟩
  intro n
  refine ⟨(henergy n).1, (henergy n).2, ⟨_, D.zero_trace (lift (za n).1)⟩, ?_⟩
  change ∃ db, HasHomogeneousDirichletTrace Ω (i (continuousStokesFlow b J τ (zb n).1)) db
  rw [← hF]
  exact ⟨_, D.zero_trace (lift (F (zb n).1))⟩

end Stability

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- The continuous-space convergence theorem for both SAV variants.
A conforming finite element family with a common convection realization
supplies the approximating trajectories. The Galerkin nodal bounds,
projection limit and filtered stage limit all follow from the earlier
finite element theorems. The result bounds LRIa in its physical mass
image and LRIb at the raw, unfiltered mass-space nodes. -/
theorem continuous_dirichlet_sav_error {T C L₀ Mref : ℝ}
    (hT : 0 < T) (hC : 1 ≤ C) (hL₀ : 0 ≤ L₀) (hMref : 0 ≤ Mref) :
    ∃ Ctime ≥ 0, ∀ {V H E X I ι : Type}
      [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
      [NormedAddCommGroup X] [NormedSpace ℝ X]
      {μ : Measure E} {J : V →L[ℝ] H} {hJ : Function.Injective J}
      (_hDense : DenseRange J) (K : I → Submodule ℝ V) [∀ i, FiniteDimensional ℝ (K i)]
      {inc : H →ₗᵢ[ℝ] Lp E 2 μ} {h : I → ℝ} {l : Filter I} [l.NeBot]
      (mesh : ∀ i, DirichletFEMesh μ J (K i) hJ inc (h i) C)
      (shared : SharedConvectionSpace (X := X) J hJ K inc mesh)
      (B : X →L[ℝ] X →L[ℝ] H) {b : HilbertBasis ι ℝ H} {f₀ : H}
      (exactSol : DirichletExactSpaceData b J f₀ T C Mref),
      (∀ i, DirichletSpaceCompatibility (mesh i) exactSol.form) →
      (∀ a v z, ⟪B a v, J z⟫ = exactSol.form (shared.energyInclusion a) (shared.energyInclusion v) z) →
      ‖f₀‖ ≤ L₀ → ‖continuousInverse J f₀‖ ≤ L₀ → Tendsto h l (𝓝 0) →
      ∀ (N : ℕ) (τ : ℝ), 0 < τ → (N : ℝ) * τ ≤ T →
        let Jx := J.comp shared.energyInclusion
        let F := shared.reconstruct.comp
          (realOperatorCfc b (inverseHeatGraph τ) (continuousInverse J))
        let δ := τ * T⁻¹
        let α := fun n => τ / sExact δ (n + 1)
        let za := savTrajectory
          (fun k => liftedLriaStep Jx F B (ContinuousLinearMap.id ℝ H) δ (α k)) (shared.reconstruct f₀)
        let zb := savTrajectory
          (fun k => liftedLribStep Jx F B (ContinuousLinearMap.id ℝ H) δ (α k)) (continuousInverse J f₀)
        Jx.comp F = continuousStokesFlow b J τ ∧
        ∀ n ≤ N, let t := (n : ℝ) * τ
          (‖Jx (za n).1 - J (exactSol.velocity t)‖ + |(za n).2 - Real.exp (-t / T)| ≤ Ctime * τ) ∧
          (‖(zb n).1 - J (exactSol.velocity t)‖ + |(zb n).2 - Real.exp (-t / T)| ≤ Ctime * τ) := by
  obtain ⟨Cv, hCv, Cs, hCs, herror⟩ := dirichlet_sav_error hT hC hL₀ hMref
  refine ⟨Cv + Cs, add_nonneg hCv hCs, ?_⟩
  intro V H E X I ι _ _ _ _ _ _ _ _ _ _ _ _ μ J hJ hDense K _ inc h l _
    mesh shared B b f₀ exactSol compat hForm hf₀ hm₀ hmesh N τ hτ hgrid
  dsimp only
  let Jx := J.comp shared.energyInclusion
  let F := shared.reconstruct.comp (realOperatorCfc b (inverseHeatGraph τ) (continuousInverse J))
  let Fh := fun k => liftedAmbientGalerkinFlow J (K k) hJ (shared.discrete k) τ
  let Ph := fun k => (massSpace J (K k)).starProjection
  let Dh := fun k => (shared.discrete k).comp (energyCoordinate J (K k) hJ)
  let Eh := fun k => massStokesFlow J (K k) hJ τ
  let δ := τ * T⁻¹
  let α := fun n => τ / sExact δ (n + 1)
  let t := fun n : ℕ => (n : ℝ) * τ
  let u := fun n => J (exactSol.velocity (t n))
  let s := fun n => Real.exp (-(t n) / T)
  let r := fun k => Cv * (h k) ^ 2
  let v₀ := fun k => (massSpace J (K k)).orthogonalProjection (continuousInverse J f₀)
  let z := fun j k =>
    savTrajectory (fun n => coefficientStep (Eh k) (mesh k).convection j δ (α n)) (v₀ k)
  have hδ : 0 ≤ δ := mul_nonneg hτ.le (inv_nonneg.mpr hT.le)
  have hC₀ : 0 ≤ C := (by norm_num : (0 : ℝ) ≤ 1).trans hC
  obtain ⟨hF, hFmass⟩ := finite_element_lifted_filters_tendsto J hJ K inc mesh shared b hC₀ hmesh hτ
  have hP := finite_element_mass_projectors_tendsto J hJ hDense K inc mesh hmesh
  have hinitLift : Tendsto (fun k => Dh k (v₀ k)) l (𝓝 (shared.reconstruct f₀)) :=
    finite_element_lifted_initial_tendsto J hJ K inc mesh shared hmesh f₀
  have hinitMass : Tendsto (fun k => (v₀ k : H)) l (𝓝 (continuousInverse J f₀)) :=
    hP.strong (continuousInverse J f₀)
  have hr : Tendsto r l (𝓝 0) := by
    simpa [r] using (tendsto_const_nhds (x := Cv)).mul (hmesh.pow 2)
  have hDecode (k : I) (v : massSpace J (K k)) :
      shared.energyInclusion (Dh k v) = (energyCoordinate J (K k) hJ v : V) :=
    shared.discrete_spec k (energyCoordinate J (K k) hJ v)
  have hMass (k : I) (v : massSpace J (K k)) : Jx (Dh k v) = (v : H) := by
    change J (shared.energyInclusion (Dh k v)) = _
    rw [hDecode, energyCoordinate_coe]
  have hFEFlow (k : I) (g : H) :
      Fh k g = Dh k (Eh k ((massSpace J (K k)).orthogonalProjection g)) := rfl
  have hStage (k : I) (v : massSpace J (K k)) : Fh k (v : H) = Dh k (Eh k v) := by
    rw [hFEFlow, Submodule.orthogonalProjection_mem_subspace_eq_self]
  have hLoad (k : I) (a v : massSpace J (K k)) :
      (massSpace J (K k)).orthogonalProjection (B (Dh k a) (Dh k v)) = (mesh k).convection a v := by
    apply ext_inner_right ℝ
    intro w
    calc
      _ = ⟪B (Dh k a) (Dh k v), (w : H)⟫ :=
        Submodule.inner_orthogonalProjection_eq_of_mem_right w _
      _ = ⟪B (Dh k a) (Dh k v), J (energyCoordinate J (K k) hJ w)⟫ := by rw [energyCoordinate_coe]
      _ = exactSol.form (energyCoordinate J (K k) hJ a) (energyCoordinate J (K k) hJ v)
          (energyCoordinate J (K k) hJ w) := by
        rw [hForm, hDecode, hDecode]
      _ = _ := ((compat k).form_eq a v w).trans ((mesh k).convection_test a v w).symm
  have hLoadMass (k : I) (a v : massSpace J (K k)) :
      Ph k (B (Dh k a) (Dh k v)) = ((mesh k).convection a v : H) := congrArg Subtype.val (hLoad k a v)
  have hLoadLift (k : I) (a v : massSpace J (K k)) :
      Fh k (Ph k (B (Dh k a) (Dh k v))) = Dh k (Eh k ((mesh k).convection a v)) := by
    rw [hLoadMass, hStage]
  let zaMesh := fun k =>
    savTrajectory (fun p => liftedLriaStep Jx (Fh k) B (Ph k) δ (α p)) (Dh k (v₀ k))
  let zbMesh := fun k =>
    savTrajectory (fun p => liftedLribStep Jx (Fh k) B (Ph k) δ (α p)) (v₀ k : H)
  have hLiftA (k : I) (n : ℕ) : zaMesh k n = (Dh k (z .a k n).1, (z .a k n).2) :=
    savTrajectory_transport (Dh k) _ _
      (fun p w => lifted_lria_step_agrees (massSpace J (K k)).subtypeₗᵢ (Dh k) Jx
        (Fh k) (Ph k) (Eh k) (mesh k).convection B (hMass k) (hStage k) (hLoadLift k) δ (α p) w)
      (v₀ k) n
  have hLiftB (k : I) (n : ℕ) : zbMesh k n = (((z .b k n).1 : H), (z .b k n).2) :=
    savTrajectory_transport (massSpace J (K k)).subtypeₗᵢ _ _
      (fun p w => lifted_lrib_step_agrees (massSpace J (K k)).subtypeₗᵢ (Dh k) Jx
        (Fh k) (Ph k) (Eh k) (mesh k).convection B (hMass k) (hStage k) (hLoadMass k) δ (α p) w)
      (v₀ k) n
  have hDiscrete (j : Variant) (k : I) (n : ℕ) (hn : n ≤ N) :
      ‖((z j k n).1 : H) - u n‖ + |(z j k n).2 - s n| ≤ (Cv + Cs) * τ + r k := by
    have he := herror (mesh k) exactSol (compat k) hf₀ hm₀ j (fun n => (z j k n).1)
      (fun n => (z j k n).2) N τ hτ hgrid rfl rfl
      (coefficient_trajectory (Eh k) (mesh k).convection j (v₀ k) hδ N) n hn
    calc
      _ ≤ Cv * (τ + (h k) ^ 2) + Cs * τ := add_le_add he.1 he.2.1
      _ = _ := by dsimp only [r]; ring
  have ha :=
    continuous_lria_nodal_rate (τ := τ) (C := Cv + Cs) Jx B hF hP hinitLift hδ α u s r N hr
      (fun n hn => Eventually.of_forall fun k => by
        change ‖Jx (zaMesh k n).1 - u n‖ + |(zaMesh k n).2 - s n| ≤ _
        rw [hLiftA k n]
        change ‖Jx (Dh k (z .a k n).1) - u n‖ + |(z .a k n).2 - s n| ≤ _
        rw [hMass]
        exact hDiscrete .a k n hn)
  have hb :=
    continuous_lrib_nodal_rate (τ := τ) (C := Cv + Cs) Jx B hF hP hinitMass hδ α u s r N hr
      (fun n hn => Eventually.of_forall fun k => by
        change ‖(zbMesh k n).1 - u n‖ + |(zbMesh k n).2 - s n| ≤ _
        rw [hLiftB k n]
        exact hDiscrete .b k n hn)
  refine ⟨?_, fun n hn => ⟨ha n hn, hb n hn⟩⟩
  exact hFmass.trans (if_pos hτ).symm

end LRISAV.FiniteElement
