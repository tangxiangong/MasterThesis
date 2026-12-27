import LRISAV.AppendixA
import LRISAV.FiniteElementLimit
import LRISAV.IntegratedFilter

/-! The variational finite element specialization of the square-domain LRIb obstruction. -/

namespace LRISAV.AppendixA
open Boundary Filter FiniteElement MeasureTheory Set
open scoped RealInnerProductSpace Topology

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1600000

variable {V X : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The energy embedding into the full square velocity space, via the
solenoidal mass subspace. -/
noncomputable def squarePhysicalEmbedding (J : V →L[ℝ] solenoidalSpace) :
    V →L[ℝ] SquareVelocityL2 :=
  solenoidalSpace.subtypeL.comp J

/-- The inverse-spectrum heat filter of the variational Dirichlet Stokes
operator. It takes the identity value at zero. -/
noncomputable def squareVariationalHeat {ι : Type*} (J : V →L[ℝ] solenoidalSpace)
    (b : HilbertBasis ι ℝ solenoidalSpace) (t : ℝ) : solenoidalSpace →L[ℝ] solenoidalSpace :=
  if 0 < t then realOperatorCfc b (inverseHeat t) (continuousInverse J)
  else ContinuousLinearMap.id ℝ solenoidalSpace

/-- The variational continuum heat family is operator-norm continuous
for positive times. -/
theorem square_variational_heat_continuousOn {ι : Type*} (J : V →L[ℝ] solenoidalSpace)
    (b : HilbertBasis ι ℝ solenoidalSpace) :
    ContinuousOn (squareVariationalHeat J b) (Ioi 0) :=
  real_inverse_heat_continuousOn b (continuousInverse J) J.isPositive_self_comp_adjoint _
    (fun _ ht => if_pos ht)

/-- Strong right continuity on the polynomial datum follows from the
integrated heat identity and the actual initial Stokes graph load. -/
theorem square_variational_heat_tendsto_initial {ι : Type*} (J : V →L[ℝ] solenoidalSpace)
    (b : HilbertBasis ι ℝ solenoidalSpace) {ν : ℝ} (A : SquareEnergyRealization J ν) :
    Tendsto (fun t => squareVariationalHeat J b t (J A.initial)) (𝓝[>] (0 : ℝ)) (𝓝 (J A.initial)) := by
  let K := continuousInverse J
  let g := initialSquareStokesLoad ν
  have hgraph : K g = J A.initial := congrArg J A.initial_stokes_adjoint
  have hbound (t : ℝ) (ht : 0 < t) :
      ‖squareVariationalHeat J b t (J A.initial) - J A.initial‖ ≤ t * ‖g‖ := by
    have hi := real_inverse_heat_primitive_norm b K J.isPositive_self_comp_adjoint
      (squareVariationalHeat J b) (fun s hs => if_pos hs)
      (by
        rw [squareVariationalHeat, if_neg (lt_irrefl _)]
        change 1 * K = K
        exact one_mul K) ht.le
    rw [← hgraph, norm_sub_rev]
    change ‖(K - squareVariationalHeat J b t * K) g‖ ≤ t * ‖g‖
    exact ((K - squareVariationalHeat J b t * K).le_opNorm g).trans
      (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (hpos.mono hbound)
  simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds :
    𝓝[>] (0 : ℝ) ≤ 𝓝 0)).mul (tendsto_const_nhds (x := ‖g‖))

/-- Lift the continuum filter into the convection space by applying the
inverse-Stokes graph filter and then the Stokes reconstruction. Inputs
in the full mass space are first projected to the solenoidal space. -/
noncomputable def squareVariationalLift {ι : Type*} (J : V →L[ℝ] solenoidalSpace)
    (b : HilbertBasis ι ℝ solenoidalSpace) (R : solenoidalSpace →L[ℝ] X)
    (t : ℝ) : SquareVelocityL2 →L[ℝ] X :=
  R.comp ((realOperatorCfc b (inverseHeatGraph t) (continuousInverse J)).comp
    solenoidalSpace.orthogonalProjection)

/-- The finite element mass subspace viewed in the full square velocity
space. -/
noncomputable def squareGalerkinMassSpace (J : V →L[ℝ] solenoidalSpace) (K : Submodule ℝ V) :
    Submodule ℝ SquareVelocityL2 := (massSpace J K).map solenoidalSpace.subtype

noncomputable instance squareGalerkinMassSpace_finiteDimensional
    (J : V →L[ℝ] solenoidalSpace) (K : Submodule ℝ V) [FiniteDimensional ℝ K] :
    FiniteDimensional ℝ (squareGalerkinMassSpace J K) :=
  inferInstanceAs (FiniteDimensional ℝ ((massSpace J K).map solenoidalSpace.subtype))

/-- The Galerkin exponential in the convection space, precomposed with
the physical solenoidal projection. -/
noncomputable def squareGalerkinLift (J : V →L[ℝ] solenoidalSpace) (K : Submodule ℝ V)
    [FiniteDimensional ℝ K] (hJ : Function.Injective J) (D : K →L[ℝ] X) (t : ℝ) :
    SquareVelocityL2 →L[ℝ] X :=
  (liftedAmbientGalerkinFlow J K hJ D t).comp solenoidalSpace.orthogonalProjection

section DiscreteStep

variable (J : V →L[ℝ] solenoidalSpace) (K : Submodule ℝ V) [FiniteDimensional ℝ K]
  (hJ : Function.Injective J)
  (F : massSpace J K →L[ℝ] massSpace J K →L[ℝ] massSpace J K)

private noncomputable def squareGalerkinStageEnergy (t : ℝ) : K :=
  let g := solenoidalSpace.orthogonalProjection
    ((squareGalerkinMassSpace J K).starProjection initialVelocityL2)
  K.orthogonalProjection (J.adjoint (ambientGalerkinGraph J K hJ t g))

/-- The actual first Galerkin LRIb-SAV step, with the mass-space assembled
force F and velocity returned in the conforming energy coordinates. -/
noncomputable def squareGalerkinFirstLribStep (T τ : ℝ) : K × ℝ :=
  let w := squareGalerkinStageEnergy J K hJ τ
  let m := massEquiv J K hJ w
  let f := (massEquiv J K hJ).symm (F m m)
  let α := τ / Real.exp (-τ / T)
  let S := scalar (squarePhysicalEmbedding J w) (squarePhysicalEmbedding J f) (τ / T) α 1
  (w - (α * S) • f, S)

/-- The explicit Galerkin step solves the ambient mass equations when the
shared convection map restricts to the assembled finite element force. -/
theorem square_galerkin_first_lrib_isStep (D : K →L[ℝ] X) (I : X →L[ℝ] V)
    (hD : ∀ z, I (D z) = (z : V)) (B : X →L[ℝ] X →L[ℝ] SquareVelocityL2)
    (hB : ∀ z : K,
      (squareGalerkinMassSpace J K).starProjection (B (D z) (D z)) =
      (((F (massEquiv J K hJ z) (massEquiv J K hJ z) : massSpace J K) :
        solenoidalSpace) : SquareVelocityL2)) {T τ : ℝ} (hd : 0 ≤ τ / T) :
    let a := squareGalerkinLift J K hJ D τ ((squareGalerkinMassSpace J K).starProjection initialVelocityL2)
    IsStep (squarePhysicalEmbedding J (I a)) ((squareGalerkinMassSpace J K).starProjection (B a a))
      (τ / T) (τ / Real.exp (-τ / T)) 1
      (squarePhysicalEmbedding J (squareGalerkinFirstLribStep J K hJ F T τ).1)
      (squareGalerkinFirstLribStep J K hJ F T τ).2 := by
  let w := squareGalerkinStageEnergy J K hJ τ
  let m := massEquiv J K hJ w
  let f := (massEquiv J K hJ).symm (F m m)
  let α := τ / Real.exp (-τ / T)
  have hw : squareGalerkinLift J K hJ D τ ((squareGalerkinMassSpace J K).starProjection initialVelocityL2)
      = D w := lifted_ambient_galerkin_flow_ritz J K hJ D τ _
  have hf : (squareGalerkinMassSpace J K).starProjection (B (D w) (D w)) =
      squarePhysicalEmbedding J f := by
    rw [hB]
    have hm : massEquiv J K hJ f = F m m := LinearEquiv.apply_symm_apply _ _
    exact congrArg (fun u : massSpace J K => ((u : solenoidalSpace) : SquareVelocityL2)) hm.symm
  dsimp only
  rw [hw, hD, hf]
  apply (step_iff_elimination _ _ _ hd).mpr
  change squarePhysicalEmbedding J (((w - (α * _) • f) : K) : V) =
    velocity (squarePhysicalEmbedding J w) (squarePhysicalEmbedding J f) α _ ∧ _
  exact ⟨by simp [velocity, squareGalerkinFirstLribStep, w, f, m, α], rfl⟩

end DiscreteStep

section Family

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E]
variable (J : V →L[ℝ] solenoidalSpace) (hJ : Function.Injective J)
    (K : ℕ → Submodule ℝ V) [∀ i, FiniteDimensional ℝ (K i)]
    {μ : Measure E} (inc : solenoidalSpace →ₗᵢ[ℝ] Lp E 2 μ)
    {mesh : ℕ → ℝ} {C : ℝ} (M : ∀ i, DirichletFEMesh μ J (K i) hJ inc (mesh i) C)
    (S : SharedConvectionSpace (X := X) J hJ K inc M)
    (B : X →L[ℝ] X →L[ℝ] SquareVelocityL2)

local notation "physical" => ContinuousLinearMap.comp (squarePhysicalEmbedding J)
  (SharedConvectionSpace.energyInclusion S)
local notation "meshMass" => (fun i => squareGalerkinMassSpace J (K i))

/-- The actual conforming finite element LRIb first step converges in L² to
the variational square-domain first step at every sufficiently small fixed
time step. Its gradient error diverges at each such step, and a diagonal
sequence with an accumulated-gradient obstruction exists. Strong filter and
projection convergence follow from the Ritz approximation on the mesh. The
square-domain realization supplies the H² approximants and the gradients
of the kinetic-energy tests for the continuous Stokes reconstructions. -/
theorem square_variational_lrib_obstruction {ι : Type*}
    (b : HilbertBasis ι ℝ solenoidalSpace) {ν T : ℝ} (hT : 0 < T)
    (A : SquareEnergyRealization J ν)
    (hDense : DenseRange J) (hC : 0 ≤ C) (hmesh : Tendsto mesh atTop (𝓝 0))
    (hRestriction : ∀ i (z : K i),
      let m := massEquiv J (K i) hJ z
      (meshMass i).starProjection (B (S.discrete i z) (S.discrete i z)) =
        ((((M i).convection m m : massSpace J (K i)) : solenoidalSpace) : SquareVelocityL2))
    (hRegular : ∀ g : solenoidalSpace,
      let x := S.reconstruct g
      let u := physical x
      ∃ (a : H2ComponentApprox (fun p => u 0 p)) (c : H2ComponentApprox (fun p => u 1 p))
        (kinetic : SquareVelocityL2),
        IsAdvectiveLoad u (B x x) a c ∧ IsKineticGradient u kinetic a c)
    (reference : ℝ → V) :
    let Ec := squareVariationalLift J b S.reconstruct
    let v := fun τ i => ((squareGalerkinFirstLribStep J (K i) hJ (M i).convection T τ).1 : V)
    let w := fun τ => physical (Ec τ initialVelocityL2)
    let raw := fun τ => B (Ec τ initialVelocityL2) (Ec τ initialVelocityL2)
    ∃ ε > 0,
      (∀ τ ∈ Ioo (0 : ℝ) ε,
        Tendsto (fun i => squarePhysicalEmbedding J (v τ i)) atTop
          (𝓝 (firstSquareLribNode T τ (w τ) (raw τ))) ∧
        Tendsto (fun i => ‖v τ i - reference τ‖) atTop atTop) ∧
      ∃ N j : ℕ → ℕ,
        Tendsto N atTop atTop ∧ Tendsto (fun k => T / (N k : ℝ)) atTop (𝓝 0) ∧
        Tendsto (fun k => mesh (j k)) atTop (𝓝 0) ∧
        ∀ k, let τ := T / (N k : ℝ); τ ∈ Ioo (0 : ℝ) ε ∧
          1 ≤ Real.sqrt τ * ‖v τ (j k) - reference τ‖ := by
  let Ec := squareVariationalLift J b S.reconstruct
  let Eh (τ : ℝ) (i : ℕ) := squareGalerkinLift J (K i) hJ (S.discrete i) τ
  let coord := fun τ i => squareGalerkinFirstLribStep J (K i) hJ (M i).convection T τ
  let v (τ : ℝ) (i : ℕ) : V := (coord τ i).1
  let scalars (τ : ℝ) (i : ℕ) : ℝ := (coord τ i).2
  have hP : StrongOperatorLimit atTop (fun i => (meshMass i).starProjection) lerayProjection :=
    finite_element_projectors_ambient_tendsto solenoidalSpace (fun i => massSpace J (K i))
      (finite_element_mass_projectors_tendsto J hJ hDense K inc M hmesh)
  have hFilter (τ : ℝ) (ht : 0 < τ) :=
    finite_element_lifted_filters_tendsto J hJ K inc M S b hC hmesh ht
  have hE (τ : ℝ) (ht : 0 < τ) : StrongOperatorLimit atTop (Eh τ) (Ec τ) := by
    exact finite_element_filters_ambient_tendsto solenoidalSpace (hFilter τ ht).1
  have hInit : solenoidalSpace.orthogonalProjection initialVelocityL2 = J A.initial := by
    apply Subtype.ext
    rw [A.initial_mass]
    exact solenoidalSpace.starProjection_eq_self_iff.mpr initialVelocityL2_solenoidal
  have hmass (τ : ℝ) (ht : 0 < τ) :
      physical (Ec τ initialVelocityL2) = (squareVariationalHeat J b τ (J A.initial) : SquareVelocityL2) := by
    change ((J.comp S.energyInclusion)
      ((S.reconstruct.comp (realOperatorCfc b (inverseHeatGraph τ) (continuousInverse J)))
        (solenoidalSpace.orthogonalProjection initialVelocityL2)) : SquareVelocityL2) = _
    rw [hInit, ← ContinuousLinearMap.comp_apply, (hFilter τ ht).2, squareVariationalHeat, if_pos ht]
  have hcontinuity : Tendsto (fun τ => physical (Ec τ initialVelocityL2))
      (𝓝[>] (0 : ℝ)) (𝓝 initialVelocityL2) := by
    have hpos : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < τ := self_mem_nhdsWithin
    have hlimit := (solenoidalSpace.subtypeL.continuous.tendsto (J A.initial)).comp
      (square_variational_heat_tendsto_initial J b A)
    rw [show solenoidalSpace.subtypeL (J A.initial) = initialVelocityL2 from A.initial_mass] at hlimit
    exact hlimit.congr' (hpos.mono fun τ ht => (hmass τ ht).symm)
  have hstage (τ : ℝ) : physical (Ec τ initialVelocityL2) ∈
        LinearMap.range (squarePhysicalEmbedding J).toLinearMap ∧
      physical (Ec τ initialVelocityL2) ∈ solenoidalSpace :=
    ⟨⟨S.energyInclusion (Ec τ initialVelocityL2), rfl⟩, (J (S.energyInclusion _)).property⟩
  have hReal (τ : ℝ) :
      let u := physical (Ec τ initialVelocityL2)
      let f := B (Ec τ initialVelocityL2) (Ec τ initialVelocityL2)
      ∃ (a : H2ComponentApprox (fun p => u 0 p)) (c : H2ComponentApprox (fun p => u 1 p))
        (kinetic : SquareVelocityL2), IsAdvectiveLoad u f a c ∧ IsKineticGradient u kinetic a c :=
    hRegular (realOperatorCfc b (inverseHeatGraph τ) (continuousInverse J)
      (solenoidalSpace.orthogonalProjection initialVelocityL2))
  have hregular (τ : ℝ) :
      ∃ (a : H2ComponentApprox (fun p => physical (Ec τ initialVelocityL2) 0 p))
        (c : H2ComponentApprox (fun p => physical (Ec τ initialVelocityL2) 1 p)),
        IsAdvectiveLoad (physical (Ec τ initialVelocityL2))
          (B (Ec τ initialVelocityL2) (Ec τ initialVelocityL2)) a c := by
    obtain ⟨a, c, _, ha, _⟩ := hReal τ
    exact ⟨a, c, ha⟩
  have hskew (τ : ℝ) :
      ⟪B (Ec τ initialVelocityL2) (Ec τ initialVelocityL2), physical (Ec τ initialVelocityL2)⟫ = 0 := by
    obtain ⟨a, c, g, ha, hg⟩ := hReal τ
    exact raw_convection_skew_of_kinetic_gradient _ _ g (hstage τ).2 a c ha hg
  have hstep (τ : ℝ) (ht : 0 < τ) (i : ℕ) :
      let w := Eh τ i ((meshMass i).starProjection initialVelocityL2)
      IsStep (physical w) ((meshMass i).starProjection (B w w)) (τ / T) (τ / Real.exp (-τ / T)) 1
        (squarePhysicalEmbedding J (v τ i)) (scalars τ i) :=
    square_galerkin_first_lrib_isStep J (K i) hJ (M i).convection (S.discrete i) S.energyInclusion
      (S.discrete_spec i) B (hRestriction i) (div_nonneg ht.le hT.le)
  exact square_lrib_galerkin_obstruction physical B Ec (squarePhysicalEmbedding J) A.noSlip
    hT Eh meshMass hP hE hcontinuity (fun τ _ => hstage τ) (fun τ _ => hregular τ)
    (fun τ _ => hskew τ) reference v scalars hstep mesh hmesh

end Family

end LRISAV.AppendixA
