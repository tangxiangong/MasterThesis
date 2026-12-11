import LRISAV.FiniteElementSpaceError
import Mathlib.Order.Filter.AtTopBot.Finset

/-! Finite spectral Galerkin spaces for the variational Stokes operator. -/

namespace LRISAV.FiniteElement

open Filter Set
open scoped RealInnerProductSpace

variable {V H ι : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private def spectralTrial (J : V →L[ℝ] H) (b : HilbertBasis ι ℝ H)
    (s : Finset ι) : Submodule ℝ V :=
  Submodule.span ℝ (Set.range fun i : s => J.adjoint (b i))

private instance spectralTrial_finite (J : V →L[ℝ] H) (b : HilbertBasis ι ℝ H)
    (s : Finset ι) : FiniteDimensional ℝ (spectralTrial J b s) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

private theorem eigenvector_mem_spectral_mass {J : V →L[ℝ] H} {b : HilbertBasis ι ℝ H}
    {s : Finset ι} {i : ι} (hi : i ∈ s) {eig : ℝ} (hEig : eig ≠ 0)
    (hmode : continuousInverse J (b i) = eig • b i) :
    b i ∈ massSpace J (spectralTrial J b s) := by
  let v : spectralTrial J b s := ⟨J.adjoint (b i), Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩⟩
  refine ⟨eig⁻¹ • v, ?_⟩
  change J (eig⁻¹ • J.adjoint (b i)) = b i
  rw [map_smul, ← show continuousInverse J (b i) = J (J.adjoint (b i)) from rfl,
    hmode, smul_smul, inv_mul_cancel₀ hEig, one_smul]

private theorem spectral_trial_reconstruction (J : V →L[ℝ] H) (hJ : Function.Injective J)
    (b : HilbertBasis ι ℝ H) (eig : ι → ℝ) (hEig : ∀ i, eig i ≠ 0)
    (hmode : ∀ i, continuousInverse J (b i) = eig i • b i)
    (s : Finset ι) (v : spectralTrial J b s) :
    J.adjoint (discreteStokes J (spectralTrial J b s) hJ v : H) = (v : V) := by
  let K := spectralTrial J b s
  let R : K →ₗ[ℝ] V :=
    J.adjoint.toLinearMap.comp ((massSpace J K).subtype.comp (discreteStokes J K hJ))
  obtain ⟨v, hv⟩ := v
  change R ⟨v, hv⟩ = v
  refine Submodule.span_induction (p := fun x hx => R ⟨x, hx⟩ = x) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨i, rfl⟩
    have hi : b (i : ι) ∈ massSpace J K :=
      eigenvector_mem_spectral_mass i.property (hEig i) (hmode i)
    let w : K := ⟨J.adjoint (b i), Submodule.subset_span ⟨i, rfl⟩⟩
    have hRitz := K.orthogonalProjection_mem_subspace_eq_self w
    change J.adjoint (discreteStokes J K hJ w : H) = J.adjoint (b i)
    rw [← hRitz, stokes_ritz_identity]
    exact congrArg J.adjoint ((massSpace J K).starProjection_eq_self_iff.mpr hi)
  · exact map_zero R
  · intro x y hx hy hRx hRy
    change R ((⟨x, hx⟩ : K) + ⟨y, hy⟩) = x + y
    rw [map_add, hRx, hRy]
  · intro a x hx hRx
    change R (a • (⟨x, hx⟩ : K)) = a • x
    rw [map_smul, hRx]

/-- The weak convection form and its continuous Sobolev estimates.
`load f g` is the projected convection of the two Stokes reconstructions
`J† f` and `J† g`. The bounds refer to the continuous operators and no
time trajectory, spectral truncation, or finite element mesh. -/
structure StokesConvection (J : V →L[ℝ] H) (C : ℝ) where
  /-- The weak trilinear convection form on the energy space. -/
  form : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ
  /-- An extension of the essential-supremum seminorm from Stokes
  reconstructions to the ambient energy space. -/
  supNorm : Seminorm ℝ V
  /-- The velocity L⁴ seminorm. -/
  velocity4 : Seminorm ℝ V
  /-- Projected convection of two Stokes reconstructions. -/
  load : H →ₗ[ℝ] H →ₗ[ℝ] H
  /-- The load represents the weak form on Stokes reconstructions. -/
  load_test : ∀ f g z, ⟪load f g, J z⟫ = form (J.adjoint f) (J.adjoint g) z
  /-- The divergence constraint gives skew symmetry. -/
  skew : ∀ a v z, form a v z = -form a z v
  /-- Hölder with the first velocity measured in the supremum norm. -/
  holder_first : ∀ f v z, |form (J.adjoint f) v z| ≤ C * supNorm (J.adjoint f) * ‖v‖ * ‖J z‖
  /-- Hölder with the test velocity measured in the supremum norm. -/
  holder_last : ∀ a v f, |form a v (J.adjoint f)| ≤ C * ‖J a‖ * ‖v‖ * supNorm (J.adjoint f)
  /-- Hölder using L⁴ for both the advecting and test velocities. -/
  holder4 : ∀ a v z, |form a v z| ≤ C * velocity4 a * ‖v‖ * velocity4 z
  /-- Two-dimensional Ladyzhenskaya interpolation. -/
  ladyzhenskaya : ∀ a, velocity4 a ^ 2 ≤ C * ‖J a‖ * ‖a‖
  /-- Agmon and the Stokes regularity estimate on the reconstructed velocity. -/
  agmon : ∀ f, supNorm (J.adjoint f) ≤ C * Real.sqrt (‖continuousInverse J f‖ * ‖f‖)
  /-- Hölder's L∞–L² bound for the projected convective load. -/
  load_sup : ∀ f g, ‖load f g‖ ≤ C * supNorm (J.adjoint f) * ‖J.adjoint g‖
  /-- Hölder and the L⁴ interpolations for the velocity and its gradient. -/
  load_interpolation : ∀ f g, ‖load f g‖ ≤
    C * Real.sqrt (‖continuousInverse J f‖ * ‖J.adjoint f‖) *
      Real.sqrt (‖J.adjoint g‖ * ‖g‖)

set_option maxHeartbeats 1500000 in
/-- Build the spectral Galerkin reference data from an eigenbasis and the
continuous projected equation. The finite operators and loads are the
Galerkin restrictions, and each approximating trajectory is obtained
from the dissipative Galerkin ODE with the mass-projected initial value. -/
theorem DirichletExactSpaceData.of_eigenbasis
    {J : V →L[ℝ] H} (hJ : Function.Injective J) (hDense : DenseRange J)
    (b : HilbertBasis ι ℝ H) (eig : ι → ℝ) (hEig : ∀ i, eig i ≠ 0)
    (hmode : ∀ i, continuousInverse J (b i) = eig i • b i)
    {T C M : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C) (hCM : C ^ 2 ≤ M) (hCM' : C ≤ M)
    (convection : StokesConvection J C) {f₀ : H} (u : ℝ → V) (A : ℝ → H)
    (h₀ : u 0 = J.adjoint f₀) (hu : ContinuousOn u (Icc 0 T))
    (hA : ∀ t ∈ Icc 0 T, u t = J.adjoint (A t))
    (hinit : ‖J (u 0)‖ ≤ M) (hload : ‖A 0‖ ≤ M)
    (hODE : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun t => J (u t))
      (-A t - convection.load (A t) (A t)) (Icc 0 T) t) :
    ∃ data : DirichletExactSpaceData b J f₀ T C M, data.velocity = u ∧ data.stokes = A ∧
      data.form = convection.form := by
  classical
  let K := spectralTrial J b
  let P (s : Finset ι) := massSpace J (K s)
  let L s := massStokes J (K s) hJ
  let D s := (K s).subtypeL.comp (energyCoordinate J (K s) hJ)
  let F (s : Finset ι) (a : P s) : H := L s a
  let R (s : Finset ι) : P s →L[ℝ] P s →L[ℝ] H :=
    LinearMap.toContinuousLinearMap
      (LinearMap.toContinuousLinearMap.toLinearMap.comp (LinearMap.mk₂ ℝ
        (fun a d => convection.load (F s a) (F s d))
        (by intro a a' d; simp [F])
        (by intro c a d; simp [F])
        (by intro a d d'; simp [F])
        (by intro c a d; simp [F])))
  let B s := projectedConvection J (K s) (R s)
  let f t := convection.load (A t) (A t)
  have hD (s : Finset ι) (a : P s) : J.adjoint (F s a) = D s a := by
    obtain ⟨v, rfl⟩ := (massEquiv J (K s) hJ).surjective a
    simpa only [F, L, D, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      massStokes_massEquiv, energyCoordinate_massEquiv] using
      spectral_trial_reconstruction J hJ b eig hEig hmode s v
  have hK (s : Finset ι) (a : P s) : continuousInverse J (F s a) = (a : H) := by
    change J (J.adjoint (F s a)) = _
    rw [hD]
    exact energyCoordinate_coe J (K s) hJ a
  have hR (s : Finset ι) (a d : P s) : R s a d = convection.load (F s a) (F s d) := rfl
  have htest (s : Finset ι) (a d : P s) (z : V) :
      ⟪R s a d, J z⟫ = convection.form (D s a) (D s d) z := by
    rw [hR, convection.load_test, hD, hD]
  have hskew (s : Finset ι) (a d : P s) : ⟪B s a d, d⟫ = 0 := by
    dsimp only [B]
    rw [projectedConvection_test, ← energyCoordinate_coe J (K s) hJ d, htest]
    have hh := convection.skew (D s a) (D s d) (D s d)
    change convection.form (D s a) (D s d) (D s d) = 0
    linarith
  have hODEₛ (s : Finset ι) := galerkin_trajectory_exists (A := L s) (B := B s)
    ((P s).orthogonalProjection (J (u 0))) hT (fun a => by
      change 0 ≤ ⟪massStokes J (K s) hJ a, a⟫
      rw [massStokes_inner_self]
      exact sq_nonneg _) (hskew s)
  choose U hU₀ hU using hODEₛ
  have hf (t : ℝ) (ht : t ∈ Icc 0 T) (z : V) :
      ⟪f t, J z⟫ = convection.form (u t) (u t) z := by
    change ⟪convection.load (A t) (A t), J z⟫ = _
    rw [convection.load_test, ← hA t ht]
  have hsup (s : Finset ι) (a : P s) :
      convection.supNorm (D s a) ≤ C * Real.sqrt (‖a‖ * ‖L s a‖) := by
    rw [← hD]
    simpa only [hK, F, Submodule.coe_norm] using convection.agmon (F s a)
  have hraw (s : Finset ι) (a d : P s) : ‖R s a d‖ ≤
      M * Real.sqrt (‖a‖ * ‖L s a‖) * ‖D s d‖ := by
    calc
      _ ≤ C * convection.supNorm (D s a) * ‖D s d‖ := by
        rw [hR, ← hD, ← hD]
        exact convection.load_sup _ _
      _ ≤ C * (C * Real.sqrt (‖a‖ * ‖L s a‖)) * ‖D s d‖ := by gcongr; exact hsup s a
      _ = C ^ 2 * Real.sqrt (‖a‖ * ‖L s a‖) * ‖D s d‖ := by ring
      _ ≤ _ := by gcongr
  refine ⟨{
    velocity := u
    stokes := A
    force := f
    form := convection.form
    initial := h₀
    reconstruction := hA
    evolution := hODE
    force_test := hf
    form_skew := convection.skew
    limits := {
      index := Finset ι
      limit := Ultrafilter.of atTop
      space := fun s => ↥(P s)
      includeMass := fun s => (P s).subtypeₗᵢ
      energySpace := V
      energyCoordinate := D
      embedEnergy := J
      compatible_embedding := fun s => energyCoordinate_coe J (K s) hJ
      dense_energy := hDense
      exactEnergy := u
      compatible_exact := by intros; rfl
      exact_energy_continuous := hu
      exact_stokes_form := fun t ht z => by rw [hA t ht, J.adjoint_inner_left]
      exact_evolution := hODE
      supNorm := convection.supNorm
      velocity4 := convection.velocity4
      form := convection.form
      form_skew := convection.skew
      form_last := fun s a v z => by
        rw [← hD]
        exact (convection.holder_last v z (F s a)).trans (by gcongr)
      form_discrete_first := fun s a v z => by
        rw [← hD]
        exact (convection.holder_first (F s a) v z).trans (by gcongr)
      form_holder4 := fun a v z => (convection.holder4 a v z).trans (by gcongr)
      velocity4_ladyzhenskaya := fun a => (convection.ladyzhenskaya a).trans (by gcongr)
      form_first := fun t ht v z => by
        rw [hA t ht]
        exact (convection.holder_first (A t) v z).trans (by gcongr)
      reference_force_test := fun t ht z => by
        rw [show -(-A t - f t) - A t = f t by abel]
        exact hf t ht z
      operator := L
      load := B
      rawLoad := fun s a d => R s a d
      raw_test := htest
      load_projection := fun s a d => by
        apply ext_inner_right ℝ
        intro z
        dsimp only [B]
        rw [projectedConvection_test, ContinuousLinearMap.adjoint_inner_left]
        rfl
      trajectory := U
      equation := hU
      stokes_pairing := fun s => massStokes_inner J (K s) hJ
      inverse_symmetric := fun x z => by
        change ⟪J (J.adjoint x), z⟫ = ⟪x, J (J.adjoint z)⟫
        rw [← J.adjoint_inner_right, ← J.adjoint_inner_left]
      inverse_injective := continuousInverse_injective J hJ hDense
      inverse_exact := fun t ht => congrArg J (hA t ht).symm
      inverse_approximant := hK
      initial_projection := fun s => by
        rw [hU₀]
        apply ext_inner_right ℝ
        intro z
        rw [(P s).inner_orthogonalProjection_eq_of_mem_right, ContinuousLinearMap.adjoint_inner_left]
        rfl
      initial_velocity := hinit
      initial_stokes := hload
      skew := hskew
      ladyzhenskaya := ?_
      agmon := fun s a d => (projectedConvection_norm J (K s) (R s) a d).trans (hraw s a d)
      interpolation := ?_
      mode := ι
      basis := b
      basis_exhaustion := ?_
      sup_agmon := fun s a => (hsup s a).trans (by gcongr)
      raw_agmon := hraw
    }
  }, rfl, rfl, rfl⟩
  · intro s a d
    dsimp only [B]
    rw [projectedConvection_test, ← energyCoordinate_coe J (K s) hJ a, htest]
    calc
      _ ≤ C * convection.velocity4 (D s a) * ‖D s d‖ * convection.velocity4 (D s a) :=
        convection.holder4 _ _ _
      _ = C * ‖D s d‖ * convection.velocity4 (D s a) ^ 2 := by ring
      _ ≤ C * ‖D s d‖ * (C * ‖a‖ * ‖D s a‖) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [D, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
          energyCoordinate_coe, Submodule.coe_norm] using convection.ladyzhenskaya (D s a)
      _ = C ^ 2 * ‖D s d‖ * ‖a‖ * ‖D s a‖ := by ring
      _ ≤ _ := by gcongr
  · intro s a d
    apply (projectedConvection_norm J (K s) (R s) a d).trans
    have h := convection.load_interpolation (F s a) (F s d)
    rw [hD, hD, hK] at h
    rw [hR]
    change _ ≤ M * Real.sqrt (‖a‖ * ‖D s a‖) * Real.sqrt (‖D s d‖ * ‖L s d‖)
    apply h.trans
    rw [← Submodule.coe_norm a, ← Submodule.coe_norm (L s d)]
    gcongr
  · intro i
    have he : ∀ᶠ s in (atTop : Filter (Finset ι)), {i} ⊆ s := eventually_ge_atTop {i}
    filter_upwards [he.filter_mono (Ultrafilter.of_le atTop)] with s hs
    exact ⟨⟨b i, eigenvector_mem_spectral_mass (Finset.singleton_subset_iff.mp hs)
      (hEig i) (hmode i)⟩, rfl⟩

end LRISAV.FiniteElement
