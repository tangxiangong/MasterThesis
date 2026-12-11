import LRISAV.FiniteElementSpaceError
import LRISAV.GradientConclusions
import LRISAV.DirichletSpace
import LRISAV.SpectralGalerkin
import LRISAV.CompactSpectrum

/-! Theorem A for both Dirichlet LRI-SAV filter placements.
The spatial and temporal comparisons use the same Galerkin trajectory
with the projected initial datum. -/

namespace LRISAV.FiniteElement
open MeasureTheory Set
open scoped ENNReal

/-- The nodal velocity, auxiliary scalar and normalized coefficient
estimates on the whole uniform grid. The constants are selected before
the spaces, the mesh size, the step count and the filter placement. The
exact solution and the physical finite elements share their weak form.
The time and space errors are derived separately on the Galerkin
trajectory selected by the time theorem. -/
theorem dirichlet_sav_error {T C L₀ Mref : ℝ}
    (hT : 0 < T) (hC : 1 ≤ C) (hL₀ : 0 ≤ L₀) (hMref : 0 ≤ Mref) :
    ∃ Cv ≥ 0, ∃ Cs ≥ 0, ∀ {V H E ι : Type}
      [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
      {μ : Measure E} {J : V →L[ℝ] H} {K : Submodule ℝ V} [FiniteDimensional ℝ K]
      {hJ : Function.Injective J} {i : H →ₗᵢ[ℝ] Lp E 2 μ} {h : ℝ} {b : HilbertBasis ι ℝ H}
      {f₀ : H} (mesh : DirichletFEMesh μ J K hJ i h C)
      (exactSol : DirichletExactSpaceData b J f₀ T C Mref),
      DirichletSpaceCompatibility mesh exactSol.form → ‖f₀‖ ≤ L₀ → ‖continuousInverse J f₀‖ ≤ L₀ →
      ∀ (j : Variant) (v : ℕ → massSpace J K) (S : ℕ → ℝ) (N : ℕ) (τ : ℝ),
        0 < τ → (N : ℝ)*τ ≤ T →
        v 0 = (massSpace J K).orthogonalProjection (continuousInverse J f₀) → S 0 = 1 →
        IsTrajectory (massStokesFlow J K hJ τ).toLinearMap
          (convectionLinear mesh.convection) j v S N τ (τ*T⁻¹) →
        ∀ n ≤ N, let t := (n : ℝ)*τ
          ‖(v n : H) - J (exactSol.velocity t)‖ ≤ Cv*(τ+h^2) ∧
          |S n - Real.exp (-t/T)| ≤ Cs*τ ∧
          |S n / Real.exp (-t/T) - 1| ≤ Real.exp 1 * Cs * τ := by
  obtain ⟨Ct, ht₀, time⟩ := finite_element_sav_temporal (β := 3/4) hT hC hL₀ (by norm_num) (by norm_num)
  obtain ⟨Cx, hx₀, Cg, _, space⟩ := finite_element_space_error hT.le hC hL₀ hMref
  refine ⟨Ct+Cx, add_nonneg ht₀ hx₀, Ct, ht₀, ?_⟩
  intro V H E ι _ _ _ _ _ _ _ _ _ _ μ J K _ hJ i h b f₀ mesh exactSol compat hf hu
    j v S N τ hτ hgrid hv hs hstep n hn
  obtain ⟨U, hU₀, hU, numerical⟩ := time mesh f₀ hf hu
  have hnum := numerical j v S N τ hτ hgrid hv hs hstep n hn
  let t := (n : ℝ)*τ
  have ht : t ∈ Icc 0 T := ⟨mul_nonneg (Nat.cast_nonneg _) hτ.le,
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hτ.le).trans hgrid⟩
  have hx := (space b f₀ mesh exactSol compat U hf hu hU₀ hU t ht).1
  have hvel : ‖v n - U t‖ ≤ Ct*τ := (le_add_of_nonneg_right (abs_nonneg _)).trans hnum
  have hscalar : |S n - Real.exp (-t/T)| ≤ Ct*τ := by
    have hh := (le_add_of_nonneg_left (norm_nonneg _)).trans hnum
    simpa only [savError, exact_scalar_at_grid_time, t] using hh
  refine ⟨?_, hscalar, ?_⟩
  · calc
      _ ≤ ‖(v n : H) - U t‖ + ‖(U t : H) - J (exactSol.velocity t)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ Ct*τ + Cx*h^2 := add_le_add hvel hx
      _ ≤ _ := by nlinarith only [mul_nonneg ht₀ (sq_nonneg h), mul_nonneg hx₀ hτ.le]
  · simpa only [mul_assoc] using normalized_scalar_error hT ht.1 ht.2 hscalar

set_option maxHeartbeats 1200000 in
/-- Physical form of the nodal estimates for both variants given the
projected Dirichlet solution, compactness of the Stokes inverse, and the
spatial estimates. The Stokes load comes from the weak Laplacian, and
the finite spectral trajectories are constructed by the proof. Each
numerical node satisfies the homogeneous Dirichlet boundary condition.
The constants precede the choice of mesh, variant, and uniform grid. -/
theorem dirichlet_sav_error_on_domain
    {V H : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω : Set Plane} {ν T C : ℝ} {J : V →L[ℝ] H} {i : H →ₗᵢ[ℝ] VelocityL2 Ω}
    (D : DirichletEnergySpace Ω ν J i) (hJ : Function.Injective J) (hDense : DenseRange J)
    (hν : 0 < ν) (hT : 0 < T) (hC : 1 ≤ C) (hCν : 2 * (Real.sqrt ν)⁻¹ ≤ C)
    (hCompact : IsCompactOperator (continuousInverse J))
    (convection : StokesConvection J C)
    (hform : ∀ a w z, convection.form a w z =
      Pairings.advective (volume.restrict Ω) (i (J a)) (D.gradientMap w) (i (J z)))
    (u : ℝ → V) (laplacian : ℝ → VelocityL2 Ω)
    (hΔ : ∀ t ∈ Icc 0 T, HasWeakLaplacian Ω (fun j => D.gradient j (u t)) (laplacian t))
    (hu : ContinuousOn u (Icc 0 T))
    (hODE : ∀ t ∈ Icc 0 T,
      let Au := (-ν) • i.toContinuousLinearMap.adjoint (laplacian t)
      HasDerivWithinAt (fun s => J (u s)) (-Au - convection.load Au Au) (Icc 0 T) t) :
    ∃ Cv ≥ 0, ∃ Cs ≥ 0, ∀ (K : Submodule ℝ V) [FiniteDimensional ℝ K] (h : ℝ)
      (mesh : DirichletFEMesh (volume.restrict Ω) J K hJ i h C),
      (∀ a : regularVelocitySpace J K, eLpNorm (i (J (a : V))) ∞ (volume.restrict Ω) ≤
        ENNReal.ofReal (mesh.supNorm (a : V))) →
      (∀ w : massSpace J K, D.gradientMap (energyCoordinate J K hJ w)
        =ᵐ[volume.restrict Ω] mesh.fields.gradient w) →
      ∀ (j : Variant) (v : ℕ → massSpace J K) (S : ℕ → ℝ) (N : ℕ) (τ : ℝ),
        0 < τ → (N : ℝ) * τ ≤ T →
        v 0 = (massSpace J K).orthogonalProjection (J (u 0)) → S 0 = 1 →
        IsTrajectory (massStokesFlow J K hJ τ).toLinearMap
          (convectionLinear mesh.convection) j v S N τ (τ / T) →
        ∀ n ≤ N, let t := (n : ℝ) * τ
          HasHomogeneousDirichletTrace Ω (i (v n : H))
            (fun k => D.gradient k (energyCoordinate J K hJ (v n))) ∧
          ‖i (v n : H) - i (J (u t))‖ ≤ Cv * (τ + h ^ 2) ∧
          |S n - Real.exp (-t / T)| ≤ Cs * τ ∧
          |S n / Real.exp (-t / T) - 1| ≤ Real.exp 1 * Cs * τ := by
  let A t : H := (-ν) • i.toContinuousLinearMap.adjoint (laplacian t)
  have hA t (ht : t ∈ Icc 0 T) : u t = J.adjoint (A t) :=
    (D.initial_stokes_adjoint (hΔ t ht)).symm
  have h₀ := hA 0 (left_mem_Icc.mpr hT.le)
  have hm₀ : continuousInverse J (A 0) = J (u 0) := congrArg J h₀.symm
  let L₀ := max ‖A 0‖ ‖J (u 0)‖
  let M := max L₀ (max (C ^ 2) C)
  have hL₀ : 0 ≤ L₀ := (norm_nonneg _).trans (le_max_left _ _)
  have hM : L₀ ≤ M := le_max_left _ _
  have hC₂ : C ^ 2 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hCM : C ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨_, b, eig, hEig, hmode⟩ := compact_positive_hilbertBasis (continuousInverse J)
    J.isPositive_self_comp_adjoint hCompact (continuousInverse_injective J hJ hDense)
  obtain ⟨reference, hv, _, hf⟩ := DirichletExactSpaceData.of_eigenbasis hJ hDense b eig
    (fun k => (hEig k).ne') hmode hT.le (zero_le_one.trans hC) hC₂ hCM convection u A h₀ hu hA
    ((le_max_right _ _).trans hM) ((le_max_left _ _).trans hM) hODE
  obtain ⟨Cv, hCv, Cs, hCs, error⟩ := dirichlet_sav_error hT hC hL₀ (hL₀.trans hM)
  refine ⟨Cv, hCv, Cs, hCs, ?_⟩
  intro K _ h mesh hsup hgrad j v S N τ hτ hgrid hu₀ hS₀ steps n hn
  have hcompat : DirichletSpaceCompatibility mesh reference.form := by
    rw [hf]
    exact DirichletSpaceCompatibility.of_physical_fields mesh D.gradientMap (zero_le_one.trans hC)
      D.gradientMap_measurable (D.gradientMap_bound hν hCν) hform hsup hgrad
  have hinit : v 0 = (massSpace J K).orthogonalProjection (continuousInverse J (A 0)) := by
    rwa [hm₀]
  have hsteps : IsTrajectory (massStokesFlow J K hJ τ).toLinearMap
      (convectionLinear mesh.convection) j v S N τ (τ * T⁻¹) := by
    simpa only [div_eq_mul_inv] using steps
  have hmass : ‖continuousInverse J (A 0)‖ ≤ L₀ := by rw [hm₀]; exact le_max_right _ _
  obtain ⟨herr, hscalar, hcoef⟩ := error mesh reference hcompat (le_max_left _ _) hmass
    j v S N τ hτ hgrid hinit hS₀ hsteps n hn
  have hz := D.zero_trace (energyCoordinate J K hJ (v n))
  rw [energyCoordinate_coe] at hz
  refine ⟨hz, ?_, hscalar, hcoef⟩
  rw [← map_sub, i.norm_map]
  simpa only [hv] using herr

end LRISAV.FiniteElement
