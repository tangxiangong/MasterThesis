import LRISAV.FiniteElementSpaceError
import LRISAV.GradientConclusions

/-! The nodal, gradient and dissipative conclusions for the physical
Dirichlet finite elements and the actual SAV trajectory. -/

namespace LRISAV.FiniteElement

open MeasureTheory Set

set_option maxHeartbeats 1500000 in
/-- The fully discrete Dirichlet SAV error bounds, including the gradient
and dissipation statements. The same Galerkin trajectory provides the
spatial estimates and the time reference. Nodal mass and scalar estimates
hold on all admissible grids. On the uniform grid through `T` with
`τ ≤ τg`, both variants also have the filtered energy-norm estimate,
LRIa has the raw energy-norm estimate, and the four dissipation estimates
hold. The convection stages of both schemes converge to the Galerkin
reference in the energy and maximum norms at order `τ^(1/2)`. The energy
norm is the viscosity-weighted gradient norm of the conforming velocity
realization. All constants and the threshold are independent of the mesh. -/
theorem dirichlet_sav_gradient_dissipation {T C L₀ Mref : ℝ}
    (hT : 0 < T) (hC : 1 ≤ C) (hL₀ : 0 ≤ L₀) (hMref : 0 ≤ Mref) :
    ∃ Cv ≥ 0, ∃ Ct ≥ 0, ∃ τg > 0, ∃ Cgrad ≥ 0, ∃ Cspace ≥ 0, ∃ Cinc ≥ 0, ∃ Cstage ≥ 0,
      ∀ {V H E ι : Type}
      [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
      {μ : Measure E} {J : V →L[ℝ] H} {K : Submodule ℝ V} [FiniteDimensional ℝ K]
      {hJ : Function.Injective J} {i : H →ₗᵢ[ℝ] Lp E 2 μ} {h : ℝ} {b : HilbertBasis ι ℝ H}
      {f₀ : H} (mesh : DirichletFEMesh μ J K hJ i h C)
      (exactSol : DirichletExactSpaceData b J f₀ T C Mref),
      DirichletSpaceCompatibility mesh exactSol.form → ‖f₀‖ ≤ L₀ → ‖continuousInverse J f₀‖ ≤ L₀ →
      ∃ U : ℝ → massSpace J K,
        U 0 = (massSpace J K).orthogonalProjection (continuousInverse J f₀) ∧
        (∀ t ∈ Icc 0 T, HasDerivWithinAt U
          (galerkinField (massStokes J K hJ) mesh.convection (U t)) (Icc 0 T) t) ∧
        ∀ (j : Variant) (v : ℕ → massSpace J K) (S : ℕ → ℝ) (N : ℕ) (τ : ℝ),
          0 < τ → (N : ℝ)*τ ≤ T →
          v 0 = (massSpace J K).orthogonalProjection (continuousInverse J f₀) → S 0 = 1 →
          IsTrajectory (massStokesFlow J K hJ τ).toLinearMap
            (convectionLinear mesh.convection) j v S N τ (τ*T⁻¹) →
          (∀ n ≤ N, let t := (n : ℝ)*τ
            ‖(v n : H) - J (exactSol.velocity t)‖ ≤ Cv*(τ+h^2) ∧
            |S n - Real.exp (-t/T)| ≤ Ct*τ ∧
            |S n / Real.exp (-t/T) - 1| ≤ Real.exp 1 * Ct * τ) ∧
          (τ ≤ τg → ∀ n ≤ N,
            let E := (massStokesFlow J K hJ τ).toLinearMap
            let x := stageFilter E j (v n) - U ((n : ℝ) * τ)
            let dx := energyCoordinate J K hJ x
            ‖dx‖ + mesh.supNorm (dx : V) ≤ Cstage * Real.sqrt τ) ∧
          (τ ≤ τg → (N : ℝ)*τ = T →
            let G := K.subtypeL.comp (energyCoordinate J K hJ)
            let gu := fun n : ℕ => exactSol.velocity ((n : ℝ)*τ)
            GridGradientBounds G (massStokesFlow J K hJ τ) j v gu N τ T
              (Cgrad * Real.sqrt τ + Cspace*h) ∧
            GridErrorDissipation (massStokesFlow J K hJ τ)
              (fun n => v n - U ((n : ℝ)*τ)) S N τ T Ct Cinc) := by
  obtain ⟨Ct, hCt, τg, hτg, Cgrad, hCgrad, Cinc, hCinc, Cstage, hCstage, time⟩ :=
    finite_element_sav_bounds (β := 3/4) hT hC hL₀ (by norm_num) (by norm_num)
  obtain ⟨Cx, hCx, Cspace, hCspace, space⟩ := finite_element_space_error hT.le hC hL₀ hMref
  refine ⟨Ct+Cx, add_nonneg hCt hCx, Ct, hCt, τg, hτg, Cgrad, hCgrad,
    Cspace, hCspace, Cinc, hCinc, Cstage, hCstage, ?_⟩
  intro V H E ι _ _ _ _ _ _ _ _ _ _ μ J K _ hJ i h b f₀ mesh exactSol compat hf hu
  obtain ⟨U, hU₀, hU, numerical⟩ := time mesh f₀ hf hu
  refine ⟨U, hU₀, hU, ?_⟩
  intro j v S N τ hτ hgrid hv hs hstep
  obtain ⟨hnodal, hstage, hsmall⟩ := numerical j v S N τ hτ hgrid hv hs hstep
  have hnode (n : ℕ) (hn : n ≤ N) : (n : ℝ)*τ ∈ Icc 0 T := ⟨
    mul_nonneg (Nat.cast_nonneg _) hτ.le,
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hτ.le).trans hgrid⟩
  have hspace := space b f₀ mesh exactSol compat U hf hu hU₀ hU
  refine ⟨?_, hstage, ?_⟩
  · intro n hn
    let t := (n : ℝ)*τ
    have ht : t ∈ Icc 0 T := hnode n hn
    have hnum := hnodal n hn
    have hx := (hspace t ht).1
    have hvel : ‖v n - U t‖ ≤ Ct*τ := (le_add_of_nonneg_right (abs_nonneg _)).trans hnum
    have hscalar : |S n - Real.exp (-t/T)| ≤ Ct*τ := by
      have hh := (le_add_of_nonneg_left (norm_nonneg _)).trans hnum
      simpa only [savError, exact_scalar_at_grid_time, t] using hh
    refine ⟨?_, hscalar, ?_⟩
    · calc
        _ ≤ ‖(v n : H) - U t‖ + ‖(U t : H) - J (exactSol.velocity t)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ Ct*τ + Cx*h^2 := add_le_add hvel hx
        _ ≤ _ := by nlinarith only [mul_nonneg hCt (sq_nonneg h), mul_nonneg hCx hτ.le]
    · simpa only [mul_assoc] using normalized_scalar_error hT ht.1 ht.2 hscalar
  · intro hτg' hgrid'
    exact hsmall (fun n => exactSol.velocity ((n : ℝ)*τ)) Cspace hτg' hgrid' hCspace
      (fun n hn => (hspace ((n : ℝ)*τ) (hnode n hn)).2)

end LRISAV.FiniteElement
