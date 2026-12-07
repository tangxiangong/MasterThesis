import LRISAV.FiniteElementSpaceError
import LRISAV.GradientConclusions

/-! Theorem A for both Dirichlet LRI-SAV filter placements.
The spatial and temporal comparisons use the same Galerkin trajectory
with the projected initial datum. -/

namespace LRISAV.FiniteElement
open MeasureTheory Set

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
      DirichletSpaceCompatibility mesh exactSol → ‖f₀‖ ≤ L₀ → ‖continuousInverse J f₀‖ ≤ L₀ →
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

end LRISAV.FiniteElement
