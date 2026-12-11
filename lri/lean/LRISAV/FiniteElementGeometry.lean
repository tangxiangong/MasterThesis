import LRISAV.FiniteElement
import Mathlib.Analysis.InnerProductSpace.Positive

/-! The continuous inverse Stokes operator and its Galerkin approximation
on a common Hilbert space, as used by the contour and fixed-step arguments. -/

namespace LRISAV.FiniteElement

open scoped RealInnerProductSpace
variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- In the mass space, the variational inverse of the Dirichlet Stokes
operator is the energy-to-mass inclusion times its adjoint. -/
noncomputable def continuousInverse (J : V →L[ℝ] H) : H →L[ℝ] H := J.comp J.adjoint

/-- The variational Stokes inverse is injective when the energy inclusion
is injective and has dense range in the mass space. -/
theorem continuousInverse_injective (J : V →L[ℝ] H) (hJ : Function.Injective J)
    (hDense : DenseRange J) : Function.Injective (continuousInverse J) := by
  intro x y hxy
  have hadj : J.adjoint x = J.adjoint y := hJ hxy
  have heq : (fun z : H => ⟪x, z⟫) = fun z => ⟪y, z⟫ :=
    hDense.equalizer (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
      (funext fun z => by
        change ⟪x, J z⟫ = ⟪y, J z⟫
        rw [← J.adjoint_inner_left, ← J.adjoint_inner_left, hadj])
  exact ext_inner_right ℝ (congrFun heq)

/-- Mass-space Galerkin inverse with the Ritz projection in energy space.
This definition acts on the entire mass space, including the complement
of the discrete velocities. -/
noncomputable def discreteInverse (J : V →L[ℝ] H) (K : Submodule ℝ V)
    [FiniteDimensional ℝ K] : H →L[ℝ] H := J.comp (K.starProjection.comp J.adjoint)

/-- Both variational inverses are positive operators on the same Hilbert
space, with no lower bound required on the lifted inverse. -/
theorem variational_inverses_positive (J : V →L[ℝ] H) (K : Submodule ℝ V)
    [FiniteDimensional ℝ K] :
    (continuousInverse J).IsPositive ∧ (discreteInverse J K).IsPositive := by
  refine ⟨J.isPositive_self_comp_adjoint, ?_⟩
  have hP := (ContinuousLinearMap.isPositive_toLinearMap_iff K.starProjection).mp
    (.of_isSymmetricProjection K.isSymmetricProjection_starProjection)
  exact hP.conj_adjoint J

/-- The lifted Galerkin inverse takes values in the mass subspace and hence
is unchanged by the corresponding orthogonal projection. -/
theorem mass_projection_discrete_inverse (J : V →L[ℝ] H) (K : Submodule ℝ V)
    [FiniteDimensional ℝ K] :
    (massSpace J K).starProjection * discreteInverse J K = discreteInverse J K := by
  ext f
  apply Submodule.starProjection_eq_self_iff.mpr
  exact ⟨K.orthogonalProjection (J.adjoint f), rfl⟩

/-- On the mass-space image of an actual discrete Stokes load, the lifted
inverse returns its velocity. -/
theorem discrete_inverse_on_stokes (J : V →L[ℝ] H) (K : Submodule ℝ V) [FiniteDimensional ℝ K]
    (hJ : Function.Injective J) (u : massSpace J K) :
    discreteInverse J K ((massStokes J K hJ u : massSpace J K) : H) = (u : H) := by
  obtain ⟨v, rfl⟩ := (massEquiv J K hJ).surjective u
  rw [massStokes_massEquiv]
  exact congrArg (fun z : K => J z) (ritz_reconstruction J K hJ v)

end LRISAV.FiniteElement
