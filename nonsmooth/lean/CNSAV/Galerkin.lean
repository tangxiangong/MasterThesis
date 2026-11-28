import CNSAV.WeakForm
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Bilinear

namespace CNSAV
open scoped RealInnerProductSpace

/-! The fixed finite-dimensional solenoidal space carries two Hilbert
norms. H uses the Dirichlet inner product and V the L² inner product.
J is the identity on FE functions expressed between the two copies.
Its inverse norm need not stay bounded under spatial refinement. -/
variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace H] [CompleteSpace V]

noncomputable def stokesOperator (J : H ≃L[ℝ] V) : V →L[ℝ] V :=
  J.symm.toContinuousLinearMap.adjoint.comp J.symm.toContinuousLinearMap

theorem test_stokesOperator (J : H ≃L[ℝ] V) (u v : V) :
    ⟪stokesOperator J u,v⟫=⟪J.symm u,J.symm v⟫ :=
  J.symm.toContinuousLinearMap.adjoint_inner_left v (J.symm u)

theorem stokesOperator_energy (J : H ≃L[ℝ] V) (u : V) :
    ⟪stokesOperator J u,u⟫=‖J.symm u‖^2 := by
  rw [test_stokesOperator,real_inner_self_eq_norm_sq]

theorem stokesOperator_symmetric (J : H ≃L[ℝ] V) (u v : V) :
    ⟪stokesOperator J u,v⟫=⟪u,stokesOperator J v⟫ := by
  change _ = ⟪u,J.symm.toContinuousLinearMap.adjoint (J.symm v)⟫
  rw [test_stokesOperator,ContinuousLinearMap.adjoint_inner_right]
  rfl

/-- Test an L² velocity against energy-space test functions. -/
noncomputable def massDual (J : H ≃L[ℝ] V) : V →L[ℝ] StrongDual ℝ H :=
  (innerSL ℝ).comp J.toContinuousLinearMap.adjoint

theorem test_massDual (J : H ≃L[ℝ] V) (u : V) (z : H) :
    massDual J u z=⟪u,J z⟫ := J.toContinuousLinearMap.adjoint_inner_left z u

theorem mass_stokes_is_stiffness (J : H ≃L[ℝ] V) (w : H) :
    massDual J (stokesOperator J (J w))=innerSL ℝ w := by
  ext z
  rw [test_massDual,test_stokesOperator]
  simp

/-- Discrete L² Riesz representative of the assembled H¹-dual load. -/
noncomputable def convectionOperator (J : H ≃L[ℝ] V)
    (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H) : V →L[ℝ] V →L[ℝ] V :=
  let pull := (ContinuousLinearMap.compL ℝ V H ℝ).flip J.symm.toContinuousLinearMap
  let toV := (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp pull
  ((ContinuousLinearMap.compL ℝ H (StrongDual ℝ H) V toV).comp b).bilinearComp
    J.symm.toContinuousLinearMap J.symm.toContinuousLinearMap

omit [CompleteSpace H] in
theorem test_convectionOperator (J : H ≃L[ℝ] V) (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H)
    (u v z : V) : ⟪convectionOperator J b u v,z⟫ = b (J.symm u) (J.symm v) (J.symm z) :=
  InnerProductSpace.toDual_symm_apply

theorem mass_convection_is_form (J : H ≃L[ℝ] V) (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H)
    (u v : H) : massDual J (convectionOperator J b (J u) (J v))=b u v := by
  ext z
  rw [test_massDual,test_convectionOperator]
  simp

end CNSAV
