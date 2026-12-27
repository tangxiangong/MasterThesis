import CNSAV.Galerkin

/-! Spectral bands for the discrete Stokes operator. -/
namespace CNSAV
open scoped RealInnerProductSpace
variable {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- A mass-orthogonal projector onto discrete Stokes modes in [r,2r).
The energy norm is measured through the inverse inclusion. -/
structure StokesBand (J : H ≃L[ℝ] V) (r : ℝ) where
  P : V →ₗ[ℝ] V
  mass : ∀ v, ‖P v‖ ≤ ‖v‖
  energy : ∀ v, ‖J.symm (P v)‖ ≤ ‖J.symm v‖
  lower : ∀ v, r*‖P v‖^2 ≤ ‖J.symm (P v)‖^2
  upper : ∀ v, ‖stokesOperator J (P v)‖ ≤ 2*r*‖P v‖
  commute : ∀ v, P (stokesOperator J v) = stokesOperator J (P v)
  orth : ∀ v, ⟪v,P v⟫ = ‖P v‖^2

end CNSAV
