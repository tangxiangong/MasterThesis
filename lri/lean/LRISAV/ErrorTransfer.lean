import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! Transfer of the nodal bound once the separate temporal and spatial estimates hold. -/

namespace LRISAV

/-- On nodes `0,…,N`, combine `Cₜ τ` velocity errors relative to the
Galerkin trajectory `U` and `Cₓ h²` Galerkin errors relative to the
exact solution `u`. A common constant gives the velocity bound
`(Cₜ + Cₓ) (τ + h²)` if both constants and the time step are nonnegative. -/
theorem nodal_error_transfer {H : Type*} [NormedAddCommGroup H]
    (v U u : ℕ → H) (N : ℕ) {Cₜ Cₓ τ h : ℝ}
    (hCₜ : 0 ≤ Cₜ) (hCₓ : 0 ≤ Cₓ) (hτ : 0 ≤ τ)
    (temporal : ∀ n ≤ N, ‖v n - U n‖ ≤ Cₜ * τ)
    (spatial : ∀ n ≤ N, ‖U n - u n‖ ≤ Cₓ * h ^ 2) :
    ∀ n ≤ N, ‖v n - u n‖ ≤ (Cₜ + Cₓ) * (τ + h ^ 2) := by
  intro n hn
  rw [show v n - u n = (v n - U n) + (U n - u n) by abel]
  calc
    ‖(v n - U n) + (U n - u n)‖ ≤ ‖v n - U n‖ + ‖U n - u n‖ := norm_add_le _ _
    _ ≤ Cₜ * τ + Cₓ * h ^ 2 := add_le_add (temporal n hn) (spatial n hn)
    _ ≤ (Cₜ + Cₓ) * (τ + h ^ 2) := by
      nlinarith only [mul_nonneg hCₓ hτ, mul_nonneg hCₜ (sq_nonneg h)]

end LRISAV
