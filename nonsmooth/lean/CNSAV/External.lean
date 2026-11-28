import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace CNSAV
/-- Velocity estimate quoted from Hill & Süli (2000), Theorem 4.5.
Here n ↦ t n selects strictly positive observation times, and the FE
velocity is embedded in the same L² space as u. The source estimate has
t^(-1/2); replacing t by min 1 t only enlarges this upper bound.
This is a named proposition for a cited input, not a new Lean axiom. -/
def HillSuliSpatialError {V : Type*} [NormedAddCommGroup V]
    (u w : ℝ → V) (seminorm : V → ℝ) (h C T : ℝ) : Prop :=
  ∀ t ∈ Set.Ioc 0 T, ‖u t-w t‖+h*seminorm (u t-w t) ≤ C*h^2*t^(-(1/2:ℝ))

theorem total_velocity_error {V : Type*} [NormedAddCommGroup V]
    {u w : ℝ → V} {U : V} {seminorm : V → ℝ} {h C T t τ L : ℝ}
    (spatial : HillSuliSpatialError u w seminorm h C T)
    (ht : t ∈ Set.Ioc 0 T) (hh : 0 ≤ h) (hC : 0 ≤ C)
    (nonneg : ∀ v, 0 ≤ seminorm v)
    (time_error : ‖w t-U‖ ≤ L*τ^2) :
    ‖u t-U‖ ≤ L*τ^2+C*h^2*(min 1 t)^(-(1/2:ℝ)) := by
  have s := spatial t ht
  have wt := Real.rpow_le_rpow_of_nonpos (lt_min zero_lt_one ht.1)
    (min_le_right (1:ℝ) t) (by norm_num : -(1/2:ℝ) ≤ 0)
  have tri := dist_triangle (u t) (w t) U
  simp only [dist_eq_norm] at tri
  nlinarith [mul_nonneg hh (nonneg (u t-w t)),
    mul_le_mul_of_nonneg_left wt (mul_nonneg hC (sq_nonneg h))]
end CNSAV
