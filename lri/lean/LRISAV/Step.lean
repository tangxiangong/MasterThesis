import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The LRI-SAV update and stability in a real inner product space.
The parameters `δ = τ / T` and `α = τ / sₙ` include the time step. -/

namespace LRISAV
open scoped RealInnerProductSpace BigOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The two placements of the filter relative to the nonlinear evaluation. -/
inductive Variant where
  /-- Evaluate convection before the filter (LRIa-SAV). -/
  | a
  /-- Evaluate convection at the filtered input (LRIb-SAV). -/
  | b

/-- For the previous velocity `u`, construct the force for the chosen variant
from the time-step filter `E` and the convection operator `B`. -/
def force (E : H → H) (B : H → H → H) (u : H) : Variant → H
  | .a => E (B u u)
  | .b => B (E u) (E u)

/-- Given the filtered velocity `w` and the force `f`, update the velocity
using the new scalar `S` and the factor `α = τ / sₙ`. -/
def velocity (w f : H) (α S : ℝ) : H :=
  w - (α * S) • f

/-- Denominator of the scalar solve for damping `δ = τ / T`, step factor
`α = τ / sₙ` and force `f`. -/
def denominator (f : H) (δ α : ℝ) : ℝ :=
  1 + δ + α ^ 2 * ‖f‖ ^ 2

/-- Compute the next scalar from the old scalar `S₀`, filtered velocity `w`,
force `f`, and factors `δ = τ / T` and `α = τ / sₙ`. -/
noncomputable def scalar (w f : H) (δ α S₀ : ℝ) : ℝ :=
  (S₀ + α * ⟪f, w⟫) / denominator f δ α

/-- The defining coupled equations for the next pair `(v, S)` given the
old scalar `S₀`, filtered velocity `w`, force `f` and step factors. -/
def IsStep (w f : H) (δ α S₀ : ℝ) (v : H) (S : ℝ) : Prop :=
  v = velocity w f α S ∧ S - S₀ = -δ * S + α * ⟪f, v⟫

omit [InnerProductSpace ℝ H] in
/-- Nonnegative damping makes the scalar denominator at least one
for any force and step factor. -/
theorem one_le_denominator (f : H) {δ α : ℝ} (hδ : 0 ≤ δ) :
    1 ≤ denominator f δ α := by
  have hn : 0 ≤ α ^ 2 * ‖f‖ ^ 2 := by positivity
  unfold denominator
  linarith

/-- The coupled step holds precisely for the velocity and scalar from the
scalar-elimination formula when the damping `δ` is nonnegative. -/
theorem step_iff_elimination (w f v : H) {δ α S₀ S : ℝ} (hδ : 0 ≤ δ) :
    IsStep w f δ α S₀ v S ↔ v = velocity w f α S ∧ S = scalar w f δ α S₀ := by
  have hden : 0 < denominator f δ α := lt_of_lt_of_le zero_lt_one (one_le_denominator f hδ)
  have eqn : S - S₀ = -δ * S + α * ⟪f, velocity w f α S⟫ ↔
      S * denominator f δ α = S₀ + α * ⟪f, w⟫ := by
    rw [velocity, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, denominator]
    constructor <;> intro h <;> linear_combination h
  unfold IsStep scalar
  constructor
  · rintro ⟨hv, hs⟩
    exact ⟨hv, (eq_div_iff hden.ne').mpr (eqn.mp (hv ▸ hs))⟩
  · rintro ⟨hv, hs⟩
    exact ⟨hv, hv.symm ▸ eqn.mpr ((eq_div_iff hden.ne').mp hs)⟩

/-- Each LRI-SAV variant has exactly one next pair for every filter, force,
previous scalar and nonnegative damping. -/
theorem existsUnique_step (E : H → H) (B : H → H → H) (u : H) (j : Variant)
    {δ α S₀ : ℝ} (hδ : 0 ≤ δ) :
    ∃! z : H × ℝ, IsStep (E u) (force E B u j) δ α S₀ z.1 z.2 := by
  let w := E u
  let f := force E B u j
  let S := scalar w f δ α S₀
  refine ⟨(velocity w f α S, S), (step_iff_elimination w f _ hδ).mpr ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨v, s⟩ hz
  obtain ⟨hv, hs⟩ := (step_iff_elimination w f v hδ).mp hz
  change s = S at hs
  subst s
  exact Prod.ext hv rfl

/-- For the LRIb force, skew convection eliminates the pairing with `E u`.
With positive old scalar and nonnegative damping the new scalar lies in
`(0, S₀]`. -/
theorem lrib_scalar_positive (E : H → H) (B : H → H → H) (u v : H) {δ α S₀ S : ℝ}
    (hδ : 0 ≤ δ) (hS₀ : 0 < S₀) (hskew : ∀ a b, ⟪B a b, b⟫ = 0)
    (hstep : IsStep (E u) (force E B u .b) δ α S₀ v S) :
    0 < S ∧ S ≤ S₀ := by
  have hs := ((step_iff_elimination (E u) (force E B u .b) v hδ).mp hstep).2
  have hden : 1 ≤ denominator (B (E u) (E u)) δ α := one_le_denominator _ hδ
  rw [hs, scalar, force, hskew, mul_zero, add_zero]
  exact ⟨div_pos hS₀ (zero_lt_one.trans_le hden), div_le_self hS₀.le hden⟩

/-- Joint velocity–scalar energy, evaluated in the unnormalized velocity norm. -/
def energy (u : H) (S : ℝ) : ℝ := ‖u‖ ^ 2 + S ^ 2

/-- Velocity energy removed by the filter, where `w` is the filtered form
of the previous velocity `u`. -/
def dissipation (u w : H) : ℝ := ‖u‖ ^ 2 - ‖w‖ ^ 2

/-- Exact one-step modified-energy balance for any force `f`.
Taking `w = E u` and either filtered force gives the two SAV identities. -/
theorem energy_identity (u w f v : H) {δ α S₀ S : ℝ}
    (hstep : IsStep w f δ α S₀ v S) :
    energy v S - energy u S₀ + dissipation u w
      + ‖v - w‖ ^ 2 + (S - S₀) ^ 2 + 2 * δ * S ^ 2 = 0 := by
  obtain ⟨hv, hs⟩ := hstep
  have diff : v - w = (- (α * S)) • f := by
    rw [hv, velocity, neg_smul]
    abel
  have hv_test := congrArg (fun z : H => ⟪z, v⟫) diff
  simp only [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hv_test
  rw [real_inner_comm v w] at hv_test
  rw [energy, energy, dissipation, norm_sub_sq_real]
  linear_combination 2 * hv_test + 2 * S * hs

/-- A contractive filter and nonnegative damping yield energy decay for
every step, including both LRIa-SAV and LRIb-SAV filters. -/
theorem energy_nonincreasing (u w f v : H) {δ α S₀ S : ℝ}
    (hδ : 0 ≤ δ) (hw : ‖w‖ ≤ ‖u‖)
    (hstep : IsStep w f δ α S₀ v S) :
    energy v S ≤ energy u S₀ := by
  have hd : 0 ≤ dissipation u w := sub_nonneg.mpr (by
    exact pow_le_pow_left₀ (norm_nonneg _) hw 2)
  have hdecay : 0 ≤ 2 * δ * S ^ 2 := by positivity
  linarith only [energy_identity u w f v hstep, hd, hdecay,
    sq_nonneg ‖v - w‖, sq_nonneg (S - S₀)]

/-- Accumulate the exact energy balance on `n` consecutive steps.
The node sequences are `v,S` and the step sequences are `w,f,δ,α`, with
step index `i` connecting node `i` to node `i+1`. -/
theorem accumulated_energy (v w f : ℕ → H) (S δ α : ℕ → ℝ) (n : ℕ)
    (steps : ∀ i < n, IsStep (w i) (f i) (δ i) (α i) (S i) (v (i + 1)) (S (i + 1))) :
    energy (v n) (S n) + ∑ i ∈ Finset.range n,
      (dissipation (v i) (w i) + ‖v (i + 1) - w i‖ ^ 2
        + (S (i + 1) - S i) ^ 2 + 2 * δ i * S (i + 1) ^ 2) = energy (v 0) (S 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih (fun i hi => steps i (Nat.lt_succ_of_lt hi))
    have next := energy_identity (v n) (w n) (f n) (v (n + 1)) (steps n (Nat.lt_succ_self n))
    rw [Finset.sum_range_succ]
    linarith only [prev, next]

/-- Filtering a raw LRIb update gives the LRIa stage formula driven by the
filtered previous velocity. The linearity of `E` is sufficient. -/
theorem filtered_lrib_stage (E : H →ₗ[ℝ] H) (B : H → H → H) (u : H) (α S : ℝ) :
    E (velocity (E u) (force E B u .b) α S) =
      velocity (E (E u)) (force E B (E u) .a) α S := by
  simp only [velocity, force, map_sub, map_smul]

end LRISAV
