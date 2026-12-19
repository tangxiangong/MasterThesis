import LRISAV.Step
import LRISAV.KernelMass
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-! Error equations and stability closure for the two LRI-SAV time integrators. -/

namespace LRISAV
open Finset
open scoped BigOperators RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Extract the convection stage from a raw velocity for the chosen variant. -/
def stageFilter (E : H →ₗ[ℝ] H) : Variant → H →ₗ[ℝ] H
  | .a => LinearMap.id
  | .b => E

/-- Apply the filter after convection when the chosen variant is LRIa. -/
def forceFilter (E : H →ₗ[ℝ] H) : Variant → H →ₗ[ℝ] H
  | .a => E
  | .b => LinearMap.id

/-- Express the raw force as convection evaluated at the stage followed
by the variant's force filter. -/
theorem force_eq_stage (E : H →ₗ[ℝ] H) (B : H →ₗ[ℝ] H →ₗ[ℝ] H) (j : Variant) (u : H) :
    force E (fun a b => B a b) u j =
      forceFilter E j (B (stageFilter E j u) (stageFilter E j u)) := by
  cases j <;> rfl

/-- Exact trajectory's one-step defect with the coupling coefficient set to one.
Index `i` connects nodes `i` and `i+1`. -/
def velocityDefect (E : H →ₗ[ℝ] H) (B : H →ₗ[ℝ] H →ₗ[ℝ] H) (j : Variant)
    (τ : ℝ) (U : ℕ → H) (i : ℕ) : H :=
  U (i + 1) - velocity (E (U i)) (force E (fun a b => B a b) (U i) j) τ 1

/-- Exact SAV value at node `n` for the dimensionless step `δ = τ/T`. -/
noncomputable def sExact (δ : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-(n : ℝ) * δ)

/-- Propagate the inhomogeneities `g i` of steps `i → i+1` to node
`n` using the powers of the single-step filter `E`. -/
noncomputable def propagated (E : H →ₗ[ℝ] H) (g : ℕ → H) (n : ℕ) : H :=
  ∑ i ∈ range n, (E ^ (n - 1 - i)) (g i)

/-- The accumulated error at node `n` obeys the corresponding one-step
recurrence with zero initial value. -/
theorem propagated_succ (E : H →ₗ[ℝ] H) (g : ℕ → H) (n : ℕ) :
    propagated E g (n + 1) = E (propagated E g n) + g n := by
  rw [propagated, sum_range_succ, propagated, map_sum]
  simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, Module.End.one_apply]
  congr 1
  apply sum_congr rfl
  intro i hi
  have hidx : n - i = (n - 1 - i) + 1 := by
    have := mem_range.mp hi
    omega
  rw [hidx, pow_succ', Module.End.mul_apply]

/-- Solve the recurrence for successive homogeneous-filter updates with
source `-τ F g - R`, where `F = E` in the SAV stage error. -/
theorem propagated_error (E F : H →ₗ[ℝ] H) (τ : ℝ) (x g R : ℕ → H) (N : ℕ)
    (h0 : x 0 = 0)
    (step : ∀ i < N, x (i + 1) = E (x i) - τ • F (g i) - R i) :
    ∀ n ≤ N, x n = -τ • propagated E (fun i => F (g i)) n - propagated E R n := by
  intro n
  induction n with
  | zero => simp [h0, propagated]
  | succ n ih =>
    intro hn
    rw [step n (by omega), ih (by omega), propagated_succ, propagated_succ,
      map_sub, map_smul, smul_add, neg_smul, neg_smul]
    abel

private theorem stage_comm (E : H →ₗ[ℝ] H) (j : Variant) (u : H) :
    stageFilter E j (E u) = E (stageFilter E j u) := by cases j <;> rfl

private theorem stage_force_filter (E : H →ₗ[ℝ] H) (j : Variant) (u : H) :
    stageFilter E j (forceFilter E j u) = E u := by cases j <;> rfl

/-- The input of the stage-error convolution consists of the nonlinear
difference and the scalar-error correction. The scalar `s` is the exact
value at the new node and `S` is the numerical scalar. -/
noncomputable def stageSource (E : H →ₗ[ℝ] H) (B : H →ₗ[ℝ] H →ₗ[ℝ] H) (j : Variant)
    (v u : H) (s S : ℝ) : H :=
  B (stageFilter E j v) (stageFilter E j v) - B (stageFilter E j u) (stageFilter E j u)
    + ((S - s) / s) • B (stageFilter E j v) (stageFilter E j v)

private theorem raw_error_identity (E : H →ₗ[ℝ] H) (B : H →ₗ[ℝ] H →ₗ[ℝ] H) (j : Variant)
    (v v' u u' : H) {τ δ s S₀ S : ℝ} (hs : s ≠ 0)
    (step : IsStep (E v) (force E (fun a b => B a b) v j) δ (τ / s) S₀ v' S) :
    v' - u' = E (v - u) - τ • forceFilter E j (stageSource E B j v u s S)
      - (u' - velocity (E u) (force E (fun a b => B a b) u j) τ 1) := by
  have hcoeff : τ / s * S = τ + τ * ((S - s) / s) := by
    field_simp [hs]
    ring
  rw [step.1, velocity, velocity, mul_one, hcoeff, force_eq_stage, force_eq_stage,
    stageSource, map_sub E, map_add, map_sub, map_smul, smul_add, smul_sub,
    smul_smul, add_smul]
  abel

/-- Both methods obey the same stage-error equation. Its inhomogeneity is
the filtered exact-input defect and the explicitly defined stage source. -/
theorem stage_error_equation (E : H →ₗ[ℝ] H) (B : H →ₗ[ℝ] H →ₗ[ℝ] H)
    (j : Variant) (v v' u u' : H) {τ δ s S₀ S : ℝ} (hs : s ≠ 0)
    (step : IsStep (E v) (force E (fun a b => B a b) v j) δ (τ / s) S₀ v' S) :
    stageFilter E j v' - stageFilter E j u' =
      E (stageFilter E j v - stageFilter E j u) - τ • E (stageSource E B j v u s S)
        - stageFilter E j (u' - velocity (E u) (force E (fun a b => B a b) u j) τ 1) := by
  have h := congrArg (stageFilter E j) (raw_error_identity E B j v v' u u' hs step)
  simpa only [map_sub, map_smul, stage_comm, stage_force_filter] using h

/-- Recover the raw LRIb nodal error from the previous stage error
using the unfiltered step defect and the explicit stage source. -/
theorem lrib_raw_error (E : H →ₗ[ℝ] H) (B : H →ₗ[ℝ] H →ₗ[ℝ] H)
    (v v' u u' : H) {τ δ s S₀ S : ℝ} (hs : s ≠ 0)
    (step : IsStep (E v) (force E (fun a b => B a b) v .b) δ (τ / s) S₀ v' S) :
    v' - u' = (E v - E u) - τ • stageSource E B .b v u s S
      - (u' - velocity (E u) (force E (fun a b => B a b) u .b) τ 1) := by
  simpa only [forceFilter, LinearMap.id_apply, map_sub] using
    raw_error_identity E B .b v v' u u' hs step

/-- The backward-difference defect of the exact exponential decay, after
multiplication by the time step, is at most `δ²` at every node. -/
theorem exact_scalar_backward_defect {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) :
    |sExact δ (n + 1) - sExact δ n + δ * sExact δ (n + 1)| ≤ δ ^ 2 := by
  have hs : sExact δ n = sExact δ (n + 1) * Real.exp δ := by
    simp only [sExact, ← Real.exp_add, Nat.cast_add, Nat.cast_one]
    congr 1
    ring
  have hs₁ : 0 < sExact δ (n + 1) := Real.exp_pos _
  have hs₀ : sExact δ n ≤ 1 := Real.exp_le_one_iff.mpr (by
    have hn : 0 ≤ (n : ℝ) := by positivity
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn) hδ)
  have h₁ := Real.add_one_le_exp δ
  have h₂ := Real.add_one_le_exp (-δ)
  rw [Real.exp_neg] at h₂
  have he₁ : Real.exp δ - 1 ≤ δ * Real.exp δ := by
    have h := mul_le_mul_of_nonneg_right h₂ (Real.exp_pos δ).le
    rw [inv_mul_cancel₀ (Real.exp_pos δ).ne'] at h
    nlinarith only [h]
  have he₂ : Real.exp δ - 1 - δ ≤ δ ^ 2 * Real.exp δ := by
    nlinarith only [he₁, mul_le_mul_of_nonneg_left he₁ hδ]
  have hsign : sExact δ (n + 1) - sExact δ n + δ * sExact δ (n + 1) ≤ 0 := by
    nlinarith only [hs, mul_le_mul_of_nonneg_left h₁ hs₁.le]
  rw [abs_of_nonpos hsign]
  have hbound := mul_le_mul_of_nonneg_left hs₀ (sq_nonneg δ)
  calc
    -(sExact δ (n + 1) - sExact δ n + δ * sExact δ (n + 1)) =
        sExact δ (n + 1) * (Real.exp δ - 1 - δ) := by rw [hs]; ring
    _ ≤ sExact δ (n + 1) * (δ ^ 2 * Real.exp δ) :=
      mul_le_mul_of_nonneg_left he₂ hs₁.le
    _ = δ ^ 2 * sExact δ n := by rw [hs]; ring
    _ ≤ δ ^ 2 := by simpa using hbound

private theorem inv_sExact_le {δ : ℝ} (n : ℕ) (hn : (n : ℝ) * δ ≤ 1) :
    (sExact δ n)⁻¹ ≤ Real.exp 1 := by
  rw [sExact, ← Real.exp_neg, neg_mul, neg_neg]
  exact Real.exp_le_exp.mpr hn

/-- The scalar error equation from subtracting the exact-input equation with
residual `ε` from the numerical update. Here `ε` includes the step factor. -/
theorem scalar_error_equation (w f fRef v u : H) {δ α S₀ S s₀ s ε : ℝ}
    (step : IsStep w f δ α S₀ v S)
    (defect : ε = s - s₀ + δ * s - α * ⟪fRef, u⟫) :
    (1 + δ) * (S - s) - (S₀ - s₀) =
      α * (⟪f, v - u⟫ + ⟪f - fRef, u⟫) - ε := by
  rw [inner_sub_left, inner_sub_right]
  linear_combination step.2 - defect.symm

/-- Analytic bounds for the finite-dimensional Galerkin stage dynamics.
`J` measures the fractional stage norm and `L` the energy norm. The
trilinear inequalities use the energy norm on the test factor, the
physical norm on one nonlinear factor, and the fractional norm on the other. -/
structure TemporalBounds (E J L : H →ₗ[ℝ] H) (B : H →ₗ[ℝ] H →ₗ[ℝ] H) where
  /-- A common constant for the embedding and convection inequalities. -/
  M : ℝ
  /-- The bounds are normalized with a constant at least one. -/
  one_le : 1 ≤ M
  /-- The single-step semigroup is an (L^2) contraction. -/
  contractive : ∀ z, ‖E z‖ ≤ ‖z‖
  /-- The single-step semigroup is self-adjoint. -/
  symmetric : ∀ a b, ⟪E a, b⟫ = ⟪a, E b⟫
  /-- The semigroup commutes with the stage norm operator. -/
  graph_commute : ∀ z, J (E z) = E (J z)
  /-- The fractional norm controls the physical norm. -/
  physical_embedding : ∀ z, ‖z‖ ≤ M * ‖J z‖
  /-- The fractional norm controls the energy norm. -/
  energy_embedding : ∀ z, ‖L z‖ ≤ M * ‖J z‖
  /-- The nonlinear force has a physical bound in terms of the stage norms. -/
  strong_convection : ∀ a b, ‖B a b‖ ≤ M * ‖J a‖ * ‖J b‖
  /-- Skew convection vanishes when its last two arguments agree. -/
  skew : ∀ a, ⟪B a a, a⟫ = 0
  /-- Trilinear test with the first nonlinear factor in the physical norm. -/
  weak_left : ∀ a b z, |⟪B a b, z⟫| ≤ M * ‖a‖ * ‖J b‖ * ‖L z‖
  /-- Trilinear test with the second nonlinear factor in the physical norm. -/
  weak_right : ∀ a b z, |⟪B a b, z⟫| ≤ M * ‖J a‖ * ‖b‖ * ‖L z‖

section Local
variable {E J L : H →ₗ[ℝ] H} {B : H →ₗ[ℝ] H →ₗ[ℝ] H}

private theorem norm_stage (D : TemporalBounds E J L B) (j : Variant) (u : H) :
    ‖J (stageFilter E j u)‖ ≤ ‖J u‖ := by
  cases j with
  | a => exact le_rfl
  | b => simpa only [stageFilter, D.graph_commute] using D.contractive (J u)

/-- The filter applied after convection is contractive for both placements. -/
theorem norm_forceFilter (D : TemporalBounds E J L B) (j : Variant) (f : H) :
    ‖forceFilter E j f‖ ≤ ‖f‖ := by
  cases j with
  | a => exact D.contractive f
  | b => exact le_rfl

private theorem bilinear_perturbation (B : H →ₗ[ℝ] H →ₗ[ℝ] H) (y z : H) :
    B y y - B z z = B (y - z) y + B z (y - z) := by
  simp only [map_sub, LinearMap.sub_apply]
  abel

private theorem convection_stage_bounds (D : TemporalBounds E J L B) (y z : H)
    (hy : ‖J y‖ ≤ 2 * D.M) (hz : ‖J z‖ ≤ D.M) :
    ‖B y y‖ ≤ 4 * D.M ^ 3 ∧
      ‖B y y - B z z‖ ≤ (3 * D.M ^ 2) * ‖J (y - z)‖ ∧
      ∀ q, |⟪B y y - B z z, q⟫| ≤ (3 * D.M ^ 2) * ‖y - z‖ * ‖L q‖ := by
  have hM : 0 ≤ D.M := zero_le_one.trans D.one_le
  refine ⟨?_, ?_, ?_⟩
  · calc
      ‖B y y‖ ≤ D.M * ‖J y‖ * ‖J y‖ := D.strong_convection y y
      _ ≤ D.M * (2 * D.M) * (2 * D.M) := by gcongr
      _ = 4 * D.M ^ 3 := by ring
  · rw [bilinear_perturbation]
    calc
      ‖B (y - z) y + B z (y - z)‖ ≤ ‖B (y - z) y‖ + ‖B z (y - z)‖ :=
        norm_add_le _ _
      _ ≤ D.M * ‖J (y - z)‖ * ‖J y‖ + D.M * ‖J z‖ * ‖J (y - z)‖ :=
        add_le_add (D.strong_convection _ _) (D.strong_convection _ _)
      _ ≤ D.M * ‖J (y - z)‖ * (2 * D.M) + D.M * D.M * ‖J (y - z)‖ := by gcongr
      _ = (3 * D.M ^ 2) * ‖J (y - z)‖ := by ring
  · intro q
    rw [bilinear_perturbation, inner_add_left]
    calc
      |⟪B (y - z) y, q⟫ + ⟪B z (y - z), q⟫| ≤
          |⟪B (y - z) y, q⟫| + |⟪B z (y - z), q⟫| := abs_add_le _ _
      _ ≤ D.M * ‖y - z‖ * ‖J y‖ * ‖L q‖ + D.M * ‖J z‖ * ‖y - z‖ * ‖L q‖ :=
        add_le_add (D.weak_left _ _ _) (D.weak_right _ _ _)
      _ ≤ D.M * ‖y - z‖ * (2 * D.M) * ‖L q‖ + D.M * D.M * ‖y - z‖ * ‖L q‖ := by gcongr
      _ = (3 * D.M ^ 2) * ‖y - z‖ * ‖L q‖ := by ring

private theorem reference_force_bound (D : TemporalBounds E J L B) (j : Variant)
    (u : H) (hu : ‖J u‖ ≤ D.M) :
    ‖force E (fun a b => B a b) u j‖ ≤ D.M ^ 3 := by
  have hM : 0 ≤ D.M := zero_le_one.trans D.one_le
  let z := stageFilter E j u
  have hz : ‖J z‖ ≤ D.M := (norm_stage D j u).trans hu
  rw [force_eq_stage]
  calc
    ‖forceFilter E j (B z z)‖ ≤ ‖B z z‖ := norm_forceFilter D _ _
    _ ≤ D.M * ‖J z‖ * ‖J z‖ := D.strong_convection z z
    _ ≤ D.M ^ 3 := by rw [pow_succ, pow_two]; gcongr

private theorem reference_increments (D : TemporalBounds E J L B) (u u' : H) {τ : ℝ}
    (hinc : ‖u' - u‖ + ‖E u - u‖ ≤ D.M * τ) :
    ‖E u' - u‖ ≤ D.M * τ ∧ ‖u' - E u‖ ≤ D.M * τ := by
  refine ⟨?_, ?_⟩
  · rw [show E u' - u = E (u' - u) + (E u - u) by rw [map_sub]; abel]
    exact (norm_add_le _ _).trans (add_le_add_right (D.contractive _) _ |>.trans hinc)
  · rw [show u' - E u = (u' - u) - (E u - u) by abel]
    exact (norm_sub_le _ _).trans hinc

private theorem reference_pair_small (D : TemporalBounds E J L B) (j : Variant)
    (u u' : H) {τ : ℝ} (hu : ‖J u‖ ≤ D.M)
    (hinc : ‖u' - u‖ + ‖E u - u‖ ≤ D.M * τ) :
    |⟪force E (fun a b => B a b) u j, u'⟫| ≤ D.M ^ 4 * τ := by
  have hM : 0 ≤ D.M := zero_le_one.trans D.one_le
  have hbound := reference_force_bound D j u hu
  obtain ⟨h₁, h₂⟩ := reference_increments D u u' hinc
  cases j with
  | a =>
    change |⟪E (B u u), u'⟫| ≤ _
    rw [D.symmetric, ← show ⟪B u u, E u' - u⟫ = ⟪B u u, E u'⟫ by
      rw [inner_sub_right, D.skew, sub_zero]]
    calc
      |⟪B u u, E u' - u⟫| ≤ ‖B u u‖ * ‖E u' - u‖ := abs_real_inner_le_norm _ _
      _ ≤ D.M ^ 3 * (D.M * τ) := by
        have : ‖B u u‖ ≤ D.M ^ 3 := by
          calc
            ‖B u u‖ ≤ D.M * ‖J u‖ * ‖J u‖ := D.strong_convection u u
            _ ≤ D.M ^ 3 := by rw [pow_succ, pow_two]; gcongr
        gcongr
      _ = _ := by ring
  | b =>
    change |⟪B (E u) (E u), u'⟫| ≤ _
    change ‖B (E u) (E u)‖ ≤ _ at hbound
    rw [← show ⟪B (E u) (E u), u' - E u⟫ = ⟪B (E u) (E u), u'⟫ by
      rw [inner_sub_right, D.skew, sub_zero]]
    calc
      |⟪B (E u) (E u), u' - E u⟫| ≤ ‖B (E u) (E u)‖ * ‖u' - E u‖ :=
        abs_real_inner_le_norm _ _
      _ ≤ D.M ^ 3 * (D.M * τ) := by gcongr
      _ = _ := by ring

private theorem raw_reference_defect_bound (D : TemporalBounds E J L B) (j : Variant)
    (u u' : H) {τ : ℝ} (hτ : 0 ≤ τ) (hu : ‖J u‖ ≤ D.M)
    (hinc : ‖u' - u‖ + ‖E u - u‖ ≤ D.M * τ) :
    ‖u' - velocity (E u) (force E (fun a b => B a b) u j) τ 1‖ ≤
      (D.M + D.M ^ 3) * τ := by
  let f := force E (fun a b => B a b) u j
  have hraw : u' - velocity (E u) f τ 1 = (u' - E u) + τ • f := by
    rw [velocity, mul_one]
    abel
  change ‖u' - velocity (E u) f τ 1‖ ≤ _
  rw [hraw]
  calc
    ‖(u' - E u) + τ • f‖ ≤ ‖u' - E u‖ + ‖τ • f‖ := norm_add_le _ _
    _ ≤ D.M * τ + τ * D.M ^ 3 := by
      rw [norm_smul, Real.norm_of_nonneg hτ]
      exact add_le_add (reference_increments D u u' hinc).2
        (mul_le_mul_of_nonneg_left (reference_force_bound D j u hu) hτ)
    _ = _ := by ring

/-- The exact-input scalar defect after multiplication by the step.
The constant follows from the backward difference and the skew-force
pairing at the new exact node, using only (L^2) increments. -/
theorem scalar_reference_defect_bound (D : TemporalBounds E J L B) (j : Variant)
    (u u' : H) (i : ℕ) {τ κ : ℝ} (hτ : 0 ≤ τ) (hκ : 0 ≤ κ)
    (horizon : ((i + 1 : ℕ) : ℝ) * (τ * κ) ≤ 1)
    (hu : ‖J u‖ ≤ D.M) (hinc : ‖u' - u‖ + ‖E u - u‖ ≤ D.M * τ) :
    |sExact (τ * κ) (i + 1) - sExact (τ * κ) i + (τ * κ) * sExact (τ * κ) (i + 1)
      - (τ / sExact (τ * κ) (i + 1)) * ⟪force E (fun a b => B a b) u j, u'⟫| ≤
      (κ ^ 2 + Real.exp 1 * D.M ^ 4) * τ ^ 2 := by
  let s := sExact (τ * κ) (i + 1)
  let f := force E (fun a b => B a b) u j
  have hs : 0 < s := Real.exp_pos _
  have ha : τ / s ≤ Real.exp 1 * τ := by
    rw [div_eq_mul_inv, mul_comm (Real.exp 1)]
    exact mul_le_mul_of_nonneg_left (inv_sExact_le (i + 1) horizon) hτ
  change |(s - sExact (τ * κ) i + (τ * κ) * s) - (τ / s) * ⟪f, u'⟫| ≤ _
  calc
    |(s - sExact (τ * κ) i + (τ * κ) * s) - (τ / s) * ⟪f, u'⟫| ≤
        |s - sExact (τ * κ) i + (τ * κ) * s| + |(τ / s) * ⟪f, u'⟫| :=
      abs_sub _ _
    _ ≤ (τ * κ) ^ 2 + (Real.exp 1 * τ) * (D.M ^ 4 * τ) := by
      rw [abs_mul, abs_of_nonneg (div_nonneg hτ hs.le)]
      exact add_le_add (exact_scalar_backward_defect (mul_nonneg hτ hκ) i)
        (mul_le_mul ha (reference_pair_small D j u u' hu hinc)
          (abs_nonneg _) (by positivity))
    _ = _ := by ring

/-- The unit graph-norm error ball and a bounded reference graph norm
give uniform bounds on the numerical and reference stages. -/
theorem provisional_bounds (D : TemporalBounds E J L B) (j : Variant) (v u : H)
    (hu : ‖J u‖ ≤ D.M) (hx : ‖J (stageFilter E j v - stageFilter E j u)‖ ≤ 1) :
    ‖J (stageFilter E j v)‖ ≤ 2 * D.M ∧ ‖J (stageFilter E j u)‖ ≤ D.M := by
  let y := stageFilter E j v
  let z := stageFilter E j u
  have hz : ‖J z‖ ≤ D.M := (norm_stage D j u).trans hu
  have hy : ‖J y‖ ≤ ‖J (y - z)‖ + ‖J z‖ := by
    rw [show J y = J (y - z) + J z by rw [map_sub]; abel]
    exact norm_add_le _ _
  exact ⟨by linarith only [hy, hx, hz, D.one_le], hz⟩

private theorem stage_force_difference (E : H →ₗ[ℝ] H) (B : H →ₗ[ℝ] H →ₗ[ℝ] H)
    (j : Variant) (v u : H) :
    force E (fun a b => B a b) v j - force E (fun a b => B a b) u j =
      forceFilter E j (B (stageFilter E j v) (stageFilter E j v) -
        B (stageFilter E j u) (stageFilter E j u)) := by
  rw [force_eq_stage, force_eq_stage, map_sub]

private theorem previous_stage_error (D : TemporalBounds E J L B) (j : Variant) (v u : H) :
    ‖E (v - u)‖ ≤ ‖stageFilter E j v - stageFilter E j u‖ := by
  cases j with
  | a => exact D.contractive _
  | b => simp only [stageFilter, map_sub, le_refl]

/-- Test the force difference against the next exact velocity and bound
the pairing by the previous physical stage error. A unit stage-error
ball and uniform reference graph norms bound the other factors. -/
theorem scalar_pair_difference (D : TemporalBounds E J L B) (j : Variant)
    (v u u' : H) (hu : ‖J u‖ ≤ D.M) (hu' : ‖J u'‖ ≤ D.M)
    (hx : ‖J (stageFilter E j v - stageFilter E j u)‖ ≤ 1) :
    |⟪force E (fun a b => B a b) v j - force E (fun a b => B a b) u j, u'⟫| ≤
      (3 * D.M ^ 4) * ‖stageFilter E j v - stageFilter E j u‖ := by
  obtain ⟨hy, hz⟩ := provisional_bounds D j v u hu hx
  have h := (convection_stage_bounds D (stageFilter E j v) (stageFilter E j u) hy hz).2.2
  have hM : 0 ≤ D.M := zero_le_one.trans D.one_le
  have hL (z : H) (hz' : ‖J z‖ ≤ D.M) : ‖L z‖ ≤ D.M ^ 2 := by
    exact (D.energy_embedding z).trans (by rw [pow_two]; exact mul_le_mul_of_nonneg_left hz' hM)
  have hq (z : H) (hz' : ‖J z‖ ≤ D.M) :=
    (h z).trans (show (3 * D.M ^ 2) * ‖stageFilter E j v - stageFilter E j u‖ * ‖L z‖ ≤
      (3 * D.M ^ 4) * ‖stageFilter E j v - stageFilter E j u‖ by
      calc
        _ ≤ (3 * D.M ^ 2) * ‖stageFilter E j v - stageFilter E j u‖ * D.M ^ 2 :=
          mul_le_mul_of_nonneg_left (hL z hz') (by positivity)
        _ = _ := by ring)
  rw [stage_force_difference E B]
  cases j with
  | a =>
    simp only [forceFilter, D.symmetric]
    exact hq (E u') ((norm_stage D .b u').trans hu')
  | b => exact hq u' hu'

/-- A data-dependent coefficient for the scalar error recurrence. The terms
account for force size, nonlinear differences, local velocity defects, and
the backward difference of the exponential. -/
noncomputable def scalarErrorConstant (M κ : ℝ) : ℝ :=
  1 + κ ^ 2 + Real.exp 1 *
    (M ^ 4 + 4 * M ^ 3 + 3 * M ^ 4 + (4 * M ^ 3) * (3 * M ^ 2 + (M + M ^ 3)))

private theorem scalarErrorConstant_nonneg {M κ : ℝ} (hM : 0 ≤ M) :
    0 ≤ scalarErrorConstant M κ := by
  unfold scalarErrorConstant
  positivity

/-- The scalar step error is bounded by its old value, the previous physical
stage error, and a quadratic local term. The denominator is obtained by
substituting the raw velocity error into the subtracted scalar equation. -/
theorem scalar_error_bound (D : TemporalBounds E J L B) (j : Variant)
    (v v' u u' : H) (S₀ S : ℝ) (i : ℕ) {τ κ : ℝ}
    (hτ : 0 ≤ τ) (hκ : 0 ≤ κ)
    (horizon : ((i + 1 : ℕ) : ℝ) * (τ * κ) ≤ 1)
    (hu : ‖J u‖ ≤ D.M) (hu' : ‖J u'‖ ≤ D.M)
    (hinc : ‖u' - u‖ + ‖E u - u‖ ≤ D.M * τ)
    (hx : ‖J (stageFilter E j v - stageFilter E j u)‖ ≤ 1)
    (step : IsStep (E v) (force E (fun a b => B a b) v j) (τ * κ)
      (τ / sExact (τ * κ) (i + 1)) S₀ v' S) :
    |S - sExact (τ * κ) (i + 1)| ≤ |S₀ - sExact (τ * κ) i| +
      scalarErrorConstant D.M κ * τ * (‖stageFilter E j v - stageFilter E j u‖ + τ) := by
  let s := sExact (τ * κ) (i + 1)
  let s₀ := sExact (τ * κ) i
  let α := τ / s
  let δ := τ * κ
  let f := force E (fun a b => B a b) v j
  let f₀ := force E (fun a b => B a b) u j
  let R := u' - velocity (E u) f₀ τ 1
  let ε := s - s₀ + δ * s - α * ⟪f₀, u'⟫
  let x := stageFilter E j v - stageFilter E j u
  let η := S - s
  let η₀ := S₀ - s₀
  let F := 4 * D.M ^ 3
  let G := 3 * D.M ^ 2
  let P := 3 * D.M ^ 4
  let R₀ := D.M + D.M ^ 3
  let A := Real.exp 1
  let W := ⟪f, E (v - u)⟫ - τ * ⟪f, f - f₀⟫ - ⟪f, R⟫ + ⟪f - f₀, u'⟫
  have hM : 0 ≤ D.M := zero_le_one.trans D.one_le
  have hF : 0 ≤ F := by positivity
  have hG : 0 ≤ G := by positivity
  have hP : 0 ≤ P := by positivity
  have hR₀ : 0 ≤ R₀ := by positivity
  have hA : 0 ≤ A := (Real.exp_pos _).le
  have hs : 0 < s := Real.exp_pos _
  have hα : 0 ≤ α := div_nonneg hτ hs.le
  have hα' : α ≤ A * τ := by
    dsimp [α, A]
    rw [div_eq_mul_inv, mul_comm (Real.exp 1)]
    exact mul_le_mul_of_nonneg_left (inv_sExact_le (i + 1) horizon) hτ
  have hδ : 0 ≤ δ := mul_nonneg hτ hκ
  have hv : v' - u' = E (v - u) - τ • (f - f₀) - (α * η) • f - R := by
    change IsStep (E v) f δ α S₀ v' S at step
    have hc : α * S = τ + α * η := by
      dsimp [α, η]
      field_simp [hs.ne']
      ring
    rw [step.1, velocity, hc, add_smul, map_sub, smul_sub]
    dsimp only [R, velocity]
    simp only [mul_one]
    abel
  have he := scalar_error_equation (E v) f f₀ v' u' step (show ε = _ from rfl)
  change (1 + δ) * η - η₀ = α * (⟪f, v' - u'⟫ + ⟪f - f₀, u'⟫) - ε at he
  rw [hv, inner_sub_right, inner_sub_right, inner_sub_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at he
  have helim : denominator f δ α * η = η₀ + α * W - ε := by
    dsimp only [denominator, W]
    linear_combination he
  have hden : 1 ≤ denominator f δ α := one_le_denominator f hδ
  have herr : |η| ≤ |η₀| + α * |W| + |ε| := by
    have h := congrArg abs helim
    rw [abs_mul, abs_of_nonneg (zero_le_one.trans hden)] at h
    calc
      |η| ≤ denominator f δ α * |η| := le_mul_of_one_le_left (abs_nonneg _) hden
      _ = |η₀ + α * W - ε| := h
      _ ≤ |η₀ + α * W| + |ε| := abs_sub _ _
      _ ≤ |η₀| + α * |W| + |ε| := by
        have h := abs_add_le η₀ (α * W)
        rw [abs_mul, abs_of_nonneg hα] at h
        exact add_le_add_right h _
  obtain ⟨hy, hz⟩ := provisional_bounds D j v u hu hx
  obtain ⟨hconv, hdiff, _⟩ := convection_stage_bounds D
    (stageFilter E j v) (stageFilter E j u) hy hz
  have hf : ‖f‖ ≤ F := by
    dsimp only [f]
    rw [force_eq_stage]
    exact (norm_forceFilter D _ _).trans hconv
  have hd : ‖f - f₀‖ ≤ G := by
    dsimp only [f, f₀]
    rw [stage_force_difference E B]
    exact ((norm_forceFilter D _ _).trans hdiff).trans
      (mul_le_of_le_one_right hG hx)
  have hR : ‖R‖ ≤ R₀ * τ := raw_reference_defect_bound D j u u' hτ hu hinc
  have h₁ : |⟪f, E (v - u)⟫| ≤ F * ‖x‖ :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul hf (previous_stage_error D j v u) (norm_nonneg _) hF)
  have h₂ : |⟪f, f - f₀⟫| ≤ F * G :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hf hd (norm_nonneg _) hF)
  have h₃ : |⟪f, R⟫| ≤ F * (R₀ * τ) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hf hR (norm_nonneg _) hF)
  have h₄ : |⟪f - f₀, u'⟫| ≤ P * ‖x‖ := scalar_pair_difference D j v u u' hu hu' hx
  have hW : |W| ≤ (F + P) * ‖x‖ + F * (G + R₀) * τ := by
    calc
      |W| ≤ |⟪f, E (v - u)⟫ - τ * ⟪f, f - f₀⟫ - ⟪f, R⟫| + |⟪f - f₀, u'⟫| := abs_add_le _ _
      _ ≤ |⟪f, E (v - u)⟫ - τ * ⟪f, f - f₀⟫| + |⟪f, R⟫| + |⟪f - f₀, u'⟫| :=
        add_le_add_right (abs_sub _ _) _
      _ ≤ |⟪f, E (v - u)⟫| + τ * |⟪f, f - f₀⟫| + |⟪f, R⟫| + |⟪f - f₀, u'⟫| := by
        have hh := abs_sub ⟪f, E (v - u)⟫ (τ * ⟪f, f - f₀⟫)
        rw [abs_mul, abs_of_nonneg hτ] at hh
        linarith only [hh]
      _ ≤ F * ‖x‖ + τ * (F * G) + F * (R₀ * τ) + P * ‖x‖ :=
        add_le_add (add_le_add (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ hτ)) h₃) h₄
      _ = _ := by ring
  have hε : |ε| ≤ (κ ^ 2 + A * D.M ^ 4) * τ ^ 2 :=
    scalar_reference_defect_bound D j u u' i hτ hκ horizon hu hinc
  calc
    |η| ≤ |η₀| + α * |W| + |ε| := herr
    _ ≤ |η₀| + (A * τ) * ((F + P) * ‖x‖ + F * (G + R₀) * τ) +
        (κ ^ 2 + A * D.M ^ 4) * τ ^ 2 :=
      add_le_add (add_le_add_left (mul_le_mul hα' hW (abs_nonneg _) (mul_nonneg hA hτ)) _) hε
    _ ≤ |η₀| + scalarErrorConstant D.M κ * τ * (‖x‖ + τ) := by
      dsimp only [scalarErrorConstant]
      change _ ≤ |η₀| + (1 + κ ^ 2 + A * (D.M ^ 4 + F + P + F * (G + R₀)))
        * τ * (‖x‖ + τ)
      have hrest : 0 ≤ (1 + κ ^ 2 + A * (D.M ^ 4 + F * (G + R₀))) * τ * ‖x‖ +
        (1 + A * (F + P)) * τ ^ 2 := by positivity
      linarith only [hrest]

private theorem pow_contractive (D : TemporalBounds E J L B) (m : ℕ) (q : H) :
    ‖(E ^ m) q‖ ≤ ‖q‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact (D.contractive _).trans ih

private theorem pow_symmetric (D : TemporalBounds E J L B) (m : ℕ) (a b : H) :
    ⟪(E ^ m) a, b⟫ = ⟪a, (E ^ m) b⟫ := by
  induction m generalizing a b with
  | zero => simp
  | succ m ih =>
    calc
      ⟪(E ^ (m + 1)) a, b⟫ = ⟪E ((E ^ m) a), b⟫ := by rw [pow_succ', Module.End.mul_apply]
      _ = ⟪(E ^ m) a, E b⟫ := D.symmetric _ _
      _ = ⟪a, (E ^ m) (E b)⟫ := ih a (E b)
      _ = ⟪a, (E ^ (m + 1)) b⟫ := by rw [pow_succ, Module.End.mul_apply]

private theorem norm_bound_from_self_test (v : H) {C : ℝ} (hC : 0 ≤ C)
    (hv : |⟪v, v⟫| ≤ C * ‖v‖) :
    ‖v‖ ≤ C := by
  by_cases hz : v = 0
  · simpa [hz] using hC
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), pow_two] at hv
  exact le_of_mul_le_mul_right hv (norm_pos_iff.mpr hz)

private theorem source_bound (D : TemporalBounds E J L B) (j : Variant) (v u : H)
    {s S : ℝ} (hs : 0 < s) (hinv : s⁻¹ ≤ Real.exp 1)
    (hu : ‖J u‖ ≤ D.M) (hx : ‖J (stageFilter E j v - stageFilter E j u)‖ ≤ 1) :
    ‖stageSource E B j v u s S‖ ≤
      (3 * D.M ^ 2) * ‖J (stageFilter E j v - stageFilter E j u)‖ +
      (4 * Real.exp 1 * D.M ^ 3) * |S - s| := by
  obtain ⟨hy, hz⟩ := provisional_bounds D j v u hu hx
  obtain ⟨hf, hd, _⟩ := convection_stage_bounds D
    (stageFilter E j v) (stageFilter E j u) hy hz
  let f := B (stageFilter E j v) (stageFilter E j v)
  let f₀ := B (stageFilter E j u) (stageFilter E j u)
  have hM : 0 ≤ D.M := zero_le_one.trans D.one_le
  have hc : |(S - s) / s| ≤ Real.exp 1 * |S - s| := by
    rw [div_eq_mul_inv, abs_mul, abs_of_nonneg (inv_nonneg.mpr hs.le), mul_comm (Real.exp 1)]
    exact mul_le_mul_of_nonneg_left hinv (abs_nonneg _)
  calc
    ‖stageSource E B j v u s S‖ ≤ ‖f - f₀‖ + ‖((S - s) / s) • f‖ := norm_add_le _ _
    _ ≤ (3 * D.M ^ 2) * ‖J (stageFilter E j v - stageFilter E j u)‖ +
        (Real.exp 1 * |S - s|) * (4 * D.M ^ 3) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact add_le_add hd (mul_le_mul hc hf (norm_nonneg _) (by positivity))
    _ = _ := by ring

private theorem dual_smoothed_difference (D : TemporalBounds E J L B) (j : Variant)
    (v u : H) (m : ℕ) {P : ℝ} (hP : 0 ≤ P)
    (hL : ∀ z, ‖L ((E ^ m) z)‖ ≤ P * ‖z‖)
    (hu : ‖J u‖ ≤ D.M) (hx : ‖J (stageFilter E j v - stageFilter E j u)‖ ≤ 1) :
    ‖(E ^ m) (B (stageFilter E j v) (stageFilter E j v) -
      B (stageFilter E j u) (stageFilter E j u))‖ ≤
      (3 * D.M ^ 2) * P * ‖stageFilter E j v - stageFilter E j u‖ := by
  obtain ⟨hy, hz⟩ := provisional_bounds D j v u hu hx
  obtain ⟨_, _, hp⟩ := convection_stage_bounds D (stageFilter E j v) (stageFilter E j u) hy hz
  let f := B (stageFilter E j v) (stageFilter E j v) - B (stageFilter E j u) (stageFilter E j u)
  have hM : 0 ≤ D.M := zero_le_one.trans D.one_le
  apply norm_bound_from_self_test _ (by positivity)
  rw [pow_symmetric D]
  calc
    |⟪f, (E ^ m) ((E ^ m) f)⟫| ≤
        (3 * D.M ^ 2) * ‖stageFilter E j v - stageFilter E j u‖ *
          ‖L ((E ^ m) ((E ^ m) f))‖ := hp _
    _ ≤ (3 * D.M ^ 2) * ‖stageFilter E j v - stageFilter E j u‖ *
        (P * ‖(E ^ m) f‖) := mul_le_mul_of_nonneg_left (hL _) (by positivity)
    _ = _ := by ring

private theorem source_smoothed_bound (D : TemporalBounds E J L B) (j : Variant)
    (v u : H) (m : ℕ) {s S P : ℝ} (hs : 0 < s) (hinv : s⁻¹ ≤ Real.exp 1)
    (hP : 0 ≤ P) (hL : ∀ z, ‖L ((E ^ m) z)‖ ≤ P * ‖z‖)
    (hu : ‖J u‖ ≤ D.M) (hx : ‖J (stageFilter E j v - stageFilter E j u)‖ ≤ 1) :
    ‖(E ^ m) (stageSource E B j v u s S)‖ ≤
      (3 * D.M ^ 2) * P * ‖stageFilter E j v - stageFilter E j u‖ +
      (4 * Real.exp 1 * D.M ^ 3) * |S - s| := by
  obtain ⟨hy, hz⟩ := provisional_bounds D j v u hu hx
  obtain ⟨hf, _, _⟩ := convection_stage_bounds D
    (stageFilter E j v) (stageFilter E j u) hy hz
  have hM : 0 ≤ D.M := zero_le_one.trans D.one_le
  let f := B (stageFilter E j v) (stageFilter E j v)
  let f₀ := B (stageFilter E j u) (stageFilter E j u)
  have hc : |(S - s) / s| ≤ Real.exp 1 * |S - s| := by
    rw [div_eq_mul_inv, abs_mul, abs_of_nonneg (inv_nonneg.mpr hs.le), mul_comm (Real.exp 1)]
    exact mul_le_mul_of_nonneg_left hinv (abs_nonneg _)
  have hE : ‖(E ^ m) f‖ ≤ 4 * D.M ^ 3 := (pow_contractive D m f).trans hf
  rw [stageSource, map_add, map_smul]
  calc
    ‖(E ^ m) (f - f₀) + ((S - s) / s) • (E ^ m) f‖ ≤
        ‖(E ^ m) (f - f₀)‖ + ‖((S - s) / s) • (E ^ m) f‖ := norm_add_le _ _
    _ ≤ (3 * D.M ^ 2) * P * ‖stageFilter E j v - stageFilter E j u‖ +
          (Real.exp 1 * |S - s|) * (4 * D.M ^ 3) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact add_le_add (dual_smoothed_difference D j v u m hP hL hu hx)
        (mul_le_mul hc hE (norm_nonneg _) (by positivity))
    _ = _ := by ring

end Local

/-- A nodal velocity error measured at the convection stage of the chosen method. -/
def stageError (E : H →ₗ[ℝ] H) (j : Variant) (v U : ℕ → H) (n : ℕ) : H :=
  stageFilter E j (v n) - stageFilter E j (U n)

/-- Error in the numerical scalar `S` from the exact exponential value. -/
noncomputable def savError (δ : ℝ) (S : ℕ → ℝ) (n : ℕ) : ℝ :=
  S n - sExact δ n

/-- The numerical trajectory follows the raw velocity and scalar equations
with the exact exponential normalization at every step through node `N`. -/
def IsTrajectory (E : H →ₗ[ℝ] H) (B : H →ₗ[ℝ] H →ₗ[ℝ] H) (j : Variant)
    (v : ℕ → H) (S : ℕ → ℝ) (N : ℕ) (τ δ : ℝ) : Prop :=
  ∀ i < N, IsStep (E (v i)) (force E (fun a b => B a b) (v i) j)
    δ (τ / sExact δ (i + 1)) (S i) (v (i + 1)) (S (i + 1))

/-- The accumulated reference defect in the stage equation, including the
extra filter for LRIb. -/
noncomputable def stageDefectHistory (E : H →ₗ[ℝ] H) (B : H →ₗ[ℝ] H →ₗ[ℝ] H) (j : Variant)
    (U : ℕ → H) (τ : ℝ) (n : ℕ) : H :=
  propagated E (fun i => stageFilter E j (velocityDefect E B j τ U i)) n

/-- The exact mild stage error equation for an initialized numerical
trajectory, including the accumulated nonlinear and reference sources. -/
theorem stage_error_history (E : H →ₗ[ℝ] H) (B : H →ₗ[ℝ] H →ₗ[ℝ] H) (j : Variant)
    (v U : ℕ → H) (S : ℕ → ℝ) (N : ℕ) (τ δ : ℝ)
    (h0 : v 0 = U 0) (steps : IsTrajectory E B j v S N τ δ) :
    ∀ n ≤ N, stageError E j v U n = -τ • propagated E
      (fun i => E (stageSource E B j (v i) (U i) (sExact δ (i + 1)) (S (i + 1)))) n
      - stageDefectHistory E B j U τ n := by
  exact propagated_error E E τ (stageError E j v U) _ _ N (by simp [stageError, h0])
    fun i hi => stage_error_equation E B j _ _ _ _ (Real.exp_pos _).ne' (steps i hi)

private theorem propagated_norm_bound (E J : H →ₗ[ℝ] H)
    (g r x : ℕ → H) (n : ℕ) {τ : ℝ} (hτ : 0 ≤ τ)
    (hx : x n = -τ • propagated E (fun i => E (g i)) n - r n) :
    ‖J (x n)‖ ≤ ‖J (r n)‖ + ∑ i ∈ range n, τ * ‖J ((E ^ (n - i)) (g i))‖ := by
  rw [hx, map_sub, map_smul, neg_smul]
  rw [show -(τ • J (propagated E (fun i => E (g i)) n)) - J (r n) =
    -(τ • J (propagated E (fun i => E (g i)) n) + J (r n)) by abel, norm_neg]
  calc
    ‖τ • J (propagated E (fun i => E (g i)) n) + J (r n)‖ ≤
        ‖τ • J (propagated E (fun i => E (g i)) n)‖ + ‖J (r n)‖ :=
      norm_add_le _ _
    _ = ‖J (r n)‖ + τ * ‖∑ i ∈ range n, J ((E ^ (n - 1 - i)) (E (g i)))‖ := by
      rw [propagated, map_sum, norm_smul, Real.norm_of_nonneg hτ, add_comm]
    _ ≤ ‖J (r n)‖ + τ * ∑ i ∈ range n, ‖J ((E ^ (n - 1 - i)) (E (g i)))‖ :=
      add_le_add_left (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hτ) _
    _ = _ := by
      rw [mul_sum]
      congr 1
      apply sum_congr rfl
      intro i hi
      have heq : n - i = (n - 1 - i) + 1 := by
        have := mem_range.mp hi
        omega
      rw [heq, pow_succ, Module.End.mul_apply]

private noncomputable def lagPower (τ β : ℝ) (n i : ℕ) : ℝ :=
  (((n - i : ℕ) : ℝ) * τ) ^ (-β)

private theorem lag_dominates_const {τ β T : ℝ} {n i : ℕ} (hτ : 0 < τ) (hβ : 0 ≤ β)
    (hT : (n : ℝ) * τ ≤ T) (hi : i < n) :
    1 ≤ T ^ β * lagPower τ β n i := by
  let t : ℝ := ((n - i : ℕ) : ℝ) * τ
  have ht : 0 < t := mul_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hi)) hτ
  have htT : t ≤ T := (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.sub_le _ _)) hτ.le).trans hT
  have hTpos := ht.trans_le htT
  calc
    1 = T ^ β * T ^ (-β) := by rw [← Real.rpow_add hTpos, add_neg_cancel, Real.rpow_zero]
    _ ≤ T ^ β * lagPower τ β n i := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos ht htT (neg_nonpos.mpr hβ))
      (Real.rpow_nonneg hTpos.le β)

private theorem scalar_history_sum (X η : ℕ → ℝ) (n : ℕ) (C τ : ℝ)
    (hη₀ : η 0 = 0)
    (step : ∀ i < n, η (i + 1) ≤ η i + C * τ * (X i + τ)) :
    η n ≤ ∑ i ∈ range n, C * τ * (X i + τ) := by
  induction n with
  | zero => simp [hη₀]
  | succ n ih =>
    rw [sum_range_succ]
    exact (step n (Nat.lt_succ_self n)).trans
      (add_le_add_right (ih fun i hi => step i (Nat.lt_succ_of_lt hi)) _)

private theorem combined_stage_scalar (X η : ℕ → ℝ) (n : ℕ) {τ T β Cs Cv A : ℝ}
    (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hβ : 0 ≤ β) (hT : (n : ℝ) * τ ≤ T)
    (hCs : 0 ≤ Cs) (hCv : 0 ≤ Cv) (hX : ∀ i, 0 ≤ X i) (hη : ∀ i, 0 ≤ η i)
    (hη₀ : η 0 = 0)
    (scalar : ∀ i < n, η (i + 1) ≤ η i + Cs * τ * (X i + τ))
    (stage : X n ≤ A + ∑ i ∈ range n, (Cv * τ) * lagPower τ β n i * (X i + η (i + 1))) :
    X n + η n + τ ≤ A + τ + ∑ l ∈ range n,
      weakSingularKernel τ (Cv * (1 + Cs) + Cs * T ^ β) β l *
        (X (n - 1 - l) + η (n - 1 - l) + τ) := by
  let Z := fun i => X i + η i + τ
  have hz (i : ℕ) : 0 ≤ Z i := add_nonneg (add_nonneg (hX i) (hη i)) hτ.le
  have ht₁ (i : ℕ) (hi : i < n) : X i + η (i + 1) ≤ (1 + Cs) * Z i := by
    have h₁ : Cs * τ * (X i + τ) ≤ Cs * (X i + τ) := by
      calc
        _ ≤ Cs * 1 * (X i + τ) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hτ₁ hCs) (add_nonneg (hX i) hτ.le)
        _ = _ := by rw [mul_one]
    have h₂ : Cs * (X i + τ) ≤ Cs * Z i := by
      apply mul_le_mul_of_nonneg_left _ hCs
      dsimp [Z]
      linarith only [hη i]
    dsimp only [Z] at *
    nlinarith only [scalar i hi, h₁, h₂, hτ.le]
  have stage' :
      X n ≤ A + ∑ i ∈ range n, (Cv * τ) * lagPower τ β n i * ((1 + Cs) * Z i) := by
    apply stage.trans
    apply add_le_add_left
    apply sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_left (ht₁ i (mem_range.mp hi))
      (mul_nonneg (mul_nonneg hCv hτ.le) (Real.rpow_nonneg (by positivity) _))
  have scalar' : η n ≤ ∑ i ∈ range n, (Cs * τ) * (T ^ β * lagPower τ β n i) * Z i := by
    apply (scalar_history_sum X η n Cs τ hη₀ scalar).trans
    apply sum_le_sum
    intro i hi
    have h₁ : X i + τ ≤ Z i := by dsimp [Z]; linarith only [hη i]
    have h₂ := mul_le_mul_of_nonneg_right (lag_dominates_const hτ hβ hT (mem_range.mp hi)) (hz i)
    calc
      _ ≤ (Cs * τ) * ((T ^ β * lagPower τ β n i) * Z i) :=
        mul_le_mul_of_nonneg_left (h₁.trans (by simpa only [one_mul] using h₂))
          (mul_nonneg hCs hτ.le)
      _ = _ := by ring
  change X n + η n + τ ≤ A + τ + ∑ l ∈ range n,
    weakSingularKernel τ (Cv * (1 + Cs) + Cs * T ^ β) β l * Z (n - 1 - l)
  rw [weak_singular_history_reflect]
  have hsum :
      (∑ i ∈ range n, (Cv * τ) * lagPower τ β n i * ((1 + Cs) * Z i)) +
        (∑ i ∈ range n, (Cs * τ) * (T ^ β * lagPower τ β n i) * Z i) =
        ∑ i ∈ range n, ((Cv * (1 + Cs) + Cs * T ^ β) * τ) * lagPower τ β n i * Z i := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro _ _
    ring
  change X n + η n + τ ≤ A + τ +
    ∑ i ∈ range n, ((Cv * (1 + Cs) + Cs * T ^ β) * τ) * lagPower τ β n i * Z i
  linarith only [stage', scalar', hsum]

private noncomputable def coarseVelocityConst (M : ℝ) : ℝ :=
  3 * M ^ 3 + 4 * Real.exp 1 * M ^ 4

private noncomputable def refinedVelocityConst (M T : ℝ) : ℝ :=
  3 * M ^ 3 + 4 * Real.exp 1 * M ^ 3 * T ^ (1 / 2 : ℝ)

section Passes
variable {E J L : H →ₗ[ℝ] H} {B : H →ₗ[ℝ] H →ₗ[ℝ] H}

/-! The common stage is compared with the unfiltered reference at the same node. -/

/-- Applying the convection-stage filter to the numerical velocity update
gives the same recursion in both SAV variants. -/
theorem common_stage_step (E : H →ₗ[ℝ] H) (B : H →ₗ[ℝ] H →ₗ[ℝ] H)
    (j : Variant) (v v' : H) {τ δ s S₀ S : ℝ}
    (step : IsStep (E v) (force E (fun a b => B a b) v j) δ (τ / s) S₀ v' S) :
    stageFilter E j v' =
      E (stageFilter E j v) - (τ / s * S) • E (B (stageFilter E j v) (stageFilter E j v)) := by
  rw [step.1, velocity, force_eq_stage, map_sub, map_smul, stage_comm, stage_force_filter]

/-- Recovery of the unfiltered LRIb node relative to the unfiltered
reference. The term `u - u'` includes the Stokes increment of the reference. -/
theorem lrib_raw_error_unfiltered (E : H →ₗ[ℝ] H) (B : H →ₗ[ℝ] H →ₗ[ℝ] H)
    (v v' u u' : H) {τ δ s S₀ S : ℝ}
    (step : IsStep (E v) (force E (fun a b => B a b) v .b) δ (τ / s) S₀ v' S) :
    v' - u' = (E v - u) + (u - u') - (τ / s * S) • B (E v) (E v) := by
  rw [step.1, velocity, force]
  abel

/-- The exact stage-error increment against an unfiltered reference.
The defect is the LRIa defect for either variant. -/
theorem common_stage_error_step (E : H →ₗ[ℝ] H) (B : H →ₗ[ℝ] H →ₗ[ℝ] H)
    (j : Variant) (v v' u u' : H) {τ δ s S₀ S : ℝ} (hs : s ≠ 0)
    (step : IsStep (E v) (force E (fun a b => B a b) v j) δ (τ / s) S₀ v' S) :
    stageFilter E j v' - u' =
      E (stageFilter E j v - u) - τ • E (stageSource E B .a (stageFilter E j v) u s S) -
        (u' - velocity (E u) (E (B u u)) τ 1) := by
  have hcoeff : τ / s * S = τ + τ * ((S - s) / s) := by
    field_simp [hs]
    ring
  rw [common_stage_step E B j _ _ step, hcoeff]
  simp only [stageSource, stageFilter, LinearMap.id_apply, velocity, mul_one,
    map_sub, map_add, map_smul, add_smul, smul_add, smul_sub, smul_smul]
  abel

/-- The accumulated stage error carries a homogeneous contribution
from its initial value, which may be nonzero for LRIb. -/
theorem propagated_error_with_initial (E F : H →ₗ[ℝ] H) (τ : ℝ)
    (x g R : ℕ → H) (N : ℕ)
    (step : ∀ i < N, x (i + 1) = E (x i) - τ • F (g i) - R i) :
    ∀ n ≤ N, x n = (E ^ n) (x 0) - τ • propagated E (fun i => F (g i)) n -
      propagated E R n := by
  intro n
  induction n with
  | zero => simp [propagated]
  | succ n ih =>
    intro hn
    rw [step n (by omega), ih (by omega), propagated_succ, propagated_succ,
      map_sub, map_sub, map_smul, smul_add, pow_succ', Module.End.mul_apply]
    abel

private theorem s_horizon_of_le {δ : ℝ} {n N : ℕ} (hδ : 0 ≤ δ) (hn : n ≤ N)
    (horizon : (N : ℝ) * δ ≤ 1) : (n : ℝ) * δ ≤ 1 :=
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hδ).trans horizon

private theorem coarse_velocity_bound (D : TemporalBounds E J L B) (j : Variant)
    (v U : ℕ → H) (S : ℕ → ℝ) (n N : ℕ) {τ δ β K : ℝ} (hτ : 0 < τ)
    (hδ : 0 ≤ δ) (horizon : (N : ℝ) * δ ≤ 1) (hn : n ≤ N)
    (h0 : v 0 = U 0) (steps : IsTrajectory E B j v S N τ δ)
    (hJ : ∀ m : ℕ, 0 < m → ∀ z, ‖J ((E ^ m) z)‖ ≤
      D.M * (((m : ℝ) * τ) ^ (-β)) * ‖z‖)
    (hU : ∀ i ≤ N, ‖J (U i)‖ ≤ D.M)
    (hdef : ‖J (stageDefectHistory E B j U τ n)‖ ≤ K * τ ^ (1 - β))
    (hsmall : ∀ i < n, ‖J (stageError E j v U i)‖ ≤ 1) :
    ‖J (stageError E j v U n)‖ ≤ K * τ ^ (1 - β) +
      ∑ i ∈ range n, (coarseVelocityConst D.M * τ) * lagPower τ β n i *
        (‖J (stageError E j v U i)‖ + |savError δ S (i + 1)|) := by
  let x := stageError E j v U
  let η := fun i => |savError δ S i|
  let g := fun i => stageSource E B j (v i) (U i) (sExact δ (i + 1)) (S (i + 1))
  let C := coarseVelocityConst D.M
  have hM : 0 ≤ D.M := zero_le_one.trans D.one_le
  have heq := stage_error_history E B j v U S N τ δ h0 steps n hn
  have hnorm := propagated_norm_bound E J g (stageDefectHistory E B j U τ)
    x n hτ.le heq
  refine hnorm.trans (add_le_add hdef (sum_le_sum ?_))
  intro i hi
  have hin := mem_range.mp hi
  have hs : 0 < sExact δ (i + 1) := Real.exp_pos _
  have hsInv := inv_sExact_le (i + 1) (s_horizon_of_le hδ (by omega) horizon)
  have h := source_bound D j (v i) (U i) (S := S (i + 1)) hs hsInv
    (hU i (by omega)) (hsmall i hin)
  have hpow : 0 ≤ lagPower τ β n i := Real.rpow_nonneg (by positivity) _
  have hcoeff :
      D.M * (3 * D.M ^ 2 * ‖J (x i)‖ + 4 * Real.exp 1 * D.M ^ 3 * η (i + 1)) ≤
        C * (‖J (x i)‖ + η (i + 1)) := by
    dsimp only [C, coarseVelocityConst]
    have hrest : 0 ≤ (4 * Real.exp 1 * D.M ^ 4) * ‖J (x i)‖ +
        (3 * D.M ^ 3) * η (i + 1) := by dsimp [η]; positivity
    linarith only [hrest]
  calc
    τ * ‖J ((E ^ (n - i)) (g i))‖ ≤ τ * (D.M * lagPower τ β n i * ‖g i‖) :=
      mul_le_mul_of_nonneg_left (hJ _ (Nat.sub_pos_of_lt hin) _) hτ.le
    _ ≤ τ * (D.M * lagPower τ β n i *
        (3 * D.M ^ 2 * ‖J (x i)‖ + 4 * Real.exp 1 * D.M ^ 3 * η (i + 1))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (mul_nonneg hM hpow)) hτ.le
    _ ≤ _ := by
      calc
        _ = (τ * lagPower τ β n i) *
          (D.M * (3 * D.M ^ 2 * ‖J (x i)‖ + 4 * Real.exp 1 * D.M ^ 3 * η (i + 1))) := by ring
        _ ≤ (τ * lagPower τ β n i) * (C * (‖J (x i)‖ + η (i + 1))) :=
          mul_le_mul_of_nonneg_left hcoeff (mul_nonneg hτ.le hpow)
        _ = _ := by ring

private theorem refined_velocity_bound (D : TemporalBounds E J L B) (j : Variant)
    (v U : ℕ → H) (S : ℕ → ℝ) (n N : ℕ) {τ δ T K : ℝ} (hτ : 0 < τ)
    (hδ : 0 ≤ δ) (horizon : (N : ℝ) * δ ≤ 1) (hn : n ≤ N) (hT : (N : ℝ) * τ ≤ T)
    (R : H)
    (heq : stageError E j v U n = -τ • propagated E
      (fun i => E (stageSource E B j (v i) (U i) (sExact δ (i + 1)) (S (i + 1)))) n - R)
    (hL : ∀ m : ℕ, 0 < m → ∀ z, ‖L ((E ^ m) z)‖ ≤
      D.M * (((m : ℝ) * τ) ^ (-(1 / 2 : ℝ))) * ‖z‖)
    (hU : ∀ i ≤ N, ‖J (U i)‖ ≤ D.M)
    (hdef : ‖R‖ ≤ K * τ)
    (hsmall : ∀ i < n, ‖J (stageError E j v U i)‖ ≤ 1) :
    ‖stageError E j v U n‖ ≤ K * τ +
      ∑ i ∈ range n, (refinedVelocityConst D.M T * τ) * lagPower τ (1 / 2) n i *
        (‖stageError E j v U i‖ + |savError δ S (i + 1)|) := by
  let β : ℝ := 1 / 2
  let x := stageError E j v U
  let η := fun i => |savError δ S i|
  let g := fun i => stageSource E B j (v i) (U i) (sExact δ (i + 1)) (S (i + 1))
  let C := refinedVelocityConst D.M T
  have hM : 0 ≤ D.M := zero_le_one.trans D.one_le
  have hT₀ := (mul_nonneg (Nat.cast_nonneg N) hτ.le).trans hT
  have hTn := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hτ.le).trans hT
  have hnorm : ‖x n‖ ≤ ‖R‖ +
      ∑ i ∈ range n, τ * ‖(E ^ (n - i)) (g i)‖ := by
    simpa only [LinearMap.id_apply] using propagated_norm_bound E LinearMap.id g
      (fun _ => R) x n hτ.le heq
  refine hnorm.trans (add_le_add hdef (sum_le_sum ?_))
  intro i hi
  have hin := mem_range.mp hi
  have hs : 0 < sExact δ (i + 1) := Real.exp_pos _
  have hsInv := inv_sExact_le (i + 1) (s_horizon_of_le hδ (by omega) horizon)
  have hpow : 0 ≤ lagPower τ β n i := Real.rpow_nonneg (by positivity) _
  have h := source_smoothed_bound D j (v i) (U i) (n - i) (S := S (i + 1)) hs hsInv
    (mul_nonneg hM hpow) (hL _ (Nat.sub_pos_of_lt hin)) (hU i (by omega)) (hsmall i hin)
  have heta : (4 * Real.exp 1 * D.M ^ 3) * η (i + 1) ≤
      (4 * Real.exp 1 * D.M ^ 3) * η (i + 1) * (T ^ β * lagPower τ β n i) := by
    nth_rw 1 [← mul_one ((4 * Real.exp 1 * D.M ^ 3) * η (i + 1))]
    exact mul_le_mul_of_nonneg_left (lag_dominates_const hτ (by norm_num [β]) hTn hin)
      (by dsimp [η]; positivity)
  have hcomb :
      (3 * D.M ^ 2) * (D.M * lagPower τ β n i) * ‖x i‖ +
        (4 * Real.exp 1 * D.M ^ 3) * η (i + 1) ≤
          C * lagPower τ β n i * (‖x i‖ + η (i + 1)) := by
    dsimp only [C, refinedVelocityConst]
    have hrest :
        0 ≤ 3 * D.M ^ 3 * lagPower τ β n i * η (i + 1) +
          4 * Real.exp 1 * D.M ^ 3 * T ^ β * lagPower τ β n i * ‖x i‖ := by
      dsimp only [η]
      positivity
    linarith only [heta, hrest]
  calc
    τ * ‖(E ^ (n - i)) (g i)‖ ≤
      τ * (3 * D.M ^ 2 * (D.M * lagPower τ β n i) * ‖x i‖ +
          (4 * Real.exp 1 * D.M ^ 3) * η (i + 1)) := mul_le_mul_of_nonneg_left h hτ.le
    _ ≤ τ * (C * lagPower τ β n i * (‖x i‖ + η (i + 1))) :=
      mul_le_mul_of_nonneg_left hcomb hτ.le
    _ = _ := by ring

private theorem raw_lrib_bound (D : TemporalBounds E J L B) (v v' u u' : H)
    {τ δ s S₀ S : ℝ} (hτ : 0 ≤ τ) (hs : 0 < s) (hsInv : s⁻¹ ≤ Real.exp 1)
    (hu : ‖J u‖ ≤ D.M) (hinc : ‖u' - u‖ + ‖E u - u‖ ≤ D.M * τ)
    (hx : ‖J (stageFilter E .b v - stageFilter E .b u)‖ ≤ 1)
    (step : IsStep (E v) (force E (fun a b => B a b) v .b) δ (τ / s) S₀ v' S) :
    ‖v' - u'‖ ≤ ‖E v - E u‖ + τ *
      (3 * D.M ^ 2 + (D.M + D.M ^ 3) + (4 * Real.exp 1 * D.M ^ 3) * |S - s|) := by
  let g := stageSource E B .b v u s S
  let R := u' - velocity (E u) (force E (fun a b => B a b) u .b) τ 1
  have hg := source_bound D .b v u (S := S) hs hsInv hu hx
  have hR := raw_reference_defect_bound D .b u u' hτ hu hinc
  rw [lrib_raw_error E B _ _ _ _ hs.ne' step]
  change ‖E v - E u - τ • g - R‖ ≤ _
  calc
    ‖E v - E u - τ • g - R‖ ≤ ‖E v - E u - τ • g‖ + ‖R‖ := norm_sub_le _ _
    _ ≤ (‖E v - E u‖ + ‖τ • g‖) + ‖R‖ := add_le_add_right (norm_sub_le _ _) _
    _ ≤ (‖E v - E u‖ + τ * (3 * D.M ^ 2 * 1 + (4 * Real.exp 1 * D.M ^ 3) * |S - s|)) +
        (D.M + D.M ^ 3) * τ := by
      rw [norm_smul, Real.norm_of_nonneg hτ]
      refine add_le_add (add_le_add_left (mul_le_mul_of_nonneg_left ?_ hτ) _) hR
      exact hg.trans (add_le_add_right (mul_le_mul_of_nonneg_left hx (by positivity)) _)
    _ = _ := by ring

/-- A contractive filter and nonnegative damping bound the modified
energy at each node of either numerical trajectory by its initial value. -/
theorem numerical_energy (hE : ∀ z, ‖E z‖ ≤ ‖z‖) (j : Variant)
    (v : ℕ → H) (S : ℕ → ℝ) (N : ℕ) {τ δ : ℝ} (hδ : 0 ≤ δ)
    (steps : IsTrajectory E B j v S N τ δ) :
    ∀ n ≤ N, energy (v n) (S n) ≤ energy (v 0) (S 0) := by
  intro n
  induction n with
  | zero => exact fun _ => le_rfl
  | succ n ih =>
    intro hn
    exact (energy_nonincreasing _ _ _ _ hδ (hE _) (steps n (by omega))).trans
      (ih (by omega))

private noncomputable def commonScalarConstant (M κ : ℝ) : ℝ :=
  κ ^ 2 + Real.exp 1 * (4 * M ^ 3) *
    (4 + 2 * M + Real.exp 1 * (3 * M ^ 2 + 4) * (4 * M ^ 3))

private theorem common_scalar_error (D : TemporalBounds E J L B) (j : Variant)
    (v v' u : H) (S₀ S : ℝ) (i : ℕ) {τ κ : ℝ}
    (hτ : 0 ≤ τ) (hκ : 0 ≤ κ)
    (horizon : ((i + 1 : ℕ) : ℝ) * (τ * κ) ≤ 1)
    (hu : ‖J u‖ ≤ D.M) (hinc : ‖E u - u‖ ≤ D.M * τ)
    (hx : ‖J (stageFilter E j v - u)‖ ≤ 1) (hS : |S| ≤ 3 * D.M ^ 2 + 4)
    (step : IsStep (E v) (force E (fun a b => B a b) v j) (τ * κ)
      (τ / sExact (τ * κ) (i + 1)) S₀ v' S) :
    |S - sExact (τ * κ) (i + 1)| ≤ |S₀ - sExact (τ * κ) i| +
      commonScalarConstant D.M κ * τ * (‖stageFilter E j v - u‖ + τ) := by
  let Y := stageFilter E j v
  let x := ‖Y - u‖
  let f := force E (fun a b => B a b) v j
  let F := 4 * D.M ^ 3
  let s := sExact (τ * κ) (i + 1)
  let s₀ := sExact (τ * κ) i
  let α := τ / s
  let A := Real.exp 1
  let Smax := 3 * D.M ^ 2 + 4
  have hM : 0 ≤ D.M := zero_le_one.trans D.one_le
  have hF : 0 ≤ F := by unfold F; positivity
  have hSmax : 0 ≤ Smax := by unfold Smax; positivity
  have hA : 0 ≤ A := (Real.exp_pos _).le
  have hx₀ : 0 ≤ x := norm_nonneg _
  have hY : ‖J Y‖ ≤ 2 * D.M := by
    have h := norm_add_le (J (Y - u)) (J u)
    rw [← map_add, sub_add_cancel] at h
    change ‖J (Y - u)‖ ≤ 1 at hx
    linarith [D.one_le]
  have hG : ‖B Y Y‖ ≤ F := (convection_stage_bounds D Y u hY hu).1
  have hf : ‖f‖ ≤ F := by
    dsimp only [f]
    rw [force_eq_stage]
    exact (norm_forceFilter D j _).trans hG
  have hα : 0 ≤ α := div_nonneg hτ (Real.exp_pos _).le
  have hαA : α ≤ A * τ := by
    dsimp [α, A, s]
    rw [div_eq_mul_inv, mul_comm (Real.exp 1)]
    exact mul_le_mul_of_nonneg_left (inv_sExact_le (i + 1) horizon) hτ
  have hpair : |⟪f, E v⟫| ≤ F * (4 * x + 2 * D.M * τ) := by
    cases j with
    | b =>
      change |⟪B (E v) (E v), E v⟫| ≤ _
      rw [D.skew, abs_zero]
      positivity
    | a =>
      change |⟪E (B v v), E v⟫| ≤ _
      have heq : ⟪E (B v v), E v⟫ = ⟪B v v, E (E v) - v⟫ := by
        rw [D.symmetric, inner_sub_right, D.skew, sub_zero]
      rw [heq]
      have hEv : ‖E v - v‖ ≤ 2 * x + D.M * τ := by
        rw [show E v - v = E (v - u) + (E u - u) - (v - u) by
          rw [map_sub]; abel]
        have h := (norm_sub_le (E (v - u) + (E u - u)) (v - u)).trans
          (add_le_add_right (norm_add_le _ _) _)
        have he := D.contractive (v - u)
        change ‖E (v - u)‖ ≤ x at he
        change ‖E (v - u) + (E u - u) - (v - u)‖ ≤ ‖E (v - u)‖ + ‖E u - u‖ + x at h
        linarith only [h, he, hinc]
      have hEE : ‖E (E v) - v‖ ≤ 4 * x + 2 * D.M * τ := by
        rw [show E (E v) - v = E (E v - v) + (E v - v) by rw [map_sub]; abel]
        linarith only [norm_add_le (E (E v - v)) (E v - v), D.contractive (E v - v), hEv]
      have hG' : ‖B v v‖ ≤ F := hG
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul hG' hEE (norm_nonneg _) hF)
  have hp : |⟪f, v'⟫| ≤ F * (4 * x + (2 * D.M + A * Smax * F) * τ) := by
    change IsStep (E v) f (τ * κ) α S₀ v' S at step
    rw [step.1, velocity, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hb : |α * S * ‖f‖ ^ 2| ≤ (A * τ) * Smax * F ^ 2 := by
      simp only [abs_mul, abs_of_nonneg hα, abs_of_nonneg (sq_nonneg ‖f‖)]
      gcongr
    calc
      _ ≤ |⟪f, E v⟫| + |α * S * ‖f‖ ^ 2| := abs_sub _ _
      _ ≤ _ := (add_le_add hpair hb).trans (le_of_eq (by ring))
  have hdiff : (1 + τ * κ) * (S - s) =
      (S₀ - s₀) + α * ⟪f, v'⟫ - (s - s₀ + (τ * κ) * s) := by
    have hs := step.2
    change S - S₀ = -(τ * κ) * S + α * ⟪f, v'⟫ at hs
    linear_combination hs
  have he := exact_scalar_backward_defect (mul_nonneg hτ hκ) i
  change |s - s₀ + (τ * κ) * s| ≤ (τ * κ) ^ 2 at he
  calc
    |S - s| ≤ (1 + τ * κ) * |S - s| :=
      le_mul_of_one_le_left (abs_nonneg _) (by linarith only [mul_nonneg hτ hκ])
    _ = |(1 + τ * κ) * (S - s)| := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ 1 + τ * κ by positivity)]
    _ ≤ |S₀ - s₀| + |α * ⟪f, v'⟫| + |s - s₀ + (τ * κ) * s| := by
      rw [hdiff]
      exact (abs_sub _ _).trans (add_le_add_right (abs_add_le _ _) _)
    _ ≤ |S₀ - s₀| + (A * τ) * (F * (4 * x + (2 * D.M + A * Smax * F) * τ)) +
        (τ * κ) ^ 2 := by
      rw [abs_mul, abs_of_nonneg hα]
      exact add_le_add (add_le_add_left (mul_le_mul hαA hp (abs_nonneg _) (by positivity)) _) he
    _ ≤ _ := by
      have h₁ : 0 ≤ κ ^ 2 * τ * x := by positivity
      have h₂ : 0 ≤ A * F * (2 * D.M + A * Smax * F) * τ * x := by positivity
      have h₃ : 0 ≤ A * F * 4 * τ ^ 2 := by positivity
      change _ ≤ |S₀ - s₀| +
        (κ ^ 2 + A * F * (4 + 2 * D.M + A * Smax * F)) * τ * (x + τ)
      linarith only [h₁, h₂, h₃]

private theorem bounded_raw_error (D : TemporalBounds E J L B) (j : Variant)
    (v U : ℕ → H) (S : ℕ → ℝ) (N : ℕ) {τ δ : ℝ} (hδ : 0 ≤ δ)
    (h0 : v 0 = U 0) (hS0 : S 0 = 1)
    (steps : IsTrajectory E B j v S N τ δ) (hU : ∀ n ≤ N, ‖J (U n)‖ ≤ D.M) :
    ∀ n ≤ N, ‖v n - U n‖ + |savError δ S n| ≤ 3 * D.M ^ 2 + 3 := by
  intro n hn
  have hM : 0 ≤ D.M := zero_le_one.trans D.one_le
  have hU0 (i : ℕ) (hi : i ≤ N) : ‖U i‖ ≤ D.M ^ 2 := by
    rw [pow_two]
    exact (D.physical_embedding _).trans (mul_le_mul_of_nonneg_left (hU i hi) hM)
  have hE := numerical_energy D.contractive j v S N hδ steps n hn
  rw [h0, hS0, energy, energy] at hE
  have hE₀ : ‖U 0‖ ^ 2 + (1 : ℝ) ^ 2 ≤ (D.M ^ 2 + 1) ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (hU0 0 (Nat.zero_le _)) 2
    nlinarith only [h, sq_nonneg D.M]
  have hv : ‖v n‖ ≤ D.M ^ 2 + 1 := by
    have hv₂ : ‖v n‖ ^ 2 ≤ (D.M ^ 2 + 1) ^ 2 := by
      linarith only [hE, hE₀, sq_nonneg (S n)]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hv₂
  have hS : |S n| ≤ D.M ^ 2 + 1 := by
    have hS₂ : |S n| ^ 2 ≤ (D.M ^ 2 + 1) ^ 2 := by
      rw [sq_abs]
      linarith only [hE, hE₀, sq_nonneg ‖v n‖]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hS₂
  have hs : sExact δ n ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) hδ)
  have hsPos : 0 < sExact δ n := Real.exp_pos _
  have hη : |savError δ S n| ≤ |S n| + 1 := by
    have h := abs_sub (S n) (sExact δ n)
    rw [abs_of_pos hsPos] at h
    exact h.trans (add_le_add_left hs _)
  linarith only [(norm_sub_le (v n) (U n)), hv, hS, hU0 n hn, hη]

end Passes

/-- Mesh-independent temporal error from the Galerkin stage hypotheses.
The constants depend on the common analytic bound `M`, consistency
constant `K`, fractional exponent `β` and final time `T`. The data
bound the exact reference and its two accumulated defects. The theorem
derives the provisional fractional stage bound, the refined first-order
nodal velocity and SAV errors, and the extension to larger admissible steps. -/
theorem galerkin_temporal_error {M K β T : ℝ} (hM₁ : 1 ≤ M) (hK : 0 ≤ K)
    (hβ₀ : 1 / 2 < β) (hβ₁ : β < 1) (hT : 0 < T) :
    ∃ τ₀ > 0, ∃ C ≥ 0, ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      (E J L : V →ₗ[ℝ] V) (B : V →ₗ[ℝ] V →ₗ[ℝ] V) (D : TemporalBounds E J L B),
      D.M = M → ∀ (j : Variant) (v U : ℕ → V) (S : ℕ → ℝ) (N : ℕ) (τ : ℝ),
      0 < τ → (N : ℝ) * τ ≤ T → v 0 = U 0 → S 0 = 1 →
      IsTrajectory E B j v S N τ (τ * T⁻¹) →
      (∀ m : ℕ, 0 < m → ∀ z, ‖J ((E ^ m) z)‖ ≤ M * (((m : ℝ) * τ) ^ (-β)) * ‖z‖) →
      (∀ m : ℕ, 0 < m → ∀ z, ‖L ((E ^ m) z)‖ ≤
        M * (((m : ℝ) * τ) ^ (-(1 / 2 : ℝ))) * ‖z‖) →
      (∀ i ≤ N, ‖J (U i)‖ ≤ M) →
      (∀ i < N, ‖U (i + 1) - U i‖ + ‖E (U i) - U i‖ ≤ M * τ) →
      (τ ≤ 1 → ∀ n ≤ N, ‖stageDefectHistory E B j U τ n‖ ≤ K * τ) →
      (τ ≤ 1 → ∀ n ≤ N, ‖J (stageDefectHistory E B j U τ n)‖ ≤ K * τ ^ (1 - β)) →
      (∀ n ≤ N, ‖v n - U n‖ + |savError (τ * T⁻¹) S n| ≤ C * τ) ∧
      (τ ≤ τ₀ → ∀ n ≤ N,
        ‖J (stageError E j v U n)‖ + |savError (τ * T⁻¹) S n| ≤ C * τ ^ (1 - β)) := by
  let κ : ℝ := T⁻¹
  let βf : ℝ := 1 / 2
  let Cs := M * scalarErrorConstant M κ
  let Cv := coarseVelocityConst M
  let Cf := refinedVelocityConst M T
  let Wc := Cv * (1 + Cs) + Cs * T ^ β
  let Wf := Cf * (1 + Cs) + Cs * T ^ βf
  let Ac := weakSingularGronwallFactor Wc β T * (K + 1)
  let Af := weakSingularGronwallFactor Wf βf T * (K + 1)
  let F := 4 * Real.exp 1 * M ^ 3
  let R := 3 * M ^ 2 + (M + M ^ 3)
  let Cr := (2 + F) * Af + R
  have hM : 0 ≤ M := zero_le_one.trans hM₁
  have hκ : 0 ≤ κ := inv_nonneg.mpr hT.le
  have hβf₀ : 0 ≤ βf := by norm_num [βf]
  have hβf₁ : βf < 1 := by norm_num [βf]
  have hβ : 0 ≤ β := (by norm_num : 0 ≤ (1 / 2 : ℝ)).trans hβ₀.le
  have hCs : 0 ≤ Cs := mul_nonneg hM (scalarErrorConstant_nonneg hM)
  have hCv : 0 ≤ Cv := by unfold Cv coarseVelocityConst; positivity
  have hCf : 0 ≤ Cf := by unfold Cf refinedVelocityConst; positivity
  have hWc : 0 ≤ Wc := by unfold Wc; positivity
  have hWf : 0 ≤ Wf := by unfold Wf; positivity
  have hGc : 0 ≤ weakSingularGronwallFactor Wc β T :=
    zero_le_one.trans (one_le_weak_singular_gronwall_factor hWc hβ₁ hT.le)
  have hGf : 0 ≤ weakSingularGronwallFactor Wf βf T :=
    zero_le_one.trans (one_le_weak_singular_gronwall_factor hWf hβf₁ hT.le)
  have hAc : 0 ≤ Ac := by unfold Ac; positivity
  have hAf : 0 ≤ Af := by unfold Af; positivity
  have hF : 0 ≤ F := by unfold F; positivity
  have hR : 0 ≤ R := by unfold R; positivity
  have hCr : 0 ≤ Cr := by unfold Cr; positivity
  let d := min 1 (min (weakSingularBlockLength Wc β) (weakSingularBlockLength Wf βf))
  have hd : 0 < d := lt_min zero_lt_one
    (lt_min (weak_singular_block_length_pos hWc hβ₁) (weak_singular_block_length_pos hWf hβf₁))
  obtain ⟨τ₀, hτ₀, hτ₀d, hcap⟩ :=
    exists_power_step_threshold hAc hd zero_lt_one (sub_pos.mpr hβ₁)
  let Cbig := (3 * M ^ 2 + 3) / τ₀
  let C := Cr + Ac + Cbig
  have hCbig : 0 ≤ Cbig := by dsimp [Cbig]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hCraw : Cr ≤ C := by dsimp [C]; linarith
  have hCcoarse : Ac ≤ C := by dsimp [C]; linarith
  have hCbig' : Cbig ≤ C := by dsimp [C]; linarith
  refine ⟨τ₀, hτ₀, C, hC, ?_⟩
  intro V _ _ E J L B D hDM j v U S N τ hτ hgrid hv0 hS0 steps hJ hL hU hinc hdef₀ hdefβ
  let δ := τ * κ
  let x := stageError E j v U
  let η := fun n => |savError δ S n|
  let Xc := fun n => ‖J (x n)‖
  let Xf := fun n => ‖x n‖
  let Zc := fun n => Xc n + η n + τ
  let Zf := fun n => Xf n + η n + τ
  have hδ : 0 ≤ δ := mul_nonneg hτ.le hκ
  have hδN : (N : ℝ) * δ ≤ 1 := by
    change (N : ℝ) * (τ * T⁻¹) ≤ 1
    rw [← mul_assoc, ← mul_inv_cancel₀ hT.ne']
    exact mul_le_mul_of_nonneg_right hgrid hκ
  have heta0 : η 0 = 0 := by simp [η, savError, sExact, hS0]
  have hη (n : ℕ) : 0 ≤ η n := abs_nonneg _
  have hxC (n : ℕ) : 0 ≤ Xc n := norm_nonneg _
  have hxF (n : ℕ) : 0 ≤ Xf n := norm_nonneg _
  have hscalar (i : ℕ) (hi : i < N) (hx : Xc i ≤ 1) :
      η (i + 1) ≤ η i + scalarErrorConstant M κ * τ * (Xf i + τ) := by
    have h := scalar_error_bound D j (v i) (v (i + 1)) (U i) (U (i + 1)) (S i) (S (i + 1))
      i hτ.le hκ (s_horizon_of_le hδ (by omega) hδN)
      (by simpa only [hDM] using hU i (by omega))
      (by simpa only [hDM] using hU (i + 1) (by omega))
      (by simpa only [hDM] using hinc i hi) hx (steps i hi)
    simpa only [hDM] using h
  have hscalarC (i : ℕ) (hi : i < N) (hx : Xc i ≤ 1) :
      η (i + 1) ≤ η i + Cs * τ * (Xc i + τ) := by
    have hphys : Xf i ≤ M * Xc i := by simpa only [hDM] using D.physical_embedding (x i)
    have hst : Xf i + τ ≤ M * (Xc i + τ) := by
      nlinarith only [hphys, mul_le_mul_of_nonneg_right hM₁ hτ.le]
    refine (hscalar i hi hx).trans (add_le_add_left ?_ _)
    calc
      _ ≤ (scalarErrorConstant M κ * τ) * (M * (Xc i + τ)) :=
        mul_le_mul_of_nonneg_left hst (mul_nonneg (scalarErrorConstant_nonneg hM) hτ.le)
      _ = _ := by dsimp [Cs]; ring
  have hscalarF (i : ℕ) (hi : i < N) (hx : Xc i ≤ 1) :
      η (i + 1) ≤ η i + Cs * τ * (Xf i + τ) := by
    have hcoef : scalarErrorConstant M κ ≤ Cs :=
      le_mul_of_one_le_left (scalarErrorConstant_nonneg hM) hM₁
    exact (hscalar i hi hx).trans (add_le_add_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hτ.le)
        (add_nonneg (hxF i) hτ.le)) _)
  by_cases hτsmall : τ ≤ τ₀
  · have hdle : τ ≤ d := hτsmall.trans hτ₀d
    have hτ₁ : τ ≤ 1 := hdle.trans (min_le_left _ _)
    have hτc : τ ≤ weakSingularBlockLength Wc β := hdle.trans
      ((min_le_right _ _).trans (min_le_left _ _))
    have hτf : τ ≤ weakSingularBlockLength Wf βf := hdle.trans
      ((min_le_right _ _).trans (min_le_right _ _))
    have hτpower : τ ≤ τ ^ (1 - β) := by
      calc
        τ = τ ^ (1 : ℝ) := (Real.rpow_one τ).symm
        _ ≤ τ ^ (1 - β) := Real.rpow_le_rpow_of_exponent_ge hτ hτ₁ (by linarith)
    have hAβ : 0 ≤ (K + 1) * τ ^ (1 - β) := by positivity
    have hcoarseCap : weakSingularGronwallFactor Wc β T * ((K + 1) * τ ^ (1 - β)) ≤ 1 := by
      calc
        _ = Ac * τ ^ (1 - β) := by dsimp [Ac]; ring
        _ ≤ _ := hcap hτ.le hτsmall
    have hcoarse : ∀ n ≤ N, Zc n ≤ Ac * τ ^ (1 - β) := by
      intro n hn
      have h := weak_singular_first_exit Zc N hτ hWc hβ hβ₁ hAβ hgrid hτc hcoarseCap
      have hstep (m : ℕ) (hm : m ≤ N) (hprev : ∀ i < m, Zc i ≤ 1) :
          Zc m ≤ (K + 1) * τ ^ (1 - β) + ∑ l ∈ range m,
            weakSingularKernel τ Wc β l * Zc (m - 1 - l) := by
        have hxsmall (i : ℕ) (hi : i < m) : Xc i ≤ 1 := by
          dsimp only [Zc] at hprev
          linarith only [hprev i hi, hη i, hτ.le]
        have hstage : Xc m ≤ K * τ ^ (1 - β) + ∑ i ∈ range m,
            (Cv * τ) * lagPower τ β m i * (Xc i + η (i + 1)) := by
          simpa only [hDM] using coarse_velocity_bound D j v U S m N hτ hδ hδN hm hv0 steps
            (by simpa only [hDM] using hJ) (by simpa only [hDM] using hU)
            (hdefβ hτ₁ m hm) hxsmall
        have hmT := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hτ.le).trans hgrid
        have hsum := combined_stage_scalar Xc η m hτ hτ₁ hβ hmT hCs hCv hxC hη heta0
          (fun i hi => hscalarC i (hi.trans_le hm) (hxsmall i hi)) hstage
        refine hsum.trans (add_le_add_right ?_ _)
        linarith only [hτpower]
      calc
        _ ≤ weakSingularGronwallFactor Wc β T * ((K + 1) * τ ^ (1 - β)) := h hstep n hn
        _ = _ := by dsimp [Ac]; ring
    have hxSmall (i : ℕ) (hi : i ≤ N) : Xc i ≤ 1 := by
      have h := (hcoarse i hi).trans (hcap hτ.le hτsmall)
      dsimp only [Zc] at h
      linarith only [h, hη i, hτ.le]
    have hAf₀ : 0 ≤ (K + 1) * τ := by positivity
    have hrefined : ∀ n ≤ N, Zf n ≤ Af * τ := by
      intro n hn
      have h := weak_singular_gronwall Zf N hτ hWf hβf₀ hβf₁ hAf₀ hgrid hτf
      have hstep (m : ℕ) (hm : m ≤ N) :
          Zf m ≤ (K + 1) * τ + ∑ l ∈ range m,
            weakSingularKernel τ Wf βf l * Zf (m - 1 - l) := by
        have hstage : Xf m ≤ K * τ + ∑ i ∈ range m,
            (Cf * τ) * lagPower τ βf m i * (Xf i + η (i + 1)) := by
          simpa only [hDM] using refined_velocity_bound D j v U S m N hτ hδ hδN hm hgrid
            _ (stage_error_history E B j v U S N τ δ hv0 steps m hm)
            (by simpa only [hDM] using hL) (by simpa only [hDM] using hU)
            (hdef₀ hτ₁ m hm) (fun i hi => hxSmall i (hi.le.trans hm))
        have hmT := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hτ.le).trans hgrid
        have hsum := combined_stage_scalar Xf η m hτ hτ₁ hβf₀ hmT hCs hCf hxF hη heta0
          (fun i hi => hscalarF i (hi.trans_le hm) (hxSmall i (hi.le.trans hm))) hstage
        refine hsum.trans (add_le_add_right ?_ _)
        exact le_of_eq (by ring)
      calc
        _ ≤ weakSingularGronwallFactor Wf βf T * ((K + 1) * τ) := h hstep n hn
        _ = _ := by dsimp [Af]; ring
    have hraw : ∀ n ≤ N, ‖v n - U n‖ + η n ≤ Cr * τ := by
      intro n hn
      cases j with
      | a =>
        have h : ‖v n - U n‖ + η n + τ ≤ Af * τ := hrefined n hn
        have hAr : Af ≤ Cr := by
          have h := mul_nonneg hF hAf
          dsimp [Cr]
          nlinarith only [hAf, hR, h]
        linarith only [h, hτ.le, mul_le_mul_of_nonneg_right hAr hτ.le]
      | b =>
        cases n with
        | zero => simpa [hv0, heta0] using mul_nonneg hCr hτ.le
        | succ i =>
          have hi : i < N := by omega
          have hs : 0 < sExact δ (i + 1) := Real.exp_pos _
          have hsi := inv_sExact_le (i + 1) (s_horizon_of_le hδ (by omega) hδN)
          have h := raw_lrib_bound D (v i) (v (i + 1)) (U i) (U (i + 1)) hτ.le hs hsi
            (by simpa only [hDM] using hU i (by omega)) (by simpa only [hDM] using hinc i hi)
            (hxSmall i hi.le) (steps i hi)
          have hrawi : ‖v (i + 1) - U (i + 1)‖ ≤ Xf i + τ * (R + F * η (i + 1)) := by
            simpa only [hDM] using h
          have hXfi : Xf i ≤ Af * τ := by
            have h := hrefined i hi.le
            dsimp only [Zf] at h
            linarith only [h, hη i, hτ.le]
          have hηi : η (i + 1) ≤ Af * τ := by
            have h := hrefined (i + 1) hn
            dsimp only [Zf] at h
            linarith only [h, hxF (i + 1), hτ.le]
          have hm : τ * (F * η (i + 1)) ≤ F * (Af * τ) :=
            (mul_le_of_le_one_left (mul_nonneg hF (hη _)) hτ₁).trans
              (mul_le_mul_of_nonneg_left hηi hF)
          dsimp only [Cr]
          linarith only [hrawi, hXfi, hηi, hm]
    refine ⟨?_, ?_⟩
    · intro n hn
      exact (hraw n hn).trans (mul_le_mul_of_nonneg_right hCraw hτ.le)
    · intro _ n hn
      have h := hcoarse n hn
      dsimp only [Zc] at h
      exact (show Xc n + η n ≤ Ac * τ ^ (1 - β) by linarith only [h, hτ.le]).trans
        (mul_le_mul_of_nonneg_right hCcoarse (Real.rpow_nonneg hτ.le _))
  · have hbig : τ₀ ≤ τ := le_of_not_ge hτsmall
    refine ⟨?_, fun h => False.elim (hτsmall h)⟩
    intro n hn
    have h := bounded_raw_error D j v U S N hδ hv0 hS0 steps
      (by simpa only [hDM] using hU) n hn
    rw [hDM] at h
    refine h.trans ?_
    calc
      3 * M ^ 2 + 3 = Cbig * τ₀ := by
        dsimp [Cbig]
        exact (div_mul_cancel₀ _ hτ₀.ne').symm
      _ ≤ Cbig * τ := mul_le_mul_of_nonneg_left hbig hCbig
      _ ≤ C * τ := mul_le_mul_of_nonneg_right hCbig' hτ.le

set_option maxHeartbeats 1000000 in
/-- A single physical-norm error estimate closes the common stage recursion
for both SAV variants. The unfiltered reference contributes one accumulated
quadrature defect. Smoothing on the final step yields the stage graph bound. -/
theorem common_galerkin_temporal_error {M K β T : ℝ} (hM₁ : 1 ≤ M) (hK : 0 ≤ K)
    (hβ₁ : β < 1) (hT : 0 < T) :
    ∃ τ₀ > 0, ∃ C ≥ 0, ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      (E J L : V →ₗ[ℝ] V) (B : V →ₗ[ℝ] V →ₗ[ℝ] V) (D : TemporalBounds E J L B),
      D.M = M → ∀ (j : Variant) (v U : ℕ → V) (S : ℕ → ℝ) (N : ℕ) (τ : ℝ),
      0 < τ → (N : ℝ) * τ ≤ T → v 0 = U 0 → S 0 = 1 →
      IsTrajectory E B j v S N τ (τ * T⁻¹) →
      (∀ z, ‖J (E z)‖ ≤ M * τ ^ (-β) * ‖z‖) →
      (∀ m : ℕ, 0 < m → ∀ z, ‖L ((E ^ m) z)‖ ≤
        M * (((m : ℝ) * τ) ^ (-(1 / 2 : ℝ))) * ‖z‖) →
      (∀ i ≤ N, ‖J (U i)‖ ≤ M) →
      (∀ i < N, ‖U (i + 1) - U i‖ + ‖E (U i) - U i‖ ≤ M * τ) →
      ‖stageFilter E j (v 0) - U 0‖ ≤ K * τ →
      ‖J (stageFilter E j (v 0) - U 0)‖ ≤ K * τ ^ (1 - β) →
      (∀ n ≤ N, ‖stageDefectHistory E B .a U τ n‖ ≤ K * τ) →
      (∀ i < N, ‖J (velocityDefect E B .a τ U i)‖ ≤ K * τ ^ (1 - β)) →
      (∀ n ≤ N, ‖v n - U n‖ + |savError (τ * T⁻¹) S n| ≤ C * τ) ∧
      (τ ≤ τ₀ → ∀ n ≤ N, ‖J (stageFilter E j (v n) - U n)‖ ≤ C * τ ^ (1 - β)) := by
  let κ := T⁻¹
  let b : ℝ := 1 / 2
  let Cs := commonScalarConstant M κ
  let Cf := refinedVelocityConst M T
  let W := Cf * (1 + Cs) + Cs * T ^ b
  let Af := weakSingularGronwallFactor W b T * (2 * K + 1)
  let F := 4 * Real.exp 1 * M ^ 3
  let Smax := 3 * M ^ 2 + 4
  let Close := M * (Af + 3 * M ^ 2 + F * Af) + K
  let Cr := 2 * Af + M + F * Smax
  have hM : 0 ≤ M := zero_le_one.trans hM₁
  have hκ : 0 ≤ κ := inv_nonneg.mpr hT.le
  have hb₀ : 0 ≤ b := by norm_num [b]
  have hb₁ : b < 1 := by norm_num [b]
  have hCs : 0 ≤ Cs := by unfold Cs commonScalarConstant; positivity
  have hCf : 0 ≤ Cf := by unfold Cf refinedVelocityConst; positivity
  have hW : 0 ≤ W := by unfold W; positivity
  have hG : 0 ≤ weakSingularGronwallFactor W b T :=
    zero_le_one.trans (one_le_weak_singular_gronwall_factor hW hb₁ hT.le)
  have hAf : 0 ≤ Af := by unfold Af; positivity
  have hF : 0 ≤ F := by unfold F; positivity
  have hSmax : 0 ≤ Smax := by unfold Smax; positivity
  have hClose : 0 ≤ Close := by unfold Close; positivity
  have hCr : 0 ≤ Cr := by unfold Cr; positivity
  let d := min 1 (weakSingularBlockLength W b)
  have hd : 0 < d := lt_min zero_lt_one (weak_singular_block_length_pos hW hb₁)
  obtain ⟨τ₀, hτ₀, hτ₀d, hcap⟩ :=
    exists_power_step_threshold hClose hd zero_lt_one (sub_pos.mpr hβ₁)
  let Cbig := (3 * M ^ 2 + 3) / τ₀
  let C := Cr + Close + Cbig
  have hCbig : 0 ≤ Cbig := by unfold Cbig; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  have hCraw : Cr ≤ C := by unfold C; linarith
  have hCclose : Close ≤ C := by unfold C; linarith
  have hCb : Cbig ≤ C := by unfold C; linarith
  refine ⟨τ₀, hτ₀, C, hC, ?_⟩
  intro V _ _ E J L B D hDM j v U S N τ hτ hgrid hv0 hS0 steps hJ hL hU hinc hx0 hJx0 hdef₀ hdefβ
  let δ := τ * κ
  let Y := fun n => stageFilter E j (v n)
  let x := fun n => Y n - U n
  let X := fun n => ‖x n‖
  let η := fun n => |savError δ S n|
  let Z := fun n => X n + η n + τ
  let R := fun i => velocityDefect E B .a τ U i
  let g := fun i => stageSource E B .a (Y i) (U i) (sExact δ (i + 1)) (S (i + 1))
  let χ := fun n => stageDefectHistory E B .a U τ n
  have hδ : 0 ≤ δ := mul_nonneg hτ.le hκ
  have hδN : (N : ℝ) * δ ≤ 1 := by
    change (N : ℝ) * (τ * T⁻¹) ≤ 1
    rw [← mul_assoc, ← mul_inv_cancel₀ hT.ne']
    exact mul_le_mul_of_nonneg_right hgrid hκ
  have hη0 : η 0 = 0 := by simp [η, savError, sExact, hS0]
  have hη (n : ℕ) : 0 ≤ η n := abs_nonneg _
  have hX (n : ℕ) : 0 ≤ X n := norm_nonneg _
  have hU' (i : ℕ) (hi : i ≤ N) : ‖J (U i)‖ ≤ D.M := by rw [hDM]; exact hU i hi
  have hUb (n : ℕ) (hn : n ≤ N) :
      ‖v n - U n‖ + η n ≤ 3 * M ^ 2 + 3 := by
    simpa only [hDM] using bounded_raw_error D j v U S N hδ hv0 hS0 steps hU' n hn
  have hSav (n : ℕ) (hn : n ≤ N) : |S n| ≤ Smax := by
    have hs : sExact δ n ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) hδ)
    have ha := abs_add_le (S n - sExact δ n) (sExact δ n)
    rw [sub_add_cancel, abs_of_nonneg (show 0 ≤ sExact δ n from (Real.exp_pos _).le)] at ha
    have hb := hUb n hn
    dsimp only [Smax]
    change |S n| ≤ |S n - sExact δ n| + sExact δ n at ha
    change |S n| ≤ η n + sExact δ n at ha
    linarith only [ha, hs, hb, norm_nonneg (v n - U n)]
  have hscalar (i : ℕ) (hi : i < N) (hx : ‖J (x i)‖ ≤ 1) :
      η (i + 1) ≤ η i + Cs * τ * (X i + τ) := by
    have hinc' : ‖E (U i) - U i‖ ≤ D.M * τ := by
      rw [hDM]
      linarith only [hinc i hi, norm_nonneg (U (i + 1) - U i)]
    simpa only [hDM] using common_scalar_error D j (v i) (v (i + 1)) (U i)
      (S i) (S (i + 1)) i hτ.le hκ
      (s_horizon_of_le hδ (by omega) hδN) (hU' i hi.le) hinc' hx
      (by simpa only [hDM] using hSav (i + 1) (by omega)) (steps i hi)
  have hrec (i : ℕ) (hi : i < N) : x (i + 1) = E (x i) - τ • E (g i) - R i := by
    simpa only [x, Y, g, R, velocityDefect, force] using common_stage_error_step E B j
      (v i) (v (i + 1)) (U i) (U (i + 1)) (Real.exp_pos _).ne' (steps i hi)
  have hhistory (n : ℕ) (hn : n ≤ N) :
      stageError E .a Y U n =
        -τ • propagated E (fun i => E (g i)) n - (χ n - (E ^ n) (x 0)) := by
    have heq := propagated_error_with_initial E E τ x g R N hrec n hn
    change x n = _
    change x n = _ - _ - χ n at heq
    rw [heq, neg_smul]
    abel
  by_cases hsmall : τ ≤ τ₀
  · have hdle := hsmall.trans hτ₀d
    have hτ₁ : τ ≤ 1 := hdle.trans (min_le_left _ _)
    have hτf : τ ≤ weakSingularBlockLength W b := hdle.trans (min_le_right _ _)
    have hbase (n : ℕ) (hn : n ≤ N) : ‖χ n - (E ^ n) (x 0)‖ ≤ (2 * K) * τ := by
      have hi := (pow_contractive D n (x 0)).trans hx0
      linarith only [norm_sub_le (χ n) ((E ^ n) (x 0)), hdef₀ n hn, hi]
    have hprefix (n : ℕ) (hn : n ≤ N) (hpast : ∀ i < n, ‖J (x i)‖ ≤ 1) :
        ∀ i ≤ n, Z i ≤ Af * τ := by
      have hnt := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hτ.le).trans hgrid
      have hAf₀ : 0 ≤ (2 * K + 1) * τ := by positivity
      have hbnd := weak_singular_gronwall Z n hτ hW hb₀ hb₁ hAf₀ hnt hτf
      have hstep (m : ℕ) (hm : m ≤ n) : Z m ≤ (2 * K + 1) * τ +
          ∑ l ∈ range m, weakSingularKernel τ W b l * Z (m - 1 - l) := by
        have hmN := hm.trans hn
        have hstage : X m ≤ (2 * K) * τ + ∑ i ∈ range m,
            (Cf * τ) * lagPower τ b m i * (X i + η (i + 1)) := by
          simpa only [hDM] using refined_velocity_bound D .a Y U S m N hτ hδ hδN hmN hgrid
            _ (hhistory m hmN) (by simpa only [hDM] using hL) hU'
            (hbase m hmN) (fun i hi => hpast i (hi.trans_le hm))
        have hmT := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hτ.le).trans hnt
        have hsum := combined_stage_scalar X η m hτ hτ₁ hb₀ hmT hCs hCf hX hη hη0
          (fun i hi => hscalar i (hi.trans_le hmN) (hpast i (hi.trans_le hm))) hstage
        exact hsum.trans (add_le_add_right (le_of_eq (by ring)) _)
      intro i hi
      exact (hbnd hstep i hi).trans_eq (by unfold Af; ring)
    have hpower : τ * τ ^ (-β) = τ ^ (1 - β) := by
      calc
        _ = τ ^ (1 : ℝ) * τ ^ (-β) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hτ]; congr 1
    have hlocal (n : ℕ) (hn : n ≤ N) (hpast : ∀ i < n, ‖J (x i)‖ ≤ 1) :
        ‖J (x n)‖ ≤ Close * τ ^ (1 - β) := by
      have hτp : 0 ≤ τ ^ (1 - β) := Real.rpow_nonneg hτ.le _
      cases n with
      | zero =>
        exact hJx0.trans (mul_le_mul_of_nonneg_right (by
          unfold Close
          linarith only [show 0 ≤ M * (Af + 3 * M ^ 2 + F * Af) by positivity]) hτp)
      | succ i =>
        have hi : i < N := by omega
        have hp := hprefix (i + 1) hn hpast
        have hXi : X i ≤ Af * τ := by
          have h := hp i (by omega)
          dsimp only [Z] at h
          linarith only [h, hη i, hτ.le]
        have hηi : η (i + 1) ≤ Af := by
          have h := hp (i + 1) le_rfl
          dsimp only [Z] at h
          linarith only [h, hX (i + 1), hτ.le, mul_le_of_le_one_right hAf hτ₁]
        have hsg : ‖g i‖ ≤ 3 * M ^ 2 + F * Af := by
          have hb := source_bound D .a (Y i) (U i) (S := S (i + 1))
            (Real.exp_pos _) (inv_sExact_le _ (s_horizon_of_le hδ (by omega) hδN))
            (hU' i hi.le) (hpast i (by omega))
          change ‖g i‖ ≤ 3 * D.M ^ 2 * ‖J (x i)‖ + (4 * Real.exp 1 * D.M ^ 3) * η (i + 1) at hb
          rw [hDM] at hb
          have hc : 3 * M ^ 2 * ‖J (x i)‖ ≤ 3 * M ^ 2 :=
            (mul_le_mul_of_nonneg_left (hpast i (by omega))
              (show 0 ≤ 3 * M ^ 2 by positivity)).trans_eq (mul_one _)
          exact hb.trans (add_le_add hc (mul_le_mul_of_nonneg_left hηi hF))
        have hR : ‖J (R i)‖ ≤ K * τ ^ (1 - β) := hdefβ i hi
        have hE := (hJ (x i)).trans (mul_le_mul_of_nonneg_left hXi (by positivity))
        have hEg := (hJ (g i)).trans (mul_le_mul_of_nonneg_left hsg (by positivity))
        rw [show M * τ ^ (-β) * (Af * τ) = M * Af * τ ^ (1 - β) by
          rw [← hpower]; ring] at hE
        have hsmallG : τ * ‖J (E (g i))‖ ≤ M * (3 * M ^ 2 + F * Af) * τ ^ (1 - β) := by
          calc
            _ ≤ τ * (M * τ ^ (-β) * (3 * M ^ 2 + F * Af)) := mul_le_mul_of_nonneg_left hEg hτ.le
            _ = _ := by rw [← hpower]; ring
        rw [hrec i hi, map_sub, map_sub, map_smul]
        have hsum := (norm_sub_le (J (E (x i)) - τ • J (E (g i))) (J (R i))).trans
          (add_le_add_right (norm_sub_le _ _) _)
        rw [norm_smul, Real.norm_of_nonneg hτ.le] at hsum
        unfold Close
        linarith only [hsum, hE, hsmallG, hR,
          show (M * (Af + 3 * M ^ 2 + F * Af) + K) * τ ^ (1 - β) =
            M * Af * τ ^ (1 - β) + M * (3 * M ^ 2 + F * Af) * τ ^ (1 - β) +
              K * τ ^ (1 - β) by ring]
    have hstage : ∀ n ≤ N, ‖J (x n)‖ ≤ Close * τ ^ (1 - β) := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro hn
        exact hlocal n hn fun i hi => (ih i hi (hi.le.trans hn)).trans (hcap hτ.le hsmall)
    have hphys := hprefix N le_rfl (fun i hi => (hstage i hi.le).trans (hcap hτ.le hsmall))
    refine ⟨?_, fun _ n hn => (hstage n hn).trans
      (mul_le_mul_of_nonneg_right hCclose (Real.rpow_nonneg hτ.le _))⟩
    intro n hn
    suffices hraw : ‖v n - U n‖ + η n ≤ Cr * τ from
      hraw.trans (mul_le_mul_of_nonneg_right hCraw hτ.le)
    cases j with
    | a =>
      have h := hphys n hn
      change ‖v n - U n‖ + η n + τ ≤ Af * τ at h
      have hCrAf : Af ≤ Cr := by unfold Cr; nlinarith only [hAf, hM, mul_nonneg hF hSmax]
      linarith only [h, hτ.le, mul_le_mul_of_nonneg_right hCrAf hτ.le]
    | b =>
      cases n with
      | zero => simpa [hv0, hη0] using mul_nonneg hCr hτ.le
      | succ i =>
        have hi : i < N := by omega
        have hXi : X i ≤ Af * τ := by
          have h := hphys i hi.le
          dsimp only [Z] at h
          linarith only [h, hη i, hτ.le]
        have hηi : η (i + 1) ≤ Af * τ := by
          have h := hphys (i + 1) hn
          dsimp only [Z] at h
          linarith only [h, hX (i + 1), hτ.le]
        have hYG : ‖B (E (v i)) (E (v i))‖ ≤ 4 * M ^ 3 := by
          have hy := norm_add_le (J (x i)) (J (U i))
          rw [← map_add, show x i + U i = E (v i) by simp [x, Y, stageFilter]] at hy
          have hsmalli := (hstage i hi.le).trans (hcap hτ.le hsmall)
          have hy' : ‖J (E (v i))‖ ≤ 2 * D.M := by
            rw [hDM]
            linarith only [hy, hsmalli, hU i hi.le, hM₁]
          simpa only [hDM] using (convection_stage_bounds D _ _ hy' (hU' i hi.le)).1
        have hsInv := inv_sExact_le (i + 1) (s_horizon_of_le hδ (by omega) hδN)
        have hcoef : |τ / sExact δ (i + 1) * S (i + 1)| ≤ (Real.exp 1 * τ) * Smax := by
          have hs : 0 ≤ sExact δ (i + 1) := (Real.exp_pos _).le
          rw [abs_mul, abs_of_nonneg (div_nonneg hτ.le hs), div_eq_mul_inv,
            mul_comm (Real.exp 1) τ]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hsInv hτ.le) (hSav (i + 1) hn)
            (abs_nonneg _) (by positivity)
        have hg : ‖(τ / sExact δ (i + 1) * S (i + 1)) • B (E (v i)) (E (v i))‖ ≤
            F * Smax * τ := by
          rw [norm_smul, Real.norm_eq_abs]
          exact (mul_le_mul hcoef hYG (norm_nonneg _) (by positivity)).trans_eq (by unfold F; ring)
        rw [lrib_raw_error_unfiltered E B (v i) (v (i + 1)) (U i) (U (i + 1)) (steps i hi)]
        let load := (τ / sExact δ (i + 1) * S (i + 1)) • B (E (v i)) (E (v i))
        have ha := (norm_sub_le (E (v i) - U i + (U i - U (i + 1))) load).trans
          (add_le_add_right (norm_add_le (E (v i) - U i) (U i - U (i + 1))) ‖load‖)
        change ‖E (v i) - U i + (U i - U (i + 1)) - load‖ ≤
          X i + ‖U i - U (i + 1)‖ + ‖load‖ at ha
        change ‖load‖ ≤ F * Smax * τ at hg
        change ‖E (v i) - U i + (U i - U (i + 1)) - load‖ + η (i + 1) ≤ Cr * τ
        rw [norm_sub_rev (U i) (U (i + 1))] at ha
        unfold Cr
        linarith only [ha, hXi, hg, hηi, hinc i hi, norm_nonneg (E (U i) - U i),
          show (2 * Af + M + F * Smax) * τ = 2 * (Af * τ) + M * τ + F * Smax * τ by ring]
  · refine ⟨?_, fun h => False.elim (hsmall h)⟩
    intro n hn
    exact (hUb n hn).trans (calc
      _ = Cbig * τ₀ := (div_mul_cancel₀ _ hτ₀.ne').symm
      _ ≤ Cbig * τ := mul_le_mul_of_nonneg_left (le_of_not_ge hsmall) hCbig
      _ ≤ C * τ := mul_le_mul_of_nonneg_right hCb hτ.le)

end LRISAV
