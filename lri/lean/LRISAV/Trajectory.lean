import LRISAV.Step

/-! Global well-posedness and norm bounds for both discrete trajectories. -/

namespace LRISAV
open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- On a grid with damping `δ n ≥ 0` and coupling weight `α n`, there
is a unique sequence of velocity/scalar pairs starting at `initial`
that satisfies the actual SAV equations at every step. -/
theorem unique_sav_trajectory (E : H → H) (B : H → H → H) (j : Variant)
    (δ α : ℕ → ℝ) (hδ : ∀ n, 0 ≤ δ n) (initial : H × ℝ) :
    ∃! z : ℕ → H × ℝ, z 0 = initial ∧ ∀ n,
      IsStep (E (z n).1) (force E B (z n).1 j) (δ n) (α n) (z n).2 (z (n+1)).1 (z (n+1)).2 := by
  let next (n : ℕ) (p : H × ℝ) : H × ℝ :=
    let w := E p.1
    let f := force E B p.1 j
    let s := scalar w f (δ n) (α n) p.2
    (velocity w f (α n) s, s)
  let z (n : ℕ) : H × ℝ := Nat.rec (motive := fun _ => H × ℝ) initial next n
  have step (n : ℕ) : IsStep (E (z n).1) (force E B (z n).1 j) (δ n) (α n) (z n).2
      (z (n+1)).1 (z (n+1)).2 :=
    (step_iff_elimination _ _ _ (hδ n)).mpr ⟨rfl, rfl⟩
  refine ⟨z, ⟨rfl, step⟩, ?_⟩
  rintro w ⟨w₀, hw⟩
  funext n
  induction n with
  | zero => exact w₀
  | succ n ih =>
    have h := hw n
    rw [ih] at h
    exact (existsUnique_step E B (z n).1 j (hδ n)).unique h (step n)

/-- A contractive Stokes filter bounds the energy at every node by the
initial energy. This uniform bound is used in the large-step part of
the error theorem. -/
theorem trajectory_energy_bound (E : H → H) (B : H → H → H) (j : Variant)
    (δ α : ℕ → ℝ) (z : ℕ → H × ℝ) (hδ : ∀ n, 0 ≤ δ n) (hE : ∀ v, ‖E v‖ ≤ ‖v‖)
    (hstep : ∀ n, IsStep (E (z n).1) (force E B (z n).1 j) (δ n) (α n) (z n).2
      (z (n+1)).1 (z (n+1)).2) (n : ℕ) :
    energy (z n).1 (z n).2 ≤ energy (z 0).1 (z 0).2 := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (energy_nonincreasing _ _ _ _ (hδ n) (hE _) (hstep n)).trans ih

end LRISAV
