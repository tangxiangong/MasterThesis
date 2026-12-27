import CNSAV.Band
import CNSAV.LocalizedBudget
import Mathlib.Analysis.Seminorm
import Mathlib.Analysis.SpecificLimits.Basic

/-! The spectral estimates on either side of the startup scale are summable
in the maximum norm, with a bound independent of the active bands. -/

namespace CNSAV
open scoped BigOperators

private theorem int_geometric_bound {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (s : Finset ℤ) :
    (∑ k ∈ s, q ^ k.natAbs) ≤ 2 * (1 - q)⁻¹ := by
  have on_sign (u : Finset ℤ) (inj : Set.InjOn Int.natAbs (u : Set ℤ)) :
      (∑ k ∈ u, q ^ k.natAbs) ≤ (1 - q)⁻¹ := by
    rw [← Finset.sum_image (f := (q ^ ·)) inj, ← tsum_geometric_of_lt_one hq hq1]
    exact (summable_geometric_of_lt_one hq hq1).sum_le_tsum _ (fun n _ => pow_nonneg hq n)
  have lo := on_sign (s.filter (fun k => k ≤ 0)) (by
    intro x hx y hy eq
    have e : (x.natAbs : ℤ) = (y.natAbs : ℤ) := congrArg (fun n : ℕ => (n : ℤ)) eq
    rw [Int.ofNat_natAbs_of_nonpos (Finset.mem_filter.mp hx).2,
      Int.ofNat_natAbs_of_nonpos (Finset.mem_filter.mp hy).2] at e
    exact neg_injective e)
  have hi := on_sign (s.filter (fun k => ¬k ≤ 0)) (by
    intro x hx y hy eq
    have e : (x.natAbs : ℤ) = (y.natAbs : ℤ) := congrArg (fun n : ℕ => (n : ℤ)) eq
    rwa [Int.natAbs_of_nonneg (le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hx).2)),
      Int.natAbs_of_nonneg (le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hy).2))] at e)
  rw [← Finset.sum_filter_add_sum_filter_not s (fun k => k ≤ 0)]
  linarith

/-- The frequency contributions of a discrete Stokes error admit a uniform
maximum-norm bound when the low and high bands obey their respective
geometric decay estimates. The scale δ is the first time step and N counts
the Crank–Nicolson steps. The constant is independent of both the spatial
space and the set of active bands. -/
theorem stokes_band_sum {α A L Hc M : ℝ} (ha : α < 1)
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hh : 0 ≤ Hc) (hm : 0 ≤ M) :
    ∃ C ≥ 0, ∀ {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      (J : H ≃L[ℝ] V) (linf : Seminorm ℝ V) (s : Finset ℤ) (δ : ℝ)
      (b : ∀ k : ℤ, StokesBand J ((2 : ℝ) ^ k / δ)) (v : V) (N : ℕ),
      0 < δ → ((N : ℝ) + 2) * δ ^ (1/4 : ℝ) ≤ M →
      (∀ z, linf z ≤ A * Real.sqrt (‖z‖ * ‖stokesOperator J z‖)) →
      (∑ k ∈ s, (b k).P v) = v →
      (∀ k : ℤ, let r := (2 : ℝ) ^ k / δ; r * δ ≤ 1 →
        Real.sqrt r * ‖(b k).P v‖ ≤ L * (r * δ) ^ (1 - α)) →
      (∀ k : ℤ, let r := (2 : ℝ) ^ k / δ; 1 < r * δ →
        Real.sqrt r * ‖(b k).P v‖ ≤
          Hc * ((δ * r)⁻¹ + ((N : ℝ) + 2) * r ^ (-(1/4 : ℝ)) + (δ * r) ^ (-(1/2 : ℝ)))) →
      linf v ≤ C := by
  let p := min (1 - α) (1/4 : ℝ)
  have hp : 0 < p := lt_min (sub_pos.mpr ha) (by norm_num)
  have pα : p ≤ 1 - α := min_le_left _ _
  have p4 : p ≤ 1/4 := min_le_right _ _
  let q := (2 : ℝ) ^ (-p)
  have hq : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hp)
  let D := L + Hc * (2 + M)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let G := A * Real.sqrt 2 * D
  have hG : 0 ≤ G := by dsimp [G]; positivity
  refine ⟨G * (2 * (1 - q)⁻¹),
    mul_nonneg hG (mul_nonneg (by norm_num) (inv_nonneg.mpr (sub_nonneg.mpr hq1.le))), ?_⟩
  intro H V _ _ _ _ _ _ J linf s δ b v N hδ budget agmon decomposition low high
  have qpow (n : ℕ) : q ^ n = ((2 : ℝ) ^ (n : ℤ)) ^ (-p) := by
    dsimp [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      mul_comm (-p), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, zpow_natCast]
  have bandBound (k : ℤ) : Real.sqrt ((2 : ℝ) ^ k / δ) * ‖(b k).P v‖ ≤ D * q ^ k.natAbs := by
    let x := (2 : ℝ) ^ k
    let r := x / δ
    have hx : 0 < x := zpow_pos (by norm_num) _
    have rδ : r * δ = x := div_mul_cancel₀ _ hδ.ne'
    have δr : δ * r = x := (mul_comm _ _).trans rδ
    change Real.sqrt r * ‖(b k).P v‖ ≤ _
    by_cases hk : k ≤ 0
    · have x1 : x ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) hk
      have geo : x ^ p = q ^ k.natAbs := by
        rw [qpow]
        dsimp [x]
        rw [Int.ofNat_natAbs_of_nonpos hk, zpow_neg, Real.inv_rpow (by positivity),
          Real.rpow_neg (by positivity), inv_inv]
      calc
        _ ≤ L * (r * δ) ^ (1 - α) := low k (rδ.trans_le x1)
        _ ≤ L * x ^ p := by
          rw [rδ]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hx x1 pα) hL
        _ ≤ D * q ^ k.natAbs := by
          rw [geo]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity : 0 ≤ Hc * (2 + M)))
            (pow_nonneg hq _)
    · have x1 : 1 < x := (one_lt_zpow_iff_right₀ (by norm_num)).mpr (lt_of_not_ge hk)
      have geo : x ^ (-p) = q ^ k.natAbs := by
        rw [qpow, Int.natAbs_of_nonneg (le_of_lt (lt_of_not_ge hk))]
      have inv : (δ * r)⁻¹ ≤ x ^ (-p) := by
        rw [δr, ← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le x1.le (by linarith)
      have half : (δ * r) ^ (-(1/2 : ℝ)) ≤ x ^ (-p) := by
        rw [δr]
        exact Real.rpow_le_rpow_of_exponent_le x1.le (by linarith)
      have rescale : r ^ (-(1/4 : ℝ)) = δ ^ (1/4 : ℝ) * x ^ (-(1/4 : ℝ)) := by
        dsimp [r]
        rw [Real.div_rpow hx.le hδ.le, Real.rpow_neg hδ.le, div_inv_eq_mul, mul_comm]
      have step : ((N : ℝ) + 2) * r ^ (-(1/4 : ℝ)) ≤ M * x ^ (-p) := by
        rw [rescale, ← mul_assoc]
        exact mul_le_mul budget (Real.rpow_le_rpow_of_exponent_le x1.le (by linarith))
          (Real.rpow_nonneg hx.le _) hm
      calc
        _ ≤ Hc * ((δ * r)⁻¹ + ((N : ℝ) + 2) * r ^ (-(1/4 : ℝ)) +
            (δ * r) ^ (-(1/2 : ℝ))) := high k (rδ ▸ x1)
        _ ≤ Hc * (x ^ (-p) + M * x ^ (-p) + x ^ (-p)) :=
          mul_le_mul_of_nonneg_left (add_le_add (add_le_add inv step) half) hh
        _ = Hc * (2 + M) * q ^ k.natAbs := by rw [← geo]; ring
        _ ≤ D * q ^ k.natAbs := by
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hL) (pow_nonneg hq _)
  have seminormBound (k : ℤ) : linf ((b k).P v) ≤ G * q ^ k.natAbs := by
    let r := (2 : ℝ) ^ k / δ
    let z := (b k).P v
    have hr : 0 < r := div_pos (zpow_pos (by norm_num) _) hδ
    have lift := mul_le_mul_of_nonneg_left ((b k).upper v) (norm_nonneg z)
    change ‖z‖ * ‖stokesOperator J z‖ ≤ ‖z‖ * (2 * r * ‖z‖) at lift
    calc
      linf z ≤ A * Real.sqrt (‖z‖ * ‖stokesOperator J z‖) := agmon z
      _ ≤ A * Real.sqrt (‖z‖ * (2 * r * ‖z‖)) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt lift) hA
      _ = A * Real.sqrt 2 * (Real.sqrt r * ‖z‖) := by
        rw [show ‖z‖ * (2 * r * ‖z‖) = 2 * (r * ‖z‖^2) by ring,
          Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul hr.le,
          Real.sqrt_sq (norm_nonneg z)]
        ring
      _ ≤ G * q ^ k.natAbs := by
        simpa only [G, mul_assoc] using
          mul_le_mul_of_nonneg_left (bandBound k) (mul_nonneg hA (Real.sqrt_nonneg 2))
  have triangle (u : Finset ℤ) : linf (∑ k ∈ u, (b k).P v) ≤ ∑ k ∈ u, linf ((b k).P v) := by
    induction u using Finset.induction_on with
    | empty => simp
    | insert a u ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (map_add_le_add linf _ _).trans (add_le_add_left ih _)
  calc
    linf v = linf (∑ k ∈ s, (b k).P v) := congrArg linf decomposition.symm
    _ ≤ ∑ k ∈ s, linf ((b k).P v) := triangle s
    _ ≤ ∑ k ∈ s, G * q ^ k.natAbs := Finset.sum_le_sum (fun k _ => seminormBound k)
    _ = G * ∑ k ∈ s, q ^ k.natAbs := (Finset.mul_sum ..).symm
    _ ≤ G * (2 * (1 - q)⁻¹) := mul_le_mul_of_nonneg_left (int_geometric_bound hq hq1 s) hG

/-- The lower grading bound controls the step count on the scale of the
startup interval. The estimate includes the endpoint grading exponent
α = 3/4 and both backward Euler steps. -/
theorem graded_band_step_count {T α G D R P g V₀ S₀ : ℝ}
    (hT : 0 < T) (ar : 3/4 ≤ α ∧ α < 1) (hg : 0 < g) :
    ∃ M ≥ 0, ∀ (N : ℕ) (t : ℕ → ℝ) (τ : ℝ),
      TwoSidedMesh N t T τ α G D R P g V₀ S₀ → τ ≤ 1 →
      ((N : ℝ) + 2) * (t 1) ^ (1/4 : ℝ) ≤ M := by
  let B := max 0 ((max D T)^α/g*(∫ x in (0 : ℝ)..T, x^(-α)))
  have hB : 0 ≤ B := le_max_left _ _
  refine ⟨|V₀| * (B + 2), by positivity, ?_⟩
  intro N t τ mesh small
  have hp : 0 < τ := mesh.tau_pos
  have count := mesh_counting_budget mesh.toMeshBounds (q := 0) hg
    (by linarith [ar.1]) (by linarith [ar.2]) hT hp.le mesh.lower N le_rfl
  simp only [Real.rpow_zero, sub_zero, zero_sub, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one] at count
  have nτ : (N : ℝ) * τ ≤ B := by
    apply le_of_mul_le_mul_right _ hp
    calc
      (N : ℝ) * τ * τ = τ^2 * (N : ℝ) := by ring
      _ ≤ _ := count.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hp.le)
  have hδ : 0 < t 1 := by rw [← mesh.zero]; exact mesh.increasing (by decide)
  have firstStep : (t 1) ^ (1/4 : ℝ) ≤ |V₀| * τ :=
    ((Real.rpow_le_rpow_of_exponent_ge hδ (mesh.start_le.trans small)
      (by linarith [ar.1] : 1 - α ≤ 1/4)).trans mesh.start_upper).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) hp.le)
  calc
    _ ≤ ((N : ℝ) + 2) * (|V₀| * τ) :=
      mul_le_mul_of_nonneg_left firstStep (by positivity)
    _ = |V₀| * ((N : ℝ) * τ + 2 * τ) := by ring
    _ ≤ |V₀| * (B + 2) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)

end CNSAV
