import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The block argument for a discrete Volterra inequality. -/

namespace LRISAV
open Finset
open scoped BigOperators

/-- For a nonnegative lag kernel `k`, assume cumulative mass at most
`1/2` over `b` steps and at most `C` over the entire history through
`N`. A sequence `Z` satisfying the Volterra recurrence with source
`a` is bounded by `2a (1 + 2C)^(n/b)` at node `n ≤ N`. Thus a bounded
number of blocks gives a bound uniform in the step count. -/
theorem volterra_block_bound (Z k : ℕ → ℝ) (N b : ℕ) (hb : 0 < b) {a C : ℝ}
    (ha : 0 ≤ a) (hC : 0 ≤ C) (hk : ∀ j, 0 ≤ k j)
    (hshort : (∑ j ∈ range b, k j) ≤ 1 / 2)
    (htotal : (∑ j ∈ range N, k j) ≤ C)
    (step : ∀ n ≤ N, Z n ≤ a + ∑ j ∈ range n, k j * Z (n - 1 - j)) :
    ∀ n ≤ N, Z n ≤ 2 * a * (1 + 2 * C) ^ (n / b) := by
  let g := 1 + 2 * C
  let M := fun q : ℕ => 2 * a * g ^ q
  have hg : 1 ≤ g := by dsimp [g]; linarith
  have hM : ∀ q, 0 ≤ M q := fun q =>
    mul_nonneg (by positivity) (pow_nonneg (zero_le_one.trans hg) q)
  have hmono {p q : ℕ} (hpq : p ≤ q) : M p ≤ M q :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hg hpq) (by positivity)
  intro n
  change n ≤ N → Z n ≤ M (n / b)
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    let q := n / b
    let d := n % b
    change Z n ≤ M q
    have hdn : d ≤ n := Nat.mod_le _ _
    have hdiv : b * q + d = n := Nat.div_add_mod _ _
    have short_mass : (∑ j ∈ range d, k j) ≤ 1 / 2 :=
      (sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (Nat.mod_lt n hb).le)
        (fun j _ _ => hk j)).trans hshort
    have short_history : (∑ j ∈ range d, k j * Z (n - 1 - j)) ≤ M q / 2 := by
      calc
        (∑ j ∈ range d, k j * Z (n - 1 - j)) ≤ ∑ j ∈ range d, k j * M q := by
          apply sum_le_sum
          intro j hj
          have hj' := mem_range.mp hj
          have hpast : n - 1 - j < n := by omega
          refine mul_le_mul_of_nonneg_left
            ((ih _ hpast (hpast.le.trans hn)).trans (hmono ?_)) (hk j)
          exact Nat.div_le_div_right hpast.le
        _ = (∑ j ∈ range d, k j) * M q := by rw [sum_mul]
        _ ≤ M q / 2 := by
          linarith only [mul_le_mul_of_nonneg_right short_mass (hM q)]
    have long_history :
        a + (∑ j ∈ Ico d n, k j * Z (n - 1 - j)) ≤ M q / 2 := by
      by_cases hq : q = 0
      · have hdn' : d = n := by simpa [hq] using hdiv
        simp [hdn', hq, M]
      · let p := q - 1
        have hqp : q = p + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero hq)).symm
        have long_mass : (∑ j ∈ Ico d n, k j) ≤ C := by
          apply le_trans _ htotal
          apply sum_le_sum_of_subset_of_nonneg
          · intro j hj
            exact mem_range.mpr ((mem_Ico.mp hj).2.trans_le hn)
          · exact fun j _ _ => hk j
        have hlong : (∑ j ∈ Ico d n, k j * Z (n - 1 - j)) ≤ C * M p := by
          calc
            (∑ j ∈ Ico d n, k j * Z (n - 1 - j)) ≤ ∑ j ∈ Ico d n, k j * M p := by
              apply sum_le_sum
              intro j hj
              have hj' := mem_Ico.mp hj
              have hpast : n - 1 - j < n := by omega
              have hlt : (n - 1 - j) / b < q := by
                apply (Nat.div_lt_iff_lt_mul hb).mpr
                rw [Nat.mul_comm q b]
                omega
              refine mul_le_mul_of_nonneg_left
                ((ih _ hpast (hpast.le.trans hn)).trans (hmono ?_)) (hk j)
              dsimp [p]
              omega
            _ = (∑ j ∈ Ico d n, k j) * M p := by rw [sum_mul]
            _ ≤ C * M p := mul_le_mul_of_nonneg_right long_mass (hM p)
        have hM₀ : 2 * a ≤ M p := by simpa [M] using hmono (Nat.zero_le p)
        have hMnext : M q = M p * (1 + 2 * C) := by
          rw [hqp]
          simp only [M, pow_succ, mul_assoc, g]
        linarith only [hlong, hM₀, hMnext]
    have hs := step n hn
    rw [← sum_range_add_sum_Ico _ hdn] at hs
    linarith only [hs, short_history, long_history]

/-- The same block bound holds when the recurrence is available only while
every preceding node satisfies a provisional bound `ρ`. The envelope
at the last node must be at most `ρ`. -/
theorem volterra_first_exit (Z k : ℕ → ℝ) (N b : ℕ) (hb : 0 < b) {a C ρ : ℝ}
    (ha : 0 ≤ a) (hC : 0 ≤ C) (hk : ∀ j, 0 ≤ k j)
    (hshort : (∑ j ∈ range b, k j) ≤ 1 / 2)
    (htotal : (∑ j ∈ range N, k j) ≤ C)
    (hcap : 2 * a * (1 + 2 * C) ^ (N / b) ≤ ρ)
    (step : ∀ n ≤ N, (∀ j < n, Z j ≤ ρ) →
        Z n ≤ a + ∑ j ∈ range n, k j * Z (n - 1 - j)) :
    ∀ n ≤ N, Z n ≤ 2 * a * (1 + 2 * C) ^ (n / b) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    have htotal' : (∑ j ∈ range n, k j) ≤ C :=
      (sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hn)
        (fun j _ _ => hk j)).trans htotal
    have hg : 1 ≤ 1 + 2 * C := by linarith
    refine volterra_block_bound Z k n b hb ha hC hk hshort htotal' ?_ n le_rfl
    intro m hm
    apply step m (hm.trans hn)
    intro j hj
    have hjn := hj.trans_le hm
    have hp := pow_le_pow_right₀ hg (Nat.div_le_div_right (hjn.le.trans hn) :
      j / b ≤ N / b)
    exact (ih j hjn (hjn.le.trans hn)).trans
      ((mul_le_mul_of_nonneg_left hp (by positivity)).trans hcap)

end LRISAV
