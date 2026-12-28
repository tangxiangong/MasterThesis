import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Semiring

/-! An orthonormal family of annular probes turns a pairing of order
`j ^ (-1/3)` into a logarithmic lower bound for the squared load norm.
The finite interval of probe indices is chosen so that the exponentially
growing spatial approximation error is still negligible. -/

namespace CNSAV.Rough

open Filter
open scoped Topology RealInnerProductSpace

private theorem eventually_small_error {c C : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, 2 * C * (x ^ (1 / 3 : ℝ) * Real.exp (-4 * x)) ≤ c / 2 := by
  have hh := (tendsto_const_nhds (x := 2 * C)).mul
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 3) 4 (by norm_num))
  rw [mul_zero] at hh
  exact (hh.eventually (gt_mem_nhds (show (0 : ℝ) < c / 2 by positivity))).mono
    fun _ h => h.le

private theorem block_lower {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c D : ℝ} (hc : 0 < c) (hd : 0 < D)
    {m : ℕ} (hm : 1 ≤ m) (v : ℕ → E) (G : E) (hv : Orthonormal ℝ v)
    (hpair : ∀ j ∈ Finset.Ico m (m + m),
      c / 2 ≤ 2 * (m : ℝ) ^ (1 / 3 : ℝ) * D * |⟪G, v j⟫|) :
    c ^ 2 / (16 * D ^ 2) * (m : ℝ) ^ (1 / 3 : ℝ) ≤ ‖G‖ ^ 2 := by
  let p : ℝ := (m : ℝ) ^ (1 / 3 : ℝ)
  have hp : 0 < p := Real.rpow_pos_of_pos (by exact_mod_cast hm) _
  have hcube : p ^ 3 = (m : ℝ) := by
    dsimp [p]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ (m : ℝ))]
    norm_num
  have hc2 : 0 ≤ c / 2 := by positivity
  have total : (m : ℝ) * (c / 2) ^ 2 ≤ (2 * p * D) ^ 2 * ‖G‖ ^ 2 := by
    calc
      (m : ℝ) * (c / 2) ^ 2 =
          ∑ j ∈ Finset.Ico m (m + m), (c / 2) ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.Ico m (m + m), (2 * p * D * |⟪G, v j⟫|) ^ 2 := by
        apply Finset.sum_le_sum
        intro j hj
        exact pow_le_pow_left₀ hc2 (hpair j hj) 2
      _ = (2 * p * D) ^ 2 * ∑ j ∈ Finset.Ico m (m + m), ‖⟪v j, G⟫‖ ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [Real.norm_eq_abs, real_inner_comm G (v j), mul_pow]
      _ ≤ (2 * p * D) ^ 2 * ‖G‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (hv.sum_inner_products_le G) (sq_nonneg _)
  rw [← hcube] at total
  calc
    c ^ 2 / (16 * D ^ 2) * p =
        p ^ 3 * (c / 2) ^ 2 / (2 * p * D) ^ 2 := by
      field_simp [hp.ne', hd.ne']
      ring
    _ ≤ ‖G‖ ^ 2 := (div_le_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using total)

/-- If the unnormalized pairings satisfy an eventual lower bound of order
`j ^ (-1/3)` and their discrete approximations have errors at most
`C * h * exp (2 * j)`, then the squared discrete norm is bounded below by
a positive multiple of `log (1 / h) ^ (1/3)` for all sufficiently small
positive mesh widths `h`. The threshold is independent of the Hilbert
space, the approximating load, and the orthonormal probes. -/
theorem log_lower {D C : ℝ} (hd : 0 < D) (hc : 0 ≤ C) (pair : ℕ → ℝ)
    (sig : ∃ c : ℝ, 0 < c ∧ ∀ᶠ j : ℕ in atTop,
      c ≤ (j : ℝ) ^ (1 / 3 : ℝ) * |pair j|) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ),
      ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        (v : ℕ → E) (G : E), Orthonormal ℝ v →
          (∀ j : ℕ, |D * ⟪G, v j⟫ - pair j| ≤ C * h * Real.exp (2 * (j : ℝ))) →
            a * (Real.log (1 / h)) ^ (1 / 3 : ℝ) ≤ ‖G‖ ^ 2 := by
  obtain ⟨c, hcp, hsig⟩ := sig
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hsig
  obtain ⟨X, hX⟩ := eventually_atTop.mp (eventually_small_error (C := C) hcp)
  refine ⟨c ^ 2 / (256 * D ^ 2), by positivity, ?_⟩
  let L := fun h : ℝ => Real.log (1 / h)
  let X₀ := 16 + 8 * (J : ℝ) + 8 * max X 0
  have hL : Tendsto L (𝓝[>] (0 : ℝ)) atTop := by
    simpa only [L, one_div, Function.comp_def] using
      Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  filter_upwards [hL.eventually_ge_atTop X₀,
    self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with h hLbig hh
  have hhpos : 0 < h := hh
  let m := ⌊L h / 8⌋₊
  have hLX : 16 + 8 * (J : ℝ) + 8 * max X 0 ≤ L h := hLbig
  have hL16 : 16 ≤ L h :=
    le_trans (by linarith only [Nat.cast_nonneg (α := ℝ) J, le_max_right X 0]) hLX
  have hm_le : (m : ℝ) ≤ L h / 8 := Nat.floor_le (by linarith)
  have hm_add : L h / 8 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hm1 : 1 ≤ m := by
    apply (Nat.one_le_floor_iff _).2
    linarith
  have hmJ : J ≤ m := by
    by_cases h0 : J = 0
    · simp [h0]
    · apply (Nat.le_floor_iff' h0).2
      linarith only [hLX, le_max_right X 0]
  have hmX : X ≤ (m : ℝ) := by
    linarith only [hLX, hm_add, le_max_left X 0, Nat.cast_nonneg (α := ℝ) J]
  have hlog : L h ≤ 16 * (m : ℝ) := by
    have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    linarith only [hm_add, h1]
  have hexp : Real.exp (-L h) = h := by
    simp [L, one_div, Real.log_inv, Real.exp_log hhpos]
  have hsmall := hX (m : ℝ) hmX
  intro E _ _ v G hv herr
  have hblock : ∀ j ∈ Finset.Ico m (m + m),
      c / 2 ≤ 2 * (m : ℝ) ^ (1 / 3 : ℝ) * D * |⟪G, v j⟫| := by
    intro j hj
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hj
    have hcast : (j : ℝ) ≤ 2 * (m : ℝ) := by
      exact_mod_cast (show j ≤ 2 * m by omega)
    have hjp : (j : ℝ) ^ (1 / 3 : ℝ) ≤ 2 * (m : ℝ) ^ (1 / 3 : ℝ) := by
      calc
        _ ≤ (2 * (m : ℝ)) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hcast (by norm_num)
        _ = (2 : ℝ) ^ (1 / 3 : ℝ) * (m : ℝ) ^ (1 / 3 : ℝ) :=
          Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) (by positivity)
    have he : h * Real.exp (2 * (j : ℝ)) ≤ Real.exp (-4 * (m : ℝ)) := by
      rw [← hexp, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [hm_le, hcast])
    have triangle := abs_add_le (D * ⟪G, v j⟫) (-(D * ⟪G, v j⟫ - pair j))
    have hsum : D * ⟪G, v j⟫ + -(D * ⟪G, v j⟫ - pair j) = pair j := by ring
    rw [hsum, abs_neg, abs_mul, abs_of_pos hd] at triangle
    have herror : |D * ⟪G, v j⟫ - pair j| ≤ C * Real.exp (-4 * (m : ℝ)) := by
      exact (herr j).trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left he hc)
    have hcomp := add_le_add_left herror (D * |⟪G, v j⟫|)
    have cmp :=
      mul_le_mul_of_nonneg_left (triangle.trans hcomp)
        (show 0 ≤ 2 * (m : ℝ) ^ (1 / 3 : ℝ) by positivity)
    have hs := (hJ j (hmJ.trans hlo)).trans
      (mul_le_mul_of_nonneg_right hjp (abs_nonneg (pair j)))
    have hscaled :
        2 * (m : ℝ) ^ (1 / 3 : ℝ) * (C * Real.exp (-4 * (m : ℝ))) ≤ c / 2 := by
      calc
        _ = 2 * C * ((m : ℝ) ^ (1 / 3 : ℝ) * Real.exp (-4 * (m : ℝ))) := by ring
        _ ≤ _ := hsmall
    linarith only [hs, cmp, hscaled]
  refine le_trans ?_ (block_lower hcp hd hm1 v G hv hblock)
  have hpow : (L h) ^ (1 / 3 : ℝ) ≤ 16 * (m : ℝ) ^ (1 / 3 : ℝ) := by
    calc
      _ ≤ (16 * (m : ℝ)) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (by linarith only [hL16]) hlog (by norm_num)
      _ = (16 : ℝ) ^ (1 / 3 : ℝ) * (m : ℝ) ^ (1 / 3 : ℝ) :=
        Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) (by positivity)
  calc
    _ ≤ c ^ 2 / (256 * D ^ 2) * (16 * (m : ℝ) ^ (1 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by ring

end CNSAV.Rough
