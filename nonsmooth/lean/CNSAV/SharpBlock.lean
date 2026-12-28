import CNSAV.RoughBessel

/-! Bessel's inequality gives a full logarithmic lower bound when the
unnormalized annular pairings stay uniformly positive in absolute value
on an entire interval of probe indices. -/

namespace CNSAV.Rough

open Filter
open scoped Topology RealInnerProductSpace

/-- The lower endpoint of the annular probe interval for mesh width `h`.
At small positive `h` this is the natural floor of `log (1 / h) / 8`. -/
noncomputable def blockIndex (h : ℝ) : ℕ := ⌊Real.log (1 / h) / 8⌋₊

/-- For sufficiently small positive `h`, the probe interval `[m, 2m)`
with `m = blockIndex h` has at least two indices. If each unnormalized
pairing has absolute value at least `c` there, and the discrete pairings
differ by at most `C * h * exp (2 * j)`, then the squared load norm is at
least a positive multiple of `log (1 / h)`. The threshold is uniform in
the space, probes, load, and particular pairings. -/
theorem sharp_block {D C c : ℝ} (hd : 0 < D) (hc : 0 ≤ C) (hp : 0 < c) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ),
      2 ≤ blockIndex h ∧
        ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
          (v : ℕ → E) (G : E) (pair : ℕ → ℝ), Orthonormal ℝ v →
            (∀ j ∈ Finset.Ico (blockIndex h) (blockIndex h + blockIndex h), c ≤ |pair j|) →
            (∀ j : ℕ, |D * ⟪G, v j⟫ - pair j| ≤ C * h * Real.exp (2 * (j : ℝ))) →
              a * Real.log (1 / h) ≤ ‖G‖ ^ 2 := by
  let L := fun h : ℝ => Real.log (1 / h)
  let d := c / (2 * D)
  have hdpos : 0 < d := by dsimp [d]; positivity
  refine ⟨d ^ 2 / 16, by positivity, ?_⟩
  have hL : Tendsto L (𝓝[>] (0 : ℝ)) atTop := by
    simpa only [L, one_div, Function.comp_def] using
      Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  have hdecay : Tendsto (fun h : ℝ => C * Real.exp (-(L h / 2))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      (tendsto_const_nhds (x := C)).mul
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hL.atTop_div_const (by norm_num : (0 : ℝ) < 2)))
  have hsmall := hdecay.eventually (gt_mem_nhds (show (0 : ℝ) < c / 2 by positivity))
  filter_upwards [hL.eventually_ge_atTop 16, hsmall,
    self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with h hLge herror hh
  have hhpos : 0 < h := hh
  let m := blockIndex h
  have hm : 2 ≤ m := (Nat.le_floor_iff' (by decide : (2 : ℕ) ≠ 0)).2
    (by norm_cast; linarith)
  have hfloor : (m : ℝ) ≤ L h / 8 := Nat.floor_le (by linarith)
  have hfloor' : L h / 8 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlog : L h ≤ 16 * (m : ℝ) := by
    have htwo : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hexp : Real.exp (-L h) = h := by
    simp [L, one_div, Real.log_inv, Real.exp_log hhpos]
  refine ⟨hm, ?_⟩
  intro E _ _ v G pair hv hpair herr
  have hpoint (j : ℕ) (hj : j ∈ Finset.Ico m (m + m)) : d ≤ ‖⟪v j, G⟫‖ := by
    have hjcast : (j : ℝ) ≤ 2 * (m : ℝ) := by
      have hhi := (Finset.mem_Ico.mp hj).2
      exact_mod_cast (show j ≤ 2 * m by omega)
    have hjerr : h * Real.exp (2 * (j : ℝ)) ≤ Real.exp (-(L h / 2)) := by
      nth_rw 1 [← hexp]
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [hfloor, hjcast])
    have hbound : |D * ⟪G, v j⟫ - pair j| ≤ c / 2 := by
      calc
        _ ≤ C * h * Real.exp (2 * (j : ℝ)) := herr j
        _ ≤ C * Real.exp (-(L h / 2)) := by
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hjerr hc
        _ ≤ c / 2 := herror.le
    have htri := abs_sub_abs_le_abs_sub (pair j) (D * ⟪G, v j⟫)
    rw [abs_sub_comm (pair j), abs_mul, abs_of_pos hd] at htri
    rw [Real.norm_eq_abs, real_inner_comm G (v j)]
    apply (div_le_iff₀ (show 0 < 2 * D by positivity)).2
    linarith only [hpair j hj, htri, hbound]
  calc
    d ^ 2 / 16 * L h ≤ (m : ℝ) * d ^ 2 := by
      linear_combination (d ^ 2 / 16) * hlog
    _ = ∑ j ∈ Finset.Ico m (m + m), d ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ Finset.Ico m (m + m), ‖⟪v j, G⟫‖ ^ 2 :=
      Finset.sum_le_sum fun j hj => pow_le_pow_left₀ hdpos.le (hpoint j hj) 2
    _ ≤ ‖G‖ ^ 2 := hv.sum_inner_products_le G

end CNSAV.Rough
