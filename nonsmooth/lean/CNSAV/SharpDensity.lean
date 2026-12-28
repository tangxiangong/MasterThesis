import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A dense-class bound improves the growth rate for every fixed datum.
A unit-ball lower bound can still be attained by data that vary with the
mesh. -/

namespace CNSAV.Rough

open Filter
open scoped Topology

/-- If a family of continuous bilinear maps grows at most like `sqrt (L n)`
with `L n → ∞`, and the quadratic loads are bounded on a dense set of
fixed data, then each fixed datum has squared load `o(L n)`.
The dense-set bound may depend on the datum and the bilinear bound is
required only for all sufficiently large indices. -/
theorem fixed_datum_little_o {X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : ℕ → X →L[ℝ] X →L[ℝ] E) (L : ℕ → ℝ) (hsL : Tendsto L atTop atTop)
    {C : ℝ} (hC : 0 < C)
    (bilinear : ∀ᶠ n : ℕ in atTop,
      ∀ x y, ‖Q n x y‖ ≤ C * Real.sqrt (L n) * ‖x‖ * ‖y‖)
    {s : Set X} (dense : Dense s)
    (bounded : ∀ z ∈ s, ∃ M : ℝ, ∀ n, ‖Q n z z‖ ≤ M) (x : X) :
    Tendsto (fun n => ‖Q n x x‖ ^ 2 / L n) atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun n => Real.sqrt (L n)) atTop atTop := by
    simpa only [Real.sqrt_eq_rpow, Function.comp_def] using
      (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp hsL
  have hLpos := hsL.eventually_gt_atTop 0
  have hratio : Tendsto (fun n => ‖Q n x x‖ / Real.sqrt (L n)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let K := C * (2 * ‖x‖ + 1)
    have hK : 0 < K := by dsimp [K]; positivity
    have heta : 0 < min 1 (ε / 2 / K) := lt_min zero_lt_one (by positivity)
    obtain ⟨z, hz, hdist⟩ := (Metric.mem_closure_iff.mp (dense x)) _ heta
    rw [dist_eq_norm] at hdist
    have hdist1 : ‖x - z‖ < 1 := hdist.trans_le (min_le_left _ _)
    have hdist2 : ‖x - z‖ < ε / 2 / K := hdist.trans_le (min_le_right _ _)
    have hz_norm : ‖z‖ ≤ ‖x‖ + 1 := by
      have hz_tri := norm_add_le (z - x) x
      rw [sub_add_cancel, norm_sub_rev] at hz_tri
      linarith only [hdist1, hz_tri]
    have hdifference : C * (‖x‖ + ‖z‖) * ‖x - z‖ < ε / 2 := by
      have hKbound : C * (‖x‖ + ‖z‖) ≤ K :=
        mul_le_mul_of_nonneg_left (by linarith only [hz_norm]) hC.le
      have hs := (lt_div_iff₀ hK).mp hdist2
      rw [mul_comm] at hs
      exact (mul_le_mul_of_nonneg_right hKbound (norm_nonneg _)).trans_lt hs
    obtain ⟨M, hM⟩ := bounded z hz
    have hsmall := (hsqrt.const_div_atTop M).eventually
      (gt_mem_nhds (show (0 : ℝ) < ε / 2 by positivity))
    filter_upwards [hLpos, hsmall, bilinear] with n hn hsmalln hbil
    have hroot := Real.sqrt_pos_of_pos hn
    have hz_small : ‖Q n z z‖ < ε / 2 * Real.sqrt (L n) :=
      ((div_lt_iff₀ hroot).mp ((div_le_div_of_nonneg_right (hM n) hroot.le).trans_lt hsmalln))
    have hsplit : Q n x x = Q n z z + Q n (x - z) x + Q n z (x - z) := by
      simp only [map_sub, ContinuousLinearMap.sub_apply]
      abel
    have htri : ‖Q n x x‖ ≤ ‖Q n z z‖ + ‖Q n (x - z) x‖ + ‖Q n z (x - z)‖ := by
      rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    have htotal : ‖Q n x x‖ < ε * Real.sqrt (L n) := by
      calc
        _ ≤ ‖Q n z z‖ + (C * (‖x‖ + ‖z‖) * ‖x - z‖) * Real.sqrt (L n) := by
          calc
            _ ≤ ‖Q n z z‖ + C * Real.sqrt (L n) * ‖x - z‖ * ‖x‖ +
                C * Real.sqrt (L n) * ‖z‖ * ‖x - z‖ :=
              htri.trans (add_le_add (add_le_add_left (hbil (x - z) x) _) (hbil z (x - z)))
            _ = _ := by ring
        _ < ε / 2 * Real.sqrt (L n) + ε / 2 * Real.sqrt (L n) :=
          add_lt_add hz_small (mul_lt_mul_of_pos_right hdifference hroot)
        _ = _ := by ring
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    exact (div_lt_iff₀ hroot).2 htotal
  have hsq := hratio.pow 2
  rw [zero_pow (by decide : (2 : ℕ) ≠ 0)] at hsq
  refine hsq.congr' ?_
  filter_upwards [hLpos] with n hn
  rw [div_pow, Real.sq_sqrt hn.le]

end CNSAV.Rough
