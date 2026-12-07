import LRISAV.Volterra
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp

/-! Uniform-grid kernel masses and the mesh-independent discrete Gronwall bound. -/

namespace LRISAV

open Finset

/-- The weakly singular convolution weight at index `j`, where index zero
means one time step of lag. Here `τ` is the step size, `C` the coefficient and
`β` the singularity exponent. -/
noncomputable def weakSingularKernel (τ C β : ℝ) (j : ℕ) : ℝ :=
  C * τ * (((j : ℝ) + 1) * τ) ^ (-β)

private theorem power_cell_bound {β x y : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hx : 0 ≤ x) (hxy : x < y) :
    (y - x) * y ^ (-β) ≤ (y ^ (1 - β) - x ^ (1 - β)) / (1 - β) := by
  have hγ : 0 < 1 - β := sub_pos.mpr hβ₁
  have hder (c : ℝ) (hc : c ∈ Set.Ioo x y) :
      HasDerivAt (fun t : ℝ => t ^ (1 - β)) ((1 - β) * c ^ (-β)) c := by
    rw [show -β = (1 - β) - 1 by ring]
    exact Real.hasDerivAt_rpow_const (Or.inl (hx.trans_lt hc.1).ne')
  obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ (1 - β))
    (fun t => (1 - β) * t ^ (-β)) hxy (Real.continuous_rpow_const hγ.le).continuousOn hder
  have hc_pow := Real.rpow_le_rpow_of_nonpos (hx.trans_lt hc.1) hc.2.le (neg_nonpos.mpr hβ₀)
  have hslope := (mul_le_mul_of_nonneg_left hc_pow hγ.le).trans_eq heq
  apply (le_div_iff₀ hγ).mpr
  have hcell := (le_div_iff₀ (sub_pos.mpr hxy)).mp hslope
  linarith only [hcell]

/-- Summing the first `m` nonnegative kernel weights gives the right-endpoint
power-law mass bound `C (m τ)^(1-β) / (1-β)`, including the empty history. -/
theorem weak_singular_kernel_mass {τ C β : ℝ} (hτ : 0 < τ) (hC : 0 ≤ C)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (m : ℕ) :
    (∑ j ∈ range m, weakSingularKernel τ C β j) ≤
      C * (((m : ℝ) * τ) ^ (1 - β) / (1 - β)) := by
  unfold weakSingularKernel
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ hC
  induction m with
  | zero => simp [Real.zero_rpow (sub_ne_zero.mpr hβ₁.ne')]
  | succ m ih =>
    rw [sum_range_succ, Nat.cast_succ]
    have hx : 0 ≤ (m : ℝ) * τ := mul_nonneg (Nat.cast_nonneg m) hτ.le
    have hxy : (m : ℝ) * τ < ((m : ℝ) + 1) * τ := by linarith
    have hcell := power_cell_bound hβ₀ hβ₁ hx hxy
    rw [show ((m : ℝ) + 1) * τ - (m : ℝ) * τ = τ by ring, sub_div] at hcell
    linarith only [ih, hcell]

/-- Permute a uniform-grid convolution from chronological order to the lag
order used by the block proof. This is the indexing in the nodal recurrence. -/
theorem weak_singular_history_reflect (τ C β : ℝ) (Z : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ range n, weakSingularKernel τ C β j * Z (n - 1 - j)) =
      ∑ j ∈ range n, (C * τ) * (((n - j : ℕ) : ℝ) * τ) ^ (-β) * Z j := by
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn := Finset.mem_range.mp hj
  unfold weakSingularKernel
  have h₁ : n - 1 - (n - 1 - j) = j := by omega
  have h₂ : n - 1 - j + 1 = n - j := by omega
  rw [h₁, ← h₂, Nat.cast_add, Nat.cast_one]

/-- For a lag within the final time `T`, the nonsingular weight `C τ`
is bounded by the weakly singular weight with coefficient `C T^β`. -/
theorem constant_weight_le_weak_singular_kernel {τ C β T : ℝ} (j : ℕ)
    (hτ : 0 < τ) (hC : 0 ≤ C) (hβ : 0 ≤ β)
    (hT : ((j : ℝ) + 1) * τ ≤ T) :
    C * τ ≤ weakSingularKernel τ (C * T ^ β) β j := by
  have hlag : 0 < ((j : ℝ) + 1) * τ := by positivity
  have hT' := hlag.trans_le hT
  have hdecay := Real.rpow_le_rpow_of_nonpos hlag hT (neg_nonpos.mpr hβ)
  have hmult := mul_le_mul_of_nonneg_left hdecay
    (Real.rpow_nonneg hT'.le β)
  have hcancel : T ^ β * T ^ (-β) = 1 := by
    rw [← Real.rpow_add hT', add_neg_cancel, Real.rpow_zero]
  rw [hcancel] at hmult
  unfold weakSingularKernel
  calc
    C * τ = (C * τ) * 1 := (mul_one _).symm
    _ ≤ (C * τ) * (T ^ β * (((j : ℝ) + 1) * τ) ^ (-β)) :=
      mul_le_mul_of_nonneg_left hmult (mul_nonneg hC hτ.le)
    _ = _ := by ring

/-- A positive power of the time step meets any positive tolerance on
a sufficiently short interval. The threshold is at most the requested
positive cutoff `d` and depends only on `d`, the coefficient `A`,
the tolerance `ρ` and the positive exponent `γ`. -/
theorem exists_power_step_threshold {A d ρ γ : ℝ}
    (hA : 0 ≤ A) (hd : 0 < d) (hρ : 0 < ρ) (hγ : 0 < γ) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ d₀ ≤ d ∧ ∀ {τ : ℝ}, 0 ≤ τ → τ ≤ d₀ → A * τ ^ γ ≤ ρ := by
  let x := ρ / (1 + A)
  have hx : 0 < x := div_pos hρ (by positivity)
  refine ⟨min d (x ^ γ⁻¹), lt_min hd (Real.rpow_pos_of_pos hx _), min_le_left _ _, ?_⟩
  intro τ hτ hτ₀
  have hpow := Real.rpow_le_rpow hτ (hτ₀.trans (min_le_right d (x ^ γ⁻¹))) hγ.le
  rw [Real.rpow_inv_rpow hx.le hγ.ne'] at hpow
  calc
    A * τ ^ γ ≤ A * x := mul_le_mul_of_nonneg_left hpow hA
    _ ≤ (1 + A) * x := mul_le_mul_of_nonneg_right (by linarith) hx.le
    _ = ρ := mul_div_cancel₀ _ (show (1 + A) ≠ 0 by positivity)

/-- Choose a block time so that every block of length at most twice this
time has kernel mass at most one half. The expression is positive for
`C ≥ 0` and `β < 1`. -/
noncomputable def weakSingularBlockLength (C β : ℝ) : ℝ :=
  ((1 - β) / (2 * (1 + C))) ^ ((1 - β)⁻¹) / 2

/-- Uniform Gronwall factor for the weakly singular kernel through final
time `T`. It depends on the coefficient, singularity exponent and final
time. -/
noncomputable def weakSingularGronwallFactor (C β T : ℝ) : ℝ :=
  2 * (1 + 2 * (C * (T ^ (1 - β) / (1 - β)))) ^
    ⌈T / weakSingularBlockLength C β⌉₊

/-- The chosen block time is positive under the hypotheses of the kernel
estimate. This gives a positive upper threshold for the time step. -/
theorem weak_singular_block_length_pos {C β : ℝ} (hC : 0 ≤ C) (hβ : β < 1) :
    0 < weakSingularBlockLength C β := by
  unfold weakSingularBlockLength
  exact div_pos (Real.rpow_pos_of_pos (div_pos (sub_pos.mpr hβ) (by positivity)) _) two_pos

/-- The Gronwall factor is at least one for nonnegative `C` and `T` and for
`β < 1`. -/
theorem one_le_weak_singular_gronwall_factor {C β T : ℝ}
    (hC : 0 ≤ C) (hβ : β < 1) (hT : 0 ≤ T) :
    1 ≤ weakSingularGronwallFactor C β T := by
  have hγ := sub_pos.mpr hβ
  have hmass : 0 ≤ C * (T ^ (1 - β) / (1 - β)) := by positivity
  unfold weakSingularGronwallFactor
  have hpow : 1 ≤ (1 + 2 * (C * (T ^ (1 - β) / (1 - β)))) ^
      ⌈T / weakSingularBlockLength C β⌉₊ := one_le_pow₀ (by linarith only [hmass])
  linarith only [hpow]

private theorem weak_singular_blocks {τ C β T : ℝ} (N : ℕ)
    (hτ : 0 < τ) (hC : 0 ≤ C) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hT : (N : ℝ) * τ ≤ T) (hsmall : τ ≤ weakSingularBlockLength C β) :
    ∃ b : ℕ, 0 < b ∧
      (∑ j ∈ range b, weakSingularKernel τ C β j) ≤ 1 / 2 ∧
      N / b ≤ ⌈T / weakSingularBlockLength C β⌉₊ := by
  let d := weakSingularBlockLength C β
  let b := ⌈d / τ⌉₊
  have hd : 0 < d := weak_singular_block_length_pos hC hβ₁
  have hb : 0 < b := Nat.ceil_pos.mpr (div_pos hd hτ)
  have hγ : 0 < 1 - β := sub_pos.mpr hβ₁
  have hb_lower : d ≤ (b : ℝ) * τ :=
    (div_le_iff₀ hτ).mp (Nat.le_ceil _)
  have hb_upper : (b : ℝ) * τ ≤ 2 * d := by
    have hh := (lt_div_iff₀ hτ).mp (show (b : ℝ) < (d + τ) / τ by
      rw [add_div, div_self hτ.ne']
      exact Nat.ceil_lt_add_one (div_nonneg hd.le hτ.le))
    linarith only [hh, hsmall]
  have hsp : (2 * d) ^ (1 - β) = (1 - β) / (2 * (1 + C)) := by
    have h := Real.rpow_inv_rpow
      (show 0 ≤ (1 - β) / (2 * (1 + C)) by positivity) hγ.ne'
    simpa only [d, weakSingularBlockLength, mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
      using h
  have hmass : (∑ j ∈ range b, weakSingularKernel τ C β j) ≤ 1 / 2 := by
    calc
      (∑ j ∈ range b, weakSingularKernel τ C β j) ≤
          C * (((b : ℝ) * τ) ^ (1 - β) / (1 - β)) :=
        weak_singular_kernel_mass hτ hC hβ₀ hβ₁ b
      _ ≤ C * ((2 * d) ^ (1 - β) / (1 - β)) :=
        mul_le_mul_of_nonneg_left ((div_le_div_iff_of_pos_right hγ).mpr
          (Real.rpow_le_rpow (by positivity) hb_upper hγ.le)) hC
      _ = C / (2 * (1 + C)) := by
        rw [hsp]
        have hp : 0 < 1 + C := by positivity
        field_simp
      _ ≤ 1 / 2 := by
        have hp : 0 < 2 * (1 + C) := by positivity
        apply (div_le_iff₀ hp).mpr
        linarith
  refine ⟨b, hb, hmass, ?_⟩
  have hquot : ((N / b : ℕ) : ℝ) * (b : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self N b
  have hquot' := mul_le_mul_of_nonneg_right hquot hτ.le
  have hab := mul_le_mul_of_nonneg_left hb_lower (Nat.cast_nonneg (N / b))
  have ht : ((N / b : ℕ) : ℝ) ≤ T / d := by
    apply (le_div_iff₀ hd).mpr
    linarith only [hquot', hab, hT]
  exact_mod_cast ht.trans (Nat.le_ceil (T / d))

private theorem weak_singular_envelope {C β T a : ℝ} {n N b : ℕ}
    (hC : 0 ≤ C) (hβ : β < 1) (hT : 0 ≤ T) (ha : 0 ≤ a)
    (hn : n ≤ N) (hb : N / b ≤ ⌈T / weakSingularBlockLength C β⌉₊) :
    2 * a * (1 + 2 * (C * (T ^ (1 - β) / (1 - β)))) ^ (n / b) ≤
      weakSingularGronwallFactor C β T * a := by
  have hγ := sub_pos.mpr hβ
  have hmass : 0 ≤ C * (T ^ (1 - β) / (1 - β)) := by positivity
  have hbase : 1 ≤ 1 + 2 * (C * (T ^ (1 - β) / (1 - β))) := by linarith only [hmass]
  have hh := mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hbase ((Nat.div_le_div_right hn).trans hb)) (show 0 ≤ 2 * a by positivity)
  calc
    _ ≤ 2 * a * (1 + 2 * (C * (T ^ (1 - β) / (1 - β)))) ^
        ⌈T / weakSingularBlockLength C β⌉₊ := hh
    _ = _ := by unfold weakSingularGronwallFactor; ring

/-- The weakly singular lag recurrence with source `a` is bounded at every
node by the uniform Gronwall factor times `a`. The conditions restrict the
physical final time and the time step. -/
theorem weak_singular_gronwall (Z : ℕ → ℝ) (N : ℕ) {τ C β T a : ℝ}
    (hτ : 0 < τ) (hC : 0 ≤ C) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (ha : 0 ≤ a)
    (hT : (N : ℝ) * τ ≤ T) (hsmall : τ ≤ weakSingularBlockLength C β)
    (step : ∀ n ≤ N, Z n ≤ a + ∑ j ∈ range n,
      weakSingularKernel τ C β j * Z (n - 1 - j)) :
    ∀ n ≤ N, Z n ≤ weakSingularGronwallFactor C β T * a := by
  obtain ⟨b, hb, hshort, hquot⟩ := weak_singular_blocks N hτ hC hβ₀ hβ₁ hT hsmall
  have hT₀ : 0 ≤ T := (mul_nonneg (Nat.cast_nonneg N) hτ.le).trans hT
  have hγ := sub_pos.mpr hβ₁
  have hmass := (weak_singular_kernel_mass hτ hC hβ₀ hβ₁ N).trans
    (mul_le_mul_of_nonneg_left ((div_le_div_iff_of_pos_right hγ).mpr
      (Real.rpow_le_rpow (by positivity) hT hγ.le)) hC)
  intro n hn
  exact (volterra_block_bound Z _ N b hb ha (by positivity)
    (fun j => by unfold weakSingularKernel; positivity) hshort hmass step n hn).trans
    (weak_singular_envelope hC hβ₁ hT₀ ha hn hquot)

/-- A first-exit version of the uniform bound. The recurrence can be
available only when all earlier nodes lie in the provisional ball of
radius `ρ`, provided the Gronwall envelope lies in that ball. -/
theorem weak_singular_first_exit (Z : ℕ → ℝ) (N : ℕ) {τ C β T a ρ : ℝ}
    (hτ : 0 < τ) (hC : 0 ≤ C) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (ha : 0 ≤ a)
    (hT : (N : ℝ) * τ ≤ T) (hsmall : τ ≤ weakSingularBlockLength C β)
    (hcap : weakSingularGronwallFactor C β T * a ≤ ρ)
    (step : ∀ n ≤ N, (∀ j < n, Z j ≤ ρ) →
      Z n ≤ a + ∑ j ∈ range n, weakSingularKernel τ C β j * Z (n - 1 - j)) :
    ∀ n ≤ N, Z n ≤ weakSingularGronwallFactor C β T * a := by
  obtain ⟨b, hb, hshort, hquot⟩ := weak_singular_blocks N hτ hC hβ₀ hβ₁ hT hsmall
  have hT₀ : 0 ≤ T := (mul_nonneg (Nat.cast_nonneg N) hτ.le).trans hT
  have hγ := sub_pos.mpr hβ₁
  have hmass := (weak_singular_kernel_mass hτ hC hβ₀ hβ₁ N).trans
    (mul_le_mul_of_nonneg_left ((div_le_div_iff_of_pos_right hγ).mpr
      (Real.rpow_le_rpow (by positivity) hT hγ.le)) hC)
  have hcap' := (weak_singular_envelope hC hβ₁ hT₀ ha le_rfl hquot).trans hcap
  intro n hn
  exact (volterra_first_exit Z _ N b hb ha (by positivity)
    (fun j => by unfold weakSingularKernel; positivity) hshort hmass hcap' step n hn).trans
    (weak_singular_envelope hC hβ₁ hT₀ ha hn hquot)

end LRISAV
