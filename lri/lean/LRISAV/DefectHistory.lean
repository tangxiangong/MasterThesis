import LRISAV.Defects
import LRISAV.Temporal

/-! Close the accumulated consistency bounds against the defects used
by the two-pass stability proof. The Stokes operator is diagonalized in
an orthonormal velocity basis, so the constants are independent of the
dimension and of the highest eigenvalue. -/

namespace LRISAV

open MeasureTheory Set
open scoped RealInnerProductSpace BigOperators

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Fintype ι]

/-- Forget continuity of the two arguments of the Galerkin convection
operator to use it with the algebraic definition of the SAV step. -/
def convectionLinear (B : H →L[ℝ] H →L[ℝ] H) : H →ₗ[ℝ] H →ₗ[ℝ] H :=
  (ContinuousLinearMap.coeLM ℝ).comp B.toLinearMap

/-- A common accumulated-defect constant for the physical and fractional
norms. It uses the force budget M, the trilinear bound C, the final time
T, and the fractional exponent β. -/
noncomputable def defectConstant (M C T β : ℝ) : ℝ :=
  5 * M + M / (1 - β) +
    2 * C * M ^ 2 * (T ^ (1/2 : ℝ) / (1/2) + T ^ (1 - β) / (1 - β))

/-- For both SAV placements, the actual Galerkin trajectory has
first-order accumulated defects in the velocity norm and order
τ^(1-β) in the fractional stage norm. The graph and force-variation
budgets are those of the exact semidiscrete solution. The other
convection inputs are the strong one-sided graph bounds and the
one-sided energy-dual trilinear bounds. -/
theorem diagonal_stage_defect_bounds (b : OrthonormalBasis ι ℝ H) (μ : ι → ℝ)
    (B : H →L[ℝ] H →L[ℝ] H) (u : ℝ → H) (N : ℕ)
    {τ β C M T : ℝ} (hμ : ∀ i, 0 < μ i) (hτ : 0 < τ) (hτ₁ : τ ≤ 1)
    (hβ₀ : 1/2 ≤ β) (hβ₁ : β < 1) (hC : 0 ≤ C) (hM : 0 ≤ M) (hT : (N : ℝ) * τ ≤ T)
    (hU : ∀ s ∈ Icc 0 T, HasDerivWithinAt u
      (-spectralOperator b μ (u s) - B (u s) (u s)) (Icc 0 T) s)
    (hgraph : ∀ s ∈ Icc 0 T, ‖spectralOperator b μ (u s)‖ ≤ M)
    (hF₀ : ‖B (u 0) (u 0)‖ ≤ M)
    (hvariation : (∫ s in (0 : ℝ)..T,
      ‖B (u s) (-spectralOperator b μ (u s) - B (u s) (u s)) +
        B (-spectralOperator b μ (u s) - B (u s) (u s)) (u s)‖) ≤ M)
    (strongLeft : ∀ x y, ‖B x y‖ ≤ C * ‖spectralOperator b (fun i => μ i ^ (1/2 : ℝ)) x‖ *
      ‖spectralOperator b μ y‖)
    (strongRight : ∀ x y, ‖B x y‖ ≤ C * ‖spectralOperator b μ x‖ *
      ‖spectralOperator b (fun i => μ i ^ (1/2 : ℝ)) y‖)
    (weakLeft : ∀ x y q, |⟪B x y, q⟫| ≤ C * ‖x‖ * ‖spectralOperator b μ y‖ *
      ‖spectralOperator b (fun i => μ i ^ (1/2 : ℝ)) q‖)
    (weakRight : ∀ x y q, |⟪B x y, q⟫| ≤ C * ‖spectralOperator b μ x‖ * ‖y‖ *
      ‖spectralOperator b (fun i => μ i ^ (1/2 : ℝ)) q‖) :
    let E := (spectralFlow b μ τ).toLinearMap
    let U := fun i : ℕ => u ((i : ℝ) * τ)
    let J := spectralOperator b (fun i => μ i ^ β)
    let K := defectConstant M C T β
    0 ≤ K ∧ ∀ (j : Variant) (n : ℕ), n ≤ N →
      ‖stageDefectHistory E (convectionLinear B) j U τ n‖ ≤ K * τ ∧
      ‖J (stageDefectHistory E (convectionLinear B) j U τ n)‖ ≤ K * τ ^ (1 - β) := by
  let E := (spectralFlow b μ τ).toLinearMap
  let t := fun i : ℕ => (i : ℝ) * τ
  let U := u ∘ t
  let J := spectralOperator b (fun i => μ i ^ β)
  let K := defectConstant M C T β
  let W := fun ω : ℝ => spectralOperator b (fun i => μ i ^ ω)
  let f := fun s => B (u s) (u s)
  let du := fun s => -spectralOperator b μ (u s) - f s
  let df := fun s => B (u s) (du s) + B (du s) (u s)
  let g := fun i => B (E (U i)) (E (U i))
  let D := 2 * C * M ^ 2
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hT₀ : 0 ≤ T := (by positivity : 0 ≤ (N : ℝ) * τ).trans hT
  have hγ : 0 < 1 - β := sub_pos.mpr hβ₁
  have hK : 0 ≤ K := by dsimp only [K, defectConstant]; positivity
  change 0 ≤ K ∧ ∀ (j : Variant) (n : ℕ), n ≤ N →
    ‖stageDefectHistory E (convectionLinear B) j U τ n‖ ≤ K * τ ∧
    ‖J (stageDefectHistory E (convectionLinear B) j U τ n)‖ ≤ K * τ ^ (1 - β)
  refine ⟨hK, ?_⟩
  intro j n hn
  have htn : t n ≤ T :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hτ.le).trans hT
  have ht (k) : 0 ≤ t k := by dsimp only [t]; positivity
  have hmono : Monotone t := fun _ _ hij =>
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hτ.le
  have hthat (k) (hk : k ≤ n) : t k ∈ Icc 0 T := ⟨ht k, (hmono hk).trans htn⟩
  have hsub (k) (hk : k < n) : Icc (t k) (t (k + 1)) ⊆ Icc 0 T :=
    Icc_subset_Icc (ht k) (hthat _ (Nat.succ_le_of_lt hk)).2
  have hstep (k) (_ : k < n) : t (k + 1) = t k + τ := by simp [t, Nat.cast_add, add_mul]
  have hcU : ContinuousOn u (Icc 0 T) := fun s hs => (hU s hs).continuousWithinAt
  have hcD : ContinuousOn du (Icc 0 T) := by dsimp only [du, f]; fun_prop
  have hcf' : ContinuousOn df (Icc 0 T) := by dsimp only [df]; fun_prop
  have hderiv (k) (hk : k < n) (s) (hs : s ∈ Icc (t k) (t (k + 1))) :
      HasDerivWithinAt f (df s) (Icc (t k) (t (k + 1))) s :=
    B.hasDerivWithinAt_of_bilinear ((hU s (hsub k hk hs)).mono (hsub k hk))
      ((hU s (hsub k hk hs)).mono (hsub k hk))
  have hint (k) (hk : k < n) : IntervalIntegrable df volume (t k) (t (k + 1)) :=
    (hcf'.mono (hsub k hk)).intervalIntegrable_of_Icc (hmono (Nat.le_succ k))
  have hV : (∫ s in t 0..t n, ‖df s‖) ≤ M := by
    have hV₀ : (∫ s in t 0..t n, ‖df s‖) ≤ ∫ s in (0 : ℝ)..T, ‖df s‖ :=
      intervalIntegral.integral_mono_interval (ht 0) (hmono (Nat.zero_le n)) htn
        (Filter.Eventually.of_forall fun _ => norm_nonneg _) (hcf'.norm.intervalIntegrable_of_Icc hT₀)
    exact hV₀.trans hvariation
  have hF : ‖f (t 0)‖ ≤ M := by simpa only [t, Nat.cast_zero, zero_mul] using hF₀
  have hFV : ‖f (t 0)‖ + (∑ i ∈ Finset.range (n - 1), ‖f (t (i + 1)) - f (t i)‖) ≤ 2 * M := by
    have hN : (∑ i ∈ Finset.range (n - 1), ‖f (t (i + 1)) - f (t i)‖) ≤ M :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le n 1))
        (fun _ _ _ => norm_nonneg _)).trans
        ((nodal_force_variation f df t n hτ.le hstep hderiv hint).trans hV)
    linarith
  let R := fun i => velocityDefect E (convectionLinear B) .a τ U i
  let Hₐ := stageDefectHistory E (convectionLinear B) .a U τ n
  let Hᵦ := stageDefectHistory E (convectionLinear B) .b U τ n
  have hA (ω : ℝ) (hω₀ : 0 ≤ ω) (hω₁ : ω < 1) :
      ‖W ω Hₐ‖ ≤ (2 * M + M / (1 - ω)) * τ ^ (1 - ω) := by
    have hraw := diagonal_lria_consistency b μ f df u t n hμ hτ hω₀ hω₁ hstep hderiv hint
      (fun i hi s hs => (hU s (hsub i hi hs)).mono (hsub i hi))
    have heq : Hₐ = ∑ i ∈ Finset.range n, (E ^ (n - 1 - i))
        (u (t (i + 1)) - velocity (E (U i)) (E (f (t i))) τ 1) := rfl
    rw [heq]
    exact hraw.trans (calc
      _ ≤ τ ^ (1 - ω) * (M + M) + τ ^ (1 - ω) / (1 - ω) * M := by
        have hp := Real.rpow_nonneg hτ.le (1 - ω)
        have hq := div_nonneg hp (sub_nonneg.mpr hω₁.le)
        exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add hF hV) hp)
          (mul_le_mul_of_nonneg_left hV hq)
      _ = _ := by ring)
  have hB (ω σ p : ℝ) (hω₀ : 0 ≤ ω) (hω₁ : ω < 1)
      (hσ₀ : 0 ≤ σ) (hσ₁ : σ < 1)
      (hchange : ∀ i < n, ‖W ω ((E ^ (n - 1 - i)) (E (g i - f (t i))))‖ ≤
        D * ((((n - 1 - i : ℕ) : ℝ) + 1) * τ) ^ (-σ) * τ ^ p) :
      ‖W ω Hᵦ‖ ≤ (4 * M + M / (1 - ω)) * τ ^ (1 - ω) +
        D * (T ^ (1 - σ) / (1 - σ)) * τ ^ p := by
    have heq : Hᵦ = ∑ i ∈ Finset.range n, (E ^ (n - 1 - i))
        (E (R i + τ • (g i - E (f (t i))))) := by
      simp only [Hᵦ, stageDefectHistory, propagated, stageFilter]
      apply Finset.sum_congr rfl
      intro i _
      congr 2
      exact lrib_defect_relation _ _ _ _ _ _
    rw [heq]
    have hcontract : ∀ v, ‖W ω (E v)‖ ≤ ‖W ω v‖ :=
      fun v => filter_weighted_contract b μ ω hτ.le (fun i => (hμ i).le) v
    have hpref : ∀ k v, ‖kernelPrefix (lribFrozenKernel E (W ω).toLinearMap τ) k v‖ ≤
        τ ^ (1 - ω) * ‖v‖ :=
      diagonal_lrib_prefix_bound b μ hμ hτ hω₀ hω₁.le
    have h := lrib_accumulated_from_lria E (W ω).toLinearMap R (f ∘ t) g n hτ hD hσ₀ hσ₁
      hcontract hpref (hA ω hω₀ hω₁) hchange
    refine h.trans ?_
    simp only [Function.comp_apply]
    calc
      _ ≤ (2 * M + M / (1 - ω)) * τ ^ (1 - ω) + τ ^ (1 - ω) * (2 * M) +
          D * (T ^ (1 - σ) / (1 - σ)) * τ ^ p := by
        have hpow := Real.rpow_le_rpow (ht n) htn (sub_nonneg.mpr hσ₁.le)
        gcongr
        exact sub_nonneg.mpr hσ₁.le
      _ = _ := by ring
  have hforced (i) (hi : i < n) :
      ‖spectralOperator b (fun i => μ i ^ (-(1/2 : ℝ))) (g i - f (t i))‖ ≤ D * τ ∧
      ‖g i - f (t i)‖ ≤ D * τ ^ (1/2 : ℝ) :=
    filtered_force_difference b μ (convectionLinear B) (U i) hμ hτ hC hM
      (hgraph _ (hthat _ hi.le)) strongLeft strongRight weakLeft weakRight
  have hsmoothAt {i : ℕ} {v : H} :
      (E ^ (n - 1 - i)) (E v) =
        spectralFlow b μ ((((n - 1 - i : ℕ) : ℝ) + 1) * τ) v := by
    rw [← Module.End.mul_apply, ← pow_succ]
    change ((spectralFlow b μ τ).toLinearMap ^ (n - 1 - i + 1)) v = _
    rw [spectral_flow_pow, Nat.cast_add, Nat.cast_one]
  have hW₀ (v : H) : W 0 v = v := by simp [W, Real.rpow_zero]
  have hchange₀ (i) (hi : i < n) :
      ‖W 0 ((E ^ (n - 1 - i)) (E (g i - f (t i))))‖ ≤
        D * ((((n - 1 - i : ℕ) : ℝ) + 1) * τ) ^ (-(1/2 : ℝ)) * τ ^ (1 : ℝ) := by
    rw [hW₀, hsmoothAt, Real.rpow_one]
    let s := (((n - 1 - i : ℕ) : ℝ) + 1) * τ
    have hs : 0 < s := by dsimp only [s]; positivity
    have h := spectral_smoothing_dual b μ (g i - f (t i)) hs hμ (θ := 1/2) (by norm_num) (by norm_num)
    have hnorm := (mul_le_mul_of_nonneg_left (hforced i hi).1
      (Real.rpow_nonneg hs.le (-(1/2 : ℝ))))
    refine h.trans ?_
    calc
      _ ≤ s ^ (-(1/2 : ℝ)) * (D * τ) := by simpa only [spectralOperator_apply] using hnorm
      _ = _ := by dsimp only [s]; ring
  have hchangeβ (i) (hi : i < n) :
      ‖W β ((E ^ (n - 1 - i)) (E (g i - f (t i))))‖ ≤
        D * ((((n - 1 - i : ℕ) : ℝ) + 1) * τ) ^ (-β) * τ ^ (1/2 : ℝ) := by
    rw [hsmoothAt]
    let s := (((n - 1 - i : ℕ) : ℝ) + 1) * τ
    have hs : 0 < s := by dsimp only [s]; positivity
    have hβ : 0 ≤ β := by linarith
    have h := spectral_smoothing b μ (g i - f (t i)) hs hμ hβ hβ₁.le
    have hnorm := mul_le_mul_of_nonneg_left (hforced i hi).2 (Real.rpow_nonneg hs.le (-β))
    simpa only [W, spectralFlow, spectralOperator_apply, multiplier_comp] using
      h.trans (calc
        _ ≤ s ^ (-β) * (D * τ ^ (1/2 : ℝ)) := hnorm
        _ = _ := by dsimp only [s]; ring)
  have hβ : 0 ≤ β := by linarith
  have hK₀ : 5 * M + D * (T ^ (1/2 : ℝ) / (1/2)) ≤ K := by
    have h1 : 0 ≤ M / (1 - β) := div_nonneg hM hγ.le
    have h2 : 0 ≤ D * (T ^ (1 - β) / (1 - β)) := by positivity
    dsimp only [K, defectConstant, D] at *
    linarith only [h1, h2]
  have hKβ : (4 * M + M / (1 - β)) + D * (T ^ (1 - β) / (1 - β)) ≤ K := by
    have h2 : 0 ≤ D * (T ^ (1/2 : ℝ) / (1/2)) := by positivity
    dsimp only [K, defectConstant, D] at *
    linarith only [hM, h2]
  cases j with
  | a =>
    constructor
    · have h₀ := hA 0 le_rfl zero_lt_one
      simp only [hW₀, sub_zero, Real.rpow_one, div_one] at h₀
      exact h₀.trans (mul_le_mul_of_nonneg_right (by
        have ha : 0 ≤ D * (T ^ (1/2 : ℝ) / (1/2)) := by positivity
        linarith only [hK₀, ha, hM]) hτ.le)
    · exact (hA β hβ hβ₁).trans (mul_le_mul_of_nonneg_right (by
        have ha : 0 ≤ D * (T ^ (1 - β) / (1 - β)) := by positivity
        linarith only [hKβ, ha, hM]) (Real.rpow_nonneg hτ.le _))
  | b =>
    constructor
    · have h₀ := hB 0 (1/2) 1 le_rfl zero_lt_one (by norm_num) (by norm_num) hchange₀
      rw [hW₀, sub_zero, Real.rpow_one, div_one,
        show 1 - (1/2 : ℝ) = 1/2 by norm_num, ← add_mul] at h₀
      exact h₀.trans (mul_le_mul_of_nonneg_right
        (show (4 * M + M) + D * (T ^ (1/2 : ℝ) / (1/2)) ≤ K by linarith only [hK₀]) hτ.le)
    · have hb := hB β β (1/2) hβ hβ₁ hβ hβ₁ hchangeβ
      have hpower : τ ^ (1/2 : ℝ) ≤ τ ^ (1 - β) :=
        Real.rpow_le_rpow_of_exponent_ge hτ hτ₁ (by linarith)
      refine hb.trans ?_
      calc
        _ ≤ (4 * M + M / (1 - β)) * τ ^ (1 - β) +
            D * (T ^ (1 - β) / (1 - β)) * τ ^ (1 - β) :=
          add_le_add_left (mul_le_mul_of_nonneg_left hpower (by positivity)) _
        _ = ((4 * M + M / (1 - β)) + D * (T ^ (1 - β) / (1 - β))) * τ ^ (1 - β) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hKβ (Real.rpow_nonneg hτ.le _)

end LRISAV
