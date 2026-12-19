import LRISAV.Galerkin
import LRISAV.SpectralStages
import LRISAV.DefectHistory
import LRISAV.GradientConclusions

/-! The semidiscrete Galerkin trajectory and the temporal LRI-SAV theorem. -/

namespace LRISAV

open Set MeasureTheory
open scoped RealInnerProductSpace BigOperators

variable {H W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The diagonal cancellation of the Galerkin convection pairing implies
skewness in the transported and test velocities by polarization. -/
theorem galerkin_skew_of_cancel (B : H →L[ℝ] H →L[ℝ] H)
    (h : ∀ a b, ⟪B a b, b⟫ = 0) (a b c : H) :
    ⟪B a b, c⟫ = -⟪B a c, b⟫ := by
  have e := h a (b + c)
  rw [map_add, inner_add_left, inner_add_right, inner_add_right,
    h a b, h a c, zero_add, add_zero] at e
  linarith only [e]

private theorem common_stage_error_graph_bound (E A : H →ₗ[ℝ] H) (j : Variant)
    (v U g : ℕ → H) (N : ℕ) {τ Cx M Cf : ℝ} (hτ : 0 < τ)
    (hCx : 0 ≤ Cx) (hCf : 0 ≤ Cf) (h0 : v 0 = U 0)
    (hU : ∀ n ≤ N, ‖A (U n)‖ ≤ M)
    (hX : ∀ n ≤ N, ‖stageFilter E j (v n) - U n‖ ≤ Cx * τ)
    (hG : ∀ i < N, ‖g i‖ ≤ Cf)
    (hAE : ∀ z, ‖A (E z)‖ ≤ τ⁻¹ * ‖z‖)
    (hcon : ∀ z, ‖A (E z)‖ ≤ ‖A z‖)
    (hstep : ∀ i < N, stageFilter E j (v (i + 1)) =
      E (stageFilter E j (v i)) - τ • E (g i)) :
    ∀ n ≤ N, ‖A (stageFilter E j (v n) - U n)‖ ≤ Cx + 2 * M + Cf := by
  have hM := (norm_nonneg _).trans (hU 0 (Nat.zero_le N))
  intro n hn
  cases n with
  | zero =>
    rw [h0]
    cases j with
    | a =>
      simp only [stageFilter, LinearMap.id_apply, sub_self, map_zero, norm_zero]
      linarith only [hCx, hCf, hM]
    | b =>
      change ‖A (E (U 0) - U 0)‖ ≤ _
      rw [map_sub]
      linarith only [norm_sub_le (A (E (U 0))) (A (U 0)), hcon (U 0), hU 0 hn, hCx, hCf]
  | succ i =>
    have hi : i < N := by omega
    let x := stageFilter E j (v i) - U i
    have heq : stageFilter E j (v (i + 1)) - U (i + 1) =
        E x + (E (U i) - U (i + 1)) - τ • E (g i) := by
      rw [hstep i hi]
      dsimp only [x]
      rw [map_sub]
      abel
    have hx : ‖A (E x)‖ ≤ Cx := by
      refine ((hAE x).trans (mul_le_mul_of_nonneg_left (hX i hi.le) (inv_nonneg.mpr hτ.le))).trans_eq ?_
      field_simp [hτ.ne']
    have hg : τ * ‖A (E (g i))‖ ≤ Cf := by
      refine (mul_le_mul_of_nonneg_left ((hAE _).trans
        (mul_le_mul_of_nonneg_left (hG i hi) (inv_nonneg.mpr hτ.le))) hτ.le).trans_eq ?_
      field_simp [hτ.ne']
    rw [heq, A.map_sub, A.map_add, A.map_sub (E (U i)) (U (i + 1)), A.map_smul]
    have hF := (norm_sub_le (A (E x) + (A (E (U i)) - A (U (i + 1)))) (τ • A (E (g i)))).trans
      (add_le_add_right ((norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)) _)
    rw [norm_smul, Real.norm_of_nonneg hτ.le] at hF
    linarith only [hF, hx, hg, hcon (U i), hU i hi.le, hU (i + 1) hn]

private theorem stage_error_agmon_energy {H W : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : H →ₗ[ℝ] H) (D : H →L[ℝ] W) (q : Seminorm ℝ H) (x : H)
    {ν A₀ Cx Ca τ : ℝ} (hν : 0 < ν) (hA₀ : 0 ≤ A₀) (hCx : 0 ≤ Cx)
    (hCa : 0 ≤ Ca) (hτ : 0 ≤ τ)
    (hx : ‖x‖ ≤ Cx * τ) (hA : ‖A x‖ ≤ Ca)
    (hform : ⟪A x, x⟫ = ν * ‖D x‖ ^ 2)
    (hAgmon : q x ≤ A₀ * Real.sqrt (‖x‖ * ‖A x‖)) :
    ‖D x‖ + q x ≤ ((Real.sqrt ν)⁻¹ + A₀) * Real.sqrt (Cx * Ca) * Real.sqrt τ := by
  let P := Real.sqrt ((Cx * Ca) * τ)
  have hP : 0 ≤ P := Real.sqrt_nonneg _
  have hprod : ‖x‖ * ‖A x‖ ≤ (Cx * Ca) * τ := by
    calc
      _ ≤ (Cx * τ) * Ca := mul_le_mul hx hA (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hq : q x ≤ A₀ * P := hAgmon.trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hprod) hA₀)
  have hD : Real.sqrt ν * ‖D x‖ ≤ P := by
    apply (sq_le_sq₀ (by positivity) hP).mp
    dsimp only [P]
    rw [mul_pow, Real.sq_sqrt hν.le, Real.sq_sqrt (by positivity), ← hform]
    refine (real_inner_le_norm _ _).trans ?_
    rwa [mul_comm]
  have hd := mul_le_mul_of_nonneg_left hD (inv_nonneg.mpr (Real.sqrt_nonneg ν))
  rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.2 hν).ne', one_mul] at hd
  calc
    _ ≤ (Real.sqrt ν)⁻¹ * P + A₀ * P := add_le_add hd hq
    _ = _ := by dsimp only [P]; rw [Real.sqrt_mul (mul_nonneg hCx hCa)]; ring

set_option maxHeartbeats 1500000 in
/-- Nodal, convection-stage, gradient and dissipation bounds for both
SAV variants against the same semidiscrete Galerkin solution. The stage
bound controls the sum of the gradient norm and the seminorm `q` for
`τ ≤ τg`. The constants depend on the initial mass and Stokes bounds,
viscosity, spectral lower bound, spatial convection and interpolation
bounds, fractional exponent and final time. The proof derives the force
variation and common quadrature defect from the Galerkin equation. -/
theorem semidiscrete_sav_bounds {T ν lower C A₀ K L₀ β : ℝ}
    (hT : 0 < T) (hν : 0 < ν) (hlower : 0 < lower) (hC : 0 ≤ C)
    (hA₀ : 0 ≤ A₀) (hK : 0 ≤ K) (hL₀ : 0 ≤ L₀)
    (hβ₀ : 1 / 2 < β) (hβ₁ : β < 1) :
    ∃ Ctime ≥ 0, ∃ τg > 0, ∃ Cgrad ≥ 0, ∃ Cinc ≥ 0, ∃ Cstage ≥ 0,
      ∀ {V G : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      [FiniteDimensional ℝ V] [CompleteSpace V] [NormedAddCommGroup G] [NormedSpace ℝ G]
      (A : V →L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] V) (D : V →L[ℝ] G)
      (q : Seminorm ℝ V) (U : ℝ → V),
      A.toLinearMap.IsSymmetric →
      (∀ z, lower * ‖z‖ ^ 2 ≤ ⟪A z, z⟫) →
      (∀ z, ⟪A z, z⟫ = ν * ‖D z‖ ^ 2) →
      (∀ a b, ⟪B a b, b⟫ = 0) →
      (∀ a b, |⟪B a b, a⟫| ≤ C * ‖D b‖ * ‖a‖ * ‖D a‖) →
      (∀ a b, ‖B a b‖ ≤ C * Real.sqrt (‖a‖ * ‖A a‖) * ‖D b‖) →
      (∀ a b, ‖B a b‖ ≤ C * Real.sqrt (‖a‖ * ‖D a‖) * Real.sqrt (‖D b‖ * ‖A b‖)) →
      (∀ z, q z ≤ A₀ * Real.sqrt (‖z‖ * ‖A z‖)) →
      (∀ a b z, |⟪B a b, z⟫| ≤ K * q a * (Real.sqrt ν * ‖D b‖) * ‖z‖) →
      (∀ a b z, |⟪B a b, z⟫| ≤ K * ‖a‖ * (Real.sqrt ν * ‖D b‖) * q z) →
      (∀ t ∈ Icc 0 T, HasDerivWithinAt U (galerkinField A B (U t)) (Icc 0 T) t) →
      ‖U 0‖ ≤ L₀ → ‖A (U 0)‖ ≤ L₀ →
      ∀ (j : Variant) (v : ℕ → V) (S : ℕ → ℝ) (N : ℕ) (τ : ℝ),
      0 < τ → (N : ℝ) * τ ≤ T → v 0 = U 0 → S 0 = 1 →
      IsTrajectory (NormedSpace.exp ℝ ((-τ) • A)).toLinearMap
        (convectionLinear B) j v S N τ (τ * T⁻¹) →
      (∀ n ≤ N, ‖v n - U ((n : ℝ) * τ)‖ + |savError (τ * T⁻¹) S n| ≤ Ctime * τ) ∧
      (τ ≤ τg → ∀ n ≤ N,
        let E := (NormedSpace.exp ℝ ((-τ) • A)).toLinearMap
        let x := stageFilter E j (v n) - U ((n : ℝ) * τ)
        ‖D x‖ + q x ≤ Cstage * Real.sqrt τ) ∧
      (∀ [CompleteSpace G] (gu : ℕ → G) (h Cspace : ℝ),
        τ ≤ τg → (N : ℝ)*τ = T → 0 ≤ h → 0 ≤ Cspace →
        (∀ n ≤ N, ‖D (U ((n : ℝ)*τ)) - gu n‖ ≤ Cspace*h) →
        GridGradientBounds D ((NormedSpace.exp ℝ ((-τ) • A)) : V →L[ℝ] V) j v gu N τ T
          (Cgrad * Real.sqrt τ + Cspace*h) ∧
        GridErrorDissipation ((NormedSpace.exp ℝ ((-τ) • A)) : V →L[ℝ] V)
          (fun n => v n - U ((n : ℝ)*τ)) S N τ T Ctime Cinc) := by
  obtain ⟨M, hM, hregularity⟩ := galerkin_uniform_regularity hT.le hν hC hL₀
  let R := 1 + lower ^ (β - 1) * M + 2 * M
  let Ms := spectralTemporalConstant lower β A₀ K R
  let Kd := defectConstant M β
  have hγ := sub_pos.mpr hβ₁
  have hKd : 0 ≤ Kd := by unfold Kd defectConstant; positivity
  have hMKd : M ≤ Kd := by
    unfold Kd defectConstant
    linarith only [hM, div_nonneg hM hγ.le]
  have hR₀ : 0 ≤ R := by unfold R; positivity
  have hR₁ : 1 ≤ R := by
    dsimp only [R]
    have h : 0 ≤ lower ^ (β - 1) * M := by positivity
    linarith
  have hmargin : R ≤ Ms := spectral_temporal_margin hlower hA₀ hK
  have hMs : 1 ≤ Ms := hR₁.trans hmargin
  have hβ : 0 ≤ β := (by norm_num : 0 ≤ (1 / 2 : ℝ)).trans hβ₀.le
  obtain ⟨τ₀, hτ₀, Ctime, hCtime, htime⟩ := common_galerkin_temporal_error hMs hKd hβ₁ hT
  obtain ⟨τg, hτg, hcut, hunit⟩ :=
    exists_power_step_threshold (add_nonneg hCtime hM) hτ₀ zero_lt_one hγ
  let Cgrad := gridGradientConstant ν Ms Ctime M
  let Cinc := scalarIncrementConstant Ms T Ctime
  let Cx := Ctime + M
  let Cf := Real.exp 1 * (1 + Ctime * T) * (4 * Ms ^ 3)
  let Cstage := ((Real.sqrt ν)⁻¹ + A₀) * Real.sqrt (Cx * (Cx + 2 * M + Cf))
  have hCx : 0 ≤ Cx := add_nonneg hCtime hM
  have hCf : 0 ≤ Cf := by unfold Cf; positivity
  have hCs : 0 ≤ Cstage := by unfold Cstage; positivity
  have hMs₀ : 0 ≤ Ms := zero_le_one.trans hMs
  have hCgrad : 0 ≤ Cgrad := by unfold Cgrad gridGradientConstant; positivity
  have hCinc : 0 ≤ Cinc := by unfold Cinc scalarIncrementConstant; positivity
  refine ⟨Ctime, hCtime, τg, hτg, Cgrad, hCgrad, Cinc, hCinc, Cstage, hCs, ?_⟩
  intro V G _ _ _ _ _ _ A B D q U hsymm hcoercive hform hskew htri hstrong hstrong₄ hAgmon
    hFirst hLast hU hU₀ hGraph₀ j v S N τ hτ hgrid hv₀ hS₀ hmethod
  obtain ⟨b, μ, hμ, heq⟩ := symmetric_generator_coordinates A.toLinearMap hsymm hcoercive
  let L := spectralOperator b μ
  let J := spectralStageMap b μ β
  let G₁ := spectralEnergyMap b μ
  let E := (spectralFlow b μ τ).toLinearMap
  let t := fun n : ℕ => (n : ℝ) * τ
  let u := U ∘ t
  let dU := fun r => galerkinField A B (U r)
  have hSpec : A = L := by
    ext z
    exact (heq z).trans (spectralOperator_apply b μ z).symm
  have hD (z : V) : Real.sqrt ν * ‖D z‖ = ‖G₁ z‖ := by
    have h := spectral_gradient_norm b μ D z hν (fun i => hlower.trans_le (hμ i)) (by
      change ⟪L z, z⟫ = _
      rw [← hSpec]
      exact hform z)
    change ‖D z‖ = (Real.sqrt ν)⁻¹ * ‖G₁ z‖ at h
    rw [h, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.2 hν).ne', one_mul]
  have hAgmon' (z : V) : q z ≤ A₀ * Real.sqrt (‖z‖ * ‖L z‖) := by
    rw [← hSpec]
    exact hAgmon z
  have hFirst' (a b z : V) : |⟪B a b, z⟫| ≤ K * q a * ‖G₁ b‖ * ‖z‖ := by
    rw [← hD]
    exact hFirst a b z
  have hLast' (a b z : V) : |⟪B a b, z⟫| ≤ K * ‖a‖ * ‖G₁ b‖ * q z := by
    rw [← hD]
    exact hLast a b z
  obtain ⟨hreg, _, _, hvariation⟩ :=
    hregularity A B D U hform hskew htri hstrong hstrong₄ hU hU₀ hGraph₀
  have hgraph (r : ℝ) (hr : r ∈ Icc 0 T) : ‖L (U r)‖ ≤ M := by
    rw [← hSpec]
    exact (hreg r hr).2.2.1
  have hderiv (r : ℝ) (hr : r ∈ Icc 0 T) : ‖dU r‖ ≤ M := (hreg r hr).2.2.2.1
  have hForce (r : ℝ) (hr : r ∈ Icc 0 T) : ‖B (U r) (U r)‖ ≤ M :=
    (hreg r hr).2.2.2.2.1
  have hU' (r : ℝ) (hr : r ∈ Icc 0 T) :
      HasDerivWithinAt U (-L (U r) - B (U r) (U r)) (Icc 0 T) r := by
    rw [← hSpec]
    exact hU r hr
  have hVari : (∫ r in (0 : ℝ)..T, ‖B (U r) (-L (U r) - B (U r) (U r)) +
      B (-L (U r) - B (U r) (U r)) (U r)‖) ≤ M := by
    rw [← hSpec]
    exact hvariation
  obtain ⟨data, hdata⟩ := build_spectral_temporal_bounds b μ q (convectionLinear B) hτ.le
    hlower hμ hβ₀ hA₀ hK hR₀ hAgmon' (galerkin_skew_of_cancel B hskew) hFirst' hLast'
  have hPositive (i) : 0 < μ i := hlower.trans_le (hμ i)
  have hJ (z : V) : ‖J (E z)‖ ≤ Ms * τ ^ (-β) * ‖z‖ := by
    have h := spectral_stage_lag b μ z hτ hPositive hβ hβ₁.le 1 (by decide)
    simp only [pow_one, Nat.cast_one, one_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left
      (Real.rpow_nonneg hτ.le _) hMs) (norm_nonneg _))
  have hL (m : ℕ) (hm : 0 < m) (z : V) : ‖G₁ ((E ^ m) z)‖ ≤
      Ms * (((m : ℝ) * τ) ^ (-(1 / 2 : ℝ))) * ‖z‖ := by
    have h := spectral_stage_lag b μ z hτ hPositive
      (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num : (1 / 2 : ℝ) ≤ 1) m hm
    exact h.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left
      (Real.rpow_nonneg (by positivity) _) hMs) (norm_nonneg _))
  have hnode (i : ℕ) (hi : i ≤ N) : t i ∈ Icc 0 T := ⟨by dsimp [t]; positivity,
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hτ.le).trans hgrid⟩
  have hRgraph : lower ^ (β - 1) * M ≤ Ms := by
    apply le_trans _ hmargin
    dsimp only [R]
    linarith
  have hRderiv : 2 * M ≤ Ms := by
    apply le_trans _ hmargin
    dsimp only [R]
    have h : 0 ≤ lower ^ (β - 1) * M := by positivity
    linarith
  have hUall (i : ℕ) (hi : i ≤ N) : ‖J (u i)‖ ≤ Ms := by
    have h := spectral_graph_comparison b μ (u i) hlower hμ hβ₁.le
    have hz : ‖J (u i)‖ ≤ lower ^ (β - 1) * ‖L (u i)‖ := by
      simpa only [J, L, spectralStageMap, ContinuousLinearMap.coe_coe,
        spectralOperator_apply, Real.rpow_one] using h
    exact (hz.trans (mul_le_mul_of_nonneg_left (hgraph (t i) (hnode i hi))
      (Real.rpow_nonneg hlower.le _))).trans hRgraph
  have hUinc (i : ℕ) (hi : i < N) : ‖u (i + 1) - u i‖ + ‖E (u i) - u i‖ ≤ Ms * τ := by
    have ht : t i + τ = t (i + 1) := by simp [t, Nat.cast_add, add_mul]
    have hEnd : t i + τ ≤ T := ht.le.trans (hnode (i + 1) (Nat.succ_le_of_lt hi)).2
    have h := (spectral_reference_stages b μ U dU (β := β) hlower hμ hβ₁.le hτ
      (hnode i hi.le).1 hEnd hgraph hU hderiv).2
    have hsum : ‖u (i + 1) - u i‖ + ‖E (u i) - u i‖ ≤ (2 * M) * τ := by
      simpa only [ht, ← two_mul] using h
    exact hsum.trans (mul_le_mul_of_nonneg_right hRderiv hτ.le)
  have hdef := diagonal_common_stage_defect_bounds b μ B U N hPositive hτ hβ hβ₁
    hM hgrid hU' hForce hVari
  have hJinc (i : ℕ) (hi : i ≤ N) : ‖J (E (u i) - u i)‖ ≤ M * τ ^ (1 - β) := by
    have heq : J (E (u i) - u i) =
        spectralMultiplier b (fun k => μ k ^ β * (Real.exp (-(τ * μ k)) - 1)) (u i) := by
      apply b.repr.injective
      apply PiLp.ext
      intro k
      simp [J, E, spectralStageMap, spectralFlow, spectralOperator_apply, PiLp.sub_apply]
      ring
    rw [heq]
    have h := spectral_increment_bound b μ (u i) (θ := 1 - β) (ρ := β) hτ hPositive
      hγ.le (by linarith)
    rw [show β + (1 - β) = 1 by ring] at h
    simp only [Real.rpow_one] at h
    exact h.trans (by
      rw [mul_comm M]
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hτ.le _)
      simpa only [L, spectralOperator_apply] using hgraph (t i) (hnode i hi))
  have hE : E = (NormedSpace.exp ℝ ((-τ) • A)).toLinearMap := by
    dsimp only [E]
    rw [diagonalHeat_eq_exp, ← show L = spectralOperator b μ from rfl, ← hSpec]
  have hstep : IsTrajectory E (convectionLinear B) j v S N τ (τ * T⁻¹) := by rw [hE]; exact hmethod
  have hv0 : v 0 = u 0 := by simpa [u, t] using hv₀
  have hx0 : ‖stageFilter E j (v 0) - u 0‖ ≤ Kd * τ := by
    rw [hv0]
    cases j with
    | a => simp [stageFilter, mul_nonneg hKd hτ.le]
    | b =>
      change ‖E (u 0) - u 0‖ ≤ _
      have h := spectral_flow_increment b μ (u 0) hτ hPositive
      exact h.trans (by
        rw [mul_comm Kd]
        apply mul_le_mul_of_nonneg_left _ hτ.le
        exact (show ‖L (u 0)‖ ≤ M from hgraph (t 0) (hnode 0 (Nat.zero_le _))).trans hMKd)
  have hJx0 : ‖J (stageFilter E j (v 0) - u 0)‖ ≤ Kd * τ ^ (1 - β) := by
    rw [hv0]
    cases j with
    | a => simp [stageFilter]; positivity
    | b =>
      exact (hJinc 0 (Nat.zero_le _)).trans
        (mul_le_mul_of_nonneg_right hMKd (Real.rpow_nonneg hτ.le _))
  obtain ⟨hnodal, hstage⟩ := htime E J G₁ (convectionLinear B) data hdata j v u S N τ hτ
    hgrid hv0 hS₀ hstep hJ hL hUall hUinc hx0 hJx0 hdef.1 hdef.2
  have hvel (n : ℕ) (hn : n ≤ N) : ‖v n - u n‖ ≤ Ctime*τ :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans (hnodal n hn)
  have hstageSmall (hτg' : τ ≤ τg) (n : ℕ) (hn : n ≤ N) :
      ‖J (stageFilter E j (v n) - u n)‖ ≤ 1 := by
    exact ((hstage (hτg'.trans hcut) n hn).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hM)
        (Real.rpow_nonneg hτ.le _))).trans (hunit hτ.le hτg')
  have hstage₁ (hτg' : τ ≤ τg) (n : ℕ) (hn : n ≤ N) :
      ‖J (stageError E j v u n)‖ ≤ 1 := by
    have hb := hstage (hτg'.trans hcut) n hn
    have hfilter : ‖J (stageFilter E j (u n) - u n)‖ ≤ M * τ ^ (1 - β) := by
      cases j with
      | a => simp [stageFilter]; positivity
      | b => exact hJinc n hn
    have heq : stageError E j v u n =
        (stageFilter E j (v n) - u n) - (stageFilter E j (u n) - u n) := by
      unfold stageError
      abel
    rw [heq, map_sub]
    exact ((norm_sub_le _ _).trans (add_le_add hb hfilter)).trans
      (by rw [← add_mul]; exact hunit hτ.le hτg')
  refine ⟨hnodal, ?_, ?_⟩
  · intro hτg' n hn
    dsimp only
    rw [← hE]
    let F := fun z : V => B z z
    let Y := fun i => stageFilter E j (v i)
    let δ := τ * T⁻¹
    let α := fun i => S (i + 1) / sExact δ (i + 1)
    let g := fun i => α i • F (Y i)
    have hX (i : ℕ) (hi : i ≤ N) : ‖Y i - u i‖ ≤ Cx * τ := by
      cases j with
      | a => exact (hvel i hi).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hM) hτ.le)
      | b =>
        change ‖E (v i) - u i‖ ≤ _
        rw [show E (v i) - u i = E (v i - u i) + (E (u i) - u i) by rw [map_sub]; abel]
        have he : ‖E (u i) - u i‖ ≤ M * τ := by
          simpa only [mul_comm] using (spectral_flow_increment b μ (u i) hτ hPositive).trans
            (mul_le_mul_of_nonneg_left (hgraph (t i) (hnode i hi)) hτ.le)
        exact (((norm_add_le _ _).trans (add_le_add (data.contractive _) he)).trans
          (add_le_add (hvel i hi) le_rfl)).trans_eq (by unfold Cx; ring)
    have hG (i : ℕ) (hi : i < N) : ‖g i‖ ≤ Cf := by
      have hy := norm_add_le (J (Y i - u i)) (J (u i))
      rw [← map_add, sub_add_cancel] at hy
      have hy' : ‖J (Y i)‖ ≤ 2 * Ms :=
        hy.trans (by linarith only [hstageSmall hτg' i hi.le, hUall i hi.le, hMs])
      have hF' : ‖F (Y i)‖ ≤ 4 * Ms ^ 3 := by
        have hb := data.strong_convection (Y i) (Y i)
        rw [hdata] at hb
        exact hb.trans (calc
          _ ≤ Ms * (2 * Ms) * (2 * Ms) := by gcongr
          _ = _ := by ring)
      have hinv : (sExact δ (i + 1))⁻¹ ≤ Real.exp 1 := by
        rw [sExact, ← Real.exp_neg, neg_mul, neg_neg]
        apply Real.exp_le_exp.mpr
        dsimp only [δ]
        have hh := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_of_lt hi))
          hτ.le).trans hgrid
        rw [← mul_assoc, ← mul_inv_cancel₀ hT.ne']
        exact mul_le_mul_of_nonneg_right hh (inv_nonneg.mpr hT.le)
      have hs₀ : 0 ≤ sExact δ (i + 1) := (Real.exp_pos _).le
      have hs₁ : sExact δ (i + 1) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (Nat.cast_nonneg _)) (by dsimp only [δ]; positivity))
      have hSav₀ := abs_add_le (S (i + 1) - sExact δ (i + 1)) (sExact δ (i + 1))
      rw [sub_add_cancel, abs_of_nonneg hs₀] at hSav₀
      have hτT : τ ≤ T := (le_mul_of_one_le_left hτ.le
        (by exact_mod_cast (show 1 ≤ N by omega))).trans hgrid
      have hSav : |S (i + 1)| ≤ 1 + Ctime * T := by
        change |S (i + 1)| ≤ |savError (τ * T⁻¹) S (i + 1)| + sExact δ (i + 1) at hSav₀
        linarith only [hSav₀, hs₁, hnodal (i + 1) (by omega),
          norm_nonneg (v (i + 1) - u (i + 1)), mul_le_mul_of_nonneg_left hτT hCtime]
      have hc : |α i| ≤ Real.exp 1 * (1 + Ctime * T) := by
        dsimp only [α]
        rw [div_eq_mul_inv, abs_mul, abs_of_nonneg (inv_nonneg.mpr hs₀), mul_comm (Real.exp 1)]
        exact mul_le_mul hSav hinv (inv_nonneg.mpr hs₀) (by positivity)
      dsimp only [g]
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hc hF' (norm_nonneg _) (by positivity)
    have hAE (z : V) : ‖L (E z)‖ ≤ τ⁻¹ * ‖z‖ := by
      have hp := spectral_stage_lag b μ z hτ hPositive
        (β := 1) (by norm_num) le_rfl 1 (by decide)
      simpa only [L, spectralStageMap, pow_one, Nat.cast_one, one_mul,
        Real.rpow_one, Real.rpow_neg_one] using hp
    have hCon (z : V) : ‖L (E z)‖ ≤ ‖L z‖ := by
      have he : L (E z) = E (L z) := by
        simp only [L, E, spectralFlow, ContinuousLinearMap.coe_coe, spectralOperator_apply, multiplier_comp]
        congr 1
        funext i
        ring
      rw [he]
      exact data.contractive _
    have hYstep (i : ℕ) (hi : i < N) : Y (i + 1) = E (Y i) - τ • E (g i) := by
      dsimp only [Y]
      rw [common_stage_step E (convectionLinear B) j _ _ (hstep i hi)]
      dsimp only [g, F, α, Y, δ]
      rw [map_smul, smul_smul]
      have hc : τ / sExact (τ * T⁻¹) (i + 1) * S (i + 1) =
          τ * (S (i + 1) / sExact (τ * T⁻¹) (i + 1)) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        ring
      rw [hc]
      rfl
    have hgraph' (i : ℕ) (hi : i ≤ N) : ‖L (u i)‖ ≤ M := hgraph _ (hnode i hi)
    have hAx := common_stage_error_graph_bound E L j v u g N hτ hCx hCf hv0
      hgraph' hX hG hAE hCon hYstep n hn
    let x := Y n - u n
    have hxform : ⟪L x, x⟫ = ν * ‖D x‖ ^ 2 := by rw [← hSpec]; exact hform x
    exact stage_error_agmon_energy L.toLinearMap D q x hν hA₀ hCx
      (by positivity) hτ.le (hX n hn) hAx hxform (hAgmon' x)
  · intro _ gu h Cspace hτg' hgrid' hh hspace₀ hspace
    have hForceCont : ContinuousOn (fun r => B (U r) (U r)) (Icc 0 T) := by
      have huCont : ContinuousOn U (Icc 0 T) := fun r hr => (hU r hr).continuousWithinAt
      exact (continuousOn_const.clm_apply huCont).clm_apply huCont
    have hform' (z : V) : ⟪spectralMultiplier b μ z, z⟫ = ν * ‖D z‖ ^ 2 := by
      rw [← heq]
      exact hform z
    have hgrad := actual_grid_gradient_bounds b μ D (convectionLinear B) j data v U S gu N hν
      hT hτ hPositive hh hCtime hspace₀ hgrid' hv₀ hS₀ hform' hstep hForce hForceCont hU'
      (hdata.symm ▸ hUall) (hstage₁ hτg') hvel hspace
    have hdiss := actual_grid_error_dissipation data j v u S N hT hτ hgrid' hstep (hdata.symm ▸ hUall)
      (hdata.symm ▸ hUinc) (hstage₁ hτg') hnodal
    change GridGradientBounds D E j v gu N τ T _ at hgrad
    change GridErrorDissipation E _ S N τ T _ _ at hdiss
    rw [hE] at hgrad hdiss
    simpa only [Cgrad, Cinc, hdata] using And.intro hgrad hdiss

/-- The two semidiscrete SAV schemes converge at first temporal order on
the full admissible grid, as a consequence of the combined nodal,
gradient and dissipation estimates. -/
theorem semidiscrete_sav_temporal {T ν lower C A₀ K L₀ β : ℝ}
    (hT : 0 < T) (hν : 0 < ν) (hlower : 0 < lower) (hC : 0 ≤ C)
    (hA₀ : 0 ≤ A₀) (hK : 0 ≤ K) (hL₀ : 0 ≤ L₀)
    (hβ₀ : 1 / 2 < β) (hβ₁ : β < 1) :
    ∃ Ctime ≥ 0, ∀ {V G : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      [FiniteDimensional ℝ V] [CompleteSpace V] [NormedAddCommGroup G] [NormedSpace ℝ G]
      (A : V →L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] V) (D : V →L[ℝ] G)
      (q : Seminorm ℝ V) (U : ℝ → V),
      A.toLinearMap.IsSymmetric →
      (∀ z, lower * ‖z‖ ^ 2 ≤ ⟪A z, z⟫) →
      (∀ z, ⟪A z, z⟫ = ν * ‖D z‖ ^ 2) →
      (∀ a b, ⟪B a b, b⟫ = 0) →
      (∀ a b, |⟪B a b, a⟫| ≤ C * ‖D b‖ * ‖a‖ * ‖D a‖) →
      (∀ a b, ‖B a b‖ ≤ C * Real.sqrt (‖a‖ * ‖A a‖) * ‖D b‖) →
      (∀ a b, ‖B a b‖ ≤ C * Real.sqrt (‖a‖ * ‖D a‖) * Real.sqrt (‖D b‖ * ‖A b‖)) →
      (∀ z, q z ≤ A₀ * Real.sqrt (‖z‖ * ‖A z‖)) →
      (∀ a b z, |⟪B a b, z⟫| ≤ K * q a * (Real.sqrt ν * ‖D b‖) * ‖z‖) →
      (∀ a b z, |⟪B a b, z⟫| ≤ K * ‖a‖ * (Real.sqrt ν * ‖D b‖) * q z) →
      (∀ t ∈ Icc 0 T, HasDerivWithinAt U (galerkinField A B (U t)) (Icc 0 T) t) →
      ‖U 0‖ ≤ L₀ → ‖A (U 0)‖ ≤ L₀ →
      ∀ (j : Variant) (v : ℕ → V) (S : ℕ → ℝ) (N : ℕ) (τ : ℝ),
      0 < τ → (N : ℝ) * τ ≤ T → v 0 = U 0 → S 0 = 1 →
      IsTrajectory (NormedSpace.exp ℝ ((-τ) • A)).toLinearMap
        (convectionLinear B) j v S N τ (τ * T⁻¹) →
      ∀ n ≤ N, ‖v n - U ((n : ℝ) * τ)‖ + |savError (τ * T⁻¹) S n| ≤ Ctime * τ := by
  obtain ⟨Ct, hCt, _, _, _, _, _, _, _, _, bounds⟩ :=
    semidiscrete_sav_bounds hT hν hlower hC hA₀ hK hL₀ hβ₀ hβ₁
  refine ⟨Ct, hCt, ?_⟩
  intro V G _ _ _ _ _ _ A B D q U hsymm hcoercive hform hskew htri hstrong hstrong₄ hAgmon
    hFirst hLast hU hU₀ hGraph₀ j v S N τ hτ hgrid hv₀ hS₀ hmethod
  exact (bounds A B D q U hsymm hcoercive hform hskew htri hstrong hstrong₄ hAgmon
    hFirst hLast hU hU₀ hGraph₀ j v S N τ hτ hgrid hv₀ hS₀ hmethod).1

end LRISAV
