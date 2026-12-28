import CNSAV.PaperTheorem

/-! A uniform scalar contribution to the full strong sum and its combination
with two-sided estimates of the first convective load. -/

namespace CNSAV.Rough
open scoped BigOperators

/-- The scalar component of the strong sum controls the squared change
between the first and last nodes, divided by the total time. Accuracy
at the last node bounds this change below independently of the grids. -/
theorem terminal_lower {H V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {T γ : ℝ} (ht : 0 < T) (hg : 0 < γ)
    (N : ℕ) (t : ℕ → ℝ) (J : H ≃L[ℝ] V) (U : ℕ → V) (S : ℕ → ℝ)
    (mono : StrictMono t) (zero : t 0 = 0) (last : t (N+2) = T) (init : S 0 = 1)
    (close : |Real.exp (-γ*T)-S (N+2)| ≤ (1 - Real.exp (-γ*T))/2) :
    (1 - Real.exp (-γ*T))^2 / (4*T) ≤ strongSum (N+2) t J U S := by
  let k := stepSize t
  let q (i : ℕ) := (S (i+1)-S i)/k i
  let A := Finset.range (N+2)
  have kp (i : ℕ) : 0 < k i := sub_pos.mpr (mono (Nat.lt_succ_self i))
  have time : ∑ i ∈ A, k i = T := by
    simp only [A, k, stepSize, Finset.sum_range_sub, zero, last, sub_zero]
  have increment : ∑ i ∈ A, k i * q i = S (N+2)-1 := by
    calc
      _ = ∑ i ∈ A, (S (i+1)-S i) := Finset.sum_congr rfl fun i _ => by
        dsimp only [q]
        field_simp [(kp i).ne']
      _ = _ := by simp only [A, Finset.sum_range_sub, init]
  have cauchy := Finset.sum_mul_sq_le_sq_mul_sq A
    (fun i => Real.sqrt (k i)) (fun i => Real.sqrt (k i) * q i)
  simp only [mul_pow, Real.sq_sqrt (kp _).le, ← mul_assoc, Real.mul_self_sqrt (kp _).le,
    time, increment] at cauchy
  have end_gap : Real.exp (-γ*T) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith only [mul_pos hg ht])
  have terminal : (1 - Real.exp (-γ*T))/2 ≤ 1-S (N+2) := by
    linarith only [close, neg_abs_le (Real.exp (-γ*T)-S (N+2))]
  have gap_sq := pow_le_pow_left₀ (by linarith : 0 ≤ (1 - Real.exp (-γ*T))/2) terminal 2
  have scalar_bound : (1 - Real.exp (-γ*T))^2 / (4*T) ≤ ∑ i ∈ A, k i * (q i)^2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [gap_sq, cauchy]
  refine scalar_bound.trans ?_
  unfold strongSum
  exact le_add_of_nonneg_left (add_nonneg
    (Finset.sum_nonneg fun i _ => mul_nonneg (kp i).le (sq_nonneg _))
    (Finset.sum_nonneg fun i _ => mul_nonneg (kp i).le (sq_nonneg _)))

/-- A mesh-independent step threshold makes the terminal error less than
half the exact scalar decay. This threshold uses the uniform error constant
and the prescribed final time and grading exponent. -/
theorem terminal_small {T γ M α : ℝ} (ht : 0 < T) (hg : 0 < γ) :
    ∃ τ₀ > 0, ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
      Real.sqrt M * τ^2 * (min 1 T)^(2*α-3/2) ≤ (1-Real.exp (-γ*T))/2 := by
  let A := Real.sqrt M * (min 1 T)^(2*α-3/2)
  let D := (1-Real.exp (-γ*T))/2
  have hA : 0 ≤ A := mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (by positivity) _)
  have hA' : 0 < A + 1 := by positivity
  have end_gap : Real.exp (-γ*T) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith only [mul_pos hg ht])
  have hD : 0 < D := by unfold D; linarith
  refine ⟨min 1 (D/(A+1)), lt_min zero_lt_one (div_pos hD hA'), ?_⟩
  intro τ hp hτ
  have t1 := (le_min_iff.mp hτ).1
  have t2 := (le_div_iff₀ hA').mp (le_min_iff.mp hτ).2
  have hsq : τ^2 ≤ τ := by nlinarith only [mul_le_mul_of_nonneg_left t1 hp.le]
  calc
    _ = A * τ^2 := by unfold A; ring
    _ ≤ A * τ := mul_le_mul_of_nonneg_left hsq hA
    _ ≤ τ * (A+1) := by linarith only [hp.le]
    _ ≤ D := t2

/-- Combine a uniform lower bound on the strong sum and the two-sided
first-load estimate. The constant part of the lower bound comes from
the scalar component, while the growing part comes from the initial load. -/
theorem strong_bounds {c C a A b δ X G S : ℝ}
    (ha : 0 ≤ a) (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hX : 0 ≤ X)
    (hl : c * X ≤ G) (hu : G ≤ C * X)
    (sl : a * (δ * G) ≤ S) (su : S ≤ A * (1 + δ * G)) (base : b ≤ S) :
    (min b (a * c) / 2) * (1 + δ * X) ≤ S ∧
      S ≤ A * max 1 C * (1 + δ * X) := by
  have hdx := mul_nonneg hδ hX
  have grow := (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hl hδ) ha).trans sl
  have lo := (min_le_right b (a * c))
  have m := (mul_le_mul_of_nonneg_right lo hdx)
  constructor
  · linarith only [(min_le_left b (a * c)).trans base, grow, m]
  · apply su.trans
    have hbound := (mul_le_mul_of_nonneg_left hu hδ).trans
      (show δ*(C*X) ≤ max 1 C*(δ*X) from by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) C) hdx)
    have hs : 1 + δ * G ≤ max 1 C + max 1 C * (δ * X) :=
      add_le_add (le_max_left _ _) hbound
    exact (mul_le_mul_of_nonneg_left hs hA).trans_eq (by ring)

/-- Uniform equivalence between the complete strong sum and one plus the
weighted first convective load. The graded-mesh result supplies the same
trajectory for the load comparison and the terminal scalar estimate.
The time threshold and comparison constants are uniform for an initial
energy ball of radius `E₀`. -/
theorem graded_strong_bounds (T α G Dg R Pg g V₀ S₀ γ C E₀ : ℝ)
    (hT : 0 < T) (ar : 3/4 ≤ α ∧ α < 1) (hG : 0 ≤ G) (hR : 0 ≤ R)
    (hg : 0 < g) (hγ : 0 < γ) (hC : 1 ≤ C) (hE : 0 ≤ E₀) :
    ∃ τ₀ > 0, ∃ a > 0, ∃ A > 0, ∀ {H V X E Q Ω F : Type}
      [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
      [NormedAddCommGroup X] [InnerProductSpace ℝ X]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      [AddCommGroup Q] [Module ℝ Q]
      [MeasurableSpace Ω] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      (N : ℕ) (t : ℕ → ℝ) (τ h χ : ℝ) (J : H ≃L[ℝ] V) (mass : V →ₗᵢ[ℝ] E)
      (energy : H →ₗᵢ[ℝ] X) (inc : X →L[ℝ] E)
      (Xh : Submodule ℝ X) (Qh : Submodule ℝ Q) (div : X →ₗ[ℝ] Q →ₗ[ℝ] ℝ)
      (grad4 : Seminorm ℝ X) (linf : Seminorm ℝ V) (l4 : V → ℝ) (μ : MeasureTheory.Measure Ω)
      (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H) (u₀ : solenoidalSpace div),
      let z := J (energyProjection J mass (inc (u₀ : X)))
      let I := t 1 * ‖convectionOperator J b z z‖^2
      TwoSidedMesh N t T τ α G Dg R Pg g V₀ S₀ → 0 < h → τ ≤ τ₀ →
      MixedStokesLiftAssumptions J mass energy inc Xh Qh div grad4 h C →
      ∀ spatial : SobolevInputs (F := F) J mass energy inc grad4 linf l4 μ b h C ((2*α-3/2)/4) χ,
      (α = 3/4 → ∀ v, spatial.fields.divergence v =ᵐ[μ] 0) →
      ‖(u₀ : X)‖ ≤ E₀ →
      ∃ (U : ℕ → V) (S : ℕ → ℝ),
        Trajectory (N+2) t 1 γ z (fun v w => stiffnessForm J v w)
          (fun x y v => convectionForm J b x y v) U S ∧
        a * (1 + I) ≤ strongSum (N+2) t J U S ∧ strongSum (N+2) t J U S ≤ A * (1 + I) := by
  obtain ⟨τ₁, hτ₁, M, hM, B, hB, main⟩ :=
    main_on_graded_mixed_mesh T α G Dg R Pg g V₀ S₀ γ C E₀ hT ar hG hR hg hγ hC hE
  obtain ⟨_, _, run⟩ := main 0 le_rfl
  obtain ⟨τ₂, hτ₂, terminal⟩ := terminal_small (M := M) (α := α) hT hγ
  let A := B + 1
  let d := (1-Real.exp (-γ*T))^2 / (4*T)
  have hA : 0 < A := by dsimp [A]; positivity
  have end_gap : 0 < 1 - Real.exp (-γ*T) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith only [mul_pos hγ hT]))
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨min τ₁ τ₂, lt_min hτ₁ hτ₂, min d A⁻¹ / 2, by positivity, A, hA, ?_⟩
  intro H V X E Q Ω F _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    N t τ h χ J mass energy inc Xh Qh div grad4 linf l4 μ b u₀ z I
    mesh hh small lift spatial endpoint initial
  obtain ⟨w, _, _, _, U, S, _, sol, _, _, _, _, joint, _, _, _, comp, _⟩ :=
    run (F := F) N t τ h χ J mass energy inc Xh Qh div grad4 linf l4 μ b u₀
      mesh hh (le_min_iff.mp small).1 lift spatial endpoint initial
  refine ⟨U, S, sol, ?_⟩
  let σ := min 1 T
  let μt := 2*α-3/2
  have hσ : 0 ≤ σ := le_min zero_le_one hT.le
  have scale : (σ ^ μt)^2 = σ^(4*α-3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hσ]
    congr 1
    unfold μt
    ring
  have endpoint_energy := joint (N+2) le_rfl
  rw [jointEnergy, mesh.endTime] at endpoint_energy
  have scalar_sq : (Real.exp (-γ*T)-S (N+2))^2 ≤ (Real.sqrt M * τ^2 * σ^μt)^2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hM, scale, show (τ^2)^2 = τ^4 by ring]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans (by simpa only [σ] using endpoint_energy)
  have scalar_rate : |Real.exp (-γ*T)-S (N+2)| ≤ Real.sqrt M * τ^2 * σ^μt :=
    le_of_sq_le_sq (by simpa only [sq_abs] using scalar_sq)
      (mul_nonneg (by positivity) (Real.rpow_nonneg hσ _))
  have base : d ≤ strongSum (N+2) t J U S :=
    terminal_lower hT hγ N t J U S mesh.increasing mesh.zero mesh.endTime sol.initialS
      (scalar_rate.trans (terminal τ mesh.tau_pos (le_min_iff.mp small).2))
  change t 1 * ‖stepLoad J b t U 0‖^2 ≤ B * strongSum (N+2) t J U S ∧
    strongSum (N+2) t J U S ≤ B * (1 + t 1 * ‖stepLoad J b t U 0‖^2) at comp
  have first : stepLoad J b t U 0 = convectionOperator J b z z := by
    simp [stepLoad, history, sol.initialU, z]
  rw [first] at comp
  change I ≤ B * strongSum (N+2) t J U S ∧ strongSum (N+2) t J U S ≤ B * (1 + I) at comp
  have growing : A⁻¹ * I ≤ strongSum (N+2) t J U S := by
    rw [inv_mul_eq_div, div_le_iff₀ hA]
    dsimp only [A]
    linarith only [comp.1, (le_of_lt hd).trans base]
  have I0 : 0 ≤ I := mul_nonneg
    (by rw [← mesh.zero]; exact (mesh.increasing (by decide : 0 < 1)).le) (sq_nonneg _)
  constructor
  · linarith only [(min_le_left d A⁻¹).trans base, growing,
      mul_le_mul_of_nonneg_right (min_le_right d A⁻¹) I0]
  · exact comp.2.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))

end CNSAV.Rough
