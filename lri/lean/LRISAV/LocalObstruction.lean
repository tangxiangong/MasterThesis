import LRISAV.AppendixA
import LRISAV.SpectralGalerkin
import Mathlib.Analysis.Calculus.MeanValue

/-! The energy-dual local error obstruction for both spatially continuous
LRI-SAV variants. The energy embedding is `J`, its adjoint measures the
dual norm, and the inverse Stokes operator is `J J†`. -/

namespace LRISAV

open Filter FiniteElement MeasureTheory Set
open scoped Interval RealInnerProductSpace Topology

section Spectrum

variable {V H ι I : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem dual_norm_tendsto_of_mode_limits
    (J : V →L[ℝ] H) (b : HilbertBasis ι ℝ H) (ρ : ι → ℝ)
    (hEig : ∀ i, continuousInverse J (b i) = ρ i • b i)
    {l : Filter I} (d : I → H) {g : H}
    (hg : g ∉ LinearMap.range J.toLinearMap)
    (hmode : ∀ i, Tendsto (fun t => ρ i * ⟪d t, b i⟫) l (𝓝 ⟪g, b i⟫)) :
    Tendsto (fun t => ‖J.adjoint (d t)‖) l atTop := by
  classical
  rw [tendsto_atTop]
  intro M
  by_contra hf
  let s : Set I := {t | ¬ M ≤ ‖J.adjoint (d t)‖}
  have hs : (l ⊓ 𝓟 s).NeBot :=
    frequently_iff_neBot.mp (show ∃ᶠ t in l, ¬ M ≤ ‖J.adjoint (d t)‖ by
      intro h
      exact hf (h.mono fun _ ht => not_not.mp ht))
  let u : Ultrafilter I := Ultrafilter.of (l ⊓ 𝓟 s)
  have hu : (u : Filter I) ≤ l ⊓ 𝓟 s := Ultrafilter.of_le _
  have huS : ∀ᶠ t in (u : Filter I), t ∈ s := hu (mem_inf_of_right (mem_principal_self s))
  let y : I → V := fun t => if t ∈ s then J.adjoint (d t) else 0
  obtain ⟨v, hv, -⟩ := weak_limit_of_bounded u y (M := max M 0) fun t => by
    dsimp [y]
    split_ifs with ht
    · exact (lt_of_not_ge ht).le.trans (le_max_left _ _)
    · simp
  have hy : (fun t => J.adjoint (d t)) =ᶠ[(u : Filter I)] y :=
    huS.mono fun t ht => (if_pos ht).symm
  have hm (i : ι) : ⟪J v, b i⟫ = ⟪g, b i⟫ := by
    have hv' := (hv (J.adjoint (b i))).congr' (hy.fun_comp fun z => ⟪z, J.adjoint (b i)⟫).symm
    have hv'' : Tendsto (fun t => ρ i * ⟪d t, b i⟫) (u : Filter I) (𝓝 ⟪J v, b i⟫) := by
      rw [← J.adjoint_inner_right v]
      refine hv'.congr fun t => ?_
      change ⟪J.adjoint (d t), J.adjoint (b i)⟫ = _
      rw [J.adjoint_inner_left, show J (J.adjoint (b i)) = continuousInverse J (b i) from rfl,
        hEig, real_inner_smul_right]
    exact tendsto_nhds_unique hv'' ((hmode i).mono_left (hu.trans inf_le_left))
  apply hg
  refine ⟨v, b.repr.injective ?_⟩
  ext i
  simpa only [HilbertBasis.repr_apply_apply, real_inner_comm (b i)] using hm i

private theorem heat_symmetric (J : V →L[ℝ] H) (b : HilbertBasis ι ℝ H)
    {τ : ℝ} (hτ : 0 < τ) : (continuousStokesFlow b J τ).toLinearMap.IsSymmetric := by
  apply IsSelfAdjoint.isSymmetric
  rw [continuousStokesFlow, if_pos hτ]
  apply (complexifyOperator_isometry b).injective
  change complexifyOperatorHom b (star _) = complexifyOperatorHom b _
  rw [map_star]
  change IsSelfAdjoint (complexifyOperator b (realOperatorCfc b (inverseHeat τ) (continuousInverse J)))
  rw [complexify_realOperatorCfc]
  exact IsSelfAdjoint.cfc

private theorem heat_eigen_pairing (J : V →L[ℝ] H) (b : HilbertBasis ι ℝ H)
    (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i)
    (hEig : ∀ i, continuousInverse J (b i) = ρ i • b i)
    {t : ℝ} (ht : 0 < t) (f : H) (i : ι) :
    ⟪continuousStokesFlow b J t f, b i⟫ = Real.exp (-t / ρ i) * ⟪f, b i⟫ := by
  have hA : (continuousInverse J).IsPositive := J.isPositive_self_comp_adjoint
  have hact : continuousStokesFlow b J t (b i) = Real.exp (-t / ρ i) • b i := by
    rw [continuousStokesFlow, if_pos ht, real_cfc_eigen b (continuousInverse J) hA _
      (inverse_heat_differentiable t) (hEig i), (inverse_heat_values ht (hρ i)).1]
  have he : ⟪continuousStokesFlow b J t f, b i⟫ = ⟪f, continuousStokesFlow b J t (b i)⟫ :=
    heat_symmetric J b ht f (b i)
  rw [he, hact, real_inner_smul_right]

private theorem heat_contractive (J : V →L[ℝ] H) (b : HilbertBasis ι ℝ H)
    {t : ℝ} (ht : 0 < t) (z : H) : ‖continuousStokesFlow b J t z‖ ≤ ‖z‖ := by
  rw [continuousStokesFlow, if_pos ht]
  refine (ContinuousLinearMap.le_opNorm _ z).trans ?_
  simpa only [one_mul] using (mul_le_mul_of_nonneg_right
    (real_inverse_heat_contractive b (continuousInverse J) J.isPositive_self_comp_adjoint ht)
    (norm_nonneg z))

private theorem heat_inverse_commute (J : V →L[ℝ] H) (b : HilbertBasis ι ℝ H)
    (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i)
    (hEig : ∀ i, continuousInverse J (b i) = ρ i • b i)
    {t : ℝ} (ht : 0 < t) (z : H) :
    continuousInverse J (continuousStokesFlow b J t z) =
      continuousStokesFlow b J t (continuousInverse J z) := by
  apply b.repr.injective
  apply lp.ext
  funext i
  change b.repr (continuousInverse J (continuousStokesFlow b J t z)) i =
    b.repr (continuousStokesFlow b J t (continuousInverse J z)) i
  have htest (x : H) : ⟪continuousInverse J x, b i⟫ = ρ i * ⟪x, b i⟫ := by
    have hK : (continuousInverse J).IsPositive := J.isPositive_self_comp_adjoint
    have he : ⟪continuousInverse J x, b i⟫ = ⟪x, continuousInverse J (b i)⟫ :=
      hK.isSelfAdjoint.isSymmetric x (b i)
    rw [he, hEig, real_inner_smul_right]
  have he : ⟪continuousInverse J (continuousStokesFlow b J t z), b i⟫ =
      ⟪continuousStokesFlow b J t (continuousInverse J z), b i⟫ := by
    rw [htest, heat_eigen_pairing J b ρ hρ hEig ht z i,
      heat_eigen_pairing J b ρ hρ hEig ht (continuousInverse J z) i, htest]
    ring
  simpa only [HilbertBasis.repr_apply_apply, real_inner_comm (b i)] using he

private theorem exponential_second_remainder :
    Tendsto (fun x : ℝ => (Real.exp x - (1 + x + x ^ 2 / 2)) / x ^ 2)
      (𝓝 0) (𝓝 0) := by
  have h := Real.exp_sub_sum_range_succ_isLittleO_pow 2
  have hsum (x : ℝ) : ∑ i ∈ Finset.range (2 + 1), x ^ i / (i.factorial : ℝ) =
      1 + x + x ^ 2 / 2 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  simp only [hsum] at h
  exact (Asymptotics.isLittleO_iff_tendsto (by
    intro x hx
    have hzero : x = 0 := pow_eq_zero hx
    simp [hzero])).mp h

private noncomputable def frozenMultiplier (j : Variant) (τ ρ : ℝ) : ℝ :=
  ρ * (1 - Real.exp (-τ / ρ)) -
    τ * (match j with | .a => Real.exp (-τ / ρ) | .b => 1)

private def localSign : Variant → ℝ
  | .a => 1
  | .b => -1

private theorem frozen_multiplier_limit (j : Variant) {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun τ => ρ * (τ ^ 2)⁻¹ * frozenMultiplier j τ ρ)
      (𝓝[>] (0 : ℝ)) (𝓝 (localSign j / 2)) := by
  let r : ℝ → ℝ := fun τ =>
    let x := -τ / ρ
    (Real.exp x - (1 + x + x ^ 2 / 2)) / x ^ 2
  have hr : Tendsto r (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply exponential_second_remainder.comp
    have hc := (continuous_id.neg.div_const ρ).tendsto (0 : ℝ)
    exact (by simpa using hc.mono_left (nhdsWithin_le_nhds :
      𝓝[>] (0 : ℝ) ≤ 𝓝 0))
  have hsmall : Tendsto (fun τ : ℝ => τ / ρ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using ((continuous_id.div_const ρ).tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have he (τ : ℝ) (hτ : 0 < τ) :
      Real.exp (-τ / ρ) = 1 - τ / ρ + (τ / ρ) ^ 2 * (1 / 2 + r τ) := by
    dsimp [r]
    field_simp [hτ.ne', hρ.ne']
    ring
  cases j
  · have hl := (tendsto_const_nhds (x := (1 : ℝ))).sub
      (((tendsto_const_nhds (x := (1 : ℝ))).add hsmall).mul
        ((tendsto_const_nhds (x := (1 / 2 : ℝ))).add hr))
    have hl' : Tendsto (fun τ => 1 - (1 + τ / ρ) * (1 / 2 + r τ)) (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2)) := by
      convert hl using 1
      norm_num
    change Tendsto _ _ (𝓝 (1 / 2))
    apply hl'.congr'
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi (0 : ℝ))] with τ hτ
    change 0 < τ at hτ
    rw [frozenMultiplier, he τ hτ]
    field_simp [hτ.ne', hρ.ne']
    ring
  · have hl' : Tendsto (fun τ => -(1 / 2 + r τ)) (𝓝[>] (0 : ℝ)) (𝓝 (-(1 / 2))) := by
      simpa using (tendsto_const_nhds.add hr : Tendsto (fun τ => 1 / 2 + r τ) _ (𝓝 (1 / 2 + 0))).neg
    rw [show localSign .b / 2 = -(1 / 2) by norm_num [localSign] ]
    apply hl'.congr'
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi (0 : ℝ))] with τ hτ
    change 0 < τ at hτ
    rw [frozenMultiplier, he τ hτ]
    field_simp [hτ.ne', hρ.ne']
    ring

private noncomputable def frozenDefect (J : V →L[ℝ] H) (b : HilbertBasis ι ℝ H)
    (j : Variant) (τ : ℝ) (f : H) : H :=
  (continuousInverse J - continuousStokesFlow b J τ * continuousInverse J) f -
    τ • (match j with | .a => continuousStokesFlow b J τ f | .b => f)

private theorem frozenDefect_pairing (J : V →L[ℝ] H) (b : HilbertBasis ι ℝ H)
    (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i)
    (hEig : ∀ i, continuousInverse J (b i) = ρ i • b i)
    (j : Variant) {τ : ℝ} (hτ : 0 < τ) (f : H) (i : ι) :
    ⟪frozenDefect J b j τ f, b i⟫ = frozenMultiplier j τ (ρ i) * ⟪f, b i⟫ := by
  have hK (x : H) : ⟪continuousInverse J x, b i⟫ = ρ i * ⟪x, b i⟫ := by
    have hp : (continuousInverse J).IsPositive := J.isPositive_self_comp_adjoint
    have he : ⟪continuousInverse J x, b i⟫ = ⟪x, continuousInverse J (b i)⟫ :=
      hp.isSelfAdjoint.isSymmetric x (b i)
    rw [he, hEig, real_inner_smul_right]
  have he := heat_eigen_pairing J b ρ hρ hEig hτ
  cases j <;> simp only [frozenDefect, frozenMultiplier, inner_sub_left, real_inner_smul_left,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply, he, hK] <;> ring

private theorem frozenDefect_dual_tendsto (J : V →L[ℝ] H) (b : HilbertBasis ι ℝ H)
    (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i)
    (hEig : ∀ i, continuousInverse J (b i) = ρ i • b i)
    (j : Variant) (f : H) (hf : f ∉ LinearMap.range J.toLinearMap) :
    Tendsto (fun τ => ‖J.adjoint ((τ ^ 2)⁻¹ • frozenDefect J b j τ f)‖)
      (𝓝[>] (0 : ℝ)) atTop := by
  refine dual_norm_tendsto_of_mode_limits J b ρ hEig _ (g := (localSign j / 2) • f) ?_ ?_
  · rintro ⟨v, hv⟩
    apply hf
    have hz : localSign j / 2 ≠ 0 := by cases j <;> norm_num [localSign]
    refine ⟨(localSign j / 2)⁻¹ • v, ?_⟩
    change J ((localSign j / 2)⁻¹ • v) = f
    rw [map_smul, show J v = (localSign j / 2) • f from hv, smul_smul, inv_mul_cancel₀ hz, one_smul]
  · intro i
    rw [real_inner_smul_left]
    refine ((frozen_multiplier_limit j (hρ i)).mul_const ⟪f, b i⟫).congr' ?_
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi (0 : ℝ))] with τ hτ
    rw [real_inner_smul_left, frozenDefect_pairing J b ρ hρ hEig j hτ]
    ring

end Spectrum

section Step

variable {V H ι : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem heat_dual_contractive (J : V →L[ℝ] H) (b : HilbertBasis ι ℝ H)
    (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i)
    (hEig : ∀ i, continuousInverse J (b i) = ρ i • b i)
    {t : ℝ} (ht : 0 < t) (z : H) :
    ‖J.adjoint (continuousStokesFlow b J t z)‖ ≤ ‖J.adjoint z‖ := by
  have hp : (continuousInverse J).IsPositive := J.isPositive_self_comp_adjoint
  have hs (x : H) : HasSum (fun i => ρ i * ⟪x, b i⟫ ^ 2) (‖J.adjoint x‖ ^ 2) := by
    have h := b.hasSum_inner_mul_inner (continuousInverse J x) x
    have he : ⟪continuousInverse J x, x⟫ = ‖J.adjoint x‖ ^ 2 := by
      change ⟪J (J.adjoint x), x⟫ = _
      rw [← J.adjoint_inner_right, real_inner_self_eq_norm_sq]
    rw [he] at h
    convert h using 1
    funext i
    have he : ⟪continuousInverse J x, b i⟫ = ⟪x, continuousInverse J (b i)⟫ :=
      hp.isSelfAdjoint.isSymmetric x (b i)
    rw [he, hEig, real_inner_smul_right, real_inner_comm (b i) x]
    ring
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← (hs z).tsum_eq, ← (hs (continuousStokesFlow b J t z)).tsum_eq]
  apply (hs _).summable.tsum_le_tsum _ (hs z).summable
  intro i
  rw [heat_eigen_pairing J b ρ hρ hEig ht, mul_pow]
  have hr : Real.exp (-t / ρ i) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (hρ i).le)
  have he := pow_le_pow_left₀ (Real.exp_pos (-t / ρ i)).le hr 2
  exact mul_le_mul_of_nonneg_left
    (by simpa using mul_le_mul_of_nonneg_right he (sq_nonneg ⟪z, b i⟫)) (hρ i).le

private noncomputable def frozenForce (E : H →L[ℝ] H) (j : Variant) (f : H) : H :=
  match j with | .a => E f | .b => f

/-- The first step uses the filtered initial load in LRIa and the
actual load of the Stokes stage in LRIb. -/
noncomputable def firstLocalForce (E : H →L[ℝ] H) (j : Variant) (f₀ fstage : H) : H :=
  match j with | .a => E f₀ | .b => fstage

omit [CompleteSpace H] in
private theorem scalar_coefficient_error (w g : H) {τ T F P : ℝ}
    (hτ : 0 < τ) (hT : 0 < T) (ht : τ ≤ T) (hF : ‖g‖ ≤ F)
    (hP : |⟪g, w⟫| ≤ P * τ) :
    let s := Real.exp (-(τ / T))
    let S := scalar w g (τ / T) (τ / s) 1
    |S / s - 1| ≤ Real.exp 1 * (T⁻¹ ^ 2 + Real.exp 1 * P + Real.exp 1 ^ 2 * F ^ 2) * τ ^ 2 := by
  let δ := τ / T
  let s := Real.exp (-δ)
  let α := τ / s
  let d := denominator g δ α
  let A := Real.exp 1
  have hδ : 0 ≤ δ := div_nonneg hτ.le hT.le
  have hδ₁ : δ ≤ 1 := (div_le_one₀ hT).mpr ht
  have hs : 0 < s := Real.exp_pos _
  have hs₁ : s ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hδ)
  have hinv : s⁻¹ ≤ A := by
    dsimp [s, A]
    rw [← Real.exp_neg, neg_neg]
    exact Real.exp_le_exp.mpr hδ₁
  have hα : 0 ≤ α := div_nonneg hτ.le hs.le
  have hαA : α ≤ A * τ := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hinv hτ.le
  have hd : 1 ≤ d := one_le_denominator g hδ
  have hdp : 0 < d := zero_lt_one.trans_le hd
  have hdef : |1 - (1 + δ) * s| ≤ δ ^ 2 := by
    have h := exact_scalar_backward_defect hδ 0
    simp [sExact] at h
    convert h using 1
    rw [← abs_neg]
    congr 1
    dsimp [s]
    ring
  have hcross : |α * ⟪g, w⟫| ≤ (A * P) * τ ^ 2 := by
    rw [abs_mul, abs_of_nonneg hα]
    exact (mul_le_mul hαA hP (abs_nonneg _) (by dsimp [A]; positivity)).trans_eq (by ring)
  have hquad : s * (α ^ 2 * ‖g‖ ^ 2) ≤ (A ^ 2 * F ^ 2) * τ ^ 2 := by
    calc
      _ ≤ 1 * (α ^ 2 * ‖g‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hs₁ (by positivity)
      _ ≤ 1 * ((A * τ) ^ 2 * F ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ zero_le_one
        exact mul_le_mul (pow_le_pow_left₀ hα hαA 2) (pow_le_pow_left₀ (norm_nonneg _) hF 2)
          (sq_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  have hnum := (abs_add_le (1 - (1 + δ) * s) (α * ⟪g, w⟫)).trans (add_le_add hdef hcross)
  change |scalar w g δ α 1 / s - 1| ≤ _
  have eq : scalar w g δ α 1 / s - 1 =
      ((1 - (1 + δ) * s + α * ⟪g, w⟫) - s * (α ^ 2 * ‖g‖ ^ 2)) / (s * d) := by
    change ((1 + α * ⟪g, w⟫) / d) / s - 1 = _
    field_simp [hs.ne', hdp.ne']
    dsimp [d, denominator]
    ring
  rw [eq, abs_div, abs_of_pos (mul_pos hs hdp)]
  have hquot : (s * d)⁻¹ ≤ A := by
    rw [mul_inv_rev]
    exact (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hd) (inv_nonneg.mpr hs.le)).trans
      (by simpa using hinv)
  rw [div_eq_mul_inv]
  have hqa : |s * (α ^ 2 * ‖g‖ ^ 2)| ≤ (A ^ 2 * F ^ 2) * τ ^ 2 := by
    rw [abs_of_nonneg (mul_nonneg hs.le (by positivity))]
    exact hquad
  have hn := (abs_sub_le (1 - (1 + δ) * s + α * ⟪g, w⟫) 0
    (s * (α ^ 2 * ‖g‖ ^ 2))).trans (add_le_add
      (by simpa only [sub_zero] using hnum)
      (by simpa only [zero_sub, abs_neg] using hqa))
  refine (mul_le_mul hn hquot (inv_nonneg.mpr (mul_nonneg hs.le hdp.le))
    ((abs_nonneg _).trans hn)).trans_eq ?_
  dsimp [δ, A]
  ring

set_option maxHeartbeats 1000000 in
/-- The normalized local velocity error of either actual SAV step diverges
in the Dirichlet energy-dual norm when its initial projected convection
lies outside the energy space. The analytic bounds on the continuous force
and on the LRIb stage force are the stated regularity inputs. The mild
formula, rectangle-rule obstruction and nonlinear scalar correction are
derived for the same Stokes semigroup and coupled step. -/
theorem lri_first_step_dual_obstruction (J : V →L[ℝ] H) (b : HilbertBasis ι ℝ H)
    (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i)
    (hEig : ∀ i, continuousInverse J (b i) = ρ i • b i)
    {T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C)
    (u Au f fstage : ℝ → H)
    (hdom : ∀ t ∈ Icc 0 T, continuousInverse J (Au t) = u t)
    (hODE : ∀ t ∈ Icc 0 T, HasDerivWithinAt u (-Au t - f t) (Icc 0 T) t)
    (hf : IntervalIntegrable f volume 0 T)
    (hf₀ : f 0 ∉ LinearMap.range J.toLinearMap)
    (hskew₀ : ⟪f 0, u 0⟫ = 0)
    (hfreg : ∀ t ∈ Icc 0 T, ‖J.adjoint (f t - f 0)‖ ≤ C * t)
    (hstage : ∀ t ∈ Ioo 0 T, ‖fstage t‖ ≤ C ∧
      ‖J.adjoint (fstage t - f 0)‖ ≤ C * t ∧
      ⟪fstage t, continuousStokesFlow b J t (u 0)⟫ = 0)
    (j : Variant) (v : ℝ → H) (S : ℝ → ℝ)
    (hstep : ∀ t ∈ Ioo 0 T,
      let E := continuousStokesFlow b J t
      IsStep (E (u 0)) (firstLocalForce E j (f 0) (fstage t)) (t / T)
        (t / Real.exp (-(t / T))) 1 (v t) (S t)) :
    Tendsto (fun t => (t ^ 2)⁻¹ * ‖J.adjoint (v t - u t)‖) (𝓝[>] (0 : ℝ)) atTop := by
  let K := continuousInverse J
  let E := continuousStokesFlow b J
  have hK : K.IsPositive := J.isPositive_self_comp_adjoint
  have hE (t : ℝ) (ht : 0 < t) : E t = realOperatorCfc b (inverseHeat t) K := by
    simp [E, K, continuousStokesFlow, ht]
  have hE₀ : E 0 = 1 := by simp [E, continuousStokesFlow]
  have hE₀K : E 0 * K = K := by rw [hE₀, one_mul]
  have hctr (t : ℝ) (ht : 0 < t) (z : H) : ‖E t z‖ ≤ ‖z‖ :=
    heat_contractive J b ht z
  have hlin (t : ℝ) (ht : 0 < t) : ‖E t (u 0) - u 0‖ ≤ t * ‖Au 0‖ := by
    rw [← hdom 0 ⟨le_rfl, hT.le⟩, norm_sub_rev]
    change ‖(K - E t * K) (Au 0)‖ ≤ _
    exact ((K - E t * K).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (real_inverse_heat_primitive_norm b K hK E hE hE₀K ht.le)
        (norm_nonneg _))
  let F := C + ‖f 0‖
  let P := 2 * ‖Au 0‖ * ‖f 0‖
  let Cs := Real.exp 1 * (T⁻¹ ^ 2 + Real.exp 1 * P + Real.exp 1 ^ 2 * F ^ 2)
  let Cr := (C + C) + Cs * (‖J.adjoint‖ * F)
  have hF₀ : 0 ≤ F := by dsimp [F]; positivity
  have hCs : 0 ≤ Cs := by dsimp [Cs, P]; positivity
  have hbound (t : ℝ) (ht : t ∈ Ioo 0 T) (ht₁ : t ≤ 1) :
      ‖J.adjoint ((v t - u t) - frozenDefect J b j t (f 0))‖ ≤ Cr * t ^ 2 := by
    let g := firstLocalForce (E t) j (f 0) (fstage t)
    let w := E t (u 0)
    let s := Real.exp (-(t / T))
    let R := ∫ r in (0 : ℝ)..t, E (t - r) (f r - f 0)
    let q := frozenForce (E t) j (f 0)
    have hs : 0 < s := Real.exp_pos _
    have hg : ‖g‖ ≤ F := by
      cases j
      · exact (hctr _ ht.1 _).trans (le_add_of_nonneg_left hC)
      · exact (hstage t ht).1.trans (le_add_of_nonneg_right (norm_nonneg _))
    have hgdiff : ‖J.adjoint (g - q)‖ ≤ C * t := by
      cases j
      · simpa [g, q, firstLocalForce, frozenForce] using mul_nonneg hC ht.1.le
      · exact (hstage t ht).2.1
    have hpair : |⟪g, w⟫| ≤ P * t := by
      cases j
      · change |⟪E t (f 0), E t (u 0)⟫| ≤ _
        have hsym : ⟪E t (f 0), E t (u 0)⟫ = ⟪f 0, E t (E t (u 0))⟫ :=
          heat_symmetric J b ht.1 (f 0) (E t (u 0))
        rw [hsym]
        have hpEq : ⟪f 0, E t (E t (u 0))⟫ = ⟪f 0, E t (E t (u 0)) - u 0⟫ := by
          rw [inner_sub_right, hskew₀, sub_zero]
        rw [hpEq]
        have hd : ‖E t (E t (u 0)) - u 0‖ ≤ 2 * (t * ‖Au 0‖) := by
          have hh := norm_sub_le_norm_sub_add_norm_sub (E t (E t (u 0))) (E t (u 0)) (u 0)
          rw [← map_sub] at hh
          exact hh.trans ((add_le_add ((hctr _ ht.1 _).trans (hlin _ ht.1))
            (hlin _ ht.1)).trans_eq (by ring))
        exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left hd (norm_nonneg _)).trans_eq
          (by dsimp [P]; ring))
      · change |⟪fstage t, E t (u 0)⟫| ≤ _
        rw [(hstage t ht).2.2, abs_zero]
        dsimp [P]
        exact mul_nonneg (by positivity) ht.1.le
    have ha := hstep t ht
    change IsStep w g (t / T) (t / s) 1 (v t) (S t) at ha
    have hsolve := (step_iff_elimination _ _ _ (div_nonneg ht.1.le hT.le)).mp ha
    have hscalar : |S t / s - 1| ≤ Cs * t ^ 2 := by
      rw [hsolve.2]
      exact scalar_coefficient_error w g ht.1 hT ht.2.le hg hpair
    have hJg : ‖J.adjoint g‖ ≤ ‖J.adjoint‖ * F :=
      (J.adjoint.le_opNorm g).trans (mul_le_mul_of_nonneg_left hg (norm_nonneg _))
    have hft : IntervalIntegrable f volume 0 t := by
      apply hf.mono_set
      rw [uIcc_of_le ht.1.le, uIcc_of_le hT.le]
      exact Icc_subset_Icc_right ht.2.le
    have hct : IntervalIntegrable (fun _ : ℝ => f 0) volume 0 t := intervalIntegrable_const
    have hconv := real_inverse_heat_convolution_integrable b K hK E hE f ht.1.le hft
    have hconst := real_inverse_heat_convolution_integrable b K hK E hE (fun _ => f 0) ht.1.le hct
    have hrem := real_inverse_heat_convolution_integrable b K hK E hE (fun r => f r - f 0)
      ht.1.le (hft.sub hct)
    have hRi : ‖J.adjoint R‖ ≤ C * t ^ 2 := by
      dsimp [R]
      rw [← J.adjoint.intervalIntegral_comp_comm hrem]
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := 0) (b := t) (C := C * t) (f := fun r => J.adjoint (E (t-r) (f r - f 0))) fun r hr => by
          rw [uIoc_of_le ht.1.le] at hr
          have hh := hfreg r ⟨hr.1.le, hr.2.trans ht.2.le⟩
          rcases hr.2.eq_or_lt with hEq | hlt
          · subst r
            simpa [hE₀] using hh
          · exact (heat_dual_contractive J b ρ hρ hEig (sub_pos.mpr hlt) _).trans
              (hh.trans (mul_le_mul_of_nonneg_left hr.2 hC))
      simpa only [Function.comp_apply, sub_zero, abs_of_nonneg ht.1.le, pow_two, mul_assoc] using h
    have hprimitive : (∫ r in (0 : ℝ)..t, E (t-r) (f 0)) = (K - E t * K) (f 0) := by
      have hi := real_inverse_heat_integral b K hK E hE hE₀K ht.1.le
      rw [intervalIntegral.integral_comp_sub_left (f := fun r => E r (f 0)), sub_self, sub_zero]
      exact (((ContinuousLinearMap.apply ℝ H) (f 0)).intervalIntegral_comp_comm hi.1).trans
        (congrArg (fun A : H →L[ℝ] H => A (f 0)) hi.2)
    have hsplit : (∫ r in (0 : ℝ)..t, E (t-r) (f r)) = (K - E t * K) (f 0) + R := by
      have he : R = (∫ r in (0 : ℝ)..t, E (t-r) (f r)) - (K - E t * K) (f 0) := by
        simp only [R, map_sub, intervalIntegral.integral_sub hconv hconst, hprimitive]
      rw [he]
      abel
    have hu := real_inverse_heat_mild b K hK E hE hE₀ u Au f hdom hODE hf t ⟨ht.1.le, ht.2.le⟩
    have herr : (v t - u t) - frozenDefect J b j t (f 0) =
      R - t • (g - q) - (t * (S t / s - 1)) • g := by
      rw [hu, hsplit, ha.1, velocity]
      have hq : frozenDefect J b j t (f 0) = (K - E t * K) (f 0) - t • q := by
        cases j <;> rfl
      rw [hq, smul_sub, show t / s * S t = t + t * (S t / s - 1) by
        field_simp [hs.ne']; ring, add_smul]
      change w - _ - (w - _) - _ = _
      abel
    rw [herr, map_sub, map_sub, map_smul, map_smul]
    have hscalarprod :
        ‖(t * (S t / s - 1)) • J.adjoint g‖ ≤ (Cs * (‖J.adjoint‖ * F)) * t ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg ht.1.le]
      calc
        _ ≤ (1 * (Cs * t ^ 2)) * (‖J.adjoint‖ * F) := by
          exact mul_le_mul (mul_le_mul ht₁ hscalar (abs_nonneg _) zero_le_one) hJg
            (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have hgscale : ‖t • J.adjoint (g - q)‖ ≤ C * t ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1.le]
      exact (mul_le_mul_of_nonneg_left hgdiff ht.1.le).trans_eq (by ring)
    exact ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hRi hgscale))
      hscalarprod)).trans_eq (by dsimp [Cr]; ring)
  have hd := frozenDefect_dual_tendsto J b ρ hρ hEig j (f 0) hf₀
  rw [tendsto_atTop] at hd ⊢
  intro M
  filter_upwards [hd (M + Cr), self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi (0 : ℝ)),
    (eventually_lt_nhds hT).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds] with
    t ht₀ hp ht h1
  change 0 < t at hp
  have h := hbound t ⟨hp, ht⟩ h1.le
  have hdrev : ‖J.adjoint (frozenDefect J b j t (f 0))‖ ≤ ‖J.adjoint (v t - u t)‖ + Cr * t ^ 2 := by
    have he : J.adjoint (frozenDefect J b j t (f 0)) =
        J.adjoint (v t - u t) - J.adjoint ((v t - u t) - frozenDefect J b j t (f 0)) := by
      simp only [map_sub]
      abel
    exact he ▸ ((norm_sub_le _ _).trans (add_le_add_left h _))
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg t))] at ht₀
  have hh := mul_le_mul_of_nonneg_left hdrev (inv_nonneg.mpr (sq_nonneg t))
  rw [mul_add, show (t ^ 2)⁻¹ * (Cr * t ^ 2) = Cr by field_simp [hp.ne'] ] at hh
  linarith only [hh, ht₀]

end Step

private theorem stokes_load_dual_difference {V H : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {J : V →L[ℝ] H} {C : ℝ} (hC : 0 ≤ C) (B : StokesConvection J C) (a b : H) :
    ‖J.adjoint (B.load a a - B.load b b)‖ ≤
      C * (B.supNorm (J.adjoint a) + B.supNorm (J.adjoint b)) *
        ‖continuousInverse J a - continuousInverse J b‖ := by
  let p := J.adjoint (B.load a a - B.load b b)
  let d := J.adjoint a - J.adjoint b
  let f := B.form
  let L := ‖continuousInverse J a - continuousInverse J b‖
  let M := C * (B.supNorm (J.adjoint a) + B.supNorm (J.adjoint b)) * L
  have hM : 0 ≤ M := by dsimp [M, L]; positivity
  have hm (z : V) : ⟪p, z⟫ = -(f d z (J.adjoint a)) - f (J.adjoint b) z d := by
    dsimp [p]
    rw [J.adjoint_inner_left, inner_sub_left, B.load_test, B.load_test]
    dsimp only [d, f]
    simp only [map_sub, LinearMap.sub_apply]
    rw [B.skew (J.adjoint a) z (J.adjoint a), B.skew (J.adjoint b) z (J.adjoint b)]
    abel
  have hd : ‖J d‖ = L := by simp [d, L, map_sub, continuousInverse]
  have hpair (z : V) : |⟪p, z⟫| ≤ M * ‖z‖ := by
    rw [hm, sub_eq_add_neg, ← neg_add, abs_neg]
    have h₁ := B.holder_last d z a
    have h₂ := B.holder_first b z d
    change |f d z (J.adjoint a)| ≤ _ at h₁
    change |f (J.adjoint b) z d| ≤ _ at h₂
    rw [hd] at h₁ h₂
    exact ((abs_add_le _ _).trans (add_le_add h₁ h₂)).trans_eq (by dsimp [M]; ring)
  have hp := hpair p
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg ‖p‖)] at hp
  change ‖p‖ ≤ M
  rcases (norm_nonneg p).eq_or_lt with hz | hpos
  · rw [← hz]
    exact hM
  · exact le_of_mul_le_mul_right (by simpa [pow_two] using hp) hpos

namespace AppendixA

open Boundary

variable {V ι : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

set_option maxHeartbeats 3500000 in
/-- The local obstruction for the actual square-domain polynomial datum,
its projected advective load, and both original SAV scalar solves.
The reference and convection realization give the graph-norm and
energy-dual estimates used in the local error argument. -/
theorem square_lri_local_dual_obstruction
    {J : V →L[ℝ] solenoidalSpace} {ν T C M₀ : ℝ}
    (A : SquareEnergyRealization J ν) (hT : 0 < T) (hC : 0 ≤ C) (hM₀ : 0 ≤ M₀)
    (b : HilbertBasis ι ℝ solenoidalSpace) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i)
    (hEig : ∀ i, continuousInverse J (b i) = ρ i • b i)
    (B : StokesConvection J C)
    (ref : DirichletExactSpaceData b J (initialSquareStokesLoad ν) T C M₀)
    (hload : ∀ t ∈ Icc 0 T, ref.force t = B.load (ref.stokes t) (ref.stokes t))
    (hpoly : (ref.force 0 : SquareVelocityL2) = lerayProjection initialPolynomialRawLoad)
    (j : Variant) :
    let u₀ := J A.initial
    let E := continuousStokesFlow b J
    let stage := fun t => E t (initialSquareStokesLoad ν)
    let v := fun t =>
      let w := E t u₀
      let g := firstLocalForce (E t) j (ref.force 0) (B.load (stage t) (stage t))
      let α := t / Real.exp (-(t / T))
      velocity w g α (scalar w g (t / T) α 1)
    Tendsto (fun t => (t ^ 2)⁻¹ * ‖J.adjoint (v t - J (ref.velocity t))‖)
      (𝓝[>] (0 : ℝ)) atTop := by
  dsimp only
  let K := continuousInverse J
  let E := continuousStokesFlow b J
  let u := fun t => J (ref.velocity t)
  let a₀ := initialSquareStokesLoad ν
  let stage := fun t => E t a₀
  let fstage := fun t => B.load (stage t) (stage t)
  have hzero : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hu₀ : ref.velocity 0 = A.initial := ref.initial.trans A.initial_stokes_adjoint
  have hdom (t : ℝ) (ht : t ∈ Icc 0 T) : K (ref.stokes t) = u t :=
    congrArg J (ref.reconstruction t ht).symm
  have hKa₀ : K a₀ = u 0 := congrArg J ref.initial.symm
  have ha₀ : ref.stokes 0 = a₀ := by
    apply b.repr.injective
    ext i
    have hmode (z : solenoidalSpace) : ⟪K z, b i⟫ = ρ i * ⟪z, b i⟫ := by
      have hp : K.IsPositive := J.isPositive_self_comp_adjoint
      have he : ⟪K z, b i⟫ = ⟪z, K (b i)⟫ := hp.isSelfAdjoint.isSymmetric z (b i)
      rw [he, show K (b i) = ρ i • b i from hEig i, real_inner_smul_right]
    have h := congrArg (fun z : solenoidalSpace => ⟪z, b i⟫) ((hdom 0 hzero).trans hKa₀.symm)
    change ⟪K (ref.stokes 0), b i⟫ = ⟪K a₀, b i⟫ at h
    rw [hmode, hmode] at h
    simpa only [HilbertBasis.repr_apply_apply, real_inner_comm (b i)] using
      (mul_left_cancel₀ (hρ i).ne' h)
  have hK : K.IsPositive := J.isPositive_self_comp_adjoint
  have hE (t : ℝ) (ht : 0 < t) : E t = realOperatorCfc b (inverseHeat t) K := by
    simp [E, K, continuousStokesFlow, ht]
  have hE₀ : E 0 * K = K := by simp [E, continuousStokesFlow]
  have hstage_mass (t : ℝ) (ht : 0 < t) : K (stage t) = E t (u 0) := by
    rw [← hKa₀]
    exact heat_inverse_commute J b ρ hρ hEig ht a₀
  obtain ⟨M, hM, hReference⟩ := StrongGalerkinLimit.reference_bounds_uniform hT.le hM₀
  obtain ⟨hreg, df, hdf, -, -⟩ := hReference ref.limits (f := ref.force) (by
    intro t _
    abel)
  have hFc : ContinuousOn ref.force (Icc 0 T) :=
    continuousOn_of_time_primitive hT.le (hdf 0 T le_rfl hT.le le_rfl).1
      (fun t ht => (hdf 0 t le_rfl ht.1 ht.2).2)
  have hfint : IntervalIntegrable ref.force volume 0 T := hFc.intervalIntegrable_of_Icc hT.le
  have hf₀ : ref.force 0 ∉ LinearMap.range J.toLinearMap := by
    rintro ⟨z, hz⟩
    let I := solenoidalSpace.subtypeL.comp J
    exact initialPolynomialLeray_nonmembership (LinearMap.range I.toLinearMap)
      (by
        rintro _ ⟨w, rfl⟩
        exact (SquareEnergyRealization.noSlip J ν A w).weak_zero_trace)
      ⟨z, by change (J z : SquareVelocityL2) = _; rw [show J z = ref.force 0 from hz, hpoly]⟩
  have hskew₀ : ⟪ref.force 0, u 0⟫ = 0 := by
    have h := ref.force_test 0 hzero (ref.velocity 0)
    have hs := ref.form_skew (ref.velocity 0) (ref.velocity 0) (ref.velocity 0)
    change ⟪ref.force 0, J (ref.velocity 0)⟫ = 0
    linarith only [h, hs]
  have hsup (a : solenoidalSpace) (h₁ : ‖K a‖ ≤ M) (h₂ : ‖a‖ ≤ M) :
      B.supNorm (J.adjoint a) ≤ C * M := by
    refine (B.agmon a).trans (mul_le_mul_of_nonneg_left (?_ : Real.sqrt (‖K a‖ * ‖a‖) ≤ M) hC)
    exact (Real.sqrt_le_sqrt ((mul_le_mul h₁ h₂ (norm_nonneg _) hM).trans_eq (by ring))).trans_eq
      (Real.sqrt_sq hM)
  have huLip (t : ℝ) (ht : t ∈ Icc 0 T) : ‖u t - u 0‖ ≤ M * t := by
    have h := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le ref.evolution
      (fun r hr => (hreg r hr).2.1) hzero ht
    simpa only [u, sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1] using h
  have hAu₀ : ‖a₀‖ ≤ M := by rw [← ha₀]; exact (hreg 0 hzero).2.2.1
  have hStageNorm (t : ℝ) (ht : 0 < t) : ‖stage t‖ ≤ M :=
    (heat_contractive J b ht a₀).trans hAu₀
  have hstagesup (t : ℝ) (ht : 0 < t) : B.supNorm (J.adjoint (stage t)) ≤ C * M := by
    apply hsup _ _ (hStageNorm t ht)
    rw [hstage_mass t ht]
    exact (heat_contractive J b ht _).trans (hreg 0 hzero).1
  have hRefSup (t : ℝ) (ht : t ∈ Icc 0 T) : B.supNorm (J.adjoint (ref.stokes t)) ≤ C * M := by
    apply hsup _ _ (hreg t ht).2.2.1
    rw [hdom t ht]
    exact (hreg t ht).1
  let L := C * (C * M + C * M) * M
  let G := C * (C * M) * (‖J.adjoint‖ * M)
  let C₁ := L + G
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hexpand {a d : solenoidalSpace} {t : ℝ} (ht : 0 ≤ t)
      (ha : B.supNorm (J.adjoint a) ≤ C * M) (hd : B.supNorm (J.adjoint d) ≤ C * M)
      (hshift : ‖K a - K d‖ ≤ M * t) : ‖J.adjoint (B.load a a - B.load d d)‖ ≤ C₁ * t :=
    calc
      _ ≤ C * (B.supNorm (J.adjoint a) + B.supNorm (J.adjoint d)) * ‖K a - K d‖ :=
        stokes_load_dual_difference hC B a d
      _ ≤ (C * (C * M + C * M)) * (M * t) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add ha hd) hC)
          hshift (norm_nonneg _) (by positivity)
      _ = L * t := by dsimp [L]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hG) ht
  have hforceLip (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖J.adjoint (ref.force t - ref.force 0)‖ ≤ C₁ * t := by
    rw [hload t ht, hload 0 hzero]
    refine hexpand ht.1 (hRefSup t ht) (hRefSup 0 hzero) ?_
    rw [hdom t ht, hdom 0 hzero]
    exact huLip t ht
  have hstageLip (t : ℝ) (ht : t ∈ Ioo 0 T) :
      ‖fstage t‖ ≤ C₁ ∧ ‖J.adjoint (fstage t - ref.force 0)‖ ≤ C₁ * t ∧
        ⟪fstage t, E t (u 0)⟫ = 0 := by
    have hgraph := real_inverse_heat_primitive_norm b K hK E hE hE₀ ht.1.le
    have hshift : ‖E t (u 0) - u 0‖ ≤ M * t := by
      rw [← hKa₀, norm_sub_rev]
      change ‖(K - E t * K) a₀‖ ≤ _
      simpa only [mul_comm M t] using ((K - E t * K).le_opNorm a₀).trans
        (mul_le_mul hgraph hAu₀ (norm_nonneg _) ht.1.le)
    refine ⟨(B.load_sup _ _).trans ?_, ?_, ?_⟩
    · refine (mul_le_mul (mul_le_mul_of_nonneg_left (hstagesup t ht.1) hC)
        ((J.adjoint.le_opNorm _).trans (mul_le_mul_of_nonneg_left
          (hStageNorm t ht.1) (norm_nonneg _))) (norm_nonneg _) (by positivity)).trans ?_
      exact le_add_of_nonneg_left hL
    · rw [hload 0 hzero]
      refine hexpand ht.1.le (hstagesup t ht.1) (hRefSup 0 hzero) ?_
      change ‖K (stage t) - K (ref.stokes 0)‖ ≤ _
      rw [hstage_mass t ht.1, hdom 0 hzero]
      exact hshift
    · rw [← hstage_mass t ht.1]
      change ⟪B.load (stage t) (stage t), J (J.adjoint (stage t))⟫ = 0
      rw [B.load_test]
      have he := B.skew (J.adjoint (stage t)) (J.adjoint (stage t)) (J.adjoint (stage t))
      linarith only [he]
  let S := fun t => scalar (E t (u 0)) (firstLocalForce (E t) j (ref.force 0) (fstage t))
    (t / T) (t / Real.exp (-(t / T))) 1
  let v := fun t => velocity (E t (u 0)) (firstLocalForce (E t) j (ref.force 0) (fstage t))
    (t / Real.exp (-(t / T))) (S t)
  have h := lri_first_step_dual_obstruction J b ρ hρ hEig hT (add_nonneg hL hG)
    u ref.stokes ref.force fstage hdom ref.evolution hfint hf₀ hskew₀ hforceLip hstageLip j v S
    (fun t ht => (step_iff_elimination _ _ _ (div_nonneg ht.1.le hT.le)).mpr ⟨rfl, rfl⟩)
  simpa only [v, S, u, hu₀, fstage, stage, a₀, E] using h

end AppendixA
end LRISAV
