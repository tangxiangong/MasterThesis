import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith

/-! Bounds for the radial integrals in the truncated logarithmic profile. -/

namespace CNSAV.Rough
open Filter MeasureTheory Set intervalIntegral
open scoped Topology

private theorem integral_exp_shift (L a b : ℝ) :
    (∫ s in a..b, Real.exp (2 * (s - L))) =
      (Real.exp (2 * (b - L)) - Real.exp (2 * (a - L))) / 2 := by
  let f (s : ℝ) := Real.exp (2 * (s - L)) / 2
  have hd (s : ℝ) : HasDerivAt f (Real.exp (2 * (s - L))) s := by
    have hs := ((hasDerivAt_id' s).sub (hasDerivAt_const s L)).const_mul (2 : ℝ)
    simpa [f, div_eq_mul_inv] using (hs.exp.mul_const (2 : ℝ)⁻¹)
  have hc : Continuous (fun s : ℝ => Real.exp (2 * (s - L))) := by fun_prop
  rw [integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (hc.intervalIntegrable a b)]
  dsimp [f]
  ring

private theorem exp_decay_bound {L : ℝ} (hL : 4 ≤ L) :
    Real.exp (-L) / 2 ≤ 2 * L ^ (-4/3 : ℝ) := by
  have hp : 0 < L := by linarith
  have ht : L / 2 ≤ Real.exp (L / 2) :=
    (show L / 2 ≤ L / 2 + 1 by linarith).trans (Real.add_one_le_exp _)
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ L / 2) ht 2
  have he : L^2 / 4 ≤ Real.exp L := by
    rw [← show L/2 + L/2 = L by ring, Real.exp_add]
    nlinarith only [hsq]
  rw [Real.exp_neg]
  have hinv : (Real.exp L)⁻¹ ≤ (L^2 / 4)⁻¹ :=
    inv_anti₀ (by positivity) he
  have hpow : L ^ (-2 : ℝ) ≤ L ^ (-4/3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hp.le, Real.rpow_natCast] at hpow
  calc
    (Real.exp L)⁻¹ / 2 ≤ (L^2 / 4)⁻¹ / 2 := by linarith
    _ = 2 * (L^2)⁻¹ := by
      field_simp
      norm_num
    _ ≤ 2 * L ^ (-4/3 : ℝ) := by linarith

/-- The second-derivative integral is controlled uniformly by the cutoff
logarithmic radius to the power -4/3. The constants are independent of the
radius because its exponential weight measures distance from L. -/
theorem hessian_integral :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 4 ≤ L →
      (∫ s in (2 : ℝ)..(L+1), Real.exp (2*(s-L)) * s ^ (-4/3 : ℝ)) ≤ C * L ^ (-4/3 : ℝ) := by
  refine ⟨2 + (2 : ℝ) ^ (4/3 : ℝ) * (Real.exp 2 / 2), by positivity, ?_⟩
  intro L hL
  let q (s : ℝ) := Real.exp (2 * (s - L))
  let g (s : ℝ) := q s * s ^ (-4/3 : ℝ)
  have h₁ : (2 : ℝ) ≤ L / 2 := by linarith
  have h₂ : L / 2 ≤ L + 1 := by linarith
  have cq : Continuous q := by unfold q; fun_prop
  have hg {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : IntervalIntegrable g volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact cq.continuousOn.mul (continuousOn_id.rpow_const
      (fun s hs => Or.inl (ha.trans_le hs.1).ne'))
  have il : (∫ s in (2 : ℝ)..(L/2), g s) ≤ Real.exp (-L) / 2 := by
    calc
      _ ≤ ∫ s in (2 : ℝ)..(L/2), q s := by
        apply integral_mono_on h₁ (hg (by norm_num) h₁) (cq.intervalIntegrable _ _)
        intro s hs
        exact mul_le_of_le_one_right (Real.exp_nonneg _)
          (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hs.1]) (by norm_num))
      _ = (Real.exp (-L) - Real.exp (2 * (2 - L))) / 2 := by
        dsimp only [q]
        rw [integral_exp_shift, show 2 * (L/2 - L) = -L by ring]
      _ ≤ _ := by linarith [Real.exp_nonneg (2 * (2 - L))]
  have ir :
      (∫ s in (L/2)..(L+1), g s) ≤
        (2 : ℝ) ^ (4/3 : ℝ) * (Real.exp 2 / 2) * L ^ (-4/3 : ℝ) := by
    have hp : 0 ≤ (L / 2) ^ (-4/3 : ℝ) := Real.rpow_nonneg (by linarith) _
    calc
      _ ≤ ∫ s in (L/2)..(L+1), (L / 2) ^ (-4/3 : ℝ) * q s := by
        apply integral_mono_on h₂ (hg (by linarith) h₂)
          ((cq.intervalIntegrable _ _).const_mul _)
        intro s hs
        rw [mul_comm ((L / 2) ^ (-4/3 : ℝ))]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by linarith) hs.1 (by norm_num)) (Real.exp_nonneg _)
      _ ≤ (L / 2) ^ (-4/3 : ℝ) * (Real.exp 2 / 2) := by
        dsimp only [q]
        rw [intervalIntegral.integral_const_mul, integral_exp_shift,
          show 2 * (L+1-L) = 2 by ring]
        exact mul_le_mul_of_nonneg_left (by linarith [Real.exp_nonneg (2 * (L/2-L))]) hp
      _ = _ := by
        rw [Real.div_rpow (by linarith : 0 ≤ L) (by norm_num : (0 : ℝ) ≤ 2),
          show (-4/3 : ℝ) = -(4/3) by ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          div_inv_eq_mul]
        ring
  change (∫ s in (2 : ℝ)..(L+1), g s) ≤ _
  rw [← integral_add_adjacent_intervals (hg (by norm_num) h₁) (hg (by linarith) h₂)]
  exact (add_le_add (il.trans (exp_decay_bound hL)) ir).trans_eq (by ring)

/-- The same radial bound absorbs the smooth outer-ring contribution after
rescaling by the square of the cutoff radius. -/
theorem hessian_integral_full :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 4 ≤ L →
      Real.exp (-2*L) + (∫ s in (2 : ℝ)..(L+1), Real.exp (2*(s-L)) * s ^ (-4/3 : ℝ)) ≤
        C * L ^ (-4/3 : ℝ) := by
  obtain ⟨C, hC, hi⟩ := hessian_integral
  refine ⟨4 + C, by positivity, fun L hL => ?_⟩
  have he : Real.exp (-2*L) ≤ Real.exp (-L) := Real.exp_monotone (by linarith)
  have ho : Real.exp (-2*L) ≤ 4 * L ^ (-4/3 : ℝ) :=
    he.trans (by linarith [exp_decay_bound hL])
  exact (add_le_add ho (hi L hL)).trans_eq (by ring)

/-- The truncated convective energy grows at most as L to the power 1/3. -/
theorem convection_integral :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 4 ≤ L →
      (∫ s in (2 : ℝ)..(L+1), s ^ (-2/3 : ℝ)) ≤ C * L ^ (1/3 : ℝ) := by
  refine ⟨6, by norm_num, ?_⟩
  intro L hL
  rw [integral_rpow (Or.inl (by norm_num)), show (-2/3 : ℝ) + 1 = 1/3 by norm_num]
  have hp : (L+1) ^ (1/3 : ℝ) ≤ 2 * L ^ (1/3 : ℝ) := by
    calc
      _ ≤ (2 * L) ^ (1/3 : ℝ) :=
        Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
      _ = _ * L ^ (1/3 : ℝ) := Real.mul_rpow (by norm_num) (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) (Real.rpow_nonneg (by linarith) _)
  linarith only [hp, Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (1/3 : ℝ)]

private theorem center_exponential_bound {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-2*x) * (1+x)^2 ≤ 4 * Real.exp (-x) := by
  have h := Real.add_one_le_exp (x/2)
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 1+x)
    (show 1+x ≤ 2 * Real.exp (x/2) by linarith) 2
  calc
    _ ≤ Real.exp (-2*x) * (2 * Real.exp (x/2))^2 :=
      mul_le_mul_of_nonneg_left hsq (Real.exp_nonneg _)
    _ = 4 * Real.exp (-x) := by
      rw [show -x = -2*x + (x/2 + x/2) by ring, Real.exp_add, Real.exp_add]
      ring

/-- The exponentially weighted error majorant for the inner disk is integrable. -/
theorem center_integrable :
    IntegrableOn (fun x : ℝ => Real.exp (-2*x) * (1+x)^2) (Ioi 0) volume := by
  have hf : Continuous (fun x : ℝ => Real.exp (-2*x) * (1+x)^2) := by fun_prop
  apply ((integrableOn_exp_neg_Ioi 0).const_mul 4).mono' hf.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with x hx
  simpa only [Real.norm_of_nonneg (show 0 ≤ Real.exp (-2*x) * (1+x)^2 by positivity)] using
    center_exponential_bound hx.le

/-- Exact value of the weighted integral controlling the L² error on the
inner disk. The polynomial accounts for the variation of the profile from
its value at the cutoff radius. -/
theorem center_integral :
    (∫ x : ℝ in Ioi 0, Real.exp (-2*x) * (1+x)^2) = 5/4 := by
  let f (x : ℝ) := Real.exp (-2*x) * (1+x)^2
  let p (x : ℝ) := x^2/2 + 3*x/2 + 5/4
  let F (x : ℝ) := -(Real.exp (-2*x) * p x)
  have cf : Continuous f := by unfold f; fun_prop
  have hd (x : ℝ) : HasDerivAt F (f x) x := by
    have hx := hasDerivAt_id' x
    have hp := (((hx.pow 2).div_const 2).add ((hx.const_mul 3).div_const 2)).add
      (hasDerivAt_const x (5/4 : ℝ))
    convert (((hx.const_mul (-2 : ℝ)).exp).mul hp).neg using 1
    dsimp [f, p]
    ring
  have ht (b : ℝ) : (∫ x in (0 : ℝ)..b, f x) = F b + 5/4 := by
    rw [integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (cf.intervalIntegrable 0 b)]
    norm_num [F, p]
  have lim : Tendsto F atTop (𝓝 0) := by
    have e := Real.tendsto_exp_neg_atTop_nhds_zero.const_mul 8
    rw [mul_zero] at e
    have en := e.neg
    rw [neg_zero] at en
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' en tendsto_const_nhds
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      have bp : p x ≤ 2*(1+x)^2 := by unfold p; nlinarith only [hx, sq_nonneg x]
      have bs := mul_le_mul_of_nonneg_left bp (Real.exp_nonneg (-2*x))
      have bq := center_exponential_bound hx
      dsimp [F]
      linarith only [bs, bq]
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      unfold F p
      exact neg_nonpos.mpr (by positivity)
  have hlim := lim.add_const (5/4 : ℝ)
  rw [zero_add] at hlim
  exact tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 center_integrable tendsto_id)
    (hlim.congr fun b => (ht b).symm)

end CNSAV.Rough
