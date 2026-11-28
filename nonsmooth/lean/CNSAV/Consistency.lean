import CNSAV.Kernels
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

namespace CNSAV
open Set MeasureTheory intervalIntegral

theorem scalar_factor (γ a b : ℝ) :
    Real.exp (γ*((a+b)/2))*((Real.exp (-γ*a)+Real.exp (-γ*b))/2) =
      Real.cosh (γ*(b-a)/2) := by
  rw [Real.cosh_eq,mul_div_assoc',mul_add,← Real.exp_add,← Real.exp_add]
  rw [show γ*((a+b)/2)+ -γ*a=γ*(b-a)/2 by ring,
      show γ*((a+b)/2)+ -γ*b= -(γ*(b-a)/2) by ring]

theorem startup_scalar_factor (γ t : ℝ) : Real.exp (γ*t)*Real.exp (-γ*t) = 1 := by
  rw [← Real.exp_add,show γ*t+ -γ*t=0 by ring,Real.exp_zero]

/-- Integrate the semidiscrete equation without evaluating w'(0) in an
estimate. F is the sum of the viscous and convective loads. -/
theorem integrated_equation {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (w F : ℝ → V) (a b : ℝ)
    (ode : ∀ t ∈ Set.uIcc a b, HasDerivAt w (-F t) t)
    (integrable : IntervalIntegrable F volume a b) :
    w b-w a = -(∫ t in a..b, F t) := by
  rw [← intervalIntegral.integral_neg]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt ode integrable.neg).symm

/-- From node comparability x ≤ L t_old and k ≤ Kτ x^α to the
integrable majorant underlying the residual sum. x is in the trial interval.
On a fixed interval replacing t by min(1,t) changes constants only. -/
theorem graded_majorant {k Kτ x old L α : ℝ} (hk : 0 ≤ k) (hx : 0 < x)
    (ho : 0 < old) (hK : 0 ≤ Kτ)
    (grading : k ≤ Kτ*x^α) (comparable : x ≤ L*old) :
    (k/old)^4 ≤ (Kτ*L)^4 * x^(4*α-4) := by
  have h : k/old ≤ Kτ*x^α*(L/x) := by
    apply (div_le_iff₀ ho).mpr
    have hh := mul_le_mul_of_nonneg_left comparable (by positivity : 0 ≤ Kτ*x^α)
    have hh' : Kτ*x^α ≤ Kτ*x^α*(L/x)*old := by
      field_simp [hx.ne']
      nlinarith [mul_nonneg hK (sub_nonneg.mpr comparable)]
    exact grading.trans hh'
  calc
    (k/old)^4 ≤ (Kτ*x^α*(L/x))^4 := pow_le_pow_left₀ (div_nonneg hk ho.le) h _
    _ = _ := by
      rw [Real.rpow_sub hx,show 4*α = α*(4:ℕ) by push_cast; ring,
        Real.rpow_mul hx.le,Real.rpow_natCast,show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,
        Real.rpow_natCast]
      ring

/-- Convert local majorants into a single integral; unlike an assumed
residual budget, the interior interval weights telescope. -/
theorem sum_majorant (t : ℕ → ℝ) (lo hi : ℕ) (h : lo ≤ hi)
    (w : ℝ → ℝ) (r : ℕ → ℝ) (C : ℝ)
    (inc : ∀ i ∈ Finset.Ico lo hi, t i ≤ t (i+1))
    (int : ∀ i ∈ Finset.Ico lo hi, IntervalIntegrable w volume (t i) (t (i+1)))
    (major : ∀ i ∈ Finset.Ico lo hi, ∀ x ∈ Set.Icc (t i) (t (i+1)), r i ≤ C*w x) :
    ∑ i ∈ Finset.Ico lo hi, (t (i+1)-t i)*r i ≤ C*(∫ x in t lo..t hi, w x) := by
  rw [← intervalIntegral.sum_integral_adjacent_intervals_Ico (f := w) (a := t) h (fun i hi => int i (Finset.mem_Ico.mpr hi)),Finset.mul_sum]
  refine Finset.sum_le_sum (fun i hi' => ?_)
  have hh := intervalIntegral.integral_mono_on (μ := volume) (inc i hi')
    (intervalIntegral.intervalIntegrable_const (c := r i)) ((int i hi').const_mul C) (major i hi')
  simpa [intervalIntegral.integral_const,intervalIntegral.integral_const_mul,smul_eq_mul] using hh

/-- Sum the actual graded CN residual majorants across the whole
regular part of the partition. The integral on the right is over [0,T],
so its value is independent of the time grid and of the spatial mesh. -/
theorem graded_residual_budget (t ρ old : ℕ → ℝ) (lo hi : ℕ) (h : lo ≤ hi)
    {T α τ K L C : ℝ} (hα : 3/4 < α) (hτ : 0 ≤ τ) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (leftpos : 0 ≤ t lo) (right : t hi ≤ T) (mon : Monotone t)
    (oldpos : ∀ i ∈ Finset.Ico lo hi, 0 < old i)
    (pos : ∀ i ∈ Finset.Ico lo hi, 0 < t i)
    (grade : ∀ i ∈ Finset.Ico lo hi, t (i+1)-t i ≤ (K*τ)*(t i)^α)
    (comp : ∀ i ∈ Finset.Ico lo hi, t (i+1) ≤ L*old i)
    (local_bound : ∀ i ∈ Finset.Ico lo hi, (ρ i)^2 ≤ C*((t (i+1)-t i)/old i)^4) :
    ∑ i ∈ Finset.Ico lo hi,(t (i+1)-t i)*(ρ i)^2 ≤
      (C*(K*L)^4*(∫ x in (0:ℝ)..T,x^(4*α-4)))*τ^4 := by
  let W := fun x : ℝ => x^(4*α-4)
  have weight {a b : ℝ} : IntervalIntegrable W volume a b :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have maj (i) (hi' : i ∈ Finset.Ico lo hi) (x) (hx : x ∈ Icc (t i) (t (i+1))) :
      (ρ i)^2 ≤ (C*((K*τ)*L)^4)*W x := by
    have p := pos i hi'
    have xg := (grade i hi').trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow p.le hx.1 (by linarith : 0 ≤ α)) (mul_nonneg hK hτ))
    have hloc := graded_majorant (sub_nonneg.mpr (mon (Nat.le_succ i)))
      (p.trans_le hx.1) (oldpos i hi') (mul_nonneg hK hτ) xg (hx.2.trans (comp i hi'))
    exact (local_bound i hi').trans ((mul_le_mul_of_nonneg_left hloc hC).trans_eq (by dsimp [W]; ring))
  have sum := sum_majorant t lo hi h W (fun i => (ρ i)^2) _ (fun i _ => mon (Nat.le_succ i))
    (fun i _ => weight) maj
  have nonneg : 0 ≤ᵐ[volume.restrict (Ioc 0 T)] W := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
    exact Real.rpow_nonneg hx.1.le _
  have hw := intervalIntegral.integral_mono_interval leftpos (mon h) right nonneg weight
  calc
    _ ≤ _ := sum
    _ ≤ (C*((K*τ)*L)^4)*(∫ x in (0:ℝ)..T,W x) :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    _ = _ := by dsimp [W]; ring

/-- Convert node comparability into comparability with σ=min(1,t).
This is the only change needed beyond time one on a fixed interval. -/
theorem sigma_comparison {x old D T : ℝ} (hp : 0 ≤ old)
    (node : x ≤ D*old) (last : x ≤ T) :
    x ≤ max D T*min 1 old := by
  by_cases h : old ≤ 1
  · rw [min_eq_right h]
    exact node.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp)
  · rw [min_eq_left (le_of_not_ge h),mul_one]; exact last.trans (le_max_right _ _)

/-- The Gronwall weight is integrable on the same graded mesh, using
node comparability rather than a uniform bound on the early coefficients. -/
theorem gronwall_weight_budget (t old : ℕ → ℝ) (lo hi : ℕ) (h : lo ≤ hi)
    {T D C : ℝ} (hD : 0 < D) (leftpos : 0 ≤ t lo) (right : t hi ≤ T) (mon : Monotone t)
    (oldpos : ∀ i ∈ Finset.Ico lo hi, 0 < old i)
    (pos : ∀ i ∈ Finset.Ico lo hi, 0 < t i)
    (comp : ∀ i ∈ Finset.Ico lo hi, t (i+1) ≤ D*old i) :
    ∑ i ∈ Finset.Ico lo hi,(t (i+1)-t i)*(1+C^2/Real.sqrt (old i)) ≤
      (1+C^2*Real.sqrt D)*(∫ x in (0:ℝ)..T,1+x^(-(1/2:ℝ))) := by
  let w := fun x : ℝ => 1+x^(-(1/2:ℝ))
  have integ {a b : ℝ} : IntervalIntegrable w volume a b :=
    (intervalIntegral.intervalIntegrable_const (c := (1:ℝ))).add
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  have maj (i) (hi' : i ∈ Finset.Ico lo hi) (x) (hx : x ∈ Icc (t i) (t (i+1))) :
      1+C^2/Real.sqrt (old i) ≤ (1+C^2*Real.sqrt D)*w x := by
    have ho := oldpos i hi'
    have hxo := (pos i hi').trans_le hx.1
    have rt := Real.sqrt_le_sqrt (hx.2.trans (comp i hi'))
    rw [Real.sqrt_mul hD.le] at rt
    have ratio : 1/Real.sqrt (old i) ≤ Real.sqrt D/Real.sqrt x := by
      apply (div_le_div_iff₀ (Real.sqrt_pos.mpr ho) (Real.sqrt_pos.mpr hxo)).mpr
      simpa using rt
    dsimp [w]
    rw [Real.rpow_neg hxo.le,← Real.sqrt_eq_rpow]
    simp only [div_eq_mul_inv,one_mul] at ratio ⊢
    nlinarith [mul_le_mul_of_nonneg_left ratio (sq_nonneg C),Real.sqrt_nonneg D,
      inv_nonneg.mpr (Real.sqrt_nonneg x),mul_nonneg (sq_nonneg C) (Real.sqrt_nonneg D)]
  have sum := sum_majorant t lo hi h w _ _ (fun i _ => mon (Nat.le_succ i))
    (fun i _ => integ) maj
  have nonneg : 0 ≤ᵐ[volume.restrict (Ioc 0 T)] w := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
    exact add_nonneg zero_le_one (Real.rpow_nonneg hx.1.le _)
  have mono := intervalIntegral.integral_mono_interval leftpos (mon h) right nonneg integ
  exact sum.trans (mul_le_mul_of_nonneg_left mono (by positivity))

/-- The two startup steps contribute O(δ) to the squared joint error.
At n=2 the additional convection bound is independent of h. -/
theorem startup_errors {E₁ E₂ H₁ H₂ δ C D τ κ K : ℝ}
    (hδ : 0 ≤ δ) (hC : 0 ≤ C) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hH₁ : 0 ≤ H₁)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hκ : 4 ≤ κ)
    (grading : δ ≤ K*τ^κ) (step₁ : E₁+δ*H₁ ≤ C*δ)
    (step₂ : E₂-E₁+δ*H₂ ≤ D*δ) :
    E₁+E₂+δ*(H₁+H₂) ≤ (2*C+D)*K*τ^4 := by
  have hpow := Real.rpow_le_rpow_of_exponent_ge hτ hτ1 hκ
  rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hpow
  have hg := grading.trans (mul_le_mul_of_nonneg_left hpow hK)
  nlinarith [mul_nonneg hδ hH₁,mul_le_mul_of_nonneg_left hg
    (by positivity : 0 ≤ 2*C+D)]

/-- The velocity residual decomposition after interval integration, for
both startup and CN. Aq is the nodal/stage Stokes load, Aav its time mean.
Bmid is the exact midpoint convection. -/
theorem residual_decomposition {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (du Aq Aav BX Bmid Bav : V) (ν c : ℝ)
    (integrated : du+ν • Aav+Bav=0) :
    du+ν • Aq+c • BX = ν • (Aq-Aav)+(c-1) • BX+(BX-Bmid)+(Bmid-Bav) := by
  rw [smul_sub,sub_smul,one_smul]
  linear_combination (norm := abel) integrated

/-- Scalar analogue. skew(X,X,X)=0 removes the unwanted exact self-test. -/
theorem scalar_residual (ds γ ζ sav β bW bX : ℝ)
    (integrated : ds+γ*sav=0) (self_test : bX=0) :
    ds+γ*ζ-β*bW=γ*(ζ-sav)-β*(bW-bX) := by rw [self_test]; linarith

/-- If each residual component is resolved at the order k²σ⁻², its
contribution kρ² is controlled by the graded majorant. -/
theorem local_residual_load {k σ C rv rs : ℝ} (hk : 0 ≤ k)
    (hv : |rv| ≤ C*(k/σ)^2) (hs : |rs| ≤ C*(k/σ)^2) :
    k*(rv^2+rs^2) ≤ 2*C^2*k*(k/σ)^4 := by
  have h1 := pow_le_pow_left₀ (abs_nonneg rv) hv 2
  have h2 := pow_le_pow_left₀ (abs_nonneg rs) hs 2
  rw [sq_abs] at h1 h2
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add h1 h2) hk]

end CNSAV
