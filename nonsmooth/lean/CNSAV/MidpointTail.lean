import CNSAV.LocalizedBudget
import Mathlib.Data.Real.Sqrt

/-! From localized midpoint dissipation to an unweighted tail sum. -/
namespace CNSAV
open Set MeasureTheory
open scoped BigOperators

private theorem power_integral {u v q : ℝ} (hu : 0 < u) (huv : u ≤ v) (hq : q ≠ 0) :
    (∫ s in u..v, s^(q-1)) = (u^q-v^q)/(-q) := by
  have hn : (0 : ℝ) ∉ uIcc u v := by
    rw [uIcc_of_le huv]
    exact fun h => hu.not_ge h.1
  rw [integral_rpow (Or.inr ⟨by intro h; apply hq; linarith,hn⟩),
    show q-1+1=q by ring]
  rw [div_neg,← neg_div,neg_sub]

private theorem integral_tail_power {u v q : ℝ} (hu : 0 < u) (huv : u ≤ v) (hq : q < 0) :
    (∫ s in u..v, s^(q-1)) ≤ u^q/(-q) := by
  rw [power_integral hu huv hq.ne]
  apply div_le_div_of_nonneg_right _ (by linarith)
  exact sub_le_self _ (Real.rpow_nonneg (hu.le.trans huv) q)

private theorem weighted_power_drop {u v p r : ℝ} (hu : 0 < u) (huv : u ≤ v)
    (hp : 0 ≤ p) (hr : 0 < r) (hpr : p < r) :
    u^p*(u^(-r)-v^(-r)) ≤ (r/(r-p))*(u^(p-r)-v^(p-r)) := by
  have hint (q : ℝ) : IntervalIntegrable (fun s : ℝ => s^q) volume u v :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr (by
      rw [uIcc_of_le huv]
      exact fun h => hu.not_ge h.1))
  have compare := intervalIntegral.integral_mono_on (μ := volume) huv
    ((hint (-r-1)).const_mul (u^p)) (hint (p-r-1)) (by
      intro s hs
      have h := Real.rpow_le_rpow hu.le hs.1 hp
      apply (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (hu.le.trans hs.1) (-r-1))).trans_eq
      rw [← Real.rpow_add (hu.trans_le hs.1)]
      congr 1
      ring)
  rw [intervalIntegral.integral_const_mul, power_integral hu huv (neg_ne_zero.mpr hr.ne'),
    power_integral hu huv (ne_of_lt (sub_neg.mpr hpr)),neg_neg,neg_sub] at compare
  calc
    u^p*(u^(-r)-v^(-r)) = r*(u^p*((u^(-r)-v^(-r))/r)) := by
      field_simp [hr.ne']
    _ ≤ r*((u^(p-r)-v^(p-r))/(r-p)) := mul_le_mul_of_nonneg_left compare hr.le
    _ = _ := by ring

private theorem weighted_prefix_tail {x : ℕ → ℝ} (hx : StrictMono x) (xp : ∀ i, 0 < x i)
    {p r K : ℝ} (hp : 0 ≤ p) (hr : 0 < r) (hpr : p < r) (hK : 0 ≤ K)
    (b : ℕ → ℝ) (hb : ∀ i, 0 ≤ b i) (m : ℕ) (budget : ∀ j ≤ m, ∑ i ∈ Finset.range j, b i ≤ K*(x j)^p)
    (a : ℕ) (ha : a ≤ m) :
    ∑ i ∈ Finset.Ico a m, b i*(x (i+1))^(-r) ≤ (1+r/(r-p))*K*(x a)^(p-r) := by
  have gap : 0 < r-p := sub_pos.mpr hpr
  let B := fun j => ∑ i ∈ Finset.range j, b i
  let F := fun j => (r/(r-p))*K*((x a)^(p-r)-(x j)^(p-r))
  have bound (j : ℕ) (haj : a ≤ j) (hjm : j ≤ m) :
      ∑ i ∈ Finset.Ico a j, b i*(x (i+1))^(-r) ≤ B j*(x j)^(-r)+F j := by
    induction j with
    | zero =>
      have : a=0 := by omega
      subst a
      simp [B,F]
    | succ j ih =>
      by_cases eq : a = j+1
      · subst a
        simp only [Finset.Ico_self,Finset.sum_empty,F,sub_self,mul_zero,add_zero]
        change 0 ≤ (∑ i ∈ Finset.range (j+1), b i)*(x (j+1))^(-r)
        exact mul_nonneg (Finset.sum_nonneg (fun i _ => hb i)) (Real.rpow_nonneg (xp (j+1)).le _)
      · have aj : a ≤ j := by omega
        rw [Finset.sum_Ico_succ_top aj]
        have old := ih aj (Nat.le_of_succ_le hjm)
        refine (add_le_add_right old _).trans ?_
        have drop : 0 ≤ (x j)^(-r)-(x (j+1))^(-r) := sub_nonneg.mpr
          (Real.rpow_le_rpow_of_nonpos (xp j) (hx.monotone (Nat.le_succ j)) (by linarith))
        have sd := mul_le_mul_of_nonneg_right (budget j (by omega)) drop
        change B j * _ ≤ _ at sd
        have pow := mul_le_mul_of_nonneg_left
          (weighted_power_drop (xp j) (hx.monotone (Nat.le_succ j)) hp hr hpr) hK
        have Bsucc : B (j+1)=B j+b j := Finset.sum_range_succ _ _
        rw [Bsucc]
        dsimp only [F]
        nlinarith only [sd,pow]
  apply (bound m ha le_rfl).trans
  have last := mul_le_mul_of_nonneg_right (budget m le_rfl) (Real.rpow_nonneg (xp m).le (-r))
  rw [mul_assoc,← Real.rpow_add (xp m),show p + -r=p-r by ring] at last
  have power := Real.rpow_le_rpow_of_nonpos (xp a) (hx.monotone ha) (by linarith : p-r ≤ 0)
  have use := mul_le_mul_of_nonneg_left power hK
  dsimp only [F]
  change B m * _ ≤ _ at last
  nlinarith only [last,use,mul_nonneg (by positivity : 0 ≤ (r/(r-p))*K)
    (Real.rpow_nonneg (xp m).le (p-r))]

/-- For nonnegative midpoint error sizes `y` and localized bounds on their
step-weighted squares through node `m`, bound the unweighted sum after
node `a+2`. The constant depends only on the final time, grading and
dissipation constants. The cutoff index ranges over all prefixes up to `m`. -/
theorem midpoint_tail {T α G D R P g V₀ S₀ M : ℝ}
    (hT : 0 < T) (ar : 3/4 < α ∧ α < 1) (hg : 0 < g) (hM : 0 ≤ M) :
    ∃ C ≥ 0, ∀ (N : ℕ) (t : ℕ → ℝ) (τ : ℝ) (y : ℕ → ℝ) (m : ℕ),
      TwoSidedMesh N t T τ α G D R P g V₀ S₀ → 0 < τ → m ≤ N →
      (∀ i, 0 ≤ y i) →
      (∀ j ≤ m, ∑ i ∈ Finset.range j, regK t i*(y i)^2 ≤ M*τ^4*(min 1 (t (j+2)))^(4*α-3)) →
      ∀ a ≤ m, ∑ i ∈ Finset.Ico a m, y i ≤ C*τ*(t (a+2))^(α-1) := by
  -- The two Cauchy–Schwarz factors pick up the same tail power:
  -- p - r = α - 1 and r - 2α = α - 2 before integrating.
  let p := 4*α-3
  let r := 3*α-2
  let L := max D T
  let A := (1+r/(r-p))*M
  let B := L^(2*α)/(g^2*(1-α))
  have hp : 0 ≤ p := by dsimp [p]; linarith [ar.1]
  have hr : 0 < r := by dsimp [r]; linarith [ar.1]
  have hpr : p < r := by dsimp [p,r]; linarith [ar.2]
  have hL : 0 < L := hT.trans_le (le_max_right _ _)
  have heta : 0 < 1-α := by linarith [ar.2]
  have ha0 : 0 ≤ α := by linarith [ar.1]
  have gap : 0 < r-p := sub_pos.mpr hpr
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨Real.sqrt (A*B),Real.sqrt_nonneg _,?_⟩
  intro N t τ y m mesh hτ hm hy budget a ha
  let x := fun i => t (i+2)
  let k := regK t
  have inc : StrictMono x := fun _ _ h => mesh.increasing (by omega)
  have xp (i : ℕ) : 0 < x i := by
    rw [← mesh.zero]
    change t 0 < t (i+2)
    exact mesh.increasing (by omega)
  have kp (i : ℕ) : 0 < k i := sub_pos.mpr (inc (Nat.lt_succ_self i))
  have bud (j : ℕ) (hj : j ≤ m) :
      ∑ i ∈ Finset.range j, k i*(y i)^2 ≤ M*τ^4*(x j)^p := by
    refine (budget j hj).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.rpow_le_rpow (le_min zero_le_one (xp j).le) (min_le_right _ _) hp
  have tail := weighted_prefix_tail inc xp hp hr hpr (by positivity : 0 ≤ M*τ^4)
    (fun i => k i*(y i)^2) (fun i => mul_nonneg (kp i).le (sq_nonneg _)) m bud a ha
  have pr : p-r = α-1 := by dsimp [p,r]; ring
  rw [pr] at tail
  let w := (x a)^(α-1)
  have hw : 0 ≤ w := Real.rpow_nonneg (xp a).le _
  have weighted : ∑ i ∈ Finset.Ico a m, k i*(y i)^2*(x (i+1))^(-r) ≤ A*τ^4*w := by
    convert tail using 1
    dsimp only [A,w]
    ring
  have moment := sum_majorant x a m ha (fun s => s^(α-2))
    (fun i => (x (i+1))^r/(k i)^2) (L^(2*α)/(g^2*τ^2))
    (fun i _ => inc.monotone (Nat.le_succ i))
    (fun i _ => intervalIntegral.intervalIntegrable_rpow (Or.inr (by
      rw [uIcc_of_le (inc.monotone (Nat.le_succ i))]
      exact fun h => (xp i).not_ge h.1))) (by
      intro i hi s hs
      have hin := (Finset.mem_Ico.mp hi).2.trans_le (hm : m ≤ N)
      have sigma := sigma_pos mesh.toMeshBounds i
      have top : x (i+1) ≤ T := by
        rw [← mesh.endTime]
        change x (i+1) ≤ x N
        exact inc.monotone (by omega)
      have cmp : x (i+1) ≤ L*sigmaOld t i :=
        sigma_comparison (sigma.le.trans (min_le_right _ _)) (mesh.nodes i hin) top
      have powcmp := Real.rpow_le_rpow (xp (i+1)).le cmp ha0
      rw [Real.mul_rpow hL.le sigma.le] at powcmp
      have mixed := (mul_le_mul_of_nonneg_left powcmp (by positivity : 0 ≤ g*τ)).trans
        (show g*τ * (L^α*(sigmaOld t i)^α) ≤ L^α*k i by
          (convert mul_le_mul_of_nonneg_left (mesh.lower i hin) (Real.rpow_nonneg hL.le α) using 1; ring))
      have sq := pow_le_pow_left₀
        (mul_nonneg (mul_nonneg hg.le hτ.le) (Real.rpow_nonneg (xp (i+1)).le α)) mixed 2
      have factor (v : ℝ) (hv : 0 ≤ v) : (v^α)^2=v^(2*α) := by
        rw [← Real.rpow_natCast,← Real.rpow_mul hv]
        congr 1
        push_cast
        ring
      have bound : g^2*τ^2*(x (i+1))^(2*α) ≤ L^(2*α)*(k i)^2 := by
        rw [mul_pow,mul_pow,factor _ (xp (i+1)).le,mul_pow,factor _ hL.le] at sq
        exact sq
      have divbd := (div_le_div_iff₀ (pow_pos (kp i) 2)
        (show 0 < g^2*τ^2 by positivity)).mpr
        (show (x (i+1))^r*(g^2*τ^2) ≤
            (L^(2*α)*(x (i+1))^(r-2*α))*(k i)^2 by
          have hh := mul_le_mul_of_nonneg_right bound (Real.rpow_nonneg (xp (i+1)).le (r-2*α))
          convert hh using 1
          · rw [mul_assoc,← Real.rpow_add (xp (i+1)),show 2*α+(r-2*α)=r by ring]
            ring
          · ring)
      have expid : r-2*α = α-2 := by dsimp [r]; ring
      rw [expid,mul_div_right_comm] at divbd
      apply divbd.trans
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le (xp i) hs.1)
        hs.2 (by linarith [ar.2])) (by positivity))
  have cancel (i : ℕ) : (x (i+1)-x i)*((x (i+1))^r/(k i)^2) = (x (i+1))^r/k i := by
    change k i * (_/(k i)^2) = _
    field_simp [(kp i).ne']
  simp_rw [cancel] at moment
  have inverse : ∑ i ∈ Finset.Ico a m, (x (i+1))^r/k i ≤ B*w/τ^2 := by
    apply moment.trans
    have hint := integral_tail_power (xp a) (inc.monotone ha) (by linarith [ar.2] : α-1 < 0)
    rw [show α-1-1=α-2 by ring,show -(α-1)=1-α by ring] at hint
    convert mul_le_mul_of_nonneg_left hint (by positivity : 0 ≤ L^(2*α)/(g^2*τ^2)) using 1
    dsimp only [B,w]
    field_simp [hg.ne',hτ.ne',heta.ne']
  let f := fun i => k i*(y i)^2*(x (i+1))^(-r)
  let q := fun i => (x (i+1))^r/k i
  have hf (i : ℕ) : 0 ≤ f i := by dsimp only [f]; have := kp i; have := xp (i+1); positivity
  have hq (i : ℕ) : 0 ≤ q i := by dsimp only [q]; have := kp i; have := xp (i+1); positivity
  have cross (i : ℕ) : Real.sqrt (f i)*Real.sqrt (q i)=y i := by
    rw [← Real.sqrt_mul (hf i)]
    have prod : f i*q i=(y i)^2 := by
      calc
        f i*q i = (y i)^2*((x (i+1))^(-r)*(x (i+1))^r) := by
          dsimp only [f,q]
          field_simp [(kp i).ne']
        _ = _ := by
          rw [← Real.rpow_add (xp (i+1)),neg_add_cancel,Real.rpow_zero,mul_one]
    rw [prod,Real.sqrt_sq (hy i)]
  have cs := Real.sum_sqrt_mul_sqrt_le (Finset.Ico a m) hf hq
  simp_rw [cross] at cs
  apply cs.trans
  have bound := mul_le_mul (Real.sqrt_le_sqrt weighted) (Real.sqrt_le_sqrt inverse)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  apply bound.trans_eq
  rw [← Real.sqrt_mul (by positivity : 0 ≤ A*τ^4*w)]
  have prod : (A*τ^4*w)*(B*w/τ^2)=(A*B)*(τ*w)^2 := by field_simp [hτ.ne']
  rw [prod,Real.sqrt_mul (mul_nonneg hA hB),Real.sqrt_sq (mul_nonneg hτ.le hw)]
  exact (mul_assoc _ τ w).symm

end CNSAV
