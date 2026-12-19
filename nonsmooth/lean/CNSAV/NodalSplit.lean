import CNSAV.Convergence
import CNSAV.PredictorBounds
import Mathlib.Data.Finset.Max

/-! Recovery of the nodal error from the midpoint errors on a graded mesh. -/
namespace CNSAV
open scoped BigOperators

variable {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem alternating_midpoint_bound (J : H ≃L[ℝ] V) (v : ℕ → V)
    {k j : ℕ} (hkj : k ≤ j) :
    ‖J.symm (v (j+1)-(-1 : ℝ)^(j-k) • v (k+1))‖ ≤
      2*∑ i ∈ Finset.Ico k j, ‖J.symm (midpoint v i)‖ := by
  induction j, hkj using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have doubleMid : (2 : ℝ) • midpoint v j = v (j+2)+v (j+1) := by
      simp only [midpoint,stage,smul_add,smul_smul]
      norm_num
    have recurrence : v (j+1+1)-(-1 : ℝ)^(j+1-k) • v (k+1) =
        (2 : ℝ) • midpoint v j-(v (j+1)-(-1 : ℝ)^(j-k) • v (k+1)) := by
      rw [show j+1-k=(j-k)+1 by omega, pow_succ, mul_neg, mul_one, neg_smul, doubleMid]
      abel
    rw [recurrence, map_sub, map_smul, Finset.sum_Ico_succ_top hj, mul_add]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith only [ih]

private theorem predictor_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r R M : ℝ} (hr : 0 ≤ r) (hR : r ≤ R) (hM : 0 ≤ M)
    {u v : E} (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) :
    ‖(1+r/2) • u-(r/2) • v‖ ≤ (1+R)*M := by
  convert predictor_norm u v (div_nonneg hr (by norm_num))
    (div_le_div_of_nonneg_right hR (by norm_num : (0 : ℝ) ≤ 2)) hM hu hv using 1
  ring

set_option maxHeartbeats 600000 in
/-- Given a localized mass error at each node and bounds on the accumulated
midpoint errors on each time interval, bound every nodal energy norm and
split the extrapolate. The first component has the mass error of the
initial layer, and the correction has energy norm of order `τ^α`.
Indices zero and one are the backward Euler endpoints. The constant is
independent of the spaces, the number of nodes and the time step. -/
theorem nodal_split {α R L D S : ℝ} (ar : 3/4 < α ∧ α < 1)
    (hr : 0 ≤ R) (hl : 0 ≤ L) (hd : 0 ≤ D) :
    let μ := 2*α-3/2
    ∃ A ≥ 0, ∀ {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [NormedAddCommGroup V] [InnerProductSpace ℝ V] (J : H ≃L[ℝ] V)
      (m : ℕ) (τ : ℝ) (t : ℕ → ℝ) (v : ℕ → V),
      0 < τ → τ ≤ 1 → StrictMono t → t 0 = 0 → t 2 ≤ 2*τ →
      τ ≤ S*(t 2)^(1-α) → (∀ i < m, t (i+3) ≤ D*t (i+1)) →
      (∀ j ≤ 1, ‖J.symm (v j)‖ ≤ L) →
      (∀ j ≤ m+1, ‖v j‖ ≤ L*τ^2*(min 1 (t (j+1)))^μ) →
      (∀ j ≤ m, ∀ a ≤ j, ∑ i ∈ Finset.Ico a j, ‖J.symm (midpoint v i)‖
        ≤ L*τ*(t (a+2))^(α-1)) →
      (∀ j ≤ m+1, ‖J.symm (v j)‖ ≤ A) ∧
        ∀ r : ℝ, 0 ≤ r → r ≤ R → ∃ a c : V,
          predictor r v m = a+c ∧ ‖a‖ ≤ A*τ^(2+μ) ∧ ‖J.symm a‖ ≤ A ∧
            ‖c‖ ≤ A*τ^2 ∧ ‖J.symm c‖ ≤ A*τ^α := by
  dsimp only
  let μ := 2*α-3/2
  let B := L+2*L*|S|
  let C := L*(2 : ℝ)^μ
  let d := 1+D
  let E := 2*L*d^(1-α)
  let A := (1+R)*(B+C+2*L+E)
  have hμ : 0 ≤ μ := by dsimp [μ]; linarith [ar.1]
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have beginLe : L ≤ B :=
    le_add_of_nonneg_right (by positivity : 0 ≤ 2*L*|S|)
  have errLe : B ≤ B+C+2*L+E := by linarith
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨A,hA,?_⟩
  intro H V _ _ _ _ J m τ t v hτ _ mono t0 t2 start cmp first mass tail
  have tpos {i : ℕ} (hi : 0 < i) : 0 < t i := by rw [← t0]; exact mono hi
  have signNorm (n : ℕ) : ‖(-1 : ℝ)^n‖ = 1 := by rw [norm_pow]; simp
  have massGlobal (j : ℕ) (hj : j ≤ m+1) : ‖v j‖ ≤ L*τ^2 := by
    have hs := le_min zero_le_one (tpos (Nat.zero_lt_succ j)).le
    have unit := Real.rpow_le_one hs (min_le_left _ _) hμ
    exact (mass j hj).trans (by simpa using mul_le_mul_of_nonneg_left unit (by positivity : 0 ≤ L*τ^2))
  have energy (j : ℕ) (hj : j ≤ m+1) : ‖J.symm (v j)‖ ≤ B := by
    rcases j with _ | j
    · exact (first 0 (by decide)).trans beginLe
    have p2 : 0 < t 2 := tpos (by decide)
    have cancel : τ*(t 2)^(α-1) ≤ |S| := by
      calc
        _ ≤ (S*(t 2)^(1-α))*(t 2)^(α-1) :=
          mul_le_mul_of_nonneg_right start (Real.rpow_nonneg p2.le _)
        _ = S := by
          rw [mul_assoc, ← Real.rpow_add p2, show (1-α)+(α-1)=0 by ring,Real.rpow_zero,mul_one]
        _ ≤ _ := le_abs_self S
    have mid := (alternating_midpoint_bound J v (k := 0) (j := j) (Nat.zero_le _)).trans
      (mul_le_mul_of_nonneg_left (tail j (by omega) 0 (Nat.zero_le _)) (by norm_num))
    have joint := norm_add_le (J.symm (v (j+1)-(-1 : ℝ)^(j-0) • v 1))
      (J.symm ((-1 : ℝ)^(j-0) • v 1))
    rw [← map_add, sub_add_cancel, map_smul, norm_smul, signNorm, one_mul] at joint
    have fac := mul_le_mul_of_nonneg_left cancel (by positivity : 0 ≤ 2*L)
    change ‖J.symm (v (j+1))‖ ≤ L+2*L*|S|
    linarith only [joint,mid,fac,first 1 le_rfl]
  let eligible := (Finset.range (m+1)).filter (fun k => t (k+2) ≤ 2*τ)
  have containsZero : 0 ∈ eligible := by simp [eligible,t2]
  let k := eligible.max' ⟨0,containsZero⟩
  have kmem : k ∈ eligible := eligible.max'_mem ⟨0,containsZero⟩
  have hk : k ≤ m ∧ t (k+2) ≤ 2*τ := by
    simpa [eligible,Nat.lt_succ_iff] using kmem
  let a := fun j : ℕ => if j ≤ k+1 then v j else (-1 : ℝ)^(j-(k+1)) • v (k+1)
  let c := fun j : ℕ => v j-a j
  have massEarly (j : ℕ) (hj : j ≤ m+1) (ht : t (j+1) ≤ 2*τ) :
      ‖v j‖ ≤ C*τ^(2+μ) := by
    have hs := le_min zero_le_one (tpos (Nat.zero_lt_succ j)).le
    apply (mass j hj).trans
    calc
      L*τ^2*(min 1 (t (j+1)))^μ ≤ L*τ^2*(2*τ)^μ :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs ((min_le_right _ _).trans ht) hμ) (by positivity)
      _ = C*τ^(2+μ) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hτ.le,Real.rpow_add hτ,Real.rpow_two]
        dsimp [C]; ring
  have normA j (hj : j ≤ m+1) : ‖a j‖ ≤ C*τ^(2+μ) ∧ ‖a j‖ ≤ L*τ^2 ∧ ‖J.symm (a j)‖ ≤ B := by
    by_cases h : j ≤ k+1
    · rw [show a j = v j by simp [a,h]]
      exact ⟨massEarly j hj ((mono.monotone (by omega : j+1 ≤ k+2)).trans hk.2), massGlobal j hj, energy j hj⟩
    · simp only [a,if_neg h,map_smul,norm_smul,signNorm,one_mul]
      exact ⟨massEarly (k+1) (by omega) hk.2, massGlobal (k+1) (by omega), energy (k+1) (by omega)⟩
  have normC j (hj : j ≤ m+1) : ‖c j‖ ≤ (2*L)*τ^2 ∧ ‖J.symm (c j)‖ ≤ E*τ^α := by
    refine ⟨(norm_sub_le (v j) (a j)).trans (by linarith only [massGlobal j hj,(normA j hj).2.1]),?_⟩
    by_cases early : j ≤ k+1
    · simp only [c,a,if_pos early,sub_self,map_zero,norm_zero]
      positivity
    have hm : k < m := by omega
    have after : 2*τ < t (k+3) := by
      by_contra! h
      have mem : k+1 ∈ eligible := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega),by simpa [Nat.add_assoc] using h⟩
      have := eligible.le_max' (k+1) mem
      change k+1 ≤ k at this
      omega
    have dpos : 0 < d := by dsimp [d]; positivity
    have tc : τ ≤ t (k+2)*d := by
      have step := cmp k hm
      have top := mono.monotone (show k+1 ≤ k+2 by omega)
      have dle : D ≤ d := by dsimp [d]; linarith
      have upper := mul_le_mul dle top (tpos (show 0 < k+1 by omega)).le dpos.le
      linarith only [step,upper,after,hτ]
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    have ik : k ≤ i := by omega
    have alt := alternating_midpoint_bound J v ik
    have suff : ‖J.symm (c (i+1))‖ ≤ 2*L*τ*(t (k+2))^(α-1) := by
      have bd := mul_le_mul_of_nonneg_left (tail i (by omega) k ik) (by norm_num : (0 : ℝ) ≤ 2)
      have eq : i+1-(k+1)=i-k := by omega
      simp only [c,a,if_neg early,eq]
      exact alt.trans (bd.trans_eq (by ring))
    have powBound := Real.rpow_le_rpow_of_nonpos (div_pos hτ dpos)
      ((div_le_iff₀ dpos).mpr tc) (by linarith [ar.2] : α-1 ≤ 0)
    have cancel : τ*(τ/d)^(α-1)=d^(1-α)*τ^α := by
      rw [Real.div_rpow hτ.le dpos.le,show α-1=-(1-α) by ring,Real.rpow_neg dpos.le]
      rw [div_inv_eq_mul]
      calc
        _ = d^(1-α)*(τ^((1 : ℝ)+ -(1-α))) := by rw [Real.rpow_add hτ,Real.rpow_one]; ring
        _ = _ := by rw [show (1 : ℝ)+ -(1-α)=α by ring]
    apply suff.trans
    calc
      _ ≤ (2*L*τ)*(τ/d)^(α-1) := mul_le_mul_of_nonneg_left powBound (by positivity)
      _ = E*τ^α := by
        dsimp only [E]
        rw [mul_assoc (2*L) τ, cancel]
        ring
  have lifted {x : ℝ} (hle : x ≤ B+C+2*L+E) : (1+R)*x ≤ A :=
    mul_le_mul_of_nonneg_left hle (by positivity)
  constructor
  · intro j hj
    apply (energy j hj).trans
    exact (by nlinarith only [mul_nonneg hr hB] : B ≤ (1+R)*B).trans (lifted errLe)
  · intro r hr₀ hr₁
    let ap := predictor r a m
    let cp := predictor r c m
    have bdA j (hj : j ≤ m+1) := normA j hj
    have bdC j (hj : j ≤ m+1) := normC j hj
    have predMass (a₀ : ℕ → V) (l : ℝ) (hl₀ : 0 ≤ l)
        (bound : ∀ j ≤ m+1, ‖a₀ j‖ ≤ l) :
        ‖predictor r a₀ m‖ ≤ (1+R)*l :=
      predictor_bound hr₀ hr₁ hl₀ (bound (m+1) le_rfl) (bound m (Nat.le_succ _))
    have predEnergy (a₀ : ℕ → V) (l : ℝ) (hl₀ : 0 ≤ l)
        (bound : ∀ j ≤ m+1, ‖J.symm (a₀ j)‖ ≤ l) :
        ‖J.symm (predictor r a₀ m)‖ ≤ (1+R)*l := by
      simp only [predictor,map_sub,map_smul]
      exact predictor_bound hr₀ hr₁ hl₀ (bound (m+1) le_rfl) (bound m (Nat.le_succ _))
    refine ⟨ap,cp,?_,?_,?_,?_,?_⟩
    · simp only [ap,cp,predictor,c,smul_sub]
      abel
    · apply (predMass a _ (by positivity) (fun j hj => (bdA j hj).1)).trans
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (lifted (by linarith)) (Real.rpow_nonneg hτ.le _)
    · exact (predEnergy a _ hB (fun j hj => (bdA j hj).2.2)).trans (lifted errLe)
    · apply (predMass c _ (by positivity) (fun j hj => (bdC j hj).1)).trans
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (lifted (by linarith)) (sq_nonneg τ)
    · apply (predEnergy c _ (by positivity) (fun j hj => (bdC j hj).2)).trans
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (lifted (by linarith)) (Real.rpow_nonneg hτ.le _)

end CNSAV
