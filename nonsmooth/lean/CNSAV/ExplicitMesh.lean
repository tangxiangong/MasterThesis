import CNSAV.TimeGrid
import CNSAV.MeshBudget

open scoped BigOperators

namespace CNSAV

/-- The index counts regular steps after the two equal startup intervals. -/
noncomputable def gridAbscissa (κ : ℝ) (i : ℕ) : ℝ := 1+(i:ℝ)/κ

noncomputable def gridStep (T κ : ℝ) (N i : ℕ) : ℝ :=
  gridNode T κ N (i+1)-gridNode T κ N i

/-- The final step, which is proved below to attain the maximum. -/
noncomputable def gridTau (T κ : ℝ) (N : ℕ) : ℝ := gridStep T κ N (N+1)

noncomputable def gridExponent (κ : ℝ) : ℝ := 1-1/κ

theorem grid_exponent_range {κ : ℝ} (hκ : 4 < κ) :
    3/4 < gridExponent κ ∧ gridExponent κ < 1 := by
  unfold gridExponent
  have κpos : 0 < κ := by linarith
  have h : 1/κ < (1:ℝ)/4 := one_div_lt_one_div_of_lt (by norm_num) hκ
  exact ⟨by linarith, by linarith [one_div_pos.mpr κpos]⟩

theorem grid_exponent_threshold {κ : ℝ} (hκ : 0 < κ) :
    3/4 < gridExponent κ ↔ 4 < κ := by
  refine ⟨?_,fun h => (grid_exponent_range h).1⟩
  intro grading
  by_contra! below
  have h : (1:ℝ)/4 ≤ 1/κ := one_div_le_one_div_of_le hκ below
  unfold gridExponent at grading
  linarith

theorem grid_exponent_inverse (κ : ℝ) : 1/(1-gridExponent κ)=κ := by
  rw [show 1-gridExponent κ=1/κ by unfold gridExponent; ring,one_div_one_div]

private theorem grid_abscissa_ge_one {κ : ℝ} (hκ : 0 ≤ κ) (i : ℕ) :
    1 ≤ gridAbscissa κ i := by
  unfold gridAbscissa
  exact le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg i) hκ)

private theorem grid_abscissa_succ (κ : ℝ) (i : ℕ) :
    gridAbscissa κ (i+1)=gridAbscissa κ i+1/κ := by
  simp only [gridAbscissa,Nat.cast_add,Nat.cast_one,add_div]
  ring

private theorem grid_step_zero (T κ : ℝ) (N : ℕ) : gridStep T κ N 0=gridDelta T κ N := by
  simp [gridStep,gridNode]

private theorem grid_step_one (T κ : ℝ) (N : ℕ) : gridStep T κ N 1=gridDelta T κ N := by
  simpa [gridStep,gridNode] using grid_start T κ N

private theorem grid_step_regular (T κ : ℝ) (N i : ℕ) :
    gridStep T κ N (i+2)=gridDelta T κ N*((gridAbscissa κ i+1/κ)^κ-(gridAbscissa κ i)^κ) := by
  change gridDelta T κ N*(1+(gridAbscissa κ (i+1))^κ)-
    gridDelta T κ N*(1+(gridAbscissa κ i)^κ)=_
  rw [grid_abscissa_succ]
  ring

private theorem grid_step_successor {T κ : ℝ} (hT : 0 < T) (hκ : 1 < κ) (N i : ℕ) :
    gridStep T κ N i ≤ gridStep T κ N (i+1) ∧
      gridStep T κ N (i+1) < Real.exp 1*gridStep T κ N i := by
  have κpos : 0 < κ := by linarith
  have δpos := grid_positive hT κpos N
  have egt : 1 < Real.exp 1 := by simp
  match i with
  | 0 =>
    rw [grid_step_zero,grid_step_one]
    exact ⟨le_rfl,by nlinarith [mul_pos (sub_pos.mpr egt) δpos]⟩
  | 1 =>
    rw [grid_step_one,show (1:ℕ)+1=0+2 by decide,grid_step_regular]
    simp only [gridAbscissa,Nat.cast_zero,zero_div,add_zero,Real.one_rpow]
    have first := startup_step_ratio hκ
    constructor
    · nlinarith [mul_lt_mul_of_pos_right first.1 δpos]
    · nlinarith [mul_lt_mul_of_pos_right first.2 δpos]
  | i+2 =>
    rw [show i+2+1=(i+1)+2 by omega,grid_step_regular,grid_step_regular,grid_abscissa_succ]
    have h := next_increment_ratio hκ (grid_abscissa_ge_one κpos.le i)
    exact ⟨mul_le_mul_of_nonneg_left h.1 δpos.le,by
      have strict := mul_lt_mul_of_pos_left h.2 δpos
      linarith only [show (Real.exp 1)*(gridDelta T κ N*((gridAbscissa κ i+1/κ)^κ-(gridAbscissa κ i)^κ)) =
        gridDelta T κ N*(Real.exp 1*((gridAbscissa κ i+1/κ)^κ-(gridAbscissa κ i)^κ)) by ring,strict]⟩

theorem grid_steps_monotone {T κ : ℝ} (hT : 0 < T) (hκ : 1 < κ) (N : ℕ) :
    Monotone (gridStep T κ N) :=
  monotone_nat_of_le_succ fun i => (grid_step_successor hT hκ N i).1

private theorem grid_step_pos {T κ : ℝ} (hT : 0 < T) (hκ : 0 < κ) (N i : ℕ) :
    0 < gridStep T κ N i := sub_pos.mpr (grid_strict hT hκ N i)

theorem grid_tau_is_greatest {T κ : ℝ} (hT : 0 < T) (hκ : 1 < κ) (N : ℕ) :
    IsGreatest (gridStep T κ N '' Set.Iio (N+2)) (gridTau T κ N) := by
  refine ⟨⟨N+1,by show N+1 < N+2; omega,rfl⟩,?_⟩
  rintro _ ⟨i,hi,rfl⟩
  exact grid_steps_monotone hT hκ N (by have hi' : i<N+2 := hi; omega)

private theorem grid_steps_sum (T κ : ℝ) (N n : ℕ) :
    ∑ i ∈ Finset.range n,gridStep T κ N i = gridNode T κ N n := by
  induction n with
  | zero => simp [gridNode]
  | succ n hk => rw [Finset.sum_range_succ,hk]; dsimp [gridStep]; ring

private theorem grid_tau_bounds_abscissa {T κ : ℝ} (hT : 0 < T) (hκ : 1 < κ) (N : ℕ) :
    T/((N:ℝ)+2) ≤ gridTau T κ N ∧ gridTau T κ N ≤ T/gridAbscissa κ N := by
  have κpos : 0 < κ := by linarith
  have δpos := grid_positive hT κpos N
  constructor
  · have hs : (∑ i ∈ Finset.range (N+2),gridStep T κ N i) ≤
        ∑ _ ∈ Finset.range (N+2),gridTau T κ N := by
      apply Finset.sum_le_sum
      intro i hi
      exact grid_steps_monotone hT hκ N (by have := Finset.mem_range.mp hi; omega)
    rw [grid_steps_sum,grid_end κpos] at hs
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat] at hs
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  · cases N with
    | zero =>
      unfold gridTau
      rw [show (0:ℕ)+1=1 by decide,grid_step_one]
      norm_num [gridDelta,gridPower,gridAbscissa]
      linarith
    | succ n =>
      unfold gridTau
      rw [show n.succ+1=n+2 by omega,grid_step_regular]
      obtain ⟨ξ,hξ,heq⟩ := grid_increment (a := gridAbscissa κ n) hκ
      have ha : 1 ≤ gridAbscissa κ n.succ := grid_abscissa_ge_one κpos.le _
      have ξpos : 0 < ξ := (zero_lt_one.trans_le (grid_abscissa_ge_one κpos.le n)).trans hξ.1
      have hξ' : ξ ≤ gridAbscissa κ n.succ := by
        rw [Nat.succ_eq_add_one,grid_abscissa_succ]
        exact hξ.2.le
      rw [heq]
      refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ξpos.le hξ'
        (sub_nonneg.mpr hκ.le)) δpos.le).trans ?_
      let a := gridAbscissa κ n.succ
      have ap : 0 < a := zero_lt_one.trans_le ha
      have powpos := Real.rpow_pos_of_pos ap κ
      have δle : gridDelta T κ n.succ ≤ T/(a^κ) := by
        change T/(1+a^κ) ≤ T/(a^κ)
        exact div_le_div_of_nonneg_left hT.le powpos (by linarith)
      calc
        _ ≤ T/(a^κ)*a^(κ-1) :=
          mul_le_mul_of_nonneg_right δle (Real.rpow_nonneg ap.le _)
        _ = T/a := by
          rw [Real.rpow_sub_one ap.ne']
          field_simp

private theorem grid_abscissa_bound {κ : ℝ} (hκ : 2 ≤ κ) (N : ℕ) :
    (N:ℝ)+2 ≤ κ*gridAbscissa κ N := by
  have κne : κ ≠ 0 := by linarith
  unfold gridAbscissa
  field_simp [κne]
  nlinarith [mul_nonneg (sub_nonneg.mpr hκ) (show 0 ≤ κ by linarith)]

/-- The longest actual step is of order T divided by the total step count. -/
theorem grid_tau_scaling {T κ : ℝ} (hT : 0 < T) (hκ : 2 ≤ κ) (N : ℕ) :
    T/((N:ℝ)+2) ≤ gridTau T κ N ∧ gridTau T κ N ≤ κ*(T/((N:ℝ)+2)) := by
  have κpos : 0 < κ := by linarith
  have ha : 0 < gridAbscissa κ N := zero_lt_one.trans_le (grid_abscissa_ge_one κpos.le N)
  have h := grid_tau_bounds_abscissa hT (by linarith : 1 < κ) N
  refine ⟨h.1,h.2.trans ?_⟩
  rw [← mul_div_assoc]
  exact (div_le_div_iff₀ ha (by positivity)).mpr (by
    nlinarith [mul_le_mul_of_nonneg_left (grid_abscissa_bound hκ N) hT.le])

/-- Compare the startup root with the greatest step for fixed final time and grading. -/
theorem grid_delta_root_scaling {T κ : ℝ} (hT : 0 < T) (hκ : 2 ≤ κ) (N : ℕ) :
    ((T/2)^(1/κ)/T)*gridTau T κ N ≤ (gridDelta T κ N)^(1/κ) ∧
      (gridDelta T κ N)^(1/κ) ≤ (κ*(T^(1/κ)/T))*gridTau T κ N := by
  let a := gridAbscissa κ N
  let τ := gridTau T κ N
  let C₁ := (T/2)^(1/κ)/T
  let C₂ := T^(1/κ)/T
  have κpos : 0 < κ := by linarith
  have ha : 1 ≤ a := grid_abscissa_ge_one κpos.le N
  have ap : 0 < a := zero_lt_one.trans_le ha
  have pospow := Real.rpow_pos_of_pos ap κ
  have δpos := grid_positive hT κpos N
  have τbd : T/((N:ℝ)+2) ≤ τ ∧ τ ≤ T/a := grid_tau_bounds_abscissa hT (by linarith) N
  have lowerδ : (T/2)/(a^κ) ≤ gridDelta T κ N := by
    change (T/2)/(a^κ) ≤ T/(1+a^κ)
    rw [div_div]
    exact div_le_div_of_nonneg_left hT.le (by positivity)
      (by linarith [Real.one_le_rpow ha κpos.le])
  have upperδ : gridDelta T κ N ≤ T/(a^κ) := by
    change T/(1+a^κ) ≤ T/(a^κ)
    exact div_le_div_of_nonneg_left hT.le pospow (by linarith)
  have root_pow : (a^κ)^(1/κ)=a := by
    rw [← Real.rpow_mul ap.le,show κ*(1/κ)=1 by field_simp,Real.rpow_one]
  have lower := Real.rpow_le_rpow (by positivity) lowerδ (show 0 ≤ 1/κ by positivity)
  have upper := Real.rpow_le_rpow δpos.le upperδ (show 0 ≤ 1/κ by positivity)
  rw [Real.div_rpow (by positivity) pospow.le,root_pow] at lower upper
  have τup : T/a ≤ κ*τ := by
    have h : T/a ≤ κ*(T/((N:ℝ)+2)) := by
      rw [← mul_div_assoc]
      exact (div_le_div_iff₀ ap (by positivity)).mpr (by
        nlinarith [mul_le_mul_of_nonneg_left (grid_abscissa_bound hκ N) hT.le])
    exact h.trans (mul_le_mul_of_nonneg_left τbd.1 κpos.le)
  constructor
  · calc
      C₁*τ ≤ C₁*(T/a) := mul_le_mul_of_nonneg_left τbd.2 (by dsimp [C₁]; positivity)
      _ = (T/2)^(1/κ)/a := by dsimp [C₁]; field_simp
      _ ≤ _ := lower
  · calc
      _ ≤ T^(1/κ)/a := upper
      _ = C₂*(T/a) := by dsimp [C₂]; field_simp
      _ ≤ C₂*(κ*τ) := mul_le_mul_of_nonneg_left τup (by dsimp [C₂]; positivity)
      _ = κ*C₂*τ := by ring

/-- Two-sided comparison of the equal startup size with the grading power. -/
theorem grid_delta_scaling {T κ : ℝ} (hT : 0 < T) (hκ : 2 ≤ κ) (N : ℕ) :
    ((T/2)^(1/κ)/T)^κ*(gridTau T κ N)^κ ≤ gridDelta T κ N ∧
      gridDelta T κ N ≤ (κ*(T^(1/κ)/T))^κ*(gridTau T κ N)^κ := by
  have κpos : 0 < κ := by linarith
  have δpos := grid_positive hT κpos N
  have τpos : 0 < gridTau T κ N := grid_step_pos hT κpos N (N+1)
  have r := grid_delta_root_scaling hT hκ N
  have h₁ := Real.rpow_le_rpow (by positivity) r.1 κpos.le
  have h₂ := Real.rpow_le_rpow (by positivity) r.2 κpos.le
  have heq : ((gridDelta T κ N)^(1/κ))^κ = gridDelta T κ N := by
    rw [← Real.rpow_mul δpos.le,show (1/κ)*κ=1 by field_simp,Real.rpow_one]
  rw [heq,Real.mul_rpow (by positivity) τpos.le] at h₁ h₂
  exact ⟨h₁,h₂⟩

/-- For fixed T the fourth-power budget holds over the entire explicit
mesh family, including meshes whose largest step is larger than one. -/
theorem grid_delta_fourth {T κ : ℝ} (hT : 0 < T) (hκ : 4 < κ) (N : ℕ) :
    gridDelta T κ N ≤
      ((κ*(T^(1/κ)/T))^κ*T^(κ-4))*(gridTau T κ N)^4 := by
  have κpos : 0 < κ := by linarith
  have κtwo : 2 ≤ κ := by linarith
  let τ := gridTau T κ N
  have τpos : 0 < τ := grid_step_pos hT κpos N (N+1)
  have τle : τ ≤ T := (grid_tau_bounds_abscissa hT (by linarith : 1 < κ) N).2.trans (by
    apply (div_le_iff₀ (zero_lt_one.trans_le (grid_abscissa_ge_one κpos.le N))).mpr
    exact le_mul_of_one_le_right hT.le (grid_abscissa_ge_one κpos.le N))
  have root := Real.rpow_le_rpow τpos.le τle (show 0 ≤ κ-4 by linarith)
  have factor : τ^κ=τ^4*τ^(κ-4) := by
    rw [← Real.rpow_natCast,← Real.rpow_add τpos]
    congr 1; push_cast; ring
  calc
    _ ≤ (κ*(T^(1/κ)/T))^κ*τ^κ := (grid_delta_scaling hT κtwo N).2
    _ = ((κ*(T^(1/κ)/T))^κ*τ^4)*τ^(κ-4) := by rw [factor,mul_assoc]
    _ ≤ ((κ*(T^(1/κ)/T))^κ*τ^4)*T^(κ-4) :=
      mul_le_mul_of_nonneg_left root (by positivity)
    _ = _ := by ring

/-- Local grading relative to the greatest actual step. The fixed factors
of T are included in the constants multiplying the left nodal time. -/
theorem grid_local_scaling {T κ : ℝ} (hT : 0 < T) (hκ : 2 ≤ κ) (N i : ℕ) :
    (((T/2)^(1/κ)/T)/2)*gridTau T κ N*(gridNode T κ N (i+2))^(gridExponent κ) ≤
      gridStep T κ N (i+2) ∧
    gridStep T κ N (i+2) ≤
      (Real.exp 1*κ*(T^(1/κ)/T))*gridTau T κ N*(gridNode T κ N (i+2))^(gridExponent κ) := by
  let δ := gridDelta T κ N
  let a := gridAbscissa κ i
  let w := (gridNode T κ N (i+2))^(gridExponent κ)
  have κpos : 0 < κ := by linarith
  have δpos : 0 < δ := grid_positive hT κpos N
  have ha := grid_abscissa_ge_one κpos.le i
  have g := local_grid_grading (a := a) (by linarith : 1 < κ) ha
  have weight : δ*(1+a^κ)^(gridExponent κ)=δ^(1/κ)*w := by
    change _=δ^(1/κ)*(δ*(1+a^κ))^(gridExponent κ)
    rw [Real.mul_rpow δpos.le (by positivity),← mul_assoc,← Real.rpow_add δpos,
      show 1/κ+gridExponent κ=1 by unfold gridExponent; ring,Real.rpow_one]
  have w0 : 0 ≤ w := Real.rpow_nonneg (by
    change 0 ≤ δ*(1+a^κ)
    positivity) _
  obtain ⟨root_lower,root_upper⟩ := grid_delta_root_scaling hT hκ N
  change (1+a^κ)^(gridExponent κ)/2 ≤ (a+1/κ)^κ-a^κ ∧
    (a+1/κ)^κ-a^κ ≤ Real.exp 1*(1+a^κ)^(gridExponent κ) at g
  change _ ≤ gridStep T κ N (i+2) ∧ gridStep T κ N (i+2) ≤
    (Real.exp 1*κ*(T^(1/κ)/T))*gridTau T κ N*w
  rw [grid_step_regular]
  constructor
  · calc
      _ = (((T/2)^(1/κ)/T)*gridTau T κ N)*w/2 := by ring
      _ ≤ (δ^(1/κ)*w)/2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right root_lower w0) (by norm_num)
      _ = δ*((1+a^κ)^(gridExponent κ)/2) := by rw [← weight]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left g.1 δpos.le
  · calc
      _ ≤ δ*(Real.exp 1*(1+a^κ)^(gridExponent κ)) :=
        mul_le_mul_of_nonneg_left g.2 δpos.le
      _ = Real.exp 1*(δ^(1/κ)*w) := by rw [← weight]; ring
      _ ≤ Real.exp 1*((κ*(T^(1/κ)/T)*gridTau T κ N)*w) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right root_upper w0) (Real.exp_pos _).le
      _ = _ := by ring

theorem grid_step_ratio_bounds {T κ : ℝ} (hT : 0 < T) (hκ : 1 < κ) (N i : ℕ) :
    1 ≤ gridStep T κ N (i+1)/gridStep T κ N i ∧
      gridStep T κ N (i+1)/gridStep T κ N i < Real.exp 1 := by
  have pos := grid_step_pos hT (by linarith : 0 < κ) N i
  have h := grid_step_successor hT hκ N i
  exact ⟨(le_div_iff₀ pos).mpr (by simpa using h.1),(div_lt_iff₀ pos).mpr h.2⟩

theorem grid_first_regular_ratio {T κ : ℝ} (hT : 0 < T) (hκ : 1 < κ) (N : ℕ) :
    1 < gridStep T κ N 2/gridStep T κ N 1 ∧
      gridStep T κ N 2/gridStep T κ N 1 < Real.exp 1-1 := by
  have δne := (grid_positive hT (by linarith : 0 < κ) N).ne'
  have formula : gridStep T κ N 2/gridStep T κ N 1=(1+1/κ)^κ-1 := by
    rw [show (2:ℕ)=0+2 by rfl,grid_step_regular,grid_step_one]
    simp only [gridAbscissa,Nat.cast_zero,zero_div,add_zero,Real.one_rpow,
      mul_div_cancel_left₀ _ δne]
  rw [formula]
  exact startup_step_ratio hκ

private theorem grid_nodes_successor_bound {T κ : ℝ} (hT : 0 < T) (hκ : 1 < κ) (N i : ℕ) :
    gridNode T κ N (i+2) ≤ (1+Real.exp 1)*gridNode T κ N (i+1) := by
  have monotone := (strictMono_nat_of_lt_succ (grid_strict hT (by linarith : 0 < κ) N)).monotone
  have ti : 0 ≤ gridNode T κ N i := monotone (Nat.zero_le i)
  have k := (grid_step_successor hT hκ N i).2.le
  have b := mul_le_mul_of_nonneg_left
    (sub_le_self (gridNode T κ N (i+1)) ti) (Real.exp_pos 1).le
  have hk := k.trans b
  change gridNode T κ N (i+2)-gridNode T κ N (i+1) ≤
    Real.exp 1*gridNode T κ N (i+1) at hk
  linarith

/-- Two consecutive intervals compare their oldest node with the new one. -/
theorem grid_node_comparability {T κ : ℝ} (hT : 0 < T) (hκ : 1 < κ) (N i : ℕ) :
    gridNode T κ N (i+1) ≤ gridNode T κ N (i+2) ∧
    gridNode T κ N (i+2) ≤ gridNode T κ N (i+3) ∧
    gridNode T κ N (i+3) ≤ (1+Real.exp 1)^2*gridNode T κ N (i+1) := by
  have κpos : 0 < κ := by linarith
  refine ⟨(grid_strict hT κpos N (i+1)).le,(grid_strict hT κpos N (i+2)).le,?_⟩
  calc
    _ ≤ (1+Real.exp 1)*gridNode T κ N (i+2) := grid_nodes_successor_bound hT hκ N (i+1)
    _ ≤ (1+Real.exp 1)*((1+Real.exp 1)*gridNode T κ N (i+1)) :=
      mul_le_mul_of_nonneg_left (grid_nodes_successor_bound hT hκ N i) (by positivity)
    _ = _ := by ring

/-- The manuscript's explicit mesh instantiates the local geometric
hypotheses of the consistency and time error bounds. -/
theorem explicit_mesh_bounds {T κ : ℝ} (hT : 0 < T) (hκ : 4 ≤ κ) (N : ℕ) :
    MeshBounds N (gridNode T κ N) T (gridTau T κ N) (gridExponent κ)
      (Real.exp 1*κ*(T^(1/κ)/T)) ((1+Real.exp 1)^2) (Real.exp 1/2) 2 := by
  have κpos : 0 < κ := by linarith
  have k := (show 1 < κ by linarith)
  refine ⟨rfl,grid_end κpos N,strictMono_nat_of_lt_succ (grid_strict hT κpos N),?_,?_,?_,?_⟩
  · intro i _
    exact (grid_local_scaling hT (by linarith) N i).2
  · intro i _
    exact (grid_node_comparability hT k N i).2.2
  · intro i _
    have hr := (grid_step_ratio_bounds hT k N (i+1)).2.le
    exact div_le_div_of_nonneg_right hr (by norm_num)
  · intro i _
    have h := (grid_step_successor hT k N (i+1)).1
    change gridNode T κ N (i+2)-gridNode T κ N (i+1) ≤
      gridNode T κ N (i+3)-gridNode T κ N (i+2) at h
    unfold regK
    linarith

/-- Uniform startup and geometry constants for the temporal theorem.
The smallness condition is imposed on the actual greatest step. -/
theorem explicit_mesh_for_time_estimates {T κ : ℝ} (hT : 0 < T) (hκ : 4 ≤ κ) :
    ∃ Cδ ≥ 0, ∀ N : ℕ,
      let t := gridNode T κ N
      let τ := gridTau T κ N
      0 < τ ∧ t 1=t 2-t 1 ∧ (τ ≤ 1 → t 1 ≤ Cδ*τ^4) ∧
      MeshBounds N t T τ (gridExponent κ)
        (Real.exp 1*κ*(T^(1/κ)/T)) ((1+Real.exp 1)^2) (Real.exp 1/2) 2 := by
  let Cδ := (κ*(T^(1/κ)/T))^κ
  have κpos : 0 < κ := by linarith
  have Cpos : 0 ≤ Cδ := by dsimp [Cδ]; positivity
  refine ⟨Cδ,Cpos,?_⟩
  intro N
  have τpos : 0 < gridTau T κ N := grid_step_pos hT κpos N (N+1)
  refine ⟨τpos,?_,?_,explicit_mesh_bounds hT hκ N⟩
  · have h := grid_start T κ N
    simpa only [show gridNode T κ N 0=0 by rfl,sub_zero] using h.symm
  · intro τle
    have r := (grid_delta_scaling hT (by linarith : 2 ≤ κ) N).2
    have steps := Real.rpow_le_rpow_of_exponent_ge τpos τle hκ
    change gridDelta T κ N ≤ Cδ*(gridTau T κ N)^4
    exact r.trans (mul_le_mul_of_nonneg_left (by
      simpa only [show (4:ℝ)=((4:ℕ):ℝ) by norm_num,Real.rpow_natCast] using steps) Cpos)

/-- The exact-divergence case admits the critical fourth-power mesh. -/
theorem grid_exponent_closed {κ : ℝ} (hκ : 4 ≤ κ) :
    3/4 ≤ gridExponent κ ∧ gridExponent κ < 1 := by
  rcases hκ.eq_or_lt with rfl | hk
  · norm_num [gridExponent]
  · exact ⟨(grid_exponent_range hk).1.le, (grid_exponent_range hk).2⟩

end CNSAV
