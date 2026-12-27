import CNSAV.Band
import CNSAV.ExactTemporal
import CNSAV.MidpointTail

/-! Low-frequency bounds from the localized joint error and midpoint dissipation. -/

namespace CNSAV
open scoped BigOperators

variable {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

private theorem scaled_band_mass_le_energy (J : H ≃L[ℝ] V) {r : ℝ}
    (hr : 0 ≤ r) (band : StokesBand J r) (v : V) :
    Real.sqrt r*‖band.P v‖ ≤ ‖J.symm v‖ := by
  apply le_trans _ (band.energy v)
  apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (norm_nonneg _)).mp
  rw [mul_pow, Real.sq_sqrt hr]
  exact band.lower v

private theorem low_band_midpoint_telescoping (J : H ≃L[ℝ] V) (v : ℕ → V) {r : ℝ}
    (hr : 0 ≤ r) (band : StokesBand J r) {a m : ℕ} (ham : a ≤ m) :
    Real.sqrt r*‖band.P (v (m+1))‖ ≤
      Real.sqrt r*‖band.P (v (a+1))‖ + 2*∑ i ∈ Finset.Ico a m, ‖J.symm (midpoint v i)‖ := by
  induction m, ham using Nat.le_induction with
  | base => simp
  | succ m ham ih =>
    have update : v (m+1+1) = (2:ℝ) • midpoint v m - v (m+1) := by
      simp only [midpoint,stage,smul_add,smul_smul]
      norm_num
    have step : ‖band.P (v (m+1+1))‖ ≤
        2*‖band.P (midpoint v m)‖+‖band.P (v (m+1))‖ := by
      rw [update,map_sub,map_smul]
      simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
        using norm_sub_le ((2:ℝ) • band.P (midpoint v m)) (band.P (v (m+1)))
    have current := mul_le_mul_of_nonneg_left step (Real.sqrt_nonneg r)
    have mid := scaled_band_mass_le_energy J hr band (midpoint v m)
    rw [Finset.sum_Ico_succ_top ham]
    rw [mul_add, ← mul_assoc (Real.sqrt r) 2, mul_comm (Real.sqrt r) 2, mul_assoc 2 (Real.sqrt r)] at current
    linarith only [current, ih, mid]

set_option maxHeartbeats 1100000 in
/-- A low Stokes band is controlled by the localized mass error up to time
`2/r` and the accumulated midpoint errors after that time. This bounds its
scaled mass norm by a positive power of the ratio of the first step to the
band time scale. The constant is independent of the spatial space and grid. -/
theorem low_band_error {T α G D R P g V₀ S₀ M γ : ℝ}
    (hT : 0 < T) (ar : 3/4 ≤ α ∧ α < 1) (hg : 0 < g) (hM : 0 ≤ M) (hγ : 0 ≤ γ) :
    ∃ C ≥ 0, ∀ {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      (N : ℕ) (t : ℕ → ℝ) (τ : ℝ) (J : H ≃L[ℝ] V) (w : ℝ → H)
      (U : ℕ → V) (S : ℕ → ℝ) (r : ℝ) (band : StokesBand J r),
      TwoSidedMesh N t T τ α G D R P g V₀ S₀ →
      (∀ i ≤ N+2, jointEnergy J w t γ U S i ≤ M*τ^4*(min 1 (t i))^(4*α-3)) →
      (∀ m ≤ N+2, prefixDissipation m J w t 1 γ U S ≤ M*τ^4*(min 1 (t m))^(4*α-3)) →
      0 < r → r*t 1 ≤ 1 → ∀ i, 0 < i → i ≤ N+2 →
      Real.sqrt r*‖band.P (J (w (t i))-U i)‖ ≤ C*(r*t 1)^(1-α) := by
  obtain ⟨L,hL,tail⟩ := midpoint_tail (G := G) (D := D) (R := R) (P := P)
    (V₀ := V₀) (S₀ := S₀) hT ar hg hM
  let b := 1-α
  let μ := 2*α-3/2
  let A := |S₀| * (2:ℝ)^b
  let d := max 1 D
  let C₁ := Real.sqrt M * A^2 * (2:ℝ)^μ
  let C₂ := 2*L*A*d^b
  have hb : 0 ≤ b := by dsimp [b]; linarith only [ar.2]
  have hm : 0 ≤ μ := by dsimp [μ]; linarith only [ar.1]
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hd : 0 < d := zero_lt_one.trans_le (le_max_left _ _)
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  refine ⟨C₁+C₂, add_nonneg hC₁ hC₂, ?_⟩
  intro H V _ _ _ _ _ _ N t τ J w U S r band mesh mass diss hr hlow i hi hiN
  let e := fun n => J (w (t n))-U n
  let v := fun n => e (n+1)
  let y := fun j => ‖J.symm (midpoint v j)‖
  let δ := t 1
  have tpos {n : ℕ} (hn : 0 < n) : 0 < t n := by
    rw [← mesh.zero]
    exact mesh.increasing hn
  have hδ : 0 < δ := tpos (by decide)
  have ht₂ : t 2 = 2*δ := by dsimp [δ]; linarith only [mesh.equal_start]
  have hτ := mesh.tau_pos
  have hx := mul_pos hr hδ
  have xlow : r*δ ≤ 1 := hlow
  have cutoff : t 2 ≤ 2/r := by
    rw [ht₂]
    apply (le_div_iff₀ hr).mpr
    nlinarith only [xlow]
  have tau_bd : τ ≤ A*δ^b := by
    have raw := mesh.start_lower
    change τ ≤ S₀*(t 2)^b at raw
    rw [ht₂,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hδ.le] at raw
    apply raw.trans
    dsimp only [A]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (le_abs_self S₀)
      (show 0 ≤ (2:ℝ)^b*δ^b by positivity)
  have scaled_mass {n : ℕ} (hn : 0 < n) (hN : n ≤ N+2) (ht : t n ≤ 2/r) :
      Real.sqrt r * ‖band.P (e n)‖ ≤ C₁*(r*δ)^b := by
    have hs : 0 ≤ min 1 (t n) := le_min zero_le_one (tpos hn).le
    have sq_sigma : ((min 1 (t n))^μ)^2=(min 1 (t n))^(4*α-3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs]
      congr 1
      dsimp [μ]
      ring
    have unprojected : ‖e n‖ ≤ Real.sqrt M*τ^2*(min 1 (t n))^μ := by
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [mul_pow,mul_pow,Real.sq_sqrt hM,sq_sigma,show (τ^2)^2=τ^4 by ring]
      exact (le_add_of_nonneg_right (sq_nonneg (Real.exp (-γ*t n)-S n))).trans (mass n hN)
    have power := Real.rpow_le_rpow hs ((min_le_right _ _).trans ht) hm
    have scale_id : Real.sqrt r*(2/r)^μ = (2:ℝ)^μ*r^(2*b) := by
      rw [Real.sqrt_eq_rpow,Real.div_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le,div_eq_mul_inv ((2:ℝ)^μ) (r^μ),
        ← Real.rpow_neg hr.le μ]
      calc
        _ = (2:ℝ)^μ*(r^(1/2 : ℝ)*r^(-μ)) := by ring
        _ = _ := by
          rw [← Real.rpow_add hr, show (1/2 : ℝ) + -μ = 2*b by dsimp [b,μ]; ring]
    have δpow : (δ^b)^2=δ^(2*b) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul hδ.le]
      congr 1
      push_cast
      ring
    apply (mul_le_mul_of_nonneg_left ((band.mass _).trans unprojected) (Real.sqrt_nonneg _)).trans
    calc
      _ ≤ Real.sqrt r * (Real.sqrt M*τ^2*(2/r)^μ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left power (by positivity)) (Real.sqrt_nonneg _)
      _ = (Real.sqrt M*τ^2)*((2:ℝ)^μ*r^(2*b)) := by rw [← scale_id]; ring
      _ ≤ (Real.sqrt M*(A*δ^b)^2)*((2:ℝ)^μ*r^(2*b)) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hτ.le tau_bd 2) (Real.sqrt_nonneg _)) (by positivity)
      _ = C₁*(r*δ)^(2*b) := by
        rw [Real.mul_rpow hr.le hδ.le,mul_pow,δpow]
        dsimp only [C₁]
        ring
      _ ≤ C₁*(r*δ)^b := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hx xlow (by linarith only [hb])) hC₁
  by_cases early : t i ≤ 2/r
  · apply (scaled_mass hi hiN early).trans
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₂) (Real.rpow_nonneg hx.le _)
  have hi₂ : 2 ≤ i := by
    by_contra! h
    exact early ((mesh.increasing.monotone h.le).trans cutoff)
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, i=m+2 := ⟨i-2, by omega⟩
  have hmN : m ≤ N := by omega
  let eligible := (Finset.range (m+1)).filter (fun j => t (j+2) ≤ 2/r)
  have start_mem : 0 ∈ eligible := by simp [eligible,cutoff]
  let a := eligible.max' ⟨0,start_mem⟩
  have ha : a ∈ eligible := eligible.max'_mem ⟨0,start_mem⟩
  have ha_bd : a ≤ m ∧ t (a+2) ≤ 2/r := by
    simpa [eligible,Nat.lt_succ_iff] using ha
  have ham : a < m := by
    by_contra! h
    have eq : a=m := le_antisymm ha_bd.1 h
    exact early (eq ▸ ha_bd.2)
  have after : 2/r < t (a+3) := by
    by_contra! h
    have hmem : a+1 ∈ eligible := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),by simpa [Nat.add_assoc] using h⟩
    have largest := eligible.le_max' (a+1) hmem
    change a+1 ≤ a at largest
    omega
  have tail_start : 1/(r*d) ≤ t (a+2) := by
    have compare := mesh.nodes a (ham.trans_le hmN)
    have bound := mul_le_mul (le_max_right 1 D)
      (mesh.increasing.monotone (show a+1 ≤ a+2 by omega)) (tpos (by omega : 0 < a+1)).le hd.le
    have gt := (div_lt_iff₀ hr).mp (after.trans_le (compare.trans bound))
    apply (div_le_iff₀ (mul_pos hr hd)).mpr
    nlinarith only [gt]
  have budget (j : ℕ) (hj : j ≤ m) :
      ∑ k ∈ Finset.range j, regK t k*(y k)^2 ≤ M*τ^4*(min 1 (t (j+2)))^(4*α-3) := by
    have hdiss := diss (j+2) (by omega)
    change errorDissipation j J w t 1 γ U S ≤ _ at hdiss
    apply le_trans _ hdiss
    simp only [errorDissipation,y,v,e,one_mul]
    apply le_trans _ (le_add_of_nonneg_left (by positivity : 0 ≤
      t 1*(‖J.symm (J (w (t 1))-U 1)‖^2+γ*(Real.exp (-γ*t 1)-S 1)^2)+
      t 1*(‖J.symm (J (w (t 2))-U 2)‖^2+γ*(Real.exp (-γ*t 2)-S 2)^2)))
    apply Finset.sum_le_sum
    intro k _
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hγ (sq_nonneg _)))
      (sub_nonneg.mpr (mesh.increasing.monotone (by omega)))
  have late := tail N t τ y m mesh hτ hmN (fun _ => norm_nonneg _) budget a ha_bd.1
  have power := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1/(r*d))
    tail_start (by linarith only [ar.2] : α-1 ≤ 0)
  have band_time : (1/(r*d))^(α-1) = r^b*d^b := by
    rw [show α-1 = -b by dsimp [b]; ring,one_div,Real.inv_rpow (mul_pos hr hd).le,
      Real.rpow_neg (mul_pos hr hd).le,inv_inv, Real.mul_rpow hr.le hd.le]
  have tail_bd : 2*(∑ k ∈ Finset.Ico a m, y k) ≤ C₂*(r*δ)^b := by
    calc
      _ ≤ 2*(L*τ*(t (a+2))^(α-1)) := mul_le_mul_of_nonneg_left late (by norm_num)
      _ ≤ 2*(L*τ*(1/(r*d))^(α-1)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left power (mul_nonneg hL hτ.le)) (by norm_num)
      _ ≤ 2*(L*(A*δ^b)*(r^b*d^b)) := by
        rw [band_time]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left tau_bd hL) (by positivity)) (by norm_num)
      _ = C₂*(r*δ)^b := by rw [Real.mul_rpow hr.le hδ.le]; dsimp only [C₂]; ring
  calc
    _ ≤ Real.sqrt r*‖band.P (e (a+2))‖+2*(∑ j ∈ Finset.Ico a m, y j) := by
      simpa only [v,e,y,show ∀ j : ℕ, j+1+1=j+2 by intro j; omega] using
        low_band_midpoint_telescoping J v hr.le band ha_bd.1
    _ ≤ C₁*(r*δ)^b+C₂*(r*δ)^b := add_le_add (scaled_mass (by omega) (by omega) ha_bd.2) tail_bd
    _ = _ := by change _ = (C₁+C₂)*(r*δ)^b; ring

end CNSAV
