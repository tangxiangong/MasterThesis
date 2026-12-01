import CNSAV.GalerkinSteps
import CNSAV.MeshBudget

/-! Localized error estimates and the energy-norm Crank–Nicolson closure. -/
namespace CNSAV
open scoped RealInnerProductSpace BigOperators

/-- For a positive step size `k` and viscosity `ν`, the weak CN equation with
mass embedding `J`, old and new energy-space errors `u,v`, and dual load bound
`F` bounds the new norm by the old norm plus `2 F / ν`. -/
theorem cn_resolvent_energy {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (J : H →L[ℝ] V)
    (u v : H) {F k ν : ℝ} (hF : 0 ≤ F) (hk : 0 < k) (hν : 0 < ν)
    (step : ∀ z, ⟪J (v-u),J z⟫ + k*ν/2*⟪v+u,z⟫ ≤ k*F*‖z‖) :
    ‖v‖ ≤ ‖u‖ + 2/ν*F := by
  have tested := step (v-u)
  rw [real_inner_self_eq_norm_sq,inner_sub_right,inner_add_left,inner_add_left,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_comm u v] at tested
  have dual := mul_le_mul_of_nonneg_left (norm_sub_le v u) (mul_nonneg hk.le hF)
  have sq : k*(ν/2*(‖v‖^2-‖u‖^2)) ≤ k*(F*(‖v‖+‖u‖)) := by
    nlinarith only [tested,sq_nonneg ‖J (v-u)‖,dual]
  have dif := (le_of_mul_le_mul_left sq hk)
  by_cases h : 0 < ‖v‖+‖u‖
  · have prod : (ν*(‖v‖-‖u‖))*(‖v‖+‖u‖) ≤ (2*F)*(‖v‖+‖u‖) := by linarith only [dif]
    have := le_of_mul_le_mul_right prod h
    rw [div_mul_eq_mul_div,← sub_le_iff_le_add',le_div_iff₀ hν]
    linarith only [this]
  · have := norm_nonneg v
    have := norm_nonneg u
    have := mul_nonneg (div_nonneg (by norm_num : (0:ℝ) ≤ 2) hν.le) hF
    linarith

/-- For `N` CN steps with the second startup node indexed by one, accumulate the weak load using
its unweighted residual budget `R` and counting budget `B τ`. The nonlinear
coefficient `C K` may depend on the past nodal bound `K`; the startup bound
`I`, exact bound `M` and residual budget are fixed before choosing `K`.
Returns a positive time threshold independent of the velocities and mesh. -/
theorem cn_nodal_closure {ν I M R B : ℝ} (hν : 0 < ν) (C : ℝ → ℝ) (hC : ∀ K, 0 ≤ C K) (hB : 0 ≤ B) :
    ∃ K : ℝ, ∃ τ₀ > 0, ∀ {H : Type} [NormedAddCommGroup H]
      (N : ℕ) (τ : ℝ) (ρ weight : ℕ → ℝ) (w U : ℕ → H),
      τ ≤ τ₀ → (∀ j ≤ 1, ‖U j‖ ≤ I) →
      ‖w 1-U 1‖ ≤ I → (∀ j ≤ N+1, ‖w j‖ ≤ M) →
      (∀ j ≤ N, ∑ i ∈ Finset.range j, ρ i ≤ R) →
      (∀ j ≤ N, ∑ i ∈ Finset.range j, weight i ≤ B*τ) →
      (∀ i < N, (∀ j ≤ i+1, ‖U j‖ ≤ K) →
        ‖w (i+2)-U (i+2)‖ ≤ ‖w (i+1)-U (i+1)‖+(2/ν)*(ρ i+C K*weight i)) →
      ∀ j ≤ N+1, ‖U j‖ ≤ K := by
  let L := 2/ν
  let K := max I (M+I+L*R+1)
  let D := L*(C K*B)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hD : 0 ≤ D := mul_nonneg hL (mul_nonneg (hC _) hB)
  refine ⟨K,1/(1+D),by positivity,?_⟩
  intro H _ N τ ρ weight w U small start err exactBound res count step
  let e := fun j => w j-U j
  have room : D*τ ≤ 1 := by
    have p : 0 < 1+D := by linarith
    have q := (le_div_iff₀ p).mp small
    by_cases ht : 0 ≤ τ
    · nlinarith only [ht,q]
    · exact (mul_nonpos_of_nonneg_of_nonpos hD (le_of_not_ge ht)).trans zero_le_one
  have accumulated (m : ℕ) (hm : m ≤ N) (past : ∀ i < m, ∀ j ≤ i+1, ‖U j‖ ≤ K) :
      ‖e (m+1)‖ ≤ I+L*(∑ i ∈ Finset.range m, (ρ i+C K*weight i)) := by
    induction m with
    | zero => simpa [e] using err
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have old := ih (by omega) (fun i hi => past i (by omega))
      have next := step m (by omega) (past m (by omega))
      change ‖e (m+2)‖ ≤ ‖e (m+1)‖+L*(ρ m+C K*weight m) at next
      linarith only [old,next]
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    by_cases early : j ≤ 1
    · exact (start j early).trans (le_max_left _ _)
    obtain ⟨m,rfl⟩ : ∃ m, j=m+2 := ⟨j-2,by omega⟩
    have hm : m+1 ≤ N := by omega
    have q := accumulated (m+1) hm (fun i hi l hl => ih l (by omega) (by omega))
    rw [Finset.sum_add_distrib,← Finset.mul_sum] at q
    have b := mul_le_mul_of_nonneg_left (add_le_add (res _ hm)
      (mul_le_mul_of_nonneg_left (count _ hm) (hC K))) hL
    have tri := norm_sub_le (w (m+2)) (e (m+2))
    simp only [e,sub_sub_cancel] at tri
    apply le_trans _ (le_max_right _ _)
    dsimp only [D] at room
    linarith only [tri,q,b,room,exactBound (m+2) hj]

end CNSAV
