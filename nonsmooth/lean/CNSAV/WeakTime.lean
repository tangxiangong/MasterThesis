import CNSAV.StrongTrajectory
import CNSAV.PredictorBounds

/-! Numerical history and weak time differences from uniform nodal energy norms. -/
namespace CNSAV
open scoped BigOperators RealInnerProductSpace

/-- For an actual BE–CN–SAV trajectory on the graded mesh, a nodal
energy norm bound `K`, initial mass-energy bound `M`, and trilinear
continuity constant `L` control the extrapolated history and both time
differences. Velocities are tested in the discrete dual norm. -/
theorem history_and_weak_time {H V : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {N t T τ α G D R P} (mesh : MeshBounds N t T τ α G D R P)
    (J : H ≃L[ℝ] V) (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H)
    {U : ℕ → V} {S : ℕ → ℝ} {u₀ : V} {ν γ K M L : ℝ}
    (hν : 0 ≤ ν) (hγ : 0 ≤ γ) (hK : 0 ≤ K) (hR : 0 ≤ R) (hL : 0 ≤ L)
    (sol : Trajectory (N+2) t ν γ u₀ (fun a z => stiffnessForm J a z)
      (fun a v z => convectionForm J b a v z) U S)
    (initial : ‖u₀‖^2+1 ≤ M) (nodes : ∀ i ≤ N+2, ‖J.symm (U i)‖ ≤ K)
    (conv : ∀ u v, ‖b u v‖ ≤ L*‖u‖*‖v‖) :
    let Y := (1+2*R)*K
    let F := Real.exp (γ*T)
    let Z := Real.sqrt M
    (∑ i ∈ Finset.range N, regK t i*‖J.symm (history t U (i+2))‖^2) ≤ T*Y^2 ∧
    ∀ i < N+2, ‖massDual J ((1/stepSize t i) • (U (i+1)-U i))‖+
      |(S (i+1)-S i)/stepSize t i| ≤ ν*K+F*Z*(L*Y^2)+γ*Z+F*(L*Y^2)*K := by
  intro Y F Z
  have hist i (hi : i < N+2) : ‖J.symm (history t U i)‖ ≤ Y := by
    by_cases start : i < 2
    · rw [history,if_pos start]
      exact (nodes i hi.le).trans (by dsimp [Y]; nlinarith only [mul_nonneg hR hK])
    obtain ⟨j,rfl⟩ : ∃ j, i=j+2 := ⟨i-2,by omega⟩
    simp only [history,if_neg start,map_sub,map_smul]
    have r0 : 0 ≤ regRatio t j/2 := by
      apply div_nonneg _ (by norm_num)
      apply div_nonneg <;> apply sub_nonneg.mpr <;> exact mesh.increasing.monotone (by omega)
    exact predictor_norm _ _ r0 (mesh.ratio j (by omega)) hK (nodes _ (by omega)) (nodes _ (by omega))
  have kpos i : 0 < stepSize t i := sub_pos.mpr (mesh.increasing (Nat.lt_succ_self _))
  have stageS := stage_bounds (N+2) t ν γ u₀ _ _ U S M sol hν hγ
    (fun v => (stiffnessForm_norm J v).symm ▸ sq_nonneg _) initial
  constructor
  · have sum (j : ℕ) : ∑ i ∈ Finset.range j, regK t i=t (j+2)-t 2 := by
      induction j with
      | zero => simp
      | succ j ih => rw [Finset.sum_range_succ,ih]; unfold regK; ring
    have bound := Finset.sum_le_sum (s := Finset.range N) (fun i hi =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hist (i+2) (by
        have := Finset.mem_range.mp hi; omega)) 2) (kpos (i+2)).le)
    rw [← Finset.sum_mul] at bound
    apply bound.trans
    change (∑ i ∈ Finset.range N, regK t i)*Y^2 ≤ T*Y^2
    rw [sum,mesh.endTime]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ (by rw [← mesh.zero]; exact mesh.increasing.monotone (by omega)))
      (sq_nonneg _)
  · intro i hi
    let Q := stepVelocity U i
    let A := stepScalar S i
    let X := history t U i
    let k := stepSize t i
    let β := beta γ t i
    have kp : 0 < k := kpos i
    have f0 : 0 ≤ F := (Real.exp_pos _).le
    have s0 : 0 ≤ Z := Real.sqrt_nonneg _
    have l0 : 0 ≤ L*Y^2 := mul_nonneg hL (sq_nonneg _)
    have fbd : |β| ≤ F := by
      dsimp [β,beta,F]; rw [abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr; apply mul_le_mul_of_nonneg_left _ hγ
      have h₁ := (mesh.increasing.monotone hi.le).trans_eq mesh.endTime
      have h₂ := (mesh.increasing.monotone (Nat.succ_le_of_lt hi)).trans_eq mesh.endTime
      split <;> linarith
    have qbd : ‖J.symm Q‖ ≤ K := by
      obtain ⟨θ,θ',_⟩ := step_weights i
      dsimp [Q,stepVelocity,stage]; rw [map_add,map_smul,map_smul]
      apply (norm_add_le _ _).trans
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg θ,
        abs_of_nonneg (sub_nonneg.mpr θ')]
      nlinarith only [mul_le_mul_of_nonneg_left (nodes _ (by omega : i+1 ≤ N+2)) θ,
        mul_le_mul_of_nonneg_left (nodes _ hi.le) (sub_nonneg.mpr θ')]
    have load : ‖b (J.symm X) (J.symm X)‖ ≤ L*Y^2 := by
      nlinarith only [conv (J.symm X) (J.symm X),mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hist i hi) 2) hL]
    have sb : |A| ≤ Z := (stageS i hi).2
    have test (z : H) : |b (J.symm X) (J.symm X) z| ≤ L*Y^2*‖z‖ :=
      ((b _ _).le_opNorm _).trans (mul_le_mul_of_nonneg_right load (norm_nonneg _))
    have vRate : ‖massDual J ((1/k) • (U (i+1)-U i))‖ ≤ ν*K+F*Z*(L*Y^2) := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro z
      have mom := (sol.weak_step i hi).momentum (J z)
      change ⟪U (i+1)-U i,J z⟫+k*ν*⟪J.symm Q,J.symm (J z)⟫+
        k*β*A*b (J.symm X) (J.symm X) (J.symm (J z))=0 at mom
      rw [ContinuousLinearEquiv.symm_apply_apply] at mom
      have eqn : massDual J ((1/k) • (U (i+1)-U i)) z=
          -(ν*⟪J.symm Q,z⟫+β*A*b (J.symm X) (J.symm X) z) := by
        rw [test_massDual,real_inner_smul_left]; field_simp [kp.ne']; linarith only [mom]
      rw [Real.norm_eq_abs,eqn,abs_neg]
      apply (abs_add_le _ _).trans
      simp only [abs_mul,abs_of_nonneg hν]
      have h := (abs_real_inner_le_norm (J.symm Q) z).trans (mul_le_mul_of_nonneg_right qbd (norm_nonneg _))
      nlinarith only [mul_le_mul_of_nonneg_left h hν,mul_le_mul (mul_le_mul fbd sb (abs_nonneg _) f0)
        (test z) (abs_nonneg _) (mul_nonneg f0 s0)]
    have scalar := (sol.weak_step i hi).scalar
    change S (i+1)-S i+k*γ*A=k*β*b (J.symm X) (J.symm X) (J.symm Q) at scalar
    have eqn : (S (i+1)-S i)/k=β*b (J.symm X) (J.symm X) (J.symm Q)-γ*A := by
      apply (div_eq_iff kp.ne').mpr; linarith only [scalar]
    rw [eqn]
    have ab := abs_sub (β*b (J.symm X) (J.symm X) (J.symm Q)) (γ*A)
    simp only [abs_mul,abs_of_nonneg hγ] at ab
    have sc := mul_le_mul fbd ((test _).trans (mul_le_mul_of_nonneg_left qbd l0)) (abs_nonneg _) f0
    linarith only [vRate,ab,sc,mul_le_mul_of_nonneg_left sb hγ]

end CNSAV
