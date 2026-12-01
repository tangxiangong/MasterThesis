import CNSAV.MixedHistory
import CNSAV.FiniteElementTheorem

/-! Stokes and time-difference bounds from the full numerical history. -/
namespace CNSAV
open scoped RealInnerProductSpace BigOperators

/-- The full history `Γ` includes both BE loads and every extrapolated
CN load. For initial energy caps `E₀,H₀`, ratio cap `R`, and a spatial
load estimate with multiplier `m`, both the nodal energies and the
summed strong norms grow at most exponentially in `Γ`. -/
theorem full_history_stability {T ν γ E₀ H₀ R : ℝ}
    (hT : 0 ≤ T) (hν : 0 < ν) (hγ : 0 ≤ γ) (he : 0 ≤ E₀) (hh : 0 ≤ H₀) (hR : 0 ≤ R) :
    ∃ C₀ ≥ 0, ∃ C₁ ≥ 0, ∀ {H V : Type}
      [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      (N : ℕ) (t : ℕ → ℝ) (J : H ≃L[ℝ] V) (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H)
      (U : ℕ → V) (S : ℕ → ℝ) (u₀ : V) (m : V → ℝ),
      let Γ := ∑ i ∈ Finset.range (N+2), stepSize t i*(m (history t U i))^2
      t 0=0 → t (N+2)=T → StrictMono t → (∀ i < N, regRatio t i/2 ≤ R) →
      ‖u₀‖^2+1 ≤ E₀ → ‖J.symm u₀‖^2 ≤ H₀ →
      (∀ v, ‖convectionOperator J b v v‖ ≤ m v*‖J.symm v‖) →
      Trajectory (N+2) t ν γ u₀ (fun u v => stiffnessForm J u v) (fun a z q => convectionForm J b a z q) U S →
      ∀ j ≤ N+2, ‖J.symm (U j)‖^2+(S j)^2+strongSum (N+2) t J U S ≤ C₀*Real.exp (C₁*Γ) := by
  obtain ⟨B,hB,est⟩ := strong_sums_linear_load T ν γ E₀ H₀ hT hν hγ hh
  let F := Real.exp (γ*T)*Real.sqrt E₀
  let r := 1+2*R
  let c := F^2/ν*r^2
  let C := H₀+E₀+B*(1+r^2*H₀)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  refine ⟨C,by dsimp [C]; positivity,c+1,by positivity,?_⟩
  intro H V _ _ _ _ _ _ N t J b U S u₀ m Γ zero last mono ratio init initH load sol
  let k := stepSize t
  let Y := history t U
  let a := fun i => k i*(m (Y i))^2
  let hist := fun j => ∑ i ∈ Finset.range j,a i
  let env := fun j => H₀*Real.exp (c*hist j)
  let E := fun j => ‖J.symm (U j)‖^2
  have hk i : 0 ≤ k i := sub_nonneg.mpr (mono.monotone (Nat.le_succ i))
  have ha i : 0 ≤ a i := mul_nonneg (hk i) (sq_nonneg _)
  have grow : Monotone hist := monotone_nat_of_le_succ (fun i => by
    dsimp [hist]; rw [Finset.sum_range_succ]; linarith [ha i])
  have envMono : Monotone env := fun _ _ h => mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (grow h) hc)) hh
  have env0 j : 0 ≤ env j := mul_nonneg hh (Real.exp_pos _).le
  have past i (hi : i < N+2) (nodes : ∀ j ≤ i, E j ≤ env i) : ‖J.symm (Y i)‖^2 ≤ r^2*env i := by
    have n j (hj : j ≤ i) := (Real.le_sqrt (norm_nonneg (J.symm (U j))) (env0 i)).mpr (nodes j hj)
    have y : ‖J.symm (Y i)‖ ≤ r*Real.sqrt (env i) := by
      by_cases start : i < 2
      · change ‖J.symm (history t U i)‖ ≤ _
        rw [history,if_pos start]
        exact (n i le_rfl).trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) (by dsimp [r]; linarith))
      obtain ⟨j,rfl⟩ : ∃ j, i=j+2 := ⟨i-2,by omega⟩
      simp only [Y,history,if_neg start,map_sub,map_smul]
      have rp : 0 ≤ regRatio t j/2 := div_nonneg (div_nonneg (hk (j+2)) (hk (j+1))) (by norm_num)
      exact predictor_norm _ _ rp (ratio j (by omega)) (Real.sqrt_nonneg _) (n _ (by omega)) (n _ (by omega))
    have sq := pow_le_pow_left₀ (norm_nonneg _) y 2
    rwa [mul_pow,Real.sq_sqrt (env0 i)] at sq
  have loadSq i : ‖stepLoad J b t U i‖^2 ≤ (m (Y i))^2*‖J.symm (Y i)‖^2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (load (Y i)) 2
  have stageS := stage_bounds (N+2) t ν γ u₀ _ _ U S E₀ sol hν.le hγ
    (fun v => (stiffnessForm_norm J v).symm ▸ sq_nonneg _) init
  have nodal j (hj : j ≤ N+2) : E j ≤ env j := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      cases j with
      | zero => simpa [E,env,hist,sol.initialU] using initH
      | succ i =>
        have hi : i < N+2 := by omega
        have old := ih i (by omega) hi.le
        have y := past i hi (fun j hj => (ih j (by omega) (by omega)).trans (envMono hj))
        have upd := (strong_step J b (Y i) (U (i+1)) (U i) (S (i+1)) (S i)
          (theta i) (k i) ν γ (beta γ t i) (sol.weak_step i hi)).1
        have step := stokes_test (stokesOperator J).toLinearMap (hk i) hν (step_weights i).2.2
          (fun v => (stokesOperator_energy J v).symm ▸ sq_nonneg _) (stokesOperator_symmetric J)
          rfl upd
        have betaBd : |beta γ t i| ≤ Real.exp (γ*T) := by
          rw [beta,abs_of_pos (Real.exp_pos _)]; apply Real.exp_le_exp.mpr
          apply mul_le_mul_of_nonneg_left _ hγ
          have lo := (mono.monotone hi.le).trans_eq last
          have up := (mono.monotone (Nat.succ_le_of_lt hi)).trans_eq last
          split <;> linarith
        have factor : |beta γ t i*stepScalar S i| ≤ F := by
          rw [abs_mul]; exact mul_le_mul betaBd (stageS i hi).2 (abs_nonneg _) (Real.exp_pos _).le
        change ⟪stokesOperator J (U (i+1)),U (i+1)⟫-⟪stokesOperator J (U i),U i⟫+_ ≤ _ at step
        rw [stokesOperator_energy,stokesOperator_energy] at step
        change E (i+1)-E i+ν*k i*‖stokesOperator J (stepVelocity U i)‖^2 ≤
          k i/ν*‖(beta γ t i*stepScalar S i) • stepLoad J b t U i‖^2 at step
        rw [norm_smul,Real.norm_eq_abs,mul_pow] at step
        have force := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) factor 2)
          ((loadSq i).trans (mul_le_mul_of_nonneg_left y (sq_nonneg _))) (sq_nonneg _) (sq_nonneg _)
        have one : E (i+1) ≤ (1+c*a i)*env i := by
          have f := mul_le_mul_of_nonneg_left force (div_nonneg (hk i) hν.le)
          dsimp only [c,a]; simp only [div_eq_mul_inv] at f step ⊢
          linarith only [old,step,f,
            mul_nonneg (mul_nonneg hν.le (hk i)) (sq_nonneg ‖stokesOperator J (stepVelocity U i)‖)]
        apply one.trans
        dsimp only [env,hist]
        rw [Finset.sum_range_succ,mul_add c,Real.exp_add]
        have expBd := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (c*a i)) (env0 i)
        dsimp only [env,hist] at expBd
        linarith only [expBd]
  have gamma0 : 0 ≤ Γ := Finset.sum_nonneg (fun i _ => ha i)
  have uniform j (hj : j ≤ N+2) := (nodal j hj).trans (envMono hj)
  let L := Γ*(r^2*env (N+2))
  have l0 : 0 ≤ L := mul_nonneg gamma0 (mul_nonneg (sq_nonneg _) (env0 _))
  have sumLoad : (∑ i ∈ Finset.range (N+2), k i*‖stepLoad J b t U i‖^2) ≤ L := by
    rw [show L=(∑ i ∈ Finset.range (N+2), a i)*(r^2*env (N+2)) from rfl,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have bound := (past i (Finset.mem_range.mp hi) (fun j hj => (nodal j (by
      have := Finset.mem_range.mp hi; omega)).trans (envMono hj))).trans
      (mul_le_mul_of_nonneg_left (envMono (Finset.mem_range.mp hi).le) (sq_nonneg _))
    have res := mul_le_mul_of_nonneg_left ((loadSq i).trans (mul_le_mul_of_nonneg_left bound (sq_nonneg _))) (hk i)
    dsimp only [a]; linarith only [res]
  have strong := est (N+2) t J b U S u₀ L l0 zero last mono init initH sol sumLoad
  change strongSum (N+2) t J U S ≤ B*(1+L) at strong
  intro j hj
  have scalar := (trajectory_stability sol hν.le hγ (fun v => (stiffnessForm_norm J v).symm ▸ sq_nonneg _) j hj).trans init
  have u := uniform j hj
  change E j ≤ H₀*Real.exp (c*Γ) at u
  have factor : 1 ≤ Real.exp ((c+1)*Γ) := Real.one_le_exp_iff.mpr (mul_nonneg (by positivity) gamma0)
  have ec : Real.exp (c*Γ) ≤ Real.exp ((c+1)*Γ) := Real.exp_le_exp.mpr (by linarith)
  have eg : Γ*Real.exp (c*Γ) ≤ Real.exp ((c+1)*Γ) := by
    rw [add_mul,one_mul,Real.exp_add]
    exact (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp Γ] : Γ ≤ Real.exp Γ) (Real.exp_pos _).le).trans_eq (mul_comm _ _)
  change strongSum (N+2) t J U S ≤ B*(1+Γ*(r^2*(H₀*Real.exp (c*Γ)))) at strong
  change E j+(S j)^2+_ ≤ C*_
  dsimp only [C]
  linarith only [u,strong,scalar,sq_nonneg ‖U j‖,mul_le_mul_of_nonneg_left ec hh,
    mul_le_mul_of_nonneg_left factor he,mul_le_mul_of_nonneg_left factor hB,
    mul_le_mul_of_nonneg_left eg (mul_nonneg (mul_nonneg hB (sq_nonneg r)) hh)]

end CNSAV
