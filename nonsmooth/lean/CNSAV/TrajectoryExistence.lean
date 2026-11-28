import CNSAV.GalerkinSteps

/-! From the mixed Stokes stage solves to actual endpoint trajectories. -/
namespace CNSAV
open scoped RealInnerProductSpace
variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Affine bijection from the endpoint pair to the stage pair. -/
noncomputable def stageEquiv (θ : ℝ) (hθ : θ ≠ 0) (old : V) (prev : ℝ) : V × ℝ ≃ V × ℝ where
  toFun p := (stage θ p.1 old,θ*p.2+(1-θ)*prev)
  invFun q := (θ⁻¹ • (q.1-(1-θ) • old),θ⁻¹*(q.2-(1-θ)*prev))
  left_inv p := by
    ext <;> dsimp [stage]
    · rw [add_sub_cancel_right,smul_smul,inv_mul_cancel₀ hθ,one_smul]
    · field_simp; ring
  right_inv q := by
    ext <;> dsimp [stage]
    · rw [smul_smul,mul_inv_cancel₀ hθ,one_smul,sub_add_cancel]
    · field_simp; ring

/-- Positive steps produce a unique endpoint of the *weak* FE system. -/
theorem unique_weak_endpoint [FiniteDimensional ℝ V] (J : H ≃L[ℝ] V)
    (B : H →L[ℝ] H →L[ℝ] StrongDual ℝ H) (Y old : V) (prev θ k ν γ β : ℝ)
    (hθ : 0 < θ) (hk : 0 < k) (hν : 0 ≤ ν) (hγ : 0 ≤ γ) :
    ∃! p : V × ℝ, Step θ k ν γ β (fun a z => stiffnessForm J a z)
      (convectionForm J B Y Y) p.1 old p.2 prev := by
  let A := stokesOperator J
  let G := convectionOperator J B Y Y
  let L : V →ₗ[ℝ] V := LinearMap.id+(θ*k*ν) • A.toLinearMap
  let eqv := stageEquiv θ hθ.ne' old prev
  let P := fun q : V × ℝ => L q.1+(θ*k*β*q.2) • G=old ∧
    q.2-prev+θ*k*γ*q.2=θ*k*β*⟪G,q.1⟫
  have pos v : 0 ≤ ⟪A v,v⟫ := (stokesOperator_energy J v).symm ▸ sq_nonneg _
  obtain ⟨q,hq,uniq⟩ := unique_stage A.toLinearMap G old (θ*k) ν γ β prev (mul_nonneg hθ.le hk.le) hν hγ pos
  change P q at hq
  have iff (p : V × ℝ) : Step θ k ν γ β (fun a z => stiffnessForm J a z)
      (convectionForm J B Y Y) p.1 old p.2 prev ↔ P (eqv p) := by
    let Q := stage θ p.1 old
    let Z := θ*p.2+(1-θ)*prev
    change _ ↔ Q+(θ*k*ν) • A Q+(θ*k*β*Z) • G=old ∧ Z-prev+θ*k*γ*Z=θ*k*β*⟪G,Q⟫
    constructor
    · intro step
      obtain ⟨v,s⟩ := strong_step J B Y p.1 old p.2 prev θ k ν γ β step
      change p.1-old+k • (ν • A Q+(β*Z) • G)=0 at v
      change p.2-prev=k*(-γ*Z+β*⟪G,Q⟫) at s
      constructor
      · have diff : Q-old=θ • (p.1-old) := by dsimp [Q,stage]; module
        apply eq_of_sub_eq_zero
        calc
          _ = (Q-old)+(θ*k*ν) • A Q+(θ*k*β*Z) • G := by abel
          _ = θ • (p.1-old+k • (ν • A Q+(β*Z) • G)) := by rw [diff]; module
          _ = 0 := by rw [v,smul_zero]
      · have diff : Z-prev=θ*(p.2-prev) := by dsimp [Z]; ring
        rw [diff,s]; ring
    · rintro ⟨v,s⟩
      constructor
      · intro z
        have eq := congrArg (fun x : V => ⟪x,z⟫) v
        simp only [inner_add_left,real_inner_smul_left] at eq
        have m : ⟪Q,z⟫=θ*⟪p.1,z⟫+(1-θ)*⟪old,z⟫ := by
          simp only [Q,stage,inner_add_left,real_inner_smul_left]
        have a := test_stokesOperator J Q z
        have g := test_convectionOperator J B Y Y z
        change ⟪A Q,z⟫=stiffnessForm J Q z at a
        change ⟪G,z⟫=convectionForm J B Y Y z at g
        rw [a,g,m] at eq
        apply (mul_eq_zero.mp (show θ*(⟪p.1-old,z⟫+k*ν*stiffnessForm J Q z+
          k*β*Z*convectionForm J B Y Y z)=0 by rw [inner_sub_left]; linarith only [eq])).resolve_left hθ.ne'
      · change p.2-prev+k*γ*Z=k*β*convectionForm J B Y Y Q
        have g : ⟪G,Q⟫=convectionForm J B Y Y Q := test_convectionOperator J B Y Y Q
        rw [g] at s
        have diff : Z-prev=θ*(p.2-prev) := by dsimp [Z]; ring
        rw [diff] at s
        apply (mul_left_cancel₀ hθ.ne')
        linarith only [s]
  refine ⟨eqv.symm q,(iff _).mpr (by rw [eqv.apply_symm_apply]; exact hq),?_⟩
  intro p hp
  apply eqv.injective
  rw [eqv.apply_symm_apply]
  exact uniq _ ((iff p).mp hp)

/-- Recursively construct the numerical sequence from the prescribed
projected initial vector. Any other solution agrees through the final
node, independently of the arbitrary extension of its arrays past N. -/
theorem trajectory_exists_unique [FiniteDimensional ℝ V] (J : H ≃L[ℝ] V)
    (B : H →L[ℝ] H →L[ℝ] StrongDual ℝ H) (N : ℕ) (t : ℕ → ℝ) (inc : StrictMono t)
    (ν γ : ℝ) (hν : 0 ≤ ν) (hγ : 0 ≤ γ) (u₀ : V) :
    ∃ (U : ℕ → V) (S : ℕ → ℝ),
      Trajectory N t ν γ u₀ (fun a z => stiffnessForm J a z) (fun a b z => convectionForm J B a b z) U S ∧
      ∀ U' S',Trajectory N t ν γ u₀ (fun a z => stiffnessForm J a z)
        (fun a b z => convectionForm J B a b z) U' S' →
        ∀ n ≤ N, U' n=U n ∧ S' n=S n := by
  classical
  let predict := fun (n : ℕ) (a b : V × ℝ) =>
    if n<2 then b.1 else
      let r := (t (n+1)-t n)/(t n-t (n-1))
      (1+r/2) • b.1-(r/2) • a.1
  have θpos n : 0 < theta n := by unfold theta; split <;> norm_num
  have kp n : 0 < t (n+1)-t n := sub_pos.mpr (inc (Nat.lt_succ_self n))
  have solves (n : ℕ) (a z : V × ℝ) := unique_weak_endpoint J B (predict n a z) z.1 z.2
    (theta n) (t (n+1)-t n) ν γ (beta γ t n) (θpos n) (kp n) hν hγ
  let next := fun n a z => (solves n a z).choose
  let win : ℕ → (V × ℝ) × (V × ℝ) := Nat.rec ((u₀,1),(u₀,1))
    (fun n pair => (pair.2,next n pair.1 pair.2))
  let U := fun n => (win n).2.1
  let S := fun n => (win n).2.2
  have compatible n : history t U n=predict n (win n).1 (win n).2 := by
    cases n with
    | zero => rfl
    | succ n =>
      simp only [history,predict]
      split <;> rfl
  have sol : Trajectory N t ν γ u₀ (fun a z => stiffnessForm J a z)
      (fun a b z => convectionForm J B a b z) U S := by
    refine ⟨rfl,rfl,fun n _ => inc (Nat.lt_succ_self n),?_⟩
    intro n _
    rw [compatible]
    exact (solves n (win n).1 (win n).2).choose_spec.1
  refine ⟨U,S,sol,?_⟩
  intro U' S' other n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    cases n with
    | zero => exact ⟨other.initialU.trans sol.initialU.symm,other.initialS.trans sol.initialS.symm⟩
    | succ n =>
      have curr := ih n (by omega) (by omega)
      have older := ih (n-1) (by omega) (by omega)
      have sameHistory : history t U' n=history t U n := by simp only [history,curr.1,older.1]
      have step := other.weak_step n (by omega)
      rw [sameHistory,curr.1,curr.2,compatible] at step
      have same : (U' (n+1),S' (n+1))=(U (n+1),S (n+1)) :=
        (solves n (win n).1 (win n).2).choose_spec.2 _ step
      exact ⟨congrArg Prod.fst same,congrArg Prod.snd same⟩

end CNSAV
