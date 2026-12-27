import CNSAV.TrajectoryExistence
import CNSAV.StrongTrajectory

/-! Weak interval loads, the work balance, and cancellation of a common
load in the sampled error equations. The mass representative of the
restricted time average can be formed separately on each finite space. -/
namespace CNSAV
open scoped RealInnerProductSpace BigOperators

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The forced BE or CN step with unit diffusion and the same scalar
equation. The pairings with F are the time-averaged weak load. -/
structure ForcedStep (θ k γ β : ℝ) (A : V → V → ℝ) (g : V → ℝ)
    (F u old : V) (s prev : ℝ) : Prop where
  momentum : ∀ v, ⟪u-old,v⟫ + k*A (stage θ u old) v +
    k*β*(θ*s+(1-θ)*prev)*g v = k*⟪F,v⟫
  scalar : s-prev+k*γ*(θ*s+(1-θ)*prev) = k*β*g (stage θ u old)

omit [CompleteSpace V] in
/-- The work term is the only change in the discrete energy identity. -/
theorem forced_work_balance {θ k γ β : ℝ} {A : V → V → ℝ} {g : V → ℝ}
    {F u old : V} {s prev : ℝ} (step : ForcedStep θ k γ β A g F u old s prev) :
    let Q := stage θ u old
    let S := θ*s+(1-θ)*prev
    ‖u‖^2+s^2-(‖old‖^2+prev^2)+(2*θ-1)*(‖u-old‖^2+(s-prev)^2)
      +2*k*A Q Q+2*k*γ*S^2 = 2*k*⟪F,Q⟫ := by
  dsimp only
  linear_combination 2 * step.momentum (stage θ u old) +
    2 * (θ*s+(1-θ)*prev) * step.scalar - polarization θ u old

omit [CompleteSpace V] in
private theorem force_stage (u old F : V) (θ k : ℝ) :
    stage θ (u-((1-θ)*k) • F) (old+(θ*k) • F) = stage θ u old := by
  unfold stage
  module

omit [CompleteSpace V] in
/-- Translate both endpoints in opposite directions to remove a common
load. This leaves the test stage fixed, including at the Euler startup. -/
theorem forced_step_iff {θ k γ β : ℝ} {A : V → V → ℝ} {g : V → ℝ}
    {F u old : V} {s prev : ℝ} :
    ForcedStep θ k γ β A g F u old s prev ↔
    Step θ k 1 γ β A g (u-((1-θ)*k) • F) (old+(θ*k) • F) s prev := by
  constructor
  · intro d
    constructor
    · intro v
      rw [force_stage,inner_sub_left,inner_sub_left,inner_add_left,
        real_inner_smul_left,real_inner_smul_left]
      have h := d.momentum v
      rw [inner_sub_left] at h
      linarith only [h]
    · rw [force_stage]
      exact d.scalar
  · intro d
    constructor
    · intro v
      have h := d.momentum v
      rw [force_stage,inner_sub_left,inner_sub_left,inner_add_left,
        real_inner_smul_left,real_inner_smul_left] at h
      rw [inner_sub_left]
      linarith only [h]
    · simpa only [force_stage] using d.scalar

/-- For any interval load the stage operator and scalar denominator are
unchanged. The right-hand side of the first solve is old + θ k F. -/
theorem unique_forced_endpoint [FiniteDimensional ℝ V] (J : H ≃L[ℝ] V)
    (B : H →L[ℝ] H →L[ℝ] StrongDual ℝ H) (Y F old : V) (prev θ k γ β : ℝ)
    (hθ : 0 < θ) (hk : 0 < k) (hγ : 0 ≤ γ) :
    ∃! p : V × ℝ, ForcedStep θ k γ β (fun a z => stiffnessForm J a z)
      (convectionForm J B Y Y) F p.1 old p.2 prev := by
  obtain ⟨p,hp,unique⟩ := unique_weak_endpoint J B Y (old+(θ*k) • F)
    prev θ k 1 γ β hθ hk zero_le_one hγ
  refine ⟨(p.1+((1-θ)*k) • F,p.2),forced_step_iff.mpr ?_,?_⟩
  · simpa only [add_sub_cancel_right] using hp
  · intro q hq
    have e := unique (q.1-((1-θ)*k) • F,q.2) (forced_step_iff.mp hq)
    rw [← e]
    simp

omit [CompleteSpace V] in
/-- In an error step the same interval force cancels exactly, for either
choice of θ. The two convection functionals may be different. -/
theorem forced_error_estimate (A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (h1 : V → ℝ)
    (x y rv : V →ₗ[ℝ] ℝ) (F w w₀ u u₀ : V) (s s₀ S S₀ θ k γ β rs rvN DN : ℝ)
    (hk : 0 ≤ k) (hγ : 0 < γ)
    (hA : ∀ v, A v v=(h1 v)^2)
    (hR : ∀ v, |rv v| ≤ rvN*h1 v) (hD : ∀ v, |(x-y) v| ≤ DN*h1 v)
    (num : ForcedStep θ k γ β (fun v z => A v z) y F u u₀ S S₀)
    (exactU : ∀ v, ⟪w-w₀,v⟫+k*A (stage θ w w₀) v+
      k*β*(θ*s+(1-θ)*s₀)*x v = k*(rv v+⟪F,v⟫))
    (exactS : s-s₀+k*γ*(θ*s+(1-θ)*s₀)=k*(rs+β*x (stage θ w w₀))) :
    let e := w-u
    let old := w₀-u₀
    let z := s-S
    let prev := s₀-S₀
    let Q := stage θ e old
    let Z := θ*z+(1-θ)*prev
    ‖e‖^2+z^2-(‖old‖^2+prev^2)+(2*θ-1)*(‖e-old‖^2+(z-prev)^2)
      +k*(h1 Q)^2+γ*k*Z^2 ≤
      k*((rvN+|β*(θ*s+(1-θ)*s₀)| *DN)^2+
        (|rs|+|β| *DN*h1 (stage θ w w₀))^2/γ) := by
  have bound := scheme_error_estimate A h1 x y rv w w₀ u u₀ s s₀ S S₀ θ k 1 γ β rs rvN DN
    hk zero_lt_one hγ hA hR hD num.scalar (by
      intro v
      rw [mul_one,exactU,num.momentum]
      ring) exactS
  simpa only [one_mul,div_one] using bound

/-- The N steps with prescribed interval loads and the usual extrapolates. -/
structure ForcedTrajectory (N : ℕ) (t : ℕ → ℝ) (γ : ℝ) (u₀ : V)
    (A : V → V → ℝ) (b : V → V → V → ℝ) (F U : ℕ → V) (S : ℕ → ℝ) : Prop where
  initialU : U 0 = u₀
  initialS : S 0 = 1
  increasing : ∀ n < N, t n < t (n+1)
  weak_step : ∀ n < N, ForcedStep (theta n) (stepSize t n) γ (beta γ t n) A
    (b (history t U n) (history t U n)) (F n) (U (n+1)) (U n) (S (n+1)) (S n)

/-- Recursively construct the numerical sequence from the prescribed
projected initial vector. Any other solution agrees through the final
node, independently of the arbitrary extension of its arrays past N. -/
theorem forced_trajectory_exists_unique [FiniteDimensional ℝ V] (J : H ≃L[ℝ] V)
    (B : H →L[ℝ] H →L[ℝ] StrongDual ℝ H) (N : ℕ) (t : ℕ → ℝ) (inc : StrictMono t)
    (γ : ℝ) (hγ : 0 ≤ γ) (u₀ : V) (F : ℕ → V) :
    ∃ (U : ℕ → V) (S : ℕ → ℝ),
      ForcedTrajectory N t γ u₀ (fun a z => stiffnessForm J a z) (fun a b z => convectionForm J B a b z) F U S ∧
      ∀ U' S',ForcedTrajectory N t γ u₀ (fun a z => stiffnessForm J a z)
        (fun a b z => convectionForm J B a b z) F U' S' →
        ∀ n ≤ N, U' n=U n ∧ S' n=S n := by
  classical
  let predict := fun (n : ℕ) (a b : V × ℝ) =>
    if n<2 then b.1 else
      let r := (t (n+1)-t n)/(t n-t (n-1))
      (1+r/2) • b.1-(r/2) • a.1
  have θpos n : 0 < theta n := by unfold theta; split <;> norm_num
  have kp n : 0 < t (n+1)-t n := sub_pos.mpr (inc (Nat.lt_succ_self n))
  have solves (n : ℕ) (a z : V × ℝ) := unique_forced_endpoint J B (predict n a z) (F n) z.1 z.2
    (theta n) (t (n+1)-t n) γ (beta γ t n) (θpos n) (kp n) hγ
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
  have sol : ForcedTrajectory N t γ u₀ (fun a z => stiffnessForm J a z)
      (fun a b z => convectionForm J B a b z) F U S := by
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

/-- Startup jumps and the part of the dissipation retained after paying
for the dual component of a body force. -/
noncomputable def forcedDissipation (J : H ≃L[ℝ] V) (t : ℕ → ℝ) (γ : ℝ)
    (U : ℕ → V) (S : ℕ → ℝ) (i : ℕ) : ℝ :=
  (2*theta i-1)*(‖U (i+1)-U i‖^2+(S (i+1)-S i)^2) +
  stepSize t i*‖J.symm (stepVelocity U i)‖^2 + 2*stepSize t i*γ*(stepScalar S i)^2

set_option maxHeartbeats 1200000 in
omit [CompleteSpace H] [CompleteSpace V] in
/-- Energy stability for a sum of mass and dual loads. Only their
discrete L¹ and L² budgets enter. Bounds p and q may be the interval
averages of the two respective norms. No step-size condition is needed. -/
theorem forced_energy_bound (J : H ≃L[ℝ] V)
    {N : ℕ} {t : ℕ → ℝ} {γ : ℝ} {u₀ : V} {b : V → V → V → ℝ}
    {F U : ℕ → V} {S : ℕ → ℝ} (hγ : 0 ≤ γ)
    (sol : ForcedTrajectory N t γ u₀ (fun v z => stiffnessForm J v z) b F U S)
    (p q : ℕ → ℝ) (hp : ∀ i < N, 0 ≤ p i)
    (load : ∀ i < N, ∀ v : V, ⟪F i,v⟫ ≤ p i*‖v‖+q i*‖J.symm v‖) :
    ∀ m ≤ N, ‖U m‖^2+(S m)^2 + ∑ i ∈ Finset.range m, forcedDissipation J t γ U S i ≤
      2*(‖u₀‖^2+1+∑ i ∈ Finset.range m, stepSize t i*(q i)^2) +
      4*(∑ i ∈ Finset.range m, stepSize t i*p i)^2 := by
  let E := fun i => ‖U i‖^2+(S i)^2
  let D := forcedDissipation J t γ U S
  let X := fun m => E m+∑ i ∈ Finset.range m,D i
  have kp i (hi : i < N) : 0 ≤ stepSize t i := sub_nonneg.mpr (sol.increasing i hi).le
  have dp i (hi : i < N) : 0 ≤ D i := by
    have := kp i hi
    have := (step_weights i).2.2
    dsimp [D,forcedDissipation]
    positivity
  have e0 : E 0 = ‖u₀‖^2+1 := by simp [E,sol.initialU,sol.initialS]
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    let L := ∑ i ∈ Finset.range m, stepSize t i*p i
    let R := ∑ i ∈ Finset.range m, stepSize t i*(q i)^2
    let B := 2*(‖u₀‖^2+1+R)+4*L^2
    change X m ≤ B
    by_contra! bad
    have subs j (hj : j ≤ m) : X j ≤ X m := by
      rcases hj.eq_or_lt with rfl|lt
      · exact le_rfl
      have inc := Finset.range_mono lt.le
      have rp : (∑ i ∈ Finset.range j, stepSize t i*(q i)^2) ≤ R :=
        Finset.sum_le_sum_of_subset_of_nonneg inc (fun i hi _ =>
          mul_nonneg (kp i ((Finset.mem_range.mp hi).trans_le hm)) (sq_nonneg _))
      have pp i (hi : i ∈ Finset.range m) : 0 ≤ stepSize t i*p i :=
        have hn := (Finset.mem_range.mp hi).trans_le hm
        mul_nonneg (kp i hn) (hp i hn)
      have lp : (∑ i ∈ Finset.range j, stepSize t i*p i) ≤ L :=
        Finset.sum_le_sum_of_subset_of_nonneg inc (fun i hi _ => pp i hi)
      apply (ih j lt (lt.le.trans hm)).trans
      apply le_trans _ bad.le
      dsimp only [B]
      have p2 := pow_le_pow_left₀ (Finset.sum_nonneg (fun i hi => pp i (inc hi))) lp 2
      linarith only [p2,rp]
    have masses j (hj : j ≤ m) : ‖U j‖^2 ≤ X m := by
      apply le_trans _ (subs j hj)
      exact (le_add_of_nonneg_right (sq_nonneg (S j))).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg (fun i hi =>
          dp i ((Finset.mem_range.mp hi).trans_le (hj.trans hm)))))
    have pos : 0 ≤ X m := (sq_nonneg _).trans (masses m le_rfl)
    let Z := Real.sqrt (X m)
    have bound j hj := (Real.le_sqrt (norm_nonneg _) pos).mpr (masses j hj)
    have stageBound i (hi : i < m) : ‖stepVelocity U i‖ ≤ Z := by
      obtain ⟨ht,ht',_⟩ := step_weights i
      apply (norm_add_le ((theta i) • U (i+1)) ((1-theta i) • U i)).trans
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ht,
        abs_of_nonneg (sub_nonneg.mpr ht')]
      exact (add_le_add (mul_le_mul_of_nonneg_left (bound (i+1) hi) ht)
        (mul_le_mul_of_nonneg_left (bound i hi.le) (sub_nonneg.mpr ht'))).trans_eq
          (show theta i*Z+(1-theta i)*Z=Z by ring)
    have step i (hi : i < m) :
        E (i+1)-E i + D i ≤ stepSize t i*(q i)^2 + stepSize t i*p i*(2*Z) := by
      have hin := hi.trans_le hm
      have h := forced_work_balance (sol.weak_step i hin)
      dsimp only at h
      rw [stiffnessForm_norm] at h
      have work := (load i hin (stepVelocity U i)).trans
        (add_le_add_right (mul_le_mul_of_nonneg_left (stageBound i hi) (hp i hin)) _)
      have wk := mul_le_mul_of_nonneg_left work (kp i hin)
      have cost := mul_nonneg (kp i hin) (sq_nonneg (q i-‖J.symm (stepVelocity U i)‖))
      dsimp only [E,D,forcedDissipation,stepVelocity,stepScalar] at *
      nlinarith only [h,wk,cost]
    have sum := Finset.sum_le_sum (s := Finset.range m) (fun i hi => step i (Finset.mem_range.mp hi))
    rw [Finset.sum_add_distrib,Finset.sum_range_sub,Finset.sum_add_distrib,
      ← Finset.sum_mul,e0] at sum
    have sq : Z^2 = X m := Real.sq_sqrt pos
    change E m-(‖u₀‖^2+1)+(∑ i ∈ Finset.range m,D i) ≤ R+L*(2*Z) at sum
    dsimp only [B,X] at bad sq
    nlinarith only [sum,bad,sq,sq_nonneg (Z-2*L)]

end CNSAV
