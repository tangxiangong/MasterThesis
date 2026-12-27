import CNSAV.PressureMean
import CNSAV.ForceBounds

/-! Recovering mixed pressures from the actual projected scheme and
bounding the mass time differences independently of the first load. -/
namespace CNSAV
open scoped RealInnerProductSpace BigOperators

variable {H V X E P Q : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]

omit [CompleteSpace V] in
/-- The projected momentum equation produces a unique pressure on the
full velocity space. The three restrictions specify mass, the combined
stage terms and the original (unprojected) load on kernel tests. -/
theorem ForcedStep.pressure [FiniteDimensional ℝ Q] {θ k γ β C : ℝ}
    {A : V → V → ℝ} {g : V → ℝ} {F u old : V} {s prev : ℝ}
    (step : ForcedStep θ k γ β A g F u old s prev) (hk : 0 < k)
    (D : PressurePair X P Q C) (inc : X →ₗ[ℝ] E) (d : E) (L f : X →ₗ[ℝ] ℝ)
    (tests : ∀ v, (∀ q, D.test v (D.embed q)=0) → ∃ w,
      k*⟪d,inc v⟫=⟪u-old,w⟫ ∧
      L v=A (stage θ u old) w+β*(θ*s+(1-θ)*prev)*g w ∧ f v=⟪F,w⟫) :
    ∃! ph : Q, ∀ v, ⟪d,inc v⟫+L v-D.test v (D.embed ph)=f v := by
  let R : X →ₗ[ℝ] ℝ := {
    toFun := fun v => ⟪d,inc v⟫+L v-f v
    map_add' := by intros; simp only [map_add,inner_add_right]; ring
    map_smul' := by intros; simp only [map_smul,real_inner_smul_right,smul_eq_mul,
      RingHom.id_apply]; ring }
  have kernel v (h : ∀ q, D.test v (D.embed q)=0) : R v=0 := by
    obtain ⟨w,hm,hl,hf⟩ := tests v h
    change ⟪d,inc v⟫+L v-f v=0
    rw [hl,hf]
    apply (mul_left_cancel₀ hk.ne')
    linarith only [hm,step.momentum w]
  obtain ⟨q,he,unique⟩ := D.recover R kernel
  refine ⟨q,fun v => ?_,fun r hr => unique r (fun v => ?_)⟩
  · rw [he]
    change _-(⟪d,inc v⟫+L v-f v)=_
    ring
  · change _=⟪d,inc v⟫+L v-f v
    linarith only [hr v]

/-- On the first interval use the sampled reference increment and the
startup mass error. All later intervals are handled by the exact strong
identity, with no mass estimate on the initial convective load. -/
theorem ForcedTrajectory.mass_rates (J : H ≃L[ℝ] V)
    (B : H →L[ℝ] H →L[ℝ] StrongDual ℝ H) {N : ℕ} {t : ℕ → ℝ} {γ : ℝ} {u₀ : V}
    {F U : ℕ → V} {S : ℕ → ℝ}
    (sol : ForcedTrajectory (N+1) t γ u₀ (fun a z => stiffnessForm J a z)
      (fun a b z => convectionForm J B a b z) F U S)
    (w : V) {I A L : ℝ}
    (inc : ‖w-u₀‖^2 ≤ stepSize t 0*I)
    (start : ‖w-U 1‖^2 ≤ stepSize t 0*A)
    (tail : ∑ i ∈ Finset.Ico 1 (N+1),stepSize t i*
      ‖F i-(beta γ t i*stepScalar S i) • stepLoad J B t U i‖^2 ≤ L) :
    ∑ i ∈ Finset.range (N+1),stepSize t i*‖(1/stepSize t i) • (U (i+1)-U i)‖^2 ≤
      2*(I+A)+‖J.symm (U 1)‖^2+L := by
  let k := stepSize t
  let R := fun i => k i*‖(1/k i) • (U (i+1)-U i)‖^2
  have kp i (hi : i < N+1) : 0 < k i := sub_pos.mpr (sol.increasing i hi)
  have first : R 0 ≤ 2*(I+A) := by
    have k0 := kp 0 (Nat.zero_lt_succ _)
    have tri := dist_triangle (U 1) w u₀
    rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,norm_sub_rev (U 1) w] at tri
    have bd : ‖U 1-u₀‖^2 ≤ k 0*(2*(I+A)) := by
      change _ ≤ k 0*I at inc
      change _ ≤ k 0*A at start
      nlinarith only [inc,start,pow_le_pow_left₀ (norm_nonneg _) tri 2,
        sq_nonneg (‖w-U 1‖-‖w-u₀‖)]
    dsimp only [R]
    rw [sol.initialU,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 1/k 0)]
    field_simp
    linarith only [bd]
  have point i (hi : i ∈ Finset.Ico 1 (N+1)) :
      (‖J.symm (U (i+1))‖^2-‖J.symm (U i)‖^2)+R i ≤
        k i*‖F i-(beta γ t i*stepScalar S i) • stepLoad J B t U i‖^2 := by
    have h := (Finset.mem_Ico.mp hi).2
    have pos := kp i h
    have id := forced_strong_step J B pos (sol.weak_step i h)
    dsimp only [R,k,stepScalar,stepLoad] at *
    linarith only [id,mul_nonneg (step_weights i).2.2 (sq_nonneg ‖J.symm (U (i+1)-U i)‖),
      mul_nonneg pos.le (sq_nonneg ‖stokesOperator J (stage (theta i) (U (i+1)) (U i))‖)]
  have sum := (Finset.sum_le_sum (s := Finset.Ico 1 (N+1)) point).trans tail
  rw [Finset.sum_add_distrib,Finset.sum_Ico_sub (fun i => ‖J.symm (U i)‖^2) (by omega),
    Finset.sum_Ico_eq_sub _ (by omega),Finset.sum_range_one] at sum
  change ∑ i ∈ Finset.range (N+1),R i ≤ _
  linarith only [sum,first,sq_nonneg ‖J.symm (U (N+1))‖]

end CNSAV
