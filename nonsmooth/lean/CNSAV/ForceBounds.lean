import CNSAV.BodyForce
import CNSAV.FiniteElementTheorem
import CNSAV.MidpointTail

/-! The strong-sum identity for prescribed loads, and the unweighted sum
of the load norms needed in the high-frequency estimate. -/
namespace CNSAV
open scoped RealInnerProductSpace BigOperators

section
variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The effective load is the sum of the discrete derivative and the
Stokes term, including for a force specified only through its tests. -/
theorem forced_momentum_rate (J : H ≃L[ℝ] V) (B : H →L[ℝ] H →L[ℝ] StrongDual ℝ H)
    {F Y u old : V} {θ k γ β s prev : ℝ} (hk : 0 < k)
    (step : ForcedStep θ k γ β (fun a z => stiffnessForm J a z)
      (convectionForm J B Y Y) F u old s prev) :
    (1/k) • (u-old)+stokesOperator J (stage θ u old)=
      F-(β*(θ*s+(1-θ)*prev)) • convectionOperator J B Y Y := by
  let Q := stage θ u old
  let Z := θ*s+(1-θ)*prev
  let G := convectionOperator J B Y Y
  let A := stokesOperator J
  change (1/k) • (u-old)+A Q=F-(β*Z) • G
  apply ext_inner_right ℝ
  intro v
  have h := step.momentum v
  change ⟪u-old,v⟫+k*⟪J.symm Q,J.symm v⟫+k*β*Z*B (J.symm Y) (J.symm Y) (J.symm v)=k*⟪F,v⟫ at h
  dsimp only [A,G]
  rw [inner_add_left,inner_sub_left,real_inner_smul_left,real_inner_smul_left,
    test_stokesOperator,test_convectionOperator]
  field_simp
  linarith only [h]

/-- Squaring the full momentum equation accounts for both strong terms.
The two implicit Euler jumps enter with their energy norms. -/
theorem forced_strong_step (J : H ≃L[ℝ] V) (B : H →L[ℝ] H →L[ℝ] StrongDual ℝ H)
    {F Y u old : V} {θ k γ β s prev : ℝ} (hk : 0 < k)
    (step : ForcedStep θ k γ β (fun a z => stiffnessForm J a z)
      (convectionForm J B Y Y) F u old s prev) :
    let Q := stage θ u old
    let Z := θ*s+(1-θ)*prev
    let G := convectionOperator J B Y Y
    ‖J.symm u‖^2-‖J.symm old‖^2+(2*θ-1)*‖J.symm (u-old)‖^2+
      k*‖stokesOperator J Q‖^2+k*‖(1/k) • (u-old)‖^2 = k*‖F-(β*Z) • G‖^2 := by
  intro Q Z G
  let A := stokesOperator J
  have eq : (1/k) • (u-old)+A Q=F-(β*Z) • G := forced_momentum_rate J B hk step
  have pol := stiffness_polarization A.toLinearMap u old θ (stokesOperator_symmetric J)
  change 2*⟪u-old,A Q⟫=⟪A u,u⟫-⟪A old,old⟫+(2*θ-1)*⟪A (u-old),u-old⟫ at pol
  dsimp only [A] at pol
  rw [stokesOperator_energy,stokesOperator_energy,stokesOperator_energy] at pol
  rw [← eq,norm_add_sq_real,real_inner_smul_left]
  dsimp only [A]
  field_simp
  linear_combination -pol

/-- The full strong sum is determined exactly by the effective momentum
load, the scalar rate, and the initial and terminal energy seminorms. -/
theorem forced_strong_identity (J : H ≃L[ℝ] V)
    (B : H →L[ℝ] H →L[ℝ] StrongDual ℝ H) {N : ℕ} {t : ℕ → ℝ} {γ : ℝ} {u₀ : V}
    {F U : ℕ → V} {S : ℕ → ℝ}
    (sol : ForcedTrajectory N t γ u₀ (fun a z => stiffnessForm J a z)
      (fun a b z => convectionForm J B a b z) F U S) :
    strongSum N t J U S+‖J.symm (U N)‖^2+
      (∑ i ∈ Finset.range N,(2*theta i-1)*‖J.symm (U (i+1)-U i)‖^2) =
      ‖J.symm u₀‖^2+∑ i ∈ Finset.range N,stepSize t i*
        (‖F i-(beta γ t i*stepScalar S i) • stepLoad J B t U i‖^2+((S (i+1)-S i)/stepSize t i)^2) := by
  have h := Finset.sum_congr (s₁ := Finset.range N) rfl (fun i hi =>
    forced_strong_step J B (sub_pos.mpr (sol.increasing i (Finset.mem_range.mp hi)))
      (sol.weak_step i (Finset.mem_range.mp hi)))
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_range_sub (fun i => ‖J.symm (U i)‖^2),
    sol.initialU] at h
  unfold strongSum stepVelocity stepScalar stepLoad stepSize
  conv_rhs =>
    rhs
    arg 2
    ext i
    rw [mul_add]
  rw [Finset.sum_add_distrib]
  linarith only [h]

/-- Two-sided strong estimates on arbitrary positive steps. No grading,
force regularity, or smallness assumption is used. -/
theorem forced_effective_bounds (J : H ≃L[ℝ] V)
    (B : H →L[ℝ] H →L[ℝ] StrongDual ℝ H) {N : ℕ} {t : ℕ → ℝ} {γ : ℝ} {u₀ : V}
    {F U : ℕ → V} {S : ℕ → ℝ}
    (sol : ForcedTrajectory N t γ u₀ (fun a z => stiffnessForm J a z)
      (fun a b z => convectionForm J B a b z) F U S) :
    let W := ∑ i ∈ Finset.range N,stepSize t i*
      (‖F i-(beta γ t i*stepScalar S i) • stepLoad J B t U i‖^2+((S (i+1)-S i)/stepSize t i)^2)
    W ≤ 2*strongSum N t J U S ∧ strongSum N t J U S ≤ ‖J.symm u₀‖^2+W := by
  intro W
  constructor
  · have point i (hi : i < N) :
        stepSize t i*(‖F i-(beta γ t i*stepScalar S i) • stepLoad J B t U i‖^2+
          ((S (i+1)-S i)/stepSize t i)^2) ≤
        2*(stepSize t i*‖stokesOperator J (stepVelocity U i)‖^2+
          stepSize t i*‖(1/stepSize t i) • (U (i+1)-U i)‖^2+
          stepSize t i*((S (i+1)-S i)/stepSize t i)^2) := by
      have kp : 0 < stepSize t i := sub_pos.mpr (sol.increasing i hi)
      let d := (1/stepSize t i) • (U (i+1)-U i)
      let a := stokesOperator J (stepVelocity U i)
      have eq : d+a=F i-(beta γ t i*stepScalar S i) • stepLoad J B t U i :=
        forced_momentum_rate J B kp (sol.weak_step i hi)
      rw [← eq]
      have sq := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le d a) 2
      have bd : ‖d+a‖^2 ≤ 2*(‖a‖^2+‖d‖^2) := by nlinarith only [sq,sq_nonneg (‖a‖-‖d‖)]
      change _ ≤ 2*(stepSize t i*‖a‖^2+stepSize t i*‖d‖^2+_)
      linarith only [mul_le_mul_of_nonneg_left bd kp.le,
        mul_nonneg kp.le (sq_nonneg ((S (i+1)-S i)/stepSize t i))]
    have sum := Finset.sum_le_sum (s := Finset.range N) (fun i hi => point i (Finset.mem_range.mp hi))
    rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib] at sum
    exact sum
  · have id := forced_strong_identity J B sol
    have jump : 0 ≤ ∑ i ∈ Finset.range N,(2*theta i-1)*‖J.symm (U (i+1)-U i)‖^2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (step_weights i).2.2 (sq_nonneg _)
    exact (le_add_of_nonneg_right (sq_nonneg ‖J.symm (U N)‖)).trans
      ((le_add_of_nonneg_right jump).trans_eq id)

/-- At the first step a scalar factor bounded below by one half makes
the initial convective load necessary up to the local force cost. -/
theorem forced_first_load (J : H ≃L[ℝ] V)
    (B : H →L[ℝ] H →L[ℝ] StrongDual ℝ H) {N : ℕ} {t : ℕ → ℝ} {γ : ℝ} {u₀ : V}
    {F U : ℕ → V} {S : ℕ → ℝ}
    (sol : ForcedTrajectory (N+1) t γ u₀ (fun a z => stiffnessForm J a z)
      (fun a b z => convectionForm J B a b z) F U S)
    (first : 1/2 ≤ beta γ t 0*stepScalar S 0) :
    stepSize t 0*‖stepLoad J B t U 0‖^2 ≤
      8*stepSize t 0*‖F 0‖^2+16*strongSum (N+1) t J U S := by
  let G := stepLoad J B t U
  let c := fun i => beta γ t i*stepScalar S i
  let R := fun i => F i-c i • G i
  let d := fun i => (S (i+1)-S i)/stepSize t i
  have hp i (hi : i < N+1) : 0 ≤ stepSize t i := sub_nonneg.mpr (sol.increasing i hi).le
  have bound := (Finset.single_le_sum (f := fun i => stepSize t i*(‖R i‖^2+(d i)^2))
    (fun i hi => mul_nonneg (hp i (Finset.mem_range.mp hi)) (by positivity))
    (Finset.mem_range.mpr (Nat.zero_lt_succ N))).trans (forced_effective_bounds J B sol).1
  have tri := norm_sub_le (F 0) (R 0)
  rw [show F 0-R 0=c 0 • G 0 by simp [R],norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ c 0 from le_trans (by norm_num) first)] at tri
  have half : ‖G 0‖/2 ≤ ‖F 0‖+‖R 0‖ := by
    linarith only [tri,mul_le_mul_of_nonneg_right (show 1/2 ≤ c 0 from first) (norm_nonneg (G 0))]
  have sq : ‖G 0‖^2 ≤ 8*(‖F 0‖^2+‖R 0‖^2+(d 0)^2) := by
    nlinarith only [pow_le_pow_left₀ (by positivity : 0 ≤ ‖G 0‖/2) half 2,
      sq_nonneg (‖F 0‖-‖R 0‖),sq_nonneg (d 0)]
  change stepSize t 0*‖G 0‖^2 ≤ _
  linarith only [bound,mul_le_mul_of_nonneg_left sq (hp 0 (Nat.zero_lt_succ N))]

end

set_option maxHeartbeats 900000 in
/-- For square-summable averaged forces, the extra high-band term has
summable size. The regular-step bound follows from the midpoint-tail
lemma applied to rescaled load norms, with no assumption on mesh ratios
beyond the grading hypotheses. -/
theorem forced_load_tail {T α G D R P g V₀ S₀ M : ℝ}
    (hT : 0 < T) (ar : 3/4 ≤ α ∧ α < 1) (hg : 0 < g) (hM : 0 ≤ M) :
    ∃ C ≥ 0, ∀ (N : ℕ) (t : ℕ → ℝ) (τ : ℝ) (f : ℕ → ℝ),
      TwoSidedMesh N t T τ α G D R P g V₀ S₀ → τ ≤ 1 →
      (∀ i, 0 ≤ f i) → (∑ i ∈ Finset.range (N+2),stepSize t i*(f i)^2) ≤ M →
      Real.sqrt (t 1)*(∑ i ∈ Finset.range (N+2), f i) ≤ C := by
  obtain ⟨C,hC,tail⟩ := midpoint_tail (G := G) (D := D) (R := R) (P := P)
    (V₀ := V₀) (S₀ := S₀) hT ar hg (mul_nonneg (sq_nonneg V₀) hM)
  refine ⟨2*Real.sqrt M+C,by positivity,?_⟩
  intro N t τ f mesh hτ hf budget
  let δ := t 1
  let p := 4*α-3
  have hp : 0 ≤ p := by dsimp [p]; linarith [ar.1]
  have δp : 0 < δ := by
    have h := mesh.increasing (show 0 < 1 by decide)
    rwa [mesh.zero] at h
  have ht := mesh.tau_pos
  have kp i : 0 ≤ stepSize t i := sub_nonneg.mpr (mesh.increasing.monotone (Nat.le_succ _))
  have start : stepSize t 0=δ := by simp [stepSize,mesh.zero,δ]
  have second : stepSize t 1=δ := mesh.equal_start.symm
  have cost i : 0 ≤ stepSize t i*(f i)^2 := mul_nonneg (kp i) (sq_nonneg _)
  have head i (hi : i < 2) (e : stepSize t i=δ) : Real.sqrt δ*f i ≤ Real.sqrt M := by
    have bd := (Finset.single_le_sum (f := fun j => stepSize t j*(f j)^2)
      (fun j _ => cost j) (Finset.mem_range.mpr (show i < N+2 by omega))).trans budget
    rw [e] at bd
    simpa only [Real.sqrt_mul δp.le,Real.sqrt_sq (hf i)] using Real.sqrt_le_sqrt bd
  rw [show N+2=2+N by omega,Finset.sum_range_add] at budget ⊢
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add] at budget ⊢
  simp_rw [Nat.add_comm 2] at budget ⊢
  have reg : ∑ i ∈ Finset.range N, regK t i*(f (i+2))^2 ≤ M :=
    (le_add_of_nonneg_left (add_nonneg (cost 0) (cost 1))).trans budget
  let w := τ*δ^(α-1/2)
  have hw : 0 < w := by dsimp only [w]; positivity
  have power : w^2 ≤ V₀^2*τ^4*δ^p := by
    have e : w^2 = τ^2*(δ^(1-α))^2*δ^p := by
      dsimp only [w,p]
      have sq (a : ℝ) : (δ^a)^2=δ^(a*2) := by
        rw [← Real.rpow_natCast,← Real.rpow_mul δp.le,Nat.cast_ofNat]
      rw [mul_pow,mul_assoc,sq,sq,← Real.rpow_add δp]
      ring_nf
    rw [e]
    have h := pow_le_pow_left₀ (Real.rpow_nonneg δp.le _) mesh.start_upper 2
    convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (sq_nonneg τ))
      (Real.rpow_nonneg δp.le p) using 1
    ring
  have pref j (hj : j ≤ N) :
      ∑ i ∈ Finset.range j,regK t i*(w*f (i+2))^2 ≤
        V₀^2*M*τ^4*(min 1 (t (j+2)))^p := by
    have sub : (∑ i ∈ Finset.range j,regK t i*(f (i+2))^2) ≤ M :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj)
        (fun i _ _ => cost (i+2))).trans reg
    have cmp : δ ≤ min 1 (t (j+2)) :=
      le_min (mesh.start_le.trans hτ) (mesh.increasing.monotone (by omega))
    have scale := power.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow δp.le cmp hp)
      (by positivity))
    apply le_trans _ ((mul_le_mul scale sub (Finset.sum_nonneg fun i _ => cost (i+2))
      (by have := δp.trans_le cmp; positivity)).trans_eq (by ring))
    rw [Finset.mul_sum]
    exact le_of_eq (Finset.sum_congr rfl fun i _ => by ring)
  have bd := tail N t τ (fun i => w*f (i+2)) N mesh ht le_rfl
    (fun i => mul_nonneg hw.le (hf _)) pref 0 (Nat.zero_le _)
  rw [Nat.Ico_zero_eq_range,← Finset.mul_sum,zero_add] at bd
  have wt : (t 2)^(α-1) ≤ δ^(α-1) :=
    Real.rpow_le_rpow_of_nonpos δp (mesh.increasing.monotone (by decide)) (by linarith [ar.2])
  have prod : w=τ*δ^(α-1)*Real.sqrt δ := by
    rw [Real.sqrt_eq_rpow,mul_assoc,← Real.rpow_add δp]
    dsimp only [w]
    ring_nf
  have regBound : Real.sqrt δ*(∑ i ∈ Finset.range N,f (i+2)) ≤ C := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < τ*δ^(α-1))
    rw [← mul_assoc,← prod]
    exact bd.trans ((mul_le_mul_of_nonneg_left wt (by positivity : 0 ≤ C*τ)).trans_eq (by ring))
  change Real.sqrt δ*(f 0+f 1+_) ≤ _
  linarith only [head 0 (by decide) start,head 1 (by decide) second,regBound]

end CNSAV
