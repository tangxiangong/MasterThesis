import CNSAV.GalerkinSteps
import CNSAV.MeshBudget

namespace CNSAV
open scoped BigOperators RealInnerProductSpace
variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

def stepSize (t : ℕ → ℝ) (i : ℕ) := t (i+1)-t i
noncomputable def stepVelocity (U : ℕ → V) (i : ℕ) := stage (theta i) (U (i+1)) (U i)
noncomputable def stepScalar (S : ℕ → ℝ) (i : ℕ) := theta i*S (i+1)+(1-theta i)*S i
noncomputable def stepLoad (J : H ≃L[ℝ] V) (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H)
    (t : ℕ → ℝ) (U : ℕ → V) (i : ℕ) := convectionOperator J b (history t U i) (history t U i)

theorem step_weights (i : ℕ) : 0 ≤ theta i ∧ theta i ≤ 1 ∧ 0 ≤ 2*theta i-1 := by
  unfold theta; split <;> norm_num

omit [CompleteSpace V] in
theorem stage_bounds (N : ℕ) (t : ℕ → ℝ) (ν γ : ℝ) (u₀ : V) (A : V → V → ℝ)
    (b : V → V → V → ℝ) (U : ℕ → V) (S : ℕ → ℝ) (M : ℝ)
    (sol : Trajectory N t ν γ u₀ A b U S) (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (positive : ∀ v,0 ≤ A v v) (initial : ‖u₀‖^2+1 ≤ M) :
    ∀ i < N, ‖stepVelocity U i‖ ≤ Real.sqrt M ∧ |stepScalar S i| ≤ Real.sqrt M := by
  have nodal i (hi : i ≤ N) : ‖U i‖ ≤ Real.sqrt M ∧ |S i| ≤ Real.sqrt M := by
    have h := (trajectory_stability sol hν hγ positive i hi).trans initial
    have hM : 0 ≤ M := by nlinarith [sq_nonneg ‖u₀‖]
    constructor
    · apply (Real.le_sqrt (norm_nonneg _) hM).mpr; linarith [sq_nonneg (S i)]
    · apply (Real.le_sqrt (abs_nonneg _) hM).mpr; rw [sq_abs]; linarith [sq_nonneg ‖U i‖]
  intro i hi
  obtain ⟨pos,lt,_⟩ := step_weights i
  have q := norm_add_le ((theta i) • U (i+1)) ((1-theta i) • U i)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg pos,
    abs_of_nonneg (sub_nonneg.mpr lt)] at q
  have s := abs_add_le (theta i*S (i+1)) ((1-theta i)*S i)
  rw [abs_mul,abs_mul,abs_of_nonneg pos,abs_of_nonneg (sub_nonneg.mpr lt)] at s
  constructor
  · dsimp [stepVelocity,stage]
    nlinarith [mul_le_mul_of_nonneg_left (nodal _ hi).1 pos,
      mul_le_mul_of_nonneg_left (nodal _ hi.le).1 (sub_nonneg.mpr lt)]
  · dsimp [stepScalar]
    nlinarith [mul_le_mul_of_nonneg_left (nodal _ hi).2 pos,
      mul_le_mul_of_nonneg_left (nodal _ hi.le).2 (sub_nonneg.mpr lt)]

/-- For final time, physics and initial energies fixed, the Stokes and time
difference sums are bounded by an affine function of the load budget
`L`. Its coefficient is uniform over trajectories and load budgets. -/
theorem strong_sums_linear_load (T ν γ E₀ H₀ : ℝ)
    (hT : 0 ≤ T) (hν : 0 < ν) (hγ : 0 ≤ γ) (hh : 0 ≤ H₀) :
    ∃ K ≥ 0, ∀ {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      (N : ℕ) (t : ℕ → ℝ) (J : H ≃L[ℝ] V) (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H)
      (U : ℕ → V) (S : ℕ → ℝ) (u₀ : V) (L : ℝ), 0 ≤ L →
      t 0=0 → t N=T → StrictMono t → ‖u₀‖^2+1 ≤ E₀ → ‖J.symm u₀‖^2 ≤ H₀ →
      Trajectory N t ν γ u₀ (fun u v => stiffnessForm J u v) (fun a z q => convectionForm J b a z q) U S →
      (∑ i ∈ Finset.range N,stepSize t i*‖stepLoad J b t U i‖^2) ≤ L →
      (∑ i ∈ Finset.range N,stepSize t i*‖stokesOperator J (stepVelocity U i)‖^2) +
      (∑ i ∈ Finset.range N,stepSize t i*‖(1/stepSize t i) • (U (i+1)-U i)‖^2) +
      (∑ i ∈ Finset.range N,stepSize t i*((S (i+1)-S i)/stepSize t i)^2) ≤ K*(1+L) := by
  let F := Real.exp (γ*T)
  let C := (1+F)*(1+Real.sqrt E₀)
  let M₁ := (H₀+C^2/ν)/ν
  let K := M₁+2*ν^2*M₁+2*C^2+2*γ^2*C^2*T+2*C^4
  have fpos : 0 ≤ F := (Real.exp_pos _).le
  have cpos : 0 ≤ C := by dsimp [C]; positivity
  have mpos : 0 ≤ M₁ := by dsimp [M₁]; positivity
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  intro H V _ _ _ _ _ _ N t J b U S u₀ L hl zero last mon u0 h0 sol load
  let M := (H₀+(C^2/ν)*L)/ν
  let G := stepLoad J b t U
  let k := stepSize t
  let A := stokesOperator J
  let du := fun i => (1/k i) • (U (i+1)-U i)
  let ds := fun i => (S (i+1)-S i)/k i
  have kp i : 0 < k i := sub_pos.mpr (mon (Nat.lt_succ_self i))
  have stages := stage_bounds N t ν γ u₀ _ _ U S E₀ sol hν.le hγ
    (fun v => (stiffnessForm_norm J v).symm ▸ sq_nonneg _) u0
  have time : ∑ i ∈ Finset.range N,k i ≤ T := by
    have sum (n) : ∑ i ∈ Finset.range n,k i=t n-t 0 := by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ,ih]; dsimp [k,stepSize]; ring
    rw [sum,zero,last]; simp
  have fbound i (hi : i < N) : |beta γ t i| ≤ F := by
    unfold beta; rw [abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr; apply mul_le_mul_of_nonneg_left _ hγ
    have h₁ := (mon.monotone hi.le).trans_eq last
    have h₂ := (mon.monotone (Nat.succ_le_of_lt hi)).trans_eq last
    split <;> linarith
  have boundC : Real.sqrt E₀ ≤ C ∧ F ≤ C ∧ F*Real.sqrt E₀ ≤ C := by
    dsimp [C]
    refine ⟨?_,?_,?_⟩ <;> nlinarith [Real.sqrt_nonneg E₀, mul_nonneg fpos (Real.sqrt_nonneg E₀)]
  have update i (hi : i < N) := strong_step J b (history t U i) (U (i+1)) (U i)
    (S (i+1)) (S i) (theta i) (k i) ν γ (beta γ t i) (sol.weak_step i hi)
  have vRate i (hi : i < N) : du i = -(ν • A (stepVelocity U i))-(beta γ t i*stepScalar S i) • G i := by
    have e := (update i hi).1
    change U (i+1)-U i+k i • (ν • A (stepVelocity U i)+(beta γ t i*stepScalar S i) • G i)=0 at e
    dsimp [du]; rw [eq_neg_of_add_eq_zero_left e,smul_neg,smul_smul,one_div,
      inv_mul_cancel₀ (kp i).ne',one_smul]; abel
  have sRate i (hi : i < N) : ds i= -γ*stepScalar S i+beta γ t i*⟪G i,stepVelocity U i⟫ := by
    apply (div_eq_iff (kp i).ne').mpr
    exact (update i hi).2.trans (mul_comm _ _)
  have main := strong_trajectory_budget N U G (stepScalar S) (beta γ t) theta k ds du A.toLinearMap
    ν γ C T L hν (fun i => (kp i).le) (fun i => (step_weights i).2.2)
    (stokesOperator_symmetric J) (fun v => (stokesOperator_energy J v).symm ▸ sq_nonneg _)
    time load (fun i hi => ⟨by rw [abs_mul]; exact (mul_le_mul (fbound i hi) (stages i hi).2
      (abs_nonneg _) fpos).trans boundC.2.2,(fbound i hi).trans boundC.2.1,(stages i hi).2.trans boundC.1⟩)
    (fun i hi => (stages i hi).1.trans boundC.1)
    (fun i _ => by dsimp [du]; rw [smul_smul,one_div,mul_inv_cancel₀ (kp i).ne',one_smul]) vRate sRate
  dsimp only at main
  have initial : (⟪A (U 0),U 0⟫+C^2/ν*L)/ν ≤ M := by
    rw [sol.initialU,stokesOperator_energy]
    exact div_le_div_of_nonneg_right (add_le_add_right h0 _) hν.le
  change (∑ i ∈ Finset.range N,k i*‖A (stepVelocity U i)‖^2)+
    (∑ i ∈ Finset.range N,k i*‖du i‖^2)+(∑ i ∈ Finset.range N,k i*(ds i)^2) ≤ K*(1+L)
  apply (add_le_add (add_le_add (main.1.trans initial)
    (main.2.1.trans (add_le_add_right (mul_le_mul_of_nonneg_left initial (by positivity : 0 ≤ 2*ν^2)) _))) main.2.2).trans
  have massBd : M ≤ M₁*(1+L) := by
    dsimp [M,M₁]
    rw [div_mul_eq_mul_div (H₀+C^2/ν) ν (1+L)]
    apply div_le_div_of_nonneg_right _ hν.le
    nlinarith only [mul_nonneg hh hl,div_nonneg (sq_nonneg C) hν.le]
  dsimp only [K]
  linarith only [massBd,mul_le_mul_of_nonneg_left massBd (by positivity : 0 ≤ 2*ν^2),
    sq_nonneg C,pow_nonneg cpos 4,mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg γ) (sq_nonneg C)) hT) hl]

/-- Strong estimates for the actual numerical solution, given only
the square-summed explicit load. The operator norms at the CN steps
are tested *only at the midpoint*. -/
theorem strong_sums_for_method (T ν γ E₀ H₀ L : ℝ)
    (hT : 0 ≤ T) (hν : 0 < ν) (hγ : 0 ≤ γ) (hh : 0 ≤ H₀) (hl : 0 ≤ L) :
    ∃ K ≥ 0, ∀ {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      (N : ℕ) (t : ℕ → ℝ) (J : H ≃L[ℝ] V) (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H)
      (U : ℕ → V) (S : ℕ → ℝ) (u₀ : V),
      t 0=0 → t N=T → StrictMono t → ‖u₀‖^2+1 ≤ E₀ → ‖J.symm u₀‖^2 ≤ H₀ →
      Trajectory N t ν γ u₀ (fun u v => stiffnessForm J u v) (fun a z q => convectionForm J b a z q) U S →
      (∑ i ∈ Finset.range N,stepSize t i*‖stepLoad J b t U i‖^2) ≤ L →
      (∑ i ∈ Finset.range N,stepSize t i*‖stokesOperator J (stepVelocity U i)‖^2) +
      (∑ i ∈ Finset.range N,stepSize t i*‖(1/stepSize t i) • (U (i+1)-U i)‖^2) +
      (∑ i ∈ Finset.range N,stepSize t i*((S (i+1)-S i)/stepSize t i)^2) ≤ K := by
  obtain ⟨B,hB,est⟩ := strong_sums_linear_load T ν γ E₀ H₀ hT hν hγ hh
  exact ⟨B*(1+L),by positivity,fun N t J b U S u₀ => est N t J b U S u₀ L hl⟩

end CNSAV
