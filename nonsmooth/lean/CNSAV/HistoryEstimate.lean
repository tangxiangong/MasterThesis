import CNSAV.GalerkinSteps

/-! The joint error estimate with an integrable coefficient from the numerical history. -/
namespace CNSAV
open scoped BigOperators RealInnerProductSpace

/-- For a two-step tested energy inequality with past-error coefficient
`a`, residual increment `b` and nonnegative dissipation `d`, bound both
the joint energy `E` and the accumulated dissipation on each prefix.
The exponent contains the sum of history coefficients on that prefix. -/
theorem history_gronwall (E d a b : ℕ → ℝ) (N : ℕ)
    (hE : ∀ i, 0 ≤ E i) (hd : ∀ i, 0 ≤ d i) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (tested : ∀ i < N, E (i+2)-E (i+1)+d i ≤ b i+a i*(E i+E (i+1))) (j : ℕ) (hj : j ≤ N) :
    max (E j) (E (j+1)+∑ i ∈ Finset.range j, d i) ≤
      Real.exp (2*∑ i ∈ Finset.range j, a i)*(max (E 0) (E 1)+∑ i ∈ Finset.range j, b i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have prev := ih (by omega)
    let A := Real.exp (2*∑ i ∈ Finset.range j, a i)
    let B := max (E 0) (E 1)+∑ i ∈ Finset.range j, b i
    have hA : 1 ≤ A := Real.one_le_exp_iff.mpr (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun i _ => ha i))
    have hB : 0 ≤ B := add_nonneg ((hE 0).trans (le_max_left _ _)) (Finset.sum_nonneg fun i _ => hb i)
    change _ ≤ A*B at prev
    have e₀ := (le_max_left _ _).trans prev
    have e₁ := (le_max_right _ _).trans prev
    have diss := Finset.sum_nonneg (s := Finset.range j) (fun i _ => hd i)
    have e₁' : E (j+1) ≤ A*B := by linarith only [e₁,diss]
    have mult : 1+2*a j ≤ Real.exp (2*a j) := by linarith [Real.add_one_le_exp (2*a j)]
    have one : 1 ≤ Real.exp (2*a j) := Real.one_le_exp_iff.mpr (by linarith [ha j])
    have rhs := mul_le_mul_of_nonneg_right mult (mul_nonneg (zero_le_one.trans hA) hB)
    have residual := mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hA one) (hb j)
    have upd := tested j (by omega)
    have nonlin := mul_le_mul_of_nonneg_left (add_le_add e₀ e₁') (ha j)
    simp only [Finset.sum_range_succ]
    rw [mul_add 2,Real.exp_add,← add_assoc (max (E 0) (E 1))]
    change max (E (j+1)) (E (j+2)+(_+d j)) ≤ A*Real.exp (2*a j)*(B+b j)
    apply max_le
    · nlinarith only [e₁',rhs,residual,hb j,mul_nonneg (ha j) (mul_nonneg (zero_le_one.trans hA) hB)]
    · linarith only [e₁,upd,nonlin,rhs,residual]

/-- On regular CN steps, the predictor-difference test bound with coefficient
`L i`, ratio cap `R`, and residual bound `ρ i` gives a joint error estimate
depending exponentially on the accumulated history, with no inverse factor
or stepwise smallness requirement. The prefix ends at index `j+1`. -/
theorem regular_history_estimate {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (w U : ℕ → V) (s S k r β ρ L : ℕ → ℝ)
    (A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (h1 : V → ℝ) (rv : ℕ → V →ₗ[ℝ] ℝ) (rs : ℕ → ℝ)
    {N : ℕ} {ν γ K R : ℝ} (hν : 0 < ν) (hγ : 0 < γ)
    (data : RegularSteps N w U s S k r β ν γ A b rv rs)
    (hn : ∀ v, 0 ≤ h1 v) (stiff : ∀ v, A v v=(h1 v)^2)
    (hk : ∀ i, 0 ≤ k i) (hρ : ∀ i, 0 ≤ ρ i) (hL : ∀ i, 0 ≤ L i)
    (ratio : ∀ i < N, 0 ≤ r i ∧ r i ≤ R)
    (resV : ∀ i < N, ∀ v, |rv i v| ≤ ρ i*h1 v) (resS : ∀ i < N, |rs i| ≤ ρ i)
    (sf : ∀ i < N, |β i*midpointS s i| ≤ K) (vf : ∀ i < N, |β i| *h1 (midpoint w i) ≤ K)
    (convection : ∀ i < N, ∀ v, let X := predictor (r i) w i; let Y := predictor (r i) U i
      |(b X X-b Y Y) v| ≤ L i*‖X-Y‖*h1 v) (j : ℕ) (hj : j ≤ N) :
    let E := nodalEnergy w U s S
    let P := 2/ν+2/γ
    let Cr := 2*(1+R/2)^2
    max (E j) (E (j+1)+∑ i ∈ Finset.range j, k i*(ν*(h1 (midpoint (fun n => w n-U n) i))^2+
      γ*(midpointS (fun n => s n-S n) i)^2)) ≤
      Real.exp (2*∑ i ∈ Finset.range j, P*k i*K^2*(L i)^2*Cr)*
      (max (E 0) (E 1)+∑ i ∈ Finset.range j, P*(k i*(ρ i)^2)) := by
  intro E P Cr
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hCr : 0 ≤ Cr := by dsimp [Cr]; positivity
  apply history_gronwall _ _ _ _ N (fun i => add_nonneg (sq_nonneg _) (sq_nonneg _))
    (fun i => by have := hk i; positivity) (fun i => by have := hk i; positivity)
    (fun i => by have := hk i; positivity) _ j hj
  intro i hi
  let X := predictor (r i) w i
  let Y := predictor (r i) U i
  let D := L i*‖X-Y‖
  have test := scheme_error_estimate A h1 (b X X) (b Y Y) (rv i)
    (w (i+2)) (w (i+1)) (U (i+2)) (U (i+1)) (s (i+2)) (s (i+1)) (S (i+2)) (S (i+1))
    (1/2) (k i) ν γ (β i) (rs i) (ρ i) D (hk i) hν hγ stiff (resV i hi)
    (convection i hi) (data.numericalScalar i hi) (data.velocity i hi) (data.scalar i hi)
  have localBound := local_error_budget (rv := ρ i) (rs := rs i) (D := D)
    (hρ i) (mul_nonneg (hL i) (norm_nonneg _)) (abs_nonneg _)
    (mul_nonneg (abs_nonneg _) (hn (midpoint w i))) hν hγ le_rfl (resS i hi) (sf i hi) (vf i hi)
  have ext := extrapolated_error (z₁ := s (i+1)-S (i+1)) (z₂ := s i-S i)
    (w₁ := w (i+1)) (w₂ := w i) (u₁ := U (i+1)) (u₂ := U i) (ratio i hi).1 (ratio i hi).2
  have pred : ‖X-Y‖^2 ≤ Cr*(E i+E (i+1)) := by
    apply ext.trans_eq; dsimp [E,nodalEnergy,Cr]; ring
  have hki := hk i
  have hist := mul_le_mul_of_nonneg_left pred (by positivity : 0 ≤ P*k i*K^2*(L i)^2)
  have right := mul_le_mul_of_nonneg_left localBound (hk i)
  dsimp only at test
  rw [mul_right_comm |β i| D (h1 (stage (1/2) (w (i+2)) (w (i+1))))] at test
  dsimp only [E,nodalEnergy,midpoint,midpointS,D,P] at *
  linarith only [test.trans right,hist]

/-- Separate an integrable background `W` with uniform budget `A`
from the numerical history `Y` in the exponent of the joint estimate.
For a startup-plus-residual budget `B τ⁴`, this gives the manuscript's
`C₀ exp(C₁ R_h) τ⁴` rate with `R_h = ∑ kᵢ Yᵢ²`. -/
theorem history_error_rate (N : ℕ) (k W Y : ℕ → ℝ) {F S A B C τ : ℝ}
    (hk : ∀ i, 0 ≤ k i) (hS : 0 ≤ S) (hC : 0 ≤ C)
    (tested : F ≤ Real.exp (C*∑ i ∈ Finset.range N, k i*(W i+Y i)^2)*S)
    (background : ∑ i ∈ Finset.range N, k i*(W i)^2 ≤ A)
    (budget : S ≤ B*τ^4) :
    F ≤ (Real.exp (2*C*A)*B)*Real.exp (2*C*∑ i ∈ Finset.range N, k i*(Y i)^2)*τ^4 := by
  let Γ := ∑ i ∈ Finset.range N, k i*(Y i)^2
  have each i : k i*(W i+Y i)^2 ≤ 2*(k i*(W i)^2+k i*(Y i)^2) := by
    nlinarith only [mul_nonneg (hk i) (sq_nonneg (W i-Y i))]
  have sum := Finset.sum_le_sum (s := Finset.range N) (fun i _ => each i)
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at sum
  have exponent : C*(∑ i ∈ Finset.range N, k i*(W i+Y i)^2) ≤ 2*C*A+2*C*Γ := by
    dsimp only [Γ]; linarith only [mul_le_mul_of_nonneg_left sum hC,mul_le_mul_of_nonneg_left background hC]
  apply tested.trans
  have rhs := mul_le_mul (Real.exp_le_exp.mpr exponent) budget hS (Real.exp_pos _).le
  rw [Real.exp_add] at rhs
  exact rhs.trans_eq (by dsimp only [Γ]; ring)

/-- For actual regular CN steps, an exact-background coefficient `W`
with budget `A₀` and a numerical-history coefficient `Yhist` control the
joint energy and accumulated dissipation. The constants in the exponential
are independent of the size of the numerical history. -/
theorem regular_history_rate {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (w U : ℕ → V) (s S k r β ρ W Yhist : ℕ → ℝ)
    (A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (h1 : V → ℝ) (rv : ℕ → V →ₗ[ℝ] ℝ) (rs : ℕ → ℝ)
    {N : ℕ} {ν γ K R C A₀ B₀ τ : ℝ} (hC : 0 ≤ C) (hν : 0 < ν) (hγ : 0 < γ)
    (data : RegularSteps N w U s S k r β ν γ A b rv rs)
    (hn : ∀ v, 0 ≤ h1 v) (stiff : ∀ v, A v v=(h1 v)^2)
    (hk : ∀ i, 0 ≤ k i) (hρ : ∀ i, 0 ≤ ρ i) (hW : ∀ i, 0 ≤ W i) (hY : ∀ i, 0 ≤ Yhist i)
    (ratio : ∀ i < N, 0 ≤ r i ∧ r i ≤ R)
    (resV : ∀ i < N, ∀ v, |rv i v| ≤ ρ i*h1 v) (resS : ∀ i < N, |rs i| ≤ ρ i)
    (sf : ∀ i < N, |β i*midpointS s i| ≤ K) (vf : ∀ i < N, |β i| *h1 (midpoint w i) ≤ K)
    (convection : ∀ i < N, ∀ v, let X := predictor (r i) w i; let Y := predictor (r i) U i
      |(b X X-b Y Y) v| ≤ C*(W i+Yhist i)*‖X-Y‖*h1 v) (j : ℕ) (hj : j ≤ N)
    (background : ∑ i ∈ Finset.range j, k i*(W i)^2 ≤ A₀)
    (base : max (nodalEnergy w U s S 0) (nodalEnergy w U s S 1)+
      ∑ i ∈ Finset.range j, (2/ν+2/γ)*(k i*(ρ i)^2) ≤ B₀*τ^4) :
    let E := nodalEnergy w U s S
    let P := 2/ν+2/γ
    let Cr := 2*(1+R/2)^2
    let c := 2*P*K^2*C^2*Cr
    max (E j) (E (j+1)+∑ i ∈ Finset.range j, k i*(ν*(h1 (midpoint (fun n => w n-U n) i))^2+
      γ*(midpointS (fun n => s n-S n) i)^2)) ≤
      (Real.exp (2*c*A₀)*B₀)*Real.exp (2*c*∑ i ∈ Finset.range j, k i*(Yhist i)^2)*τ^4 := by
  intro E P Cr c
  have hp : 0 ≤ P := by dsimp [P]; positivity
  have cr : 0 ≤ Cr := by dsimp [Cr]; positivity
  have result := regular_history_estimate w U s S k r β ρ (fun i => C*(W i+Yhist i))
    A b h1 rv rs hν hγ data hn stiff hk hρ (fun i => mul_nonneg hC (add_nonneg (hW i) (hY i)))
    ratio resV resS sf vf convection j hj
  have residual : 0 ≤ max (E 0) (E 1)+∑ i ∈ Finset.range j, P*(k i*(ρ i)^2) :=
    add_nonneg ((add_nonneg (sq_nonneg _) (sq_nonneg _) : 0 ≤ E 0).trans (le_max_left _ _))
      (Finset.sum_nonneg fun i _ => mul_nonneg hp (mul_nonneg (hk i) (sq_nonneg _)))
  apply history_error_rate j k W Yhist hk residual (by dsimp [c]; positivity) _ background base
  apply result.trans_eq
  congr 2
  change 2*(∑ i ∈ Finset.range j,P*k i*K^2*(C*(W i+Yhist i))^2*Cr)=
    c*(∑ i ∈ Finset.range j, k i*(W i+Yhist i)^2)
  rw [Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by dsimp [c]; ring

/-- Combine the prefix error estimate with the dissipation at the final
step. Here `δ` is the common BE step and indices zero and one denote its
two endpoints. The startup budget includes both BE dissipations. Every
node, including either startup endpoint on a mesh with no CN steps,
satisfies the bound with the same full dissipation and history sum. -/
theorem global_history_rate {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (w U : ℕ → V) (s S k r β ρ W Yhist : ℕ → ℝ)
    (A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (h1 : V → ℝ) (rv : ℕ → V →ₗ[ℝ] ℝ) (rs : ℕ → ℝ)
    {N : ℕ} {ν γ K R C A₀ B₀ τ : ℝ} (hC : 0 ≤ C) (hν : 0 < ν) (hγ : 0 < γ)
    (data : RegularSteps N w U s S k r β ν γ A b rv rs)
    (hn : ∀ v, 0 ≤ h1 v) (stiff : ∀ v, A v v=(h1 v)^2)
    (hk : ∀ i, 0 ≤ k i) (hρ : ∀ i, 0 ≤ ρ i) (hW : ∀ i, 0 ≤ W i) (hY : ∀ i, 0 ≤ Yhist i)
    (ratio : ∀ i < N, 0 ≤ r i ∧ r i ≤ R)
    (resV : ∀ i < N, ∀ v, |rv i v| ≤ ρ i*h1 v) (resS : ∀ i < N, |rs i| ≤ ρ i)
    (sf : ∀ i < N, |β i*midpointS s i| ≤ K) (vf : ∀ i < N, |β i| *h1 (midpoint w i) ≤ K)
    (convection : ∀ i < N, ∀ v, let X := predictor (r i) w i; let Y := predictor (r i) U i
      |(b X X-b Y Y) v| ≤ C*(W i+Yhist i)*‖X-Y‖*h1 v) (δ : ℝ) (hδ : 0 ≤ δ)
    (background : ∑ i ∈ Finset.range N, k i*(W i)^2 ≤ A₀) :
    let E := nodalEnergy w U s S
    let P := 2/ν+2/γ
    let Dbe := fun i => δ*(ν*(h1 (w i-U i))^2+γ*(s i-S i)^2)
    let d := fun i => k i*(ν*(h1 (midpoint (fun n => w n-U n) i))^2+
      γ*(midpointS (fun n => s n-S n) i)^2)
    let c := 2*P*K^2*C^2*(2*(1+R/2)^2)
    let Γ := ∑ i ∈ Finset.range N, k i*(Yhist i)^2
    max (E 0) (E 1)+Dbe 0+Dbe 1+(∑ i ∈ Finset.range N, P*(k i*(ρ i)^2)) ≤ B₀*τ^4 →
    ∀ n ≤ N+1, E n+(Dbe 0+Dbe 1+∑ i ∈ Finset.range N, d i) ≤
      3*(Real.exp (2*c*A₀)*B₀)*Real.exp (2*c*Γ)*τ^4 := by
  intro E P Dbe d c Γ base
  have hp : 0 ≤ P := by dsimp [P]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have en n : 0 ≤ E n := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have dn i : 0 ≤ d i := by dsimp [d]; have := hk i; positivity
  have be i : 0 ≤ Dbe i := by dsimp [Dbe]; positivity
  have sums (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (j : ℕ) (hj : j ≤ N) :
      ∑ i ∈ Finset.range j, f i ≤ ∑ i ∈ Finset.range N, f i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj) (fun i _ _ => hf i)
  have weight (f : ℕ → ℝ) i : 0 ≤ k i*(f i)^2 := mul_nonneg (hk i) (sq_nonneg _)
  have residual i : 0 ≤ P*(k i*(ρ i)^2) := mul_nonneg hp (weight ρ i)
  have nonneg := Finset.sum_nonneg (s := Finset.range N) (fun i _ => residual i)
  have starts : Dbe 0+Dbe 1 ≤ B₀*τ^4 := by
    linarith only [base,nonneg,(en 0).trans (le_max_left (E 0) (E 1))]
  have budget0 : 0 ≤ B₀*τ^4 := (add_nonneg (be 0) (be 1)).trans starts
  have a0 := (Finset.sum_nonneg fun i (_ : i ∈ Finset.range N) => weight W i).trans background
  have g0 : 0 ≤ Γ := Finset.sum_nonneg fun i _ => weight Yhist i
  let bound := Real.exp (2*c*A₀)*Real.exp (2*c*Γ)*(B₀*τ^4)
  have startupBound : Dbe 0+Dbe 1 ≤ bound := starts.trans (le_mul_of_one_le_left budget0
    (one_le_mul_of_one_le_of_one_le (Real.one_le_exp_iff.mpr (by positivity))
      (Real.one_le_exp_iff.mpr (by positivity))))
  have atNode j (hj : j ≤ N) : max (E j) (E (j+1)+∑ i ∈ Finset.range j,d i) ≤ bound := by
    have est := regular_history_rate w U s S k r β ρ W Yhist A b h1 rv rs hC hν hγ data hn stiff
      hk hρ hW hY ratio resV resS sf vf convection j hj ((sums _ (weight W) j hj).trans background)
      (by change max (E 0) (E 1)+_ ≤ B₀*τ^4; linarith only [base,sums _ residual j hj,be 0,be 1])
    apply est.trans
    have expBd := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sums _ (weight Yhist) j hj)
      (by positivity : 0 ≤ 2*c))
    convert mul_le_mul_of_nonneg_right expBd (mul_nonneg (Real.exp_pos (2*c*A₀)).le budget0) using 1 <;> ring
  have last := (le_max_right _ _).trans (atNode N le_rfl)
  have total : (∑ i ∈ Finset.range N,d i) ≤ bound := by linarith only [last,en (N+1)]
  intro n hn'
  have node : E n ≤ bound := by
    by_cases early : n ≤ N
    · exact (le_max_left _ _).trans (atNode n early)
    · have eqn : n=N+1 := by omega
      rw [eqn]; linarith only [last,Finset.sum_nonneg (s := Finset.range N) (fun i _ => dn i)]
  dsimp only [bound] at node total startupBound
  linarith only [node,total,startupBound]

end CNSAV
