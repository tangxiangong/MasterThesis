import CNSAV.ExactHistory
import CNSAV.LocalizedBudget

/-! Uniform temporal and energy-norm bounds without an inverse mesh condition. -/
namespace CNSAV
open scoped BigOperators

set_option maxHeartbeats 1600000 in
/-- For the two startup values followed by regular CN steps, assume the
localized residual and mesh counting bounds at scale `q`, with data
constant `M`. The exact-space nonlinear estimates and the actual weak
steps yield a uniform energy-norm bound and a localized joint error plus
dissipation estimate. Constants precede the mesh, spatial spaces and
numerical solution. Index zero here denotes the first startup endpoint. -/
theorem uncoupled_regular_estimate {ν γ M R : ℝ} (hν : 0 < ν) (hγ : 0 < γ)
    (hM : 0 ≤ M) (hR : 0 ≤ R) :
    ∃ K ≥ 0, ∃ τ₀ > 0, ∀ {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [NormedAddCommGroup V] [InnerProductSpace ℝ V] (J : H ≃L[ℝ] V)
      (N : ℕ) (τ : ℝ) (w U : ℕ → V) (s S k r β ρ W q rs : ℕ → ℝ)
      (b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (rv : ℕ → V →ₗ[ℝ] ℝ),
      let E := nodalEnergy w U s S
      let e := fun i => J.symm (w i-U i)
      0 ≤ τ → τ ≤ τ₀ → (∀ i, 0 < k i) → (∀ i, 0 ≤ ρ i) → (∀ i, 0 ≤ W i) →
      (∀ i, 0 ≤ q i) → Monotone q →
      RegularSteps N w U s S k r β ν γ (stiffnessForm J) b rv rs →
      (∀ j ≤ 1, ‖J.symm (U j)‖ ≤ M) → ‖e 1‖ ≤ M → (∀ j ≤ N+1, ‖J.symm (w j)‖ ≤ M) →
      (∀ i < N, 0 ≤ r i ∧ r i ≤ R) →
      (∀ i < N, |β i| ≤ M ∧ |β i*midpointS s i| ≤ M ∧ |β i| *‖J.symm (midpoint w i)‖ ≤ M) →
      (∀ i < N, ∀ z, |rv i z| ≤ ρ i*‖J.symm z‖) → (∀ i < N, |rs i| ≤ ρ i) →
      (∀ i < N, ∀ d z, let X := predictor (r i) w i
        |b d X z+b X d z| ≤ M*W i*‖d‖*‖J.symm z‖) →
      (∀ d z, |b d d z| ≤ M*‖d‖*‖J.symm d‖*‖J.symm z‖) →
      (∀ v z, |b v v z| ≤ M*‖J.symm v‖^2*‖J.symm z‖) →
      (∀ j ≤ N, max (E 0) (E 1)+(∑ i ∈ Finset.range j, k i*(ρ i)^2) ≤ M*τ^4*(q j)^2) →
      (∀ j ≤ N, (∑ i ∈ Finset.range j, k i*(1+(W i)^2)) ≤ M) →
      (∀ j ≤ N, (∑ i ∈ Finset.range j, ρ i) ≤ M) →
      (∀ j ≤ N, (∑ i ∈ Finset.range j, τ^2*(q (i+1)*(1+W i))) ≤ M*τ) →
      (∀ j ≤ N+1, ‖J.symm (U j)‖ ≤ K) ∧ ∀ j ≤ N,
        max (E j) (E (j+1)+∑ i ∈ Finset.range j, k i*
          (ν*‖J.symm (midpoint (fun n => w n-U n) i)‖^2+γ*(midpointS (fun n => s n-S n) i)^2)) ≤
        K*τ^4*(q j)^2 := by
  let P := 2/ν+2/γ
  let Cr := 2*(1+R/2)^2
  let L := fun K : ℝ => M+M*((1+R)*(M+|K|))
  let A := fun K => 2*(P*M^2*Cr)*(L K)^2*M
  let Z := fun K => Real.exp (2*A K)*((1+P)*M)
  let Y := fun K : ℝ => M*((1+R)*|K|)^2
  let C := fun K => M*(L K*(1+R)+Y K)*Real.sqrt (Z K)
  have hp : 0 ≤ P := by dsimp [P]; positivity
  have cr : 0 ≤ Cr := by dsimp [Cr]; positivity
  have hl K : 0 ≤ L K := by dsimp [L]; positivity
  have hz K : 0 ≤ Z K := by dsimp [Z]; positivity
  have hc K : 0 ≤ C K := by dsimp [C,Y]; have := hl K; positivity
  obtain ⟨B,τ₀,ht,close⟩ := cn_nodal_closure (I := M) (M := M) (R := M) hν C hc hM
  refine ⟨max |B| (Z B),(abs_nonneg _).trans (le_max_left _ _),τ₀,ht,?_⟩
  intro H V _ _ _ _ J N τ w U s S k r β ρ W q rs b rv E e hτ small hk hρ hW hq mono data
    start startErr wBound ratio coeff resV resS linear quadratic diag budget weights residual count
  let d := fun i => ‖predictor (r i) w i-predictor (r i) U i‖
  let fac := fun i => L B*(1+W i)
  have hf i : 0 ≤ fac i := mul_nonneg (hl B) (by linarith [hW i])
  let diss := fun i => k i*(ν*‖J.symm (midpoint (fun n => w n-U n) i)‖^2+
    γ*(midpointS (fun n => s n-S n) i)^2)
  have hd i : 0 ≤ diss i := by dsimp [diss]; have := hk i; positivity
  have epos i : 0 ≤ E i := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have preds (u : ℕ → V) i (hi : i < N) (K : ℝ) (hK : 0 ≤ K)
      (hu : ∀ j ≤ i+1, ‖J.symm (u j)‖ ≤ K) : ‖J.symm (predictor (r i) u i)‖ ≤ (1+R)*K := by
    simp only [predictor,map_sub,map_smul]
    have h := predictor_norm _ _ (div_nonneg (ratio i hi).1 (by norm_num : (0:ℝ) ≤ 2))
      (div_le_div_of_nonneg_right (ratio i hi).2 (by norm_num : (0:ℝ) ≤ 2)) hK
      (hu (i+1) le_rfl) (hu i (by omega))
    linarith only [h]
  have diff i (hi : i < N) (past : ∀ j ≤ i+1, ‖J.symm (U j)‖ ≤ B) (z : V) :
      let X := predictor (r i) w i; let Yp := predictor (r i) U i
      |(b X X-b Yp Yp) z| ≤ fac i*d i*‖J.symm z‖ := by
    intro X Yp
    have x := preds w i hi M hM (fun j hj => wBound j (by omega))
    have y := preds U i hi |B| (abs_nonneg _) (fun j hj => (past j hj).trans (le_abs_self _))
    have test := exact_history_difference J b X Yp hM (linear i hi _) quadratic z
    have lM : M ≤ L B := by dsimp [L]; apply le_add_of_nonneg_right; positivity
    have factor : M*W i+M*(‖J.symm X‖+‖J.symm Yp‖) ≤ fac i := by
      have xy := mul_le_mul_of_nonneg_left (add_le_add x y) hM
      have ww := mul_le_mul_of_nonneg_right lM (hW i)
      dsimp only [fac,L,X,Yp] at *
      linarith only [xy,ww,hM]
    exact test.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right factor (norm_nonneg _)) (norm_nonneg _))
  have provisional j (hj : j ≤ N) (past : ∀ i < j, ∀ l ≤ i+1, ‖J.symm (U l)‖ ≤ B) :
      max (E j) (E (j+1)+∑ i ∈ Finset.range j, diss i) ≤ Z B*τ^4*(q j)^2 := by
    have sub : RegularSteps j w U s S k r β ν γ (stiffnessForm J) b rv rs :=
      ⟨fun i hi => data.numericalScalar i (hi.trans_le hj), fun i hi => data.velocity i (hi.trans_le hj),
       fun i hi => data.scalar i (hi.trans_le hj)⟩
    have result := regular_history_estimate w U s S k r β ρ fac (stiffnessForm J) b
      (fun z => ‖J.symm z‖) rv rs hν hγ sub (fun _ => norm_nonneg _) (stiffnessForm_norm J)
      (fun i => (hk i).le) hρ hf (fun i hi => ratio i (hi.trans_le hj))
      (fun i hi => resV i (hi.trans_le hj)) (fun i hi => resS i (hi.trans_le hj))
      (fun i hi => (coeff i (hi.trans_le hj)).2.1) (fun i hi => (coeff i (hi.trans_le hj)).2.2)
      (fun i hi => diff i (hi.trans_le hj) (past i hi)) j le_rfl
    let a := fun i => P*k i*M^2*(fac i)^2*Cr
    change _ ≤ Real.exp (2*∑ i ∈ Finset.range j,a i)*
      (max (E 0) (E 1)+∑ i ∈ Finset.range j,P*(k i*(ρ i)^2)) at result
    have weightBd : ∑ i ∈ Finset.range j,a i ≤ A B := by
      let Bc := 2*(P*M^2*Cr)*(L B)^2
      have bc : 0 ≤ Bc := by dsimp [Bc]; positivity
      have each i : a i ≤ Bc*(k i*(1+(W i)^2)) := by
        have sq := sq_nonneg (1-W i)
        have nn : 0 ≤ P*k i*M^2*Cr*(L B)^2 := by have := hk i; positivity
        dsimp only [a,fac,Bc]
        nlinarith only [mul_nonneg nn sq]
      have sum := Finset.sum_le_sum (s := Finset.range j) (fun i _ => each i)
      rw [← Finset.mul_sum] at sum
      exact sum.trans (mul_le_mul_of_nonneg_left (weights j hj) bc)
    rw [← Finset.mul_sum] at result
    have sb : 0 ≤ ∑ i ∈ Finset.range j,k i*(ρ i)^2 :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (hk i).le (sq_nonneg _))
    have eb := (epos 0).trans (le_max_left (E 0) (E 1))
    have resBd : max (E 0) (E 1)+P*(∑ i ∈ Finset.range j,k i*(ρ i)^2) ≤
        (1+P)*(M*τ^4*(q j)^2) := by
      linarith only [mul_le_mul_of_nonneg_left (budget j hj) (show 0 ≤ 1+P by linarith),
        mul_nonneg hp eb,sb]
    apply result.trans
    convert mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left weightBd (by norm_num : (0:ℝ) ≤ 2)))
      resBd (add_nonneg eb (mul_nonneg hp sb)) (Real.exp_pos _).le using 1
    ring
  have nodal := close N τ ρ (fun i => τ^2*(q (i+1)*(1+W i))) (fun j => J.symm (w j))
    (fun j => J.symm (U j)) small start (by simpa only [e,map_sub] using startErr) wBound residual count (by
      intro i hi past
      have localE (l : ℕ) (hl : i ≤ l) (hu : l ≤ i+2) :
          E l ≤ (Real.sqrt (Z B)*τ^2*q (i+1))^2 := by
        rw [mul_pow,mul_pow,Real.sq_sqrt (hz B),show (τ^2)^2=τ^4 by ring]
        have this (j : ℕ) (hj : j ≤ i+1) := provisional j (by omega)
          (fun m hm n hn => past n (by omega))
        have bound := this (i+1) le_rfl
        have sum := Finset.sum_nonneg (s := Finset.range (i+1)) (fun m _ => hd m)
        rcases (show l=i ∨ l=i+1 ∨ l=i+2 by omega) with h | h | h <;> subst l
        · exact ((le_max_left _ _).trans (this i (by omega))).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hq _) (mono (Nat.le_succ _)) 2) (by positivity))
        · exact (le_max_left _ _).trans bound
        · exact (le_add_of_nonneg_right sum).trans ((le_max_right _ _).trans bound)
      have zpos : 0 ≤ Real.sqrt (Z B)*τ^2*q (i+1) := by have := hq (i+1); positivity
      have errors := local_predictor_scalar w U s S i (ratio i hi).1 (ratio i hi).2 zpos localE
      have yn := preds U i hi |B| (abs_nonneg _) (fun j hj => (past j hj).trans (le_abs_self _))
      have ybd (z : V) : let Yp := predictor (r i) U i; |b Yp Yp z| ≤ Y B*‖J.symm z‖ := by
        exact (diag _ z).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) yn 2) hM) (norm_nonneg _))
      have ynn : 0 ≤ Y B := by dsimp [Y]; positivity
      have upd := regular_resolvent_step J data i hi (hk i) hν (hρ i) (mul_nonneg (hf i) (norm_nonneg _))
        ynn (resV i hi) (diff i hi past) ybd
      simp only [map_sub] at upd
      apply upd.trans
      apply add_le_add_left
      apply mul_le_mul_of_nonneg_left _ (div_nonneg (by norm_num) hν.le)
      have dn := mul_le_mul_of_nonneg_left errors.1 (hf i)
      have lin := mul_le_mul (coeff i hi).2.1 dn (mul_nonneg (hf i) (norm_nonneg _)) hM
      have sc := mul_le_mul_of_nonneg_right (mul_le_mul (coeff i hi).1 errors.2 (abs_nonneg _) hM) ynn
      have extra : 0 ≤ M*Y B*Real.sqrt (Z B)*τ^2*q (i+1)*W i := by
        have := hq (i+1); have := hW i; positivity
      dsimp only [C,fac,d] at *
      linarith only [lin,sc,extra])
  refine ⟨fun j hj => (nodal j hj).trans ((le_abs_self _).trans (le_max_left _ _)),?_⟩
  intro j hj
  exact (provisional j hj (fun i hi l hl => nodal l (by omega))).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg (τ^2) |>.trans_eq (by ring)))
      (sq_nonneg _))

end CNSAV
