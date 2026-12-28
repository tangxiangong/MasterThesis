import CNSAV.FiniteElementTheorem
import CNSAV.LocalizedBudget
import CNSAV.PredictorBounds

/-! The first convective load characterizes strong stability once the positive-time
nodes satisfy the energy and weighted maximum-norm bounds. -/

namespace CNSAV
open MeasureTheory
open scoped BigOperators RealInnerProductSpace

section
variable {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Every summand of the discrete Stokes and time-difference sum is
nonnegative on an increasing grid, independently of the trajectory. -/
theorem strongSum_nonneg (N : ℕ) {t : ℕ → ℝ} (mono : StrictMono t)
    (J : H ≃L[ℝ] V) (U : ℕ → V) (S : ℕ → ℝ) :
    0 ≤ strongSum N t J U S := by
  have kp (i : ℕ) : 0 ≤ stepSize t i := sub_nonneg.mpr (mono.monotone (Nat.le_succ i))
  unfold strongSum
  exact add_nonneg (add_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (kp i) (sq_nonneg _))
    (Finset.sum_nonneg fun i _ => mul_nonneg (kp i) (sq_nonneg _)))
    (Finset.sum_nonneg fun i _ => mul_nonneg (kp i) (sq_nonneg _))

omit [CompleteSpace V] in
private theorem predictor_seminorm (p : Seminorm ℝ V) (u v : V) {c R B : ℝ}
    (hc : 0 ≤ c) (hr : c ≤ R) (hB : 0 ≤ B) (hu : p u ≤ B) (hv : p v ≤ B) :
    p ((1+c) • u-c • v) ≤ (1+2*R)*B := by
  have h := map_sub_le_add p ((1+c) • u) (c • v)
  rw [map_smul_eq_mul,map_smul_eq_mul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ 1+c),abs_of_nonneg hc] at h
  nlinarith only [h,mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 1+c),
    mul_le_mul_of_nonneg_left hv hc,mul_le_mul_of_nonneg_right hr hB]

omit [CompleteSpace H] in
private theorem square_weighted_load (J : H ≃L[ℝ] V)
    (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H) (p : Seminorm ℝ V) (v : V)
    {K E s W : ℝ} (hK : 0 ≤ K) (hs : 0 ≤ s)
    (energy : ‖J.symm v‖ ≤ E) (maximum : s*(p v)^2 ≤ W)
    (conv : ‖convectionOperator J b v v‖ ≤ K*p v*‖J.symm v‖) :
    s*‖convectionOperator J b v v‖^2 ≤ K^2*E^2*W := by
  have p0 := apply_nonneg p v
  have bd := conv.trans (mul_le_mul_of_nonneg_left energy (mul_nonneg hK p0))
  have power := pow_le_pow_left₀ (norm_nonneg _) bd 2
  have scaled := mul_le_mul_of_nonneg_left power hs
  calc
    _ ≤ s*(K*p v*E)^2 := scaled
    _ = (K^2*E^2)*(s*(p v)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left maximum (mul_nonneg (sq_nonneg _) (sq_nonneg _))

/-- The first momentum balance alone bounds the weighted initial load by
eight times the full strong sum when the first scalar is at least one half. -/
theorem first_load_le_strong_sum (J : H ≃L[ℝ] V)
    (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H) {N : ℕ} {t : ℕ → ℝ}
    {γ : ℝ} {u₀ : V} {U : ℕ → V} {S : ℕ → ℝ}
    (hγ : 0 ≤ γ) (zero : t 0=0) (mono : StrictMono t)
    (sol : Trajectory (N+2) t 1 γ u₀ (fun v z => stiffnessForm J v z)
      (fun a v z => convectionForm J b a v z) U S)
    (first : 1/2 ≤ S 1) :
    t 1*‖stepLoad J b t U 0‖^2 ≤ 8*strongSum (N+2) t J U S := by
  let k := stepSize t
  let G := stepLoad J b t U 0
  let Q := stepVelocity U 0
  let d := (1/k 0) • (U 1-U 0)
  have kp (i : ℕ) : 0 < k i := sub_pos.mpr (mono (Nat.lt_succ_self i))
  have k0 : k 0=t 1 := by simp [k,stepSize,zero]
  have δ : 0 < t 1 := k0 ▸ kp 0
  have hb : 1 ≤ beta γ t 0 := by
    rw [beta,if_pos (by decide : (0:ℕ)<2),← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonneg hγ δ.le)
  have coeff : 1/2 ≤ beta γ t 0*(S 1) := by
    nlinarith only [first,mul_le_mul_of_nonneg_right hb (show 0 ≤ S 1 by linarith)]
  have update := (strong_step J b (history t U 0) (U 1) (U 0) (S 1) (S 0)
    (theta 0) (k 0) 1 γ (beta γ t 0) (sol.weak_step 0 (by omega))).1
  have step : d = -(stokesOperator J Q+(beta γ t 0*(S 1)) • G) := by
    change U 1-U 0+k 0 • ((1:ℝ) • stokesOperator J Q+
      (beta γ t 0*stepScalar S 0) • G)=0 at update
    have sm : stepScalar S 0=S 1 := by simp [stepScalar,theta]
    rw [one_smul,sm] at update
    dsimp only [d]
    rw [eq_neg_of_add_eq_zero_left update,smul_neg,smul_smul,one_div,
      inv_mul_cancel₀ (kp 0).ne',one_smul]
  have force : (beta γ t 0*(S 1)) • G = -d-stokesOperator J Q := by
    rw [step]
    abel
  have tri := norm_sub_le (-d) (stokesOperator J Q)
  rw [← force,norm_neg,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ beta γ t 0*(S 1) by linarith)] at tri
  have half : ‖G‖/2 ≤ ‖d‖+‖stokesOperator J Q‖ := by
    linarith only [tri,mul_le_mul_of_nonneg_right coeff (norm_nonneg G)]
  have forceSq : ‖G‖^2 ≤ 8*(‖d‖^2+‖stokesOperator J Q‖^2) := by
    nlinarith only [pow_le_pow_left₀ (by positivity : 0 ≤ ‖G‖/2) half 2,
      sq_nonneg (‖d‖-‖stokesOperator J Q‖)]
  have h0 : (0:ℕ) ∈ Finset.range (N+2) := Finset.mem_range.mpr (by omega)
  have stokesSum := Finset.single_le_sum (f := fun i =>
    k i*‖stokesOperator J (stepVelocity U i)‖^2) (fun i _ => by
      exact mul_nonneg (kp i).le (sq_nonneg _)) h0
  have diffSum := Finset.single_le_sum (f := fun i =>
    k i*‖(1/k i) • (U (i+1)-U i)‖^2) (fun i _ => by
      exact mul_nonneg (kp i).le (sq_nonneg _)) h0
  have scalarSum : 0 ≤ ∑ i ∈ Finset.range (N+2), k i*((S (i+1)-S i)/k i)^2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (kp i).le (sq_nonneg _))
  have lower :
      k 0*‖d‖^2+k 0*‖stokesOperator J Q‖^2 ≤ strongSum (N+2) t J U S := by
    change k 0*‖stokesOperator J Q‖^2 ≤ _ at stokesSum
    change k 0*‖d‖^2 ≤ _ at diffSum
    unfold strongSum
    change _ ≤ (∑ i ∈ Finset.range (N+2),k i*‖stokesOperator J (stepVelocity U i)‖^2)+
      (∑ i ∈ Finset.range (N+2),k i*‖(1/k i) • (U (i+1)-U i)‖^2)+
      (∑ i ∈ Finset.range (N+2),k i*((S (i+1)-S i)/k i)^2)
    linarith only [stokesSum,diffSum,scalarSum]
  rw [← k0]
  dsimp only [G] at forceSq
  calc
    _ ≤ k 0*(8*(‖d‖^2+‖stokesOperator J Q‖^2)) := mul_le_mul_of_nonneg_left forceSq (kp 0).le
    _ = 8*(k 0*‖d‖^2+k 0*‖stokesOperator J Q‖^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left lower (by norm_num)

end

/-- The uniform scalar rate estimate keeps the first multiplier away from zero
when the startup step is small independently of the spatial discretization. -/
theorem first_scalar_lower {δ M : ℝ} {S : ℕ → ℝ} (pos : 0 < δ) (init : S 0 = 1)
    (small : δ * (2 * (1 + M)) ≤ 1) (rate : |(S 1 - S 0) / δ| ≤ M) : 1/2 ≤ S 1 := by
  rw [abs_div, abs_of_pos pos, init] at rate
  linarith only [(div_le_iff₀ pos).mp rate, neg_abs_le (S 1 - 1), small, pos.le]

set_option maxHeartbeats 1600000 in
/-- For a numerical trajectory with bounded nodal energy and weighted maximum
norms, the strong sum is uniformly bounded exactly when the squared first
explicit load multiplied by the startup step is uniformly bounded. The
constant is chosen before the spaces, the time grid and the initial load. -/
theorem initial_load_criterion {T γ K M L α G D R P g V₀ S₀ : ℝ}
    (hT : 0 < T) (hγ : 0 ≤ γ) (hK : 0 ≤ K) (hM : 0 ≤ M) (hR : 0 ≤ R) :
    ∃ C ≥ 0, ∀ {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      (N : ℕ) (t : ℕ → ℝ) (τ : ℝ) (J : H ≃L[ℝ] V)
      (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H) (linf : Seminorm ℝ V)
      (U : ℕ → V) (S : ℕ → ℝ) (u₀ : V),
      TwoSidedMesh N t T τ α G D R P g V₀ S₀ →
      τ ≤ 1/(2*(1+M)) → ‖u₀‖^2 ≤ L →
      Trajectory (N+2) t 1 γ u₀ (fun v z => stiffnessForm J v z)
        (fun a v z => convectionForm J b a v z) U S →
      (∀ i ≤ N+2, ‖J.symm (U i)‖ ≤ M) →
      (∀ i ≤ N+2, Real.sqrt (min 1 (t i))*(linf (U i))^2 ≤ M) →
      (∀ y, ‖convectionOperator J b y y‖ ≤ K*linf y*‖J.symm y‖) →
      |(S 1-S 0)/t 1| ≤ M →
      let I := t 1*‖stepLoad J b t U 0‖^2
      I ≤ C*strongSum (N+2) t J U S ∧ strongSum (N+2) t J U S ≤ C*(1+I) := by
  let A := 1+2*R
  let B₀ := K^2*M^2*M
  let B₁ := K^2*(A*M)^2*(A^2*M)
  let W := max 0 ((1+(1:ℝ)^2*Real.sqrt (max D T))*(∫ x in (0:ℝ)..T,1+x^(-(1/2:ℝ))))
  let B := B₀+B₁*W
  have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
  have hB₁ : 0 ≤ B₁ := by dsimp [B₁]; positivity
  have hB : 0 ≤ B := add_nonneg hB₀ (mul_nonneg hB₁ (le_max_left _ _))
  obtain ⟨Z,hZ,sums⟩ := strong_sums_linear_load T 1 γ (L+1) (M^2)
    hT.le zero_lt_one hγ (sq_nonneg M)
  let C := max 8 (Z*(1+B))
  refine ⟨C,(by norm_num : (0:ℝ)≤8).trans (le_max_left _ _),?_⟩
  intro H V _ _ _ _ _ _ N t τ J b linf U S u₀ mesh small mass sol nodes vmax conv weak
  dsimp only
  let I := t 1*‖stepLoad J b t U 0‖^2
  have tpos (i : ℕ) : 0 < t (i+1) := by
    rw [← mesh.zero]
    exact mesh.increasing (Nat.zero_lt_succ i)
  have kp (i : ℕ) : 0 < stepSize t i := sub_pos.mpr (mesh.increasing (Nat.lt_succ_self i))
  have δ := tpos 0
  have hI : 0 ≤ I := mul_nonneg δ.le (sq_nonneg _)
  have smallδ := mesh.start_le.trans small
  have den : 0 < 2*(1+M) := by positivity
  have deltaScaled := (le_div_iff₀ den).mp smallδ
  have δ1 : t 1 ≤ 1 := by nlinarith only [deltaScaled,mul_nonneg δ.le hM]
  have first := first_scalar_lower δ sol.initialS deltaScaled weak
  have lower := first_load_le_strong_sum J b hγ mesh.zero mesh.increasing sol first
  have strongNonneg := strongSum_nonneg (N+2) mesh.increasing J U S
  constructor
  · exact lower.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) strongNonneg)
  · have start₁ : t 1*‖stepLoad J b t U 1‖^2 ≤ B₀ := by
      have bd := vmax 1 (by omega)
      rw [min_eq_right δ1] at bd
      have wt := square_weighted_load J b linf (U 1) hK (Real.sqrt_nonneg _) (nodes 1 (by omega))
        bd (conv (U 1))
      have δrt : t 1 ≤ Real.sqrt (t 1) := by
        have x := Real.mul_self_sqrt δ.le
        have r : Real.sqrt (t 1) ≤ 1 := by simpa using Real.sqrt_le_sqrt δ1
        nlinarith only [x,mul_le_mul_of_nonneg_left r (Real.sqrt_nonneg (t 1))]
      simpa [stepLoad,history,B₀] using
        (mul_le_mul_of_nonneg_right δrt (sq_nonneg ‖convectionOperator J b (U 1) (U 1)‖)).trans wt
    have regular (i : ℕ) (hi : i < N) :
        ‖stepLoad J b t U (i+2)‖^2 ≤ B₁/Real.sqrt (sigmaOld t i) := by
      let σ := sigmaOld t i
      let Y := history t U (i+2)
      let c := regRatio t i/2
      let A₀ := Real.sqrt (M/Real.sqrt σ)
      have sigp : 0 < σ := sigma_pos mesh.toMeshBounds i
      have sqrtp := Real.sqrt_pos.mpr sigp
      have c0 : 0 ≤ c := by
        unfold c regRatio regK
        exact div_nonneg (div_nonneg (sub_nonneg.mpr (mesh.increasing.monotone (by omega)))
          (sub_nonneg.mpr (mesh.increasing.monotone (by omega)))) (by norm_num)
      have cR : c ≤ R := mesh.ratio i hi
      have expand : Y = (1+c) • U (i+2)-c • U (i+1) := by
        simp [Y,history,regRatio,regK,c,show ¬i+2<2 by omega]
      have yE : ‖J.symm Y‖ ≤ A*M := by
        rw [expand,map_sub,map_smul,map_smul]
        exact predictor_norm _ _ c0 cR hM (nodes _ (by omega)) (nodes _ (by omega))
      have maxAt (j : ℕ) (lo : i+1 ≤ j) (hj : j ≤ N+2) : linf (U j) ≤ A₀ := by
        have compare : σ ≤ min 1 (t j) := min_le_min_left _ (mesh.increasing.monotone lo)
        have upper := (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt compare)
          (sq_nonneg (linf (U j)))).trans (vmax j hj)
        exact (Real.le_sqrt (apply_nonneg linf _) (div_nonneg hM sqrtp.le)).mpr
          ((le_div_iff₀ sqrtp).mpr (by linarith only [upper]))
      have yMax : linf Y ≤ A*A₀ := by
        rw [expand]
        exact predictor_seminorm linf _ _ c0 cR (Real.sqrt_nonneg _)
          (maxAt _ (by omega) (by omega)) (maxAt _ le_rfl (by omega))
      have weightedMax : Real.sqrt σ*(linf Y)^2 ≤ A^2*M := by
        have power := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (apply_nonneg linf _) yMax 2) sqrtp.le
        apply power.trans_eq
        dsimp only [A₀]
        rw [mul_pow,Real.sq_sqrt (div_nonneg hM sqrtp.le)]
        field_simp [sqrtp.ne']
      apply (le_div_iff₀ sqrtp).mpr
      rw [mul_comm]
      exact square_weighted_load J b linf Y hK sqrtp.le yE weightedMax (conv Y)
    have weight :
        ∑ i ∈ Finset.range N, regK t i*(1+(1:ℝ)/Real.sqrt (sigmaOld t i)) ≤ W := by
      apply le_trans _ (le_max_right _ _)
      simpa only [one_pow] using mesh_gronwall_budget mesh.toMeshBounds 1 hT N le_rfl
    have tail :
        ∑ i ∈ Finset.range N, regK t i*‖stepLoad J b t U (i+2)‖^2 ≤ B₁*W := by
      calc
        _ ≤ ∑ i ∈ Finset.range N, B₁*(regK t i*(1+(1:ℝ)/Real.sqrt (sigmaOld t i))) := by
          apply Finset.sum_le_sum
          intro i hi
          have ki : 0 ≤ regK t i := (kp (i+2)).le
          calc
            _ ≤ regK t i*(B₁/Real.sqrt (sigmaOld t i)) :=
              mul_le_mul_of_nonneg_left (regular i (Finset.mem_range.mp hi)) ki
            _ ≤ regK t i*(B₁*(1+(1:ℝ)/Real.sqrt (sigmaOld t i))) := by
              apply mul_le_mul_of_nonneg_left _ ki
              simpa only [mul_add,mul_one,div_eq_mul_inv,one_mul] using
                (le_add_of_nonneg_left hB₁ : B₁/Real.sqrt (sigmaOld t i) ≤
                  B₁+B₁/Real.sqrt (sigmaOld t i))
            _ = _ := by ring
        _ = B₁*(∑ i ∈ Finset.range N, regK t i*(1+(1:ℝ)/Real.sqrt (sigmaOld t i))) :=
          (Finset.mul_sum _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left weight hB₁
    have full : ∑ i ∈ Finset.range (N+2),stepSize t i*‖stepLoad J b t U i‖^2 ≤ I+B := by
      rw [show N+2=2+N by omega,Finset.sum_range_add]
      simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add]
      change (t 1-t 0)*‖stepLoad J b t U 0‖^2+(t 2-t 1)*‖stepLoad J b t U 1‖^2+
        (∑ i ∈ Finset.range N,stepSize t (2+i)*‖stepLoad J b t U (2+i)‖^2) ≤ I+B
      rw [mesh.zero,sub_zero,← mesh.equal_start]
      simp_rw [Nat.add_comm 2]
      change I+t 1*‖stepLoad J b t U 1‖^2+
        (∑ i ∈ Finset.range N,regK t i*‖stepLoad J b t U (i+2)‖^2) ≤ I+B
      exact (add_le_add (add_le_add_left start₁ I) tail).trans_eq (by dsimp [B]; ring)
    have initialEnergy : ‖J.symm u₀‖^2 ≤ M^2 := by
      rw [← sol.initialU]
      exact pow_le_pow_left₀ (norm_nonneg _) (nodes 0 (by omega)) 2
    have estimate := sums (N+2) t J b U S u₀ (I+B) (add_nonneg hI hB)
      mesh.zero mesh.endTime mesh.increasing (add_le_add_right mass 1) initialEnergy sol full
    have aff : 1+(I+B) ≤ (1+B)*(1+I) := by nlinarith only [mul_nonneg hI hB]
    exact estimate.trans ((mul_le_mul_of_nonneg_left aff hZ).trans
      ((by ring : Z*((1+B)*(1+I))=(Z*(1+B))*(1+I)).le.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))))

end CNSAV
