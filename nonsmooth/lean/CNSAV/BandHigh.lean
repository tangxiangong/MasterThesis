import CNSAV.Band
import CNSAV.StrongTrajectory

/-! Bounds for the high-frequency part of the numerical velocity. -/
namespace CNSAV
open scoped RealInnerProductSpace

section ProjectedStep

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem stage_norm_difference (x y : V) {θ : ℝ}
    (hθ : 0 ≤ 2*θ-1) (hθ₁ : θ ≤ 1) :
    ‖x‖-‖y‖ ≤ 2*‖stage θ x y‖ := by
  have hθ₀ : 0 ≤ θ := by linarith
  have eq : stage θ x y-(1-θ) • y=θ • x := by simp [stage]
  have tri := norm_sub_le (stage θ x y) ((1-θ) • y)
  rw [eq,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg hθ₀,abs_of_nonneg (sub_nonneg.mpr hθ₁)] at tri
  nlinarith only [tri,mul_nonneg hθ (add_nonneg (norm_nonneg x) (norm_nonneg y))]

private theorem projected_step_growth (A : V →L[ℝ] V) (x y f : V) {θ k r : ℝ}
    (hθ : 0 ≤ 2*θ-1) (hθ₁ : θ ≤ 1) (hk : 0 < k) (hr : 0 < r)
    (coercive : r*‖stage θ x y‖^2 ≤ ⟪A (stage θ x y),stage θ x y⟫)
    (eq : x-y+k • (A (stage θ x y)+f)=0) :
    ‖x‖ ≤ ‖y‖+2*‖f‖/r := by
  by_cases h : ‖x‖ ≤ ‖y‖
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  let q := stage θ x y
  change r*‖q‖^2 ≤ ⟪A q,q⟫ at coercive
  change x-y+k • (A q+f)=0 at eq
  have time : 0 ≤ ⟪x-y,q⟫ := by
    have pol := polarization θ x y
    change 2 * ⟪x-y,q⟫ = _ at pol
    linarith only [pol,pow_le_pow_left₀ (norm_nonneg y) (lt_of_not_ge h).le 2,
      mul_nonneg hθ (sq_nonneg ‖x-y‖)]
  have eqTest := congrArg (fun v : V => ⟪v,q⟫) eq
  simp only [inner_add_left,real_inner_smul_left,inner_zero_left] at eqTest
  have fTest := (abs_le.mp (abs_real_inner_le_norm f q)).1
  have product : (r*‖q‖)*‖q‖ ≤ ‖f‖*‖q‖ := by
    apply le_of_mul_le_mul_left _ hk
    nlinarith only [time,eqTest,mul_le_mul_of_nonneg_left coercive hk.le,
      mul_le_mul_of_nonneg_left fTest hk.le]
  have bound : ‖q‖ ≤ ‖f‖/r := by
    by_cases zero : ‖q‖ = 0
    · rw [zero]; positivity
    · apply (le_div_iff₀ hr).mpr
      simpa only [mul_comm ‖q‖ r] using
        le_of_mul_le_mul_right product (lt_of_le_of_ne (norm_nonneg _) (Ne.symm zero))
  have tri := stage_norm_difference x y hθ hθ₁
  rw [mul_div_assoc]
  linarith only [tri,bound]

private theorem projected_startup (A : V →L[ℝ] V) (x y f : V) {k r : ℝ}
    (hk : 0 < k) (hr : 0 < r) (coercive : r*‖x‖^2 ≤ ⟪A x,x⟫)
    (eq : x-y+k • (A x+f)=0) :
    ‖x‖ ≤ ‖y‖/(k*r)+‖f‖/r := by
  have eqTest := congrArg (fun v : V => ⟪v,x⟫) eq
  simp only [inner_add_left,inner_sub_left,real_inner_smul_left,inner_zero_left,
    real_inner_self_eq_norm_sq] at eqTest
  have yTest := (abs_le.mp (abs_real_inner_le_norm y x)).2
  have fTest := (abs_le.mp (abs_real_inner_le_norm f x)).1
  have product : ((k*r)*‖x‖)*‖x‖ ≤ (‖y‖+k*‖f‖)*‖x‖ := by
    nlinarith only [eqTest,yTest,sq_nonneg ‖x‖,mul_le_mul_of_nonneg_left coercive hk.le,
      mul_le_mul_of_nonneg_left fTest hk.le]
  by_cases zero : ‖x‖ = 0
  · rw [zero]; positivity
  calc
    ‖x‖ ≤ (‖y‖+k*‖f‖)/(k*r) := by
      apply (le_div_iff₀ (mul_pos hk hr)).mpr
      simpa only [mul_comm ‖x‖ (k*r)] using
        le_of_mul_le_mul_right product (lt_of_le_of_ne (norm_nonneg _) (Ne.symm zero))
    _ = ‖y‖/(k*r)+‖f‖/r := by field_simp

end ProjectedStep

section Trajectory

variable {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

private theorem band_load (J : H ≃L[ℝ] V)
    (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H) {K M r : ℝ} (B : StokesBand J r)
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hr : 0 < r)
    (pair : ∀ y z, |⟪convectionOperator J b y y,z⟫| ≤
      K*‖J.symm y‖^2*Real.sqrt (‖z‖*‖J.symm z‖))
    {y : V} (hy : ‖J.symm y‖ ≤ M) :
    ‖B.P (convectionOperator J b y y)‖ ≤ 2*K*M^2*Real.sqrt (Real.sqrt r) := by
  let g := convectionOperator J b y y
  let z := B.P g
  have energy : ‖J.symm z‖ ≤ 2 * Real.sqrt r * ‖z‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,mul_pow,Real.sq_sqrt hr.le,← stokesOperator_energy J]
    have tested := le_abs_self ⟪stokesOperator J z,z⟫
    have cs := abs_real_inner_le_norm (stokesOperator J z) z
    have upper := mul_le_mul_of_nonneg_right (B.upper g) (norm_nonneg z)
    change ‖stokesOperator J z‖*‖z‖ ≤ (2*r*‖z‖)*‖z‖ at upper
    nlinarith only [tested,cs,upper,mul_nonneg hr.le (sq_nonneg ‖z‖)]
  have quarter : Real.sqrt (‖z‖*‖J.symm z‖) ≤ 2 * Real.sqrt (Real.sqrt r) * ‖z‖ := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity),mul_pow,mul_pow,Real.sq_sqrt (Real.sqrt_nonneg _)]
    nlinarith only [mul_le_mul_of_nonneg_left energy (norm_nonneg z),
      mul_nonneg (Real.sqrt_nonneg r) (sq_nonneg ‖z‖)]
  have normSq := pair y z
  change |⟪g,B.P g⟫| ≤ _ at normSq
  rw [B.orth,abs_of_nonneg (sq_nonneg _)] at normSq
  change ‖z‖^2 ≤ K*‖J.symm y‖^2*Real.sqrt (‖z‖*‖J.symm z‖) at normSq
  have hysq := pow_le_pow_left₀ (norm_nonneg _) hy 2
  have product : ‖z‖*‖z‖ ≤ (2*K*M^2*Real.sqrt (Real.sqrt r))*‖z‖ := by
    calc
      ‖z‖*‖z‖ ≤ K*‖J.symm y‖^2*Real.sqrt (‖z‖*‖J.symm z‖) := by
        simpa only [pow_two] using normSq
      _ ≤ (K*M^2)*(2*Real.sqrt (Real.sqrt r)*‖z‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hysq hK) quarter (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by ring
  change ‖z‖ ≤ _
  by_cases zero : ‖z‖ = 0
  · rw [zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK) (pow_nonneg hM 2))
      (Real.sqrt_nonneg _)
  · exact le_of_mul_le_mul_right product
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm zero))

/-- A positive-time graph bound controls the high-frequency contribution
of the semidiscrete reference. The lower band edge supplies a half power. -/
theorem high_band_reference {J : H ≃L[ℝ] V} {r : ℝ} (B : StokesBand J r)
    (v : V) (hr : 0 < r) {δ Z : ℝ} (hd : 0 < δ)
    (bound : δ*‖stokesOperator J v‖^2 ≤ Z) :
    Real.sqrt r * ‖B.P v‖ ≤ Real.sqrt Z*(δ*r)^(-(1/2:ℝ)) := by
  let A := stokesOperator J
  have normA : r*‖B.P v‖ ≤ ‖A v‖ := by
    by_cases zero : ‖B.P v‖=0
    · simp [zero]
    · have lower := B.lower v
      rw [← stokesOperator_energy J,← B.commute] at lower
      have mass : r*‖B.P v‖^2 ≤ ‖A v‖*‖B.P v‖ :=
        lower.trans ((le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (B.mass _) (norm_nonneg _))))
      apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm zero))
      nlinarith only [mass]
  have hZ : 0 ≤ Z := (mul_nonneg hd.le (sq_nonneg _)).trans bound
  have graph : Real.sqrt δ * ‖A v‖ ≤ Real.sqrt Z := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rwa [mul_pow,Real.sq_sqrt hd.le,Real.sq_sqrt hZ]
  have scale : 0 < Real.sqrt δ * Real.sqrt r :=
    mul_pos (Real.sqrt_pos.mpr hd) (Real.sqrt_pos.mpr hr)
  rw [Real.rpow_neg (mul_nonneg hd.le hr.le),← Real.sqrt_eq_rpow,Real.sqrt_mul hd.le,
    ← div_eq_mul_inv]
  apply (le_div_iff₀ scale).mpr
  calc
    _ = Real.sqrt δ*(r*‖B.P v‖) := by
      nlinarith only [congrArg (fun x : ℝ => Real.sqrt δ*‖B.P v‖*x) (Real.sq_sqrt hr.le)]
    _ ≤ _ := (mul_le_mul_of_nonneg_left normA (Real.sqrt_nonneg _)).trans graph

set_option maxHeartbeats 1250000 in
/-- Step one damps the initial high-frequency velocity. Each subsequent
step increases the projected norm by at most the band load divided by
its lower Stokes eigenvalue, up to the factor two from its midpoint.
The constants are fixed before choosing the spaces, band, or grid. -/
theorem high_band_trajectory (T γ K M E₀ H₀ : ℝ)
    (hγ : 0 ≤ γ) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hE₀ : 0 ≤ E₀) (hH₀ : 0 ≤ H₀) :
    ∃ C ≥ 0, ∀ {H V : Type}
      [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      (N : ℕ) (t : ℕ → ℝ) (J : H ≃L[ℝ] V)
      (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H)
      (U : ℕ → V) (S : ℕ → ℝ) (u₀ : V) (r : ℝ) (B : StokesBand J r),
      0 < r → t 0 = 0 → t (N+2) = T → StrictMono t →
      ‖u₀‖^2+1 ≤ E₀ → ‖J.symm u₀‖ ≤ H₀ →
      Trajectory (N+2) t 1 γ u₀ (fun v z => stiffnessForm J v z)
        (fun a v z => convectionForm J b a v z) U S →
      (∀ y z, |⟪convectionOperator J b y y,z⟫| ≤
        K*‖J.symm y‖^2*Real.sqrt (‖z‖*‖J.symm z‖)) →
      (∀ i < N+2, ‖J.symm (history t U i)‖ ≤ M) →
      ∀ i, 0 < i → i ≤ N+2 →
        Real.sqrt r * ‖B.P (U i)‖ ≤ C*((t 1*r)⁻¹ + ((N : ℝ)+2)*r^(-(1/4:ℝ))) := by
  let Cβ := Real.exp (γ*T)*(1+E₀)
  let D := 4*Cβ*K*M^2
  have hD : 0 ≤ D := by dsimp [D,Cβ]; positivity
  refine ⟨H₀+D,add_nonneg hH₀ hD,?_⟩
  intro H V _ _ _ _ _ _ N t J b U S u₀ r B hr ht₀ htT mono initialMass initialEnergy sol
    pair historyBound
  let A := stokesOperator J
  let f := fun i => (beta γ t i*stepScalar S i) • B.P (stepLoad J b t U i)
  let amp := D*Real.sqrt (Real.sqrt r)/r
  have hAmp : 0 ≤ amp := by dsimp [amp]; positivity
  have kpos i : 0 < stepSize t i := sub_pos.mpr (mono (Nat.lt_succ_self i))
  have δpos : 0 < t 1 := by rw [← ht₀]; exact mono (by decide)
  have coeff i (hi : i < N+2) : |beta γ t i*stepScalar S i| ≤ Cβ := by
    have t_left := (mono.monotone hi.le).trans_eq htT
    have t_right := (mono.monotone (Nat.succ_le_of_lt hi)).trans_eq htT
    have bd : |beta γ t i| ≤ Real.exp (γ*T) := by
      unfold beta
      rw [abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ hγ
      split <;> linarith
    have stage_bound := (stage_bounds (N+2) t 1 γ u₀ _ _ U S E₀ sol zero_le_one hγ
      (fun v => (stiffnessForm_norm J v).symm ▸ sq_nonneg _) initialMass i hi).2
    rw [abs_mul]
    have sqrtBd : Real.sqrt E₀ ≤ 1+E₀ := by
      nlinarith only [Real.sq_sqrt hE₀,sq_nonneg (Real.sqrt E₀-1)]
    exact mul_le_mul bd (stage_bound.trans sqrtBd) (abs_nonneg _) (Real.exp_pos _).le
  have load i (hi : i < N+2) : 2*‖f i‖/r ≤ amp := by
    have band := band_load J b B hK hM hr pair (historyBound i hi)
    have hBound := mul_le_mul (coeff i hi) band (norm_nonneg _) (by dsimp [Cβ]; positivity)
    change |beta γ t i*stepScalar S i| * ‖B.P (stepLoad J b t U i)‖ ≤ _ at hBound
    dsimp only [f,amp]
    rw [norm_smul,Real.norm_eq_abs]
    apply div_le_div_of_nonneg_right _ hr.le
    dsimp [D]
    linarith only [hBound]
  have momentum i (hi : i < N+2) :
      B.P (U (i+1))-B.P (U i) + stepSize t i •
        (A (stage (theta i) (B.P (U (i+1))) (B.P (U i)))+f i)=0 := by
    have strong := (strong_step J b (history t U i) (U (i+1)) (U i)
      (S (i+1)) (S i) (theta i) (stepSize t i) 1 γ (beta γ t i) (sol.weak_step i hi)).1
    have projected := congrArg B.P strong
    simpa only [map_add,map_sub,map_smul,map_zero,one_smul,B.commute,
      stepScalar,stepLoad,stage,A,f] using projected
  have coercive i : r*‖stage (theta i) (B.P (U (i+1))) (B.P (U i))‖^2 ≤
      ⟪A (stage (theta i) (B.P (U (i+1))) (B.P (U i))),
        stage (theta i) (B.P (U (i+1))) (B.P (U i))⟫ := by
    rw [show A=stokesOperator J from rfl,stokesOperator_energy J]
    simpa only [stepVelocity,stage,map_add,map_smul] using B.lower (stepVelocity U i)
  have start : ‖B.P (U 1)‖ ≤ ‖B.P (U 0)‖/(t 1*r)+amp := by
    have hz : theta 0=1 := by norm_num [theta]
    have eq := momentum 0 (by omega)
    have co := coercive 0
    simp only [Nat.zero_add,hz,stage,one_smul,sub_self,zero_smul,add_zero,stepSize,ht₀,sub_zero] at eq co
    have h := projected_startup A (B.P (U 1)) (B.P (U 0)) (f 0) δpos hr co eq
    have hload := load 0 (by omega)
    rw [mul_div_assoc] at hload
    linarith only [h,hload,div_nonneg (norm_nonneg (f 0)) hr.le]
  have grow i (hi : i < N+2) :
      ‖B.P (U (i+1))‖ ≤ ‖B.P (U i)‖+amp :=
    (projected_step_growth A (B.P (U (i+1))) (B.P (U i)) (f i)
      (step_weights i).2.2 (step_weights i).2.1 (kpos i) hr (coercive i) (momentum i hi)).trans
        (add_le_add_left (load i hi) _)
  have bound i (hi : 0 < i) (hi' : i ≤ N+2) :
      ‖B.P (U i)‖ ≤ ‖B.P (U 0)‖/(t 1*r)+(i : ℝ)*amp := by
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases h : i = 0
      · subst i; simpa using start
      · have last := ih (Nat.pos_of_ne_zero h) (by omega)
        have curr := (grow i (by omega)).trans (add_le_add_right last amp)
        rw [Nat.cast_succ]
        linarith only [curr]
  have initial : Real.sqrt r*‖B.P (U 0)‖ ≤ H₀ := by
    have localBd : Real.sqrt r*‖B.P (U 0)‖ ≤ ‖J.symm (B.P (U 0))‖ := by
      apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
      rw [mul_pow,Real.sq_sqrt hr.le]
      exact B.lower _
    exact localBd.trans ((B.energy _).trans (by simpa only [sol.initialU] using initialEnergy))
  have ampScaled : Real.sqrt r * amp = D * r^(-(1/4:ℝ)) := by
    have quarter : Real.sqrt (Real.sqrt r)=r^(1/4:ℝ) := by
      rw [Real.sqrt_eq_rpow (Real.sqrt r),Real.sqrt_eq_rpow r,← Real.rpow_mul hr.le]
      norm_num
    have pow : Real.sqrt r*Real.sqrt (Real.sqrt r)/r=r^(-(1/4:ℝ)) := by
      rw [quarter,Real.sqrt_eq_rpow,← Real.rpow_add hr,← Real.rpow_sub_one hr.ne']
      norm_num
    dsimp only [amp]
    rw [← pow]
    ring
  intro i hi hi'
  have count : (i:ℝ) ≤ (N:ℝ)+2 := by exact_mod_cast hi'
  have pow0 := Real.rpow_nonneg hr.le (-(1/4:ℝ))
  have inv0 := inv_nonneg.mpr (mul_nonneg δpos.le hr.le)
  calc
    _ ≤ Real.sqrt r*(‖B.P (U 0)‖/(t 1*r)+(i:ℝ)*amp) :=
      mul_le_mul_of_nonneg_left (bound i hi hi') (Real.sqrt_nonneg _)
    _ = (Real.sqrt r*‖B.P (U 0)‖)*(t 1*r)⁻¹+(i:ℝ)*(D*r^(-(1/4:ℝ))) := by
      rw [← ampScaled]
      ring
    _ ≤ H₀*(t 1*r)⁻¹+((N:ℝ)+2)*(D*r^(-(1/4:ℝ))) :=
      add_le_add (mul_le_mul_of_nonneg_right initial inv0)
        (mul_le_mul_of_nonneg_right count (mul_nonneg hD pow0))
    _ ≤ _ := by
      nlinarith only [mul_nonneg hH₀ (mul_nonneg (by positivity : 0 ≤ (N:ℝ)+2) pow0),
        mul_nonneg hD inv0]

end Trajectory
end CNSAV
