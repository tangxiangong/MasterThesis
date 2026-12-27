import CNSAV.PressureTime

/-! Full-test residuals from the sampled stiffness, predictor and scalar
errors. The pressure approximation is accounted for separately. -/
namespace CNSAV.PressurePair
open scoped RealInnerProductSpace BigOperators

variable {X E P Q : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    {C : ℝ} {D : PressurePair X P Q C} {inc : X →ₗ[ℝ] E}

/-- The consistency residual must be estimated on all mixed tests.
The two nonlinear errors are the predictor difference paired with the
sampled scalar and the scalar error paired with numerical convection. -/
theorem full_defect (L U : X → ℝ) (w W x y : X) (b : X → X → X → ℝ)
    {β s S a ρ d K : ℝ} (hk : 0 ≤ K) (coef : |β*s| ≤ K)
    (space : ∀ v, |L v-U v| ≤ a*‖v‖)
    (consistency : ∀ v, |U v-(⟪w,v⟫+β*s*b x x v)| ≤ ρ*‖v‖)
    (predictor : ∀ v, |b x x v-b y y v| ≤ d*‖v‖)
    (history : ∀ v, |β*b y y v| ≤ K*‖v‖) (v : X) :
    |L v-(⟪W,v⟫+β*S*b y y v)| ≤
      (a+ρ+‖w-W‖+K*d+K*|s-S|)*‖v‖ := by
  have id : L v-(⟪W,v⟫+β*S*b y y v) =
      (L v-U v)+(U v-(⟪w,v⟫+β*s*b x x v))+⟪w-W,v⟫+
      β*s*(b x x v-b y y v)+(s-S)*(β*b y y v) := by rw [inner_sub_left]; ring
  have p := mul_le_mul coef (predictor v) (abs_nonneg _) hk
  have r := mul_le_mul_of_nonneg_left (history v) (abs_nonneg (s-S))
  rw [id]
  refine (abs_add_le _ _).trans ?_
  have t := (abs_add_le _ _).trans (add_le_add (space v) (consistency v))
  have t' := (abs_add_le _ _).trans (add_le_add t (abs_real_inner_le_norm (w-W) v))
  rw [← abs_mul] at p r
  exact (add_le_add ((abs_add_le _ _).trans (add_le_add t' p)) r).trans_eq (by ring)

/-- Sum the five defects and the pressure best-approximation term.
Each sequence is already scaled by its own continuity constant. -/
theorem defect_budget (s : Finset ℕ) (k a b c d e f : ℕ → ℝ)
    (hk : ∀ i ∈ s, 0 ≤ k i) {S T : ℝ}
    (spatial : ∑ i ∈ s,k i*((a i)^2+(f i)^2) ≤ S^2)
    (temporal : ∑ i ∈ s,k i*((b i)^2+(c i)^2+(d i)^2+(e i)^2) ≤ T^2) :
    ∑ i ∈ s,k i*(a i+b i+c i+d i+e i+f i)^2 ≤ 6*(S^2+T^2) := by
  have six (a b c d e f : ℝ) :
      (a+b+c+d+e+f)^2 ≤ 6*((a^2+f^2)+(b^2+c^2+d^2+e^2)) := by
    nlinarith only [sq_nonneg (a-f),sq_nonneg (b-c),sq_nonneg (d-e),
      sq_nonneg ((a+f)-(b+c)),sq_nonneg ((a+f)-(d+e)),sq_nonneg ((b+c)-(d+e))]
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add spatial temporal) (by norm_num : (0:ℝ) ≤ 6))
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  apply (mul_le_mul_of_nonneg_left (six _ _ _ _ _ _) (hk i hi)).trans_eq
  ring

/-- Construct the analytic transfer data from the continuous Stokes
energy identity, the Fortin mass approximation and the three terms of
Green's formula. The trace bound and the Neumann lift estimates are
continuous-space inputs, separate from the momentum discretization. -/
theorem stokes_test_of_green (D : PressurePair X P Q C) (inc : X →ₗ[ℝ] E) (d z : E)
    (w : X) {h ε M Z T : ℝ} (hz : 0 ≤ Z) (ht : 0 ≤ T) (hd : ‖d‖ ≤ M)
    (kernel : ∀ q, D.test w (D.embed q)=0) (stable : ‖w‖ ≤ C*Z)
    (energy : Z^2=⟪d,z⟫) (fortin : ‖z-inc w‖ ≤ C*h*Z)
    (trace : T^2 ≤ C*Z*M)
    (green : ∀ v, ∃ a b c : ℝ, ⟪d,inc v⟫=a+b-c ∧ |a| ≤ C*ε*M*‖v‖ ∧
      |b| ≤ C*Z*‖v‖ ∧ |c| ≤ C*T*‖v‖) :
    Nonempty (D.StokesTest inc d h ε M) := by
  refine ⟨⟨Z,T,w,hz,ht,kernel,stable,?_,trace,?_⟩⟩
  · have a := (abs_real_inner_le_norm d (z-inc w)).trans
      (mul_le_mul hd fortin (norm_nonneg _) ((norm_nonneg _).trans hd))
    rw [inner_sub_right] at a
    linarith only [energy,(le_abs_self _).trans a,le_abs_self ⟪d,inc w⟫]
  · intro v
    obtain ⟨a,b,c,eq,ha,hb,hc⟩ := green v
    rw [eq]
    exact ((abs_sub _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add ha hb)) hc)).trans_eq (by ring)

/-- With a bounded mass velocity rate, inf-sup controls the physical
pressure without elliptic assumptions on a Neumann problem. -/
theorem pressure_stability (D : PressurePair X P Q C) (inc : X →ₗ[ℝ] E)
    (d : E) (L F : X → ℝ) (ph : Q) {R B : ℝ} (hr : 0 ≤ R) (hb : 0 ≤ B)
    (scheme : ∀ v, ⟪d,inc v⟫+L v-D.test v (D.embed ph)=F v)
    (mass : ∀ v, ‖inc v‖ ≤ C*‖v‖) (op : ∀ v, |L v| ≤ R*‖v‖)
    (load : ∀ v, |F v| ≤ B*‖v‖) :
    ‖ph‖ ≤ C*(C*‖d‖+R+B) := by
  have hc := zero_le_one.trans D.one_le
  have weak v : |D.test v ((0:P)-D.embed ph)| ≤ (C*‖d‖+R+B)*‖v‖ := by
    have t := (abs_real_inner_le_norm d (inc v)).trans
      (mul_le_mul_of_nonneg_left (mass v) (norm_nonneg _))
    rw [map_sub,map_zero,zero_sub,abs_neg,
      show D.test v (D.embed ph) = ⟪d,inc v⟫+L v-F v by linarith only [scheme v]]
    exact ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add t (op v)))
      (load v))).trans_eq (by ring)
  have h := D.estimate (0:Q) (by positivity : 0 ≤ C*‖d‖+R+B) weak
  simpa using h

/-- An exactly representable pressure gradient changes only the
multiplier when added to the full weak load. -/
theorem shift_gradient (D : PressurePair X P Q C) (inc : X →ₗ[ℝ] E)
    (d : E) (L F : X → ℝ) (ph q : Q)
    (scheme : ∀ v, ⟪d,inc v⟫+L v-D.test v (D.embed ph)=F v) (v : X) :
    ⟪d,inc v⟫+L v-D.test v (D.embed (ph+q))=F v-D.test v (D.embed q) := by
  rw [map_add,map_add,← sub_sub,scheme]

/-- With divergence inclusion the orthogonal pressure projection preserves
every gradient load on the full test space. The velocity and scalar terms
are therefore unchanged by a shift of the discrete pressure. -/
theorem shift_projected_gradient (D : PressurePair X P Q C) (inc : X →ₗ[ℝ] E)
    (d : E) (L F : X → ℝ) (ph : Q) (χ : P) (q : Q)
    (divergence : ∀ v, ∃ z : Q, ∀ p, D.test v p = ⟪p,D.embed z⟫)
    (projection : ∀ z, ⟪χ-D.embed q,D.embed z⟫ = 0)
    (scheme : ∀ v, ⟪d,inc v⟫+L v-D.test v (D.embed ph)=F v) (v : X) :
    ⟪d,inc v⟫+L v-D.test v (D.embed (ph+q))=F v-D.test v χ := by
  obtain ⟨z,hz⟩ := divergence v
  have h := projection z
  rw [inner_sub_left,sub_eq_zero] at h
  rw [D.shift_gradient inc d L F ph q scheme,hz,hz,h]

/-- An impulse with representable potential q is exact after integration
over the step. Its squared mean-pressure cost grows as the step shrinks. -/
theorem impulse_cost (q : Q) {k : ℝ} (hk : 0 < k) :
    k • ((1/k) • q) = q ∧ k*‖(1/k) • q‖^2 = ‖q‖^2/k := by
  constructor
  · rw [smul_smul,mul_one_div_cancel hk.ne',one_smul]
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 1/k)]
    field_simp

end CNSAV.PressurePair
