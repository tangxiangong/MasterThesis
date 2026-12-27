import CNSAV.Discrete

namespace CNSAV
open scoped RealInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Energy estimate at the two actual Euler–SAV starts. In the second
step the numerical H¹ norm is controlled by dissipation in the first,
so no spatial inverse constant appears in the result. -/
theorem euler_startup_bound (ν γ K L : ℝ) (hν : 0 < ν) (hγ : 0 < γ)
    (hK : 0 ≤ K) (hL : 0 ≤ L) :
    ∃ C ≥ 0, ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (δ : ℝ) (A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
      (w U : ℕ → V) (s S β rs : ℕ → ℝ) (rv : ℕ → V →ₗ[ℝ] ℝ) (h1 : V → ℝ),
      0 < δ → w 0=U 0 → s 0=S 0 →
      (∀ v, 0 ≤ h1 v) → (∀ v u, h1 u ≤ h1 v+h1 (v-u)) →
      (∀ v, A v v=(h1 v)^2) → (∀ u v z, |b u v z| ≤ L*h1 u*h1 v*h1 z) →
      h1 (w 1) ≤ K →
      (∀ i < 2, |β i*s (i+1)| ≤ K ∧ |β i| *h1 (w (i+1)) ≤ K) →
      (∀ i < 2, |rs i| ≤ K ∧ ∀ v, |rv i v| ≤ K*h1 v) →
      (∀ i < 2, S (i+1)-S i+δ*γ*S (i+1)=δ*β i*b (U i) (U i) (U (i+1))) →
      (∀ i < 2, ∀ v, ⟪w (i+1)-w i,v⟫+δ*ν*A (w (i+1)) v+
        δ*β i*s (i+1)*b (w i) (w i) v -
        (⟪U (i+1)-U i,v⟫+δ*ν*A (U (i+1)) v+δ*β i*S (i+1)*b (U i) (U i) v)=δ*rv i v) →
      (∀ i < 2, s (i+1)-s i+δ*γ*s (i+1)=δ*(rs i+β i*b (w i) (w i) (w (i+1)))) →
      let E := fun i => ‖w i-U i‖^2+(s i-S i)^2
      let diss := fun i => δ*(ν*(h1 (w i-U i))^2+γ*(s i-S i)^2)
      E 1+E 2+diss 1+diss 2 ≤ C*δ := by
  let F := (2/ν+2/γ)*K^2
  let M := K+Real.sqrt (F/ν)
  let D := L*(K^2+M^2)
  let C₂ := (2/ν+2/γ)*(K^2+K^2*D^2)
  have f0 : 0 ≤ F := by dsimp [F]; positivity
  have d0 : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨2*F+C₂,by dsimp [C₂]; positivity,?_⟩
  intro V normV innerV δ A b w U s S β rs rv h1 hδ w0 s0 hn triangle stiffness conv hw factors residual num ex es
  let E := fun i => ‖w i-U i‖^2+(s i-S i)^2
  let diss := fun i => δ*(ν*(h1 (w i-U i))^2+γ*(s i-S i)^2)
  have e0 : E 0=0 := by simp [E,w0,s0]
  have epos i : 0 ≤ E i := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have dpos i : 0 ≤ diss i := by dsimp [diss]; positivity
  have step (i) (hi : i < 2) (D' : ℝ) (hD : 0 ≤ D')
      (bound : ∀ v, |(b (w i) (w i)-b (U i) (U i)) v| ≤ D'*h1 v) :
      E (i+1)-E i+diss (i+1) ≤ δ*((2/ν+2/γ)*(K^2+K^2*D'^2)) := by
    have h := scheme_error_estimate A h1 (b (w i) (w i)) (b (U i) (U i)) (rv i)
      (w (i+1)) (w i) (U (i+1)) (U i) (s (i+1)) (s i) (S (i+1)) (S i)
      1 δ ν γ (β i) (rs i) K D' hδ.le hν hγ stiffness (residual i hi).2 bound
      (by simpa [stage] using num i hi)
      (by simpa [stage] using ex i hi) (by simpa [stage] using es i hi)
    simp only [stage,one_smul,sub_self,zero_smul,add_zero,one_mul,zero_mul,
      mul_one,show (2:ℝ)-1=1 by norm_num] at h
    have rhs := local_error_budget (rv := K) (rs := rs i) hK hD (abs_nonneg _)
      (mul_nonneg (abs_nonneg _) (hn (w (i+1)))) hν hγ le_rfl
      (residual i hi).1 (factors i hi).1 (factors i hi).2
    rw [mul_right_comm |β i| D' (h1 (w (i+1)))] at h
    dsimp [E,diss]
    nlinarith [h.trans (mul_le_mul_of_nonneg_left rhs hδ.le),
      sq_nonneg ‖(w (i+1)-U (i+1))-(w i-U i)‖,sq_nonneg ((s (i+1)-S (i+1))-(s i-S i))]
  have first := step 0 (by decide) 0 le_rfl (by simp [w0])
  change E 1-E 0+diss 1 ≤ _ at first
  rw [e0,sub_zero] at first
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at first
  change E 1+diss 1 ≤ δ*F at first
  have grad : h1 (w 1-U 1) ≤ Real.sqrt (F/ν) := by
    apply (sq_le_sq₀ (hn _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (div_nonneg f0 hν.le),le_div_iff₀ hν]
    apply le_of_mul_le_mul_left _ hδ
    dsimp [diss] at first
    nlinarith [epos 1,mul_nonneg (mul_nonneg hδ.le hγ.le) (sq_nonneg (s 1-S 1))]
  have uBd : h1 (U 1) ≤ M := by dsimp [M]; linarith [triangle (w 1) (U 1)]
  have bound (v) : |(b (w 1) (w 1)-b (U 1) (U 1)) v| ≤ D*h1 v := by
    rw [LinearMap.sub_apply]
    have wbd := pow_le_pow_left₀ (hn _) hw 2
    have ubd := pow_le_pow_left₀ (hn _) uBd 2
    have mult := mul_nonneg hL (hn v)
    dsimp [D]
    nlinarith [abs_sub (b (w 1) (w 1) v) (b (U 1) (U 1) v),
      conv (w 1) (w 1) v,conv (U 1) (U 1) v,
      mul_le_mul_of_nonneg_right wbd mult,mul_le_mul_of_nonneg_right ubd mult]
  have second := step 1 (by decide) D d0 bound
  change E 2-E 1+diss 2 ≤ δ*C₂ at second
  change E 1+E 2+diss 1+diss 2 ≤ _
  linarith [dpos 1]

end CNSAV
