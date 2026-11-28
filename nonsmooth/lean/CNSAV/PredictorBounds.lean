import CNSAV.ResidualBudget
import CNSAV.SpatialControl

namespace CNSAV
open Set
variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

theorem predictor_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : E) {c R K : ℝ} (hc : 0 ≤ c) (hr : c ≤ R) (hK : 0 ≤ K)
    (hu : ‖u‖ ≤ K) (hv : ‖v‖ ≤ K) :
    ‖(1+c) • u-c • v‖ ≤ (1+2*R)*K := by
  have h := norm_sub_le ((1+c) • u) (c • v)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ 1+c),
    abs_of_nonneg hc] at h
  nlinarith [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 1+c),
    mul_le_mul_of_nonneg_left hv hc,mul_le_mul_of_nonneg_right hr hK]

theorem predictor_spatial_bounds (J : H ≃L[ℝ] V) (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H)
    (w : ℝ → H) {ν K M : ℝ} (space : SpatialControl J b ν K) (hk : 0 ≤ K) (hm : 0 ≤ M)
    {N t T τ α G D R P} (mesh : MeshBounds N t T τ α G D R P)
    (smooth : ∀ x ∈ Icc 0 T, ‖w x‖^2 ≤ M ∧ x*‖ν • stokesOperator J (J (w x))‖^2 ≤ M)
    (i : ℕ) (hi : i < N) :
    let X := predictor (regRatio t i) (fun n => J (sampleNodes t w n)) i
    let Z := (1+2*R)*(1+K)*Real.sqrt M
    ‖X‖ ≤ Z ∧ ‖J.symm X‖ ≤ Z ∧ ‖ν • stokesOperator J X‖ ≤ Z*(weightAt t i)^2 := by
  let c := regRatio t i/2
  let u := w (t (i+2))
  let v := w (t (i+1))
  let Y := (1+c) • u-c • v
  have c0 : 0 ≤ c := div_nonneg
    (div_nonneg (sub_nonneg.mpr (mesh.increasing (by omega : i+2 < i+3)).le)
      (sub_nonneg.mpr (mesh.increasing (by omega : i+1 < i+2)).le)) (by norm_num)
  have cr : c ≤ R := mesh.ratio i hi
  have r0 := c0.trans cr
  have dom (j : ℕ) (hj : j ≤ N+2) : t j ∈ Icc 0 T :=
    ⟨by rw [← mesh.zero]; exact mesh.increasing.monotone (Nat.zero_le _),
     by rw [← mesh.endTime]; exact mesh.increasing.monotone hj⟩
  have hu : ‖u‖ ≤ Real.sqrt M := (Real.le_sqrt (norm_nonneg _) hm).mpr ((smooth _ (dom _ (by omega))).1)
  have hv : ‖v‖ ≤ Real.sqrt M := (Real.le_sqrt (norm_nonneg _) hm).mpr ((smooth _ (dom _ (by omega))).1)
  have massu := (space.poincare u).trans (mul_le_mul_of_nonneg_left hu hk)
  have massv := (space.poincare v).trans (mul_le_mul_of_nonneg_left hv hk)
  let A := ν • stokesOperator J
  have old := sigma_pos mesh i
  have stokes j (hj : j ≤ N+2) (cmp : i+1 ≤ j) :
      ‖A (J (w (t j)))‖ ≤ Real.sqrt M*(weightAt t i)^2 := by
    have ho : sigmaOld t i ≤ t j := (min_le_right _ _).trans (mesh.increasing.monotone cmp)
    have bound := (smooth _ (dom _ hj)).2
    have sqbound : (Real.sqrt (sigmaOld t i)*‖A (J (w (t j)))‖)^2 ≤ M := by
      rw [mul_pow,Real.sq_sqrt old.le]
      exact (mul_le_mul_of_nonneg_right ho (sq_nonneg _)).trans bound
    have h := (Real.le_sqrt (by positivity) hm).mpr sqbound
    rw [weightAt,Real.sq_sqrt (by positivity),one_div,← div_eq_mul_inv,le_div_iff₀ (Real.sqrt_pos.mpr old)]
    linarith
  have a₁ := predictor_norm (J u) (J v) c0 cr (mul_nonneg hk (Real.sqrt_nonneg _)) massu massv
  have a₂ := predictor_norm u v c0 cr (Real.sqrt_nonneg _) hu hv
  have a₃ := predictor_norm (A (J u)) (A (J v)) c0 cr (by positivity)
    (stokes (i+2) (by omega) (by omega)) (stokes (i+1) (by omega) le_rfl)
  let Z := (1+2*R)*(1+K)*Real.sqrt M
  have z₁ : (1+2*R)*(K*Real.sqrt M) ≤ Z := by
    dsimp [Z]; nlinarith [Real.sqrt_nonneg M, mul_nonneg r0 (Real.sqrt_nonneg M)]
  have z₂ : (1+2*R)*Real.sqrt M ≤ Z := by
    dsimp [Z]; nlinarith [mul_nonneg hk (Real.sqrt_nonneg M), mul_nonneg (mul_nonneg r0 hk) (Real.sqrt_nonneg M)]
  change ‖(1+c) • J u-c • J v‖ ≤ Z ∧ ‖J.symm ((1+c) • J u-c • J v)‖ ≤ Z ∧
    ‖A ((1+c) • J u-c • J v)‖ ≤ Z*_
  simp only [map_sub,map_smul,ContinuousLinearEquiv.symm_apply_apply]
  exact ⟨a₁.trans z₁,a₂.trans z₂,by
    nlinarith [mul_le_mul_of_nonneg_right z₂ (sq_nonneg (weightAt t i))]⟩

theorem predictor_linear_test (J : H ≃L[ℝ] V) (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H)
    (w : ℝ → H) {ν K M : ℝ} (space : SpatialControl J b ν K) (hk : 0 ≤ K) (hm : 0 ≤ M)
    {N t T τ α G D R P} (mesh : MeshBounds N t T τ α G D R P)
    (smooth : ∀ x ∈ Icc 0 T, ‖w x‖^2 ≤ M ∧ x*‖ν • stokesOperator J (J (w x))‖^2 ≤ M)
    (i : ℕ) (hi : i < N) (d v : V) :
    let X := predictor (regRatio t i) (fun n => J (sampleNodes t w n)) i
    let Z := (1+2*R)*(1+K)*Real.sqrt M
    let B := convectionForm J b
    |B d X v+B X d v| ≤ (2*K*Z)*weightAt t i*‖d‖*‖J.symm v‖ := by
  let X := predictor (regRatio t i) (fun n => J (sampleNodes t w n)) i
  let Z := (1+2*R)*(1+K)*Real.sqrt M
  obtain ⟨m,h,a⟩ := predictor_spatial_bounds J b w space hk hm mesh smooth i hi
  change ‖X‖ ≤ Z at m
  change ‖J.symm X‖ ≤ Z at h
  change ‖ν • stokesOperator J X‖ ≤ Z*(weightAt t i)^2 at a
  have z0 : 0 ≤ Z := (norm_nonneg X).trans m
  have root (f : ℝ) (hf : 0 ≤ f) (ub : f ≤ Z) :
      Real.sqrt (f*‖ν • stokesOperator J X‖) ≤ Z*weightAt t i := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg z0 (Real.sqrt_nonneg _))).mp
    rw [Real.sq_sqrt (mul_nonneg hf (norm_nonneg _)),mul_pow]
    exact (mul_le_mul ub a (norm_nonneg _) z0).trans_eq (by dsimp [weightAt]; ring)
  have h₁ := root _ (norm_nonneg X) m
  have h₂ := root _ (norm_nonneg (J.symm X)) h
  have lin := space.linearTest X d v
  change _ ≤ (2*K*Z)*weightAt t i*‖d‖*‖J.symm v‖
  dsimp only [ContinuousLinearMap.smul_apply] at lin
  nlinarith [mul_le_mul_of_nonneg_right (add_le_add h₁ h₂)
    (mul_nonneg (mul_nonneg hk (norm_nonneg d)) (norm_nonneg (J.symm v)))]

end CNSAV
