import CNSAV.BandBasis
import CNSAV.BandSum
import CNSAV.BandLow
import CNSAV.BandHigh
import CNSAV.BandHolder
import CNSAV.InitialLoad
import CNSAV.WeakTime

/-! Maximum-norm stability without a mesh condition and the first-load criterion. -/
namespace CNSAV
open Set MeasureTheory
open scoped RealInnerProductSpace

private theorem weighted_node_bound {H V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (J : H ≃L[ℝ] V) (linf : Seminorm ℝ V)
    {A K Z E t : ℝ} (hk : 0 ≤ K) (hz : 0 ≤ Z) (ht : 0 ≤ t)
    (agmon : ∀ z, linf z ≤ A*Real.sqrt (‖z‖*‖stokesOperator J z‖))
    (u v : V) (mass : ‖u‖ ≤ K*Real.sqrt Z)
    (stokes : t*‖stokesOperator J u‖^2 ≤ Z) (err : linf (u-v) ≤ E) :
    Real.sqrt (min 1 t)*(linf v)^2 ≤ 2*A^2*K*Z+2*E^2 := by
  let σ := min 1 t
  have sp : 0 ≤ σ := le_min zero_le_one ht
  have s1 : Real.sqrt σ ≤ 1 := (Real.sqrt_le_sqrt (min_le_left _ _)).trans_eq Real.sqrt_one
  have au : Real.sqrt σ*‖stokesOperator J u‖ ≤ Real.sqrt Z := by
    apply (Real.le_sqrt (by positivity) hz).mpr
    rw [mul_pow,Real.sq_sqrt sp]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans stokes
  have sv := pow_le_pow_left₀ (apply_nonneg linf _) (agmon u) 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at sv
  have prod := mul_le_mul mass au (by positivity) (by positivity)
  rw [mul_assoc K,Real.mul_self_sqrt hz] at prod
  have wt : Real.sqrt σ*(linf u)^2 ≤ A^2*K*Z := by
    nlinarith only [mul_le_mul_of_nonneg_left sv (Real.sqrt_nonneg σ),
      mul_le_mul_of_nonneg_left prod (sq_nonneg A)]
  have tri : linf v ≤ linf u+linf (u-v) := by
    simpa only [sub_sub_cancel] using map_sub_le_add linf u (u-v)
  have sq := pow_le_pow_left₀ (apply_nonneg linf _) (tri.trans (add_le_add_left err _)) 2
  have bound : (linf v)^2 ≤ 2*(linf u)^2+2*E^2 := by nlinarith [sq_nonneg (linf u-E)]
  change Real.sqrt σ * _ ≤ _
  nlinarith only [wt,mul_le_mul_of_nonneg_left bound (Real.sqrt_nonneg σ),
    mul_le_mul_of_nonneg_right s1 (sq_nonneg E)]

set_option maxHeartbeats 1200000 in
/-- Sum the low- and high-frequency error bounds on the actual trajectory.
The constants are chosen before the finite-dimensional spaces and the time grid.
The first estimate concerns positive-time errors, the second all numerical nodes. -/
theorem band_maximum {T α G D R P g V₀ S₀ γ K L A Z M : ℝ}
    (hT : 0 < T) (ar : 3/4 ≤ α ∧ α < 1) (hg : 0 < g) (hR : 0 ≤ R)
    (hγ : 0 ≤ γ) (hK : 0 ≤ K) (hL : 0 ≤ L) (hA : 0 ≤ A)
    (hZ : 0 ≤ Z) (hM : 0 ≤ M) :
    ∃ C ≥ 0, ∀ {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
      (N : ℕ) (t : ℕ → ℝ) (τ : ℝ) (J : H ≃L[ℝ] V)
      (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H) (linf : Seminorm ℝ V)
      (w : ℝ → H) (U : ℕ → V) (S : ℕ → ℝ),
      TwoSidedMesh N t T τ α G D R P g V₀ S₀ → τ ≤ 1 →
      (∀ z, linf z ≤ A*Real.sqrt (‖z‖*‖stokesOperator J z‖)) →
      (∀ y z, |⟪convectionOperator J b y y,z⟫| ≤
        2*A^2*‖J.symm y‖^2*Real.sqrt (‖z‖*‖J.symm z‖)) →
      (∀ x ∈ Icc 0 T, ‖J (w x)‖ ≤ K*Real.sqrt Z ∧ x*‖stokesOperator J (J (w x))‖^2 ≤ Z) →
      ‖J (w 0)‖^2 ≤ L → ‖w 0‖^2 ≤ L →
      Trajectory (N+2) t 1 γ (J (w 0)) (fun v z => stiffnessForm J v z)
        (fun a v z => convectionForm J b a v z) U S →
      (∀ i ≤ N+2, ‖J.symm (U i)‖ ≤ M) →
      (∀ i ≤ N+2, jointEnergy J w t γ U S i ≤ M*τ^4*(min 1 (t i))^(4*α-3)) →
      (∀ m ≤ N+2, prefixDissipation m J w t 1 γ U S ≤ M*τ^4*(min 1 (t m))^(4*α-3)) →
      (∀ i, 0 < i → i ≤ N+2 → linf (J (w (t i))-U i) ≤ C) ∧
      (∀ i ≤ N+2, Real.sqrt (min 1 (t i))*(linf (U i))^2 ≤ C) := by
  let Y := (1+2*R)*M
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  obtain ⟨L₀,l0,low⟩ := low_band_error (G := G) (D := D) (R := R) (P := P)
    (V₀ := V₀) (S₀ := S₀) hT ar hg hM hγ
  obtain ⟨H₀,h0,high⟩ := high_band_trajectory T γ (2*A^2) Y (L+1) (Real.sqrt L)
    hγ (by positivity) hY (by positivity) (Real.sqrt_nonneg _)
  obtain ⟨B,hB,count⟩ := graded_band_step_count (G := G) (D := D) (R := R) (P := P)
    (V₀ := V₀) (S₀ := S₀) hT ar hg
  obtain ⟨E,hE,total⟩ := stokes_band_sum ar.2 hA l0
    (show 0 ≤ H₀+Real.sqrt Z by positivity) hB
  let C := E+(2*A^2*K*Z+2*E^2)
  have ec : E ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨C,hE.trans ec,?_⟩
  intro H V _ _ _ _ _ _ _ N t τ J b linf w U S geom small agmon paired ref mass energy sol nodes localE diss
  let mesh := geom.toMeshBounds
  have pos : 0 < t 1 := by rw [← mesh.zero]; exact mesh.increasing (by decide)
  obtain ⟨s,bands,expand⟩ := stokes_bands J pos
  have hist i (hi : i < N+2) : ‖J.symm (history t U i)‖ ≤ Y := by
    by_cases start : i < 2
    · rw [history,if_pos start]
      exact (nodes i hi.le).trans (by dsimp [Y]; nlinarith only [mul_nonneg hR hM])
    obtain ⟨j,rfl⟩ : ∃ j, i=j+2 := ⟨i-2,by omega⟩
    simp only [history,if_neg start,map_sub,map_smul]
    have r0 : 0 ≤ regRatio t j/2 := by
      apply div_nonneg _ (by norm_num)
      apply div_nonneg <;> apply sub_nonneg.mpr <;> exact mesh.increasing.monotone (by omega)
    exact predictor_norm _ _ r0 (mesh.ratio j (by omega)) hM (nodes _ (by omega)) (nodes _ (by omega))
  have init : ‖J.symm (J (w 0))‖ ≤ Real.sqrt L := by
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact (Real.le_sqrt (norm_nonneg _) hL).mpr energy
  have dom i (hi : i ≤ N+2) : t i ∈ Icc 0 T :=
    ⟨by rw [← mesh.zero]; exact mesh.increasing.monotone (Nat.zero_le i),
     by rw [← mesh.endTime]; exact mesh.increasing.monotone hi⟩
  have error i (ip : 0 < i) (hi : i ≤ N+2) : linf (J (w (t i))-U i) ≤ E := by
    apply total J linf s (t 1) bands _ N pos (count N t τ geom small) agmon (expand _)
    · intro k r hr
      exact low N t τ J w U S r (bands k) geom localE diss (by dsimp [r]; positivity) hr i ip hi
    · intro k r _
      have rp : 0 < r := by dsimp [r]; positivity
      let u := J (w (t i))
      have bd := (mul_le_mul_of_nonneg_right (mesh.increasing.monotone
        (show 1 ≤ i from ip)) (sq_nonneg _)).trans (ref _ (dom i hi)).2
      have first := high_band_reference (bands k) u rp pos bd
      have next := high N t J b U S (J (w 0)) r (bands k) rp mesh.zero mesh.endTime
        mesh.increasing (add_le_add_right mass 1) init sol paired hist i ip hi
      rw [map_sub]
      apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.sqrt_nonneg _)).trans
      rw [mul_add]
      apply (add_le_add first next).trans
      have a : 0 ≤ (t 1*r)⁻¹+((N:ℝ)+2)*r^(-(1/4:ℝ)) := by positivity
      nlinarith only [mul_nonneg h0 (Real.rpow_nonneg (mul_pos pos rp).le (-(1/2:ℝ))),
        mul_nonneg (Real.sqrt_nonneg Z) a]
  refine ⟨fun i ip hi => (error i ip hi).trans ec, ?_⟩
  intro i hi
  by_cases iz : i=0
  · rw [iz,mesh.zero,min_eq_right zero_le_one,Real.sqrt_zero,zero_mul]; exact hE.trans ec
  obtain ⟨wu,au⟩ := ref _ (dom i hi)
  exact (weighted_node_bound J linf hK hZ (dom i hi).1 agmon _ _ wu au
    (error i (Nat.pos_of_ne_zero iz) hi)).trans (le_add_of_nonneg_left hE)

end CNSAV
