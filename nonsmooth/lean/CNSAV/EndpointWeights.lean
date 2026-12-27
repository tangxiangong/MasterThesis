import CNSAV.LocalizedBudget

/-! Time-grid estimates at the critical grading exponent. -/
namespace CNSAV
open Set MeasureTheory
open scoped BigOperators

/-- The startup length and the regular-step weights at grading exponent
`3/4`. The unweighted count is small at the square-root time scale. -/
theorem critical_mesh_weights {T G D R P g V₀ S₀ : ℝ}
    (hT : 0 < T) (hg : 0 < g) :
    ∃ A ≥ 0, ∀ (N : ℕ) (t : ℕ → ℝ) (τ : ℝ),
      TwoSidedMesh N t T τ (3/4) G D R P g V₀ S₀ → τ ≤ 1 →
      t 1 ≤ V₀^4*τ^4 ∧ ∀ j ≤ N,
        (∑ i ∈ Finset.range j, regK t i*(1+(weightAt t i)^2)) ≤ A ∧
        (∑ i ∈ Finset.range j, τ^2*(1+weightAt t i)) ≤ A*Real.sqrt τ := by
  let L := max D T
  let F := max 0 ((1+Real.sqrt L)*(∫ x in (0:ℝ)..T,1+x^(-(1/2:ℝ))))
  let C := max 0 (L^((7/8:ℝ))/g*(∫ x in (0:ℝ)..T,x^(-(7/8:ℝ))))
  let B := |S₀| *(2:ℝ)^(1/4:ℝ)
  let A := F+2*Real.sqrt B*C
  have b0 : 0 ≤ B := by dsimp [B]; positivity
  have fc : 0 ≤ F := le_max_left _ _
  have cc : 0 ≤ C := le_max_left _ _
  refine ⟨A,by dsimp [A]; positivity,?_⟩
  intro N t τ geom small
  let mesh := geom.toMeshBounds
  have tp := geom.tau_pos
  have dt : 0 < t 1 := by rw [← mesh.zero]; exact mesh.increasing (by decide)
  have ds : t 1 ≤ 1 := geom.start_le.trans small
  have ds4 : t 1 ≤ V₀^4*τ^4 := by
    have fourth := pow_le_pow_left₀ (Real.rpow_nonneg dt.le (1-(3:ℝ)/4)) geom.start_upper 4
    rw [mul_pow,← Real.rpow_natCast,← Real.rpow_mul dt.le] at fourth
    norm_num at fourth
    exact fourth
  have eq : t 2 = 2*t 1 := by linarith only [geom.equal_start]
  have tbd : τ ≤ B*(t 1)^(1/4:ℝ) := by
    have h := geom.start_lower
    rw [eq,show 1-(3:ℝ)/4=1/4 by norm_num,Real.mul_rpow (by norm_num) dt.le] at h
    have a := mul_le_mul_of_nonneg_right (le_abs_self S₀)
      (show 0 ≤ (2:ℝ)^(1/4:ℝ)*(t 1)^(1/4:ℝ) by positivity)
    exact h.trans (by dsimp only [B]; simpa only [mul_assoc] using a)
  have sp i : 0 < sigmaOld t i := sigma_pos mesh i
  have sl i : t 1 ≤ sigmaOld t i :=
    le_min ds (mesh.increasing.monotone (by omega))
  have fraction i : Real.sqrt τ*(sigmaOld t i)^(-(1/8:ℝ)) ≤ Real.sqrt B := by
    apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg τ) (Real.rpow_nonneg (sp i).le _))
      (Real.sqrt_nonneg B)).mp
    rw [mul_pow,Real.sq_sqrt tp.le,Real.sq_sqrt b0,
      ← Real.rpow_natCast,← Real.rpow_mul (sp i).le,
      show -(1/8:ℝ)*(2:ℕ)= -(1/4:ℝ) by norm_num]
    have power := Real.rpow_le_rpow dt.le (sl i) (by norm_num : 0 ≤ (1/4:ℝ))
    apply (mul_le_mul_of_nonneg_right
      (tbd.trans (mul_le_mul_of_nonneg_left power b0)) (Real.rpow_nonneg (sp i).le _)).trans_eq
    rw [mul_assoc,← Real.rpow_add (sp i),add_neg_cancel,Real.rpow_zero,mul_one]
  have pw i : weightAt t i=(sigmaOld t i)^(-(1/4:ℝ)) := by
    rw [weightAt,Real.sqrt_eq_rpow,one_div,← Real.rpow_neg_one,Real.sqrt_eq_rpow,
      ← Real.rpow_mul (sp i).le,← Real.rpow_mul (sp i).le]
    congr 1
    norm_num
  have p1 i : 1 ≤ weightAt t i := by
    rw [pw i]
    convert Real.rpow_le_rpow_of_nonpos (sp i) (min_le_left (1:ℝ) (t (i+1)))
      (show -(1/4:ℝ) ≤ 0 by norm_num) using 1
    simp
  refine ⟨ds4,?_⟩
  intro j hj
  constructor
  · have sum := mesh_gronwall_budget mesh 1 hT j hj
    simp only [one_pow,one_mul] at sum
    have sq i : (weightAt t i)^2=1/Real.sqrt (sigmaOld t i) := Real.sq_sqrt (by positivity)
    simp_rw [sq]
    exact sum.trans ((le_max_right _ _).trans (le_add_of_nonneg_right (by positivity : 0 ≤ 2*Real.sqrt B*C)))
  · have sum := mesh_counting_budget mesh (q := -(1/8:ℝ)) hg (by norm_num) (by norm_num)
      hT tp.le geom.lower j hj
    rw [show (3/4:ℝ)- -(1/8:ℝ)=7/8 by norm_num,
      show -(1/8:ℝ)-3/4= -(7/8:ℝ) by norm_num] at sum
    have count : τ*(∑ i ∈ Finset.range j,(sigmaOld t i)^(-(1/8:ℝ))) ≤ C := by
      apply le_of_mul_le_mul_right _ tp
      calc
        _ = τ^2*(∑ i ∈ Finset.range j,(sigmaOld t i)^(-(1/8:ℝ))) := by ring
        _ ≤ _ := sum
        _ ≤ C*τ := mul_le_mul_of_nonneg_right (le_max_right _ _) tp.le
    have point i : τ^2*(1+weightAt t i) ≤
        (Real.sqrt τ*(2*Real.sqrt B)*τ)*(sigmaOld t i)^(-(1/8:ℝ)) := by
      let w := (sigmaOld t i)^(-(1/8:ℝ))
      have sq : weightAt t i = w*w := by
        rw [pw i,← Real.rpow_add (sp i)]
        congr 1
        norm_num
      calc
        _ ≤ τ^2*(2*weightAt t i) := mul_le_mul_of_nonneg_left
          (by linarith only [p1 i]) (sq_nonneg τ)
        _ = (2*τ*Real.sqrt τ*w)*(Real.sqrt τ*w) := by
          rw [sq]
          calc
            _ = 2*τ*(Real.sqrt τ)^2*(w*w) := by rw [Real.sq_sqrt tp.le]; ring
            _ = _ := by ring
        _ ≤ (2*τ*Real.sqrt τ*w)*Real.sqrt B := mul_le_mul_of_nonneg_left
          (fraction i) (mul_nonneg (by positivity) (Real.rpow_nonneg (sp i).le _))
        _ = _ := by dsimp only [w]; ring
    calc
      _ ≤ ∑ i ∈ Finset.range j, (Real.sqrt τ*(2*Real.sqrt B)*τ)*(sigmaOld t i)^(-(1/8:ℝ)) :=
        Finset.sum_le_sum (fun i _ => point i)
      _ = (Real.sqrt τ*(2*Real.sqrt B))*(τ*(∑ i ∈ Finset.range j, (sigmaOld t i)^(-(1/8:ℝ)))) := by
        rw [← Finset.mul_sum]
        ring
      _ ≤ (Real.sqrt τ*(2*Real.sqrt B))*C := mul_le_mul_of_nonneg_left count (by positivity)
      _ ≤ A*Real.sqrt τ := by dsimp only [A]; nlinarith only [mul_nonneg fc (Real.sqrt_nonneg τ)]

end CNSAV
