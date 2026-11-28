import CNSAV.Main
import CNSAV.StrongBounds

namespace CNSAV
open Set
open scoped BigOperators

set_option maxHeartbeats 1200000 in
/-- Joint temporal and strong stability. The common coupling constant gives
both the quadratic convection estimate and the inverse-estimate smallness
used after the temporal error has been proved. -/
theorem main_stability (T ν γ K L G D R P α Cq Cδ Cinv : ℝ)
    (hT : 0 < T) (hν : 0 < ν) (hγ : 0 < γ) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hG : 0 ≤ G) (hα : 3/4 < α) (hR : 0 ≤ R) (hq : 0 ≤ Cq) (hd : 0 ≤ Cδ)
    (hI : 0 ≤ Cinv) :
    ∃ c > 0, ∃ C ≥ 0, ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      (N : ℕ) (τ h χ : ℝ) (t : ℕ → ℝ) (J : H ≃L[ℝ] V)
      (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H) (supNorm : Seminorm ℝ V)
      (w y η ξ : ℝ → H) (U : ℕ → V) (S : ℕ → ℝ),
      0 < h → h ≤ 1 → 1 ≤ χ → 0 < τ → τ ≤ 1 → τ^2 ≤ c*h^χ → MeshBounds N t T τ α G D R P →
      t 1=t 2-t 1 → t 1 ≤ Cδ*τ^4 → SpatialControl J b ν K → InverseControl J supNorm h ν Cinv →
      (∀ d v, |convectionForm J b d d v| ≤ (Cq*h^(-χ)*‖d‖^2)*‖J.symm v‖) →
      (∀ x, HasDerivAt w (y x) x) → (∀ x,HasDerivAt y (η x) x) →
      (∀ x,HasDerivAt η (ξ x) x) → Continuous ξ →
      (∀ x,J (y x)+ν • stokesOperator J (J (w x))+convectionOperator J b (J (w x)) (J (w x))=0) →
      ‖J (w 0)‖^2 ≤ L → ν*‖w 0‖^2 ≤ L →
      Trajectory (N+2) t ν γ (J (w 0)) (fun u v => stiffnessForm J u v)
        (fun u v z => convectionForm J b u v z) U S →
      (∀ i ≤ N+2,jointEnergy J w t γ U S i + errorDissipation N J w t ν γ U S ≤ C*τ^4) ∧
      (∀ i ≤ N+2,‖J.symm (U i)‖^2+(S i)^2 ≤ C) ∧
      (∀ i ≤ N+2,Real.sqrt (min 1 (t i))*(supNorm (U i))^2 ≤ C) ∧
      (∑ i ∈ Finset.range (N+2),stepSize t i*‖stokesOperator J (stepVelocity U i)‖^2) +
      (∑ i ∈ Finset.range (N+2),stepSize t i*‖(1/stepSize t i) • (U (i+1)-U i)‖^2) +
      (∑ i ∈ Finset.range (N+2),stepSize t i*((S (i+1)-S i)/stepSize t i)^2) ≤ C := by
  obtain ⟨c,hc,E,hE,temporal⟩ := main_temporal T ν γ K L G D R P α Cq Cδ hT hν hγ hK hL hG hα hR hq hd
  obtain ⟨M,hM,smoothing⟩ := fe_smoothing T ν K L hT.le hν hK hL
  obtain ⟨P₀,hP₀,inputs⟩ := uniform_strong_inputs T ν K (Real.sqrt E) M Cinv Cδ G D R P α
    hT hν.le hK (Real.sqrt_nonneg _) (zero_le_one.trans hM) hI hd hR hG hα
  obtain ⟨Q₀,hQ₀,sums⟩ := strong_sums_for_method T ν γ (L+1) (L/ν) P₀
    hT.le hν hγ.le (div_nonneg hL hν.le) hP₀
  let C := 2*E+P₀+(L+1)+Q₀
  refine ⟨min 1 c,lt_min zero_lt_one hc,C,by dsimp [C]; positivity,?_⟩
  intro H _ _ _ V _ _ _ N τ h χ t J b supNorm w y η ξ U S hh hh₁ hχ hτ hτ₁ coupling mesh
    eq startup space inverse quad hw hy hη cξ ode initial₀ initial₁ sol
  have hp : 0 ≤ h^χ := Real.rpow_nonneg hh.le _
  have time := temporal N τ h χ t J b w y η ξ U S hh hτ hτ₁
    (coupling.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hp))
    mesh eq startup space quad hw hy hη cξ ode initial₀ initial₁ sol
  have sigma := smoothing J b w y η ξ space hw hy hη cξ ode initial₀ initial₁
  have small : τ^2 ≤ h := calc
    _ ≤ (1:ℝ)*h^χ := coupling.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hp)
    _ ≤ h := by
      simpa only [one_mul,Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hh hh₁ hχ
  have mass i (hi : i ≤ N+2) : ‖J (w (t i))-U i‖ ≤ Real.sqrt E*τ^2 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt hE]
    have sum := time.1 i hi
    unfold jointEnergy at sum
    nlinarith [sq_nonneg (Real.exp (-γ*t i)-S i)]
  have ⟨nodes,sup,load⟩ := inputs N h τ t J b supNorm w U hh hτ.le hτ₁ small mesh eq startup space inverse
    (fun x hx => ⟨(sigma x hx).1.1,(sigma x hx).2⟩) mass
  have init₂ : ‖J.symm (J (w 0))‖^2 ≤ L/ν := by
    rw [ContinuousLinearEquiv.symm_apply_apply,le_div_iff₀ hν]
    linarith only [initial₁]
  have strong := sums (N+2) t J b U S (J (w 0)) mesh.zero mesh.endTime mesh.increasing
    (add_le_add_right initial₀ 1) init₂ sol load
  refine ⟨fun i hi => ?_,fun i hi => ?_,fun i hi => ?_, strong.trans ?_⟩
  · have ctime : 2*E ≤ C := by dsimp [C]; linarith
    exact (add_le_add (time.1 i hi) time.2).trans
      ((by ring : E*τ^4+E*τ^4=(2*E)*τ^4).le.trans
        (mul_le_mul_of_nonneg_right ctime (by positivity)))
  · have energy := trajectory_stability sol hν.le hγ.le
        (fun v => (stiffnessForm_norm J v).symm ▸ sq_nonneg _) i hi
    dsimp [C]
    linarith [nodes i hi, norm_nonneg (U i),sq_nonneg ‖U i‖]
  · exact (sup i hi).trans (by dsimp [C]; linarith)
  · dsimp [C]; linarith

end CNSAV
