import CNSAV.MeshBudget

namespace CNSAV
open Set MeasureTheory
open scoped BigOperators

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

noncomputable def residualSize (J : H ≃L[ℝ] V) (B : H →L[ℝ] H →L[ℝ] StrongDual ℝ H)
    (w : ℝ → H) (t : ℕ → ℝ) (ν γ : ℝ) (i : ℕ) :=
  ‖sampledVelocityResidual J B t w ν γ i‖+|sampledScalarResidual B t w γ i|

noncomputable def weightAt (t : ℕ → ℝ) (i : ℕ) := Real.sqrt (1/Real.sqrt (sigmaOld t i))

set_option maxHeartbeats 800000 in
/-- The two mesh budgets used in the error induction, now for the
residuals of the original Galerkin ODE and its exact scalar companion.
Uniform constants precede the mesh, the spatial operators and the solution. -/
theorem trajectory_budgets (T ν γ K L G D R P α Klinear : ℝ) (hT : 0 < T)
    (hν : 0 ≤ ν) (hγ : 0 ≤ γ) (hK : 0 ≤ K) (hL : 0 ≤ L) (hG : 0 ≤ G)
    (hα : 3/4 < α) :
    ∃ Rtot ≥ 0, ∃ Atot ≥ 0, ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      (N : ℕ) (τ : ℝ) (t : ℕ → ℝ) (J : H ≃L[ℝ] V)
      (B : H →L[ℝ] H →L[ℝ] StrongDual ℝ H) (w y η : ℝ → H),
      0 ≤ τ → MeshBounds N t T τ α G D R P →
      (∀ v,B v v v=0) → (∀ u v,‖B u v‖ ≤ L*‖u‖*‖v‖) →
      (∀ x, HasDerivAt w (y x) x) → (∀ x, HasDerivAt y (η x) x) → Continuous η →
      (∀ x ∈ Icc 0 T,J (y x)+ν • stokesOperator J (J (w x))+
        convectionOperator J B (J (w x)) (J (w x))=0) →
      (∀ x ∈ Icc 0 T,‖w x‖^2 ≤ K^2 ∧ x^2*‖y x‖^2 ≤ K^2 ∧ x^4*‖η x‖^2 ≤ K^2) →
      ∀ j ≤ N,
        (∑ i ∈ Finset.range j,regK t i*(residualSize J B w t ν γ i)^2) ≤ Rtot*τ^4 ∧
        (∑ i ∈ Finset.range j,regK t i*(1+Klinear^2*(weightAt t i)^2)) ≤ Atot := by
  let X := (1+2*R)*K
  let Cv := ν*K/2+Real.exp (γ*T)*γ^2*(L*X^2)+(2*L*X*((1+R)*K*P^2)+6*L*K^2)
  let Cs := γ^3/2+Real.exp (γ*T)*L*X^2*(K+(1+R)*K*P^2)
  let C := (Cv+Cs)^2
  let Rt := C*(G*max D T)^4*(∫ x in (0:ℝ)..T,x^(4*α-4))
  let At := (1+Klinear^2*Real.sqrt (max D T))*(∫ x in (0:ℝ)..T,1+x^(-(1/2:ℝ)))
  refine ⟨max 0 Rt,le_max_left _ _,max 0 At,le_max_left _ _,?_⟩
  intro H normH innerH completeH V normV innerV completeV N τ t J B w y η hτ mesh skew conv hw hy cη ode smooth
  let ρ := residualSize J B w t ν γ
  have localRate (i) (hi : i < N) : (ρ i)^2 ≤ C*(regK t i/sigmaOld t i)^4 := by
    have cb := mesh.increasing (by omega : i+1 < i+2)
    have az := mesh.increasing (by omega : i+2 < i+3)
    have c0 : 0 < t (i+1) := by rw [← mesh.zero]; exact mesh.increasing (by omega)
    have zT : t (i+3) ≤ T := by rw [← mesh.endTime]; exact mesh.increasing.monotone (by omega)
    have sub : Icc (t (i+1)) (t (i+3)) ⊆ Icc 0 T := Icc_subset_Icc c0.le zT
    have patch := patch_smoothing w y η c0 (sq_nonneg K) (fun x hx => smooth x (sub hx))
    rw [Real.sqrt_sq hK] at patch
    have inv : 1 ≤ 1/sigmaOld t i := by
      apply (le_div_iff₀ (sigma_pos mesh i)).mpr
      simpa only [one_mul] using min_le_left (1:ℝ) (t (i+1))
    have e := sampled_consistency J B t w y η i cb az (c0.trans cb).le zT hγ hν hK hL inv
      (mesh.ratio _ hi) (mesh.patch _ hi) skew conv hw hy cη
      (fun x hx => ode x ⟨(c0.trans cb).le.trans hx.1,hx.2.trans zT⟩) patch
    have bound : ρ i ≤ (Cv+Cs)*(regK t i*(1/sigmaOld t i))^2 := by
      dsimp only at e
      exact (add_le_add e.1 e.2).trans_eq (by dsimp [Cv,Cs,X]; ring)
    have sq := pow_le_pow_left₀ (add_nonneg (norm_nonneg _) (abs_nonneg _)) bound 2
    convert sq using 1; dsimp [C]; ring
  have global := mesh_budgets mesh ρ C Klinear (sq_nonneg _) hG hτ hα hT localRate
  intro j hj
  obtain ⟨res,weight⟩ := global j hj
  refine ⟨res.trans (mul_le_mul_of_nonneg_right (le_max_right 0 Rt) (by positivity)),?_⟩
  have weight_sq (i) : (weightAt t i)^2=1/Real.sqrt (sigmaOld t i) :=
    Real.sq_sqrt (div_nonneg zero_le_one (Real.sqrt_nonneg _))
  have term (i) : Klinear^2*(weightAt t i)^2=Klinear^2/Real.sqrt (sigmaOld t i) := by
    rw [weight_sq]; ring
  simp_rw [term]
  exact weight.trans (le_max_right 0 At)

end CNSAV
