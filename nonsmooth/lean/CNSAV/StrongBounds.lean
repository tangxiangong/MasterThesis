import CNSAV.StrongLoad
import CNSAV.ResidualBudget

namespace CNSAV
open Set MeasureTheory
open scoped RealInnerProductSpace BigOperators

set_option maxHeartbeats 1600000 in
/-- Nodal and explicit-load bounds from the already established mass
error. Constants are chosen before the spaces and the mesh. Startups
are estimated separately; no pointwise bound on A Uⁿ is needed. -/
theorem uniform_strong_inputs (T ν K E M Cinv Cδ G D R P α : ℝ)
    (hT : 0 < T) (hν : 0 ≤ ν) (hK : 0 ≤ K) (he : 0 ≤ E) (hm : 0 ≤ M)
    (hI : 0 ≤ Cinv) (hd : 0 ≤ Cδ) (hR : 0 ≤ R) (hG : 0 ≤ G) (hα : 3/4 < α) :
    ∃ C ≥ 0, ∀ {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      (N : ℕ) (h τ : ℝ) (t : ℕ → ℝ) (J : H ≃L[ℝ] V)
      (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H) (supNorm : Seminorm ℝ V) (w : ℝ → H) (U : ℕ → V),
      0 < h → 0 ≤ τ → τ ≤ 1 → τ^2 ≤ h →
      MeshBounds N t T τ α G D R P → t 1=t 2-t 1 → t 1 ≤ Cδ*τ^4 →
      SpatialControl J b ν K → InverseControl J supNorm h ν Cinv →
      (∀ x ∈ Icc 0 T, ‖w x‖^2 ≤ M ∧ x*‖ν • stokesOperator J (J (w x))‖^2 ≤ M) →
      (∀ n ≤ N+2, ‖J (w (t n))-U n‖ ≤ E*τ^2) →
      (∀ n ≤ N+2,‖J.symm (U n)‖^2 ≤ C) ∧
      (∀ n ≤ N+2,Real.sqrt (min 1 (t n))*(supNorm (U n))^2 ≤ C) ∧
      (∑ i ∈ Finset.range (N+2),stepSize t i*‖stepLoad J b t U i‖^2) ≤ C := by
  let Z := (1+2*R)*(1+K)*Real.sqrt M
  let q₀ := (1+2*R)*E
  let Q := q₀*Cinv
  let H₀ := Real.sqrt M+Cinv*E
  let Cmax := 2*Cinv^2*K*M+2*(Cinv*E)^2
  let C₁ := K^2*ν*H₀^4
  let C₂ := 4*K*ν*(Z^4+Real.sqrt ν*Q^2*Z^2+Q^4)
  let WA := (1+(1:ℝ)^2*Real.sqrt (max D T))*(∫ x in (0:ℝ)..T,1+x^(-(1/2:ℝ)))
  let total := 2*C₁*Cinv*Cδ+C₂*WA
  let C := max (H₀^2) (max Cmax total)
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hq₀ : 0 ≤ q₀ := by dsimp [q₀]; positivity
  have hQ : 0 ≤ Q := mul_nonneg hq₀ hI
  have hh₀ : 0 ≤ H₀ := by dsimp [H₀]; positivity
  have c₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have c₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  refine ⟨C,(sq_nonneg H₀).trans (le_max_left _ _),?_⟩
  intro H V _ _ _ _ _ _ N h τ t J b supNorm w U hh hτ hτ1 small mesh equal startup space inverse smooth error
  let B := convectionOperator J b
  let I := Cinv/h
  have hp : 0 ≤ I := div_nonneg hI hh.le
  have iτ : I*τ^2 ≤ Cinv := by
    change (Cinv/h)*τ^2 ≤ Cinv
    rw [div_mul_eq_mul_div,div_le_iff₀ hh]
    exact mul_le_mul_of_nonneg_left small hI
  have dom n (hn : n ≤ N+2) : t n ∈ Icc 0 T :=
    ⟨by rw [← mesh.zero]; exact mesh.increasing.monotone (Nat.zero_le n),
     by rw [← mesh.endTime]; exact mesh.increasing.monotone hn⟩
  have wn (n : ℕ) (hn : n ≤ N+2) := (Real.le_sqrt (norm_nonneg _) hm).mpr ((smooth (t n) (dom n hn)).1)
  have err (n : ℕ) (hn : n ≤ N+2) := (error n hn)
  have ismall (n : ℕ) (hn : n ≤ N+2) : I*‖J (w (t n))-U n‖ ≤ Cinv*E := by
    nlinarith [mul_le_mul_of_nonneg_left (err n hn) hp,mul_le_mul_of_nonneg_right iτ he]
  have hnode (n : ℕ) (hn : n ≤ N+2) : ‖J.symm (U n)‖ ≤ H₀ := by
    have inv := (inverse.energy (J (w (t n))-U n)).trans (ismall n hn)
    rw [map_sub,ContinuousLinearEquiv.symm_apply_apply,norm_sub_rev] at inv
    have tri := dist_triangle (J.symm (U n)) (w (t n)) 0
    simp only [dist_eq_norm,sub_zero] at tri
    dsimp [H₀]; linarith [wn n hn]
  have mnode (n : ℕ) (hn : n ≤ N+2) : ‖U n‖ ≤ K*H₀ := by
    have p := (space.poincare (J.symm (U n))).trans (mul_le_mul_of_nonneg_left (hnode n hn) hK)
    simpa using p
  have smax (n : ℕ) (hn : n ≤ N+2) : Real.sqrt (min 1 (t n))*(supNorm (U n))^2 ≤ Cmax := by
    let σ := min 1 (t n)
    have σ₀ : 0 ≤ σ := le_min zero_le_one (dom n hn).1
    have σ₁ : Real.sqrt σ ≤ 1 := by
      calc
        Real.sqrt σ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (min_le_left _ _)
        _ = 1 := Real.sqrt_one
    let u := J (w (t n))
    let a := ‖ν • stokesOperator J u‖
    have au : Real.sqrt σ*a ≤ Real.sqrt M := by
      apply (Real.le_sqrt (by dsimp [a]; positivity) hm).mpr
      rw [mul_pow,Real.sq_sqrt σ₀]
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg a)).trans (smooth _ (dom n hn)).2
    have wu : ‖u‖ ≤ K*Real.sqrt M := (space.poincare _).trans (mul_le_mul_of_nonneg_left (wn n hn) hK)
    have sv : (supNorm u)^2 ≤ Cinv^2*(‖u‖*a) := by
      have z := pow_le_pow_left₀ (apply_nonneg supNorm _) (inverse.agmon u) 2
      rwa [mul_pow,Real.sq_sqrt (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at z
    have wt : Real.sqrt σ*(supNorm u)^2 ≤ Cinv^2*K*M := by
      have product := mul_le_mul wu au (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
        (mul_nonneg hK (Real.sqrt_nonneg _))
      have mprod : K*Real.sqrt M*Real.sqrt M=K*M := by rw [mul_assoc,Real.mul_self_sqrt hm]
      rw [mprod] at product
      nlinarith [mul_le_mul_of_nonneg_left sv (Real.sqrt_nonneg σ),mul_le_mul_of_nonneg_left product (sq_nonneg Cinv)]
    have e := (inverse.maximum (u-U n)).trans (ismall n hn)
    have sum : supNorm (U n) ≤ supNorm u+supNorm (u-U n) := by
      simpa only [sub_sub_cancel] using map_sub_le_add supNorm u (u-U n)
    have bound : (supNorm (U n))^2 ≤ 2*(supNorm u)^2+2*(Cinv*E)^2 := by
      have sq := pow_le_pow_left₀ (apply_nonneg supNorm _) (sum.trans (add_le_add_left e _)) 2
      nlinarith [sq_nonneg (supNorm u-Cinv*E)]
    change Real.sqrt σ*(supNorm (U n))^2 ≤ Cmax
    dsimp [Cmax]
    nlinarith [mul_le_mul_of_nonneg_left bound (Real.sqrt_nonneg σ),
      mul_le_mul_of_nonneg_right σ₁ (sq_nonneg (Cinv*E))]
  have be i (hi : i<2) : ‖stepLoad J b t U i‖^2 ≤ C₁*I := by
    let u := U i
    have hn : i ≤ N+2 := by omega
    have d := space.diagonal u
    dsimp only [ContinuousLinearMap.smul_apply] at d
    rw [real_inner_smul_left,stokesOperator_energy] at d
    have ad := (inverse.stokes u).trans (mul_le_mul_of_nonneg_left (hnode i hn) hp)
    have product := mul_le_mul (mul_le_mul (mnode i hn)
      (pow_le_pow_left₀ (norm_nonneg _) (hnode i hn) 2) (sq_nonneg _) (mul_nonneg hK hh₀))
      ad (norm_nonneg _) (by positivity)
    change ‖B (history t U i) (history t U i)‖^2 ≤ _
    rw [history,if_pos hi]
    change ‖B u u‖^2 ≤ C₁*I
    change ‖B u u‖^2 ≤ _ at d
    dsimp [C₁]; nlinarith [mul_le_mul_of_nonneg_left product (mul_nonneg hK hν)]
  have cn i (hi : i<N) : ‖stepLoad J b t U (i+2)‖^2 ≤ C₂*(1+(weightAt t i)^2) := by
    let X := predictor (regRatio t i) (fun j => J (sampleNodes t w j)) i
    let Y := predictor (regRatio t i) (fun j => U (j+1)) i
    have e₁ := err (i+2) (by omega)
    have e₂ := err (i+1) (by omega)
    have r₀ : 0 ≤ regRatio t i/2 := by
      apply div_nonneg _ (by norm_num)
      exact div_nonneg (sub_nonneg.mpr (mesh.increasing (by omega : i+2 < i+3)).le)
        (sub_nonneg.mpr (mesh.increasing (by omega : i+1 < i+2)).le)
    have ed : ‖X-Y‖ ≤ q₀*τ^2 := by
      have id : X-Y=(1+regRatio t i/2) • (J (w (t (i+2)))-U (i+2))-
        (regRatio t i/2) • (J (w (t (i+1)))-U (i+1)) := by
        simp only [X,Y,predictor,sampleNodes,smul_sub]; abel
      rw [id]
      exact (predictor_norm _ _ r₀ (mesh.ratio i hi) (mul_nonneg he (sq_nonneg τ)) e₁ e₂).trans_eq (by dsimp [q₀]; ring)
    have g := predictor_spatial_bounds J b w space hK hm mesh smooth i hi
    have ed1 : ‖J.symm (X-Y)‖ ≤ q₀*τ^2*I :=
      (inverse.energy _).trans ((mul_le_mul_of_nonneg_left ed hp).trans_eq (mul_comm _ _))
    have edA : ‖ν • stokesOperator J (X-Y)‖ ≤ I^2*(q₀*τ^2) :=
      (inverse.stokes _).trans ((mul_le_mul_of_nonneg_left ed1 hp).trans_eq (by ring))
    have qc : q₀*τ^2*I ≤ Q := by dsimp [Q]; nlinarith [mul_le_mul_of_nonneg_left iτ hq₀]
    have point := load_of_extrapolation J b X Y hν hK hZ (by positivity) hp
      space g.1 g.2.1 g.2.2 ed ed1 edA qc
    simpa only [stepLoad,history,if_neg (by omega : ¬i+2<2),regRatio,regK,Y,predictor,C₂] using point
  have budgets := mesh_budgets mesh (fun _ => 0) 0 1 le_rfl hG hτ hα hT (fun i _ => by simp)
  have weight := (budgets N le_rfl).2
  have convsum := Finset.sum_le_sum (s := Finset.range N) (fun i hi =>
    mul_le_mul_of_nonneg_left (cn i (Finset.mem_range.mp hi))
      (sub_nonneg.mpr (mesh.increasing (by omega : i+2 < i+3)).le))
  have cn_sum : (∑ i ∈ Finset.range N,regK t i*‖stepLoad J b t U (i+2)‖^2) ≤ C₂*WA := by
    calc
      _ ≤ ∑ i ∈ Finset.range N,regK t i*(C₂*(1+(weightAt t i)^2)) := convsum
      _ = C₂*(∑ i ∈ Finset.range N,regK t i*(1+1^2/Real.sqrt (sigmaOld t i))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [weightAt,Real.sq_sqrt (div_nonneg zero_le_one (Real.sqrt_nonneg _))]; ring
      _ ≤ C₂*WA := mul_le_mul_of_nonneg_left weight c₂
  have delta : 0 ≤ t 1 := (dom 1 (by omega)).1
  have ds : t 1*I ≤ Cδ*Cinv := by
    have p := mul_le_mul_of_nonneg_right startup hp
    have lo := mul_le_mul_of_nonneg_left iτ (mul_nonneg hd (sq_nonneg τ))
    have d := pow_le_pow_left₀ hτ hτ1 2
    nlinarith [mul_le_mul_of_nonneg_right d (mul_nonneg hd hI)]
  have start : t 1*‖stepLoad J b t U 0‖^2+t 1*‖stepLoad J b t U 1‖^2 ≤ 2*C₁*Cinv*Cδ := by
    nlinarith [mul_le_mul_of_nonneg_left (be 0 (by decide)) delta,
      mul_le_mul_of_nonneg_left (be 1 (by decide)) delta,mul_le_mul_of_nonneg_left ds c₁]
  refine ⟨fun n hn => (pow_le_pow_left₀ (norm_nonneg _) (hnode n hn) 2).trans (le_max_left _ _),
    fun n hn => (smax n hn).trans ((le_max_left Cmax total).trans (le_max_right (H₀^2) _)),?_⟩
  apply le_trans _ ((le_max_right Cmax total).trans (le_max_right (H₀^2) _))
  rw [show N+2=2+N by omega,Finset.sum_range_add]
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add]
  change (t 1-t 0)*‖stepLoad J b t U 0‖^2+(t 2-t 1)*‖stepLoad J b t U 1‖^2+
    (∑ i ∈ Finset.range N,stepSize t (2+i)*‖stepLoad J b t U (2+i)‖^2) ≤ total
  rw [mesh.zero,sub_zero,← equal]
  simp_rw [Nat.add_comm 2]
  exact add_le_add start cn_sum

end CNSAV
