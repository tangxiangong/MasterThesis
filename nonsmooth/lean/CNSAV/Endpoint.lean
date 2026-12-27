import CNSAV.ExactTemporal
import CNSAV.EndpointWeights

/-! Second-order temporal convergence at the critical grading exponent. -/
namespace CNSAV
open Set MeasureTheory
open scoped BigOperators

set_option maxHeartbeats 2200000 in
/-- At the critical grading exponent, the exact-divergence diagonal
convection estimate closes the joint error and the nodal energy bound.
The integrated consistency budget replaces the singular pointwise
residual sum at this exponent. -/
theorem temporal_at_critical_grading_of_budget {T G D R P g V₀ S₀ γ K L Q Cρ : ℝ}
    (hT : 0 < T) (hG : 0 ≤ G) (hR : 0 ≤ R) (hg : 0 < g) (hγ : 0 < γ)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hQ : 0 ≤ Q) (hCρ : 0 ≤ Cρ) :
    ∃ M ≥ 0, ∃ τ₀ > 0, ∀ {H V : Type}
      [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      (N : ℕ) (t : ℕ → ℝ) (τ : ℝ) (J : H ≃L[ℝ] V) (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H)
      (w y η ξ : ℝ → H) (U : ℕ → V) (S : ℕ → ℝ),
      TwoSidedMesh N t T τ (3/4) G D R P g V₀ S₀ →
      τ ≤ τ₀ → SpatialControl J b 1 K →
      (∀ d z, |convectionForm J b d d z| ≤ Q*‖d‖*‖J.symm d‖*‖J.symm z‖) →
      (∀ x, HasDerivAt w (y x) x) → (∀ x, HasDerivAt y (η x) x) →
      (∀ x, HasDerivAt η (ξ x) x) → Continuous ξ →
      (∀ x, J (y x)+stokesOperator J (J (w x))+convectionOperator J b (J (w x)) (J (w x))=0) →
      ‖J (w 0)‖^2 ≤ L → ‖w 0‖^2 ≤ L →
      Trajectory (N+2) t 1 γ (J (w 0)) (fun v z => stiffnessForm J v z)
        (fun a v z => convectionForm J b a v z) U S →
      (∀ j ≤ N, (∑ i ∈ Finset.range j, regK t i*(residualSize J b w t 1 γ i)^2) ≤ Cρ*τ^4) →
      (∀ i ≤ N+2, ‖J.symm (U i)‖ ≤ M) ∧
      (∀ i ≤ N+2, jointEnergy J w t γ U S i ≤ M*τ^4) ∧
      (∀ j ≤ N+2, prefixDissipation j J w t 1 γ U S ≤ M*τ^4) := by
  let ν : ℝ := 1
  have hν : 0 < ν := zero_lt_one
  obtain ⟨Z,z1,reg⟩ := fe_smoothing T ν K L hT.le hν hK hL
  have z0 := zero_le_one.trans z1
  let Hs := Real.sqrt Z
  have hs : 0 ≤ Hs := Real.sqrt_nonneg _
  let Xc := 2*K*((1+2*R)*(1+K)*Hs)
  let F := Real.exp (γ*T)
  have hf : 0 ≤ F := (Real.exp_pos _).le
  have hx : 0 ≤ Xc := by dsimp [Xc]; positivity
  obtain ⟨Cr,cr,rate⟩ := averaged_sampled_residual T ν γ Hs K G D R P (3/4) hν.le hγ.le hs hK
  obtain ⟨A,hA,geom⟩ := critical_mesh_weights (D := D) (P := P) (R := R) (G := G)
    (V₀ := V₀) (S₀ := S₀) hT hg
  obtain ⟨I,hI,be⟩ := sampled_startup_error T ν γ Hs K hν hγ hs hK
  let E₀ := Real.sqrt (I/ν)
  let B := Cr*G*(max D T)^2*|S₀| /(1-(3:ℝ)/4)
  let B₀ := I*V₀^4
  let M := Hs+E₀+Xc+F+F*Hs+Q+K+A+B+B₀+Cρ
  have he : 0 ≤ E₀ := Real.sqrt_nonneg _
  have hb : 0 ≤ B := by dsimp [B]; positivity
  have hb₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
  have bounds : Hs+E₀ ≤ M ∧ Xc ≤ M ∧ F ≤ M ∧ F*Hs ≤ M ∧ Q ≤ M ∧ K ≤ M ∧
      A ≤ M ∧ B ≤ M ∧ B₀+Cρ ≤ M := by
    dsimp only [M]
    constructor <;> repeat' apply And.intro
    all_goals linarith only [hs,he,hx,hf,mul_nonneg hf hs,hQ,hK,hA,hb,hb₀,hCρ]
  obtain ⟨ms,mx,mf,mfh,mq,mk,ma,mb,mr⟩ := bounds
  have hm : 0 ≤ M := hA.trans ma
  obtain ⟨K₁,h₁,δ,hδ,method⟩ := uncoupled_regular_estimate hν hγ hm (R := 2*R) (by positivity)
  let C := K₁+B₀+Hs
  have kc : K₁ ≤ C := by dsimp [C]; linarith
  refine ⟨C,h₁.trans kc,min 1 (δ^2),lt_min zero_lt_one (pow_pos hδ 2),?_⟩
  intro H V _ _ _ _ _ _ N t τ J b w y η ξ U S geomData small space quad hw hy hη cξ ode initMass initEnergy sol budget
  have ode' : ∀ x, J (y x)+ν • stokesOperator J (J (w x))+
      convectionOperator J b (J (w x)) (J (w x))=0 := by simpa [ν] using ode
  have initEnergy' : ν*‖w 0‖^2 ≤ L := by simpa [ν] using initEnergy
  have htau := geomData.tau_pos
  have equal := geomData.equal_start
  have mesh := geomData.toMeshBounds
  have small1 := small.trans (min_le_left _ _)
  have rootSmall : Real.sqrt τ ≤ δ := (Real.sqrt_le_left hδ.le).mpr (small.trans (min_le_right _ _))
  obtain ⟨scale,weights⟩ := geom N t τ geomData small1
  have smooth := reg J b w y η ξ space hw hy hη cξ ode' initMass initEnergy'
  have smooth' x (hx : x ∈ Icc 0 T) : ‖w x‖^2 ≤ Hs^2 ∧ x^2*‖y x‖^2 ≤ Hs^2 ∧ x^4*‖η x‖^2 ≤ Hs^2 := by
    dsimp only [Hs]; rw [Real.sq_sqrt z0]; exact (smooth x hx).1
  have wbd x (hx : x ∈ Icc 0 T) := (sq_le_sq₀ (norm_nonneg _) hs).mp (smooth' x hx).1
  have dom j (hj : j ≤ N+2) : t j ∈ Icc 0 T := ⟨by rw [← mesh.zero]; exact mesh.increasing.monotone (Nat.zero_le _),
    by rw [← mesh.endTime]; exact mesh.increasing.monotone hj⟩
  let W := fun i => J (w (t i))
  let s := fun i => Real.exp (-γ*t i)
  let E := jointEnergy J w t γ U S
  let ρ := residualSize J b w t ν γ
  let Vn := fun i => W (i+1)
  let Un := fun i => U (i+1)
  let sn := sampleScalar t γ
  let Sn := fun i => S (i+1)
  let k := regK t
  let r := regRatio t
  let β := fun i => beta γ t (i+2)
  let Bf := convectionForm J b
  let rv := fun i => ((sampledVelocityResidual J b t w ν γ i).comp J.symm.toContinuousLinearMap).toLinearMap
  let rs := sampledScalarResidual b t w γ
  have tau0 : 0 ≤ τ := htau.le
  have hp i : 0 ≤ ρ i := add_nonneg (norm_nonneg _) (abs_nonneg _)
  have point := rate N τ t J b w y η mesh (fun v => space.skew v v) space.energyDual hw hy
    (continuous_iff_continuousAt.mpr fun x => (hη x).continuousAt) ode' smooth'
  have unweighted j (hj : j ≤ N) : ∑ i ∈ Finset.range j, ρ i ≤ B := by
    have lower := geomData.start_lower.trans (mul_le_mul_of_nonneg_right (le_abs_self _)
      (Real.rpow_nonneg (dom 2 (by omega)).1 _))
    exact unweighted_mesh_budget mesh cr hG tau0 (by norm_num) (by norm_num) hT lower point j hj
  have first := be J b t w N U S mesh.zero equal (dom 2 (by omega)).2
    (continuous_iff_continuousAt.mpr (fun x => (hw x).continuousAt)) wbd (fun v => space.skew v v)
    space.energyDual (fun x hx => weak_evolution J b w ν x (J (y x))
      (J.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x (hw x)) (ode' x)) sol
  let dbe := fun i => t 1*(ν*‖J.symm (W i-U i)‖^2+γ*(s i-S i)^2)
  change E 1+E 2+dbe 1+dbe 2 ≤ I*t 1 at first
  have dt : 0 < t 1 := by rw [← mesh.zero]; exact mesh.increasing (by decide)
  have ed i : 0 ≤ E i := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have dd i : 0 ≤ dbe i := mul_nonneg dt.le (add_nonneg (mul_nonneg hν.le (sq_nonneg _))
    (mul_nonneg hγ.le (sq_nonneg _)))
  have eb : max (E 1) (E 2) ≤ I*t 1 := by apply max_le <;> linarith [ed 1,ed 2,dd 1,dd 2]
  have err (j : ℕ) (hj : j=1 ∨ j=2) : ‖J.symm (W j-U j)‖ ≤ E₀ := by
    have h : dbe j ≤ I*t 1 := by rcases hj with rfl | rfl <;> linarith [dd 1,dd 2,ed 1,ed 2]
    dsimp only [dbe] at h
    have e : ν*‖J.symm (W j-U j)‖^2+γ*(s j-S j)^2 ≤ I := by
      apply le_of_mul_le_mul_left _ dt; linarith only [h]
    apply (Real.le_sqrt (norm_nonneg _) (div_nonneg hI hν.le)).mpr
    apply (le_div_iff₀ hν).mpr; linarith only [e,mul_nonneg hγ.le (sq_nonneg (s j-S j))]
  have boundU j (hj : j ≤ 1) : ‖J.symm (Un j)‖ ≤ M := by
    have he' := err (j+1) (by omega)
    have tri := norm_sub_le (J.symm (W (j+1))) (J.symm (W (j+1)-Un j))
    rw [map_sub J.symm,sub_sub_cancel] at tri
    change ‖J.symm (J (w (t (j+1))))‖+_ ≥ _ at tri
    rw [ContinuousLinearEquiv.symm_apply_apply] at tri
    simp only [map_sub J.symm,W,ContinuousLinearEquiv.symm_apply_apply] at he'
    change ‖w (t (j+1))-J.symm (Un j)‖ ≤ E₀ at he'
    linarith only [he',tri,ms,wbd _ (dom (j+1) (by omega))]
  have coeff i (hi : i < N) : |β i| ≤ M ∧ |β i*midpointS sn i| ≤ M ∧ |β i| *‖J.symm (midpoint Vn i)‖ ≤ M := by
    have bg : 0 < β i ∧ β i ≤ F := by
      rw [show β i=Real.exp (γ*((t (i+2)+t (i+3))/2)) from regular_beta _ _ _]
      exact ⟨Real.exp_pos _,Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (by linarith [(dom (i+2) (by omega)).2,(dom (i+3) (by omega)).2] : (t (i+2)+t (i+3))/2 ≤ T) hγ.le)⟩
    have sb j (hj : j ≤ N+2) : 0 ≤ s j ∧ s j ≤ 1 := ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr
      (by nlinarith [mul_nonneg hγ.le (dom j hj).1])⟩
    have sm : |midpointS sn i| ≤ 1 := by
      rw [sampled_midpoint_scalar,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      change |s (i+2)+s (i+3)|/2 ≤ 1
      rw [abs_of_nonneg (add_nonneg (sb _ (by omega)).1 (sb _ (by omega)).1)]
      linarith [(sb (i+2) (by omega)).2,(sb (i+3) (by omega)).2]
    have mid : ‖J.symm (midpoint Vn i)‖ ≤ Hs := by
      change ‖J.symm (midpoint (fun j => J (sampleNodes t w j)) i)‖ ≤ Hs
      rw [midpoint_embed,ContinuousLinearEquiv.symm_apply_apply,sampled_midpoint,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
      linarith [norm_add_le (w (t (i+2))) (w (t (i+3))),
        wbd _ (dom (i+2) (by omega)),wbd _ (dom (i+3) (by omega))]
    rw [abs_mul,abs_of_pos bg.1]
    exact ⟨bg.2.trans mf,(mul_le_mul bg.2 sm (abs_nonneg _) hf).trans (by simpa using mf),
      (mul_le_mul bg.2 mid (norm_nonneg _) hf).trans mfh⟩
  have startScale : I*t 1 ≤ B₀*τ^4 := by
    have a := mul_le_mul_of_nonneg_left scale hI
    dsimp only [B₀]
    nlinarith only [a]
  -- The closure uses only the product of the squared step scale and
  -- `q`. Taking the scale as √τ and each q as τ preserves this product.
  have fourth : (Real.sqrt τ)^4*τ^2=τ^4 := by
    rw [show (Real.sqrt τ)^4=((Real.sqrt τ)^2)^2 by ring,Real.sq_sqrt tau0]
    ring
  have result := method J N (Real.sqrt τ) Vn Un sn Sn k r β ρ (weightAt t) (fun _ => τ) rs Bf rv
    (Real.sqrt_nonneg _) rootSmall (fun i => sub_pos.mpr (mesh.increasing (by omega : i+2 < i+3)))
    hp (fun _ => Real.sqrt_nonneg _) (fun _ => tau0) (monotone_const)
    (sampled_regular_steps J b w t ν γ N U S _ sol) boundU ((err 2 (Or.inr rfl)).trans
      (by linarith only [hs,ms])) (fun j hj => by
        change ‖J.symm (J (w (t (j+1))))‖ ≤ M
        rw [ContinuousLinearEquiv.symm_apply_apply]; linarith [wbd _ (dom (j+1) (by omega)),ms,he])
    (fun i hi => ⟨div_nonneg (sub_nonneg.mpr (mesh.increasing (by omega : i+2 < i+3)).le)
      (sub_nonneg.mpr (mesh.increasing (by omega : i+1 < i+2)).le),by have hr : r i/2 ≤ R := mesh.ratio i hi; linarith only [hr]⟩)
    coeff (fun i _ v => pull_residual J _ _ (le_add_of_nonneg_right (abs_nonneg _)))
    (fun i _ => le_add_of_nonneg_left (norm_nonneg _)) (fun i hi d v =>
      (predictor_linear_test J b w space hK z0 mesh (fun x hx => ⟨(smooth x hx).1.1,(smooth x hx).2⟩) i hi d v).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right mx
          (Real.sqrt_nonneg _)) (norm_nonneg _)) (norm_nonneg _)))
    (fun d z => (quad d z).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right mq (norm_nonneg _)) (norm_nonneg _)) (norm_nonneg _)))
    (fun v z => by
      change |b (J.symm v) (J.symm v) (J.symm z)| ≤ _
      have test := ((b (J.symm v) (J.symm v)).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        (space.energyDual _ _) (norm_nonneg (J.symm z)))
      rw [Real.norm_eq_abs] at test
      nlinarith only [test,mul_le_mul_of_nonneg_right mk (mul_nonneg (sq_nonneg ‖J.symm v‖) (norm_nonneg (J.symm z)))])
    (fun j hj => by
      change max (E 1) (E 2)+_ ≤ _
      have a := mul_le_mul_of_nonneg_right mr (show 0 ≤ τ^4 by positivity)
      have b := budget j hj
      change ∑ i ∈ Finset.range j, k i*(ρ i)^2 ≤ Cρ*τ^4 at b
      have id : M*(Real.sqrt τ)^4*τ^2=M*τ^4 := by rw [mul_assoc,fourth]
      rw [id]
      calc
        _ ≤ I*t 1+Cρ*τ^4 := add_le_add eb b
        _ ≤ (B₀+Cρ)*τ^4 := by nlinarith only [startScale]
        _ ≤ _ := a)
    (fun j hj => (weights j hj).1.trans ma)
    (fun j hj => (unweighted j hj).trans mb)
    (fun j hj => by
      have factor i : (Real.sqrt τ)^2*(τ*(1+weightAt t i)) = τ^2*(1+weightAt t i) := by
        rw [Real.sq_sqrt tau0]
        ring
      simp_rw [factor]
      exact (weights j hj).2.trans (mul_le_mul_of_nonneg_right ma (Real.sqrt_nonneg _)))
  obtain ⟨nodes,energy⟩ := result
  have energy' j (hj : j ≤ N) :
      max (E (j+1)) (E (j+2)+∑ i ∈ Finset.range j, k i*
        (ν*‖J.symm (midpoint (fun n => Vn n-Un n) i)‖^2+
          γ*(midpointS (fun n => sn n-Sn n) i)^2)) ≤ K₁*τ^4 := by
    have h := energy j hj
    change _ ≤ K₁*(Real.sqrt τ)^4*τ^2 at h
    exact h.trans_eq (by rw [mul_assoc,fourth])
  have firstBound : I*t 1 ≤ C*τ^4 := startScale.trans
    (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (by positivity))
  have diss j : 0 ≤ k j*(ν*‖J.symm (midpoint (fun n => Vn n-Un n) j)‖^2+
      γ*(midpointS (fun n => sn n-Sn n) j)^2) := by
    have kpos : 0 < k j := sub_pos.mpr (mesh.increasing (by omega : j+2 < j+3))
    positivity
  refine ⟨?_,?_,?_⟩
  · intro i hi
    cases i with
    | zero =>
      rw [sol.initialU,ContinuousLinearEquiv.symm_apply_apply]
      exact (wbd 0 ⟨le_rfl,hT.le⟩).trans (by dsimp [C]; linarith)
    | succ i => exact (nodes i (by omega)).trans kc
  · intro i hi
    cases i with
    | zero =>
      have tzero : t 0=0 := mesh.zero
      simp only [jointEnergy,tzero,sol.initialU,sol.initialS,sub_self,norm_zero,mul_zero,
        Real.exp_zero,zero_pow (by decide : 2 ≠ 0),add_zero]
      positivity
    | succ i =>
      cases i with
      | zero => exact ((le_max_left _ _).trans eb).trans firstBound
      | succ j =>
        have st := (le_max_right _ _).trans (energy' j (by omega))
        have localE := (le_add_of_nonneg_right (Finset.sum_nonneg (s := Finset.range j) (fun i _ => diss i))).trans st
        exact localE.trans (mul_le_mul_of_nonneg_right kc (by positivity))
  · intro i hi
    cases i with
    | zero =>
      change 0 ≤ _
      positivity
    | succ i =>
      cases i with
      | zero => exact (show dbe 1 ≤ I*t 1 by linarith only [first,ed 1,ed 2,dd 2]).trans firstBound
      | succ j =>
        have st := (le_max_right _ _).trans (energy' j (by omega))
        change E (j+2)+_ ≤ _ at st
        change dbe 1+dbe 2+(∑ i ∈ Finset.range j, k i*(ν*‖J.symm (midpoint (fun n => Vn n-Un n) i)‖^2+
          γ*(midpointS (fun n => sn n-Sn n) i)^2)) ≤ C*τ^4
        have euler : dbe 1+dbe 2 ≤ I*t 1 := by linarith only [first,ed 1,ed 2]
        have cn := (le_add_of_nonneg_left (ed (j+2))).trans st
        have c := mul_le_mul_of_nonneg_right (show K₁+B₀ ≤ C from le_add_of_nonneg_right hs)
          (show 0 ≤ τ^4 by positivity)
        nlinarith only [euler,cn,startScale,c]

end CNSAV
