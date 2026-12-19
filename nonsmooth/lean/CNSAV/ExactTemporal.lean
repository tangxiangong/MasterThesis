import CNSAV.AveragedConsistency
import CNSAV.MixedClosure
import CNSAV.Main

/-! Graded estimates for the sampled Galerkin and numerical trajectories. -/
namespace CNSAV
open Set
open scoped BigOperators

section
variable {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Cumulative error dissipation through physical node `m`. The first
two intervals use endpoint values and all later intervals use CN averages.
The time function `t` has equal startup intervals and `γ` is the scalar damping. -/
noncomputable def prefixDissipation (m : ℕ) (J : H ≃L[ℝ] V) (w : ℝ → H)
    (t : ℕ → ℝ) (ν γ : ℝ) (U : ℕ → V) (S : ℕ → ℝ) : ℝ :=
  match m with
  | 0 => 0
  | 1 => t 1*(ν*‖J.symm (J (w (t 1))-U 1)‖^2 + γ*(Real.exp (-γ*t 1)-S 1)^2)
  | j+2 => errorDissipation j J w t ν γ U S
end

set_option maxHeartbeats 2000000 in
/-- Apply the uncoupled closure to the actual BE–CN–SAV trajectory on
a two-sided graded mesh. The constants depend only on final time, grading,
viscosity, scalar damping, initial energy and spatial estimates. The
predictor is controlled by exact divergence or by the mixed product estimate.
Dissipation is bounded separately on every prefix including the startup. -/
theorem temporal_on_graded_mesh {T α G D R P g V₀ S₀ ν γ K L Q : ℝ}
    (hT : 0 < T) (ar : 3/4 < α ∧ α < 1) (hG : 0 ≤ G) (hR : 0 ≤ R) (hg : 0 < g) (hν : 0 < ν) (hγ : 0 < γ)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hQ : 0 ≤ Q) :
    ∃ M ≥ 0, ∃ τ₀ > 0, ∀ {H V : Type}
      [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      (N : ℕ) (t : ℕ → ℝ) (τ : ℝ) (J : H ≃L[ℝ] V) (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H)
      (w y η ξ : ℝ → H) (U : ℕ → V) (S : ℕ → ℝ),
      TwoSidedMesh N t T τ α G D R P g V₀ S₀ →
      τ ≤ τ₀ → SpatialControl J b ν K →
      PredictorControl J (convectionForm J b) α Q →
      (∀ x, HasDerivAt w (y x) x) → (∀ x, HasDerivAt y (η x) x) →
      (∀ x, HasDerivAt η (ξ x) x) → Continuous ξ →
      (∀ x, J (y x)+ν • stokesOperator J (J (w x))+convectionOperator J b (J (w x)) (J (w x))=0) →
      ‖J (w 0)‖^2 ≤ L → ν*‖w 0‖^2 ≤ L →
      Trajectory (N+2) t ν γ (J (w 0)) (fun v z => stiffnessForm J v z)
        (fun a v z => convectionForm J b a v z) U S →
      (∀ i ≤ N+2, ‖J.symm (U i)‖ ≤ M) ∧
      (∀ i ≤ N+2, jointEnergy J w t γ U S i ≤ M*τ^4*(min 1 (t i))^(4*α-3)) ∧
      (∀ j ≤ N+2, prefixDissipation j J w t ν γ U S ≤ M*τ^4*(min 1 (t j))^(4*α-3)) := by
  let μ := 2*α-3/2
  have mu : 0 < μ := by dsimp [μ]; linarith [ar.1]
  obtain ⟨Z,z1,reg⟩ := fe_smoothing T ν K L hT.le hν hK hL
  have z0 := zero_le_one.trans z1
  let Hs := Real.sqrt Z
  have hs : 0 ≤ Hs := Real.sqrt_nonneg _
  let Xc := 2*K*((1+2*R)*(1+K)*Hs)
  let F := Real.exp (γ*T)
  have hf : 0 ≤ F := (Real.exp_pos _).le
  have hx : 0 ≤ Xc := by dsimp [Xc]; positivity
  obtain ⟨Cr,cr,rate⟩ := averaged_sampled_residual T ν γ Hs K G D R P α hν.le hγ.le hs hK
  obtain ⟨B,hB,geom⟩ := graded_localized_budgets (R := R) (P := P) (V := V₀) (S := S₀) (D := D) hT ar hG hg cr
  obtain ⟨I,hI,be⟩ := sampled_startup_error T ν γ Hs K hν hγ hs hK
  let A := max 0 ((1+Real.sqrt (max D T))*(∫ x in (0:ℝ)..T,1+x^(-(1/2:ℝ))))
  have hA : 0 ≤ A := le_max_left _ _
  let E₀ := Real.sqrt (I/ν)
  let Bc := (max D T)^μ*B
  let M := Hs+E₀+Xc+F+F*Hs+Q+K+(I+1)*B+A+Bc
  have he : 0 ≤ E₀ := Real.sqrt_nonneg _
  have hc : 0 ≤ Bc := mul_nonneg (Real.rpow_nonneg (hT.le.trans (le_max_right _ _)) _) hB
  have hb : 0 ≤ (I+1)*B := by positivity
  have bounds : Hs+E₀ ≤ M ∧ Xc ≤ M ∧ F ≤ M ∧ F*Hs ≤ M ∧ Q ≤ M ∧ K ≤ M ∧
      (I+1)*B ≤ M ∧ A ≤ M ∧ Bc ≤ M ∧ B ≤ M := by
    dsimp only [M]
    have bB : B ≤ (I+1)*B := by nlinarith only [mul_nonneg hI hB]
    constructor <;> repeat' apply And.intro
    all_goals linarith only [hs,he,hx,hf,mul_nonneg hf hs,hQ,hK,hb,hA,hc,bB,hB]
  obtain ⟨ms,mx,mf,mfh,mq,mk,mb,ma,mc,mB⟩ := bounds
  have hm : 0 ≤ M := hB.trans mB
  obtain ⟨K₁,h₁,τ₀,ht,method⟩ := graded_regular_estimate
    (G := G) (D := D) (P := P) (V₀ := V₀) (S₀ := S₀) hT ar hg hR hν hγ hm hQ mq
  let C := K₁+I*B+Hs
  have kc : K₁ ≤ C := by dsimp [C]; linarith [mul_nonneg hI hB]
  refine ⟨C,h₁.trans kc,min 1 τ₀,lt_min zero_lt_one ht,?_⟩
  intro H V _ _ _ _ _ _ N t τ J b w y η ξ U S geomData small space quad hw hy hη cξ ode initMass initEnergy sol
  have htau := geomData.tau_pos
  have equal := geomData.equal_start
  have mesh := geomData.toMeshBounds
  have small1 := small.trans (min_le_left _ _)
  have small0 := small.trans (min_le_right _ _)
  have smooth := reg J b w y η ξ space hw hy hη cξ ode initMass initEnergy
  have smooth' x (hx : x ∈ Icc 0 T) : ‖w x‖^2 ≤ Hs^2 ∧ x^2*‖y x‖^2 ≤ Hs^2 ∧ x^4*‖η x‖^2 ≤ Hs^2 := by
    dsimp only [Hs]; rw [Real.sq_sqrt z0]; exact (smooth x hx).1
  have wbd x (hx : x ∈ Icc 0 T) := (sq_le_sq₀ (norm_nonneg _) hs).mp (smooth' x hx).1
  have dom j (hj : j ≤ N+2) : t j ∈ Icc 0 T := ⟨by rw [← mesh.zero]; exact mesh.increasing.monotone (Nat.zero_le _),
    by rw [← mesh.endTime]; exact mesh.increasing.monotone hj⟩
  let W := fun i => J (w (t i))
  let s := fun i => Real.exp (-γ*t i)
  let E := jointEnergy J w t γ U S
  let ρ := residualSize J b w t ν γ
  let q := fun i => (min 1 (t (i+2)))^μ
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
  have qsq i : (q i)^2=(min 1 (t (i+2)))^(4*α-3) := by
    dsimp only [q]
    rw [← Real.rpow_natCast,← Real.rpow_mul (show 0 ≤ min 1 (t (i+2)) from (sigma_pos mesh (i+1)).le)]; congr 1; dsimp [μ]; ring
  have hp i : 0 ≤ ρ i := add_nonneg (norm_nonneg _) (abs_nonneg _)
  have point := rate N τ t J b w y η mesh (fun v => space.skew v v) space.energyDual hw hy
    (continuous_iff_continuousAt.mpr fun x => (hη x).continuousAt) ode smooth'
  obtain ⟨scale,prefixes⟩ := geom N t τ ρ geomData (fun i hi => ⟨hp i,point i hi⟩) small1
  have weights j (hj : j ≤ N) : ∑ i ∈ Finset.range j, k i*(1+(weightAt t i)^2) ≤ A := by
    have sum := (mesh_budgets mesh (fun _ => 0) 0 1 le_rfl hG htau.le ar.1 hT (fun _ _ => by simp)) j hj
    have sq i : (weightAt t i)^2=1/Real.sqrt (sigmaOld t i) := Real.sq_sqrt (by positivity)
    simp_rw [sq]
    apply le_trans _ (le_max_right _ _)
    simpa only [one_pow,one_mul] using sum.2
  have first := be J b t w N U S mesh.zero equal (dom 2 (by omega)).2
    (continuous_iff_continuousAt.mpr (fun x => (hw x).continuousAt)) wbd (fun v => space.skew v v)
    space.energyDual (fun x hx => weak_evolution J b w ν x (J (y x))
      (J.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x (hw x)) (ode x)) sol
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
  have startScale j : t 1 ≤ B*τ^4*(q j)^2 := by
    rw [qsq]
    apply scale.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.rpow_le_rpow (le_min zero_le_one dt.le) (min_le_min_left _ (mesh.increasing.monotone (by omega)))
      (by linarith [ar.1])
  have startZero : E 1 ≤ M*τ^4*(min 1 (t 1))^(4*α-3) := by
    have coeffIB : I*B ≤ M := by linarith only [mb,hB]
    apply ((le_max_left _ _).trans eb).trans
    have scaled := mul_le_mul_of_nonneg_left scale hI
    linarith only [scaled,mul_le_mul_of_nonneg_right coeffIB
      (mul_nonneg (pow_nonneg tau0 4) (Real.rpow_nonneg (le_min zero_le_one dt.le) (4*α-3)))]
  have result := method J N t τ Vn Un sn Sn r β ρ (weightAt t) rs Bf rv geomData small0
    hp (fun _ => Real.sqrt_nonneg _)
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
    quad (fun v z => by
      change |b (J.symm v) (J.symm v) (J.symm z)| ≤ _
      have test := ((b (J.symm v) (J.symm v)).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        (space.energyDual _ _) (norm_nonneg (J.symm z)))
      rw [Real.norm_eq_abs] at test
      nlinarith only [test,mul_le_mul_of_nonneg_right mk (mul_nonneg (sq_nonneg ‖J.symm v‖) (norm_nonneg (J.symm z)))])
    startZero (fun j hj => by
      change max (E 1) (E 2)+_ ≤ _
      have localBd := (prefixes j hj).1
      rw [← qsq] at localBd
      have a := mul_le_mul_of_nonneg_left (startScale j) hI
      have bnd := mul_le_mul_of_nonneg_right mb (mul_nonneg (pow_nonneg tau0 4) (sq_nonneg (q j)))
      linarith only [eb,a,localBd,bnd])
    (fun j hj => (weights j hj).trans ma)
    (fun j hj => (prefixes j hj).2.1.trans mB)
    (fun j hj => (endpoint_counting mesh mu.le hT j hj (prefixes j hj).2.2).trans
      (mul_le_mul_of_nonneg_right mc htau.le))
  obtain ⟨nodes,energy⟩ := result
  have startFine : I*t 1 ≤ C*τ^4*(min 1 (t 1))^(4*α-3) := by
    have h := mul_le_mul_of_nonneg_left scale hI
    have g : I*B ≤ C := by dsimp [C]; linarith
    nlinarith only [h,mul_le_mul_of_nonneg_right g (mul_nonneg (pow_nonneg tau0 4)
      (Real.rpow_nonneg (le_min zero_le_one dt.le) (4*α-3)))]
  have diss j : 0 ≤ k j*(ν*‖J.symm (midpoint (fun n => Vn n-Un n) j)‖^2+
      γ*(midpointS (fun n => sn n-Sn n) j)^2) := by
    have kpos : 0 < k j := sub_pos.mpr (mesh.increasing (by omega : j+2 < j+3))
    positivity
  refine ⟨?_,?_,?_⟩
  · intro i hi
    cases i with
    | zero =>
      rw [sol.initialU,ContinuousLinearEquiv.symm_apply_apply]
      exact (wbd 0 ⟨le_rfl,hT.le⟩).trans (by dsimp [C]; linarith [mul_nonneg hI hB])
    | succ i => exact (nodes i (by omega)).trans kc
  · intro i hi
    cases i with
    | zero =>
      have tzero : t 0=0 := mesh.zero
      simp only [jointEnergy,tzero,sol.initialU,sol.initialS,sub_self,norm_zero,mul_zero,
        Real.exp_zero,zero_pow (by decide : 2 ≠ 0),add_zero]
      exact mul_nonneg (mul_nonneg (h₁.trans kc) (pow_nonneg tau0 4)) (Real.rpow_nonneg (by norm_num) _)
    | succ i =>
      cases i with
      | zero => exact ((le_max_left _ _).trans eb).trans startFine
      | succ j =>
        have st := (le_max_right _ _).trans (energy j (by omega))
        have localE := (le_add_of_nonneg_right (Finset.sum_nonneg (s := Finset.range j) (fun i _ => diss i))).trans st
        rw [qsq] at localE
        exact localE.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right kc (by positivity))
          (Real.rpow_nonneg (sigma_pos mesh (j+1)).le _))
  · intro i hi
    cases i with
    | zero =>
      change 0 ≤ _
      exact mul_nonneg (mul_nonneg (h₁.trans kc) (pow_nonneg tau0 4))
        (Real.rpow_nonneg (le_min zero_le_one (by linarith [mesh.zero])) _)
    | succ i =>
      cases i with
      | zero => exact (show dbe 1 ≤ I*t 1 by linarith only [first,ed 1,ed 2,dd 2]).trans startFine
      | succ j =>
        have st := (le_max_right _ _).trans (energy j (by omega))
        change E (j+2)+_ ≤ _ at st
        have startupBd := mul_le_mul_of_nonneg_left (startScale j) hI
        rw [qsq] at st startupBd
        change dbe 1+dbe 2+(∑ i ∈ Finset.range j, k i*(ν*‖J.symm (midpoint (fun n => Vn n-Un n) i)‖^2+
          γ*(midpointS (fun n => sn n-Sn n) i)^2)) ≤ C*τ^4*(min 1 (t (j+2)))^(4*α-3)
        have euler : dbe 1+dbe 2 ≤ I*t 1 := by linarith only [first,ed 1,ed 2]
        have cn := (le_add_of_nonneg_left (ed (j+2))).trans st
        refine (add_le_add (euler.trans startupBd) cn).trans ?_
        have coeff : K₁+I*B ≤ C := le_add_of_nonneg_right hs
        apply le_trans _ (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right coeff (show 0 ≤ τ^4 by positivity))
          (Real.rpow_nonneg (show 0 ≤ min 1 (t (j+2)) from (sigma_pos mesh (j+1)).le) (4*α-3)))
        apply le_of_eq
        ring

/-- Apply the uncoupled closure to the actual BE–CN–SAV trajectory on
the explicit mesh. The constants depend only on final time, grading,
viscosity, scalar damping, initial energy and spatial estimates. The
predictor is controlled by exact divergence or by the mixed product estimate.
Dissipation is bounded separately on every prefix including the startup. -/
theorem temporal_on_grid {T κ ν γ K L Q : ℝ}
    (hT : 0 < T) (hκ : 4 < κ) (hν : 0 < ν) (hγ : 0 < γ)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hQ : 0 ≤ Q) :
    ∃ M ≥ 0, ∃ τ₀ > 0, ∀ {H V : Type}
      [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      (N : ℕ) (J : H ≃L[ℝ] V) (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H)
      (w y η ξ : ℝ → H) (U : ℕ → V) (S : ℕ → ℝ),
      let t := gridNode T κ N
      let τ := gridTau T κ N
      τ ≤ τ₀ → SpatialControl J b ν K →
      PredictorControl J (convectionForm J b) (gridExponent κ) Q →
      (∀ x, HasDerivAt w (y x) x) → (∀ x, HasDerivAt y (η x) x) →
      (∀ x, HasDerivAt η (ξ x) x) → Continuous ξ →
      (∀ x, J (y x)+ν • stokesOperator J (J (w x))+convectionOperator J b (J (w x)) (J (w x))=0) →
      ‖J (w 0)‖^2 ≤ L → ν*‖w 0‖^2 ≤ L →
      Trajectory (N+2) t ν γ (J (w 0)) (fun v z => stiffnessForm J v z)
        (fun a v z => convectionForm J b a v z) U S →
      (∀ i ≤ N+2, ‖J.symm (U i)‖ ≤ M) ∧
      (∀ i ≤ N+2, jointEnergy J w t γ U S i ≤ M*τ^4*(min 1 (t i))^(4*gridExponent κ-3)) ∧
      (∀ j ≤ N+2, prefixDissipation j J w t ν γ U S ≤ M*τ^4*(min 1 (t j))^(4*gridExponent κ-3)) := by
  have kp : 0 < κ := by linarith
  obtain ⟨M,hm,τ₀,ht,est⟩ := temporal_on_graded_mesh
    (D := (1+Real.exp 1)^2) (P := 2) (V₀ := κ*(T^(1/κ)/T)) (S₀ := T/(T/2)^(1/κ))
    hT (grid_exponent_range hκ) (by positivity : 0 ≤ Real.exp 1*κ*(T^(1/κ)/T))
    (by positivity : 0 ≤ Real.exp 1/2) (by positivity : 0 < ((T/2)^(1/κ)/T)/2) hν hγ hK hL hQ
  exact ⟨M,hm,τ₀,ht,fun N J b w y η ξ U S => est N _ _ J b w y η ξ U S (explicit_two_sided_mesh hT hκ N)⟩

end CNSAV
