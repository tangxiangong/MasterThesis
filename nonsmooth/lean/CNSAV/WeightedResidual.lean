import CNSAV.ResidualBudget
import CNSAV.SpatialControl
import CNSAV.WeightedResidualLocal

/-! Summing the integral consistency bounds on the critical graded mesh. -/

namespace CNSAV
open Set MeasureTheory intervalIntegral
open scoped BigOperators RealInnerProductSpace

private theorem integral_square_bound (f : ℝ → ℝ) (cf : Continuous f) {a b : ℝ} (h : a < b) :
    (∫ x in a..b,f x)^2 ≤ (b-a)*(∫ x in a..b,(f x)^2) := by
  let Q := ∫ x in a..b,f x
  let s := Q/(b-a)
  have pp := intervalIntegral.integral_nonneg (μ := volume) (f := fun x => (f x-s)^2) h.le (fun x _ => sq_nonneg (f x-s))
  have id (x : ℝ) : (f x-s)^2=f x^2-(2*s)*f x+s^2 := by ring
  simp_rw [id] at pp
  rw [intervalIntegral.integral_add ((cf.pow 2).sub ((continuous_const (y := (2*s))).mul cf) |>.intervalIntegrable a b)
    (intervalIntegral.intervalIntegrable_const (c := s^2)),intervalIntegral.integral_sub ((cf.pow 2).intervalIntegrable a b)
    (((continuous_const (y := (2*s))).mul cf).intervalIntegrable a b),intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul] at pp
  change 0 ≤ _-(2*s)*Q+(b-a)*s^2 at pp
  have eq : (b-a)*s=Q := by dsimp [s]; field_simp [ne_of_gt (sub_pos.mpr h)]
  have hprod := mul_nonneg (sub_nonneg.mpr h.le) pp
  rw [show (b-a)*((∫ x in a..b,f x^2)-(2*s)*Q+(b-a)*s^2)=
    (b-a)*(∫ x in a..b,f x^2)-2*((b-a)*s)*Q+((b-a)*s)^2 by ring,eq] at hprod
  linarith only [hprod]

private theorem two_step_patch_sum (t : ℕ → ℝ) (f : ℝ → ℝ) (cf : Continuous f)
    {j N : ℕ} {T : ℝ} (hj : j ≤ N) (mon : Monotone t)
    (zero : t 0=0) (last : t (N+2)=T) (nonneg : ∀ x ∈ Icc 0 T, 0 ≤ f x) :
    (∑ i ∈ Finset.range j, ∫ x in t (i+1)..t (i+3),f x) ≤ 2*(∫ x in (0:ℝ)..T,f x) := by
  have adj (q : ℕ) :
      (∑ i ∈ Finset.range j,∫ x in t (i+q)..t (i+q+1),f x)=∫ x in t q..t (j+q),f x := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ,ih (by omega)]
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
        integral_add_adjacent_intervals (μ := volume) (cf.intervalIntegrable (t q) (t (j+q)))
          (cf.intervalIntegrable (t (j+q)) (t (j+q+1)))
  have sums : (∑ i ∈ Finset.range j,∫ x in t (i+1)..t (i+3),f x)=
      (∫ x in t 1..t (j+1),f x)+(∫ x in t 2..t (j+2),f x) := by
    have split i := integral_add_adjacent_intervals (μ := volume) (cf.intervalIntegrable (t (i+1)) (t (i+2)))
        (cf.intervalIntegrable (t (i+2)) (t (i+3)))
    calc
      _ = (∑ i ∈ Finset.range j,((∫ x in t (i+1)..t (i+2),f x)+(∫ x in t (i+2)..t (i+3),f x))) :=
        Finset.sum_congr rfl (fun i _ => (split i).symm)
      _ = _ := by rw [Finset.sum_add_distrib,adj 1,adj 2]
  have ae_nonneg : 0 ≤ᵐ[volume.restrict (Ioc 0 T)] f := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
    exact nonneg x ⟨hx.1.le,hx.2⟩
  have hb q (hq : q ≤ 2) : (∫ x in t q..t (j+q),f x) ≤ ∫ x in (0:ℝ)..T,f x :=
    integral_mono_interval (by rw [← zero]; exact mon (Nat.zero_le _))
      (mon (by omega)) (by rw [← last]; exact mon (by omega)) ae_nonneg (cf.intervalIntegrable 0 T)
  rw [sums]
  linarith only [hb 1 (by decide),hb 2 (by decide)]

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

private theorem integrable_curvature_budget (T K L : ℝ) (hT : 0 ≤ T) (hK : 0 ≤ K) (hL : 0 ≤ L) :
    ∃ M ≥ 1, ∀ {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      (J : H ≃L[ℝ] V) (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H) (w y η ξ : ℝ → H),
      SpatialControl J b 1 K →
      (∀ x,HasDerivAt w (y x) x) → (∀ x,HasDerivAt y (η x) x) → (∀ x,HasDerivAt η (ξ x) x) →
      Continuous ξ → (∀ x,J (y x)+stokesOperator J (J (w x))+convectionOperator J b (J (w x)) (J (w x))=0) →
      ‖J (w 0)‖^2 ≤ L → ‖w 0‖^2 ≤ L →
      (∀ x ∈ Icc 0 T, ‖w x‖ ≤ M) ∧ (∫ x in (0:ℝ)..T,x^3*(residualCurvature y η x)^2) ≤ M := by
  obtain ⟨Z,hZ,main⟩ := semidiscrete_smoothing_with_integrals hT hK hL
  let M := 3*(T^4+Z+Z^2)+Z
  have zp := zero_le_one.trans hZ
  have zm : Z ≤ M := le_add_of_nonneg_left (by positivity)
  refine ⟨M,hZ.trans zm,?_⟩
  intro H V _ _ _ _ _ _ J b w y η ξ space hw hy hη cξ ode e₀ h₀
  let A := stokesOperator J
  let B := convectionOperator J b
  have sym := stokesOperator_symmetric J
  have pos v : 0 ≤ ⟪A v,v⟫ := (stokesOperator_energy J v).symm ▸ sq_nonneg _
  have skew (u v : V) : ⟪B u v,v⟫=0 := (test_convectionOperator J b u v v).trans (space.skew _ _)
  have bds := main A B (fun x => J (w x)) (fun x => J (y x)) (fun x => J (η x)) (fun x => J (ξ x))
    sym pos skew (by simpa [A,B] using space.diagonal) (by simpa [A,B] using space.symmetricLoad)
    (by simpa [A,B] using space.energyTest) (by simpa [A,B] using space.dualTest)
    (fun x => J.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x (hw x))
    (fun x => J.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x (hy x))
    (fun x => J.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x (hη x))
    (J.continuous.comp cξ) ode e₀ (by simpa [A,stokesOperator_energy] using h₀)
  have bound x (hx : x ∈ Icc 0 T) : ‖w x‖^2 ≤ Z ∧ x^2*‖y x‖^2 ≤ Z ∧
      (∫ r in (0:ℝ)..x,r*‖y r‖^2) ≤ Z ∧ (∫ r in (0:ℝ)..x,r^3*‖η r‖^2) ≤ Z := by
    obtain ⟨wbd,_,_,ybd,_,iy,iη⟩ := bds x hx
    simp only [A,stokesOperator_energy,ContinuousLinearEquiv.symm_apply_apply] at wbd ybd iy iη
    exact ⟨wbd,ybd,iy,iη⟩
  have cy := continuous_iff_continuousAt.mpr (fun x => (hy x).continuousAt)
  have cη := continuous_iff_continuousAt.mpr (fun x => (hη x).continuousAt)
  refine ⟨fun x hx => ?_,?_⟩
  · have wbd := (bound x hx).1
    have sq : Z ≤ Z^2 := by nlinarith only [mul_nonneg zp (sub_nonneg.mpr hZ)]
    exact ((sq_le_sq₀ (norm_nonneg _) zp).mp (wbd.trans sq)).trans zm
  · have curvature x (hx : x ∈ Icc 0 T) :
        x^3*(residualCurvature y η x)^2 ≤ 3*(T^3+x^3*‖η x‖^2+Z*(x*‖y x‖^2)) := by
      have sq : (residualCurvature y η x)^2 ≤ 3*(1+‖η x‖^2+‖y x‖^4) := by
        dsimp [residualCurvature]
        nlinarith only [sq_nonneg (1-‖η x‖),sq_nonneg (1-‖y x‖^2),
          sq_nonneg (‖η x‖-‖y x‖^2)]
      have yp := mul_le_mul_of_nonneg_right (bound x hx).2.1
        (mul_nonneg hx.1 (sq_nonneg ‖y x‖))
      have tp := pow_le_pow_left₀ hx.1 hx.2 3
      nlinarith only [mul_le_mul_of_nonneg_left sq (pow_nonneg hx.1 3),yp,tp]
    have cc : Continuous (fun x : ℝ => x^3*(residualCurvature y η x)^2) := by
      unfold residualCurvature; fun_prop
    have cy' : Continuous (fun x : ℝ => x*‖y x‖^2) := by fun_prop
    have cη' : Continuous (fun x : ℝ => x^3*‖η x‖^2) := by fun_prop
    have csum : Continuous (fun x : ℝ => 3*(T^3+x^3*‖η x‖^2+Z*(x*‖y x‖^2))) := by fun_prop
    have compare := integral_mono_on (μ := volume) hT (cc.intervalIntegrable 0 T) (csum.intervalIntegrable 0 T) curvature
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add ((continuous_const.add cη').intervalIntegrable 0 T)
      (((continuous_const (y := Z)).mul cy').intervalIntegrable 0 T),intervalIntegral.integral_add (intervalIntegral.intervalIntegrable_const (c := T^3))
      (cη'.intervalIntegrable 0 T),intervalIntegral.integral_const_mul,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at compare
    have bounds := (bound T ⟨hT,le_rfl⟩).2.2
    dsimp [M]
    nlinarith only [compare,bounds.2,mul_le_mul_of_nonneg_left bounds.1 zp,zp]

set_option maxHeartbeats 800000 in
/-- Critical grading with exponent `3/4` controls the sum of the actual
joint residual squared on every prefix. The local integral remainders
supply a factor of the patch length and each time interval is counted
at most twice. The trajectory's weighted regularity is derived from
`SpatialControl` and its two initial energy bounds. -/
theorem critical_sampled_residual_budget {T γ K L G D R P : ℝ}
    (hT : 0 < T) (hγ : 0 ≤ γ) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hG : 0 ≤ G) (hR : 0 ≤ R) (hP : 0 ≤ P) :
    ∃ Cρ ≥ 0, ∀ {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      (N : ℕ) (τ : ℝ) (t : ℕ → ℝ) (J : H ≃L[ℝ] V)
      (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H) (w y η ξ : ℝ → H),
      0 ≤ τ → MeshBounds N t T τ (3/4) G D R P → SpatialControl J b 1 K →
      (∀ x,HasDerivAt w (y x) x) → (∀ x,HasDerivAt y (η x) x) → (∀ x,HasDerivAt η (ξ x) x) →
      Continuous ξ → (∀ x,J (y x)+stokesOperator J (J (w x))+convectionOperator J b (J (w x)) (J (w x))=0) →
      ‖J (w 0)‖^2 ≤ L → ‖w 0‖^2 ≤ L →
      ∀ j ≤ N, (∑ i ∈ Finset.range j,regK t i*(residualSize J b w t 1 γ i)^2) ≤ Cρ*τ^4 := by
  obtain ⟨M,hM,bds⟩ := integrable_curvature_budget T K L hT.le hK hL
  let Kx := (1+2*R)*M
  let Cη := 2*K*(M+1)
  let F := Real.exp (γ*T)
  let C := (2+2*K*Kx*(1+2*R)+Cη+F*K*Kx^2*(2+2*R))*P+F*γ^2*(K*Kx^2)+γ^3/2
  let D' := max 1 D
  let G' := G^4*D'^3
  have d0 : 0 ≤ D' := zero_le_one.trans (le_max_left 1 D)
  have hM₀ := zero_le_one.trans hM
  have hC : 0 ≤ C := by dsimp [C,Cη,F,Kx]; positivity
  have hG' : 0 ≤ G' := by dsimp [G']; positivity
  refine ⟨2*C^2*P*G'*M,by positivity,?_⟩
  intro H V _ _ _ _ _ _ N τ t J b w y η ξ hτ mesh space hw hy hη cξ ode e₀ e₁ j hj
  obtain ⟨uniform,curvature⟩ := bds J b w y η ξ space hw hy hη cξ ode e₀ e₁
  let f := residualCurvature y η
  let g := fun x => x^3*(f x)^2
  have cY := continuous_iff_continuousAt.mpr (fun x => (hy x).continuousAt)
  have cη := continuous_iff_continuousAt.mpr (fun x => (hη x).continuousAt)
  have cf : Continuous f := by
    change Continuous (fun x => 1+‖η x‖+‖y x‖^2)
    fun_prop
  have cg : Continuous g := by dsimp [g]; fun_prop
  have pos x (hx : x ∈ Icc 0 T) : 0 ≤ g x := mul_nonneg (pow_nonneg hx.1 3) (sq_nonneg _)
  have sum i (hi : i ∈ Finset.range j) :
      regK t i*(residualSize J b w t 1 γ i)^2 ≤
        C^2*P*G'*τ^4*(∫ x in t (i+1)..t (i+3),g x) := by
    have hIN : i < N := (Finset.mem_range.mp hi).trans_le hj
    let c := t (i+1)
    let a := t (i+2)
    let z := t (i+3)
    let k := regK t i
    have hca : c < a := mesh.increasing (by omega)
    have haz : a < z := mesh.increasing (by omega)
    have hcz := hca.trans haz
    have hc0 : 0 ≤ c := by rw [← mesh.zero]; exact mesh.increasing.monotone (by omega)
    have hzT : z ≤ T := by rw [← mesh.endTime]; exact mesh.increasing.monotone (by omega)
    have hk : 0 ≤ k := sub_nonneg.mpr haz.le
    have ρ := sampled_integral_residual J b t w y η i hca haz (hc0.trans hca.le) hzT
      hγ hM₀ hK hR hP (mesh.ratio i hIN) (mesh.patch i hIN)
      (fun v => space.skew v v) space.energyDual hw hy cη (fun x _ => by simpa using ode x)
      (fun x hx => uniform x ⟨hc0.trans hx.1,hx.2.trans hzT⟩)
    change residualSize J b w t 1 γ i ≤ C*k*(∫ x in c..z,f x) at ρ
    have ρ0 : 0 ≤ residualSize J b w t 1 γ i := add_nonneg (norm_nonneg _) (abs_nonneg _)
    have sqρ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ρ0 ρ 2) hk
    have sq := integral_square_bound f cf hcz
    have int_pos := intervalIntegral.integral_nonneg (μ := volume) hcz.le (fun x _ => sq_nonneg (f x))
    have weight : k^4*(∫ x in c..z,(f x)^2) ≤ G'*τ^4*(∫ x in c..z,g x) := by
      rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
      apply integral_mono_on hcz.le
        (((continuous_const (y := (k^4))).mul (cf.pow 2)).intervalIntegrable c z)
        (((continuous_const (y := (G'*τ^4))).mul cg).intervalIntegrable c z)
      intro x hx
      have hx0 := hc0.trans hx.1
      have node : a ≤ D'*x := by
        have h := (haz.le.trans (mesh.nodes i hIN)).trans
          (mul_le_mul_of_nonneg_right (le_max_right 1 D) hc0)
        exact h.trans (mul_le_mul_of_nonneg_left hx.1 d0)
      have kbd : k ≤ G*τ*((D'*x)^(3/4:ℝ)) := (mesh.grade i hIN).trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (hc0.trans hca.le) node (by norm_num)) (mul_nonneg hG hτ))
      have fourth := pow_le_pow_left₀ hk kbd 4
      have power : ((D'*x)^(3/4:ℝ))^4=(D'*x)^3 := by
        rw [← Real.rpow_natCast ((D'*x)^(3/4:ℝ)) 4,
          ← Real.rpow_mul (mul_nonneg d0 hx0),
          show (3/4:ℝ)*(4:ℕ)=(3:ℕ) by norm_num,Real.rpow_natCast]
      rw [mul_pow, mul_pow,power,mul_pow] at fourth
      have bound := mul_le_mul_of_nonneg_right fourth (sq_nonneg (f x))
      dsimp [G',g]
      linarith only [bound]
    have compare : C^2*k^3*((∫ x in c..z,f x)^2) ≤ C^2*P*k^4*(∫ x in c..z,(f x)^2) := by
      have q := mul_le_mul_of_nonneg_left sq (by positivity : 0 ≤ C^2*k^3)
      have patch' : z-c ≤ P*k := mesh.patch i hIN
      have m := mul_le_mul_of_nonneg_right patch' (by positivity : 0 ≤ C^2*k^3*(∫ x in c..z,(f x)^2))
      nlinarith only [q,m]
    have h := mul_le_mul_of_nonneg_left weight (by positivity : 0 ≤ C^2*P)
    change k*(residualSize J b w t 1 γ i)^2 ≤ C^2*P*G'*τ^4*(∫ x in c..z,g x)
    nlinarith only [sqρ,compare,h]
  have items := Finset.sum_le_sum sum
  rw [← Finset.mul_sum] at items
  have patches := two_step_patch_sum t g cg hj mesh.increasing.monotone mesh.zero mesh.endTime pos
  have h := mul_le_mul_of_nonneg_left patches (by positivity : 0 ≤ C^2*P*G'*τ^4)
  have z := mul_le_mul_of_nonneg_left curvature (by positivity : 0 ≤ 2*C^2*P*G'*τ^4)
  nlinarith only [items,h,z]

end CNSAV
