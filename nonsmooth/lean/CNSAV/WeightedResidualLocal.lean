import CNSAV.Sampled
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Integral consistency estimates on a two-step Crank–Nicolson patch. -/

namespace CNSAV
open Set MeasureTheory intervalIntegral

section Affine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem patch_taylor_integral (f d dd : ℝ → E) (F : ℝ → ℝ)
    {c m z : ℝ} (hm : m ∈ Icc c z)
    (df : ∀ x, HasDerivAt f (d x) x) (d2 : ∀ x, HasDerivAt d (dd x) x)
    (cdd : Continuous dd) (cF : Continuous F) (bound : ∀ x ∈ Icc c z, ‖dd x‖ ≤ F x) :
    ∀ x ∈ Icc c z, ‖f x-(f m+(x-m) • d m)‖ ≤ (z-c)*(∫ r in c..z,F r) := by
  have hcz := hm.1.trans hm.2
  have nonneg : ∀ x ∈ Icc c z, 0 ≤ F x := fun x hx => (norm_nonneg _).trans (bound x hx)
  have ae_nonneg : 0 ≤ᵐ[volume.restrict (Ioc c z)] F := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
    exact nonneg x ⟨hx.1.le,hx.2⟩
  have compare {a b : ℝ} (ha : c ≤ a) (hab : a ≤ b) (hb : b ≤ z) :
      ‖∫ r in a..b,dd r‖ ≤ ∫ r in c..z,F r := by
    apply (intervalIntegral.norm_integral_le_integral_norm (μ := volume) hab).trans
    exact (integral_mono_on hab (cdd.norm.intervalIntegrable a b) (cF.intervalIntegrable a b)
      (fun x hx => bound x ⟨ha.trans hx.1,hx.2.trans hb⟩)).trans
      (integral_mono_interval ha hab hb ae_nonneg (cF.intervalIntegrable c z))
  have deriv_bound (x : ℝ) (hx : x ∈ Icc c z) :
      ‖d x-d m‖ ≤ ∫ r in c..z,F r := by
    rcases le_total m x with h | h
    · rw [← integral_eq_sub_of_hasDerivAt (fun r _ => d2 r) (cdd.intervalIntegrable m x)]
      exact compare hm.1 h hx.2
    · rw [norm_sub_rev,← integral_eq_sub_of_hasDerivAt (fun r _ => d2 r) (cdd.intervalIntegrable x m)]
      exact compare hx.1 h hm.2
  let R := fun x : ℝ => f x-(x-m) • d m
  have hR (x : ℝ) : HasDerivAt R (d x-d m) x := by
    simpa [R] using (df x).sub (((hasDerivAt_id' x).sub_const m).smul_const (d m))
  intro x hx
  have h := (convex_Icc c z).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hR x).hasDerivWithinAt) deriv_bound hm hx
  have dist : ‖x-m‖ ≤ z-c := by
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [hx.1,hx.2,hm.1,hm.2]
  have hF : 0 ≤ ∫ r in c..z,F r := intervalIntegral.integral_nonneg hcz nonneg
  have id : f x-(f m+(x-m) • d m)=R x-R m := by
    simp only [R,sub_self,zero_smul,sub_zero]
    abel
  rw [id]
  exact h.trans ((mul_le_mul_of_nonneg_left dist hF).trans_eq (by ring))

private theorem affine_patch_errors (f d dd : ℝ → E) (F : ℝ → ℝ)
    {c a z : ℝ} (hc : c < a) (haz : a < z)
    (df : ∀ x, HasDerivAt f (d x) x) (d2 : ∀ x, HasDerivAt d (dd x) x)
    (cdd : Continuous dd) (cF : Continuous F) (bound : ∀ x ∈ Icc c z, ‖dd x‖ ≤ F x) :
    let m := (a+z)/2
    let r := (z-a)/(2*(a-c))
    let e := (z-c)*(∫ x in c..z,F x)
    ‖(1/2 : ℝ) • (f a+f z)-f m‖ ≤ e ∧
    ‖(1/(z-a)) • (∫ x in a..z,f x)-f m‖ ≤ e ∧
    ‖(1+r) • f a-r • f c-f m‖ ≤ (1+2*r)*e := by
  let m := (a+z)/2
  let r := (z-a)/(2*(a-c))
  let e := (z-c)*(∫ x in c..z,F x)
  let R := fun x => f x-(f m+(x-m) • d m)
  let L := fun x => f m+(x-m) • d m
  have hm : m ∈ Icc c z := ⟨by dsimp [m]; linarith,by dsimp [m]; linarith⟩
  have hR : ∀ x ∈ Icc c z, ‖R x‖ ≤ e := patch_taylor_integral f d dd F hm df d2 cdd cF bound
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr haz.le) (by linarith)
  have ha' : a ∈ Icc c z := ⟨hc.le,haz.le⟩
  have hz' : z ∈ Icc c z := ⟨hc.le.trans haz.le,le_rfl⟩
  have hRA := hR a ha'
  have hRZ := hR z hz'
  have hRC := hR c ⟨le_rfl,hc.le.trans haz.le⟩
  have ac : (1+r)*(a-m)-r*(c-m)=0 := by
    dsimp [m,r]
    field_simp [ne_of_gt (sub_pos.mpr hc)]
    ring
  have az : a-m+(z-m)=0 := by dsimp [m]; ring
  refine ⟨?_,?_,?_⟩
  · have id : (1/2 : ℝ) • (f a+f z)-f m=(1/2 : ℝ) • (R a+R z) := by
      dsimp only [R]
      have az' := congrArg (fun s : ℝ => s • d m) az
      linear_combination (norm := module) (1/2 : ℝ) • az'
    rw [id,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    linarith [norm_add_le (R a) (R z)]
  · have ca : Continuous f := continuous_iff_continuousAt.mpr (fun x => (df x).continuousAt)
    have cL : Continuous L := by dsimp [L]; fun_prop
    have int_L : (∫ x in a..z,L x)=(z-a) • f m := by
      dsimp only [L]
      rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable a z)
        ((by fun_prop : Continuous (fun x : ℝ => (x-m) • d m)).intervalIntegrable a z),
        intervalIntegral.integral_const,intervalIntegral.integral_smul_const]
      have affine_int : (∫ x in a..z,x-m)=0 := by
        have h := intervalIntegral.integral_sub
          ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable (μ := volume) a z)
          (intervalIntegral.intervalIntegrable_const (c := m))
        change (∫ x in a..z,x-m)=(∫ x in a..z,x)-(∫ x in a..z,m) at h
        rw [h,integral_id,intervalIntegral.integral_const,smul_eq_mul]
        dsimp [m]; ring
      rw [affine_int,zero_smul,add_zero]
    have int_R : (∫ x in a..z,R x)=(∫ x in a..z,f x)-(z-a) • f m := by
      change (∫ x in a..z,f x-L x)=_
      rw [intervalIntegral.integral_sub (ca.intervalIntegrable a z) (cL.intervalIntegrable a z),int_L]
    have id : (1/(z-a)) • (∫ x in a..z,R x)=(1/(z-a)) • (∫ x in a..z,f x)-f m := by
      rw [int_R,smul_sub,smul_smul,one_div,inv_mul_cancel₀ (ne_of_gt (sub_pos.mpr haz)),one_smul]
    rw [← id]
    exact average_norm_bound R haz (fun x hx => hR x ⟨hc.le.trans hx.1,hx.2⟩)
  · have id : (1+r) • f a-r • f c-f m=(1+r) • R a-r • R c := by
      dsimp only [R]
      have ac' := congrArg (fun s : ℝ => s • d m) ac
      linear_combination (norm := module) ac'
    rw [id]
    apply (norm_sub_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ 1+r),abs_of_nonneg hr]
    nlinarith [mul_le_mul_of_nonneg_left hRA (by positivity : 0 ≤ 1+r),
      mul_le_mul_of_nonneg_left hRC hr]

end Affine

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The positive scalar majorant for the second derivatives of the reference
velocity and its quadratic convection force on a regular time patch. -/
noncomputable def residualCurvature (y η : ℝ → H) (s : ℝ) :=
  1+‖η s‖+‖y s‖^2

set_option maxHeartbeats 800000 in
/-- The joint residual of the sampled exact Crank–Nicolson step is bounded
by the step length times the integral of `residualCurvature` on the two-step
patch. The constants depend on the data and step ratio bounds. -/
theorem sampled_integral_residual (J : H ≃L[ℝ] V) (B : H →L[ℝ] H →L[ℝ] StrongDual ℝ H)
    (t : ℕ → ℝ) (w y η : ℝ → H) {T γ K L R P : ℝ} (i : ℕ)
    (hc : t (i+1)<t (i+2)) (ha : t (i+2)<t (i+3)) (ha₀ : 0 ≤ t (i+2)) (hT : t (i+3) ≤ T)
    (hγ : 0 ≤ γ) (hK : 0 ≤ K) (hL : 0 ≤ L) (hR : 0 ≤ R) (hP : 0 ≤ P)
    (ratio : regRatio t i/2 ≤ R) (patch : t (i+3)-t (i+1) ≤ P*regK t i)
    (skew : ∀ v, B v v v=0) (conv : ∀ u v, ‖B u v‖ ≤ L*‖u‖*‖v‖)
    (hw : ∀ s, HasDerivAt w (y s) s) (hy : ∀ s, HasDerivAt y (η s) s) (cη : Continuous η)
    (ode : ∀ s ∈ Icc (t (i+2)) (t (i+3)), J (y s)+stokesOperator J (J (w s))+
      convectionOperator J B (J (w s)) (J (w s))=0)
    (bounded : ∀ s ∈ Icc (t (i+1)) (t (i+3)), ‖w s‖ ≤ K) :
    let Kx := (1+2*R)*K
    let Cη := 2*L*(K+1)
    let F := Real.exp (γ*T)
    let C := (2+2*L*Kx*(1+2*R)+Cη+F*L*Kx^2*(2+2*R))*P+F*γ^2*(L*Kx^2)+γ^3/2
    ‖sampledVelocityResidual J B t w 1 γ i‖+|sampledScalarResidual B t w γ i| ≤
      C*regK t i*(∫ s in t (i+1)..t (i+3),residualCurvature y η s) := by
  let a := t (i+2)
  let z := t (i+3)
  let c := t (i+1)
  let k := z-a
  let m := (a+z)/2
  let r := k/(2*(a-c))
  let X := (1+r) • w a-r • w c
  let W := (1/2:ℝ) • (w a+w z)
  let κ := residualCurvature y η
  let q := ∫ s in c..z,κ s
  let Q := k*q
  let F := Real.exp (γ*T)
  let Kx := (1+2*R)*K
  let Cη := 2*L*(K+1)
  let s := fun t : ℝ => Real.exp (-γ*t)
  let Jm := (massDual J).comp J.toContinuousLinearMap
  let Vavg := (1/k) • (∫ s in a..z,w s)
  let Bavg := (1/k) • (∫ s in a..z,B (w s) (w s))
  have rdef : regRatio t i/2=r := by
    dsimp [regRatio,regK,r,z,a,c]
    field_simp [ne_of_gt (sub_pos.mpr hc)]
    rfl
  have xdef : predictor (regRatio t i) (sampleNodes t w) i=X := by
    unfold predictor; rw [rdef]; rfl
  have hcz := hc.le.trans ha.le
  have hk : 0 < k := sub_pos.mpr ha
  have hr : 0 ≤ r := div_nonneg hk.le (by dsimp [c,a]; linarith only [hc])
  rw [rdef] at ratio
  have cy := continuous_iff_continuousAt.mpr (fun x => (hy x).continuousAt)
  have cw := continuous_iff_continuousAt.mpr (fun x => (hw x).continuousAt)
  have cκ : Continuous κ := by
    change Continuous (fun x => 1+‖η x‖+‖y x‖^2)
    fun_prop
  have hκ x : 1 ≤ κ x := by dsimp [κ,residualCurvature]; linarith only [norm_nonneg (η x),sq_nonneg ‖y x‖]
  have len : z-c ≤ q := by
    have h := integral_mono_on (μ := volume) hcz (intervalIntegral.intervalIntegrable_const (c := (1:ℝ))) (cκ.intervalIntegrable c z)
      (fun x _ => hκ x)
    simpa [q,intervalIntegral.integral_const,smul_eq_mul] using h
  have kq : k ≤ q := (by dsimp [k]; linarith : k ≤ z-c).trans len
  have hq : 0 ≤ q := hk.le.trans kq
  have hQ : 0 ≤ Q := mul_nonneg hk.le hq
  have k2 : k^2 ≤ Q := by dsimp [Q]; nlinarith only [mul_le_mul_of_nonneg_left kq hk.le]
  have Xbd : ‖X‖ ≤ Kx := by
    have tri := norm_sub_le ((1+r) • w a) (r • w c)
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ 1+r),abs_of_nonneg hr] at tri
    have h₁ := mul_le_mul_of_nonneg_left (bounded a ⟨hc.le,ha.le⟩) (by positivity : 0 ≤ 1+r)
    have h₂ := mul_le_mul_of_nonneg_left (bounded c ⟨le_rfl,hcz⟩) hr
    dsimp only [X,Kx]
    nlinarith [mul_le_mul_of_nonneg_right ratio hK]
  have hm : m ∈ Icc c z := by constructor <;> dsimp [m,a,z,c] at * <;> linarith
  have kxK : K ≤ Kx := by dsimp [Kx]; nlinarith [mul_nonneg hR hK]
  have kx0 : 0 ≤ Kx := hK.trans kxK
  have cη0 : 0 ≤ Cη := by dsimp [Cη]; positivity
  have fpos : 0 ≤ F := (Real.exp_pos _).le
  have patchQ : (z-c)*q ≤ P*Q := by
    have h := mul_le_mul_of_nonneg_right patch hq
    change (z-c)*q ≤ (P*k)*q at h
    dsimp [Q]
    linarith only [h]
  obtain ⟨mid,avg,extra⟩ := affine_patch_errors w y η κ hc ha hw hy cη cκ
    (fun x _ => by dsimp [κ,residualCurvature]; linarith [sq_nonneg ‖y x‖])
  change ‖W-w m‖ ≤ (z-c)*q at mid
  change ‖Vavg-w m‖ ≤ (z-c)*q at avg
  change ‖X-w m‖ ≤ (1+2*r)*((z-c)*q) at extra
  have extra' : ‖X-w m‖ ≤ (1+2*R)*(P*Q) := extra.trans
    (mul_le_mul (by linarith only [ratio]) patchQ (mul_nonneg (sub_nonneg.mpr hcz) hq) (by positivity))
  have dv : ‖W-Vavg‖ ≤ 2*(P*Q) := by
    have h := calc
      ‖W-Vavg‖ ≤ ‖W-w m‖+‖w m-Vavg‖ := by
        simpa only [dist_eq_norm] using dist_triangle W (w m) Vavg
      _ ≤ (z-c)*q+(z-c)*q := add_le_add mid (by simpa only [norm_sub_rev] using avg)
    linarith only [h,patchQ]
  have dx : ‖W-X‖ ≤ (2+2*R)*(P*Q) := by
    have h : ‖W-X‖ ≤ ‖W-w m‖+‖w m-X‖ := by
      simpa only [dist_eq_norm] using dist_triangle W (w m) X
    rw [norm_sub_rev (w m) X] at h
    nlinarith only [h,extra',mid,patchQ]
  let Fb := fun x => B (w x) (w x)
  let Fd := fun x => B (w x) (y x)+B (y x) (w x)
  let Fdd := fun x => B (w x) (η x)+B (y x) (y x)+B (y x) (y x)+B (η x) (w x)
  have cFdd : Continuous Fdd := by dsimp [Fdd]; fun_prop
  have cCκ : Continuous (fun x => Cη*κ x) := by fun_prop
  have fdd (x) (hx : x ∈ Icc c z) : ‖Fdd x‖ ≤ Cη*κ x := by
    have h := bounded x hx
    have Wη : ‖B (w x) (η x)‖ ≤ L*K*‖η x‖ :=
      (conv _ _).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hL) (norm_nonneg _))
    have ηW : ‖B (η x) (w x)‖ ≤ L*‖η x‖*K :=
      (conv _ _).trans (mul_le_mul_of_nonneg_left h (by positivity))
    have yy := conv (y x) (y x)
    dsimp [Fdd,κ,residualCurvature,Cη]
    nlinarith only [norm_add_le (B (w x) (η x)) (B (y x) (y x)),
      norm_add_le (B (w x) (η x)+B (y x) (y x)) (B (y x) (y x)),
      norm_add_le (B (w x) (η x)+B (y x) (y x)+B (y x) (y x)) (B (η x) (w x)),
      Wη,ηW,yy,hL,mul_nonneg hL (norm_nonneg (η x)),mul_nonneg hL (sq_nonneg ‖y x‖),
      mul_nonneg hL hK,mul_nonneg (mul_nonneg hL hK) (sq_nonneg ‖y x‖)]
  have avgB := (affine_patch_errors Fb Fd Fdd (fun x => Cη*κ x) hc ha
    (fun x => B.hasDerivAt_of_bilinear (hw x) (hw x))
    (fun x => convection_second B w y η (hw x) (hy x)) cFdd cCκ fdd).2.1
  change ‖Bavg-B (w m) (w m)‖ ≤ (z-c)*(∫ x in c..z,Cη*κ x) at avgB
  rw [intervalIntegral.integral_const_mul] at avgB
  have dB : ‖B X X-Bavg‖ ≤ (2*L*Kx*(1+2*R)+Cη)*(P*Q) := by
    have mm := convection_consistency B X (w m) hL kx0 (by positivity)
      conv Xbd ((bounded m hm).trans kxK) extra'
    have tri : ‖B X X-Bavg‖ ≤ ‖B X X-B (w m) (w m)‖+‖B (w m) (w m)-Bavg‖ := by
      simpa only [dist_eq_norm] using dist_triangle (B X X) (B (w m) (w m)) Bavg
    rw [norm_sub_rev (B (w m) (w m)) Bavg] at tri
    nlinarith only [tri,mm,avgB,mul_le_mul_of_nonneg_left patchQ cη0]
  have normB : ‖B X X‖ ≤ L*Kx^2 := by
    nlinarith [conv X X,mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) Xbd 2) hL]
  have factor : |Real.cosh (γ*k/2)-1| ≤ (F*γ^2)*Q :=
    (exponential_defect ha₀ ha.le hT hγ).trans (mul_le_mul_of_nonneg_left k2 (by positivity))
  have velID := exact_velocity_residual Jm (innerSL ℝ) B w W X a z 1 (Real.cosh (γ*k/2)) cw
    (fun x hx => weak_evolution J B w 1 x (J (y x))
      (J.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x (hw x))
      (by simpa only [one_smul] using ode x (by simpa [a,z,min_eq_left ha.le,max_eq_right ha.le] using hx)))
  have vel : ‖sampledVelocityResidual J B t w 1 γ i‖ ≤
      (2+2*L*Kx*(1+2*R)+Cη)*(P*Q)+F*γ^2*(L*Kx^2)*Q := by
    dsimp only [sampledVelocityResidual]
    rw [xdef,sampled_midpoint,sampled_midpoint_scalar,regular_beta,scalar_factor]
    change ‖(1/k) • Jm (w z-w a)+(1 : ℝ) • innerSL ℝ W+Real.cosh (γ*k/2) • B X X‖ ≤ _
    dsimp only at velID
    rw [velID]
    change ‖(1 : ℝ) • innerSL ℝ (W-Vavg)+(Real.cosh (γ*k/2)-1) • B X X+(B X X-Bavg)‖ ≤ _
    rw [one_smul]
    have a := norm_add_le (innerSL ℝ (W-Vavg)) ((Real.cosh (γ*k/2)-1) • B X X)
    rw [innerSL_apply_norm,norm_smul,Real.norm_eq_abs] at a
    have b := norm_add_le (innerSL ℝ (W-Vavg)+(Real.cosh (γ*k/2)-1) • B X X) (B X X-Bavg)
    have scaled := mul_le_mul factor normB (norm_nonneg _) (by positivity)
    nlinarith only [a,b,dv,dB,scaled]
  have ds (x) : HasDerivAt s (-γ*s x) x := by
    simpa [s,mul_comm] using (((hasDerivAt_id' x).const_mul (-γ)).exp)
  have d2 (x) : HasDerivAt (fun x => -γ*s x) (γ^2*s x) x := by
    convert (ds x).const_mul (-γ) using 1; ring
  have sc := trapezoid_bound s (fun x => -γ*s x) (fun x => γ^2*s x) ds d2 (by dsimp [s]; fun_prop)
    ha (B := γ^2) (fun x hx => by
      have hs : s x ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hγ (ha₀.trans hx.1)])
      rw [abs_of_nonneg (mul_nonneg (sq_nonneg γ) (Real.exp_pos _).le)]
      nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg γ)])
  rw [add_comm (s z) (s a)] at sc
  have eβ : Real.exp (γ*m) ≤ F :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by dsimp [m]; linarith) hγ)
  have scalar : |sampledScalarResidual B t w γ i| ≤
      γ^3/2*Q+F*L*Kx^2*(2+2*R)*(P*Q) := by
    dsimp only [sampledScalarResidual]
    rw [xdef,sampled_midpoint,sampled_midpoint_scalar,regular_beta]
    have eq := exact_scalar_residual B X W a z γ (Real.exp (γ*m)) ((s a+s z)/2) (skew X)
    change |(s z-s a)/k+γ*((s a+s z)/2)-Real.exp (γ*m)*B X X W| ≤ _
    rw [eq]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hγ,abs_of_pos (Real.exp_pos _)]
    have raw := (B X X).le_opNorm (W-X)
    rw [Real.norm_eq_abs] at raw
    have nonlinear := raw.trans (mul_le_mul normB dx (norm_nonneg _) (by positivity))
    have ew := mul_le_mul eβ nonlinear (abs_nonneg _) fpos
    change |(s a+s z)/2-(∫ x in a..z,s x)/k| ≤ k^2*γ^2/2 at sc
    have qγ := mul_le_mul_of_nonneg_left k2 (by positivity : 0 ≤ γ^3/2)
    nlinarith only [ew,mul_le_mul_of_nonneg_left sc hγ,qγ]
  dsimp only
  change _ ≤ _ * k * q
  apply (add_le_add vel scalar).trans_eq
  dsimp [Q]
  ring

end CNSAV
