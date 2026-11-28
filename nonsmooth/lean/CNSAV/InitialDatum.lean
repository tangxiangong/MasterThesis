import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! Exact endpoint regularity of the numerical example with β=7/4. -/
namespace CNSAV.InitialDatum
open Set MeasureTheory intervalIntegral

def g (x : ℝ) := x*(1-x)
def j (x : ℝ) := 1-2*x
noncomputable def power (p x : ℝ) := (g x)^p
noncomputable def f := power (7/4)
noncomputable def df (x : ℝ) := (7/4)*power (3/4) x*j x
noncomputable def ddf (x : ℝ) := (21/16)*power (-1/4) x*(j x)^2-(7/2)*power (3/4) x
noncomputable def dddf (x : ℝ) := -(21/64)*power (-5/4) x*(j x)^3-(63/8)*power (-1/4) x*j x

theorem g_positive {x : ℝ} (hx : x ∈ Ioo 0 1) : 0 < g x := mul_pos hx.1 (sub_pos.mpr hx.2)

theorem hasDeriv_g (x : ℝ) : HasDerivAt g (j x) x := by
  convert (hasDerivAt_id' x).mul ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id' x)) using 1
  dsimp [j]; ring

theorem hasDeriv_j (x : ℝ) : HasDerivAt j (-2) x := by
  simpa [j] using (hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id' x).const_mul (2:ℝ))

theorem hasDeriv_power (p : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivAt (power p) (p*power (p-1) x*j x) x :=
  (Real.hasDerivAt_rpow_const (Or.inl (g_positive hx).ne')).comp x (hasDeriv_g x)

theorem hasDeriv_f {x : ℝ} (hx : x ∈ Ioo 0 1) : HasDerivAt f (df x) x := by
  simpa only [f,df,show (7/4:ℝ)-1=3/4 by norm_num] using hasDeriv_power (7/4) hx

theorem hasDeriv_df {x : ℝ} (hx : x ∈ Ioo 0 1) : HasDerivAt df (ddf x) x := by
  have h := ((hasDeriv_power (3/4) hx).const_mul (7/4:ℝ)).mul (hasDeriv_j x)
  convert h using 1
  dsimp [ddf]; rw [show (3/4:ℝ)-1= -1/4 by norm_num]; ring

theorem hasDeriv_ddf {x : ℝ} (hx : x ∈ Ioo 0 1) : HasDerivAt ddf (dddf x) x := by
  have h := (((hasDeriv_power (-1/4) hx).const_mul (21/16:ℝ)).mul ((hasDeriv_j x).pow 2)).sub
    ((hasDeriv_power (3/4) hx).const_mul (7/2:ℝ))
  convert h using 1
  dsimp [dddf]; rw [show (-1/4:ℝ)-1= -5/4 by norm_num,show (3/4:ℝ)-1= -1/4 by norm_num]; ring

theorem endpoints : f 0=0 ∧ f 1=0 ∧ df 0=0 ∧ df 1=0 := by
  norm_num [f,df,power,g,j,Real.zero_rpow]

theorem symmetric_second (x : ℝ) : ddf (1-x)=ddf x := by
  have hg : g (1-x)=g x := by dsimp [g]; ring
  have hj : j (1-x)= -(j x) := by dsimp [j]; ring
  simp [ddf,power,hg,hj]

/-- On the left half the second derivative is dominated by 7 x^(-1/4).
Symmetry gives the same bound at the other endpoint. -/
theorem second_upper {x : ℝ} (hx : x ∈ Ioc 0 (1/2)) : |ddf x| ≤ 7*x^(-(1/4:ℝ)) := by
  have hpos := hx.1
  have hx1 : x ≤ 1 := by linarith [hx.2]
  have hg : 0 < g x := mul_pos hpos (by linarith [hx.2])
  have g1 : g x ≤ 1 := by dsimp [g]; nlinarith [sq_nonneg x]
  have ghalf : x*(1/2) ≤ g x := by dsimp [g]; nlinarith [mul_nonneg hpos.le (sub_nonneg.mpr hx.2)]
  have a := Real.rpow_le_rpow_of_nonpos (mul_pos hpos (by norm_num : (0:ℝ)<1/2)) ghalf
    (by norm_num : -(1/4:ℝ) ≤ 0)
  rw [Real.mul_rpow hpos.le (by norm_num)] at a
  have two : (1/2:ℝ)^(-(1/4:ℝ)) ≤ 2 := by
    have h := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ) ≤ 1)
      (by norm_num : (-1:ℝ) ≤ -(1/4:ℝ))
    simpa [Real.rpow_neg_one] using h
  have b : power (3/4) x ≤ 1 := Real.rpow_le_one hg.le g1 (by norm_num)
  have p0 : 0 ≤ power (-1/4) x := Real.rpow_nonneg hg.le _
  have p1 : 0 ≤ power (3/4) x := Real.rpow_nonneg hg.le _
  have xw := Real.rpow_nonneg hpos.le (-(1/4:ℝ))
  have w1 : 1 ≤ x^(-(1/4:ℝ)) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hpos hx1 (by norm_num)
  have j1 : (j x)^2 ≤ 1 := by dsimp [j]; nlinarith [mul_nonneg hpos.le (sub_nonneg.mpr hx1)]
  have ab : power (-1/4) x ≤ 2*x^(-(1/4:ℝ)) := by
    change (g x)^(-1/4:ℝ) ≤ _
    norm_num at a ⊢
    nlinarith [mul_le_mul_of_nonneg_left two xw]
  have upper := abs_sub ((21/16:ℝ)*power (-1/4) x*(j x)^2) ((7/2:ℝ)*power (3/4) x)
  rw [abs_of_nonneg (by positivity : 0 ≤ (21/16:ℝ)*power (-1/4) x*(j x)^2),
    abs_of_nonneg (by positivity : 0 ≤ (7/2:ℝ)*power (3/4) x)] at upper
  dsimp [ddf]
  nlinarith [mul_le_mul_of_nonneg_left j1 p0]

/-- The third derivative has a non-cancelling singularity. The two terms
have the same sign on (0,1/4), so no asymptotic remainder is postulated. -/
theorem third_lower {x : ℝ} (hx : x ∈ Ioo 0 (1/4)) :
    (21/512:ℝ)*x^(-(5/4:ℝ)) ≤ |dddf x| := by
  have hpos := hx.1
  have hg := g_positive (show x ∈ Ioo 0 1 from ⟨hpos,by linarith [hx.2]⟩)
  have gx : g x ≤ x := by dsimp [g]; nlinarith [sq_nonneg x]
  have jx : (1/2:ℝ) ≤ j x := by dsimp [j]; linarith [hx.2]
  have high := Real.rpow_le_rpow_of_nonpos hg gx (by norm_num : -(5/4:ℝ) ≤ 0)
  have high' : x^(-(5/4:ℝ)) ≤ power (-5/4) x := by simpa [power,neg_div] using high
  have low : 0 ≤ power (-1/4) x := Real.rpow_nonneg hg.le _
  have other := mul_nonneg low (by linarith : 0 ≤ j x)
  have mult := mul_le_mul high' (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) jx 3)
    (by norm_num) (Real.rpow_nonneg hg.le _)
  have neg := neg_abs_le (dddf x)
  dsimp [dddf] at neg ⊢
  nlinarith

theorem second_sq_integrable : IntegrableOn (fun x : ℝ => (ddf x)^2) (Ioo 0 1) := by
  have half : (0:ℝ)<1/2 := by norm_num
  have major := (integrableOn_Ioo_rpow_iff (s := -(1/2:ℝ)) half).mpr (by norm_num)
  have left : IntegrableOn (fun x : ℝ => (ddf x)^2) (Ioo 0 (1/2)) := by
    apply (major.const_mul 49).mono' (by unfold ddf power g j; fun_prop)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
    have upper := pow_le_pow_left₀ (abs_nonneg (ddf x)) (second_upper ⟨hx.1,hx.2.le⟩) 2
    rw [sq_abs,mul_pow,← Real.rpow_mul_natCast hx.1.le,show -(1/4:ℝ)*(2:ℕ)= -(1/2:ℝ) by norm_num] at upper
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    norm_num at upper ⊢
    exact upper
  have li := (intervalIntegrable_iff_integrableOn_Ioo_of_le half.le).mpr left
  have refl := (li.comp_sub_left 1).symm
  norm_num [symmetric_second] at refl
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0:ℝ)≤1)).mp (li.trans refl)

theorem third_sq_not_integrable : ¬ IntegrableOn (fun x : ℝ => (dddf x)^2) (Ioo 0 1) := by
  intro assumed
  have localInt := assumed.mono_set (s := Ioo 0 (1/4:ℝ)) (Ioo_subset_Ioo_right (by norm_num))
  have h : IntegrableOn (fun x : ℝ => x^(-(5/2:ℝ))) (Ioo 0 (1/4)) := by
    apply (localInt.const_mul ((512/21:ℝ)^2)).mono' (by fun_prop)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
    have nonneg := Real.rpow_nonneg hx.1.le (-(5/4:ℝ))
    have sq := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ)≤21/512) nonneg) (third_lower hx) 2
    rw [sq_abs,mul_pow,← Real.rpow_mul_natCast hx.1.le,show -(5/4:ℝ)*(2:ℕ)= -(5/2:ℝ) by norm_num] at sq
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx.1.le _)]
    linarith only [sq]
  have bad := (integrableOn_Ioo_rpow_iff (by norm_num : (0:ℝ)<1/4)).mp h
  norm_num at bad

noncomputable def velocity (p : ℝ × ℝ) : ℝ × ℝ :=
  (f p.1*df p.2,-df p.1*f p.2)

theorem continuous_velocity : Continuous velocity := by
  have cg : Continuous g := by unfold g; fun_prop
  have cj : Continuous j := by unfold j; fun_prop
  have cf : Continuous f := (Real.continuous_rpow_const (by norm_num : (0:ℝ)≤7/4)).comp cg
  have cd : Continuous df := by
    have hp : Continuous (power (3/4)) := (Real.continuous_rpow_const (by norm_num : (0:ℝ)≤3/4)).comp cg
    exact (continuous_const.mul hp).mul cj
  unfold velocity; fun_prop

theorem velocity_square_bound {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    ((velocity (x,y)).1)^2+((velocity (x,y)).2)^2 ≤ 49/8 := by
  have bounds (a : ℝ) (ha : a ∈ Icc 0 1) : |f a| ≤ 1 ∧ |df a| ≤ 7/4 := by
    have g0 : 0 ≤ g a := mul_nonneg ha.1 (sub_nonneg.mpr ha.2)
    have g1 : g a ≤ 1 := by dsimp [g]; nlinarith [ha.2,sq_nonneg a]
    have f0 : 0 ≤ f a := Real.rpow_nonneg g0 _
    have p0 : 0 ≤ power (3/4) a := Real.rpow_nonneg g0 _
    have p1 : power (3/4) a ≤ 1 := Real.rpow_le_one g0 g1 (by norm_num)
    have j1 : |j a| ≤ 1 := by rw [abs_le]; dsimp [j]; constructor <;> linarith [ha.1,ha.2]
    refine ⟨by rw [abs_of_nonneg f0]; exact Real.rpow_le_one g0 g1 (by norm_num),?_⟩
    rw [df,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (7/4:ℝ)*power (3/4) a)]
    nlinarith [mul_le_mul p1 j1 (abs_nonneg _) zero_le_one]
  have bx := bounds x hx
  have by' := bounds y hy
  have u := mul_le_mul bx.1 by'.2 (abs_nonneg _) zero_le_one
  have v := mul_le_mul bx.2 by'.1 (abs_nonneg _) (by norm_num : (0:ℝ)≤7/4)
  rw [← abs_mul] at u v
  have su := pow_le_pow_left₀ (abs_nonneg _) u 2
  have sv := pow_le_pow_left₀ (abs_nonneg _) v 2
  rw [sq_abs] at su sv
  dsimp [velocity]; nlinarith

theorem no_slip (x y : ℝ) (boundary : x=0 ∨ x=1 ∨ y=0 ∨ y=1) : velocity (x,y)=0 := by
  obtain ⟨f₀,f₁,d₀,d₁⟩ := endpoints
  rcases boundary with h|h|h|h <;> simp [h,velocity,f₀,f₁,d₀,d₁]

theorem velocity_partials {x y : ℝ} (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) :
    HasDerivAt (fun t => (velocity (t,y)).1) (df x*df y) x ∧
    HasDerivAt (fun t => (velocity (x,t)).2) (-df x*df y) y ∧
    HasDerivAt (fun t => (velocity (x,t)).1) (f x*ddf y) y ∧
    HasDerivAt (fun t => (velocity (t,y)).2) (-ddf x*f y) x :=
  ⟨(hasDeriv_f hx).mul_const (df y),(hasDeriv_f hy).const_mul (-df x),
    (hasDeriv_df hy).const_mul (f x),(hasDeriv_df hx).neg.mul_const (f y)⟩

theorem divergence_free {x y : ℝ} (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) :
    deriv (fun t => (velocity (t,y)).1) x+deriv (fun t => (velocity (x,t)).2) y=0 := by
  rw [(velocity_partials hx hy).1.deriv,(velocity_partials hx hy).2.1.deriv]; ring

noncomputable def unitMeasure : Measure ℝ := volume.restrict (Ioo 0 1)

theorem first_partials_L2 :
    Integrable (fun p : ℝ × ℝ => (df p.1*df p.2)^2) (unitMeasure.prod unitMeasure) ∧
    Integrable (fun p : ℝ × ℝ => (f p.1*ddf p.2)^2) (unitMeasure.prod unitMeasure) ∧
    Integrable (fun p : ℝ × ℝ => (-ddf p.1*f p.2)^2) (unitMeasure.prod unitMeasure) := by
  have cg : Continuous g := by unfold g; fun_prop
  have cf : Continuous f := (Real.continuous_rpow_const (by norm_num : (0:ℝ)≤7/4)).comp cg
  have cd : Continuous df := by
    have hp : Continuous (power (3/4)) := (Real.continuous_rpow_const (by norm_num : (0:ℝ)≤3/4)).comp cg
    exact (continuous_const.mul hp).mul (by unfold j; fun_prop)
  have f2 : Integrable (fun x => (f x)^2) unitMeasure :=
    ((cf.pow 2).integrableOn_Icc (a:=0) (b:=1)).mono_set Ioo_subset_Icc_self
  have d2 : Integrable (fun x => (df x)^2) unitMeasure :=
    ((cd.pow 2).integrableOn_Icc (a:=0) (b:=1)).mono_set Ioo_subset_Icc_self
  have dd2 : Integrable (fun x => (ddf x)^2) unitMeasure := second_sq_integrable
  simpa only [mul_pow,neg_sq] using And.intro (d2.mul_prod d2) ⟨f2.mul_prod dd2,dd2.mul_prod f2⟩

theorem second_partial_xx {x y : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivAt (fun s => -ddf s*f y) (-dddf x*f y) x := (hasDeriv_ddf hx).neg.mul_const _

theorem second_partial_not_L2 :
    ¬ Integrable (fun p : ℝ × ℝ => (-dddf p.1*f p.2)^2) (unitMeasure.prod unitMeasure) := by
  intro h
  letI : SFinite unitMeasure := by unfold unitMeasure; infer_instance
  have hu : unitMeasure univ ≠ 0 := by norm_num [unitMeasure,Real.volume_Ioo]
  letI : NeZero unitMeasure := ⟨fun h => hu (by rw [h]; simp)⟩
  have good : ∀ᵐ y ∂unitMeasure, y ∈ Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  obtain ⟨y,hy,hint⟩ := (good.and h.prod_left_ae).exists
  have pos : 0 < f y := Real.rpow_pos_of_pos (g_positive hy) _
  apply third_sq_not_integrable
  change Integrable (fun x : ℝ => (dddf x)^2) unitMeasure
  have hprod := hint.const_mul ((f y)^2)⁻¹
  convert hprod using 1
  ext x
  simp [mul_pow,pos.ne',mul_comm]

end CNSAV.InitialDatum
