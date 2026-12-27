import CNSAV.InitialLayer
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

namespace CNSAV
open Set MeasureTheory intervalIntegral

/-- Uniform point and integral bounds on every prefix. Used for the
successive weighted derivative energies, with an arbitrary fixed T. -/
def LayerBound (T K : ℝ) (p : ℕ) (E D : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, t^p*E t ≤ K ∧ (∫ x in (0:ℝ)..t, x^p*D x) ≤ K

/-- Two successive tests of the first differentiated ODE. The first
integral controls exactly the derivative-of-weight term in the second. -/
theorem first_layers (y h A dy dh : ℝ → ℝ) {T C L : ℝ} (hT : 0 ≤ T)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (y0 : ∀ x ∈ Icc 0 T, 0 ≤ y x)
    (h0 : ∀ x ∈ Icc 0 T, 0 ≤ h x) (a0 : ∀ x ∈ Icc 0 T, 0 ≤ A x)
    (hy : ∀ x, HasDerivAt y (dy x) x) (hh : ∀ x, HasDerivAt h (dh x) x)
    (cdy : Continuous dy) (cdh : Continuous dh) (ca : Continuous A)
    (one : ∀ x ∈ Icc 0 T, dy x+h x ≤ C*y x)
    (two : ∀ x ∈ Icc 0 T, dh x+A x ≤ C*h x)
    (integral : ∀ t ∈ Icc 0 T, (∫ x in (0:ℝ)..t, y x) ≤ L) :
    let K₁ := (1+C*T)*L
    let K₂ := (2+C*T)*K₁
    LayerBound T K₁ 1 y h ∧ LayerBound T K₂ 2 h A := by
  let K₁ := (1+C*T)*L
  have ch := continuous_iff_continuousAt.mpr (fun x => (hh x).continuousAt)
  have first : LayerBound T K₁ 1 y h := by
    have h := layer_step 0 y dy h (fun _ => 0) T C L 0 hC hL y0 h0 hy cdy ch
      continuous_const (by simpa using one) (by simpa using integral) (by simp)
    simpa [LayerBound,K₁] using h
  refine ⟨first,?_⟩
  have second := layer_step 1 h dh A (fun _ => 0) T C K₁ 0 hC (by dsimp [K₁]; positivity)
    h0 a0 hh cdh ca continuous_const (by simpa using two)
    (fun t ht => (first t ht).2) (by simp)
  simpa [LayerBound,K₁] using second

/-- Transfer the square-integrable derivative bound from A y to η via
η² ≤ C((A y)² + y₁²); weights on the right come from first_layers. -/
theorem transfer_integral (e a h : ℝ → ℝ) {t T C K₁ K₂ : ℝ} (ht : 0 ≤ t)
    (htT : t ≤ T) (hC : 0 ≤ C) (ce : Continuous e) (ca : Continuous a)
    (ch : Continuous h) (hn : ∀ x ∈ Icc 0 t, 0 ≤ h x)
    (ode : ∀ x ∈ Icc 0 t, e x ≤ C*(a x+h x))
    (lhs : (∫ x in (0:ℝ)..t,x*h x) ≤ K₁) (rhs : (∫ x in (0:ℝ)..t,x^2*a x) ≤ K₂) :
    (∫ x in (0:ℝ)..t,x^2*e x) ≤ C*(K₂+T*K₁) := by
  have i₁ : Continuous (fun x : ℝ => x^2*e x) := by fun_prop
  have i₂ : Continuous (fun x : ℝ => x^2*a x) := by fun_prop
  have i₃ : Continuous (fun x : ℝ => x*h x) := by fun_prop
  have i₄ : Continuous (fun x : ℝ => C*(x^2*a x+T*(x*h x))) := by fun_prop
  have ineq := intervalIntegral.integral_mono_on (μ := volume) ht (i₁.intervalIntegrable 0 t)
    (i₄.intervalIntegrable 0 t) (fun x hx => by
      have h := mul_le_mul_of_nonneg_left (ode x hx) (sq_nonneg x)
      nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hC hx.1) (hn x hx))
        (sub_nonneg.mpr (hx.2.trans htT))])
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (i₂.intervalIntegrable 0 t)
    (((continuous_const (y := T)).mul i₃).intervalIntegrable 0 t),
    intervalIntegral.integral_const_mul] at ineq
  exact ineq.trans (mul_le_mul_of_nonneg_left (add_le_add rhs
    (mul_le_mul_of_nonneg_left lhs (ht.trans htT))) hC)

/-- The forcing in the third weighted test has an integrable t^(-1/2)
majorant. Its value at the initial endpoint does not enter the estimate. -/
theorem dual_forcing_integral (F : ℝ → ℝ) {t C : ℝ} (ht : 0 ≤ t) (cF : Continuous F)
    (bound : ∀ x ∈ Ioc 0 t, x^3*F x ≤ C*(x^(-(1/2:ℝ))+1)) :
    (∫ x in (0:ℝ)..t,x^3*F x) ≤ C*((∫ x in (0:ℝ)..t,x^(-(1/2:ℝ)))+t) := by
  have ir := intervalIntegral.intervalIntegrable_rpow' (a := (0:ℝ)) (b := t)
    (by norm_num : (-1:ℝ) < -(1/2:ℝ))
  have ig := ir.add (intervalIntegral.intervalIntegrable_const (c := (1:ℝ)))
  have cf : Continuous (fun x : ℝ => x^3*F x) := by fun_prop
  have h := intervalIntegral.integral_mono_on_of_le_Ioo ht (cf.intervalIntegrable 0 t)
    (ig.const_mul C) (fun x hx => bound x ⟨hx.1,hx.2.le⟩)
  change (∫ x in (0:ℝ)..t,x^3*F x) ≤ ∫ x in (0:ℝ)..t,C*(x^(-(1/2:ℝ))+1) at h
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add ir
    (intervalIntegral.intervalIntegrable_const (c := (1:ℝ)))] at h
  simpa using h

/-- From the first two layers to the weighted forcing majorant, in
squared-energy variables y=‖w'‖² and h=‖w'‖₁². -/
theorem weighted_dual_majorant {t y h G C K : ℝ} (ht : 0 < t)
    (hy : 0 ≤ y) (hh : 0 ≤ h) (hg : 0 ≤ G) (hC : 0 ≤ C) (hK : 1 ≤ K)
    (first : t*y ≤ K) (second : t^2*h ≤ K)
    (dual : G ≤ C*(Real.sqrt y*(Real.sqrt h)^3+y*h)) :
    t^3*G ≤ C*K^4*(t^(-(1/2:ℝ))+1) := by
  let s := Real.sqrt t
  have hs : 0 < s := Real.sqrt_pos.mpr ht
  have ss : s^2=t := Real.sq_sqrt ht.le
  have kk : K ≤ K^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hK) (zero_le_one.trans hK)]
  have ybd : s*Real.sqrt y ≤ K := by
    apply (sq_le_sq₀ (by positivity) (zero_le_one.trans hK)).mp
    rw [mul_pow,ss,Real.sq_sqrt hy]
    exact first.trans kk
  have hbd : s^2*Real.sqrt h ≤ K := by
    apply (sq_le_sq₀ (by positivity) (zero_le_one.trans hK)).mp
    rw [mul_pow,ss,Real.sq_sqrt hh]
    exact second.trans kk
  have force := dual_forcing_weight (F := Real.sqrt G) hs (Real.sqrt_nonneg y)
    (Real.sqrt_nonneg h) hC (zero_le_one.trans hK) ybd hbd
    (by simpa only [Real.sq_sqrt hg,Real.sq_sqrt hy,Real.sq_sqrt hh] using dual)
  rw [Real.sq_sqrt hg,show s^6=(s^2)^3 by ring,ss] at force
  simpa [s,Real.rpow_neg ht.le,Real.sqrt_eq_rpow] using force

/-- The strong forcing in the final layer. Multiplying the L² convection
estimate by t⁴ produces exactly the three weights furnished by earlier tests. -/
theorem weighted_strong_majorant {t y h a F C K : ℝ} (ht : 0 ≤ t)
    (hy : 0 ≤ y) (hh : 0 ≤ h) (ha : 0 ≤ a) (hC : 0 ≤ C) (hK : 1 ≤ K)
    (one : t*y ≤ K) (two : t^2*h ≤ K) (three : t^3*a ≤ K)
    (strong : F ≤ C*Real.sqrt y*h*Real.sqrt a) : t^4*F ≤ C*K^3 := by
  have k0 := zero_le_one.trans hK
  have kk : K ≤ K^2 := by nlinarith [mul_nonneg k0 (sub_nonneg.mpr hK)]
  have p₁ : Real.sqrt t*Real.sqrt y ≤ K := by
    apply (sq_le_sq₀ (by positivity) k0).mp
    rw [mul_pow,Real.sq_sqrt ht,Real.sq_sqrt hy]
    exact one.trans kk
  have p₂ : t*Real.sqrt t*Real.sqrt a ≤ K := by
    apply (sq_le_sq₀ (by positivity) k0).mp
    rw [mul_pow,mul_pow,Real.sq_sqrt ht,Real.sq_sqrt ha]
    nlinarith only [three,kk]
  have product := mul_le_mul (mul_le_mul p₁ two (by positivity) k0)
    p₂ (by positivity) (mul_nonneg k0 k0)
  have factor : (Real.sqrt t*Real.sqrt y*(t^2*h))*(t*Real.sqrt t*Real.sqrt a) =
    t^4*(Real.sqrt y*h*Real.sqrt a) := by
    linear_combination (t^3*Real.sqrt y*h*Real.sqrt a)*Real.sq_sqrt ht
  rw [factor] at product
  nlinarith [mul_le_mul_of_nonneg_left product hC,
    mul_le_mul_of_nonneg_left strong (by positivity : 0 ≤ t^4)]

/-- The second differentiated ODE is tested at powers three and four.
The time-weighted η integral on the right of the first test is supplied
by transfer_integral; the second test consumes the resulting H¹ integral. -/
theorem second_layers (η H A dη dH G F : ℝ → ℝ) {T C L R S : ℝ}
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (η0 : ∀ x ∈ Icc 0 T, 0 ≤ η x) (h0 : ∀ x ∈ Icc 0 T, 0 ≤ H x)
    (a0 : ∀ x ∈ Icc 0 T, 0 ≤ A x) (hη : ∀ x, HasDerivAt η (dη x) x)
    (hh : ∀ x, HasDerivAt H (dH x) x) (cdη : Continuous dη) (cdH : Continuous dH)
    (ca : Continuous A) (cg : Continuous G) (cf : Continuous F)
    (third : ∀ x ∈ Icc 0 T, dη x+H x ≤ C*η x+G x)
    (fourth : ∀ x ∈ Icc 0 T, dH x+A x ≤ C*H x+F x)
    (previous : ∀ t ∈ Icc 0 T, (∫ x in (0:ℝ)..t,x^2*η x) ≤ L)
    (dual : ∀ t ∈ Icc 0 T, (∫ x in (0:ℝ)..t,x^3*G x) ≤ R)
    (force : ∀ t ∈ Icc 0 T, (∫ x in (0:ℝ)..t,x^4*F x) ≤ S) :
    let K₃ := (3+C*T)*L+R
    LayerBound T K₃ 3 η H ∧ LayerBound T ((4+C*T)*K₃+S) 4 H A := by
  let K₃ := (3+C*T)*L+R
  have ch := continuous_iff_continuousAt.mpr (fun x => (hh x).continuousAt)
  have three : LayerBound T K₃ 3 η H := by
    simpa [LayerBound,K₃] using layer_step 2 η dη H G T C L R hC hL η0 h0 hη cdη ch
      cg third previous dual
  refine ⟨three,?_⟩
  simpa [LayerBound,K₃] using layer_step 3 H dH A F T C K₃ S hC (by dsimp [K₃]; positivity)
    h0 a0 hh cdH ca cf fourth (fun t ht => (three t ht).2) force

/-- A differentiable energy with a continuous derivative at fixed h. -/
structure EnergyCurve where
  val : ℝ → ℝ
  slope : ℝ → ℝ
  derivative : ∀ x, HasDerivAt val (slope x) x
  continuousSlope : Continuous slope
  nonneg : ∀ x, 0 ≤ val x

theorem EnergyCurve.continuous (e : EnergyCurve) : Continuous e.val :=
  continuous_iff_continuousAt.mpr (fun x => (e.derivative x).continuousAt)

/-- Uniform weighted smoothing from the four differential tests of the
appendix. K is chosen *before* any energy functions (hence before h).
y,H,Z,J are squared norms of w', ∇w', w'', ∇w''; A and Aη are the
corresponding squared Stokes loads. Fixed factors of ν can be included
in these energies. Only the unweighted integral of y enters at startup.
The output also controls the integrals of the two weighted gradient energies. -/
theorem four_layer_smoothing_with_integrals (T C L : ℝ) (hT : 0 ≤ T) (hC : 0 ≤ C) (hL : 0 ≤ L) :
    ∃ K ≥ 1, ∀ (y H Z J : EnergyCurve) (A Aη G F : ℝ → ℝ),
      Continuous A → Continuous Aη → Continuous G → Continuous F →
      (∀ t ∈ Icc 0 T, 0 ≤ A t ∧ 0 ≤ Aη t ∧ 0 ≤ G t) →
      (∀ t ∈ Icc 0 T, (∫ x in (0:ℝ)..t,y.val x) ≤ L) →
      (∀ t ∈ Icc 0 T, y.slope t+H.val t ≤ C*y.val t) →
      (∀ t ∈ Icc 0 T, H.slope t+A t ≤ C*H.val t) →
      (∀ t ∈ Icc 0 T, Z.slope t+J.val t ≤ C*Z.val t+G t) →
      (∀ t ∈ Icc 0 T, J.slope t+Aη t ≤ C*J.val t+F t) →
      (∀ t ∈ Icc 0 T, Z.val t ≤ C*(A t+H.val t) ∧ A t ≤ C*(Z.val t+H.val t)) →
      (∀ t ∈ Icc 0 T, G t ≤ C*(Real.sqrt (y.val t)*(Real.sqrt (H.val t))^3+y.val t*H.val t)) →
      (∀ t ∈ Icc 0 T, F t ≤ C*Real.sqrt (y.val t)*H.val t*Real.sqrt (A t)) →
      ∀ t ∈ Icc 0 T, t*y.val t ≤ K ∧ t^2*H.val t ≤ K ∧ t^3*Z.val t ≤ K ∧ t^4*J.val t ≤ K ∧
        (∫ x in (0:ℝ)..t,x*H.val x) ≤ K ∧ (∫ x in (0:ℝ)..t,x^3*J.val x) ≤ K := by
  let K₁ := (1+C*T)*L
  let K₂ := (2+C*T)*K₁
  let M := max 1 (max K₁ K₂)
  let I := ∫ x in (0:ℝ)..T,x^(-(1/2:ℝ))
  let R := C*M^4*(I+T)
  let L₃ := C*(K₂+T*K₁)
  let K₃ := (3+C*T)*L₃+R
  let P := max M (C*(K₃+T*K₂))
  let K₄ := (4+C*T)*K₃+C*P^3*T
  have k₁ : 0 ≤ K₁ := by dsimp [K₁]; positivity
  have k₂ : 0 ≤ K₂ := by dsimp [K₂]; positivity
  have i₀ : 0 ≤ I := intervalIntegral.integral_nonneg hT (fun x hx => Real.rpow_nonneg hx.1 _)
  have l₃ : 0 ≤ L₃ := by dsimp [L₃]; positivity
  have r₀ : 0 ≤ R := by dsimp [R]; positivity
  have k₃ : 0 ≤ K₃ := by dsimp [K₃]; positivity
  have m₁ : 1 ≤ M := le_max_left _ _
  have km₁ : K₁ ≤ M := (le_max_left K₁ K₂).trans (le_max_right _ _)
  have km₂ : K₂ ≤ M := (le_max_right K₁ K₂).trans (le_max_right _ _)
  let K := max M (max K₃ K₄)
  have mK : M ≤ K := le_max_left _ _
  refine ⟨K,m₁.trans mK,?_⟩
  intro y H Z J A Aη G F ca caη cg cf pos base d₁ d₂ d₃ d₄ bridge dual strong
  obtain ⟨one,two⟩ := first_layers y.val H.val A y.slope H.slope hT hC hL
    (fun t _ => y.nonneg t) (fun t _ => H.nonneg t) (fun t ht => (pos t ht).1)
    y.derivative H.derivative y.continuousSlope H.continuousSlope ca d₁ d₂ base
  have prev (t) (ht : t ∈ Icc 0 T) : (∫ x in (0:ℝ)..t,x^2*Z.val x) ≤ L₃ :=
    transfer_integral Z.val A H.val ht.1 ht.2 hC Z.continuous ca H.continuous
      (fun x _ => H.nonneg x) (fun x hx => (bridge x ⟨hx.1,hx.2.trans ht.2⟩).1)
      (by simpa using (one t ht).2) (two t ht).2
  have g_budget (t) (ht : t ∈ Icc 0 T) : (∫ x in (0:ℝ)..t,x^3*G x) ≤ R := by
    have h := dual_forcing_integral G ht.1 cg (C := C*M^4) (fun x hx => by
      have hxt : x ∈ Icc 0 T := ⟨hx.1.le,hx.2.trans ht.2⟩
      apply weighted_dual_majorant hx.1 (y.nonneg x) (H.nonneg x) (pos x hxt).2.2 hC m₁
      · simpa using ((one x hxt).1.trans km₁)
      · exact (two x hxt).1.trans km₂
      · exact dual x hxt)
    have ii := intervalIntegral.intervalIntegrable_rpow' (a := (0:ℝ)) (b := T)
      (by norm_num : (-1:ℝ) < -(1/2:ℝ))
    have posI : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) T)] (fun x : ℝ => x^(-(1/2:ℝ))) := by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
      exact Real.rpow_nonneg hx.1.le _
    have mono := intervalIntegral.integral_mono_interval (c := (0:ℝ)) le_rfl ht.1 ht.2 posI ii
    exact h.trans (mul_le_mul_of_nonneg_left (add_le_add mono ht.2) (by positivity))
  have three : LayerBound T K₃ 3 Z.val J.val := by
    simpa [LayerBound,K₃] using layer_step 2 Z.val Z.slope J.val G T C L₃ R hC l₃
      (fun x _ => Z.nonneg x) (fun x _ => J.nonneg x) Z.derivative Z.continuousSlope
      J.continuous cg d₃ prev g_budget
  have f_budget (t) (ht : t ∈ Icc 0 T) : (∫ x in (0:ℝ)..t,x^4*F x) ≤ C*P^3*T := by
    have h := intervalIntegral.integral_mono_on (μ := volume) ht.1
      ((show Continuous (fun x : ℝ => x^4*F x) by fun_prop).intervalIntegrable 0 t)
      (intervalIntegral.intervalIntegrable_const (c := C*P^3)) (fun x hx => by
        have hxt : x ∈ Icc 0 T := ⟨hx.1,hx.2.trans ht.2⟩
        have mp : M ≤ P := le_max_left _ _
        apply weighted_strong_majorant hx.1 (y.nonneg x) (H.nonneg x) (pos x hxt).1 hC (m₁.trans mp)
        · simpa using ((one x hxt).1.trans (km₁.trans mp))
        · exact (two x hxt).1.trans (km₂.trans mp)
        · apply le_trans _ (le_max_right M _)
          have tH := mul_le_mul (two x hxt).1 hxt.2 hx.1 k₂
          have Zbd := (three x hxt).1
          have av := mul_le_mul_of_nonneg_left (bridge x hxt).2 (pow_nonneg hx.1 3)
          nlinarith [mul_le_mul_of_nonneg_left tH hC,mul_le_mul_of_nonneg_left Zbd hC]
        · exact strong x hxt)
    simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at h
    have p₀ : 0 ≤ P := (zero_le_one.trans m₁).trans (le_max_left _ _)
    nlinarith [mul_le_mul_of_nonneg_left ht.2 (by positivity : 0 ≤ C*P^3)]
  have four : LayerBound T K₄ 4 J.val Aη := by
    simpa [LayerBound,K₄] using layer_step 3 J.val J.slope Aη F T C K₃ (C*P^3*T) hC k₃
      (fun x _ => J.nonneg x) (fun x hx => (pos x hx).2.1) J.derivative J.continuousSlope
      caη cf d₄ (fun x hx => (three x hx).2) f_budget
  intro t ht
  exact ⟨by simpa using ((one t ht).1.trans (km₁.trans mK)),
    (two t ht).1.trans (km₂.trans mK),
    (three t ht).1.trans ((le_max_left K₃ K₄).trans (le_max_right M _)),
    (four t ht).1.trans ((le_max_right K₃ K₄).trans (le_max_right M _)),
    (by simpa using (one t ht).2.trans (km₁.trans mK)),
    (three t ht).2.trans ((le_max_left K₃ K₄).trans (le_max_right M _))⟩

/-- Pointwise consequences of the weighted smoothing estimate. -/
theorem four_layer_smoothing (T C L : ℝ) (hT : 0 ≤ T) (hC : 0 ≤ C) (hL : 0 ≤ L) :
    ∃ K ≥ 1, ∀ (y H Z J : EnergyCurve) (A Aη G F : ℝ → ℝ),
      Continuous A → Continuous Aη → Continuous G → Continuous F →
      (∀ t ∈ Icc 0 T, 0 ≤ A t ∧ 0 ≤ Aη t ∧ 0 ≤ G t) →
      (∀ t ∈ Icc 0 T, (∫ x in (0:ℝ)..t,y.val x) ≤ L) →
      (∀ t ∈ Icc 0 T, y.slope t+H.val t ≤ C*y.val t) →
      (∀ t ∈ Icc 0 T, H.slope t+A t ≤ C*H.val t) →
      (∀ t ∈ Icc 0 T, Z.slope t+J.val t ≤ C*Z.val t+G t) →
      (∀ t ∈ Icc 0 T, J.slope t+Aη t ≤ C*J.val t+F t) →
      (∀ t ∈ Icc 0 T, Z.val t ≤ C*(A t+H.val t) ∧ A t ≤ C*(Z.val t+H.val t)) →
      (∀ t ∈ Icc 0 T, G t ≤ C*(Real.sqrt (y.val t)*(Real.sqrt (H.val t))^3+y.val t*H.val t)) →
      (∀ t ∈ Icc 0 T, F t ≤ C*Real.sqrt (y.val t)*H.val t*Real.sqrt (A t)) →
      ∀ t ∈ Icc 0 T, t*y.val t ≤ K ∧ t^2*H.val t ≤ K ∧ t^3*Z.val t ≤ K ∧ t^4*J.val t ≤ K := by
  obtain ⟨K,hK,bounds⟩ := four_layer_smoothing_with_integrals T C L hT hC hL
  refine ⟨K,hK,?_⟩
  intro y H Z J A Aη G F ca caη cg cf pos base d₁ d₂ d₃ d₄ bridge dual strong t ht
  obtain ⟨y₁,y₂,y₃,y₄,_,_⟩ := bounds y H Z J A Aη G F ca caη cg cf pos base d₁ d₂ d₃ d₄ bridge dual strong t ht
  exact ⟨y₁,y₂,y₃,y₄⟩

end CNSAV
