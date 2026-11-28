import CNSAV.Interpolation
import CNSAV.Consistency
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace CNSAV
open Set MeasureTheory intervalIntegral
variable {H D : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- B : H¹ × H¹ → V_h' is the dual convection operator. Its norm is
controlled by the spatial b111 estimate. Differentiate both arguments. -/
theorem convection_second (B : H →L[ℝ] H →L[ℝ] D) (w y η : ℝ → H) {t : ℝ}
    (hw : HasDerivAt w (y t) t) (hy : HasDerivAt y (η t) t) :
    HasDerivAt (fun x => B (w x) (y x)+B (y x) (w x))
      (B (w t) (η t)+B (y t) (y t)+B (y t) (y t)+B (η t) (w t)) t := by
  simpa [add_assoc] using (B.hasDerivAt_of_bilinear hw hy).add (B.hasDerivAt_of_bilinear hy hw)

theorem convection_curvature (B : H →L[ℝ] H →L[ℝ] D) (w y η : H)
    (K L inv : ℝ) (hL : 0 ≤ L)
    (b111 : ∀ u v, ‖B u v‖ ≤ L*‖u‖*‖v‖)
    (smooth₀ : ‖w‖ ≤ K) (smooth₁ : ‖y‖ ≤ K*inv) (smooth₂ : ‖η‖ ≤ K*inv^2) :
    ‖B w η+B y y+B y y+B η w‖ ≤ 4*L*K^2*inv^2 := by
  have pair (u v : H) {p q : ℝ} (hu : ‖u‖ ≤ p) (hv : ‖v‖ ≤ q) :
      ‖B u v‖ ≤ L*p*q := by
    apply (b111 _ _).trans
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hu hv (norm_nonneg _) ((norm_nonneg _).trans hu)) hL
  linarith [norm_add_le (B w η) (B y y),norm_add_le (B w η+B y y) (B y y),
    norm_add_le (B w η+B y y+B y y) (B η w),
    pair _ _ smooth₀ smooth₂,pair _ _ smooth₁ smooth₁,pair _ _ smooth₂ smooth₀]

/-- Apply the midpoint kernel to the actual quadratic trajectory, rather
than postulating an error budget for its time average. -/
theorem average_convection [CompleteSpace D] (B : H →L[ℝ] H →L[ℝ] D)
    (w y η : ℝ → H) {a b K L inv : ℝ} (hab : a < b) (hL : 0 ≤ L)
    (hw : ∀ t, HasDerivAt w (y t) t) (hy : ∀ t, HasDerivAt y (η t) t) (cη : Continuous η)
    (bounded : ∀ u v, ‖B u v‖ ≤ L*‖u‖*‖v‖)
    (smooth : ∀ t ∈ Icc a b, ‖w t‖ ≤ K ∧ ‖y t‖ ≤ K*inv ∧ ‖η t‖ ≤ K*inv^2) :
    let m := (a+b)/2
    ‖(1/(b-a)) • (∫ t in a..b, B (w t) (w t))-B (w m) (w m)‖ ≤
      6*L*K^2*((b-a)*inv)^2 := by
  have cw := continuous_iff_continuousAt.mpr (fun x => (hw x).continuousAt)
  have cy := continuous_iff_continuousAt.mpr (fun x => (hy x).continuousAt)
  have h := midpoint_average (fun t => B (w t) (w t)) _ _ hab
    (fun t => B.hasDerivAt_of_bilinear (hw t) (hw t))
    (fun t => convection_second B w y η (hw t) (hy t)) (by fun_prop)
    (fun t ht => convection_curvature B (w t) (y t) (η t) K L inv hL bounded
      (smooth t ht).1 (smooth t ht).2.1 (smooth t ht).2.2)
  dsimp only
  linarith

/-- Nonlinear part of the CN velocity residual. Only the exact,
extrapolated and midpoint velocities enter in the local consistency error. -/
theorem convection_consistency (B : H →L[ℝ] H →L[ℝ] D) (X m : H) {K L δ : ℝ}
    (hL : 0 ≤ L) (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (b111 : ∀ u v, ‖B u v‖ ≤ L*‖u‖*‖v‖) (hX : ‖X‖ ≤ K) (hm : ‖m‖ ≤ K)
    (extra : ‖X-m‖ ≤ δ) : ‖B X X-B m m‖ ≤ 2*L*K*δ := by
  have eq : B X X-B m m=B (X-m) X + B m (X-m) := by
    simp only [map_sub,ContinuousLinearMap.sub_apply]; abel
  rw [eq]
  have h₁ := mul_le_mul extra hX (norm_nonneg X) hδ
  have h₂ := mul_le_mul hm extra (norm_nonneg _) hK
  nlinarith [norm_add_le (B (X-m) X) (B m (X-m)),b111 (X-m) X,b111 m (X-m),
    mul_le_mul_of_nonneg_left h₁ hL,mul_le_mul_of_nonneg_left h₂ hL]

/-- The exact scalar midpoint prefactor differs from one by O(k²)
with a uniform constant on [0,T]. -/
theorem exponential_defect {a b T γ : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ T) (hγ : 0 ≤ γ) :
    |Real.cosh (γ*(b-a)/2)-1| ≤ Real.exp (γ*T)*γ^2*(b-a)^2 := by
  let s := fun t : ℝ => Real.exp (-γ*t)
  let m := (a+b)/2
  have ds (x) : HasDerivAt s ((-γ)*s x) x := by
    simpa [s,mul_comm] using (((hasDerivAt_id' x).const_mul (-γ)).exp)
  have d2 (x) : HasDerivAt (fun t => -γ*s t) (γ^2*s x) x := by
    convert (ds x).const_mul (-γ) using 1; ring
  have h := midpoint_endpoints s (fun t => -γ*s t) (fun t => γ^2*s t) hab
    (fun x _ => ds x) (fun x _ => d2 x) (M := γ^2) (fun x hx => by
      have hpos := Real.exp_pos (-γ*x)
      have hle : s x ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hγ (ha.trans hx.1)])
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg γ) hpos.le)]
      nlinarith [mul_nonneg (sq_nonneg γ) (sub_nonneg.mpr hle)])
  change |(1/2)*(s a+s b)-s m| ≤ γ^2*(b-a)^2 at h
  have unit : Real.exp (γ*m)*s m=1 := startup_scalar_factor γ m
  have id : Real.cosh (γ*(b-a)/2)-1 =
      Real.exp (γ*m)*((1/2)*(s a+s b)-s m) := by
    rw [mul_sub (Real.exp (γ*m)),unit,← scalar_factor γ a b]
    dsimp [s,m]
    ring
  have hm : m ≤ T := by dsimp [m]; linarith
  rw [id,abs_mul,abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (γ*T)*(γ^2*(b-a)^2) :=
      mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm hγ)) h
        (abs_nonneg _) (Real.exp_pos _).le
    _ = _ := by ring

/-- Assemble the four local velocity defects into the pointwise
consistency estimate, including the often significant cosh prefactor. -/
theorem velocity_defect {Aerr BX Bmid Bav : D} {c ν k inv K₁ K₂ K₃ K₄ : ℝ}
    (hν : 0 ≤ ν) (hK : 0 ≤ K₂) (hInv : 1 ≤ inv)
    (diffusion : ‖Aerr‖ ≤ K₁*(k*inv)^2)
    (factor : |c-1| ≤ K₂*k^2) (bounded : ‖BX‖ ≤ K₃)
    (extra : ‖BX-Bmid‖+‖Bmid-Bav‖ ≤ K₄*(k*inv)^2) :
    ‖ν • Aerr+(c-1) • BX+(BX-Bmid)+(Bmid-Bav)‖ ≤
      (ν*K₁+K₂*K₃+K₄)*(k*inv)^2 := by
  have hK₃ := (norm_nonneg BX).trans bounded
  have scale := mul_le_mul factor bounded (norm_nonneg BX) (by positivity)
  have enlarged : K₂*k^2*K₃ ≤ K₂*K₃*(k*inv)^2 := by
    nlinarith [mul_nonneg (by positivity : 0 ≤ K₂*K₃*k^2)
      (show 0 ≤ inv^2-1 by nlinarith [sq_nonneg (inv-1)])]
  have t₁ := norm_add_le (ν • Aerr) ((c-1) • BX)
  have t₂ := norm_add_le (ν • Aerr+(c-1) • BX) (BX-Bmid)
  have t₃ := norm_add_le (ν • Aerr+(c-1) • BX+(BX-Bmid)) (Bmid-Bav)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hν] at t₁
  nlinarith [mul_le_mul_of_nonneg_left diffusion hν]

/-- Exact velocity residual of the weak scheme. J embeds a velocity
in the discrete dual through the mass inner product. All time integrals
are Bochner integrals on the same interval as the numerical step. -/
theorem exact_velocity_residual [CompleteSpace H] [CompleteSpace D]
    (J A : H →L[ℝ] D) (B : H →L[ℝ] H →L[ℝ] D) (w : ℝ → H)
    (W X : H) (a b ν c : ℝ) (cw : Continuous w)
    (ode : ∀ x ∈ Icc (min a b) (max a b), HasDerivAt (fun t => J (w t))
      (-(ν • A (w x)+B (w x) (w x))) x) :
    let k := b-a
    (1/k) • J (w b-w a)+ν • A W+c • B X X =
      ν • A (W-(1/k) • (∫ t in a..b, w t))+
      (c-1) • B X X+(B X X-(1/k) • (∫ t in a..b,B (w t) (w t))) := by
  have h₁ : Continuous (fun x => ν • A (w x)) := by fun_prop
  have h₂ : Continuous (fun x => B (w x) (w x)) := by fun_prop
  have h := integrated_equation (fun t => J (w t)) (fun t => ν • A (w t)+B (w t) (w t))
    a b ode ((h₁.add h₂).intervalIntegrable a b)
  rw [intervalIntegral.integral_add (h₁.intervalIntegrable a b) (h₂.intervalIntegrable a b),
    intervalIntegral.integral_smul, A.intervalIntegral_comp_comm (cw.intervalIntegrable a b)] at h
  dsimp only
  rw [map_sub,h,map_sub,map_smul]
  simp only [smul_neg,smul_add,smul_sub,sub_smul,one_smul,smul_smul]
  rw [mul_comm ν]
  abel

/-- Pointwise CN velocity consistency on a two-step patch. Inputs are
the actual smooth trajectory and its three local smoothing bounds.
The constant is displayed so independence from the time step can be checked.
R bounds k/(2ℓ), P bounds patch length/k, and inv=1/σ(tₙ₋₂). -/
theorem cn_velocity_residual [CompleteSpace H] [CompleteSpace D]
    (A : H →L[ℝ] D) (B : H →L[ℝ] H →L[ℝ] D) (w y η : ℝ → H)
    {c a b T γ ν K L inv R P : ℝ} (hc : c < a) (hab : a < b) (ha : 0 ≤ a) (hT : b ≤ T)
    (hγ : 0 ≤ γ) (hν : 0 ≤ ν) (hK : 0 ≤ K) (hL : 0 ≤ L) (hi : 1 ≤ inv)
    (ratio : (b-a)/(2*(a-c)) ≤ R) (patch : b-c ≤ P*(b-a))
    (stokes : ∀ v, ‖A v‖ ≤ ‖v‖) (b111 : ∀ u v, ‖B u v‖ ≤ L*‖u‖*‖v‖)
    (hw : ∀ t, HasDerivAt w (y t) t) (hy : ∀ t, HasDerivAt y (η t) t) (cη : Continuous η)
    (smooth : ∀ t ∈ Icc c b, ‖w t‖ ≤ K ∧ ‖y t‖ ≤ K*inv ∧ ‖η t‖ ≤ K*inv^2) :
    let k := b-a
    let r := k/(2*(a-c))
    let X := (1+r) • w a-r • w c
    let W := (1/2:ℝ) • (w a+w b)
    let av := (1/k) • (∫ t in a..b, w t)
    let Favg := (1/k) • (∫ t in a..b, B (w t) (w t))
    let Kx := (1+2*R)*K
    ‖ν • A (W-av)+(Real.cosh (γ*k/2)-1) • B X X+(B X X-Favg)‖ ≤
      (ν*K/2 + Real.exp (γ*T)*γ^2*(L*Kx^2) +
        (2*L*Kx*((1+R)*K*P^2)+6*L*K^2))*(k*inv)^2 := by
  let k := b-a
  let m := (a+b)/2
  let r := k/(2*(a-c))
  let X := (1+r) • w a-r • w c
  let W := (1/2:ℝ) • (w a+w b)
  let Kx := (1+2*R)*K
  let Favg := (1/k) • (∫ t in a..b, B (w t) (w t))
  let av := (1/k) • (∫ t in a..b, w t)
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hab.le)
    (mul_nonneg (by norm_num) (sub_nonneg.mpr hc.le))
  have hR := hr.trans ratio
  have hKx : K ≤ Kx := by dsimp [Kx]; nlinarith [mul_nonneg hR hK]
  have Xbd : ‖X‖ ≤ Kx := by
    have tri := norm_sub_le ((1+r) • w a) (r • w c)
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ 1+r),abs_of_nonneg hr] at tri
    have h₁ := mul_le_mul_of_nonneg_left (smooth a ⟨hc.le,hab.le⟩).1
      (by positivity : 0 ≤ 1+r)
    have h₂ := mul_le_mul_of_nonneg_left (smooth c ⟨le_rfl,hc.le.trans hab.le⟩).1 hr
    dsimp only [X,Kx]
    nlinarith [mul_le_mul_of_nonneg_right ratio hK]
  have sub : Icc a b ⊆ Icc c b := Icc_subset_Icc_left hc.le
  have tm := banach_trapezoid w y η hw hy cη hab (fun t ht => (smooth t (sub ht)).2.2)
  rw [add_comm (w b) (w a)] at tm
  have diff : ‖A (W-av)‖ ≤ (K/2)*(k*inv)^2 := (stokes _).trans (by
    change ‖(1/2:ℝ) • (w a+w b)-(1/(b-a)) • (∫ t in a..b, w t)‖ ≤ _
    dsimp [k]; linarith)
  have extrap := extrapolation_bound w y η hc hab (fun t _ => hw t) (fun t _ => hy t)
    (fun t ht => (smooth t ht).2.2)
  change ‖X-w m‖ ≤ (1+r)*(K*inv^2)*(b-c)^2 at extrap
  have p2 := pow_le_pow_left₀ (sub_nonneg.mpr (hc.le.trans hab.le)) patch 2
  have dx : ‖X-w m‖ ≤ ((1+R)*K*P^2)*(k*inv)^2 := by
    dsimp only [k]
    nlinarith [mul_le_mul_of_nonneg_left p2 (by positivity : 0 ≤ (1+r)*(K*inv^2)),
      mul_nonneg (sub_nonneg.mpr ratio) (by positivity : 0 ≤ K*inv^2*(P*(b-a))^2)]
  have bm := convection_consistency B X (w m) hL (hK.trans hKx)
    (by positivity) b111 Xbd ((smooth m (by constructor <;> dsimp [m] <;> linarith)).1.trans hKx) dx
  have avg := average_convection B w y η hab hL hw hy cη b111 (fun t ht => smooth t (sub ht))
  change ‖Favg-B (w m) (w m)‖ ≤ 6*L*K^2*(k*inv)^2 at avg
  rw [norm_sub_rev] at avg
  have boundX : ‖B X X‖ ≤ L*Kx^2 := by
    have h := pow_le_pow_left₀ (norm_nonneg X) Xbd 2
    nlinarith [b111 X X,mul_le_mul_of_nonneg_left h hL]
  have combined := velocity_defect hν (by positivity) hi diff
    (exponential_defect ha hab.le hT hγ) boundX
    (show ‖B X X-B (w m) (w m)‖+‖B (w m) (w m)-Favg‖ ≤
      (2*L*Kx*((1+R)*K*P^2)+6*L*K^2)*(k*inv)^2 by linarith)
  change ‖ν • A (W-av)+(Real.cosh (γ*k/2)-1) • B X X+(B X X-Favg)‖ ≤ _
  convert combined using 1
  · congr 1; abel
  · ring

set_option maxHeartbeats 800000 in
/-- The scalar residual contains a trapezoidal defect and the skew
convection tested with W-X. Both are controlled without differentiating
the solution across zero. -/
theorem cn_scalar_residual (w y η : ℝ → H) (bform : H → H → H → ℝ)
    {c a b T γ K L inv R P : ℝ} (hc : c < a) (hab : a < b) (ha : 0 ≤ a)
    (hT : b ≤ T) (hg : 0 ≤ γ) (hK : 0 ≤ K) (hL : 0 ≤ L) (hi : 1 ≤ inv)
    (ratio : (b-a)/(2*(a-c)) ≤ R) (patch : b-c ≤ P*(b-a))
    (hw : ∀ x, HasDerivAt w (y x) x) (hy : ∀ x, HasDerivAt y (η x) x)
    (smooth : ∀ t ∈ Icc c b, ‖w t‖ ≤ K ∧ ‖η t‖ ≤ K*inv^2)
    (b111 : ∀ u v z, |bform u v z| ≤ L*‖u‖*‖v‖*‖z‖) :
    let k := b-a
    let m := (a+b)/2
    let r := k/(2*(a-c))
    let X := (1+r) • w a-r • w c
    let W := (1/2:ℝ) • (w a+w b)
    let s := fun t => Real.exp (-γ*t)
    |γ*((s a+s b)/2-(∫ x in a..b, s x)/k)-Real.exp (γ*m)*bform X X (W-X)| ≤
      (γ^3/2+Real.exp (γ*T)*L*((1+2*R)*K)^2*(K+(1+R)*K*P^2))*(k*inv)^2 := by
  let k := b-a
  let m := (a+b)/2
  let r := k/(2*(a-c))
  let X := (1+r) • w a-r • w c
  let W := (1/2:ℝ) • (w a+w b)
  let s := fun t : ℝ => Real.exp (-γ*t)
  have ds (x) : HasDerivAt s (-γ*s x) x := by
    simpa [s,mul_comm] using (((hasDerivAt_id' x).const_mul (-γ)).exp)
  have d2 (x) : HasDerivAt (fun t => -γ*s t) (γ^2*s x) x := by
    convert (ds x).const_mul (-γ) using 1; ring
  have sc := trapezoid_bound s (fun t => -γ*s t) (fun t => γ^2*s t) ds d2 (by dsimp [s]; fun_prop)
    hab (B := γ^2) (fun x hx => by
      have hs : s x ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hg (ha.trans hx.1)])
      rw [abs_of_nonneg (mul_nonneg (sq_nonneg γ) (Real.exp_pos _).le)]
      nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg γ)])
  rw [add_comm (s b) (s a)] at sc
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hab.le)
    (mul_nonneg (by norm_num) (sub_nonneg.mpr hc.le))
  have Xbd : ‖X‖ ≤ (1+2*R)*K := by
    have h := norm_sub_le ((1+r) • w a) (r • w c)
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ 1+r),abs_of_nonneg hr] at h
    change ‖(1+r) • w a-r • w c‖ ≤ _
    nlinarith [mul_le_mul_of_nonneg_left (smooth a ⟨hc.le,hab.le⟩).1
      (by positivity : 0 ≤ 1+r),mul_le_mul_of_nonneg_left (smooth c ⟨le_rfl,hc.le.trans hab.le⟩).1 hr,
      mul_le_mul_of_nonneg_right ratio hK]
  have ex := extrapolation_bound w y η hc hab (fun t _ => hw t) (fun t _ => hy t)
    (fun t ht => (smooth t ht).2)
  change ‖X-w m‖ ≤ (1+r)*(K*inv^2)*(b-c)^2 at ex
  rw [norm_sub_rev] at ex
  have mid := midpoint_endpoints w y η hab.le (fun t _ => hw t) (fun t _ => hy t)
    (fun t ht => (smooth t ⟨hc.le.trans ht.1,ht.2⟩).2)
  change ‖W-w m‖ ≤ K*inv^2*k^2 at mid
  have tri := dist_triangle W (w m) X
  simp only [dist_eq_norm] at tri
  have p2 := pow_le_pow_left₀ (sub_nonneg.mpr (hc.le.trans hab.le)) patch 2
  have dx : ‖W-X‖ ≤ (K+(1+R)*K*P^2)*(k*inv)^2 := by
    dsimp only [k] at mid ⊢
    nlinarith [mul_le_mul_of_nonneg_left p2 (by positivity : 0 ≤ (1+r)*(K*inv^2)),
      mul_nonneg (sub_nonneg.mpr ratio) (by positivity : 0 ≤ K*inv^2*(P*(b-a))^2)]
  have scaled := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg X) Xbd 2) hL
  have work : |bform X X (W-X)| ≤ (L*((1+2*R)*K)^2)*((K+(1+R)*K*P^2)*(k*inv)^2) := by
    have rhs := mul_le_mul scaled dx (norm_nonneg _) (mul_nonneg hL (sq_nonneg _))
    nlinarith [b111 X X (W-X)]
  have eβ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (show m ≤ T by dsimp [m]; linarith) hg)
  have ework := mul_le_mul eβ work (abs_nonneg _) (Real.exp_pos _).le
  change |γ*((s a+s b)/2-(∫ x in a..b, s x)/k)-Real.exp (γ*m)*bform X X (W-X)| ≤ _
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hg,abs_of_pos (Real.exp_pos _)]
  dsimp only [k] at ework ⊢
  nlinarith [mul_le_mul_of_nonneg_left sc hg,
    mul_nonneg (by positivity : 0 ≤ γ^3*(b-a)^2) (show 0 ≤ inv^2-1 by nlinarith [sq_nonneg (inv-1)])]

/-- The integral average of a uniformly bounded trajectory uses only
values on the interval, including when the left endpoint is zero. -/
theorem average_norm_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) {a b K : ℝ} (hab : a < b) (bound : ∀ t ∈ Icc a b, ‖f t‖ ≤ K) :
    ‖(1/(b-a)) • (∫ t in a..b,f t)‖ ≤ K := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (f := f) (a := a) (b := b)
    (C := K) (fun x hx => by
      rw [uIoc_of_le hab.le] at hx
      exact bound x ⟨hx.1.le,hx.2⟩)
  rw [abs_of_pos (sub_pos.mpr hab)] at h
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (one_div_pos.mpr (sub_pos.mpr hab)),
    one_div,← div_eq_inv_mul,div_le_iff₀ (sub_pos.mpr hab)]
  exact h

theorem startup_velocity_residual [CompleteSpace H] [CompleteSpace D]
    (A : H →L[ℝ] D) (B : H →L[ℝ] H →L[ℝ] D) (w : ℝ → H)
    {a b ν K L : ℝ} (hab : a < b) (hν : 0 ≤ ν) (hL : 0 ≤ L)
    (bounded : ∀ t ∈ Icc a b, ‖w t‖ ≤ K) (stiff : ∀ v, ‖A v‖ ≤ ‖v‖)
    (conv : ∀ u v, ‖B u v‖ ≤ L*‖u‖*‖v‖) :
    let avg := (1/(b-a)) • (∫ t in a..b,w t)
    let Favg := (1/(b-a)) • (∫ t in a..b,B (w t) (w t))
    ‖ν • A (w b-avg)+(B (w a) (w a)-Favg)‖ ≤ 2*ν*K+2*L*K^2 := by
  let avg := (1/(b-a)) • (∫ t in a..b,w t)
  let Favg := (1/(b-a)) • (∫ t in a..b,B (w t) (w t))
  have loads t (ht : t ∈ Icc a b) : ‖B (w t) (w t)‖ ≤ L*K^2 := by
    nlinarith [conv (w t) (w t),mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (bounded t ht) 2) hL]
  have ba := average_norm_bound w hab bounded
  have bf := average_norm_bound (fun t => B (w t) (w t)) hab loads
  have one : ‖A (w b-avg)‖ ≤ 2*K :=
    (stiff _).trans ((norm_sub_le _ _).trans (by linarith [bounded b (right_mem_Icc.mpr hab.le)]))
  have h := norm_add_le (ν • A (w b-avg)) (B (w a) (w a)-Favg)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hν] at h
  change ‖ν • A (w b-avg)+(B (w a) (w a)-Favg)‖ ≤ _
  linarith [norm_sub_le (B (w a) (w a)) Favg, loads a (left_mem_Icc.mpr hab.le),
    mul_le_mul_of_nonneg_left one hν]

omit [NormedSpace ℝ H] in
theorem startup_scalar_residual (w : ℝ → H) (bform : H → H → H → ℝ)
    {a b T γ K L : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T)
    (hγ : 0 ≤ γ) (hL : 0 ≤ L) (hw : ∀ t ∈ Icc a b, ‖w t‖ ≤ K)
    (conv : ∀ u v z, |bform u v z| ≤ L*‖u‖*‖v‖*‖z‖) :
    let s := fun x : ℝ => Real.exp (-γ*x)
    |γ*(s b-(∫ x in a..b,s x)/(b-a))-Real.exp (γ*b)*bform (w a) (w a) (w b)| ≤
      2*γ+Real.exp (γ*T)*L*K^3 := by
  let s := fun x : ℝ => Real.exp (-γ*x)
  have hs (x) (hx : x ∈ Icc a b) : ‖s x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hγ (ha.trans hx.1)])
  have hav := average_norm_bound s hab hs
  simp only [smul_eq_mul,one_div,← div_eq_inv_mul,Real.norm_eq_abs] at hav
  have sb := hs b (right_mem_Icc.mpr hab.le)
  rw [Real.norm_eq_abs] at sb
  have work : |bform (w a) (w a) (w b)| ≤ L*K^3 := by
    have wa := hw a (left_mem_Icc.mpr hab.le)
    have wb := hw b (right_mem_Icc.mpr hab.le)
    have applied := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) wa 2) wb (norm_nonneg _) (sq_nonneg K)
    nlinarith [conv (w a) (w a) (w b),mul_le_mul_of_nonneg_left applied hL]
  have eβ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hb hγ)
  have rhs := mul_le_mul eβ work (abs_nonneg _) (Real.exp_pos _).le
  have left : |s b-(∫ x in a..b,s x)/(b-a)| ≤ 2 := by linarith [abs_sub (s b) ((∫ x in a..b,s x)/(b-a))]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hγ,abs_of_pos (Real.exp_pos _)]
  linarith [mul_le_mul_of_nonneg_left left hγ]

end CNSAV
