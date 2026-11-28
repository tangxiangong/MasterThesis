import CNSAV.Evolution
import Mathlib.Tactic.Positivity

namespace CNSAV
open Set MeasureTheory intervalIntegral

/-- From d‖w‖²/dt = -2νg obtain the uniform kinetic bound and the
unweighted integral of g. No derivative bound at zero is used. -/
theorem kinetic_budget (e g : ℝ → ℝ) (ν t : ℝ) (ht : 0 ≤ t) (hν : 0 < ν)
    (ode : ∀ s, HasDerivAt e (-2*ν*g s) s) (cg : Continuous g)
    (hg : ∀ s ∈ Icc 0 t, 0 ≤ g s) (he : 0 ≤ e t) :
    e t ≤ e 0 ∧ (∫ s in (0:ℝ)..t, g s) ≤ e 0/(2*ν) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => ode x)
    (((continuous_const (y := -2*ν)).mul cg).intervalIntegrable 0 t)
  rw [intervalIntegral.integral_const_mul] at h
  have hi := intervalIntegral.integral_nonneg (μ := volume) ht hg
  constructor
  · nlinarith [mul_nonneg hν.le hi]
  · apply (le_div_iff₀ (by positivity)).mpr
    linarith

/-- The nonlinear term in the tested H¹ energy. Two ordinary Young
inequalities absorb an a^(3/2) load with a mesh-independent constant.
a=‖Aw‖, b=‖B(w,w)‖ and b² ≤ P a by discrete interpolation. -/
theorem absorb_three_halves {a b P ν : ℝ} (νpos : 0 < ν) (load : b^2 ≤ P*a) :
    2*b*a ≤ ν*a^2+4*P^2/ν^3 := by
  have y (u v δ : ℝ) (hδ : 0 < δ) : 2*u*v ≤ δ*v^2+u^2/δ := by
    rw [← sub_le_iff_le_add',le_div_iff₀ hδ]
    nlinarith [sq_nonneg (u-δ*v)]
  have y₁ := y b a (ν/2) (by positivity)
  have y₂ := y (P/ν) a (ν/2) (by positivity)
  have hl := div_le_div_of_nonneg_right load (by positivity : 0 ≤ ν/2)
  calc
    _ ≤ ν/2*a^2+(P*a)/(ν/2) := y₁.trans (add_le_add_left hl _)
    _ = ν/2*a^2+2*(P/ν)*a := by field_simp
    _ ≤ ν/2*a^2+(ν/2*a^2+(P/ν)^2/(ν/2)) := add_le_add_left y₂ _
    _ ≤ _ := by
      field_simp
      nlinarith [sq_nonneg P]

open scoped RealInnerProductSpace in
theorem ode_h1_inequality {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (y Aw Bww : V) {P ν : ℝ} (νpos : 0 < ν)
    (ode : y+ν • Aw+Bww=0) (conv : ‖Bww‖^2 ≤ P*‖Aw‖) :
    2*⟪y,Aw⟫+ν*‖Aw‖^2 ≤ 4*P^2/ν^3 := by
  have test := congrArg (fun z : V => ⟪z,Aw⟫) ode
  simp only [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,inner_zero_left] at test
  have cs := (abs_le.mp (abs_real_inner_le_norm Bww Aw)).1
  linarith [absorb_three_halves νpos conv]

open scoped RealInnerProductSpace in
/-- H¹ test for either differentiated equation. L is the linearized
convection. The forcing is zero for y and -2 B(y,y) for η. -/
theorem forced_linearized_h1 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (dv Av L F : V) (C energy : ℝ) (he : 0 ≤ energy)
    (ode : dv+Av+L=F) (linear : ‖L‖^2 ≤ C*Real.sqrt energy*‖Av‖) :
    2*⟪dv,Av⟫+‖Av‖^2 ≤ 32*C^2*energy+2*‖F‖^2 := by
  have h := congrArg (fun z : V => ⟪z,Av⟫) ode
  simp only [inner_add_left,real_inner_self_eq_norm_sq] at h
  have cs := (abs_le.mp (abs_real_inner_le_norm L Av)).1
  have cf := (abs_le.mp (abs_real_inner_le_norm F Av)).2
  have absorb := absorb_three_halves (by norm_num : (0:ℝ) < 1/2) linear
  have hsq : (C*Real.sqrt energy)^2=C^2*energy := by rw [mul_pow,Real.sq_sqrt he]
  rw [hsq] at absorb
  norm_num at absorb
  nlinarith [sq_nonneg (2*‖F‖-‖Av‖)]

/-- Compare the time derivative and the discrete Stokes load in both
directions. These inequalities supply the bridge in four_layer_smoothing. -/
theorem derivative_stokes_bridge {V : Type*} [NormedAddCommGroup V]
    (η Ay L : V) (C e : ℝ) (he : 0 ≤ e) (ode : η+Ay+L=0)
    (bound : ‖L‖^2 ≤ C*Real.sqrt e*‖Ay‖) :
    ‖η‖^2 ≤ (4+4*C^2)*(‖Ay‖^2+e) ∧ ‖Ay‖^2 ≤ (8+16*C^2)*(‖η‖^2+e) := by
  have eq : η = -(Ay+L) := by rw [eq_neg_iff_add_eq_zero,← add_assoc]; exact ode
  have eq' : Ay = -(η+L) := by rw [eq_neg_iff_add_eq_zero,← add_assoc,add_comm Ay η]; exact ode
  have t := norm_add_le Ay L
  have t' := norm_add_le η L
  have t₁ : ‖η‖ ≤ ‖Ay‖+‖L‖ := by simpa only [eq,norm_neg] using t
  have t₂ : ‖Ay‖ ≤ ‖η‖+‖L‖ := by simpa only [eq',norm_neg] using t'
  have csq : (C*Real.sqrt e)^2=C^2*e := by rw [mul_pow,Real.sq_sqrt he]
  have h1 : 2*‖L‖^2 ≤ ‖Ay‖^2+C^2*e := by
    nlinarith [sq_nonneg (C*Real.sqrt e-‖Ay‖)]
  have h2 : 2*‖L‖^2 ≤ ‖Ay‖^2/2+2*C^2*e := by
    nlinarith [sq_nonneg (2*(C*Real.sqrt e)-‖Ay‖)]
  constructor
  · nlinarith [pow_le_pow_left₀ (norm_nonneg _) t₁ 2,sq_nonneg (‖Ay‖-‖L‖),
      mul_nonneg (sq_nonneg C) (sq_nonneg ‖Ay‖),mul_nonneg (sq_nonneg C) he]
  · nlinarith [pow_le_pow_left₀ (norm_nonneg _) t₂ 2,sq_nonneg (‖η‖-‖L‖),
      mul_nonneg (sq_nonneg C) (sq_nonneg ‖η‖),mul_nonneg (sq_nonneg C) he]

/-- Absorb both contributions of the skew form b(v,w,v), including
the divergence term. v and v₁ denote the unweighted L² and H¹ norms.
K includes the already bounded H¹ norm of w and the embedding constants. -/
theorem linear_energy_absorption {v v₁ K b : ℝ} (hv : 0 ≤ v) (h₁ : 0 ≤ v₁)
    (raw : |b| ≤ K*v*v₁ + K*Real.sqrt v*(Real.sqrt v₁)^3) :
    |b| ≤ v₁^2/4 + (2*K^2+128*K^4)*v^2 := by
  have hsq : (K*Real.sqrt v*Real.sqrt v₁)^2=(K^2*v)*v₁ := by
    rw [mul_pow,mul_pow,Real.sq_sqrt hv,Real.sq_sqrt h₁]
  have high := absorb_three_halves (a := v₁) (b := K*Real.sqrt v*Real.sqrt v₁)
    (P := K^2*v) (by norm_num : (0:ℝ)<1/4) hsq.le
  have cube : (Real.sqrt v₁)^3=Real.sqrt v₁*v₁ := by
    rw [pow_succ,Real.sq_sqrt h₁]; ring
  rw [cube] at raw
  norm_num at high
  nlinarith [sq_nonneg (v₁-4*K*v)]

/-- Hölder bounds the dual convection by K(‖y‖₄‖y‖₁ + ‖y‖₄²).
Interpolation gives precisely the two powers needed at the third layer. -/
theorem dual_forcing_interpolation {v h v4 D K : ℝ} (hv : 0 ≤ v) (hh : 0 ≤ h)
    (h4 : 0 ≤ v4) (hD : 0 ≤ D)
    (interp : v4 ≤ K*Real.sqrt (v*h)) (holder : D ≤ K*(v4*h+v4^2)) :
    D^2 ≤ 2*(K^4+K^6)*(v*h^3+v^2*h^2) := by
  have sq := pow_le_pow_left₀ h4 interp 2
  rw [mul_pow,Real.sq_sqrt (mul_nonneg hv hh)] at sq
  have fourth := pow_le_pow_left₀ (sq_nonneg v4) sq 2
  have squared := pow_le_pow_left₀ hD holder 2
  have h₁ := mul_le_mul_of_nonneg_right sq (sq_nonneg h)
  have diff := mul_nonneg (sq_nonneg K) (sq_nonneg (v4*h-v4^2))
  nlinarith [mul_le_mul_of_nonneg_left h₁ (sq_nonneg K),
    mul_le_mul_of_nonneg_left fourth (sq_nonneg K),
    mul_nonneg (by positivity : 0 ≤ K^6) (mul_nonneg hv (pow_nonneg hh 3)),
    mul_nonneg (by positivity : 0 ≤ K^4) (mul_nonneg (sq_nonneg v) (sq_nonneg h))]

/-- First H¹ bound. f=C e g is integrable with a uniform budget by
kinetic_budget. An unweighted bound on Aw at time zero is unnecessary. -/
theorem h1_from_energy (g dg e diss : ℝ → ℝ) {t C K L : ℝ}
    (ht : 0 ≤ t) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (ce : Continuous e) (cg : Continuous g)
    (hd : ∀ s, HasDerivAt g (dg s) s)
    (g0 : 0 ≤ g 0) (hg : ∀ s ∈ Icc 0 t, 0 ≤ g s)
    (he : ∀ s ∈ Icc 0 t, e s ≤ K)
    (budget : (∫ s in (0:ℝ)..t, g s) ≤ L)
    (dpos : ∀ s ∈ Icc 0 t, 0 ≤ diss s)
    (tested : ∀ s ∈ Icc 0 t, dg s+diss s ≤ C*e s*(g s)^2) :
    g t ≤ g 0*Real.exp (C*K*L) := by
  let f := fun s => C*e s*g s
  have cf : Continuous f := by dsimp [f]; fun_prop
  have gr := integrating_factor g dg f ht hd cf (fun s hs => by
    dsimp [f]
    nlinarith [tested s hs,dpos s hs])
  have hf := intervalIntegral.integral_mono_on (μ := volume) ht (cf.intervalIntegrable 0 t)
    (((continuous_const (y := C*K)).mul cg).intervalIntegrable 0 t) (fun s hs => by
      change C*e s*g s ≤ C*K*g s
      nlinarith [mul_nonneg (mul_nonneg hC (hg s hs)) (sub_nonneg.mpr (he s hs))])
  rw [intervalIntegral.integral_const_mul] at hf
  exact gr.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (hf.trans (mul_le_mul_of_nonneg_left budget (mul_nonneg hC hK)))) g0)

/-- H¹ dissipation on every prefix. Returns ∫ν‖Aw‖² with the
uniform constants from kinetic_budget and h1_from_energy. -/
theorem stokes_budget (g dg e D : ℝ → ℝ) {t C K M L : ℝ} (ht : 0 ≤ t)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hd : ∀ s, HasDerivAt g (dg s) s) (cd : Continuous dg) (cD : Continuous D)
    (hg : ∀ s ∈ Icc 0 t, 0 ≤ g s ∧ g s ≤ M) (he : ∀ s ∈ Icc 0 t, e s ≤ K)
    (budget : (∫ s in (0:ℝ)..t, g s) ≤ L)
    (tested : ∀ s ∈ Icc 0 t, dg s+D s ≤ C*e s*(g s)^2) :
    (∫ s in (0:ℝ)..t, D s) ≤ g 0+C*K*M*L := by
  have cg := continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)
  have h := intervalIntegral.integral_mono_on (μ := volume) ht
    ((cd.add cD).intervalIntegrable 0 t) (((continuous_const (y := C*K*M)).mul cg).intervalIntegrable 0 t)
    (fun s hs => by
      have gpos := (hg s hs).1
      nlinarith [tested s hs, mul_nonneg (mul_nonneg hC (sq_nonneg (g s)))
        (sub_nonneg.mpr (he s hs)),mul_nonneg (mul_nonneg (mul_nonneg hC hK) gpos)
        (sub_nonneg.mpr (hg s hs).2)])
  rw [intervalIntegral.integral_add (cd.intervalIntegrable 0 t) (cD.intervalIntegrable 0 t),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (cd.intervalIntegrable 0 t),
    intervalIntegral.integral_const_mul] at h
  linarith [mul_le_mul_of_nonneg_left budget (by positivity : 0 ≤ C*K*M),
    (hg t (right_mem_Icc.mpr ht)).1]

/-- Apply the power-weight estimate on every prefix with the *same*
constant. The switch from ∫s^j E to separate bounds on t^(j+1)E
and ∫s^(j+1)D is used four times in the appendix. -/
theorem layer_step (j : ℕ) (E dE D G : ℝ → ℝ) (T C L R : ℝ)
    (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hE : ∀ x ∈ Icc 0 T, 0 ≤ E x) (hD : ∀ x ∈ Icc 0 T, 0 ≤ D x)
    (hd : ∀ x, HasDerivAt E (dE x) x) (cd : Continuous dE) (cD : Continuous D)
    (cG : Continuous G) (test : ∀ x ∈ Icc 0 T, dE x+D x ≤ C*E x+G x)
    (previous : ∀ t ∈ Icc 0 T, (∫ x in (0:ℝ)..t, x^j*E x) ≤ L)
    (forcing : ∀ t ∈ Icc 0 T, (∫ x in (0:ℝ)..t, x^(j+1)*G x) ≤ R) :
    ∀ t ∈ Icc 0 T,
      let K := ((j+1:ℕ)+C*T)*L+R
      t^(j+1)*E t ≤ K ∧ (∫ x in (0:ℝ)..t,x^(j+1)*D x) ≤ K := by
  intro t ht
  have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have h := power_weight j E dE D G ht.1 hC (fun x hx => hE x (sub hx)) hd cd cD cG
    (fun x hx => test x (sub hx))
  have ht0 := ht.1
  have a := previous t ht
  have b := forcing t ht
  have h₁ := mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ ((j+1:ℕ):ℝ)+C*t)
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 hC) hL
  have h₃ := intervalIntegral.integral_nonneg (μ := volume) ht.1
    (f := fun x : ℝ => x^(j+1)*D x) (fun x hx => mul_nonneg (pow_nonneg hx.1 _) (hD x (sub hx)))
  have h₄ := mul_nonneg (pow_nonneg ht.1 (j+1)) (hE t ht)
  dsimp only
  constructor <;> linarith

end CNSAV
