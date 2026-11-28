import CNSAV.WeakForm
import CNSAV.Spatial

namespace CNSAV
open scoped RealInnerProductSpace

/-- The skew form inherits the H¹×H¹×H¹ estimate by Hölder and H¹→L⁴
on all three test fields. c is the integrated advective form. -/
theorem b111_from_holder {V : Type*} (c : V → V → V → ℝ) (h1 l4 : V → ℝ) {K : ℝ}
    (hk : 0 ≤ K) (hn : ∀ v, 0 ≤ h1 v) (h4 : ∀ v, 0 ≤ l4 v)
    (embedding : ∀ v, l4 v ≤ K*h1 v)
    (holder : ∀ u v z, |c u v z| ≤ l4 u*h1 v*l4 z)
    (u v z : V) : |(c u v z-c u z v)/2| ≤ K^2*h1 u*h1 v*h1 z := by
  have first a b : |c u a b| ≤ K^2*h1 u*h1 a*h1 b := by
    have h := mul_le_mul (embedding u) (embedding b) (h4 b) (mul_nonneg hk (hn u))
    nlinarith [holder u a b,mul_le_mul_of_nonneg_right h (hn a)]
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  nlinarith [abs_sub (c u v z) (c u z v),first v z,first z v]

/-- Integration by parts keeps the weak divergence correction when only
d is measured in L². The four bounds below are the individual Hölder
pairings in the split form and the divergence term for x. -/
theorem linear_convection_pairing {c₁ c₂ c₃ c₄ div d0 g4 inf v1 v4 K : ℝ}
    (hd : 0 ≤ d0) (hg : 0 ≤ g4) (hv : 0 ≤ v1) (hi : 0 ≤ inf) (hk : 0 ≤ K)
    (embed : v4 ≤ K*v1) (parts : c₃+c₄+div=0)
    (h₁ : |c₁| ≤ d0*g4*v4) (h₂ : |c₂| ≤ d0*v1*inf)
    (h₄ : |c₄| ≤ inf*v1*d0) (hdiv : |div| ≤ 2*g4*v4*d0) :
    |(c₁-c₂)/2+(c₃-c₄)/2| ≤ 2*(K+1)*(inf+g4)*d0*v1 := by
  have h : (c₁-c₂)/2+(c₃-c₄)/2=(c₁-c₂)/2-c₄-div/2 := by linarith
  rw [h]
  have t1 := abs_sub ((c₁-c₂)/2-c₄) (div/2)
  have t2 := abs_sub ((c₁-c₂)/2) c₄
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at t1 t2
  nlinarith [abs_sub c₁ c₂,mul_le_mul_of_nonneg_left embed (mul_nonneg hd hg),
    mul_nonneg (mul_nonneg (mul_nonneg hk hi) hd) hv,mul_nonneg (mul_nonneg hg hd) hv,
    mul_nonneg (mul_nonneg hi hd) hv]

/-- Derive the two inverse exponents from the same skew form. In the
weak case the Lʳ/Lᵠ Hölder term survives; for a solenoidal advector it
cancels by integration by parts. Here h1 is the energy norm and c the
unskewed integrated convection. -/
theorem quadratic_form_estimates {V : Type*} [NormedAddCommGroup V]
    (c : V → V → V → ℝ) (h1 l4 lr lq : V → ℝ) (d v : V) {h ε K : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (hε : 0 < ε) (hε' : ε ≤ 1/2) (hK : 0 ≤ K)
    (hd : 0 ≤ h1 d) (hv : 0 ≤ h1 v) (hq : 0 ≤ lq v)
    (inverse : h1 d ≤ (K/h)*‖d‖)
    (L4 : (l4 d)^2 ≤ K*‖d‖*h1 d)
    (Lr : lr d ≤ K*‖d‖^(1-ε)*(h1 d)^ε) (Lq : lq v ≤ K*h1 v)
    (holder₁ : |c d d v| ≤ lr d*h1 d*lq v)
    (holder₂ : |c d v d| ≤ (l4 d)^2*h1 v) :
    let b := (c d d v-c d v d)/2
    (c d d v= -c d v d → |b| ≤ K^2*h^(-(1:ℝ))*‖d‖^2*h1 v) ∧
    |b| ≤ (K^2*K^ε*K+K^2)*h^(-(1+ε))*‖d‖^2*h1 v := by
  have hi : 0 ≤ K/h := div_nonneg hK hh.le
  have d4 := L4.trans (mul_le_mul_of_nonneg_left inverse (mul_nonneg hK (norm_nonneg _)))
  have second : |c d v d| ≤ K^2/h*‖d‖^2*h1 v := by
    simp only [div_eq_mul_inv] at d4 ⊢
    nlinarith [mul_le_mul_of_nonneg_right d4 hv]
  have inter := interpolated_inverse (norm_nonneg d) hi hε hε' hd inverse
  have rbound : lr d ≤ K*K^ε*h^(-ε)*‖d‖ := by
    rw [Real.div_rpow hK hh.le] at inter
    rw [Real.rpow_neg hh.le]
    simp only [div_eq_mul_inv] at inter ⊢
    nlinarith [mul_le_mul_of_nonneg_left inter hK]
  have one : 1 ≤ h^(-ε) := by
    rw [Real.rpow_neg hh.le]
    exact one_le_inv₀ (Real.rpow_pos_of_pos hh _) |>.mpr (Real.rpow_le_one hh.le hh1 hε.le)
  have hrK := Real.rpow_nonneg hK ε
  have heK := Real.rpow_nonneg hh.le (-ε)
  have comb := mul_le_mul (mul_le_mul rbound inverse hd (by positivity)) Lq hq (by positivity)
  have hscale : h^(-(1+ε))=h⁻¹*h^(-ε) := by
    rw [neg_add,Real.rpow_add hh,Real.rpow_neg_one]
  dsimp only
  constructor
  · intro parts
    rw [parts,show (-c d v d-c d v d)/2= -(c d v d) by ring,abs_neg,Real.rpow_neg_one]
    simpa [div_eq_mul_inv] using second
  · rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),hscale]
    have grow := mul_le_mul_of_nonneg_left one
      (by positivity : 0 ≤ K^2*h⁻¹*‖d‖^2*h1 v)
    simp only [div_eq_mul_inv] at comb second
    nlinarith [abs_sub (c d d v) (c d v d), abs_nonneg (c d d v),abs_nonneg (c d v d)]

/-- If every L² test is bounded by C‖z‖, the discrete Riesz
representative itself has norm ≤ C. -/
theorem riesz_norm_from_tests {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (f : V) {C : ℝ} (hC : 0 ≤ C) (test : ∀ v, |⟪f,v⟫| ≤ C*‖v‖) : ‖f‖ ≤ C := by
  have h := test f
  rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _)] at h
  by_contra! bad
  nlinarith [mul_pos (sub_pos.mpr bad) (hC.trans_lt bad)]

/-- Poincaré and boundedness of the background H¹ energy reduce the
strong symmetric convection bound to the linearized estimate used in
the differentiated ODE. -/
theorem linearized_from_strong {w0 w1 v0 v1 Av K L G : ℝ}
    (hK : 1 ≤ K) (hL : 0 ≤ L) (hw : 0 ≤ w1) (hv : 0 ≤ v1) (ha : 0 ≤ Av)
    (hG : 0 ≤ G) (wp : w0 ≤ K*w1) (vp : v0 ≤ K*v1) (hw0 : 0 ≤ w0)
    (strong : G ≤ L*(Real.sqrt (w0*w1)*Real.sqrt v1+w1*Real.sqrt v0)*Real.sqrt Av) :
    G^2 ≤ 4*L^2*K*w1^2*v1*Av := by
  have rootw : Real.sqrt (w0*w1) ≤ Real.sqrt K*w1 := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [Real.sq_sqrt (mul_nonneg hw0 hw),mul_pow,Real.sq_sqrt (zero_le_one.trans hK)]
    nlinarith [mul_le_mul_of_nonneg_right wp hw]
  have rootv := Real.sqrt_le_sqrt vp
  rw [Real.sqrt_mul (zero_le_one.trans hK)] at rootv
  have norm : G ≤ 2*L*Real.sqrt K*w1*Real.sqrt v1*Real.sqrt Av := by
    nlinarith [mul_le_mul_of_nonneg_right rootw
      (mul_nonneg (mul_nonneg hL (Real.sqrt_nonneg v1)) (Real.sqrt_nonneg Av)),
      mul_le_mul_of_nonneg_right rootv (mul_nonneg (mul_nonneg hL hw) (Real.sqrt_nonneg Av))]
  have sq := pow_le_pow_left₀ hG norm 2
  simp only [mul_pow,Real.sq_sqrt (zero_le_one.trans hK),Real.sq_sqrt hv,Real.sq_sqrt ha] at sq
  linarith

end CNSAV
