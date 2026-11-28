import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace CNSAV
/-- H¹-stability of the orthogonal solenoidal projection from its L²
contraction, the inverse inequality, and a Fortin approximant. Quantities
named err0 and err1 are the norms of P v - Π v. -/
theorem projection_stability {h inv app v err0 err1 p i : ℝ}
    (hi : 0 ≤ inv) (hpos : 0 < h)
    (contract : err0 ≤ app*h*v) (inverse : h*err1 ≤ inv*err0)
    (stable : i ≤ app*v) (triangle : p ≤ i+err1) :
    p ≤ app*(1+inv)*v := by
  have one := mul_le_mul_of_nonneg_left contract hi
  have : err1 ≤ inv*app*v := by
    apply le_of_mul_le_mul_left _ hpos
    linarith only [inverse,one]
  linarith

/-- Absorb the lifting defect √h ‖A v‖ via the inverse bound. -/
theorem lift_absorption {h av v₁ K : ℝ} (hh : 0 ≤ h) (ha : 0 ≤ av)
    (hv : 0 ≤ v₁) (hk : 0 ≤ K) (hinv : h*av ≤ K*v₁) :
    Real.sqrt h*av ≤ Real.sqrt K*Real.sqrt (v₁*av) := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt hh,Real.sq_sqrt hk,Real.sq_sqrt (mul_nonneg hv ha)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hinv) ha]

/-- Complete the Stokes lifting calculation for the L⁴ gradient bound.
z₁ and z₂ are norms of the continuous Stokes lift. ez and eFortin are the
H¹ errors of the Stokes projection and the Fortin approximation. The
input split is just the triangle inequality applied to v-Πz and Πz. -/
theorem lifted_gradient {h K v₁ Av z₁ z₂ ez eFortin remainder grad : ℝ}
    (hh : 0 < h) (hk : 1 ≤ K) (hv : 0 ≤ v₁) (ha : 0 ≤ Av) (hz : 0 ≤ z₁)
    (testLift : z₁^2 ≤ K*v₁*z₁) (regular : z₂ ≤ K*Av)
    (hproj : ez ≤ K*h*Av) (fortin : eFortin ≤ K*h*Av) (tri : remainder ≤ ez+eFortin)
    (split : grad ≤ K*Real.sqrt (z₁*z₂)+(K/Real.sqrt h)*remainder)
    (inverse : h*Av ≤ K*v₁) :
    grad ≤ (K^2+2*K^2*Real.sqrt K)*Real.sqrt (v₁*Av) := by
  have k0 := zero_le_one.trans hk
  have zbd : z₁ ≤ K*v₁ := by
    by_contra! bad
    nlinarith [mul_pos (sub_pos.mpr bad) ((mul_nonneg k0 hv).trans_lt bad)]
  have prod := mul_le_mul_of_nonneg_left regular hz
  have prod' := mul_le_mul_of_nonneg_right zbd (mul_nonneg k0 ha)
  have root : Real.sqrt (z₁*z₂) ≤ K*Real.sqrt (v₁*Av) := by
    have bound : z₁*z₂ ≤ K^2*(v₁*Av) := by linarith
    have rt := Real.sqrt_le_sqrt bound
    simpa only [Real.sqrt_mul (sq_nonneg K),Real.sqrt_sq k0] using rt
  have rem : remainder ≤ 2*K*h*Av := by linarith
  have hroot := Real.sqrt_pos.mpr hh
  have inv := lift_absorption hh.le ha hv k0 inverse
  have id : (K/Real.sqrt h)*(2*K*h*Av)=2*K^2*(Real.sqrt h*Av) := by
    field_simp [hroot.ne']; rw [Real.sq_sqrt hh.le]
  have r := mul_le_mul_of_nonneg_left rem (div_nonneg k0 hroot.le)
  rw [id] at r
  nlinarith [mul_le_mul_of_nonneg_left root k0,
    mul_le_mul_of_nonneg_left inv (by positivity : 0 ≤ 2*K^2)]

/-- Discrete Agmon estimate, in sixth powers to avoid artificial
division by norms that could vanish. Inputs are the continuous GN estimate,
the lifted L⁴ gradient estimate and stiffness Cauchy–Schwarz. -/
theorem discrete_agmon {v v₁ av grad sup K L : ℝ}
    (hk : 0 ≤ K)
    (hlift : grad^2 ≤ L*v₁*av) (hgn : sup^6 ≤ K*v^2*grad^4)
    (hstiff : v₁^2 ≤ av*v) :
    sup^6 ≤ K*L^2*(v*av)^3 := by
  have hs := pow_le_pow_left₀ (sq_nonneg grad) hlift 2
  nlinarith [mul_nonneg (mul_nonneg hk (sq_nonneg v)) (sub_nonneg.mpr hs),
    mul_nonneg (mul_nonneg (mul_nonneg hk (sq_nonneg L)) (sq_nonneg v))
      (mul_nonneg (sq_nonneg av) (sub_nonneg.mpr hstiff))]

/-- Quadratic term in the weak case: multiply the Lʳ interpolation,
inverse H¹ estimate and H¹→Lᵠ test bound. The last term is the L⁴ term.
I is h⁻¹, J is h⁻ε, both at least one on the mesh range of the paper. -/
theorem weak_quadratic {d dr d₁ v₁ vq I J C₁ C₂ C₃ C₄ C₅ B : ℝ}
    (hd : 0 ≤ d) (he : 0 ≤ d₁) (hq : 0 ≤ vq) (hv : 0 ≤ v₁)
    (hi : 0 ≤ I) (hj : 1 ≤ J)
    (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) (h₄ : 0 ≤ C₄) (h₅ : 0 ≤ C₅)
    (interp : dr ≤ C₁*J*d) (inverse : d₁ ≤ C₂*I*d) (embed : vq ≤ C₃*v₁)
    (holder : B ≤ C₄*(dr*d₁*vq)+C₅*I*d^2*v₁) :
    B ≤ (C₄*C₁*C₂*C₃+C₅)*I*J*d^2*v₁ := by
  have hJ := le_trans (by norm_num : (0:ℝ) ≤ 1) hj
  have ht := mul_le_mul (mul_le_mul interp inverse he (by positivity)) embed hq (by positivity)
  nlinarith [mul_nonneg h₄ (sub_nonneg.mpr ht),
    mul_nonneg (by positivity : 0 ≤ C₅*I*d^2*v₁) (sub_nonneg.mpr hj)]

theorem exact_quadratic {B C d d₁ I v₁ : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ d)
    (hv : 0 ≤ v₁) (by_parts : B ≤ C*d*d₁*v₁) (inverse : d₁ ≤ I*d) :
    B ≤ C*I*d^2*v₁ := by
  nlinarith [mul_nonneg (by positivity : 0 ≤ C*d*v₁) (sub_nonneg.mpr inverse)]

/-- Strong L² convection estimate after Hölder has separated the
advecting velocity and the velocity gradient. a0,a1,b0,b1 are nodal
L² and energy norms; ab is ‖A_h b‖. -/
theorem strong_convection {a0 a1 b0 b1 ab a4 db4 binf C H load : ℝ}
    (ha1 : 0 ≤ a1) (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1)
    (hdb : 0 ≤ db4) (hC : 0 ≤ C) (hH : 0 ≤ H)
    (interp : a4 ≤ C*Real.sqrt (a0*a1))
    (grad : db4 ≤ C*Real.sqrt (b1*ab)) (agmon : binf ≤ C*Real.sqrt (b0*ab))
    (holder : load ≤ H*(a4*db4+a1*binf)) :
    load ≤ H*(C^2*Real.sqrt (a0*a1)*Real.sqrt b1+C*a1*Real.sqrt b0)*Real.sqrt ab := by
  rw [Real.sqrt_mul hb1] at grad
  rw [Real.sqrt_mul hb0] at agmon
  have h₁ := mul_le_mul interp grad hdb (by positivity)
  have h₂ := mul_le_mul_of_nonneg_left agmon ha1
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hH]

/-- Discrete dual estimates can be proved on arbitrary test velocities.
In particular, taking the supremum over the energy unit ball preserves
a bound with a spatially uniform constant. -/
theorem dual_unit_bound {V : Type*} (g seminorm : V → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (bound : ∀ v, |g v| ≤ M*seminorm v) :
    sSup {r : ℝ | ∃ v, seminorm v ≤ 1 ∧ r = |g v|} ≤ M := by
  apply Real.sSup_le
  · rintro r ⟨v,hv,rfl⟩
    exact (bound v).trans (by simpa using mul_le_mul_of_nonneg_left hv hM)
  · exact hM

theorem holder_exponents (ε : ℝ) :
    1/(2/(1-ε))+1/2+1/(2/ε) = (1:ℝ) := by
  simp [div_eq_mul_inv]
  ring

/-- Lʳ interpolation followed by the inverse inequality. This is the
factor h⁻ε peculiar to the weakly divergence-free case. -/
theorem interpolated_inverse {v v₁ I ε : ℝ} (hv : 0 ≤ v) (hI : 0 ≤ I)
    (hε : 0 < ε) (hε' : ε ≤ 1/2) (h1 : 0 ≤ v₁) (inv : v₁ ≤ I*v) :
    v^(1-ε)*v₁^ε ≤ I^ε*v := by
  rcases eq_or_lt_of_le hv with h | h
  · subst v; simp [Real.zero_rpow (by linarith : 1-ε ≠ 0)]
  have hp := Real.rpow_le_rpow h1 inv hε.le
  calc
    _ ≤ v^(1-ε)*(I*v)^ε := mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hv _)
    _ = I^ε*(v^(1-ε)*v^ε) := by rw [Real.mul_rpow hI hv]; ring
    _ = I^ε*v := by rw [← Real.rpow_add h,sub_add_cancel,Real.rpow_one]

end CNSAV
