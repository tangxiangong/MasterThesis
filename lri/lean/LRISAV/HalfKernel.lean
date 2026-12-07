import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Exact convolution constant in the spatial weakly singular Gronwall argument. -/

namespace LRISAV

/-- The convolution of two half-order singular kernels has the constant
value `π` at every strictly positive time. The endpoint values of the
real-power integrand do not affect its interval integral. -/
theorem half_kernel_self_convolution {t : ℝ} (ht : 0 < t) :
    (∫ s in 0..t, s ^ (-(1/2) : ℝ) * (t-s) ^ (-(1/2) : ℝ)) = Real.pi := by
  have hhalf : 0 < (1/2 : ℂ).re := by norm_num [Complex.div_ofNat_re]
  have hbeta : Complex.betaIntegral (1/2) (1/2) = (Real.pi : ℂ) := by
    rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ hhalf hhalf, add_halves,
      Complex.Gamma_one, div_one, Complex.Gamma_one_half_eq,
      ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'), add_halves,
      Complex.cpow_one]
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  calc
    _ = ∫ s in 0..t, (s : ℂ)^((1/2 : ℂ)-1) * ((t : ℂ)-s)^((1/2 : ℂ)-1) := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le ht.le]
      intro s hs
      simp only [Complex.ofReal_mul, Complex.ofReal_cpow hs.1,
        Complex.ofReal_cpow (sub_nonneg.mpr hs.2), Complex.ofReal_sub]
      norm_num
    _ = _ := by rw [Complex.betaIntegral_scaled _ _ ht, add_halves, sub_self, Complex.cpow_zero, one_mul, hbeta]

end LRISAV
