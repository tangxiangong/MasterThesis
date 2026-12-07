import LRISAV.Spatial

/-! Assemble the initial Stokes mismatch and both convection integrals
in the same physical mass space as the Galerkin and exact velocities. -/

namespace LRISAV
open MeasureTheory Set

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Subtraction of the two original mild equations. The common force is
propagated by the difference of filters; the difference of nonlinear
forces is propagated by the Galerkin filter alone. -/
theorem subtract_mild_solutions (Eh E : ℝ → H →L[ℝ] H) (P : H →L[ℝ] H)
    (U u Fh F : ℝ → H) (u₀ : H) (t : ℝ)
    (hU : U t = Eh t (P u₀) - ∫ r in 0..t, Eh (t-r) (Fh r))
    (hu : u t = E t u₀ - ∫ r in 0..t, E (t-r) (F r))
    (hd : IntervalIntegrable (fun r => Eh (t-r) (Fh r)) volume 0 t)
    (hc : IntervalIntegrable (fun r => Eh (t-r) (F r)) volume 0 t)
    (he : IntervalIntegrable (fun r => E (t-r) (F r)) volume 0 t) :
    U t - u t = (((Eh t * P - E t) u₀) - ∫ r in 0..t, (Eh (t-r) - E (t-r)) (F r)) -
      ∫ r in 0..t, Eh (t-r) (Fh r - F r) := by
  rw [hU, hu]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply, map_sub]
  rw [intervalIntegral.integral_sub hc he, intervalIntegral.integral_sub hd hc]
  abel

/-- The contribution from the elliptic approximation, initial data and
time-varying common force is quadratic in the mesh width. The constant
uses the unfiltered initial Stokes load and the total variation of the
actual common force, with no negative mesh powers. The convolution identity
is supplied by integration by parts in the time variable. -/
theorem spatial_linear_contribution (Eh E : ℝ → H →L[ℝ] H) (P Kh K : H →L[ℝ] H)
    (F F' : ℝ → H) (g : H) {t h Ck Cg M : ℝ} (ht : 0 ≤ t)
    (hproj : P * Kh = Kh) (hP : ‖P‖ ≤ 1) (hE : ‖Eh t‖ ≤ 1)
    (hK : ‖Kh - K‖ ≤ Ck * h^2)
    (hG : ∀ r ∈ Icc 0 t, ‖integratedStokes Kh (Eh r) - integratedStokes K (E r)‖ ≤ Cg * h^2)
    (hCk : 0 ≤ Ck) (hCg : 0 ≤ Cg) (hg : ‖g‖ ≤ M)
    (hF : ‖F 0‖ + ∫ r in 0..t, ‖F' r‖ ≤ M)
    (hder : IntervalIntegrable F' volume 0 t)
    (hibp : (∫ r in 0..t, (Eh (t-r) - E (t-r)) (F r)) =
      (integratedStokes Kh (Eh t) - integratedStokes K (E t)) (F 0) +
      ∫ r in 0..t, (integratedStokes Kh (Eh (t-r)) - integratedStokes K (E (t-r))) (F' r)) :
    ‖(Eh t * P - E t) (K g) - ∫ r in 0..t, (Eh (t-r) - E (t-r)) (F r)‖ ≤
      ((2*Ck + 2*Cg)*M)*h^2 := by
  let D := fun r => integratedStokes Kh (Eh r) - integratedStokes K (E r)
  have ha := spatial_initial_bound Kh K P (Eh t) (E t) g hproj hP hE hK (hG t ⟨ht, le_rfl⟩)
  have hf := common_force_variation_bound D (F 0) F' ht hG hder
  rw [hibp]
  calc
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add ha hf)
    _ ≤ (2*(Ck*h^2) + Cg*h^2)*M + (Cg*h^2)*M := by
      apply add_le_add <;> apply mul_le_mul_of_nonneg_left
      · exact hg
      · positivity
      · exact hF
      · positivity
    _ = _ := by ring

/-- Moving a self-adjoint filter onto the test velocity converts an
energy-dual convection bound into a physical velocity bound. This lemma
is used only at strictly positive semigroup times. -/
theorem smoothed_convection_from_tests {V G : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup G]
    (Q : V →ₗ[ℝ] V) (gradient : V → G) (force : V) {M S : ℝ} (hM : 0 ≤ M) (hS : 0 ≤ S)
    (hQ : Q.IsSymmetric)
    (test : ∀ y, |inner ℝ force (Q y)| ≤ M * ‖gradient (Q y)‖)
    (smooth : ∀ y, ‖gradient (Q y)‖ ≤ S * ‖y‖) : ‖Q force‖ ≤ M*S := by
  by_cases hz : Q force = 0
  · rw [hz, norm_zero]
    exact mul_nonneg hM hS
  · have h := (test (Q force)).trans (mul_le_mul_of_nonneg_left (smooth (Q force)) hM)
    rw [← hQ, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at h
    rw [pow_two, ← mul_assoc] at h
    exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hz)

variable [CompleteSpace H]

/-- Space error bound obtained from the two mild equations with the same
initial datum, the elliptic inverse error, the integrated filter comparison
and the force derivative. The singular estimate is required only away from
the endpoint, where smoothing is available. -/
theorem spatial_from_mild_solutions
    (Eh E : ℝ → H →L[ℝ] H) (P Kh K : H →L[ℝ] H) (U u Fh F F' : ℝ → H) (g : H)
    {T h Ck Cg M Cb : ℝ} (hT : 0 ≤ T) (hCk : 0 ≤ Ck) (hCg : 0 ≤ Cg) (hCb : 0 ≤ Cb)
    (hproj : P * Kh = Kh) (hP : ‖P‖ ≤ 1) (hE : ∀ t ∈ Icc 0 T, ‖Eh t‖ ≤ 1)
    (hK : ‖Kh - K‖ ≤ Ck * h^2) (hg : ‖g‖ ≤ M)
    (hG : ∀ t ∈ Icc 0 T, ‖integratedStokes Kh (Eh t) - integratedStokes K (E t)‖ ≤ Cg*h^2)
    (hprimitive : ∀ t ∈ Icc 0 T, (∫ s in 0..t, Eh s - E s) =
      integratedStokes Kh (Eh t) - integratedStokes K (E t))
    (hder : IntervalIntegrable F' volume 0 T)
    (hFTC : ∀ t ∈ Icc 0 T, F t = F 0 + ∫ s in 0..t, F' s)
    (hvariation : ‖F 0‖ + (∫ s in 0..T, ‖F' s‖) ≤ M)
    (hop : IntervalIntegrable (fun r => Eh r - E r) volume 0 T)
    (hcontinuous : ∀ t ∈ Icc 0 T, ‖E t‖ ≤ 1)
    (hU : ∀ t ∈ Icc 0 T, U t = Eh t (P (K g)) - ∫ r in 0..t, Eh (t-r) (Fh r))
    (hu : ∀ t ∈ Icc 0 T, u t = E t (K g) - ∫ r in 0..t, E (t-r) (F r))
    (hc : ContinuousOn (fun r => U r - u r) (Icc 0 T))
    (hint : ∀ t ∈ Icc 0 T,
      IntervalIntegrable (fun r => Eh (t-r) (Fh r)) volume 0 t ∧
      IntervalIntegrable (fun r => Eh (t-r) (F r)) volume 0 t ∧
      IntervalIntegrable (fun r => E (t-r) (F r)) volume 0 t)
    (hnl : ∀ t ∈ Icc 0 T, ∀ r ∈ Ioo 0 t, ‖Eh (t-r) (Fh r - F r)‖ ≤
      Cb * ((t-r)^(-(1/2) : ℝ) * ‖U r - u r‖)) :
    ∀ t ∈ Icc 0 T, ‖U t - u t‖ ≤
      (2*((2*Ck+2*Cg)*M)*Real.exp (8*Cb*(Cb+1)*T))*h^2 := by
  have hM := (norm_nonneg g).trans hg
  apply spatial_mild_l2_bound (fun r => U r - u r)
    (fun t => (Eh t * P - E t) (K g) - ∫ r in 0..t, (Eh (t-r) - E (t-r)) (F r))
    (fun t r => Eh (t-r) (Fh r - F r)) hT (by positivity) hCb hc
  · intro t ht
    obtain ⟨i,j,k⟩ := hint t ht
    exact subtract_mild_solutions Eh E P U u Fh F (K g) t (hU t ht) (hu t ht) i j k
  · intro t ht
    have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hi := hder.mono_set (show uIcc 0 t ⊆ uIcc 0 T by simpa [uIcc_of_le ht.1, uIcc_of_le hT] using sub)
    refine spatial_linear_contribution Eh E P Kh K F F' g ht.1 hproj hP (hE t ht) hK
      (fun r hr => hG r (sub hr)) hCk hCg hg ?_ hi ?_
    · apply le_trans _ hvariation
      apply add_le_add_left
      exact intervalIntegral.integral_mono_interval (le_refl _) ht.1 ht.2
        (Filter.Eventually.of_forall fun _ => norm_nonneg _) hder.norm
    · have io := hop.mono_set (show uIcc 0 t ⊆ uIcc 0 T by simpa [uIcc_of_le ht.1, uIcc_of_le hT] using sub)
      have htri := common_force_triangle_integrable (fun r => Eh r - E r) F'
        (by norm_num : 0 ≤ (2 : ℝ)) io hi (fun r hr =>
          (norm_sub_le _ _).trans ((add_le_add (hE r (sub hr)) (hcontinuous r (sub hr))).trans_eq (by norm_num)))
      rw [common_force_convolution_weak (fun s => Eh s - E s) F F' ht.1 io hi
        (fun r hr => hFTC r (sub hr)) htri, hprimitive t ht]
      congr 1
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le ht.1]
      intro r hr
      exact congrArg (fun Q : H →L[ℝ] H => Q (F' r)) (hprimitive (t-r) ⟨sub_nonneg.mpr hr.2, (sub_le_self _ hr.1).trans ht.2⟩)
  · exact hnl

end LRISAV
