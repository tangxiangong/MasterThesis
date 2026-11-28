import CNSAV.SpatialAssembly

namespace CNSAV
open scoped RealInnerProductSpace

variable {H V X E : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- L² orthogonal projection, with the output expressed in energy
coordinates. Restrictions to the continuously solenoidal space will
supply the Fortin approximants. -/
noncomputable def energyProjection (J : H ≃L[ℝ] V) (mass : V →ₗᵢ[ℝ] E) (u : E) : H :=
  J.symm (mass.toContinuousLinearMap.adjoint u)

omit [CompleteSpace H] in
theorem test_energyProjection (J : H ≃L[ℝ] V) (mass : V →ₗᵢ[ℝ] E) (u : E) (v : V) :
    ⟪J (energyProjection J mass u),v⟫ = ⟪u,mass v⟫ := by
  unfold energyProjection
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact mass.toContinuousLinearMap.adjoint_inner_left v u

omit [CompleteSpace H] in
theorem projection_mass_error (J : H ≃L[ℝ] V) (mass : V →ₗᵢ[ℝ] E) (u : E) (a : H) :
    ‖J (energyProjection J mass u-a)‖ ≤ ‖u-mass (J a)‖ := by
  apply riesz_norm_from_tests _ (norm_nonneg _)
  intro v
  rw [map_sub,inner_sub_left,test_energyProjection,← mass.inner_map_map (J a) v,← inner_sub_left]
  simpa only [mass.norm_map] using abs_real_inner_le_norm (u-mass (J a)) (mass v)

omit [CompleteSpace H] in
theorem projection_energy_stable (J : H ≃L[ℝ] V) (mass : V →ₗᵢ[ℝ] E)
    (u : E) (a : H) (H₁ h C : ℝ) (hh : 0 < h) (hc : 0 ≤ C)
    (inverse : ∀ v,energyNorm J v ≤ (C/h)*‖v‖)
    (fortinL2 : ‖u-mass (J a)‖ ≤ C*h*H₁) (fortinH1 : ‖a‖ ≤ C*H₁) :
    ‖energyProjection J mass u‖ ≤ C*(1+C)*H₁ := by
  have inv : h*‖energyProjection J mass u-a‖ ≤ C*‖J (energyProjection J mass u-a)‖ := by
    have q := inverse (J (energyProjection J mass u-a))
    rw [energyNorm,ContinuousLinearEquiv.symm_apply_apply] at q
    have p := mul_le_mul_of_nonneg_left q hh.le
    rw [← mul_assoc,mul_div_cancel₀ _ hh.ne'] at p
    exact p
  have tri : ‖energyProjection J mass u‖ ≤ ‖a‖+‖energyProjection J mass u-a‖ := by
    simpa only [dist_eq_norm,sub_zero,add_comm ‖a‖] using dist_triangle (energyProjection J mass u) a 0
  exact projection_stability hc hh ((projection_mass_error J mass u a).trans fortinL2) inv fortinH1 tri

omit [CompleteSpace H] in
theorem projection_mass_stable (J : H ≃L[ℝ] V) (mass : V →ₗᵢ[ℝ] E) (u : E) :
    ‖J (energyProjection J mass u)‖ ≤ ‖u‖ := by
  simpa only [sub_zero,map_zero] using projection_mass_error J mass u 0

/-- Inputs from the Stokes lifting part of the manuscript. X is the
continuous Dirichlet energy space and E the ambient L² space. The
continuous solenoidal subspace is S. The Fortin map is restricted to
S, where its image lies in the weakly solenoidal discrete space H.
The lift has L² force A_h v. stokesApprox is the velocity component of the
given mixed Stokes approximation, and only its H¹ term is needed here. -/
structure StokesLiftData (J : H ≃L[ℝ] V) (mass : V →ₗᵢ[ℝ] E) (energy : H →ₗᵢ[ℝ] X)
    (inc : X →L[ℝ] E) (S : Submodule ℝ X) (grad4 : Seminorm ℝ X) (h C : ℝ) where
  fortin : S → H
  lift : V → S
  projection : V → H
  h2 : V → ℝ
  pressureH1 : V → ℝ
  commuting : ∀ z, inc (energy z)=mass (J z)
  inverse : ∀ v, energyNorm J v ≤ C/h*‖v‖
  gradientInverse : ∀ v : H, grad4 (energy v) ≤ (C/Real.sqrt h)*‖v‖
  fortinL2 : ∀ z : S,‖inc (z:X)-mass (J (fortin z))‖ ≤ C*h*‖(z:X)‖
  fortinH1 : ∀ z : S,‖fortin z‖ ≤ C*‖(z:X)‖
  fortinOrderTwo : ∀ v,‖(lift v:X)-energy (fortin (lift v))‖ ≤ C*h*h2 v
  fortinW14 : ∀ v,grad4 (energy (fortin (lift v))) ≤ C*grad4 (lift v:X)
  regularity : ∀ v, h2 v+pressureH1 v ≤ C*‖stokesOperator J v‖
  pressure_nonneg : ∀ v, 0 ≤ pressureH1 v
  continuousTest : ∀ v,‖(lift v:X)‖^2=⟪mass (stokesOperator J v),inc (lift v:X)⟫
  mixedProjectionTest : ∀ v z, ⟪projection v,z⟫=⟪stokesOperator J v,J z⟫
  stokesApprox : ∀ v,‖(lift v:X)-energy (projection v)‖ ≤ C*h*(h2 v+pressureH1 v)
  continuousGN : ∀ v, grad4 (lift v:X) ≤ C*Real.sqrt (‖(lift v:X)‖*h2 v)

set_option maxHeartbeats 900000 in
theorem gradient_from_stokes_lift (J : H ≃L[ℝ] V) (mass : V →ₗᵢ[ℝ] E) (energy : H →ₗᵢ[ℝ] X)
    (inc : X →L[ℝ] E) (S : Submodule ℝ X) (grad4 : Seminorm ℝ X) (h C : ℝ)
    (hh : 0 < h) (hc : 1 ≤ C) (data : StokesLiftData J mass energy inc S grad4 h C) (v : V) :
    let D := C*(1+C)
    grad4 (energy (J.symm v)) ≤ (D^2+2*D^2*Real.sqrt D)*
      Real.sqrt (energyNorm J v*‖stokesOperator J v‖) := by
  let D := C*(1+C)
  let z : X := data.lift v
  let F := energy (data.fortin (data.lift v))
  let A := stokesOperator J v
  let P := energyProjection J mass (inc z)
  have c0 := zero_le_one.trans hc
  have d0 : 0 ≤ D := by dsimp [D]; positivity
  have dc : C ≤ D := by dsimp [D]; nlinarith only [sq_nonneg C]
  have dcc : C^2 ≤ D := by dsimp [D]; linarith only [c0]
  have d1 := hc.trans dc
  have projected : data.projection v=J.symm v := by
    apply ext_inner_right ℝ
    intro w
    rw [data.mixedProjectionTest,test_stokesOperator,ContinuousLinearEquiv.symm_apply_apply]
  have Pb : ‖P‖ ≤ D*‖z‖ :=
    projection_energy_stable J mass _ (data.fortin (data.lift v)) ‖z‖ h C hh c0 data.inverse
      (data.fortinL2 _) (data.fortinH1 _)
  have eq : ‖z‖^2=⟪J.symm v,P⟫ := by
    calc
      ‖z‖^2 = ⟪mass A,inc z⟫ := data.continuousTest v
      _ = ⟪inc z,mass A⟫ := real_inner_comm _ _
      _ = ⟪J P,A⟫ := (test_energyProjection J mass (inc z) A).symm
      _ = ⟪A,J P⟫ := real_inner_comm _ _
      _ = _ := by rw [test_stokesOperator,ContinuousLinearEquiv.symm_apply_apply]
  have test : ‖z‖^2 ≤ D*energyNorm J v*‖z‖ := by
    rw [eq]
    have h₁ := (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left Pb (norm_nonneg (J.symm v)))
    change _ ≤ _ at h₁
    unfold energyNorm
    linarith only [h₁]
  have zr : data.h2 v ≤ C*‖A‖ := by
    linarith only [data.regularity v,data.pressure_nonneg v]
  have hAv : h*‖A‖ ≤ D*energyNorm J v := by
    have w := stokes_inverse J (C/h) (div_nonneg c0 hh.le) data.inverse v
    have w' := mul_le_mul_of_nonneg_left w hh.le
    have w'' := mul_le_mul_of_nonneg_right dc (norm_nonneg (J.symm v))
    rw [← mul_assoc,mul_div_cancel₀ _ hh.ne'] at w'
    exact w'.trans w''
  have zA : data.h2 v ≤ D*‖A‖ := zr.trans (mul_le_mul_of_nonneg_right dc (norm_nonneg _))
  have proj : ‖z-energy (J.symm v)‖ ≤ D*h*‖A‖ := by
    have q := data.stokesApprox v
    rw [projected] at q
    have r := mul_le_mul_of_nonneg_left (data.regularity v) (mul_nonneg c0 hh.le)
    nlinarith only [q,r,mul_le_mul_of_nonneg_right dcc (by positivity : 0 ≤ h*‖A‖)]
  have fortin : ‖z-F‖ ≤ D*h*‖A‖ := by
    have q := data.fortinOrderTwo v
    have r := mul_le_mul_of_nonneg_left zr (mul_nonneg c0 hh.le)
    change ‖z-F‖ ≤ _ at q
    nlinarith only [q,r,mul_le_mul_of_nonneg_right dcc (by positivity : 0 ≤ h*‖A‖)]
  have tri : ‖energy (J.symm v)-F‖ ≤ ‖z-energy (J.symm v)‖+‖z-F‖ := by
    simpa only [dist_eq_norm,norm_sub_rev (energy (J.symm v)) z] using dist_triangle (energy (J.symm v)) z F
  have gradTri : grad4 (energy (J.symm v)) ≤ grad4 F+grad4 (energy (J.symm v)-F) := by
    have div := map_add_le_add grad4 (energy (J.symm v)-F) F
    simpa only [sub_add_cancel,add_comm (grad4 (energy (J.symm v)-F))] using div
  have gradF : grad4 F ≤ D*Real.sqrt (‖z‖*data.h2 v) := by
    have h₁ := data.fortinW14 v
    have h₂ := mul_le_mul_of_nonneg_left (data.continuousGN v) c0
    change grad4 F ≤ C*grad4 z at h₁
    change C*grad4 z ≤ C*(C*Real.sqrt (‖z‖*data.h2 v)) at h₂
    nlinarith only [h₁,h₂,mul_le_mul_of_nonneg_right dcc (Real.sqrt_nonneg (‖z‖*data.h2 v))]
  have gradR : grad4 (energy (J.symm v)-F) ≤ (D/Real.sqrt h)*‖energy (J.symm v)-F‖ := by
    have h₁ := data.gradientInverse (J.symm v-data.fortin (data.lift v))
    rw [← energy.norm_map, map_sub] at h₁
    have m := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right dc (Real.sqrt_nonneg h)) (norm_nonneg (energy (J.symm v)-F))
    exact h₁.trans m
  exact lifted_gradient hh d1 (norm_nonneg _) (norm_nonneg A) (norm_nonneg z)
    test zA proj fortin tri (gradTri.trans (add_le_add gradF gradR)) hAv

theorem agmon_from_gradient (J : H ≃L[ℝ] V) (linf : Seminorm ℝ V) (grad4 : V → ℝ)
    (C : ℝ) (hc : 1 ≤ C) (hg : ∀ v,0 ≤ grad4 v)
    (grad : ∀ v,grad4 v ≤ C*Real.sqrt (energyNorm J v*‖stokesOperator J v‖))
    (continuous : ∀ v,(linf v)^6 ≤ C*‖v‖^2*(grad4 v)^4) (v : V) :
    linf v ≤ C*Real.sqrt (‖v‖*‖stokesOperator J v‖) := by
  have c0 := zero_le_one.trans hc
  have bound2 := pow_le_pow_left₀ (hg v) (grad v) 2
  have ep : 0 ≤ energyNorm J v := norm_nonneg _
  rw [mul_pow,Real.sq_sqrt (mul_nonneg ep (norm_nonneg _))] at bound2
  have sq : (energyNorm J v)^2 ≤ ‖stokesOperator J v‖*‖v‖ := by
    rw [energyNorm,← stokesOperator_energy J v]
    exact real_inner_le_norm _ _
  have g : (grad4 v)^2 ≤ (C^2)*energyNorm J v*‖stokesOperator J v‖ := by
    simpa only [mul_assoc] using bound2
  have a := discrete_agmon c0 g (continuous v) sq
  apply (pow_le_pow_iff_left₀ (apply_nonneg linf _) (mul_nonneg c0 (Real.sqrt_nonneg _))
    (by decide : (6:ℕ)≠0)).mp
  rw [mul_pow,show Real.sqrt (‖v‖*‖stokesOperator J v‖)^6 =
      (‖v‖*‖stokesOperator J v‖)^3 by rw [show (6:ℕ)=2*3 by decide,pow_mul,Real.sq_sqrt (by positivity)]]
  have c := mul_le_mul_of_nonneg_left hc (pow_nonneg c0 5)
  have m := mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ (‖v‖*‖stokesOperator J v‖)^3)
  nlinarith only [a,m]

end CNSAV
