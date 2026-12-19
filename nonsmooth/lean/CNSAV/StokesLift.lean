import CNSAV.SpatialAssembly

namespace CNSAV
open scoped RealInnerProductSpace

variable {H V E : Type*} {X : Type u}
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

/-- Tensor coordinates for the continuous and broken gradients used in the
Stokes lifting argument. The tensor space carries the L² and L⁴
seminorms on the fields to which the estimates are applied. The average
acts on tensors and may produce discontinuous fields. -/
structure CellGradientData (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  /-- Common space for velocity gradients and their elementwise averages. -/
  Tensors : Type u
  /-- Additive structure of the tensor fields. -/
  [tensorAddCommGroup : AddCommGroup Tensors]
  /-- Real scalar multiplication on the tensor fields. -/
  [tensorModule : Module ℝ Tensors]
  /-- Gradient of a velocity in energy coordinates. -/
  gradient : X →ₗ[ℝ] Tensors
  /-- The componentwise mean on each element. -/
  average : Tensors →ₗ[ℝ] Tensors
  /-- The L² seminorm of a tensor field. -/
  l2 : Seminorm ℝ Tensors
  /-- The L⁴ seminorm on the tensor fields of interest. -/
  l4 : Seminorm ℝ Tensors
  /-- The energy norm is the L² norm of the velocity gradient. -/
  gradient_l2 : ∀ z, l2 (gradient z) = ‖z‖

attribute [local instance] CellGradientData.tensorAddCommGroup CellGradientData.tensorModule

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
  fortinL2 : ∀ z : S,‖inc (z:X)-mass (J (fortin z))‖ ≤ C*h*‖(z:X)‖
  fortinH1 : ∀ z : S,‖fortin z‖ ≤ C*‖(z:X)‖
  /-- Coordinates for the elementwise decomposition of the gradient. -/
  cells : CellGradientData X
  /-- The tensor seminorm agrees with the discrete velocity gradient seminorm. -/
  discreteGrad4 : ∀ v : H, cells.l4 (cells.gradient (energy v)) = grad4 (energy v)
  /-- The cell mean contracts the L⁴ seminorm of the smooth lift. -/
  average_l4 : ∀ v, cells.l4 (cells.average (cells.gradient (lift v:X))) ≤ grad4 (lift v:X)
  /-- Elementwise Poincaré controls the L² remainder of the cell mean. -/
  average_l2_error : ∀ v, cells.l2 (cells.gradient (lift v:X) -
    cells.average (cells.gradient (lift v:X))) ≤ C*h*h2 v
  /-- The difference between a discrete gradient and the cell mean is
  piecewise polynomial and satisfies the L²-to-L⁴ inverse estimate. -/
  cell_inverse : ∀ (w : H) v,
    let r := cells.gradient (energy w) - cells.average (cells.gradient (lift v:X))
    cells.l4 r ≤ (C/Real.sqrt h)*cells.l2 r
  regularity : ∀ v, h2 v+pressureH1 v ≤ C*‖stokesOperator J v‖
  pressure_nonneg : ∀ v, 0 ≤ pressureH1 v
  mixedProjectionTest : ∀ v z, ⟪projection v,z⟫=⟪stokesOperator J v,J z⟫
  stokesApprox : ∀ v,‖(lift v:X)-energy (projection v)‖ ≤ C*h*(h2 v+pressureH1 v)
  continuousGN : ∀ v, grad4 (lift v:X) ≤ C*Real.sqrt (‖(lift v:X)‖*h2 v)

set_option maxHeartbeats 900000 in
omit [CompleteSpace E] in
/-- Bound the discrete L⁴ gradient using the mixed Stokes lift, elementwise averaging and the
energy inverse estimate. The constant is independent of mesh size. -/
theorem gradient_from_stokes_lift (J : H ≃L[ℝ] V) (mass : V →ₗᵢ[ℝ] E) (energy : H →ₗᵢ[ℝ] X)
    (inc : X →L[ℝ] E) (S : Submodule ℝ X) (grad4 : Seminorm ℝ X) (h C : ℝ)
    (hh : 0 < h) (hc : 1 ≤ C) (data : StokesLiftData J mass energy inc S grad4 h C) (v : V) :
    let D := C*(1+C)
    grad4 (energy (J.symm v)) ≤ (D^2+2*D^2*Real.sqrt D)*
      Real.sqrt (energyNorm J v*‖stokesOperator J v‖) := by
  let D := C*(1+C)
  let z : X := data.lift v
  let A := stokesOperator J v
  let g := data.cells.gradient (energy (J.symm v))
  let q := data.cells.gradient z
  let q₀ := data.cells.average q
  have c0 := zero_le_one.trans hc
  have d0 : 0 ≤ D := by dsimp [D]; positivity
  have dc : C ≤ D := by dsimp [D]; nlinarith only [sq_nonneg C]
  have dcc : C^2 ≤ D := by dsimp [D]; linarith only [c0]
  have projected : data.projection v=J.symm v := by
    apply ext_inner_right ℝ
    intro w
    rw [data.mixedProjectionTest,test_stokesOperator,ContinuousLinearEquiv.symm_apply_apply]
  have zr : data.h2 v ≤ C*‖A‖ := by
    linarith only [data.regularity v,data.pressure_nonneg v]
  have hAv : h*‖A‖ ≤ C*energyNorm J v := by
    have w := stokes_inverse J (C/h) (div_nonneg c0 hh.le) data.inverse v
    have w' := mul_le_mul_of_nonneg_left w hh.le
    rw [← mul_assoc,mul_div_cancel₀ _ hh.ne'] at w'
    exact w'
  have proj : ‖z-energy (J.symm v)‖ ≤ C^2*h*‖A‖ := by
    have q := data.stokesApprox v
    rw [projected] at q
    have r := mul_le_mul_of_nonneg_left (data.regularity v) (mul_nonneg c0 hh.le)
    nlinarith only [q,r]
  have energy_nonneg : 0 ≤ energyNorm J v := norm_nonneg _
  have liftBound : ‖z‖ ≤ (1+C^3)*energyNorm J v := by
    have triangle : ‖z‖ ≤ ‖z-energy (J.symm v)‖+energyNorm J v := by
      simpa only [dist_eq_norm,sub_zero,energy.norm_map,energyNorm] using
        dist_triangle z (energy (J.symm v)) 0
    have bound := mul_le_mul_of_nonneg_left hAv (sq_nonneg C)
    nlinarith only [triangle,proj,bound]
  have liftGrad : Real.sqrt (‖z‖*data.h2 v) ≤ D*Real.sqrt (energyNorm J v*‖A‖) := by
    have product := mul_le_mul zr liftBound (norm_nonneg z) (mul_nonneg c0 (norm_nonneg A))
    have gap : C*(1+C^3) ≤ D^2 := by
      dsimp [D]
      nlinarith only [mul_nonneg c0 (sub_nonneg.mpr hc),pow_nonneg c0 3]
    have p := mul_le_mul_of_nonneg_right gap (mul_nonneg energy_nonneg (norm_nonneg A))
    have b : ‖z‖*data.h2 v ≤ D^2*(energyNorm J v*‖A‖) := by
      nlinarith only [product,p]
    simpa only [Real.sqrt_mul (sq_nonneg D),Real.sqrt_sq d0] using Real.sqrt_le_sqrt b
  have averageError : data.cells.l2 (q-q₀) ≤ D*h*‖A‖ := by
    have er := data.average_l2_error v
    have bd := mul_le_mul_of_nonneg_left zr (mul_nonneg c0 hh.le)
    change data.cells.l2 (q-q₀) ≤ _ at er
    nlinarith only [er,bd,mul_le_mul_of_nonneg_right dcc (by positivity : 0 ≤ h*‖A‖)]
  have tri : data.cells.l2 (g-q₀) ≤ ‖z-energy (J.symm v)‖+data.cells.l2 (q-q₀) := by
    have id : data.cells.l2 (g-q) = ‖z-energy (J.symm v)‖ := by
      dsimp only [g,q]
      rw [← map_sub,data.cells.gradient_l2,norm_sub_rev]
    simpa only [sub_add_sub_cancel,id] using map_add_le_add data.cells.l2 (g-q) (q-q₀)
  have gradTri : grad4 (energy (J.symm v)) ≤ data.cells.l4 q₀+data.cells.l4 (g-q₀) := by
    rw [← data.discreteGrad4]
    change data.cells.l4 g ≤ _
    simpa only [sub_add_cancel,add_comm (data.cells.l4 (g-q₀))] using
      (map_add_le_add data.cells.l4 (g-q₀) q₀)
  have gradAverage : data.cells.l4 q₀ ≤ D*Real.sqrt (‖z‖*data.h2 v) :=
    ((data.average_l4 v).trans (data.continuousGN v)).trans
      (mul_le_mul_of_nonneg_right dc (Real.sqrt_nonneg _))
  have gradR : data.cells.l4 (g-q₀) ≤ (D/Real.sqrt h)*data.cells.l2 (g-q₀) :=
    (data.cell_inverse (J.symm v) v).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right dc (Real.sqrt_nonneg h)) (apply_nonneg _ _))
  have rem : data.cells.l2 (g-q₀) ≤ 2*D*h*‖A‖ := by
    have bound := mul_le_mul_of_nonneg_right dcc (by positivity : 0 ≤ h*‖A‖)
    linarith only [tri,proj,averageError,bound]
  have absorbed := lift_absorption hh.le (norm_nonneg A) energy_nonneg d0
    (hAv.trans (mul_le_mul_of_nonneg_right dc energy_nonneg))
  have coeff : (D/Real.sqrt h)*(2*D*h*‖A‖) = 2*D^2*(Real.sqrt h*‖A‖) := by
    field_simp [(Real.sqrt_pos.mpr hh).ne']
    rw [Real.sq_sqrt hh.le]
  have inverseBound := mul_le_mul_of_nonneg_left rem (div_nonneg d0 (Real.sqrt_nonneg h))
  rw [coeff] at inverseBound
  nlinarith only [gradTri,gradAverage,gradR,inverseBound,
    mul_le_mul_of_nonneg_left liftGrad d0,
    mul_le_mul_of_nonneg_left absorbed (by positivity : 0 ≤ 2*D^2)]

/-- Derive the discrete L∞ bound from the gradient estimate and
the continuous Gagliardo–Nirenberg inequality in sixth powers. -/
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
