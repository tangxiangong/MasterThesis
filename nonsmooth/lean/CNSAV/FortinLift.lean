import CNSAV.StokesLift
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Projection

namespace CNSAV
open scoped RealInnerProductSpace

variable {H V X E Q : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [AddCommGroup Q] [Module ℝ Q]

/-- A discrete velocity satisfies only the pressure tests in Q_h. -/
noncomputable def weakDiscreteVelocitySpace (Xh : Submodule ℝ X) (Qh : Submodule ℝ Q)
    (div : X →ₗ[ℝ] Q →ₗ[ℝ] ℝ) : Submodule ℝ X where
  carrier := {u | u ∈ Xh ∧ ∀ q : Qh, div u (q:Q)=0}
  add_mem' := by
    rintro u v ⟨hu,du⟩ ⟨hv,dv⟩
    exact ⟨Xh.add_mem hu hv,fun q => by simp [du q,dv q]⟩
  zero_mem' := ⟨Xh.zero_mem,by simp⟩
  smul_mem' := by
    rintro c u ⟨hu,du⟩
    exact ⟨Xh.smul_mem c hu,fun q => by simp [du q]⟩

theorem mem_weakDiscreteVelocitySpace (Xh : Submodule ℝ X) (Qh : Submodule ℝ Q)
    (div : X →ₗ[ℝ] Q →ₗ[ℝ] ℝ) (u : X) :
    u ∈ weakDiscreteVelocitySpace Xh Qh div ↔ u ∈ Xh ∧ ∀ q : Qh, div u (q:Q)=0 :=
  Iff.rfl

/-- With subtype coordinates, the energy image condition is automatic. -/
theorem weak_discrete_subtype_range (Xh : Submodule ℝ X) (Qh : Submodule ℝ Q)
    (div : X →ₗ[ℝ] Q →ₗ[ℝ] ℝ) :
    LinearMap.range (weakDiscreteVelocitySpace Xh Qh div).subtypeₗᵢ.toLinearMap =
      weakDiscreteVelocitySpace Xh Qh div := by
  rw [Submodule.subtypeₗᵢ_toLinearMap,Submodule.range_subtype]

/-- On the subspace of regular functions, an auxiliary extension agrees
with the original gradient seminorm. Thus the lifting argument can use
a common energy space even when only the regular subspace has L⁴ gradients. -/
theorem extend_regular_gradient (W : Submodule ℝ X) (grad4 : Seminorm ℝ W) :
    ∃ extension : Seminorm ℝ X, ∀ z : W, extension (z:X)=grad4 z := by
  obtain ⟨Z,complement⟩ := W.exists_isCompl
  let project := W.linearProjOfIsCompl Z complement
  exact ⟨grad4.comp project,fun z => by
    rw [Seminorm.comp_apply,show project (z:X)=z from Submodule.linearProjOfIsCompl_apply_left complement z]⟩

/-- Restricting the continuous divergence identity to the finite
pressure space makes the Fortin image discretely solenoidal. -/
theorem fortin_preserves_weak_solenoidal (Xh : Submodule ℝ X) (Qh : Submodule ℝ Q)
    (div : X →ₗ[ℝ] Q →ₗ[ℝ] ℝ) (fortin : X → Xh)
    (preserves : ∀ u (q : Qh), div ((fortin u):X) (q:Q)=div u (q:Q))
    (u : solenoidalSpace div) :
    ((fortin (u:X)):X) ∈ weakDiscreteVelocitySpace Xh Qh div := by
  refine ⟨(fortin (u:X)).property,fun q => ?_⟩
  rw [preserves]
  exact (mem_solenoidalSpace div (u:X)).mp u.property (q:Q)

/-- Original mixed weak tests and approximation hypotheses for the
Stokes lift. The velocity and pressure coordinates of the mixed Ritz
projection belong to X_h and Q_h. The continuous Stokes solve is the
assumed regular Dirichlet solution with arbitrary L² right-hand side.
H² and W¹,⁴ quantities here are used on those regular lifts and their
Fortin images. -/
structure MixedStokesLiftAssumptions (J : H ≃L[ℝ] V) (mass : V →ₗᵢ[ℝ] E)
    (energy : H →ₗᵢ[ℝ] X) (inc : X →L[ℝ] E)
    (Xh : Submodule ℝ X) (Qh : Submodule ℝ Q) (div : X →ₗ[ℝ] Q →ₗ[ℝ] ℝ)
    (grad4 : Seminorm ℝ X) (h C : ℝ) where
  fortin : X → Xh
  liftVelocity : E → X
  liftPressure : E → Q
  ritzVelocity : X → Q → Xh
  ritzPressure : X → Q → Qh
  h2 : E → ℝ
  pressureH1 : Q → ℝ
  w14 : X → ℝ
  energyRange : LinearMap.range energy.toLinearMap = weakDiscreteVelocitySpace Xh Qh div
  commuting : ∀ z, inc (energy z)=mass (J z)
  inverse : ∀ z : Xh, ‖(z:X)‖ ≤ (C/h)*‖inc (z:X)‖
  gradientInverse : ∀ z : Xh, grad4 (z:X) ≤ (C/Real.sqrt h)*‖(z:X)‖
  fortinPressure : ∀ u (q : Qh), div ((fortin u):X) (q:Q)=div u (q:Q)
  fortinOrderOne : ∀ u : X,
    ‖inc (u-(fortin u:X))‖ + h*‖u-(fortin u:X)‖ ≤ C*h*‖u‖
  fortinOrderTwo : ∀ f,
    ‖inc (liftVelocity f-(fortin (liftVelocity f):X))‖ +
      h*‖liftVelocity f-(fortin (liftVelocity f):X)‖ ≤ C*h^2*h2 f
  grad4_le_w14 : ∀ f, grad4 (fortin (liftVelocity f):X) ≤ w14 (fortin (liftVelocity f):X)
  fortinW14 : ∀ f, w14 (fortin (liftVelocity f):X) ≤ C*w14 (liftVelocity f)
  w14_poincare : ∀ f, w14 (liftVelocity f) ≤ C*grad4 (liftVelocity f)
  h2_nonneg : ∀ f, 0 ≤ h2 f
  pressure_nonneg : ∀ p, 0 ≤ pressureH1 p
  regularity : ∀ f, h2 f+pressureH1 (liftPressure f) ≤ C*‖f‖
  continuousMomentum : ∀ f (z : X),
    ⟪liftVelocity f,z⟫-div z (liftPressure f)=⟪f,inc z⟫
  continuousDivergence : ∀ f (q : Q), div (liftVelocity f) q=0
  ritzMomentum : ∀ u p (z : Xh),
    ⟪(ritzVelocity u p:X),(z:X)⟫-div (z:X) (ritzPressure u p:Q)=⟪u,(z:X)⟫-div (z:X) p
  ritzDivergence : ∀ u p (q : Qh), div (ritzVelocity u p:X) (q:Q)=div u (q:Q)
  ritzApproximation : ∀ f,
    ‖inc (liftVelocity f-(ritzVelocity (liftVelocity f) (liftPressure f):X))‖ +
      h*‖liftVelocity f-(ritzVelocity (liftVelocity f) (liftPressure f):X)‖ ≤
      C*h^2*(h2 f+pressureH1 (liftPressure f))
  continuousGN : ∀ f, grad4 (liftVelocity f) ≤ C*Real.sqrt (‖liftVelocity f‖*h2 f)

omit [CompleteSpace H] [CompleteSpace V] [CompleteSpace E] in
private theorem energy_mem_weak_discrete {Xh : Submodule ℝ X} {Qh : Submodule ℝ Q}
    {div : X →ₗ[ℝ] Q →ₗ[ℝ] ℝ} (energy : H →ₗᵢ[ℝ] X)
    (range : LinearMap.range energy.toLinearMap = weakDiscreteVelocitySpace Xh Qh div) (z : H) :
    energy z ∈ weakDiscreteVelocitySpace Xh Qh div := by
  rw [← range]
  exact ⟨z,rfl⟩

omit [CompleteSpace H] [CompleteSpace V] [CompleteSpace E] in
private noncomputable def weakEnergyCoordinates {Xh : Submodule ℝ X} {Qh : Submodule ℝ Q}
    {div : X →ₗ[ℝ] Q →ₗ[ℝ] ℝ} (energy : H →ₗᵢ[ℝ] X)
    (range : LinearMap.range energy.toLinearMap = weakDiscreteVelocitySpace Xh Qh div)
    {u : X} (hu : u ∈ weakDiscreteVelocitySpace Xh Qh div) : H :=
  Classical.choose (LinearMap.mem_range.mp (range.symm ▸ hu))

omit [CompleteSpace H] [CompleteSpace V] [CompleteSpace E] in
private theorem weakEnergyCoordinates_spec {Xh : Submodule ℝ X} {Qh : Submodule ℝ Q}
    {div : X →ₗ[ℝ] Q →ₗ[ℝ] ℝ} (energy : H →ₗᵢ[ℝ] X)
    (range : LinearMap.range energy.toLinearMap = weakDiscreteVelocitySpace Xh Qh div)
    {u : X} (hu : u ∈ weakDiscreteVelocitySpace Xh Qh div) :
    energy (weakEnergyCoordinates energy range hu)=u :=
  Classical.choose_spec (LinearMap.mem_range.mp (range.symm ▸ hu))

variable {J : H ≃L[ℝ] V} {mass : V →ₗᵢ[ℝ] E}
    {energy : H →ₗᵢ[ℝ] X} {inc : X →L[ℝ] E}
    {Xh : Submodule ℝ X} {Qh : Submodule ℝ Q} {div : X →ₗ[ℝ] Q →ₗ[ℝ] ℝ}
    {grad4 : Seminorm ℝ X} {h C : ℝ}

omit [CompleteSpace H] [CompleteSpace V] [CompleteSpace E] in
theorem ritz_preserves_weak_solenoidal
    (data : MixedStokesLiftAssumptions J mass energy inc Xh Qh div grad4 h C) (f : E) :
    (data.ritzVelocity (data.liftVelocity f) (data.liftPressure f):X) ∈
      weakDiscreteVelocitySpace Xh Qh div := by
  refine ⟨(data.ritzVelocity (data.liftVelocity f) (data.liftPressure f)).property,fun q => ?_⟩
  rw [data.ritzDivergence,data.continuousDivergence]

omit [CompleteSpace E] in
/-- Testing the Ritz equation with z_h in V_h eliminates the Ritz
pressure. The continuous pressure stays in the continuous weak
momentum equation until its right-hand side is substituted. -/
theorem mixed_ritz_mass_test
    (data : MixedStokesLiftAssumptions J mass energy inc Xh Qh div grad4 h C)
    (v : V) (z : H) :
    ⟪(data.ritzVelocity (data.liftVelocity (mass (stokesOperator J v)))
        (data.liftPressure (mass (stokesOperator J v))):X),energy z⟫ =
      ⟪stokesOperator J v,J z⟫ := by
  let f := mass (stokesOperator J v)
  have hz := (mem_weakDiscreteVelocitySpace Xh Qh div (energy z)).mp
    (energy_mem_weak_discrete energy data.energyRange z)
  let zh : Xh := ⟨energy z,hz.1⟩
  have weak := data.ritzMomentum (data.liftVelocity f) (data.liftPressure f) zh
  have pressure : div (zh:X) (data.ritzPressure (data.liftVelocity f) (data.liftPressure f):Q)=0 :=
    hz.2 _
  rw [pressure,sub_zero,data.continuousMomentum f (zh:X)] at weak
  change _=⟪stokesOperator J v,J z⟫
  exact weak.trans (by change ⟪f,inc (energy z)⟫=_; rw [data.commuting,mass.inner_map_map])

omit [CompleteSpace E] in
/-- At force A_h v_h the velocity part of the mixed Stokes projection
is exactly v_h, even when V_h is only weakly divergence-free. -/
theorem mixed_stokes_ritz_velocity
    (data : MixedStokesLiftAssumptions J mass energy inc Xh Qh div grad4 h C)
    (v : V) :
    (data.ritzVelocity (data.liftVelocity (mass (stokesOperator J v)))
      (data.liftPressure (mass (stokesOperator J v))):X)=energy (J.symm v) := by
  let f := mass (stokesOperator J v)
  let r := (data.ritzVelocity (data.liftVelocity f) (data.liftPressure f):X)
  have hr := ritz_preserves_weak_solenoidal data f
  let rH := weakEnergyCoordinates energy data.energyRange hr
  have recovers : energy rH=r := weakEnergyCoordinates_spec energy data.energyRange hr
  have eq : rH=J.symm v := by
    apply ext_inner_right ℝ
    intro z
    rw [← energy.inner_map_map rH z,recovers]
    exact (mixed_ritz_mass_test data v z).trans (by
      rw [test_stokesOperator,ContinuousLinearEquiv.symm_apply_apply])
  exact recovers.symm.trans (congrArg energy eq)

omit [CompleteSpace H] in
/-- The L² component of energyProjection is the orthogonal projection
in the ambient mass space, characterized by its orthogonality tests. -/
theorem energy_projection_eq_mass_starProjection (J : H ≃L[ℝ] V)
    (mass : V →ₗᵢ[ℝ] E) [(LinearMap.range mass.toLinearMap).HasOrthogonalProjection] (u : E) :
    (LinearMap.range mass.toLinearMap).starProjection u=mass (J (energyProjection J mass u)) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact ⟨J (energyProjection J mass u),rfl⟩
  · rintro _ ⟨z,rfl⟩
    change ⟪u-mass (J (energyProjection J mass u)),mass z⟫=0
    rw [inner_sub_left,mass.inner_map_map,test_energyProjection,sub_self]

/-- In the exactly divergence-free velocity formulation the Dirichlet
Ritz map obeys the mixed tests with zero discrete pressure. -/
theorem exact_ritz_satisfies_mixed_tests (Xh : Submodule ℝ X)
    (div : X →ₗ[ℝ] Q →ₗ[ℝ] ℝ) (exactly : Xh ≤ solenoidalSpace div)
    (ritz : X → Xh) (ritzEnergy : ∀ u (z : Xh), ⟪(ritz u:X),(z:X)⟫=⟪u,(z:X)⟫) :
    (∀ u p (z : Xh), ⟪(ritz u:X),(z:X)⟫-div (z:X) 0=⟪u,(z:X)⟫-div (z:X) p) ∧
      (∀ u (q : (⊥ : Submodule ℝ Q)),div (ritz u:X) (q:Q)=div u (q:Q)) := by
  constructor
  · intro u p z
    have hp := (mem_solenoidalSpace div (z:X)).mp (exactly z.property) p
    rw [ritzEnergy,map_zero,hp,sub_zero]
  · intro u q
    simp only [(Submodule.mem_bot ℝ).mp q.property,map_zero]

omit [CompleteSpace H] [CompleteSpace V] [CompleteSpace E] in
private noncomputable def mixedFortinCoordinates
    (data : MixedStokesLiftAssumptions J mass energy inc Xh Qh div grad4 h C)
    (z : solenoidalSpace div) : H :=
  weakEnergyCoordinates energy data.energyRange
    (fortin_preserves_weak_solenoidal Xh Qh div data.fortin data.fortinPressure z)

omit [CompleteSpace H] [CompleteSpace V] [CompleteSpace E] in
private theorem mixedFortinCoordinates_spec
    (data : MixedStokesLiftAssumptions J mass energy inc Xh Qh div grad4 h C)
    (z : solenoidalSpace div) : energy (mixedFortinCoordinates data z)=(data.fortin (z:X):X) :=
  weakEnergyCoordinates_spec energy data.energyRange _

omit [CompleteSpace H] [CompleteSpace V] [CompleteSpace E] in
private theorem inverse_on_mass_space
    (data : MixedStokesLiftAssumptions J mass energy inc Xh Qh div grad4 h C) (v : V) :
    energyNorm J v ≤ (C/h)*‖v‖ := by
  let z := J.symm v
  let zh : Xh := ⟨energy z, (mem_weakDiscreteVelocitySpace Xh Qh div _).mp
    (energy_mem_weak_discrete energy data.energyRange z) |>.1⟩
  have p := data.inverse zh
  change ‖energy z‖ ≤ (C/h)*‖inc (energy z)‖ at p
  rwa [energy.norm_map,data.commuting,mass.norm_map,ContinuousLinearEquiv.apply_symm_apply] at p

omit [CompleteSpace H] [CompleteSpace V] [CompleteSpace E] in
private theorem fortin_first_order
    (data : MixedStokesLiftAssumptions J mass energy inc Xh Qh div grad4 h C)
    (hh : 0 < h) (z : solenoidalSpace div) :
    ‖inc (z:X)-mass (J (mixedFortinCoordinates data z))‖ ≤ C*h*‖(z:X)‖ ∧
      ‖mixedFortinCoordinates data z‖ ≤ (1+C)*‖(z:X)‖ := by
  have p := data.fortinOrderOne (z:X)
  have l2 : ‖inc ((z:X)-(data.fortin (z:X):X))‖ ≤ C*h*‖(z:X)‖ :=
    le_trans (le_add_of_nonneg_right (mul_nonneg hh.le (norm_nonneg _))) p
  have grad : ‖(z:X)-(data.fortin (z:X):X)‖ ≤ C*‖(z:X)‖ := by
    apply le_of_mul_le_mul_left _ hh
    linarith only [p,norm_nonneg (inc ((z:X)-(data.fortin (z:X):X)))]
  constructor
  · rw [← data.commuting,mixedFortinCoordinates_spec,← map_sub]
    exact l2
  · rw [← energy.norm_map,mixedFortinCoordinates_spec]
    have q := dist_triangle (data.fortin (z:X):X) (z:X) 0
    simp only [dist_eq_norm,sub_zero,norm_sub_rev (data.fortin (z:X):X) (z:X)] at q
    linarith only [q,grad]

noncomputable def mixedLiftConstant (C : ℝ) : ℝ := 1+C+C^2

theorem mixed_lift_constant_ge_one (C : ℝ) (hC : 0 ≤ C) : 1 ≤ mixedLiftConstant C := by
  unfold mixedLiftConstant
  linarith [sq_nonneg C]

omit [CompleteSpace H] in
/-- Equation (Ph-stable) for the L² projection of a continuous
solenoidal initial datum. Only the first-order Fortin estimate and the
discrete inverse estimate enter. -/
theorem mixed_initial_energy_projection
    (data : MixedStokesLiftAssumptions J mass energy inc Xh Qh div grad4 h C)
    (hh : 0 < h) (hC : 0 ≤ C) (u : solenoidalSpace div) :
    ‖energyProjection J mass (inc (u:X))‖ ≤ (1+C)*(1+(1+C))*‖(u:X)‖ := by
  let K := 1+C
  have cK : C ≤ K := by dsimp [K]; linarith
  have k0 : 0 ≤ K := by dsimp [K]; positivity
  have m := fortin_first_order data hh u
  have inv v : energyNorm J v ≤ (K/h)*‖v‖ := (inverse_on_mass_space data v).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right cK hh.le) (norm_nonneg _))
  exact projection_energy_stable J mass _ (mixedFortinCoordinates data u) _ h K hh k0 inv
    (m.1.trans (by nlinarith only [mul_le_mul_of_nonneg_right cK (mul_nonneg hh.le (norm_nonneg (u:X)))]))
    m.2

private theorem energy_error_of_full_approximation {e₀ e₁ h C K : ℝ} (hh : 0 < h)
    (massError : 0 ≤ e₀) (estimate : e₀+h*e₁ ≤ C*h^2*K) : e₁ ≤ C*h*K := by
  apply le_of_mul_le_mul_left _ hh
  linarith only [massError,estimate]

set_option maxHeartbeats 900000 in
/-- Supply the Stokes-lifting estimates from the raw mixed weak tests
and original Fortin/Stokes approximation bounds. All constants depend
only on the uniform input C. -/
noncomputable def mixedStokesLiftData
    (data : MixedStokesLiftAssumptions J mass energy inc Xh Qh div grad4 h C)
    (hh : 0 < h) (hC : 1 ≤ C) :
    StokesLiftData J mass energy inc (solenoidalSpace div) grad4 h (mixedLiftConstant C) := by
  let D := mixedLiftConstant C
  have c0 := zero_le_one.trans hC
  have cD : C ≤ D := by dsimp [D,mixedLiftConstant]; linarith only [sq_nonneg C]
  have cD₁ : 1+C ≤ D := by dsimp [D,mixedLiftConstant]; linarith only [sq_nonneg C]
  have cD₂ : C^2 ≤ D := by dsimp [D,mixedLiftConstant]; linarith only [c0]
  let force := fun v => mass (stokesOperator J v)
  let lift := fun v => (⟨data.liftVelocity (force v),
    (mem_solenoidalSpace div _).mpr (data.continuousDivergence (force v))⟩ : solenoidalSpace div)
  let F := mixedFortinCoordinates data
  refine
    { fortin := F
      lift := lift
      projection := J.symm
      h2 := fun v => data.h2 (force v)
      pressureH1 := fun v => data.pressureH1 (data.liftPressure (force v))
      commuting := data.commuting
      inverse := fun v => (inverse_on_mass_space data v).trans
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right cD hh.le) (norm_nonneg v))
      gradientInverse := ?_
      fortinL2 := ?_
      fortinH1 := ?_
      fortinOrderTwo := ?_
      fortinW14 := ?_
      regularity := ?_
      pressure_nonneg := fun _ => data.pressure_nonneg _
      continuousTest := ?_
      mixedProjectionTest := ?_
      stokesApprox := ?_
      continuousGN := ?_ }
  · intro v
    let vh : Xh := ⟨energy v,(mem_weakDiscreteVelocitySpace Xh Qh div _).mp
      (energy_mem_weak_discrete energy data.energyRange v) |>.1⟩
    have p := data.gradientInverse vh
    change grad4 (energy v) ≤ (C/Real.sqrt h)*‖energy v‖ at p
    rw [energy.norm_map] at p
    exact p.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right cD (Real.sqrt_nonneg h)) (norm_nonneg _))
  · intro z
    exact (fortin_first_order data hh z).1.trans (by
      linarith only [mul_le_mul_of_nonneg_right cD (mul_nonneg hh.le (norm_nonneg (z:X)))])
  · intro z
    exact (fortin_first_order data hh z).2.trans (mul_le_mul_of_nonneg_right cD₁ (norm_nonneg _))
  · intro v
    rw [show energy (F (lift v))=(data.fortin (data.liftVelocity (force v)):X) from
      mixedFortinCoordinates_spec data (lift v)]
    have p := energy_error_of_full_approximation hh (norm_nonneg _) (data.fortinOrderTwo (force v))
    exact p.trans (by
      linarith only [mul_le_mul_of_nonneg_right cD (mul_nonneg hh.le (data.h2_nonneg (force v)))])
  · intro v
    rw [show energy (F (lift v))=(data.fortin (data.liftVelocity (force v)):X) from
      mixedFortinCoordinates_spec data (lift v)]
    have p := (data.grad4_le_w14 (force v)).trans ((data.fortinW14 (force v)).trans
      (mul_le_mul_of_nonneg_left (data.w14_poincare (force v)) c0))
    exact p.trans (by
      linarith only [mul_le_mul_of_nonneg_right cD₂ (apply_nonneg grad4 (lift v:X))])
  · intro v
    have p := data.regularity (force v)
    rw [show force v=mass (stokesOperator J v) from rfl,mass.norm_map] at p
    exact p.trans (mul_le_mul_of_nonneg_right cD (norm_nonneg _))
  · intro v
    have p := data.continuousMomentum (force v) (lift v:X)
    rw [data.continuousDivergence (force v) (data.liftPressure (force v)),sub_zero,
      real_inner_self_eq_norm_sq] at p
    exact p
  · intro v z
    rw [test_stokesOperator,ContinuousLinearEquiv.symm_apply_apply]
  · intro v
    have p := energy_error_of_full_approximation hh (norm_nonneg _)
      (data.ritzApproximation (force v))
    rw [show _ = energy (J.symm v) from mixed_stokes_ritz_velocity data v] at p
    exact p.trans (by
      have u := add_nonneg (data.h2_nonneg (force v))
        (data.pressure_nonneg (data.liftPressure (force v)))
      linarith only [mul_le_mul_of_nonneg_right cD (mul_nonneg hh.le u)])
  · intro v
    exact (data.continuousGN (force v)).trans (mul_le_mul_of_nonneg_right cD (Real.sqrt_nonneg _))

end CNSAV
