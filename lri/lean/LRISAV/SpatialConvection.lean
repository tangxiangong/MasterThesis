import LRISAV.GalerkinTime
import LRISAV.SpatialAssembly
import LRISAV.Complexification
import LRISAV.FiniteElementGeometry
import Mathlib.Analysis.Calculus.DSlope

/-! The actual Galerkin force and Stokes filter in the ambient spatial
error equation. -/

namespace LRISAV.FiniteElement

open Set MeasureTheory
open scoped RealInnerProductSpace

set_option synthInstance.maxHeartbeats 200000

noncomputable section

variable {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

variable (J : V →L[ℝ] H) (K : Submodule ℝ V) [FiniteDimensional ℝ K]
  (hJ : Function.Injective J)

local instance : NormedRing (massSpace J K →L[ℝ] massSpace J K) :=
  ContinuousLinearMap.toNormedRing

/-- The Stokes filter acting on ambient forcing: orthogonally project to the
mass velocity space, apply the Galerkin exponential, and include the result. -/
noncomputable def ambientGalerkinFlow (t : ℝ) : H →L[ℝ] H :=
  (massSpace J K).subtypeL.comp
    ((NormedSpace.exp ℝ ((-t) • massStokes J K hJ)).comp (massSpace J K).orthogonalProjection)

/-- The lifted Galerkin Stokes generator applied after the heat step. -/
noncomputable def ambientGalerkinGraph (t : ℝ) : H →L[ℝ] H :=
  (massSpace J K).subtypeL.comp ((massStokes J K hJ).comp
    ((NormedSpace.exp ℝ ((-t) • massStokes J K hJ)).comp (massSpace J K).orthogonalProjection))

omit [CompleteSpace V] [CompleteSpace H] in
/-- At zero time the ambient Galerkin filter is the mass projection. -/
theorem ambient_galerkin_flow_zero :
    ambientGalerkinFlow J K hJ 0 = (massSpace J K).starProjection := by
  apply ContinuousLinearMap.ext
  intro z
  unfold ambientGalerkinFlow
  rw [neg_zero, zero_smul, NormedSpace.exp_zero]
  rfl

omit [CompleteSpace H] in
private theorem lifted_exp_continuous {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [CompleteSpace S] (P : H →L[ℝ] S) (incl : S →L[ℝ] H) (A : S →L[ℝ] S) :
    Continuous (fun t : ℝ => incl.comp ((NormedSpace.exp ℝ ((-t) • A)).comp P)) := by
  have hExp : Continuous (fun t : ℝ => NormedSpace.exp ℝ ((-t) • A)) :=
    (NormedSpace.exp_continuous (𝕂 := ℝ)).comp (continuous_id.neg.smul continuous_const)
  exact continuous_const.clm_comp (hExp.clm_comp continuous_const)

omit [CompleteSpace V] [CompleteSpace H] in
set_option maxHeartbeats 1000000 in
/-- The lifted finite-dimensional Galerkin filter is continuous in time
in the ambient operator norm, including at time zero. -/
theorem ambient_galerkin_flow_continuous : Continuous (ambientGalerkinFlow J K hJ) := by
  exact lifted_exp_continuous (massSpace J K).orthogonalProjection
    (massSpace J K).subtypeL (massStokes J K hJ)

private theorem lift_mild_galerkin {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [CompleteSpace S] (P : H →L[ℝ] S) (incl : S →L[ℝ] H)
    (A : S →L[ℝ] S) (U : ℝ → S) (f : ℝ → H) (u₀ : H) {t : ℝ} (ht : 0 ≤ t)
    (hU₀ : U 0 = P u₀) (hf : ContinuousOn f (Icc 0 t))
    (hU : ∀ s ∈ Icc 0 t, HasDerivWithinAt U (-A (U s) - P (f s)) (Icc 0 t) s) :
    incl (U t) = incl (NormedSpace.exp ℝ ((-t) • A) (P u₀)) -
      ∫ s in (0 : ℝ)..t, incl (NormedSpace.exp ℝ ((-(t - s)) • A) (P (f s))) := by
  let E := fun s : ℝ => NormedSpace.exp ℝ ((s - t) • A)
  have hPf : ContinuousOn (fun s => P (f s)) (Icc 0 t) := P.continuous.comp_continuousOn hf
  have hE : Continuous E :=
    (NormedSpace.exp_continuous (𝕂 := ℝ)).comp ((continuous_id.sub continuous_const).smul continuous_const)
  have hint : IntervalIntegrable (fun s => E s (P (f s))) volume 0 t :=
    (hE.continuousOn.clm_apply hPf).intervalIntegrable_of_Icc ht
  have h := mild_galerkin A (fun s => P (f s)) U ht hPf hU
  rw [zero_sub, hU₀] at h
  have hl := congrArg incl h
  rw [map_sub, ← incl.intervalIntegral_comp_comm hint] at hl
  refine hl.trans ?_
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  simp only [E, neg_sub]

omit [CompleteSpace V] in
set_option maxHeartbeats 1000000 in
/-- Variation of constants on the actual Galerkin mass space, expressed in
the ambient Hilbert space. The ambient convection load is projected by
the filter, as in the semidiscrete equation. -/
theorem ambient_galerkin_mild (raw : massSpace J K →L[ℝ] massSpace J K →L[ℝ] H)
    (U : ℝ → massSpace J K) (u₀ : H) {T t : ℝ} (ht : t ∈ Icc 0 T)
    (hU₀ : U 0 = (massSpace J K).orthogonalProjection u₀)
    (hU : ∀ s ∈ Icc 0 T, HasDerivWithinAt U
      (galerkinField (massStokes J K hJ) (projectedConvection J K raw) (U s)) (Icc 0 T) s) :
    (U t : H) =
      ambientGalerkinFlow J K hJ t ((massSpace J K).orthogonalProjection u₀ : H)
        - ∫ s in (0 : ℝ)..t, ambientGalerkinFlow J K hJ (t - s) (raw (U s) (U s)) := by
  let S := massSpace J K
  let A := massStokes J K hJ
  let P := S.orthogonalProjection
  let f := fun s => raw (U s) (U s)
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have huc : ContinuousOn U (Icc 0 t) := fun s hs => (hU s (hsub hs)).continuousWithinAt.mono hsub
  have hfc : ContinuousOn f (Icc 0 t) := by dsimp only [f]; fun_prop
  have h := lift_mild_galerkin P S.subtypeL A U f u₀ ht.1 hU₀ hfc
    (fun s hs => (hU s (hsub hs)).mono hsub)
  change (U t : H) =
      S.subtypeL (NormedSpace.exp ℝ ((-t) • A) (P (P u₀ : H))) -
        ∫ s in (0 : ℝ)..t, S.subtypeL (NormedSpace.exp ℝ ((-(t - s)) • A) (P (f s)))
  have hP : P (P u₀ : H) = P u₀ := S.orthogonalProjection_mem_subspace_eq_self (P u₀)
  rw [hP]
  exact h

omit [CompleteSpace V] [CompleteSpace H] in
/-- Coercivity of the Galerkin Stokes matrix in the ambient mass norm.
The coefficient uses only the operator norm of the energy-to-mass embedding. -/
theorem mass_stokes_coercivity (z : massSpace J K) :
    (1 + ‖J‖ ^ 2)⁻¹ * ‖z‖ ^ 2 ≤ ⟪massStokes J K hJ z, z⟫ := by
  let D := energyCoordinate J K hJ
  have h := pow_le_pow_left₀ (norm_nonneg _) (J.le_opNorm (D z : V)) 2
  rw [energyCoordinate_coe, mul_pow] at h
  change ‖(z : H)‖ ^ 2 ≤ ‖J‖ ^ 2 * ‖D z‖ ^ 2 at h
  rw [massStokes_inner_self, ← div_eq_inv_mul]
  apply (div_le_iff₀ (by positivity)).mpr
  change ‖(z : H)‖ ^ 2 ≤ ‖D z‖ ^ 2 * (1 + ‖J‖ ^ 2)
  nlinarith only [h, sq_nonneg ‖D z‖]

omit [CompleteSpace V] [CompleteSpace H] in
private theorem ambient_force_pairing
    (c : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (q : V → ℝ)
    {C : ℝ} (hskew : ∀ a b z, c a b z = -c a z b)
    (raw : massSpace J K →L[ℝ] massSpace J K →L[ℝ] H)
    (uh : massSpace J K) (u : V) (f : H)
    (holderFirst : ∀ b z, |c u b z| ≤ C * q u * ‖b‖ * ‖J z‖)
    (holderLast : ∀ a b, |c a b (energyCoordinate J K hJ uh)| ≤
      C * ‖J a‖ * ‖b‖ * q (energyCoordinate J K hJ uh))
    (hRaw : ∀ z : massSpace J K, ⟪raw uh uh, (z : H)⟫ =
      c (energyCoordinate J K hJ uh) (energyCoordinate J K hJ uh) (energyCoordinate J K hJ z))
    (hForce : ∀ z : massSpace J K, ⟪f, (z : H)⟫ = c u u (energyCoordinate J K hJ z))
    (z : massSpace J K) :
    |⟪(massSpace J K).orthogonalProjection (raw uh uh - f), z⟫| ≤
      (C * (q (energyCoordinate J K hJ uh) + q u) * ‖(uh : H) - J u‖)
        * ‖energyCoordinate J K hJ z‖ := by
  let y : V := energyCoordinate J K hJ uh
  let χ : V := energyCoordinate J K hJ z
  have hPair : c y y χ - c u u χ = c (y - u) y χ + c u (y - u) χ := by
    simp only [map_sub, LinearMap.sub_apply]
    abel
  rw [(massSpace J K).inner_orthogonalProjection_eq_of_mem_right, inner_sub_left, hRaw, hForce]
  change |c y y χ - c u u χ| ≤ _
  rw [hPair, hskew (y - u) y, hskew u (y - u)]
  calc
    _ ≤ |-(c (y - u) χ y)| + |-(c u χ (y - u))| := abs_add_le _ _
    _ ≤ C * ‖J (y - u)‖ * ‖χ‖ * q y + C * q u * ‖χ‖ * ‖J (y - u)‖ := by
      rw [abs_neg, abs_neg]
      exact add_le_add (holderLast _ _) (holderFirst _ _)
    _ = _ := by
      change _ = (C * (q y + q u) * ‖(uh : H) - J u‖) * ‖χ‖
      rw [map_sub, show J y = (uh : H) from energyCoordinate_coe J K hJ uh]
      ring

omit [CompleteSpace V] [CompleteSpace H] in
/-- Smoothing of the difference between the actual Galerkin and exact
convection loads. The common trilinear weak form and skew identity place
the derivative on the smoothed test velocity. Thus only the physical
velocity difference and supremum bounds on the two velocities occur. -/
theorem ambient_convection_smoothing
    (c : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (q : V → ℝ)
    {C t : ℝ} (hC : 0 ≤ C) (ht : 0 < t)
    (hskew : ∀ a b z, c a b z = -c a z b)
    (raw : massSpace J K →L[ℝ] massSpace J K →L[ℝ] H)
    (uh : massSpace J K) (u : V) (f : H)
    (hSupSum : 0 ≤ q (energyCoordinate J K hJ uh) + q u)
    (holderFirst : ∀ b z, |c u b z| ≤ C * q u * ‖b‖ * ‖J z‖)
    (holderLast : ∀ a b, |c a b (energyCoordinate J K hJ uh)| ≤
      C * ‖J a‖ * ‖b‖ * q (energyCoordinate J K hJ uh))
    (hRaw : ∀ z : massSpace J K, ⟪raw uh uh, (z : H)⟫ =
      c (energyCoordinate J K hJ uh) (energyCoordinate J K hJ uh) (energyCoordinate J K hJ z))
    (hForce : ∀ z : massSpace J K, ⟪f, (z : H)⟫ = c u u (energyCoordinate J K hJ z)) :
    ‖ambientGalerkinFlow J K hJ t (raw uh uh - f)‖ ≤
      C * (q (energyCoordinate J K hJ uh) + q u) *
        (t ^ (-(1 / 2 : ℝ)) * ‖(uh : H) - J u‖) := by
  let A := massStokes J K hJ
  let D := energyCoordinate J K hJ
  let P := (massSpace J K).orthogonalProjection
  let F := P (raw uh uh - f)
  let M := C * (q (D uh) + q u) * ‖(uh : H) - J u‖
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg hC hSupSum) (norm_nonneg _)
  have hlower : 0 < (1 + ‖J‖ ^ 2)⁻¹ := by positivity
  obtain ⟨b, μ, hμ, heq⟩ := symmetric_generator_coordinates A.toLinearMap
    (massStokes_symmetric J K hJ) (mass_stokes_coercivity J K hJ)
  have hμpos (i) : 0 < μ i := hlower.trans_le (hμ i)
  have hSpec : A = spectralOperator b μ := by
    apply ContinuousLinearMap.ext
    intro z
    exact (heq z).trans (spectralOperator_apply b μ z).symm
  let E := spectralFlow b μ t
  have hE : E = NormedSpace.exp ℝ ((-t) • A) := by
    dsimp only [E]
    rw [diagonalHeat_eq_exp, ← hSpec]
  have hsymm (x y : massSpace J K) : ⟪E x, y⟫ = ⟪x, E y⟫ :=
    spectral_operator_symmetric b (fun i => Real.exp (-(t * μ i))) x y
  have hsmooth (x : massSpace J K) :
      ‖D (E x)‖ ≤ t ^ (-(1 / 2 : ℝ)) * ‖x‖ := by
    have h := spectral_gradient_smoothing b μ D x (ν := 1) (by norm_num) ht hμpos fun a => by
      rw [← heq a]
      simpa only [one_mul] using massStokes_inner_self J K hJ a
    simpa only [Real.sqrt_one, inv_one, one_mul] using h
  have htest (x : massSpace J K) : |⟪F, E x⟫| ≤ M * ‖D (E x)‖ :=
    ambient_force_pairing J K hJ c q hskew raw uh u f holderFirst holderLast hRaw hForce (E x)
  have hbound := smoothed_convection_from_tests E.toLinearMap D F hM
    (Real.rpow_nonneg ht.le _) hsymm htest hsmooth
  change ‖E F‖ ≤ _ at hbound
  change ‖NormedSpace.exp ℝ ((-t) • A) F‖ ≤ _
  rw [← hE]
  exact hbound.trans_eq (by dsimp [M]; ring)

/-- A differentiable real spectral multiplier acts on an inverse Stokes
eigenvector by evaluating the multiplier at its eigenvalue. -/
theorem real_cfc_eigen {ι : Type*} (b : HilbertBasis ι ℝ H)
    (A : H →L[ℝ] H) (hA : A.IsPositive) (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    {lam : ℝ} {u : H} (hu : A u = lam • u) :
    realOperatorCfc b f A u = f lam • u := by
  let Aℂ := complexifyOperator b A
  let g := dslope f lam
  let e := hilbertRealInclusion b
  have hself : IsSelfAdjoint Aℂ := (complexifyOperator_positive b hA).isSelfAdjoint
  have hg : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x = lam
    · subst x
      exact continuousAt_dslope_same.mpr (hf lam)
    · exact (continuousAt_dslope_of_ne hx).mpr (hf x).continuousAt
  have hg₀ : Continuous (fun x : ℝ => x - lam) := continuous_id.sub continuous_const
  have hfac (x : ℝ) : f x - f lam = g x * (x - lam) := by
    rw [mul_comm]
    exact (sub_smul_dslope f lam x).symm
  have hC :
      cfc f Aℂ - algebraMap ℝ _ (f lam) =
        cfc g Aℂ * (Aℂ - algebraMap ℝ _ lam) := by
    calc
      _ = cfc (fun x => f x - f lam) Aℂ := by
        rw [cfc_sub f (fun _ => f lam) Aℂ hf.continuous.continuousOn continuousOn_const,
          cfc_const _ _ hself]
      _ = cfc (fun x => g x * (x - lam)) Aℂ := cfc_congr fun x _ => hfac x
      _ = cfc g Aℂ * cfc (fun x => x - lam) Aℂ :=
        cfc_mul g _ Aℂ hg.continuousOn hg₀.continuousOn
      _ = _ := by
        rw [cfc_sub (fun x : ℝ => x) (fun _ => lam) Aℂ continuous_id.continuousOn continuousOn_const,
          cfc_id' ℝ Aℂ hself, cfc_const _ _ hself]
  have hz : (Aℂ - algebraMap ℝ _ lam) (e u) = 0 := by
    rw [ContinuousLinearMap.sub_apply]
    change complexifyOperator b A (hilbertRealInclusion b u) - _ = _
    rw [complexifyOperator_inclusion, hu, map_smul, Algebra.algebraMap_eq_smul_one]
    change lam • e u - lam • e u = 0
    exact sub_self _
  have h := congrArg (fun O => O (e u)) hC
  dsimp only [] at h
  rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply, hz, map_zero,
    sub_eq_zero, Algebra.algebraMap_eq_smul_one] at h
  have heq : e (realOperatorCfc b f A u) = e (f lam • u) := by
    rw [show e (realOperatorCfc b f A u) =
        complexifyOperator b (realOperatorCfc b f A) (e u) by
      exact (complexifyOperator_inclusion b _ u).symm,
      complexify_realOperatorCfc, map_smul]
    simpa only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply] using h
  apply sub_eq_zero.mp
  have hn : ‖e (realOperatorCfc b f A u - f lam • u)‖ = 0 := by
    rw [map_sub, heq, sub_self, norm_zero]
  exact norm_eq_zero.mp (by simpa only [e, hilbertRealInclusion_norm] using hn)

/-- The extended inverse-heat multiplier is differentiable in its spectral variable. -/
theorem inverse_heat_differentiable (t : ℝ) : Differentiable ℝ (inverseHeat t) := by
  exact (expNegInvGlue.contDiff (n := 1)).differentiable (by norm_num) |>.comp
    (differentiable_id.div_const t)

private theorem inverse_graph_differentiable {t : ℝ} (ht : 0 < t) :
    Differentiable ℝ (inverseHeatGraph t) := by
  have hg : Differentiable ℝ (fun y : ℝ => y⁻¹ * expNegInvGlue y) := by
    simpa using (expNegInvGlue.contDiff_polynomial_eval_inv_mul (n := 1) Polynomial.X).differentiable
      (by norm_num)
  have h := (hg.comp (differentiable_id.div_const t)).div_const t
  convert h using 1
  funext x
  simp [inverseHeatGraph, inverseHeat, div_eq_mul_inv, mul_inv_rev, ht.ne',
    mul_comm, mul_left_comm]

omit [CompleteSpace V] [CompleteSpace H] [FiniteDimensional ℝ K] in
private theorem spectral_basis_action {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ (massSpace J K)) (m : ι → ℝ) (i : ι) :
    spectralOperator b m (b i) = m i • b i := by
  apply b.repr.injective
  apply PiLp.ext
  intro k
  rw [spectralOperator_apply, multiplier_repr, map_smul, b.repr_self]
  simp only [PiLp.smul_apply, EuclideanSpace.single_apply, smul_eq_mul]
  split_ifs with h
  · simp [h]
  · simp

private theorem lifted_cfc_from_basis {ι κ : Type*} [Fintype κ]
    (b : HilbertBasis ι ℝ H) (a : OrthonormalBasis κ ℝ (massSpace J K)) (μ : κ → ℝ)
    (D : massSpace J K →L[ℝ] massSpace J K)
    (heig : ∀ i, massStokes J K hJ (a i) = μ i • a i)
    (hμ : ∀ i, 0 < μ i)
    (f : ℝ → ℝ) (hf : Differentiable ℝ f) (hf₀ : f 0 = 0)
    (hD : ∀ i, D (a i) = f ((μ i)⁻¹) • a i) :
    (massSpace J K).subtypeL.comp (D.comp (massSpace J K).orthogonalProjection) =
      realOperatorCfc b f (discreteInverse J K) := by
  let S := massSpace J K
  let P := S.orthogonalProjection
  let Q := S.subtypeL.comp (D.comp P)
  let Inv := discreteInverse J K
  let Cfc := realOperatorCfc b f Inv
  have hInv := (variational_inverses_positive J K).2
  have hInvAct (i : κ) : Inv (a i : H) = (μ i)⁻¹ • (a i : H) := by
    have h := discrete_inverse_on_stokes J K hJ (a i)
    rw [heig] at h
    change Inv (μ i • (a i : H)) = (a i : H) at h
    rw [map_smul] at h
    calc
      Inv (a i : H) = (μ i)⁻¹ • (μ i • Inv (a i : H)) := by
        rw [smul_smul, inv_mul_cancel₀ (hμ i).ne', one_smul]
      _ = _ := by rw [h]
  have hOnBasis (i : κ) : Q (a i : H) = Cfc (a i : H) := by
    have hCfc := real_cfc_eigen b Inv hInv f hf (hInvAct i)
    change Q (a i : H) = _
    rw [hCfc]
    change S.subtypeL (D (S.orthogonalProjection (a i : H))) = _
    rw [Submodule.orthogonalProjection_mem_subspace_eq_self, hD, map_smul]
    rfl
  have hOnMass : Q.toLinearMap.comp S.subtype = Cfc.toLinearMap.comp S.subtype := by
    apply a.toBasis.ext
    exact hOnBasis
  have hInto (z : H) : Inv z ∈ S := ⟨K.orthogonalProjection (J.adjoint z), rfl⟩
  have hInvOff (x : H) (hx : P x = 0) : Inv x = 0 := by
    apply ext_inner_right ℝ
    intro z
    let w : S := ⟨Inv z, hInto z⟩
    calc
      ⟪Inv x, z⟫ = ⟪x, Inv z⟫ := hInv.toLinearMap.isSymmetric x z
      _ = ⟪P x, w⟫ := (S.inner_orthogonalProjection_eq_of_mem_right w x).symm
      _ = ⟪(0 : H), z⟫ := by simp [hx]
  have hOff (x : H) (hx : P x = 0) : Q x = Cfc x := by
    have hi : Inv x = (0 : ℝ) • x := by simpa using hInvOff x hx
    have hCfc := real_cfc_eigen b Inv hInv f hf hi
    rw [hf₀, zero_smul] at hCfc
    rw [hCfc]
    change S.subtypeL (D (P x)) = 0
    rw [hx, map_zero, map_zero]
  apply ContinuousLinearMap.ext
  intro x
  let w := P x
  let z := x - (w : H)
  have hz : P z = 0 := by
    dsimp only [z]
    rw [map_sub]
    change P x - S.orthogonalProjection (w : H) = 0
    rw [Submodule.orthogonalProjection_mem_subspace_eq_self]
    exact sub_self _
  have h := LinearMap.congr_fun hOnMass w
  change Q (w : H) = Cfc (w : H) at h
  change Q x = Cfc x
  rw [show x = (w : H) + z by dsimp [z]; abel, map_add, map_add, h, hOff z hz]

set_option maxHeartbeats 1000000 in
/-- The lifted exponential is exactly the inverse-spectrum heat filter.
Both operators act by the same multiplier on the positive Galerkin
eigenvalues and vanish on the orthogonal complement for positive time. -/
theorem ambient_galerkin_flow_eq_cfc {ι : Type*} (b : HilbertBasis ι ℝ H)
    {t : ℝ} (ht : 0 < t) :
    ambientGalerkinFlow J K hJ t = realOperatorCfc b (inverseHeat t) (discreteInverse J K) := by
  let A := massStokes J K hJ
  let E := NormedSpace.exp ℝ ((-t) • A)
  have hlower : 0 < (1 + ‖J‖ ^ 2)⁻¹ := by positivity
  obtain ⟨a, μ, hμ, heq⟩ := symmetric_generator_coordinates A.toLinearMap
    (massStokes_symmetric J K hJ) (mass_stokes_coercivity J K hJ)
  have hμpos (i) : 0 < μ i := hlower.trans_le (hμ i)
  have hSpec : A = spectralOperator a μ :=
    ContinuousLinearMap.ext fun z => (heq z).trans (spectralOperator_apply a μ z).symm
  have hEig (i) : A (a i) = μ i • a i := by
    rw [hSpec]
    exact spectral_basis_action J K a μ i
  have hE : E = spectralFlow a μ t := by
    dsimp only [E]
    rw [diagonalHeat_eq_exp, ← hSpec]
  change (massSpace J K).subtypeL.comp (E.comp (massSpace J K).orthogonalProjection) = _
  refine lifted_cfc_from_basis J K hJ b a μ E hEig hμpos _ (inverse_heat_differentiable t)
    (by simp [inverseHeat]) ?_
  intro i
  rw [hE, (inverse_heat_values ht (inv_pos.mpr (hμpos i))).1, div_inv_eq_mul]
  simpa only [spectralFlow, neg_mul] using
    spectral_basis_action J K a (fun k => Real.exp (-(t * μ k))) i

set_option maxHeartbeats 1000000 in
/-- The lifted generator-applied exponential is exactly the graph
multiplier of the inverse, including its zero value on the complement. -/
theorem ambient_galerkin_graph_eq_cfc {ι : Type*} (b : HilbertBasis ι ℝ H)
    {t : ℝ} (ht : 0 < t) :
    ambientGalerkinGraph J K hJ t = realOperatorCfc b (inverseHeatGraph t) (discreteInverse J K) := by
  let A := massStokes J K hJ
  let E := NormedSpace.exp ℝ ((-t) • A)
  have hlower : 0 < (1 + ‖J‖ ^ 2)⁻¹ := by positivity
  obtain ⟨a, μ, hμ, heq⟩ := symmetric_generator_coordinates A.toLinearMap
    (massStokes_symmetric J K hJ) (mass_stokes_coercivity J K hJ)
  have hμpos (i) : 0 < μ i := hlower.trans_le (hμ i)
  have hSpec : A = spectralOperator a μ :=
    ContinuousLinearMap.ext fun z => (heq z).trans (spectralOperator_apply a μ z).symm
  have hEig (i) : A (a i) = μ i • a i := by
    rw [hSpec]
    exact spectral_basis_action J K a μ i
  have hE : E = spectralFlow a μ t := by
    dsimp only [E]
    rw [diagonalHeat_eq_exp, ← hSpec]
  change (massSpace J K).subtypeL.comp ((A.comp E).comp (massSpace J K).orthogonalProjection) = _
  refine lifted_cfc_from_basis J K hJ b a μ (A.comp E) hEig hμpos _
    (inverse_graph_differentiable ht) (by simp [inverseHeatGraph]) ?_
  intro i
  have he : E (a i) = Real.exp (-(t * μ i)) • a i := by
    rw [hE]
    exact spectral_basis_action J K a (fun k => Real.exp (-(t * μ k))) i
  rw [ContinuousLinearMap.comp_apply, he, map_smul, hEig, smul_smul,
    (inverse_heat_values ht (inv_pos.mpr (hμpos i))).2.1, div_inv_eq_mul, inv_inv, mul_comm]
  rw [neg_mul]

/-- The ambient Galerkin heat step is contractive at every nonnegative time. -/
theorem ambient_galerkin_flow_contraction {ι : Type*} (b : HilbertBasis ι ℝ H)
    {t : ℝ} (ht : 0 ≤ t) : ‖ambientGalerkinFlow J K hJ t‖ ≤ 1 := by
  rcases ht.eq_or_lt with hz | hpos
  · subst t
    rw [ambient_galerkin_flow_zero]
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    simpa only [one_mul] using (massSpace J K).norm_starProjection_apply_le z
  · rw [ambient_galerkin_flow_eq_cfc J K hJ b hpos]
    exact real_inverse_stokes_filter_contraction b hpos (variational_inverses_positive J K).2

end

end LRISAV.FiniteElement
