import LRISAV.FiniteElementGeometry
import LRISAV.FiniteElementTime
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! Physical homogeneous Dirichlet data for the variational Stokes operator. -/

namespace LRISAV.FiniteElement

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal RealInnerProductSpace Topology

/-- Euclidean coordinates for the planar domain and its velocity fields. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The physical velocity mass space, with Lebesgue measure restricted to
the specified planar domain. -/
noncomputable abbrev VelocityL2 (Ω : Set Plane) := Lp Plane 2 (volume.restrict Ω)

/-- Smooth vector-valued tests with compact support contained in the domain. -/
structure DirichletTest (Ω : Set Plane) where
  /-- The test field on the ambient plane. -/
  field : Plane → Plane
  /-- The ambient field is smooth. -/
  smooth : ContDiff ℝ ∞ field
  /-- The field has compact support. -/
  compact : HasCompactSupport field
  /-- Its topological support stays inside the domain. -/
  interior_support : tsupport field ⊆ Ω

/-- A smooth test supported inside a neighborhood can take any prescribed
vector value at the point. In particular, interior tests can be nonzero. -/
theorem DirichletTest.exists_field_eq {Ω : Set Plane} {x : Plane} (hx : Ω ∈ 𝓝 x) (v : Plane) :
    ∃ φ : DirichletTest Ω, φ.field x = v := by
  obtain ⟨f, hfΩ, hfcompact, hfsmooth, _, hfx⟩ := exists_smooth_tsupport_subset hx
  refine ⟨⟨fun y => f y • v, hfsmooth.smul contDiff_const, hfcompact.smul_right,
    (tsupport_smul_subset_left f (fun _ => v)).trans hfΩ⟩, ?_⟩
  change f x • v = v
  rw [hfx, one_smul]

private noncomputable def DirichletTest.mass {Ω : Set Plane} (φ : DirichletTest Ω) :
    VelocityL2 Ω :=
  (φ.smooth.continuous.memLp_of_hasCompactSupport (μ := volume.restrict Ω) φ.compact).toLp φ.field

private noncomputable def DirichletTest.partial {Ω : Set Plane} (φ : DirichletTest Ω)
    (j : Fin 2) : VelocityL2 Ω := by
  let e := EuclideanSpace.single j (1 : ℝ)
  have hcont : Continuous (fun x => fderiv ℝ φ.field x e) :=
    (φ.smooth.contDiff_fderiv_apply (m := 0) (by simp)).continuous.comp
      (continuous_id.prodMk continuous_const)
  exact (hcont.memLp_of_hasCompactSupport (μ := volume.restrict Ω)
    (HasCompactSupport.fderiv_apply ℝ φ.compact e)).toLp _

/-- A velocity and its two weak partial derivatives are the limits in
physical L² of one sequence of smooth fields supported inside the domain.
This is the closure characterization of homogeneous Dirichlet velocity
data in H¹. -/
def HasHomogeneousDirichletTrace (Ω : Set Plane) (u : VelocityL2 Ω)
    (du : Fin 2 → VelocityL2 Ω) : Prop :=
  ∃ φ : ℕ → DirichletTest Ω,
    Tendsto (fun k => (φ k).mass) atTop (𝓝 u) ∧
      ∀ j, Tendsto (fun k => (φ k).partial j) atTop (𝓝 (du j))

/-- Distributional Laplacian of a velocity with first weak partial
derivatives `du`, tested on smooth fields supported in the domain. -/
def HasWeakLaplacian (Ω : Set Plane) (du : Fin 2 → VelocityL2 Ω)
    (laplacian : VelocityL2 Ω) : Prop :=
  ∀ φ : DirichletTest Ω, (∑ j, ⟪du j, φ.partial j⟫) = -⟪laplacian, φ.mass⟫

/-- The distributional partial derivative of an L² field in coordinate
`j` is represented by the L² field `du`. -/
def HasWeakPartial (Ω : Set Plane) (j : Fin 2) (u du : VelocityL2 Ω) : Prop :=
  ∀ φ : DirichletTest Ω, ⟪u, φ.partial j⟫ = -⟪du, φ.mass⟫

/-- Square-integrable diagonal second partial derivatives give the
square-integrable weak Laplacian used by the Stokes form. -/
theorem HasWeakLaplacian.of_diagonal_partials {Ω : Set Plane}
    {du ddu : Fin 2 → VelocityL2 Ω} (h : ∀ j, HasWeakPartial Ω j (du j) (ddu j)) :
    HasWeakLaplacian Ω du (∑ j, ddu j) := by
  intro φ
  rw [sum_inner, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => h j φ

/-- The weak Laplacian pairing extends to every H¹ test of homogeneous
Dirichlet trace by convergence of the velocity and derivative pairings. -/
theorem HasWeakLaplacian.test_zero_trace {Ω : Set Plane}
    {du dv : Fin 2 → VelocityL2 Ω} {laplacian v : VelocityL2 Ω}
    (hu : HasWeakLaplacian Ω du laplacian) (hv : HasHomogeneousDirichletTrace Ω v dv) :
    (∑ j, ⟪du j, dv j⟫) = -⟪laplacian, v⟫ := by
  obtain ⟨φ, hφ, hdφ⟩ := hv
  have hgrad : Tendsto (fun k => ∑ j, ⟪du j, (φ k).partial j⟫) atTop
      (𝓝 (∑ j, ⟪du j, dv j⟫)) :=
    tendsto_finset_sum _ fun j _ => tendsto_const_nhds.inner (hdφ j)
  have hmass : Tendsto (fun k => -⟪laplacian, (φ k).mass⟫) atTop
      (𝓝 (-⟪laplacian, v⟫)) := (tendsto_const_nhds.inner hφ).neg
  change ∀ φ : DirichletTest Ω, (∑ j, ⟪du j, φ.partial j⟫) = -⟪laplacian, φ.mass⟫ at hu
  simp_rw [hu] at hgrad
  exact tendsto_nhds_unique hgrad hmass

variable {V H : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Realize the energy space by physical no-slip velocities and their
weak derivatives. The inner product is the viscosity-weighted Dirichlet
Stokes form. The mass embedding can represent either exactly or weakly
solenoidal trial velocities. -/
structure DirichletEnergySpace (Ω : Set Plane) (ν : ℝ)
    (J : V →L[ℝ] H) (i : H →ₗᵢ[ℝ] VelocityL2 Ω) where
  /-- Map an energy velocity to each of its two weak partial derivatives. -/
  gradient : Fin 2 → V →ₗ[ℝ] VelocityL2 Ω
  /-- Energy velocities have homogeneous Dirichlet trace. -/
  zero_trace : ∀ u, HasHomogeneousDirichletTrace Ω (i (J u)) (fun j => gradient j u)
  /-- The energy inner product equals the physical Stokes form. -/
  inner_eq : ∀ u v, ⟪u, v⟫ = ν * ∑ j, ⟪gradient j u, gradient j v⟫

private noncomputable def gradientColumn (j : Fin 2) : Plane →L[ℝ] Plane →L[ℝ] Plane :=
  ContinuousLinearMap.smulRightL ℝ Plane Plane (PiLp.proj 2 (fun _ : Fin 2 => ℝ) j)

/-- Assemble the pointwise velocity derivative from the two weak partial
derivatives in the physical L² realization. -/
noncomputable def DirichletEnergySpace.gradientMap
    {Ω : Set Plane} {ν : ℝ} {J : V →L[ℝ] H} {i : H →ₗᵢ[ℝ] VelocityL2 Ω}
    (D : DirichletEnergySpace Ω ν J i) (u : V) (x : Plane) : Plane →L[ℝ] Plane :=
  ∑ j, gradientColumn j (D.gradient j u x)

omit [CompleteSpace V] [CompleteSpace H] in
/-- The physical derivative assembled from the L² columns is almost
everywhere strongly measurable. -/
theorem DirichletEnergySpace.gradientMap_measurable
    {Ω : Set Plane} {ν : ℝ} {J : V →L[ℝ] H} {i : H →ₗᵢ[ℝ] VelocityL2 Ω}
    (D : DirichletEnergySpace Ω ν J i) (u : V) :
    AEStronglyMeasurable (D.gradientMap u) (volume.restrict Ω) :=
  Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
    (gradientColumn j).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)

omit [CompleteSpace V] [CompleteSpace H] in
/-- The L² operator norm of the physical derivative is controlled by the
viscosity-weighted energy norm with a constant depending only on viscosity. -/
theorem DirichletEnergySpace.gradientMap_bound
    {Ω : Set Plane} {ν C : ℝ} {J : V →L[ℝ] H} {i : H →ₗᵢ[ℝ] VelocityL2 Ω}
    (D : DirichletEnergySpace Ω ν J i) (hν : 0 < ν) (hC : 2 * (Real.sqrt ν)⁻¹ ≤ C) (u : V) :
    eLpNorm (D.gradientMap u) 2 (volume.restrict Ω) ≤ ENNReal.ofReal (C * ‖u‖) := by
  let g (j : Fin 2) (x : Plane) := gradientColumn j (D.gradient j u x)
  have hproj (j : Fin 2) : ‖PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) j‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      simpa only [one_mul] using PiLp.norm_apply_le x j
  have hg (j : Fin 2) : eLpNorm (g j) 2 (volume.restrict Ω) ≤
      ENNReal.ofReal ‖D.gradient j u‖ := by
    rw [ofReal_norm_eq_enorm, Lp.enorm_def]
    apply eLpNorm_mono_ae
    exact Eventually.of_forall fun x => by
      let P : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) j
      change ‖P.smulRight (D.gradient j u x)‖ ≤ ‖D.gradient j u x‖
      rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_of_le_one_left (norm_nonneg (D.gradient j u x)) (hproj j)
  have henergy : ‖u‖ ^ 2 = ν * ∑ j, ‖D.gradient j u‖ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq] using D.inner_eq u u
  have hpart (j : Fin 2) : ‖D.gradient j u‖ ≤ (Real.sqrt ν)⁻¹ * ‖u‖ := by
    rw [← div_eq_inv_mul]
    apply (le_div_iff₀ (Real.sqrt_pos.2 hν)).2
    apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).1
    rw [mul_pow, Real.sq_sqrt hν.le, henergy, mul_comm _ ν]
    have hsum : ‖D.gradient j u‖ ^ 2 ≤ ∑ k, ‖D.gradient k u‖ ^ 2 :=
      Finset.single_le_sum (fun k _ => sq_nonneg ‖D.gradient k u‖) (Finset.mem_univ j)
    exact mul_le_mul_of_nonneg_left hsum hν.le
  have hsum : D.gradientMap u = ∑ j, g j := by
    funext x
    simp [DirichletEnergySpace.gradientMap, g, Finset.sum_apply]
  rw [hsum]
  calc
    _ ≤ ∑ j, eLpNorm (g j) 2 (volume.restrict Ω) :=
      eLpNorm_sum_le (f := g) (fun j _ => (gradientColumn j).continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable _)) (by norm_num)
    _ ≤ ∑ _ : Fin 2, ENNReal.ofReal ((Real.sqrt ν)⁻¹ * ‖u‖) :=
      Finset.sum_le_sum fun j _ => (hg j).trans (ENNReal.ofReal_le_ofReal (hpart j))
    _ ≤ _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), Fin.sum_univ_two]
      apply ENNReal.ofReal_le_ofReal
      rw [← two_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hC (norm_nonneg _)

omit [CompleteSpace V] [CompleteSpace H] in
/-- In a conforming trial space, the mass-coordinate Stokes operator
represents the physical viscosity-weighted gradient pairing. -/
theorem DirichletEnergySpace.massStokes_form
    {Ω : Set Plane} {ν : ℝ} {J : V →L[ℝ] H} {i : H →ₗᵢ[ℝ] VelocityL2 Ω}
    (D : DirichletEnergySpace Ω ν J i)
    (K : Submodule ℝ V) [FiniteDimensional ℝ K] (hJ : Function.Injective J)
    (u v : massSpace J K) :
    ⟪massStokes J K hJ u, v⟫ = ν * ∑ j,
      ⟪D.gradient j (energyCoordinate J K hJ u), D.gradient j (energyCoordinate J K hJ v)⟫ :=
  (massStokes_inner J K hJ u v).trans (D.inner_eq _ _)

/-- A no-slip initial velocity with square-integrable weak Laplacian is
reconstructed by the adjoint of the energy inclusion from its projected
Laplacian load `-ν P Δu₀`. -/
theorem DirichletEnergySpace.initial_stokes_adjoint
    {Ω : Set Plane} {ν : ℝ} {J : V →L[ℝ] H} {i : H →ₗᵢ[ℝ] VelocityL2 Ω}
    (D : DirichletEnergySpace Ω ν J i) {u₀ : V} {laplacian : VelocityL2 Ω}
    (hΔ : HasWeakLaplacian Ω (fun j => D.gradient j u₀) laplacian) :
    J.adjoint ((-ν) • i.toContinuousLinearMap.adjoint laplacian) = u₀ := by
  apply ext_inner_right ℝ
  intro z
  rw [J.adjoint_inner_left, real_inner_smul_left, i.toContinuousLinearMap.adjoint_inner_left,
    D.inner_eq, hΔ.test_zero_trace (D.zero_trace z)]
  change -ν * ⟪laplacian, i (J z)⟫ = ν * -⟪laplacian, i (J z)⟫
  ring

omit [CompleteSpace V] [CompleteSpace H] in
/-- Both fully discrete SAV variants preserve the physical homogeneous
Dirichlet boundary. At every node their joint energy is bounded by
`‖u₀‖² + 1` for mass-projected initial velocity and initial scalar one.
The finite sum is the exact accumulated identity. The theorem applies
to every positive time step and conforming trial space. -/
theorem dirichlet_sav_stability {Ω : Set Plane} {ν : ℝ} {J : V →L[ℝ] H}
    {i : H →ₗᵢ[ℝ] VelocityL2 Ω} (D : DirichletEnergySpace Ω ν J i)
    (K : Submodule ℝ V) [FiniteDimensional ℝ K] (hJ : Function.Injective J)
    (B : massSpace J K →ₗ[ℝ] massSpace J K →ₗ[ℝ] massSpace J K)
    (j : Variant) (u₀ : H) (v : ℕ → massSpace J K) (S : ℕ → ℝ) (N : ℕ)
    {T τ : ℝ} (hT : 0 < T) (hτ : 0 < τ)
    (hv₀ : v 0 = (massSpace J K).orthogonalProjection u₀) (hS₀ : S 0 = 1)
    (steps : IsTrajectory (massStokesFlow J K hJ τ).toLinearMap B j v S N τ (τ / T)) :
    ∀ n ≤ N,
      let w : ℕ → massSpace J K := fun k => massStokesFlow J K hJ τ (v k)
      HasHomogeneousDirichletTrace Ω (i (v n : H))
        (fun k => D.gradient k (energyCoordinate J K hJ (v n))) ∧
      energy (v n) (S n) ≤ ‖u₀‖ ^ 2 + 1 ∧
      energy (v n) (S n) + ∑ k ∈ Finset.range n,
        (dissipation (v k) (w k) + ‖v (k + 1) - w k‖ ^ 2
          + (S (k + 1) - S k) ^ 2 + 2 * (τ / T) * S (k + 1) ^ 2) =
        energy (v 0) (S 0) := by
  intro n hn
  dsimp only
  have htrace := D.zero_trace (energyCoordinate J K hJ (v n))
  rw [energyCoordinate_coe] at htrace
  have hdecay := numerical_energy (massStokesFlow_contractive J K hJ hτ.le) j v S N
    (div_nonneg hτ.le hT.le) steps n hn
  have hproj : ‖v 0‖ ≤ ‖u₀‖ := by
    rw [hv₀]
    exact (massSpace J K).norm_orthogonalProjection_apply_le u₀
  have hinitial : energy (v 0) (S 0) ≤ ‖u₀‖ ^ 2 + 1 := by
    rw [energy, hS₀, one_pow]
    exact add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) hproj 2) _
  refine ⟨htrace, hdecay.trans hinitial, ?_⟩
  let E := massStokesFlow J K hJ τ
  exact accumulated_energy v (fun k => E (v k)) (fun k => force E (fun a b => B a b) (v k) j)
    S (fun _ => τ / T) (fun k => τ / sExact (τ / T) (k + 1)) n
    (fun k hk => steps k (hk.trans_le hn))

end LRISAV.FiniteElement
