import LRISAV.SpectralApproximation
import LRISAV.ContinuousMild
import LRISAV.FiniteElementGeometry
import LRISAV.FiniteElementTime
import LRISAV.IntegratedFilter
import LRISAV.RealContour
import LRISAV.SpatialConvection

/-! Identification of the common spatial error proof with the physical Dirichlet mesh. -/

namespace LRISAV.FiniteElement

open MeasureTheory Set
open scoped ENNReal Interval RealInnerProductSpace Topology

variable {V H E ι : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The actual spatially continuous Stokes filter on the mass space with
identity as the zero-time value. At positive time its spectrum is that of
`exp(-t A)` expressed through the variational inverse `J J†`. -/
noncomputable def continuousStokesFlow (b : HilbertBasis ι ℝ H) (J : V →L[ℝ] H)
    (t : ℝ) : H →L[ℝ] H :=
  if 0 < t then realOperatorCfc b (inverseHeat t) (continuousInverse J) else 1

/-- Spectral Galerkin data identifying the strong solution. The
common constant bounds initial data and trilinear coefficients. The
trajectory bounds are derived from the spectral equations. -/
structure StrongGalerkinLimit (inverseStokes : H →L[ℝ] H)
    (u v Au : ℝ → H) (T C : ℝ) where
  /-- The index of the spectral Galerkin approximations. -/
  index : Type
  /-- A limit filter along which the exact solution is identified. -/
  limit : Ultrafilter index
  /-- The spectral Galerkin mass spaces. -/
  space : index → Type
  /-- The Galerkin mass norms. -/
  [normedSpace : ∀ i, NormedAddCommGroup (space i)]
  /-- The Galerkin mass inner products. -/
  [innerProduct : ∀ i, InnerProductSpace ℝ (space i)]
  /-- Completeness of the Galerkin spaces. -/
  [completeSpace : ∀ i, CompleteSpace (space i)]
  /-- Isometric inclusion of the Galerkin space into the common mass space. -/
  includeMass : ∀ i, space i →ₗᵢ[ℝ] H
  /-- The Hilbert space carrying the viscosity-weighted energy norm. -/
  energySpace : Type
  /-- The energy norm of the reconstructed velocity. -/
  [energyNorm : NormedAddCommGroup energySpace]
  /-- The energy inner product. -/
  [energyInner : InnerProductSpace ℝ energySpace]
  /-- Embed each spectral mode in the energy space. -/
  energyCoordinate : ∀ i, space i →L[ℝ] energySpace
  /-- The common energy-to-mass embedding has dense range. -/
  embedEnergy : energySpace →L[ℝ] H
  /-- Every discrete energy coordinate represents the same mass vector. -/
  compatible_embedding : ∀ i a, embedEnergy (energyCoordinate i a) = includeMass i a
  /-- Energy tests determine a mass-space vector. -/
  dense_energy : DenseRange embedEnergy
  /-- The exact velocity in the energy space. -/
  exactEnergy : ℝ → energySpace
  /-- The exact energy coordinate represents the exact mass velocity. -/
  compatible_exact : ∀ t ∈ Icc 0 T, embedEnergy (exactEnergy t) = u t
  /-- The exact strong solution is continuous in the energy norm. -/
  exact_energy_continuous : ContinuousOn exactEnergy (Icc 0 T)
  /-- The variational Stokes identity for the exact solution. -/
  exact_stokes_form : ∀ t ∈ Icc 0 T, ∀ z, ⟪exactEnergy t, z⟫ = ⟪Au t, embedEnergy z⟫
  /-- The exact strong solution's time derivative in the mass norm. -/
  exact_evolution : ∀ t ∈ Icc 0 T, HasDerivWithinAt u (v t) (Icc 0 T) t
  /-- Suprema on the spectrally regular fields and on the exact velocity. -/
  supNorm : Seminorm ℝ energySpace
  /-- The usual L⁴ norm of the velocity in the energy space. -/
  velocity4 : Seminorm ℝ energySpace
  /-- The common convection form in energy coordinates. -/
  form : energySpace →ₗ[ℝ] energySpace →ₗ[ℝ] energySpace →ₗ[ℝ] ℝ
  /-- The form is skew by solenoidal transport. -/
  form_skew : ∀ a b z, form a b z = -form a z b
  /-- Hölder with the discrete velocity as the supremum-norm test. -/
  form_last : ∀ i (a : space i) b z, |form b z (energyCoordinate i a)| ≤
    C * ‖embedEnergy b‖ * ‖z‖ * supNorm (energyCoordinate i a)
  /-- Hölder with a spectrally regular advecting velocity. -/
  form_discrete_first : ∀ i (a : space i) b z, |form (energyCoordinate i a) b z| ≤
    C * supNorm (energyCoordinate i a) * ‖b‖ * ‖embedEnergy z‖
  /-- Hölder with the L⁴ velocity and test norms. -/
  form_holder4 : ∀ a b z, |form a b z| ≤ C * velocity4 a * ‖b‖ * velocity4 z
  /-- The two-dimensional Ladyzhenskaya interpolation inequality. -/
  velocity4_ladyzhenskaya : ∀ a, (velocity4 a) ^ 2 ≤ C * ‖embedEnergy a‖ * ‖a‖
  /-- Hölder with the exact velocity as the supremum-norm advector. -/
  form_first : ∀ t ∈ Icc 0 T, ∀ b z, |form (exactEnergy t) b z| ≤
    C * supNorm (exactEnergy t) * ‖b‖ * ‖embedEnergy z‖
  /-- The exact force is represented by the common weak form. -/
  reference_force_test : ∀ t ∈ Icc 0 T, ∀ z, ⟪-v t - Au t, embedEnergy z⟫ =
    form (exactEnergy t) (exactEnergy t) z
  /-- The spectral Galerkin Stokes operators. -/
  operator : ∀ i, space i →L[ℝ] space i
  /-- The spectral Galerkin projected convective loads. -/
  load : ∀ i, space i →L[ℝ] space i →L[ℝ] space i
  /-- The projected continuous convection of spectral inputs, before the finite projection. -/
  rawLoad : ∀ i, space i → space i → H
  /-- Testing the ambient load agrees with the common form. -/
  raw_test : ∀ i a b z, ⟪rawLoad i a b, embedEnergy z⟫ =
    form (energyCoordinate i a) (energyCoordinate i b) z
  /-- Spectral projection of the ambient load gives the Galerkin nonlinearity. -/
  load_projection : ∀ i a b, load i a b = (includeMass i).toContinuousLinearMap.adjoint (rawLoad i a b)
  /-- The spectral Galerkin velocity trajectories. -/
  trajectory : ∀ i, ℝ → space i
  /-- The spectral trajectories solve their Galerkin equations. -/
  equation : ∀ i t, t ∈ Icc 0 T → HasDerivWithinAt (trajectory i)
    (galerkinField (operator i) (load i) (trajectory i t)) (Icc 0 T) t
  /-- The Galerkin Stokes pairing is the energy inner product. -/
  stokes_pairing : ∀ i a b, ⟪operator i a, b⟫ = ⟪energyCoordinate i a, energyCoordinate i b⟫
  /-- The common inverse Stokes operator is symmetric. -/
  inverse_symmetric : ∀ a b, ⟪inverseStokes a, b⟫ = ⟪a, inverseStokes b⟫
  /-- The continuous inverse Stokes operator is injective. -/
  inverse_injective : Function.Injective inverseStokes
  /-- The inverse Stokes operator reconstructs the exact velocity. -/
  inverse_exact : ∀ t ∈ Icc 0 T, inverseStokes (Au t) = u t
  /-- The finite spectral spaces are invariant under the common inverse Stokes operator. -/
  inverse_approximant : ∀ i a, inverseStokes (includeMass i (operator i a)) = includeMass i a
  /-- Spectral Galerkin trajectories start from the orthogonal mass projection. -/
  initial_projection : ∀ i, trajectory i 0 = (includeMass i).toContinuousLinearMap.adjoint (u 0)
  /-- The exact initial mass norm is bounded by the common constant. -/
  initial_velocity : ‖u 0‖ ≤ C
  /-- The exact initial Stokes load is bounded by the common constant. -/
  initial_stokes : ‖Au 0‖ ≤ C
  /-- Solenoidal transport vanishes in equal-argument velocity tests. -/
  skew : ∀ i a b, ⟪load i a b, b⟫ = 0
  /-- The Hölder and Ladyzhenskaya tested convection bound. -/
  ladyzhenskaya : ∀ i a b, |⟪load i a b, a⟫| ≤
    C * ‖energyCoordinate i b‖ * ‖a‖ * ‖energyCoordinate i a‖
  /-- Hölder and Agmon control convection using the advecting velocity. -/
  agmon : ∀ i a b, ‖load i a b‖ ≤
    C * Real.sqrt (‖a‖ * ‖operator i a‖) * ‖energyCoordinate i b‖
  /-- Hölder and gradient interpolation control convection in L². -/
  interpolation : ∀ i a b, ‖load i a b‖ ≤
    C * Real.sqrt (‖a‖ * ‖energyCoordinate i a‖) *
      Real.sqrt (‖energyCoordinate i b‖ * ‖operator i b‖)
  /-- Indices of a complete spectral basis of the mass space. -/
  mode : Type
  /-- The orthonormal basis exhausted by the spectral Galerkin spaces. -/
  basis : HilbertBasis mode ℝ H
  /-- Every basis mode belongs to the Galerkin space eventually. -/
  basis_exhaustion : ∀ k, ∀ᶠ i in (limit : Filter index), ∃ a, includeMass i a = basis k
  /-- Spectral Agmon inequality for the supremum norm of the velocity. -/
  sup_agmon : ∀ i a, supNorm (energyCoordinate i a) ≤
    C * Real.sqrt (‖a‖ * ‖operator i a‖)
  /-- The ambient load has the usual Agmon product bound. -/
  raw_agmon : ∀ i a b, ‖rawLoad i a b‖ ≤
    C * Real.sqrt (‖a‖ * ‖operator i a‖) * ‖energyCoordinate i b‖

namespace StrongGalerkinLimit

private theorem projected_norm_le {A : Type} [NormedAddCommGroup A]
    [InnerProductSpace ℝ A] [CompleteSpace A] (j : A →ₗᵢ[ℝ] H) (x : H) :
    ‖j.toContinuousLinearMap.adjoint x‖ ≤ ‖x‖ := by
  let p := j.toContinuousLinearMap.adjoint x
  have h : ‖p‖ ^ 2 ≤ ‖x‖ * ‖p‖ := calc
    _ = ⟪p, p⟫ := (real_inner_self_eq_norm_sq _).symm
    _ = ⟪x, j p⟫ := j.toContinuousLinearMap.adjoint_inner_left p x
    _ ≤ _ := by simpa only [j.norm_map] using real_inner_le_norm x (j p)
  rcases (norm_nonneg p).eq_or_lt with hzero | hpos
  · change ‖p‖ ≤ _
    rw [← hzero]
    exact norm_nonneg _
  · exact le_of_mul_le_mul_right (by simpa [pow_two] using h) hpos

omit [CompleteSpace H] [InnerProductSpace ℝ H] in
private theorem regularity_constant_square {M : ℝ} (hM : 0 ≤ M) : M ≤ (M + 1) ^ 2 := by
  nlinarith [sq_nonneg M]

/-- The exact force bounds follow from the differentiated spectral Galerkin
equations and weak convergence. The constant is set before the spectral
spaces, the trajectories, or the exact solution are introduced. -/
theorem reference_bounds_uniform {T L₀ : ℝ} (hT : 0 ≤ T) (hL₀ : 0 ≤ L₀) :
    ∃ M ≥ 0, ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] {inverse : H →L[ℝ] H} {u v Au f : ℝ → H},
      StrongGalerkinLimit inverse u v Au T L₀ →
      (∀ t ∈ Icc 0 T, f t = -v t - Au t) →
      (∀ t ∈ Icc 0 T, ‖u t‖ ≤ M ∧ ‖v t‖ ≤ M ∧ ‖Au t‖ ≤ M ∧ ‖f t‖ ≤ M) ∧
        ∃ df : TimeL2 H T,
          (∀ a b, 0 ≤ a → a ≤ b → b ≤ T →
            IntervalIntegrable (fun s => df s) volume a b ∧ f b - f a = ∫ s in a..b, df s) ∧
          (∫ s in (0 : ℝ)..T, ‖df s‖ ^ 2) ≤ M ^ 2 ∧
          (∫ s in (0 : ℝ)..T, ‖df s‖) ≤ Real.sqrt T * M := by
  obtain ⟨M, hM, hreg⟩ := galerkin_uniform_regularity (ν := 1) hT (by norm_num) hL₀ hL₀
  let M' := M + 1
  have hm : M ≤ M' := le_add_of_nonneg_right zero_le_one
  have hm' : M ≤ M' ^ 2 := regularity_constant_square hM
  refine ⟨M', hM.trans hm, ?_⟩
  intro H _ _ _ inverse u v Au f R equation
  letI := R.normedSpace
  letI := R.innerProduct
  letI := R.completeSpace
  letI := R.energyNorm
  letI := R.energyInner
  have hstokes i (a : R.space i) :
      ⟪R.operator i a, a⟫ = 1 * ‖R.energyCoordinate i a‖ ^ 2 := by
    rw [R.stokes_pairing, real_inner_self_eq_norm_sq, one_mul]
  have hu₀ i : ‖R.trajectory i 0‖ ≤ L₀ := by
    rw [R.initial_projection]
    exact (projected_norm_le (R.includeMass i) (u 0)).trans R.initial_velocity
  have hA₀ i : ‖R.operator i (R.trajectory i 0)‖ ≤ L₀ := by
    let j := (R.includeMass i).toContinuousLinearMap
    have heq : R.operator i (R.trajectory i 0) = j.adjoint (Au 0) := by
      apply ext_inner_right ℝ (fun z => ?_)
      calc
        _ = ⟪R.energyCoordinate i (R.trajectory i 0), R.energyCoordinate i z⟫ := R.stokes_pairing _ _ _
        _ = ⟪R.trajectory i 0, R.operator i z⟫ :=
          (real_inner_comm _ _).trans ((R.stokes_pairing i z (R.trajectory i 0)).symm.trans
            (real_inner_comm _ _))
        _ = ⟪u 0, j (R.operator i z)⟫ := by rw [R.initial_projection]; exact j.adjoint_inner_left _ _
        _ = ⟪Au 0, j z⟫ := by
          rw [← R.inverse_exact 0 (left_mem_Icc.mpr hT), R.inverse_symmetric]
          rw [show inverse (j (R.operator i z)) = j z from R.inverse_approximant i z]
        _ = _ := (j.adjoint_inner_left z (Au 0)).symm
    rw [heq]
    exact (projected_norm_le (R.includeMass i) (Au 0)).trans R.initial_stokes
  have hgal i := hreg (R.operator i) (R.load i) (R.energyCoordinate i) (R.trajectory i)
    (hstokes i) (R.skew i) (R.ladyzhenskaya i) (R.agmon i) (R.interpolation i) (R.equation i)
    (hu₀ i) (hA₀ i)
  have hspec i t (ht : t ∈ Icc 0 T) :
      Real.sqrt (‖R.trajectory i t‖ * ‖R.operator i (R.trajectory i t)‖) ≤ M := by
    have h := (hgal i).1 t ht
    have h₂ : ‖R.trajectory i t‖ * ‖R.operator i (R.trajectory i t)‖ ≤ M ^ 2 := by
      rw [pow_two]
      exact mul_le_mul h.1 h.2.2.1 (norm_nonneg _) hM
    exact (Real.sqrt_le_sqrt h₂).trans_eq (Real.sqrt_sq hM)
  obtain ⟨tmax, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT)
    R.exact_energy_continuous.norm
  have htbound t (ht : t ∈ Icc 0 T) : ‖R.exactEnergy t‖ ≤ ‖R.exactEnergy tmax‖ := hmax ht
  have hSup i t (ht : t ∈ Icc 0 T) :
      R.supNorm (R.energyCoordinate i (R.trajectory i t)) ≤ L₀ * M :=
    (R.sup_agmon i (R.trajectory i t)).trans (mul_le_mul_of_nonneg_left (hspec i t ht) hL₀)
  have hdisc i t (ht : t ∈ Icc 0 T) (z : R.space i) :
      ⟪R.rawLoad i (R.trajectory i t) (R.trajectory i t), R.includeMass i z⟫ =
        R.form (R.energyCoordinate i (R.trajectory i t))
          (R.energyCoordinate i (R.trajectory i t)) (R.energyCoordinate i z) := by
    simpa only [R.compatible_embedding] using
      R.raw_test i (R.trajectory i t) (R.trajectory i t) (R.energyCoordinate i z)
  have hExact t (ht : t ∈ Icc 0 T) (z : R.energySpace) :
      ⟪f t, R.embedEnergy z⟫ = R.form (R.exactEnergy t) (R.exactEnergy t) z := by
    rw [equation t ht]
    exact R.reference_force_test t ht z
  have htraj i t (ht : t ∈ Icc 0 T) : HasDerivWithinAt (R.trajectory i)
      (-R.operator i (R.trajectory i t) - (R.includeMass i).toContinuousLinearMap.adjoint
        (R.rawLoad i (R.trajectory i t) (R.trajectory i t))) (Icc 0 T) t := by
    simpa only [galerkinField, R.load_projection] using R.equation i t ht
  have hexact_evolution t (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt u (-Au t - f t) (Icc 0 T) t := by
    have hv : -Au t - f t = v t := by rw [equation t ht]; abel
    rw [hv]
    exact R.exact_evolution t ht
  have hProjectionConverges x := strong_mass_projection_of_spectral_exhaustion R.space R.includeMass
    R.basis R.basis_exhaustion x
  have hproj t (_ht : t ∈ Icc 0 T) :
      Filter.Tendsto (fun i => R.includeMass i ((R.includeMass i).toContinuousLinearMap.adjoint (u t)))
        (R.limit : Filter R.index) (𝓝 (u t)) := hProjectionConverges (u t)
  have hstrongU := spectral_galerkin_velocity_limit R.space R.embedEnergy R.includeMass
    R.energyCoordinate R.operator inverse R.form R.supNorm R.velocity4 R.trajectory R.exactEnergy
    u Au (fun i t => R.rawLoad i (R.trajectory i t) (R.trajectory i t)) f
    hL₀ (norm_nonneg (R.exactEnergy tmax)) (mul_nonneg hL₀ hM)
    R.stokes_pairing R.inverse_symmetric R.inverse_exact R.inverse_approximant
    R.compatible_embedding R.compatible_exact R.exact_stokes_form htbound hSup R.form_skew
    (fun i t _ => R.form_discrete_first i (R.trajectory i t))
    R.form_holder4 R.velocity4_ladyzhenskaya hdisc hExact R.initial_projection htraj
    hexact_evolution hproj
  have hweakU t (ht : t ∈ Icc 0 T) :
      WeaklyTends (fun i => R.includeMass i (R.trajectory i t)) (R.limit : Filter R.index) (u t) :=
    fun z => (hstrongU t ht).inner tendsto_const_nhds
  have hmassBound t (ht : t ∈ Icc 0 T) (i : R.index) :
      ‖R.includeMass i (R.operator i (R.trajectory i t))‖ ≤ M := by
    rw [(R.includeMass i).norm_map]
    exact ((hgal i).1 t ht).2.2.1
  have hcompose t : inverse ∘ (fun i => R.includeMass i (R.operator i (R.trajectory i t))) =
      fun i => R.includeMass i (R.trajectory i t) :=
    funext fun i => R.inverse_approximant i (R.trajectory i t)
  have hweakA t (ht : t ∈ Icc 0 T) :
      WeaklyTends (fun i => R.includeMass i (R.operator i (R.trajectory i t)))
        (R.limit : Filter R.index) (Au t) := by
    exact weak_galerkin_stokes_image R.limit inverse R.inverse_injective _ (u t) (Au t)
      (hmassBound t ht) (R.inverse_exact t ht) (by rw [hcompose]; exact hweakU t ht)
  have hforceWeak t (ht : t ∈ Icc 0 T) :
      WeaklyTends (fun i => R.includeMass i (R.load i (R.trajectory i t) (R.trajectory i t)))
        (R.limit : Filter R.index) (f t) := by
    let U := fun i => R.trajectory i t
    let E : R.energySpace →L[ℝ] H := R.embedEnergy
    let Ue := fun i => R.energyCoordinate i (U i)
    let ue := R.exactEnergy t
    let err := fun i => Ue i - ue
    let Ux := fun i => R.includeMass i (U i)
    let raw := fun i => R.rawLoad i (U i) (U i)
    let F := fun i => R.includeMass i (R.load i (U i) (U i))
    let P := fun i z => R.includeMass i ((R.includeMass i).toContinuousLinearMap.adjoint (E z))
    have hU e := (hgal e).1 t ht
    have hRaw i : ‖raw i‖ ≤ L₀ * M * M :=
      (R.raw_agmon i (U i) (U i)).trans <|
        mul_le_mul (mul_le_mul_of_nonneg_left (hspec i t ht) hL₀) (hU i).2.1
          (norm_nonneg _) (by positivity)
    have hEmbedErr i : E (err i) = Ux i - u t := by
      dsimp only [err, Ue, ue, Ux, E]
      rw [map_sub, R.compatible_embedding, R.compatible_exact t ht]
    have hlimit : Filter.Tendsto (fun i => ‖Ux i - u t‖) (R.limit : Filter R.index) (𝓝 0) := by
      have hc : Filter.Tendsto (fun _ : R.index => u t) (R.limit : Filter R.index) (𝓝 (u t)) :=
        tendsto_const_nhds
      simpa only [Ux, sub_self, norm_zero] using ((hstrongU t ht).sub hc).norm
    apply weak_limit_from_dense_tests R.limit E R.dense_energy F (f t) (M := M)
      (fun i => by dsimp only [F]; rw [(R.includeMass i).norm_map]; exact (hU i).2.2.2.2.1)
    intro z
    let S := L₀ * (L₀ * M + R.supNorm ue) * ‖z‖
    have htest i : ⟪F i, E z⟫ = ⟪raw i, P i z⟫ := by
      let j := (R.includeMass i).toContinuousLinearMap
      change ⟪j (R.load i (U i) (U i)), E z⟫ = ⟪raw i, j (j.adjoint (E z))⟫
      rw [← j.adjoint_inner_right, R.load_projection]
      exact j.adjoint_inner_left _ _
    have hdifference i : ⟪raw i, E z⟫ - ⟪f t, E z⟫ =
        -R.form (err i) z (Ue i) - R.form ue z (err i) := by
      rw [show ⟪raw i, E z⟫ = R.form (Ue i) (Ue i) z from R.raw_test i (U i) (U i) z,
        show ⟪f t, E z⟫ = R.form ue ue z from
          (by rw [equation t ht]; exact R.reference_force_test t ht z)]
      have split : R.form (Ue i) (Ue i) z - R.form ue ue z =
          R.form (err i) (Ue i) z + R.form ue (err i) z := by
        simp only [err, map_sub, LinearMap.sub_apply]
        abel
      rw [split, R.form_skew (err i), R.form_skew ue, sub_eq_add_neg]
    have hnonlinear i : |⟪raw i, E z⟫ - ⟪f t, E z⟫| ≤ S * ‖Ux i - u t‖ := by
      rw [hdifference]
      have h₁ := (R.form_last i (U i) (err i) z).trans
        (mul_le_mul_of_nonneg_left (hSup i t ht) (by positivity))
      have h₂ := R.form_first t ht z (err i)
      have h₁' : |R.form (err i) z (Ue i)| ≤ L₀ * ‖Ux i - u t‖ * ‖z‖ * (L₀ * M) := by
        simpa only [E, Ue, hEmbedErr] using h₁
      have h₂' : |R.form ue z (err i)| ≤ L₀ * R.supNorm ue * ‖z‖ * ‖Ux i - u t‖ := by
        simpa only [E, ue, hEmbedErr] using h₂
      calc
        _ ≤ |R.form (err i) z (Ue i)| + |R.form ue z (err i)| := by
          rw [sub_eq_add_neg]
          simpa only [abs_neg] using abs_add_le (-R.form (err i) z (Ue i)) (-R.form ue z (err i))
        _ ≤ _ := by dsimp only [S]; linarith only [h₁', h₂']
    have hproject i : |⟪raw i, P i z⟫ - ⟪raw i, E z⟫| ≤
        L₀ * M * M * ‖P i z - E z‖ := by
      rw [← inner_sub_right]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hRaw i) (norm_nonneg _))
    have hBound i : dist ⟪F i, E z⟫ ⟪f t, E z⟫ ≤
        L₀ * M * M * ‖P i z - E z‖ + S * ‖Ux i - u t‖ := by
      rw [Real.dist_eq, htest,
        show ⟪raw i, P i z⟫ - ⟪f t, E z⟫ =
          (⟪raw i, P i z⟫ - ⟪raw i, E z⟫) + (⟪raw i, E z⟫ - ⟪f t, E z⟫) by ring]
      exact (abs_add_le _ _).trans (add_le_add (hproject i) (hnonlinear i))
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg) hBound ?_
    have hPlimit : Filter.Tendsto (fun i => ‖P i z - E z‖) (R.limit : Filter R.index) (𝓝 0) := by
      have hc : Filter.Tendsto (fun _ : R.index => E z) (R.limit : Filter R.index) (𝓝 (E z)) :=
        tendsto_const_nhds
      simpa only [P, E, sub_self, norm_zero] using ((hProjectionConverges (R.embedEnergy z)).sub hc).norm
    simpa only [mul_zero, add_zero] using
      (hPlimit.const_mul (L₀ * M * M)).add (hlimit.const_mul S)
  have hweakW t (ht : t ∈ Icc 0 T) :
      WeaklyTends (fun i => R.includeMass i
        (galerkinField (R.operator i) (R.load i) (R.trajectory i t)))
        (R.limit : Filter R.index) (v t) := by
    intro z
    have heq : v t = -Au t - f t := by rw [equation t ht]; abel
    rw [heq]
    simp only [galerkinField, map_sub, map_neg, inner_sub_left, inner_neg_left]
    exact ((hweakA t ht z).neg).sub (hforceWeak t ht z)
  apply continuum_galerkin_reference R.limit R.space R.includeMass R.operator R.load
    R.trajectory u v Au f hT (hM.trans hm) R.equation _ _ hweakU hweakW hweakA equation
  · intro i t ht
    obtain ⟨hu, _, hA, hw, hf, _⟩ := (hgal i).1 t ht
    exact ⟨hu.trans hm, hw.trans hm, hA.trans hm, hf.trans hm⟩
  · intro i
    exact (hgal i).2.2.1.trans hm'

end StrongGalerkinLimit

/-- The exact continuous Dirichlet solution and the common weak convection
form on its energy space. This record has no finite element parameter. Its
force variation is derived using `limits`, and its initial velocity is `J† f₀`. -/
structure DirichletExactSpaceData (b : HilbertBasis ι ℝ H) (J : V →L[ℝ] H)
    (f₀ : H) (T C M : ℝ) where
  /-- The exact velocity in the energy space. -/
  velocity : ℝ → V
  /-- The exact Stokes image in the mass space. -/
  stokes : ℝ → H
  /-- The projected continuous convection force. -/
  force : ℝ → H
  /-- The common continuous and conforming Galerkin weak convection form. -/
  form : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ
  /-- The exact initial velocity comes from the specified Stokes load. -/
  initial : velocity 0 = J.adjoint f₀
  /-- The Stokes image reconstructs the exact solution in the energy space. -/
  reconstruction : ∀ t ∈ Icc 0 T, velocity t = J.adjoint (stokes t)
  /-- The projected Navier–Stokes equation for the exact velocity. -/
  evolution : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => J (velocity s))
    (-stokes t - force t) (Icc 0 T) t
  /-- The exact force is the Riesz representative of the weak quadratic form. -/
  force_test : ∀ t ∈ Icc 0 T, ∀ z, ⟪force t, J z⟫ = form (velocity t) (velocity t) z
  /-- Solenoidal transport is skew in the transported and test velocities. -/
  form_skew : ∀ a v z, form a v z = -form a z v
  /-- Spectral convergence identifies the exact velocity, derivative, and Stokes image. -/
  limits : StrongGalerkinLimit (continuousInverse J)
    (fun t => J (velocity t)) (fun t => -stokes t - force t) stokes T M

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]

/-- Compatibility of the physical finite element fields with the common
weak convection form. The form bounds use the mesh's supremum seminorm
on both the Stokes reconstructions and the discrete fields. -/
structure DirichletSpaceCompatibility {μ : Measure E} {J : V →L[ℝ] H}
    {K : Submodule ℝ V} [FiniteDimensional ℝ K] {hJ : Function.Injective J}
    {i : H →ₗᵢ[ℝ] Lp E 2 μ} {h C : ℝ}
    (mesh : DirichletFEMesh μ J K hJ i h C) (form : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) where
  /-- Hölder bound when the advecting velocity is in the regularity span. -/
  holder_first : ∀ (a : regularVelocitySpace J K) (v z : V),
    |form (a : V) v z| ≤ C * mesh.supNorm (a : V) * ‖v‖ * ‖J z‖
  /-- Hölder bound when the test velocity is in the regularity span. -/
  holder_last : ∀ (a v : V) (z : regularVelocitySpace J K),
    |form a v (z : V)| ≤ C * ‖J a‖ * ‖v‖ * mesh.supNorm (z : V)
  /-- The common form restricted to the mesh equals the assembled physical integral. -/
  form_eq : ∀ a v z : massSpace J K,
    form (energyCoordinate J K hJ a) (energyCoordinate J K hJ v) (energyCoordinate J K hJ z) =
      Pairings.advective μ (mesh.fields.velocity a) (mesh.fields.gradient v) (mesh.fields.velocity z)

omit [CompleteSpace E] in
/-- With a common physical velocity and gradient representation, the
mesh weak form agrees with the continuous one. Hölder yields both mixed
form bounds from the physical L² gradient and essential supremum bounds. -/
theorem DirichletSpaceCompatibility.of_physical_fields
    {μ : Measure E} {J : V →L[ℝ] H} {K : Submodule ℝ V} [FiniteDimensional ℝ K]
    {hJ : Function.Injective J} {i : H →ₗᵢ[ℝ] Lp E 2 μ} {h C : ℝ}
    (mesh : DirichletFEMesh μ J K hJ i h C)
    {form : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (gradient : V → E → E →L[ℝ] E) (hC : 0 ≤ C)
    (hgrad : ∀ v, AEStronglyMeasurable (gradient v) μ)
    (hgrad2 : ∀ v, eLpNorm (gradient v) 2 μ ≤ ENNReal.ofReal (C * ‖v‖))
    (hform : ∀ a v z, form a v z = Pairings.advective μ (i (J a)) (gradient v) (i (J z)))
    (hsup : ∀ a : regularVelocitySpace J K, eLpNorm (i (J (a : V))) ∞ μ ≤
      ENNReal.ofReal (mesh.supNorm (a : V)))
    (hmesh : ∀ v : massSpace J K,
      gradient (energyCoordinate J K hJ v) =ᵐ[μ] mesh.fields.gradient v) :
    DirichletSpaceCompatibility mesh form := by
  have hmass (v : V) : eLpNorm (i (J v)) 2 μ = ENNReal.ofReal ‖J v‖ := by
    rw [← Lp.enorm_def, ← ofReal_norm_eq_enorm, i.norm_map]
  refine ⟨?_, ?_, ?_⟩
  · intro a v z
    rw [hform]
    exact (Pairings.advective_holder μ _ _ _ 2 ∞ 2 2
      (Lp.aestronglyMeasurable _) (hgrad v) (Lp.aestronglyMeasurable _)
      (apply_nonneg mesh.supNorm _) (mul_nonneg hC (norm_nonneg _)) (norm_nonneg _)
      (hsup a) (hgrad2 v) (hmass z).le).trans_eq (by ring)
  · intro a v z
    rw [hform]
    exact (Pairings.advective_holder μ _ _ _ 2 2 1 ∞
      (Lp.aestronglyMeasurable _) (hgrad v) (Lp.aestronglyMeasurable _)
      (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)) (apply_nonneg mesh.supNorm _)
      (hmass a).le (hgrad2 v) (hsup z)).trans_eq (by ring)
  · intro a v z
    rw [hform, energyCoordinate_coe, energyCoordinate_coe, Pairings.advective, Pairings.advective]
    apply integral_congr_ae
    filter_upwards [mesh.physical_velocity a, mesh.physical_velocity z, hmesh v] with x ha hz hv
    rw [ha, hz, hv]

set_option maxHeartbeats 2500000 in
private theorem finite_element_trajectory_uniform {T C L₀ : ℝ}
    (hT : 0 ≤ T) (hC : 1 ≤ C) (hL₀ : 0 ≤ L₀) :
    ∃ Mreg ≥ 0, ∀ {V H E : Type}
      [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
      {μ : Measure E} {J : V →L[ℝ] H} {K : Submodule ℝ V} [FiniteDimensional ℝ K]
      {hJ : Function.Injective J} {i : H →ₗᵢ[ℝ] Lp E 2 μ} {h : ℝ}
      (M : DirichletFEMesh μ J K hJ i h C) (f₀ : H) (U : ℝ → massSpace J K),
      ‖f₀‖ ≤ L₀ → ‖continuousInverse J f₀‖ ≤ L₀ →
      U 0 = (massSpace J K).orthogonalProjection (continuousInverse J f₀) →
      (∀ t ∈ Icc 0 T, HasDerivWithinAt U
        (galerkinField (massStokes J K hJ) M.convection (U t)) (Icc 0 T) t) →
      ∀ t ∈ Icc 0 T, ‖U t‖ ≤ Mreg ∧ ‖massStokes J K hJ (U t)‖ ≤ Mreg := by
  have hC₀ : 0 ≤ C := by linarith
  let Cb := C ^ 2 + C * agmonCoefficient C + C * Real.sqrt C * gradientCoefficient C
  let Cinit := 1 + C ^ 2 * ((C ^ 2 * C + C) * C)
  let L := L₀ + Cinit * L₀
  have hCi : 0 ≤ Cinit := by dsimp [Cinit]; positivity
  have hCb : 0 ≤ Cb := by dsimp [Cb, agmonCoefficient, gradientCoefficient]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  obtain ⟨Mreg, hMreg, hbound⟩ := galerkin_uniform_regularity (ν := 1) hT (by norm_num)
    hCb hL
  refine ⟨Mreg, hMreg, ?_⟩
  intro V H E _ _ _ _ _ _ _ _ _ _ μ J K _ hJ i h M f₀ U hf₀ hu₀ hU₀ hU
  let D := energyCoordinate J K hJ
  let A := massStokes J K hJ
  let raw := restrictedConvectionLoad J K i M.fields.rawConvection
  let B := M.convection
  let I := i.toContinuousLinearMap.comp (massSpace J K).subtypeL
  have hI (z : massSpace J K) : ‖I z‖ = ‖z‖ := i.norm_map z
  have hphys := M.fields.physical_convection_bounds I M.physical_velocity hI
    (fun z => ‖D z‖) (fun z => M.supNorm (D z)) (fun z => M.velocity4 (D z))
    (fun z => M.grad4 (D z)) hC₀ (fun _ => norm_nonneg _)
    (fun _ => apply_nonneg M.supNorm _) (fun _ => apply_nonneg M.velocity4 _)
    (fun _ => apply_nonneg M.grad4 _) M.physical_sup M.physical_velocity4
    M.physical_gradient2 M.physical_gradient4
  have hprod₁ (a v : massSpace J K) : ‖raw a v‖ ≤ C * M.supNorm (D a) * ‖D v‖ :=
    (restrictedConvectionLoad_norm J K i M.fields.rawConvection a v).trans (hphys.1 a v)
  have hprod₄ (a v : massSpace J K) : ‖raw a v‖ ≤ C * M.velocity4 (D a) * M.grad4 (D v) :=
    (restrictedConvectionLoad_norm J K i M.fields.rawConvection a v).trans <|
      (hphys.2.1 a v).trans <| by
        simpa [mul_assoc] using le_mul_of_one_le_left
          (mul_nonneg (apply_nonneg M.velocity4 (D a : V)) (apply_nonneg M.grad4 (D v : V))) hC
  have htest (a v z : massSpace J K) : ⟪raw a v, (z : H)⟫ = ⟪M.fields.rawConvection a v, I z⟫ :=
    restrictedConvectionLoad_test J K i M.fields.rawConvection a v z
  have htri (a v : massSpace J K) : |⟪raw a v, (a : H)⟫| ≤ C * (M.velocity4 (D a) ^ 2 * ‖D v‖) := by
    rw [htest]
    simpa only [mul_assoc] using hphys.2.2.1 a v
  have hLady (a : massSpace J K) : M.velocity4 (D a) ^ 2 ≤ C * ‖a‖ * ‖D a‖ := by
    simpa only [D, energyCoordinate_coe] using M.ladyzhenskaya (D a)
  have hConvection := projectedConvection_bounds J K hJ M.fortin M.graphRegularity M.supNorm
    M.sobolev4 M.grad4 M.velocity4 raw M.mesh_pos hC₀ M.graph_nonneg M.stokes_regularity
    M.fortin_mass1 M.fortin_energy_stable M.fortin_mass2 M.fortin_energy2
    M.fortin_sobolev4_stable M.inverse_energy M.inverse_sup M.inverse_grad4 M.continuous_agmon
    M.continuous_gn M.interp_mass M.interp_energy M.gradient_le_sobolev4 hprod₁ hprod₄ htri hLady
  have hA (v : massSpace J K) : ⟪A v, v⟫ = 1 * ‖D v‖ ^ 2 := by
    simpa only [one_mul] using massStokes_inner_self J K hJ v
  have hSkew (a v : massSpace J K) : ⟪B a v, v⟫ = 0 := by
    linarith only [M.convection_skew a v v]
  have hm₀ : ‖U 0‖ ≤ L := by
    rw [hU₀]
    exact ((massSpace J K).norm_orthogonalProjection_apply_le _).trans
      (hu₀.trans (le_add_of_nonneg_right (mul_nonneg hCi hL₀)))
  have ha₀ : ‖A (U 0)‖ ≤ L := by
    rw [hU₀]
    have heq : (massSpace J K).orthogonalProjection (continuousInverse J f₀) =
        massEquiv J K hJ (massProjection J K hJ (continuousInverse J f₀)) :=
      (LinearEquiv.apply_symm_apply _ _).symm
    rw [heq, show A = massStokes J K hJ from rfl, massStokes_massEquiv]
    exact (initial_discrete_graph_bound J K hJ M.fortin M.graphRegularity M.mesh_pos
      hC₀ hC₀ hC₀ M.inverse_energy M.fortin_energy2 M.stokes_regularity f₀).trans
      ((mul_le_mul_of_nonneg_left hf₀ hCi).trans (le_add_of_nonneg_left hL₀))
  have data := hbound A B D U hA hSkew hConvection.1 hConvection.2.1 hConvection.2.2 hU hm₀ ha₀
  exact fun t ht => ⟨(data.1 t ht).1, (data.1 t ht).2.2.1⟩

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- Uniform Galerkin spatial error for the physical conforming Dirichlet mesh
and the actual Galerkin trajectory used in temporal convergence. `Cx` and
`Cgrad` depend on the declared reference, embedding, and initial data bounds,
with the mesh size chosen after those constants. The conclusion gives the
second-order mass error and first-order energy error at every time. -/
theorem finite_element_space_error {T C L₀ Mref : ℝ}
    (hT : 0 ≤ T) (hC : 1 ≤ C) (hL₀ : 0 ≤ L₀) (hMref : 0 ≤ Mref) :
    ∃ Cx ≥ 0, ∃ Cgrad ≥ 0, ∀ {V H E ι : Type}
      [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
      {μ : Measure E} {J : V →L[ℝ] H} {K : Submodule ℝ V} [FiniteDimensional ℝ K]
      {hJ : Function.Injective J} {i : H →ₗᵢ[ℝ] Lp E 2 μ} {h : ℝ}
      (b : HilbertBasis ι ℝ H) (f₀ : H) (mesh : DirichletFEMesh μ J K hJ i h C)
      (ref : DirichletExactSpaceData b J f₀ T C Mref) (_compat : DirichletSpaceCompatibility mesh ref.form)
      (U : ℝ → massSpace J K),
      ‖f₀‖ ≤ L₀ → ‖continuousInverse J f₀‖ ≤ L₀ →
      U 0 = (massSpace J K).orthogonalProjection (continuousInverse J f₀) →
      (∀ t ∈ Icc 0 T, HasDerivWithinAt U
        (galerkinField (massStokes J K hJ) mesh.convection (U t)) (Icc 0 T) t) →
      ∀ t ∈ Icc 0 T, ‖(U t : H) - J (ref.velocity t)‖ ≤ Cx * h ^ 2 ∧
        ‖(energyCoordinate J K hJ (U t) : V) - ref.velocity t‖ ≤ Cgrad * h := by
  have hC₀ : 0 ≤ C := by linarith
  let θ := 3 * Real.pi / 4
  have hθ₁ : Real.pi / 2 < θ := by dsimp [θ]; linarith [Real.pi_pos]
  have hθ₂ : θ < Real.pi := by dsimp [θ]; linarith [Real.pi_pos]
  obtain ⟨Md, hMd, hDiscrete⟩ := finite_element_trajectory_uniform hT hC hL₀
  obtain ⟨Mr, hMr, hReference⟩ := StrongGalerkinLimit.reference_bounds_uniform hT hMref
  let Ck := (C ^ 2 * C + C) * C
  let Cg := stokesContourConstant θ * Ck
  let Mf := L₀ + (1 + Real.sqrt T) * Mr
  let Cb := C * (agmonCoefficient C * Md + C * Mr)
  let Cx := 2 * ((2 * Ck + 2 * Cg) * Mf) * Real.exp (8 * Cb * (Cb + 1) * T)
  let Cgrad := C * (Cx + Ck * Mr) + C ^ 2 * Mr
  have hnCk : 0 ≤ Ck := by dsimp [Ck]; positivity
  have hnCg : 0 ≤ Cg := mul_nonneg (stokesContourConstant_nonneg hθ₁ hθ₂) hnCk
  have hnMf : 0 ≤ Mf := by dsimp [Mf]; positivity
  have hnCb : 0 ≤ Cb := by dsimp [Cb, agmonCoefficient]; positivity
  have hnCx : 0 ≤ Cx := by dsimp [Cx]; positivity
  refine ⟨Cx, hnCx, Cgrad, by dsimp [Cgrad]; positivity, ?_⟩
  intro V H E ι _ _ _ _ _ _ _ _ _ _ μ J K _ hJ i h b f₀ mesh ref compat U hf₀ hu₀ hU₀ hU
  let D := energyCoordinate J K hJ
  let P := (massSpace J K).starProjection
  let Ka := continuousInverse J
  let Kh := discreteInverse J K
  let Eh := ambientGalerkinFlow J K hJ
  let E := continuousStokesFlow b J
  let Ua := fun t ↦ (U t : H)
  let u := fun t ↦ J (ref.velocity t)
  let F := ref.force
  let raw := restrictedConvectionLoad J K i mesh.fields.rawConvection
  let Fh := fun t ↦ raw (U t) (U t)
  have hd := hDiscrete mesh f₀ U hf₀ hu₀ hU₀ hU
  obtain ⟨ha, df, hdf, _, hTV⟩ := hReference ref.limits (f := ref.force) (by
    intro t _
    abel)
  have hFint := (hdf 0 T le_rfl hT le_rfl).1
  have hFprim (t : ℝ) (ht : t ∈ Icc 0 T) : F t = F 0 + ∫ s in (0:ℝ)..t, df s := by
    have eq := (hdf 0 t le_rfl ht.1 ht.2).2
    change F t - F 0 = _ at eq
    rw [← eq]
    abel
  have hFc : ContinuousOn F (Icc 0 T) := continuousOn_of_time_primitive hT hFint fun t ht =>
    (hdf 0 t le_rfl ht.1 ht.2).2
  have hUaC : ContinuousOn Ua (Icc 0 T) := (massSpace J K).subtypeL.continuous.comp_continuousOn
    (fun t ht => (hU t ht).continuousWithinAt)
  have huC : ContinuousOn u (Icc 0 T) := fun t ht => (ref.evolution t ht).continuousWithinAt
  have hFhC : ContinuousOn Fh (Icc 0 T) := by
    have hUC : ContinuousOn U (Icc 0 T) := fun t ht => (hU t ht).continuousWithinAt
    exact (continuousOn_const.clm_apply hUC).clm_apply hUC
  obtain ⟨hKa, hKh⟩ := variational_inverses_positive J K
  have hProj : P * Kh = Kh := mass_projection_discrete_inverse J K
  have hP : ‖P‖ ≤ 1 := (massSpace J K).starProjection_norm_le
  have hDelta : ‖Kh - Ka‖ ≤ Ck * h ^ 2 := stokes_inverse_approximation J K
    mesh.fortin mesh.graphRegularity mesh.mesh_pos.le hC₀ hC₀ mesh.fortin_energy2 mesh.stokes_regularity
  have hEh₀ : Eh 0 = P := ambient_galerkin_flow_zero J K hJ
  have hE₀ : E 0 = 1 := by simp [E, continuousStokesFlow]
  have hEhEq (s : ℝ) (hs : 0 < s) : Eh s = realOperatorCfc b (inverseHeat s) Kh :=
    ambient_galerkin_flow_eq_cfc J K hJ b hs
  have hEEq (s : ℝ) (hs : 0 < s) : E s = realOperatorCfc b (inverseHeat s) Ka := by
    simp [E, Ka, continuousStokesFlow, hs]
  have hEh (t : ℝ) (ht : t ∈ Icc 0 T) : ‖Eh t‖ ≤ 1 := by
    rcases ht.1.eq_or_lt with ht₀ | htpos
    · rwa [← ht₀, hEh₀]
    · rw [hEhEq t htpos]
      exact real_inverse_heat_contractive b Kh hKh htpos
  have hE (t : ℝ) (ht : t ∈ Icc 0 T) : ‖E t‖ ≤ 1 := by
    rcases ht.1.eq_or_lt with ht₀ | htpos
    · rw [← ht₀, hE₀]
      exact ContinuousLinearMap.norm_id_le
    · rw [hEEq t htpos]
      exact real_inverse_heat_contractive b Ka hKa htpos
  have hG (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖integratedStokes Kh (Eh t) - integratedStokes Ka (E t)‖ ≤ Cg * h ^ 2 := by
    rcases ht.1.eq_or_lt with ht₀ | htpos
    · rw [← ht₀, hEh₀, hE₀]
      simp only [integratedStokes, hProj, one_mul, sub_self, norm_zero]
      positivity
    · rw [hEhEq t htpos, hEEq t htpos]
      exact (real_integrated_stokes_contour_bound b Kh Ka hKh hKa htpos hθ₁ hθ₂).trans <|
        (mul_le_mul_of_nonneg_left hDelta (stokesContourConstant_nonneg hθ₁ hθ₂)).trans_eq (by
          dsimp [Cg]; ring)
  have hEzero : E 0 * Ka = Ka := by simp [hE₀]
  have hEhzero : Eh 0 * Kh = Kh := by rwa [hEh₀]
  have prim (t : ℝ) (ht : 0 ≤ t) := real_inverse_heat_difference_integral b Kh Ka hKh hKa Eh E
    hEhEq hEEq hEhzero hEzero ht
  have htrace (t : ℝ) (ht : t ∈ Icc 0 T) : Ua t = Eh t (P (Ka f₀)) -
      ∫ s in (0:ℝ)..t, Eh (t-s) (Fh s) := by
    simpa only [Ua, Eh, P, Fh, Ka, Submodule.starProjection_apply] using
      ambient_galerkin_mild J K hJ raw U (continuousInverse J f₀) ht hU₀ hU
  have hdom (t : ℝ) (ht : t ∈ Icc 0 T) : Ka (ref.stokes t) = u t :=
    congrArg J (ref.reconstruction t ht).symm
  have hu0 : u 0 = Ka f₀ := congrArg J ref.initial
  have hMild (t : ℝ) (ht : t ∈ Icc 0 T) : u t = E t (Ka f₀) -
      ∫ s in (0:ℝ)..t, E (t-s) (F s) := by
    rw [← hu0]
    exact real_inverse_heat_mild b Ka hKa E hEEq hE₀ u ref.stokes F hdom ref.evolution
      (hFc.intervalIntegrable_of_Icc hT) t ht
  have normExactSup (s : ℝ) (hs : s ∈ Icc 0 T) : mesh.supNorm (ref.velocity s) ≤ C * Mr := by
    have hg := mesh.continuous_agmon (ref.stokes s)
    rw [← ref.reconstruction s hs] at hg
    have hGraph := mesh.stokes_regularity (ref.stokes s)
    rw [← ref.reconstruction s hs] at hGraph
    have hGraph₀ : 0 ≤ mesh.graphRegularity (ref.velocity s) := by
      rw [ref.reconstruction s hs]
      exact mesh.graph_nonneg (ref.stokes s)
    have hN : ‖J (ref.velocity s)‖ ≤ Mr := (ha s hs).1
    have hL : ‖ref.stokes s‖ ≤ Mr := (ha s hs).2.2.1
    have hG' := hGraph.trans (mul_le_mul_of_nonneg_left hL hC₀)
    apply (sq_le_sq₀ (apply_nonneg mesh.supNorm _) (mul_nonneg hC₀ hMr)).mp
    calc
      _ ≤ _ := hg
      _ ≤ C * Mr * (C * Mr) := by gcongr
      _ = _ := by ring
  have normDiscreteSup (s : ℝ) (hs : s ∈ Icc 0 T) : mesh.supNorm (D (U s)) ≤ agmonCoefficient C * Md := by
    have hsqrt : Real.sqrt (‖U s‖ * ‖massStokes J K hJ (U s)‖) ≤ Md :=
      (Real.sqrt_le_sqrt (mul_le_mul (hd s hs).1 (hd s hs).2 (norm_nonneg _) hMd)).trans_eq
        (Real.sqrt_mul_self hMd)
    exact (mesh.graphSobolev hC₀ (U s)).1.trans
      (mul_le_mul_of_nonneg_left hsqrt (by unfold agmonCoefficient; positivity))
  have hnl (t : ℝ) (ht : t ∈ Icc 0 T) (s : ℝ) (hs : s ∈ Ioo 0 t) :
      ‖Eh (t - s) (Fh s - F s)‖ ≤ Cb * ((t - s) ^ (-(1 / 2) : ℝ) * ‖Ua s - u s‖) := by
    have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
    have hRaw (z : massSpace J K) : ⟪raw (U s) (U s), (z : H)⟫ =
        ref.form (D (U s)) (D (U s)) (D z) := by
      rw [← projectedConvection_test J K raw, show projectedConvection J K raw = mesh.convection from rfl,
        mesh.convection_test, compat.form_eq]
    have hForce (z : massSpace J K) : ⟪F s, (z : H)⟫ =
        ref.form (ref.velocity s) (ref.velocity s) (D z) := by
      rw [← energyCoordinate_coe J K hJ z]
      exact ref.force_test s hsT (D z)
    have hFirst (v z : V) : |ref.form (ref.velocity s) v z| ≤
        C * mesh.supNorm (ref.velocity s) * ‖v‖ * ‖J z‖ := by
      rw [ref.reconstruction s hsT]
      exact compat.holder_first (regularReconstruction J K (ref.stokes s)) v z
    have hLast (a v : V) : |ref.form a v (D (U s))| ≤
        C * ‖J a‖ * ‖v‖ * mesh.supNorm (D (U s)) :=
      compat.holder_last a v (regularDiscreteVelocity J K (D (U s)))
    have hSum : 0 ≤ mesh.supNorm (D (U s)) + mesh.supNorm (ref.velocity s) :=
      add_nonneg (apply_nonneg mesh.supNorm _) (apply_nonneg mesh.supNorm _)
    refine (ambient_convection_smoothing J K hJ ref.form mesh.supNorm hC₀ (sub_pos.mpr hs.2)
      ref.form_skew raw (U s) (ref.velocity s) (F s) hSum hFirst hLast hRaw hForce).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add (normDiscreteSup s hsT) (normExactSup s hsT)) hC₀)
      (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) (norm_nonneg _))
  have hintegrable (t : ℝ) (ht : t ∈ Icc 0 T) {G : ℝ → H} (hG : ContinuousOn G (Icc 0 T)) :
      IntervalIntegrable (fun s ↦ Eh (t-s) (G s)) volume 0 t ∧
      IntervalIntegrable (fun s ↦ E (t-s) (G s)) volume 0 t := by
    have hGI : IntervalIntegrable G volume 0 t :=
      (hG.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    exact ⟨real_inverse_heat_convolution_integrable b Kh hKh Eh hEhEq G ht.1 hGI,
      real_inverse_heat_convolution_integrable b Ka hKa E hEEq G ht.1 hGI⟩
  have massError := spatial_from_mild_solutions Eh E P Kh Ka Ua u Fh F (fun t => df t) f₀
    (h := h) (M := Mf) hT hnCk hnCg hnCb hProj hP hEh hDelta (hf₀.trans (le_add_of_nonneg_right (by positivity)))
    hG (fun t ht => (prim t ht.1).2) hFint hFprim
    (by
      have hf0 := (ha 0 ⟨le_rfl, hT⟩).2.2.2
      dsimp [Mf]
      linarith only [hf0, hTV, hL₀])
    (prim T hT).1 hE htrace hMild (hUaC.sub huC)
    (fun t ht => ⟨(hintegrable t ht hFhC).1, (hintegrable t ht hFc).1, (hintegrable t ht hFc).2⟩)
    hnl
  intro t ht
  refine ⟨massError t ht, ?_⟩
  have massRitz : ‖J (ref.velocity t - K.starProjection (ref.velocity t))‖ ≤ (Ck * Mr) * h ^ 2 := by
    rw [ref.reconstruction t ht, map_sub]
    change ‖(Ka - Kh) (ref.stokes t)‖ ≤ _
    have hRev : ‖Ka - Kh‖ ≤ Ck * h ^ 2 := by rwa [norm_sub_rev]
    exact ((Ka - Kh).le_opNorm _).trans <|
      (mul_le_mul hRev (ha t ht).2.2.1 (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have gradientRitz : ‖ref.velocity t - K.starProjection (ref.velocity t)‖ ≤ C ^ 2 * Mr * h := by
    rw [ref.reconstruction t ht]
    have hApprox := projection_error_le K (J.adjoint (ref.stokes t)) (mesh.fortin (J.adjoint (ref.stokes t))).property
    calc
      _ ≤ _ := hApprox.trans (mesh.fortin_energy2 (ref.stokes t))
      _ ≤ C * h * (C * Mr) := mul_le_mul_of_nonneg_left
        ((mesh.stokes_regularity (ref.stokes t)).trans (mul_le_mul_of_nonneg_left (ha t ht).2.2.1 hC₀))
        (mul_nonneg hC₀ mesh.mesh_pos.le)
      _ = _ := by ring
  have massE : ‖J ((D (U t) : V) - ref.velocity t)‖ ≤ Cx * h ^ 2 := by
    rw [map_sub, energyCoordinate_coe J K hJ]
    exact massError t ht
  exact spatial_energy_from_mass J K (D (U t)) (ref.velocity t) (D (U t)).property
    mesh.mesh_pos hC₀ (fun v hv => mesh.inverse_energy ⟨v, hv⟩) massE massRitz gradientRitz

end LRISAV.FiniteElement
