import CNSAV.PaperTheorem
import CNSAV.RoughBessel
import CNSAV.RoughStream
import CNSAV.RoughProjection

/-! Failure of uniform strong stability for the fixed singular datum. The analytic
realization in the physical domain supplies polar integration, disjoint support
and spatial estimates. The discrete load, strong sum and trajectory are those of
the graded CN–SAV scheme. -/

namespace CNSAV.Rough
open Filter
open scoped Topology RealInnerProductSpace
noncomputable section

variable {X E : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Continuous realization of the stream functions. The mass and pairing inputs
are the change of variables to polar coordinates before computing any derivatives
or evaluating the angular or radial integrals. The last two estimates use H¹
continuity and the W¹∞ scaling of the unnormalized tests, respectively. -/
structure Annuli (inc : X →L[ℝ] E) (B : X →L[ℝ] X →L[ℝ] StrongDual ℝ X)
    (u : X) (w : ℕ → X) (R K : ℝ) : Prop where
  /-- The support disk has positive radius. -/
  radius : 0 < R
  /-- Fixed norm bound for the initial velocity. -/
  datum : ‖u‖ ≤ K
  /-- Distinct test velocities have disjoint supports up to null sets. -/
  disjoint : Pairwise fun i j => ⟪inc (w i), inc (w j)⟫ = 0
  /-- Polar representation of the mass integral. -/
  mass : ∀ j, ‖inc (w j)‖ ^ 2 = streamMass R j
  /-- Polar representation of the advective integral for the solenoidal datum. -/
  polar : ∀ j, B u u (w j) = streamMoment R j
  /-- Sobolev bound on the skew trilinear form. -/
  bounded : ∀ x y z, |B x y z| ≤ K * ‖x‖ * ‖y‖ * ‖z‖
  /-- Integration by parts against the smooth annular probe puts the first
  argument x in the mass norm in both terms. -/
  smooth : ∀ j x y, |B x y (w j)| + |B y x (w j)| ≤
    K * Real.exp (2 * (j : ℝ)) * ‖inc x‖ * ‖y‖

variable {inc : X →L[ℝ] E} {B : X →L[ℝ] X →L[ℝ] StrongDual ℝ X}
  {u : X} {w : ℕ → X} {R K : ℝ}

/-- The common annular probes form an orthonormal family after division by
their shared mass norm. They can be reused for other initial velocities. -/
theorem normalized_tests {v : ℕ → E} (mass : ∀ j, ‖v j‖ ^ 2 = annulusMass)
    (disjoint : Pairwise fun i j => ⟪v i, v j⟫ = 0) :
    Orthonormal ℝ (fun j => scale⁻¹ • v j) := by
  have pos := scale_pos
  constructor
  · intro i
    have hi : ‖v i‖ = scale := by
      unfold scale
      rw [← mass i, Real.sqrt_sq (norm_nonneg _)]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr pos), hi, inv_mul_cancel₀ pos.ne']
  · intro i j hij
    rw [real_inner_smul_left, real_inner_smul_right, disjoint hij, mul_zero, mul_zero]

variable [CompleteSpace E]

/-- Quantitative lower bound for the first unfiltered load on every sufficiently
fine mesh. The constants precede the discrete spaces and do not involve time. -/
theorem load_lower (D : Annuli inc B u w R K) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ),
      ∀ {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
        (J : H ≃L[ℝ] V) (mass : V →ₗᵢ[ℝ] E) (energy : H →ₗᵢ[ℝ] X)
        (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H),
        Approximation inc B u w K h J mass energy b →
        let p := J (energyProjection J mass (inc u))
        c * Real.log (1 / h) ^ (1/3 : ℝ) ≤ ‖convectionOperator J b p p‖ ^ 2 := by
  have hk := (norm_nonneg _).trans D.datum
  have hc : 0 ≤ transferConstant K := by unfold transferConstant; positivity
  obtain ⟨c, pos, bound⟩ := log_lower scale_pos hc moment moment_lower
  refine ⟨c, pos, ?_⟩
  filter_upwards [bound, self_mem_nhdsWithin] with h bh hh
  intro H V _ _ _ _ _ J mass energy b A p
  let G := convectionOperator J b p p
  rw [← mass.norm_map G]
  apply bh _ (mass G) (normalized_tests (v := fun i => inc (w i))
    (fun i => (D.mass i).trans (stream_mass D.radius i)) D.disjoint)
  intro j
  rw [real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ scale_pos.ne', one_mul,
    ← stream_moment D.radius j, ← D.polar j]
  exact pairing_error A hk hh D.datum D.bounded D.smooth j

/-- A computed value of the strong sum. All mesh-dependent spaces, operators
and nodes are local to the witness. M is the uniform scalar rate bound supplied
by the temporal theorem. No bound on the convective load is assumed. -/
inductive Computed (inc : X →L[ℝ] E) (B : X →L[ℝ] X →L[ℝ] StrongDual ℝ X)
    (u : X) (w : ℕ → X) (K M h : ℝ) : ℝ → ℝ → Prop where
  /-- An actual trajectory with startup step t 1 and its full discrete strong sum. -/
  | trajectory {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      {J : H ≃L[ℝ] V} {mass : V →ₗᵢ[ℝ] E} {energy : H →ₗᵢ[ℝ] X}
      {b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H} {N : ℕ} {t : ℕ → ℝ}
      {γ : ℝ} {U : ℕ → V} {S : ℕ → ℝ}
      (A : Approximation inc B u w K h J mass energy b)
      (nonneg : 0 ≤ γ) (zero : t 0 = 0) (mono : StrictMono t)
      (sol : Trajectory (N+2) t 1 γ (J (energyProjection J mass (inc u)))
        (fun v z => stiffnessForm J v z) (fun x y z => convectionForm J b x y z) U S)
      (rate : |(S 1 - S 0) / t 1| ≤ M) :
      Computed inc B u w K M h (t 1) (strongSum (N+2) t J U S)

/-- The full strong sum is at least a constant times the startup step times
the cube root of log(1/h), uniformly in all resolved meshes and time grids. -/
theorem strong_lower (D : Annuli inc B u w R K) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), ∀ {M δ W : ℝ},
      Computed inc B u w K M h δ W → δ * (2 * (1 + M)) ≤ 1 →
      c * (δ * Real.log (1 / h) ^ (1/3 : ℝ)) ≤ W := by
  obtain ⟨c, cp, bound⟩ := load_lower D
  refine ⟨c / 8, by positivity, ?_⟩
  filter_upwards [bound] with h bh
  intro M δ W run small
  cases run with
  | @trajectory H V _ _ _ _ _ _ J mass energy b N t γ U S A nonneg zero mono sol rate =>
    have hδ : 0 < t 1 := zero ▸ mono (show (0 : ℕ) < 1 by decide)
    have lower := first_load_le_strong_sum J b nonneg zero mono sol
      (first_scalar_lower hδ sol.initialS small rate)
    have load := bh J mass energy b A
    simp only [stepLoad, history, show (0 : ℕ) < 2 by decide, if_true, sol.initialU] at lower
    linarith only [lower, mul_le_mul_of_nonneg_left load hδ.le]

/-- Along any mesh family with diverging weighted logarithm the complete
strong sum tends to infinity, including simultaneous space and time refinement. -/
theorem strong_failure (D : Annuli inc B u w R K) {ι : Type*} {l : Filter ι}
    {h δ W : ι → ℝ} {M : ℝ} (fine : Tendsto h l (𝓝[>] (0 : ℝ)))
    (runs : ∀ᶠ i in l, Computed inc B u w K M (h i) (δ i) (W i))
    (small : ∀ᶠ i in l, δ i * (2 * (1 + M)) ≤ 1)
    (growth : Tendsto (fun i => δ i * Real.log (1 / h i) ^ (1/3 : ℝ)) l atTop) :
    Tendsto W l atTop := by
  obtain ⟨c, cp, bound⟩ := strong_lower D
  refine tendsto_atTop_mono' l ?_ (growth.const_mul_atTop cp)
  filter_upwards [fine.eventually bound, runs, small] with i hi run hs
  exact hi run hs

/-- In particular every fixed admissible small time grid gives divergence
under spatial refinement, however slowly the mesh width tends to zero. -/
theorem fixed_grid_failure (D : Annuli inc B u w R K) {ι : Type*} {l : Filter ι}
    {h W : ι → ℝ} {M δ : ℝ} (fine : Tendsto h l (𝓝[>] (0 : ℝ)))
    (runs : ∀ᶠ i in l, Computed inc B u w K M (h i) δ (W i))
    (pos : 0 < δ) (small : δ * (2 * (1 + M)) ≤ 1) : Tendsto W l atTop := by
  apply strong_failure D fine runs (Eventually.of_forall fun _ => small)
  have ht := Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp fine)
  simpa only [Function.comp_def, one_div] using
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/3)).comp ht).const_mul_atTop pos

/-- A concrete joint refinement: any admissible family with δ tending to zero
and h ≤ exp(−δ⁻⁶) has divergent strong sums. The weighted logarithm then
dominates 1/δ, and the scalar rate bound M is fixed before refinement. -/
theorem joint_failure (D : Annuli inc B u w R K) {ι : Type*} {l : Filter ι}
    {h δ W : ι → ℝ} {M : ℝ} (time : Tendsto δ l (𝓝[>] (0 : ℝ)))
    (meshes : ∀ᶠ i in l, 0 < h i ∧ h i ≤ Real.exp (-((δ i)⁻¹ ^ 6)))
    (runs : ∀ᶠ i in l, Computed inc B u w K M (h i) (δ i) (W i)) :
    Tendsto W l atTop := by
  have hi := tendsto_inv_nhdsGT_zero.comp time
  have hd := tendsto_nhdsWithin_iff.mp time
  have powers : Tendsto (fun i => (δ i)⁻¹ ^ 6) l atTop :=
    (tendsto_pow_atTop (by decide : (6 : ℕ) ≠ 0)).comp hi
  have fine : Tendsto h l (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, meshes.mono fun i hm => hm.1⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp powers))
      (meshes.mono fun _ hm => hm.1.le) (meshes.mono fun _ hm => hm.2)
  refine strong_failure D fine runs ?_ ?_
  · have sm := hd.1.mul_const (2 * (1 + M))
    rw [zero_mul] at sm
    exact (sm.eventually_lt_const zero_lt_one).mono fun _ hs => hs.le
  · apply tendsto_atTop_mono' l _ hi
    filter_upwards [meshes, hd.2] with i hm hp
    change 0 < δ i at hp
    have hlog := Real.log_le_log hm.1 hm.2
    rw [Real.log_exp] at hlog
    have lb : (δ i)⁻¹ ^ 6 ≤ Real.log (1 / h i) := by
      rw [one_div, Real.log_inv]
      linarith
    have cube : ((δ i)⁻¹ ^ 6) ^ (1/3 : ℝ) = (δ i)⁻¹ ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have hc := Real.rpow_le_rpow (by positivity) lb (by norm_num : (0 : ℝ) ≤ 1/3)
    rw [cube] at hc
    exact le_trans (le_of_eq (show (δ i)⁻¹ = δ i * ((δ i)⁻¹ ^ 2) by field_simp))
      (mul_le_mul_of_nonneg_left hc hp.le)

/-- On the same trajectory, the main graded-mesh theorem supplies the scalar
rate, the nodal bounds and the solution used in the strong-sum lower bound.
All thresholds and constants are fixed before either mesh or the discrete spaces.
The endpoint exponent retains the exact-divergence requirement. -/
theorem graded_separation (D : Annuli inc B u w R K)
    {Q : Type} [AddCommGroup Q] [Module ℝ Q] (div : X →ₗ[ℝ] Q →ₗ[ℝ] ℝ)
    (hu : u ∈ solenoidalSpace div) (T α G Dg Rg Pg g V₀ S₀ γ C : ℝ)
    (hT : 0 < T) (ar : 3/4 ≤ α ∧ α < 1) (hG : 0 ≤ G) (hR : 0 ≤ Rg)
    (hg : 0 < g) (hγ : 0 < γ) (hC : 1 ≤ C) :
    ∃ τ₀ > 0, ∃ M ≥ 0, ∃ L ≥ 0, ∃ c > 0, ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ),
      ∀ {H V Ω F : Type}
        [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
        [MeasurableSpace Ω] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
        (N : ℕ) (t : ℕ → ℝ) (τ χ : ℝ) (J : H ≃L[ℝ] V) (mass : V →ₗᵢ[ℝ] E)
        (energy : H →ₗᵢ[ℝ] X) (Xh : Submodule ℝ X) (Qh : Submodule ℝ Q)
        (grad4 : Seminorm ℝ X) (linf : Seminorm ℝ V) (l4 : V → ℝ) (μ : MeasureTheory.Measure Ω)
        (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H),
        TwoSidedMesh N t T τ α G Dg Rg Pg g V₀ S₀ → τ ≤ τ₀ →
        MixedStokesLiftAssumptions J mass energy inc Xh Qh div grad4 h C →
        Approximation inc B u w K h J mass energy b →
        ∀ spatial : SobolevInputs (F := F) J mass energy inc grad4 linf l4 μ b h C ((2*α-3/2)/4) χ,
        (α = 3/4 → ∀ v, spatial.fields.divergence v =ᵐ[μ] 0) →
        ∃ (U : ℕ → V) (S : ℕ → ℝ),
          Trajectory (N+2) t 1 γ (J (energyProjection J mass (inc u)))
            (fun v z => stiffnessForm J v z) (fun x y z => convectionForm J b x y z) U S ∧
          (∀ i ≤ N+2, ‖J.symm (U i)‖ ≤ M) ∧
          (∀ i ≤ N+2, Real.sqrt (min 1 (t i)) * (linf (U i))^2 ≤ L) ∧
          Computed inc B u w K M h (t 1) (strongSum (N+2) t J U S) ∧
          c * (t 1 * Real.log (1 / h) ^ (1/3 : ℝ)) ≤ strongSum (N+2) t J U S := by
  obtain ⟨τ₀, hτ, M, hM, L, hL, main⟩ := main_on_graded_mixed_mesh T α G Dg Rg Pg g V₀ S₀ γ C K
    hT ar hG hR hg hγ hC ((norm_nonneg u).trans D.datum)
  obtain ⟨_, _, run⟩ := main 0 le_rfl
  obtain ⟨c, hc, lower⟩ := strong_lower D
  refine ⟨min τ₀ (1 / (2 * (1 + M))), lt_min hτ (by positivity), M, hM, L, hL, c, hc, ?_⟩
  filter_upwards [lower, self_mem_nhdsWithin] with h low hh
  intro H V Ω F _ _ _ _ _ _ _ _ _ _ N t τ χ J mass energy Xh Qh grad4 linf l4 μ b
    mesh small lift approx spatial endpoint
  obtain ⟨_, _, _, _, U, S, _, sol, _, nodes, _, rates, _, _, _, vmax, _⟩ :=
    run (F := F) N t τ h χ J mass energy inc Xh Qh div grad4 linf l4 μ b ⟨u, hu⟩
      mesh hh (le_min_iff.mp small).1 lift spatial endpoint D.datum
  have rate := (le_add_of_nonneg_left (norm_nonneg _)).trans (rates 0 (by omega))
  simp only [stepSize, zero_add, mesh.zero, sub_zero] at rate
  have computed := Computed.trajectory approx hγ.le mesh.zero mesh.increasing sol rate
  exact ⟨U, S, sol, nodes, vmax, computed, low computed ((le_div_iff₀ (by positivity)).mp
    (mesh.start_le.trans (le_min_iff.mp small).2))⟩

end
end CNSAV.Rough
