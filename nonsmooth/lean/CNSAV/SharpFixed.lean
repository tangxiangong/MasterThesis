import CNSAV.SharpBall
import CNSAV.SharpCapEnergy
import CNSAV.SharpTransfer
import CNSAV.SharpStrong

/-! Matching estimates for the squared initial load of the single, fixed velocity
of Section 7.2. The annular lower bound and the capped comparison use the same
projection, mesh, and trilinear form. -/

namespace CNSAV.Rough
open Filter
open scoped Topology
noncomputable section

private theorem cap_amplitude {χ : ℝ → ℝ} {A : ℝ} (hc : Cutoff χ A) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ L : ℝ, 4 ≤ L → ∀ s : ℝ, 2 ≤ s →
      let f := cappedProfile profile χ L
      |f s| + |deriv f s| ≤ D * L ^ (1/3 : ℝ) := by
  obtain ⟨K, hk, profileBound⟩ := profile_bounds
  obtain ⟨C, cp, bound⟩ :=
    capped_bounds hk (fun _ hs => profile_smooth_three hs) profileBound hc
  refine ⟨1 + K + 3*C, by linarith, ?_⟩
  intro L hl s hs f
  have lp : 0 < L := by linarith
  have big := Real.one_le_rpow (by linarith : 1 ≤ L) (by norm_num : (0 : ℝ) ≤ 1/3)
  by_cases near : s ≤ L+1
  · obtain ⟨bf, bg⟩ := (bound L hl).2 s hs near
    have hlp : s ^ (1/3 : ℝ) ≤ 2 * L ^ (1/3 : ℝ) := by
      calc
        _ ≤ (2 * L) ^ (1/3 : ℝ) :=
          Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
        _ ≤ _ := by
          rw [Real.mul_rpow (by norm_num) lp.le]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) (by positivity)
    have d : |deriv f s| ≤ C :=
      (le_trans (le_trans (le_add_of_nonneg_right (abs_nonneg _))
        (le_add_of_nonneg_right (abs_nonneg _))) bg).trans
          (mul_le_of_le_one_right cp.le (Real.rpow_le_one_of_one_le_of_nonpos
            (by linarith) (by norm_num)))
    have v : |f s| ≤ C * (2 * L ^ (1/3 : ℝ)) := bf.trans (mul_le_mul_of_nonneg_left hlp cp.le)
    linarith only [v, d, mul_le_mul_of_nonneg_left big cp.le,
      mul_nonneg (by linarith : 0 ≤ 1 + K) (zero_le_one.trans big)]
  · obtain ⟨he, hd, _⟩ := capped_flat (F := profile) hc (lt_of_not_ge near)
    change |f s| + |deriv f s| ≤ _
    rw [show f s = _ from he, show deriv f s = _ from hd, abs_zero, add_zero]
    exact ((profileBound L (by linarith)).1).trans
      (mul_le_mul_of_nonneg_right (by linarith) (zero_le_one.trans big))

variable {X E H V : Type}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Geometric input for the continuous velocity v made from a capped stream
profile f at L = log(1/h). The estimates are BEFORE bounding the one-dimensional
integrals. K absorbs the fixed disk, the smooth outer annulus, the order-two
Stokes approximation constant and the pointwise product bound. -/
structure CapRealization (inc : X →L[ℝ] E) (T : X →ₗ[ℝ] X →ₗ[ℝ] X →ₗ[ℝ] ℝ)
    (u v : X) (f : ℝ → ℝ) (K h L : ℝ) (J : H ≃L[ℝ] V)
    (mass : V →ₗᵢ[ℝ] E) (energy : H →ₗᵢ[ℝ] X) : Prop where
  /-- Inner disk area scales as h² under logarithmic translation. -/
  tail : (‖inc (u-v)‖ / h)^2 ≤ K * tailCost f L
  /-- The Stokes approximation error is bounded by the scaled Hessian integral. -/
  comparison : SmoothApproximation inc v h (K * bend f L) J mass energy
  /-- Polar coordinate estimate for the continuous quadratic load of v. -/
  work : ∀ z, (T v v z)^2 ≤ K * workCost f L * ‖inc z‖^2
  /-- L∞–L²–L² product estimate, given a bound on the polar components. -/
  amplitude : ∀ D : ℝ, 1 ≤ D → (∀ s : ℝ, 2 ≤ s → |f s| + |deriv f s| ≤ D) →
    ∀ x z, |T v x z| ≤ K * D * ‖x‖ * ‖inc z‖

private theorem unscale {x K C M a L : ℝ} (hk : 0 ≤ K) (hc : 0 ≤ C) (hl : 0 < L)
    (hm : Real.sqrt (K*C) ≤ M) (bound : x^2 ≤ K * a) (cost : a ≤ C * L ^ (-4/3 : ℝ)) :
    x ≤ M * L ^ (-2/3 : ℝ) := by
  apply le_of_sq_le_sq _ (mul_nonneg ((Real.sqrt_nonneg _).trans hm) (by positivity))
  calc
    _ ≤ K * (C * L ^ (-4/3 : ℝ)) := bound.trans (mul_le_mul_of_nonneg_left cost hk)
    _ = (Real.sqrt (K*C) * L ^ (-2/3 : ℝ))^2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), pow_two, ← Real.rpow_add hl,
        show (-2/3 : ℝ) + -2/3 = -4/3 by norm_num, mul_assoc]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hm (by positivity)) 2

variable [CompleteSpace E] {inc : X →L[ℝ] E} {B : X →L[ℝ] X →L[ℝ] StrongDual ℝ X}
  {u : X} {w : ℕ → X} {R K : ℝ}

/-- Two-sided estimate for the same fixed datum. All constants precede h and
the discrete spaces. The auxiliary cap is used solely to estimate the load
of the unmodified mass projection. -/
theorem sharp_fixed_load (D : Annuli inc B u w R K) {χ : ℝ → ℝ} {A : ℝ}
    (hc : Cutoff χ A) :
    ∃ c > 0, ∃ C > 0, ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ),
      ∀ {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
        (J : H ≃L[ℝ] V) (mass : V →ₗᵢ[ℝ] E) (energy : H →ₗᵢ[ℝ] X)
        (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H) (T : X →ₗ[ℝ] X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (v : X),
        let L := Real.log (1/h)
        Approximation inc B u w K h J mass energy b →
        ProductTests inc B T energy K h →
        CapRealization inc T u v (cappedProfile profile χ L) K h L J mass energy →
        c * L ^ (1/3 : ℝ) ≤ ‖ballLoad inc J mass b u‖^2 ∧
        ‖ballLoad inc J mass b u‖^2 ≤ C * L ^ (1/3 : ℝ) := by
  obtain ⟨c, cp, low⟩ := load_lower D
  have hk := (norm_nonneg _).trans D.datum
  obtain ⟨C, hC, costs⟩ := cap_energy hc
  obtain ⟨Y, hY, amp⟩ := cap_amplitude hc
  let M := Real.sqrt (K*C) + K*C + K*Y + 1
  have yp : 0 < Y := zero_lt_one.trans_le hY
  have hm : 0 < M := by unfold M; positivity
  have me : Real.sqrt (K*C) ≤ M := by unfold M; linarith [mul_nonneg hk hC.le, mul_nonneg hk yp.le]
  have mw : K*C ≤ M := by unfold M; linarith [Real.sqrt_nonneg (K*C), mul_nonneg hk yp.le]
  have ma : K*Y ≤ M := by unfold M; linarith [Real.sqrt_nonneg (K*C), mul_nonneg hk hC.le]
  have hlog : Tendsto (fun h : ℝ => Real.log (1/h)) (𝓝[>] (0 : ℝ)) atTop := by
    simpa only [one_div, Function.comp_def] using
      Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  refine ⟨c, cp, fixedConstant K M, by unfold fixedConstant; positivity, ?_⟩
  filter_upwards [low, hlog.eventually_ge_atTop 4, self_mem_nhdsWithin] with h lower hl hh
  intro H V _ _ _ _ _ J mass energy b T v L approx tests geom
  refine ⟨lower J mass energy b approx, ?_⟩
  change 4 ≤ L at hl
  have lp : 0 < L := by linarith
  have hp : 0 < h := hh
  have one : 1 ≤ L := by linarith
  have big := Real.one_le_rpow one (by norm_num : (0 : ℝ) ≤ 1/3)
  have small : L ^ (1/3 : ℝ) * L ^ (-2/3 : ℝ) ≤ 1 := by
    rw [← Real.rpow_add lp]
    exact Real.rpow_le_one_of_one_le_of_nonpos one (by norm_num)
  obtain ⟨tail, bendBound, work⟩ := costs L hl
  apply cap_transfer (v := v) approx tests hk hp hm.le big (by positivity) small
  · rw [mul_comm h, ← div_le_iff₀ hp]
    exact unscale hk hC.le lp me geom.tail tail
  · obtain ⟨a, ha⟩ := geom.comparison
    refine ⟨a, ?_, ?_⟩
    · rw [mul_comm h, ← div_le_iff₀ hp]
      exact unscale hk hC.le lp me ((le_add_of_nonneg_right (sq_nonneg _)).trans ha) bendBound
    · exact unscale hk hC.le lp me ((le_add_of_nonneg_left (sq_nonneg _)).trans ha) bendBound
  · intro x z
    apply (geom.amplitude _ (one_le_mul_of_one_le_of_one_le hY big) (amp L hl) x z).trans
    rw [← mul_assoc K Y]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ma (by positivity)) (norm_nonneg _)) (norm_nonneg _)
  · intro z
    apply (geom.work z).trans
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply (mul_le_mul_of_nonneg_left work hk).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right mw (by positivity)

/-- Matching strong-sum bounds for the fixed singular velocity on actual
graded trajectories, with no relation between the spatial and temporal meshes. -/
theorem sharp_fixed_strong (D : Annuli inc B u w R K) {χ : ℝ → ℝ} {A : ℝ}
    (hc : Cutoff χ A) {Q : Type} [AddCommGroup Q] [Module ℝ Q]
    (div : X →ₗ[ℝ] Q →ₗ[ℝ] ℝ) (hu : u ∈ solenoidalSpace div)
    (T α G Dg Rg Pg g V₀ S₀ γ C : ℝ)
    (hT : 0 < T) (ar : 3/4 ≤ α ∧ α < 1) (hG : 0 ≤ G) (hR : 0 ≤ Rg)
    (hg : 0 < g) (hγ : 0 < γ) (hC : 1 ≤ C) :
    ∃ τ₀ > 0, ∃ a > 0, ∃ d > 0, ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ),
      ∀ {H V Ω F : Type}
        [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
        [MeasurableSpace Ω] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
        (N : ℕ) (t : ℕ → ℝ) (τ ξ : ℝ) (J : H ≃L[ℝ] V) (mass : V →ₗᵢ[ℝ] E)
        (energy : H →ₗᵢ[ℝ] X) (Xh : Submodule ℝ X) (Qh : Submodule ℝ Q)
        (grad4 : Seminorm ℝ X) (linf : Seminorm ℝ V) (l4 : V → ℝ) (μ : MeasureTheory.Measure Ω)
        (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H) (P : X →ₗ[ℝ] X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (v : X),
        let L := Real.log (1/h)
        TwoSidedMesh N t T τ α G Dg Rg Pg g V₀ S₀ → τ ≤ τ₀ →
        MixedStokesLiftAssumptions J mass energy inc Xh Qh div grad4 h C →
        Approximation inc B u w K h J mass energy b → ProductTests inc B P energy K h →
        CapRealization inc P u v (cappedProfile profile χ L) K h L J mass energy →
        ∀ spatial : SobolevInputs (F := F) J mass energy inc grad4 linf l4 μ b h C ((2*α-3/2)/4) ξ,
        (α = 3/4 → ∀ y, spatial.fields.divergence y =ᵐ[μ] 0) →
        ∃ (U : ℕ → V) (S : ℕ → ℝ),
          Trajectory (N+2) t 1 γ (J (energyProjection J mass (inc u)))
            (fun y z => stiffnessForm J y z) (fun x y z => convectionForm J b x y z) U S ∧
          a * (1 + t 1 * L ^ (1/3 : ℝ)) ≤ strongSum (N+2) t J U S ∧
          strongSum (N+2) t J U S ≤ d * (1 + t 1 * L ^ (1/3 : ℝ)) := by
  obtain ⟨τ₀, hp, a, ha, d, hd, run⟩ := graded_strong_bounds T α G Dg Rg Pg g V₀ S₀ γ C K
    hT ar hG hR hg hγ hC ((norm_nonneg u).trans D.datum)
  obtain ⟨c, cp, k, kp, load⟩ := sharp_fixed_load D hc
  refine ⟨τ₀, hp, min a (a*c)/2, by positivity, d * max 1 k, by positivity, ?_⟩
  filter_upwards [load, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0:ℝ) < 1))]
    with h bound hh hsmall
  intro H V Ω F _ _ _ _ _ _ _ _ _ _ N t τ ξ J mass energy Xh Qh grad4 linf l4 μ b P v L
    mesh small lift approx tests geom spatial endpoint
  obtain ⟨U, S, sol, lower, upper⟩ := run (F := F) N t τ h ξ J mass energy inc Xh Qh div
    grad4 linf l4 μ b ⟨u,hu⟩ mesh hh small lift spatial endpoint D.datum
  obtain ⟨lo, hi⟩ := bound J mass energy b P v approx tests geom
  have hδ : 0 ≤ t 1 := by rw [← mesh.zero]; exact mesh.increasing.monotone (by decide)
  have hL : 0 ≤ L := Real.log_nonneg ((one_le_div (show 0 < h from hh)).mpr (le_of_lt hsmall))
  have wt : 0 ≤ t 1 * ‖ballLoad inc J mass b u‖^2 := mul_nonneg hδ (sq_nonneg _)
  have base : a ≤ strongSum (N+2) t J U S :=
    (le_mul_of_one_le_right ha.le (le_add_of_nonneg_right wt)).trans lower
  have grow : a * (t 1 * ‖ballLoad inc J mass b u‖^2) ≤ strongSum (N+2) t J U S :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) ha.le).trans lower
  exact ⟨U, S, sol, strong_bounds ha.le hd.le hδ (Real.rpow_nonneg hL _) lo hi grow upper base⟩

end
end CNSAV.Rough
