import CNSAV.Resolvent
import CNSAV.HistoryEstimate
import CNSAV.PredictorBounds

/-! Convection and local energy bounds on a prefix of the exact solenoidal scheme. -/
namespace CNSAV
open scoped BigOperators RealInnerProductSpace

/-- The sharp linear test at the exact extrapolate `X` and the exact
quadratic estimate with coefficient `Q` bound the full difference from
the numerical extrapolate `Y`. Both energy norms enter linearly. -/
theorem exact_history_difference {H V : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (J : H ≃L[ℝ] V)
    (b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (X Y : V) {A Q : ℝ} (hQ : 0 ≤ Q)
    (linear : ∀ z, |b (X-Y) X z+b X (X-Y) z| ≤ A*‖X-Y‖*‖J.symm z‖)
    (quad : ∀ d z, |b d d z| ≤ Q*‖d‖*‖J.symm d‖*‖J.symm z‖) (z : V) :
    |(b X X-b Y Y) z| ≤ (A+Q*(‖J.symm X‖+‖J.symm Y‖))*‖X-Y‖*‖J.symm z‖ := by
  have split : (b X X-b Y Y) z=(b (X-Y) X z+b X (X-Y) z)-b (X-Y) (X-Y) z := by
    simp only [map_sub,LinearMap.sub_apply]; ring
  rw [split]
  apply (abs_sub _ _).trans
  have q := quad (X-Y) z
  rw [map_sub J.symm] at q
  nlinarith only [linear z,q,mul_le_mul_of_nonneg_right (norm_sub_le (J.symm X) (J.symm Y))
    (by positivity : 0 ≤ Q*‖X-Y‖*‖J.symm z‖)]

/-- Convert a localized squared-energy estimate for both two-node
windows into predictor and scalar midpoint errors at step `i`. The common
scale `Z` can include the older node's positive time weight. -/
theorem local_predictor_scalar {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (w U : ℕ → V) (s S : ℕ → ℝ) (i : ℕ) {r R Z : ℝ} (hr : 0 ≤ r) (hR : r ≤ R)
    (hZ : 0 ≤ Z) (energy : ∀ n, i ≤ n → n ≤ i+2 → nodalEnergy w U s S n ≤ Z^2) :
    ‖predictor r w i-predictor r U i‖ ≤ (1+R)*Z ∧
    |midpointS s i-midpointS S i| ≤ Z := by
  have each (n : ℕ) (lo : i ≤ n) (hi : n ≤ i+2) :
      ‖w n-U n‖ ≤ Z ∧ |s n-S n| ≤ Z := by
    have h := energy n lo hi
    dsimp [nodalEnergy] at h
    constructor
    · exact (sq_le_sq₀ (norm_nonneg _) hZ).mp (by linarith [sq_nonneg (s n-S n)])
    · apply (sq_le_sq₀ (abs_nonneg _) hZ).mp
      rw [sq_abs]; linarith [sq_nonneg ‖w n-U n‖]
  have pred := predictor_norm (w (i+1)-U (i+1)) (w i-U i) (by linarith : 0 ≤ r/2)
    (by linarith : r/2 ≤ R/2) hZ (each _ (by omega) (by omega)).1 (each _ le_rfl (by omega)).1
  have id : predictor r w i-predictor r U i=
      (1+r/2) • (w (i+1)-U (i+1))-(r/2) • (w i-U i) := by simp only [predictor,smul_sub]; abel
  refine ⟨by rw [id]; linarith only [pred],?_⟩
  have sum := abs_add_le (s (i+2)-S (i+2)) (s (i+1)-S (i+1))
  have eqn : midpointS s i-midpointS S i=((s (i+2)-S (i+2))+(s (i+1)-S (i+1)))/2 := by
    unfold midpointS; ring
  rw [eqn,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [sum,(each (i+2) (by omega) le_rfl).2,(each (i+1) (by omega) (by omega)).2]

/-- At regular step `i`, subtract the two weak momentum equations and
test the CN update using the energy norm induced by `J`. The three load
bounds are the dual residual `ρ`, the convection difference `D`, and
the numerical convection load `Yb` multiplied by the midpoint scalar error. -/
theorem regular_resolvent_step {H V : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (J : H ≃L[ℝ] V)
    {N : ℕ} {w U : ℕ → V} {s S k r β rs : ℕ → ℝ}
    {ν γ : ℝ} {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {rv : ℕ → V →ₗ[ℝ] ℝ}
    (data : RegularSteps N w U s S k r β ν γ (stiffnessForm J) b rv rs)
    (i : ℕ) (hi : i < N) (hk : 0 < k i) (hν : 0 < ν)
    {ρ D Yb : ℝ} (hp : 0 ≤ ρ) (hD : 0 ≤ D) (hY : 0 ≤ Yb)
    (res : ∀ z, |rv i z| ≤ ρ*‖J.symm z‖)
    (diff : ∀ z, let X := predictor (r i) w i; let Y := predictor (r i) U i
      |(b X X-b Y Y) z| ≤ D*‖J.symm z‖)
    (load : ∀ z, let Y := predictor (r i) U i; |b Y Y z| ≤ Yb*‖J.symm z‖) :
    let e := fun j => J.symm (w j-U j)
    ‖e (i+2)‖ ≤ ‖e (i+1)‖+(2/ν)*(ρ+|β i*midpointS s i| *D+
      |β i| *|midpointS s i-midpointS S i| *Yb) := by
  intro e
  let X := predictor (r i) w i
  let Y := predictor (r i) U i
  let ζ := midpointS s i
  let Z := midpointS S i
  have eqn := subtract_weak (stiffnessForm J) (b X X) (b Y Y) (rv i)
    (data.velocity i hi) (data.numerical i hi).momentum (data.scalar i hi) (data.numerical i hi).scalar
  apply cn_resolvent_energy J.toContinuousLinearMap _ _ (by positivity) hk hν
  intro z
  have eq := eqn.1 (J z)
  change _ + k i*ν*⟪J.symm (midpoint w i-midpoint U i),J.symm (J z)⟫ =
    k i*(rv i (J z)-β i*ζ*(b X X-b Y Y) (J z)-β i*(ζ-Z)*b Y Y (J z)) at eq
  have rvz := res (J z)
  have dz := diff (J z)
  have yz := load (J z)
  simp only [ContinuousLinearEquiv.symm_apply_apply] at rvz dz yz eq
  have a := neg_le_abs (β i*ζ*(b X X-b Y Y) (J z))
  rw [abs_mul] at a
  have ad := mul_le_mul_of_nonneg_left dz (abs_nonneg (β i*ζ))
  have c := neg_le_abs (β i*(ζ-Z)*b Y Y (J z))
  rw [abs_mul,abs_mul] at c
  have cy := mul_le_mul_of_nonneg_left yz (mul_nonneg (abs_nonneg (β i)) (abs_nonneg (ζ-Z)))
  change |β i*ζ| *|(b X X-b Y Y) (J z)| ≤ _ at ad
  change |β i| *|ζ-Z| *|b Y Y (J z)| ≤ _ at cy
  have forcing : rv i (J z)-β i*ζ*(b X X-b Y Y) (J z)-β i*(ζ-Z)*b Y Y (J z) ≤
      (ρ+|β i*ζ| *D+|β i| *|ζ-Z| *Yb)*‖z‖ := by
    linarith only [(le_abs_self _).trans rvz,a,c,ad,cy]
  have eqmid : J.symm (midpoint w i-midpoint U i)=(1/2:ℝ) • (e (i+2)+e (i+1)) := by
    simp only [midpoint,stage,e,map_sub,map_add,map_smul,smul_add,smul_sub,
      show (1:ℝ)-1/2=1/2 by norm_num]
    abel
  rw [eqmid,real_inner_smul_left] at eq
  change ⟪J (e (i+2)-e (i+1)),J z⟫+_ ≤ _
  rw [map_sub]
  simp only [e,ContinuousLinearEquiv.apply_symm_apply] at *
  dsimp only [ζ,Z] at *
  linarith only [eq,mul_le_mul_of_nonneg_left forcing hk.le]

end CNSAV
