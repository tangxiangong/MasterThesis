import LRISAV.Complexification
import LRISAV.Step
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Seminorm
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Fixed-step Galerkin limits of the SAV schemes.
The mass space and the norm controlling convection are represented separately. -/

namespace LRISAV

open Filter
open scoped RealInnerProductSpace Topology

section OperatorLimit

variable {I H X : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Strong convergence of a family of bounded operators along the refinement
filter, with an eventual common operator norm bound. -/
structure StrongOperatorLimit (l : Filter I) (Lh : I → H →L[ℝ] X) (L : H →L[ℝ] X) : Prop where
  /-- Each fixed input converges in the target space. -/
  strong : ∀ x, Tendsto (fun i => Lh i x) l (𝓝 (L x))
  /-- Eventually the operator norms have one common bound. -/
  isBounded : ∃ M : ℝ, ∀ᶠ i in l, ‖Lh i‖ ≤ M

/-- Operator norm convergence implies strong convergence and boundedness
along the same filter. -/
theorem StrongOperatorLimit.of_norm_tendsto {l : Filter I}
    {Lh : I → H →L[ℝ] X} {L : H →L[ℝ] X} (hL : Tendsto Lh l (𝓝 L)) :
    StrongOperatorLimit l Lh L := by
  refine ⟨fun x => ?_, ⟨‖L‖ + 1, hL.norm.eventually_le_const (by linarith)⟩⟩
  exact ((continuous_id.clm_apply continuous_const).tendsto L).comp hL

/-- A strongly converging, uniformly bounded operator family can act on
inputs that converge strongly along the same filter. -/
theorem StrongOperatorLimit.apply {l : Filter I} {Lh : I → H →L[ℝ] X} {L : H →L[ℝ] X}
    (hL : StrongOperatorLimit l Lh L) {x : I → H} {x₀ : H} (hx : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun i => Lh i (x i)) l (𝓝 (L x₀)) := by
  obtain ⟨M, hM⟩ := hL.isBounded
  have hz : Tendsto (fun i => Lh i (x i - x₀)) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun i => norm_nonneg _)
    · filter_upwards [hM] with i hi
      exact (Lh i).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
    · simpa using tendsto_const_nhds (x := M) |>.mul (hx.sub (tendsto_const_nhds (x := x₀))).norm
  simpa only [map_sub, sub_add_cancel, zero_add] using hz.add (hL.strong x₀)

/-- Lift the fixed-step filter limit from the mass space. Here `G_h` represents `A_h E_h P_h`, `R` the
continuous inverse Stokes operator into the norm used for convection, and
`F_h` the lifted discrete filter. A vanishing Ritz reconstruction error
then yields a strong, uniformly bounded limit of the lifted filters. -/
theorem reconstructed_filter_strong_limit {l : Filter I}
    (Fh : I → H →L[ℝ] X) (Gh : I → H →L[ℝ] H) (G : H →L[ℝ] H)
    (R : H →L[ℝ] X) (d : I → ℝ)
    (hG : Tendsto Gh l (𝓝 G)) (hd : Tendsto d l (𝓝 0))
    (hR : ∀ᶠ i in l, ∀ g, ‖Fh i g - R (Gh i g)‖ ≤ d i * ‖Gh i g‖) :
    StrongOperatorLimit l Fh (R.comp G) := by
  have hGh := StrongOperatorLimit.of_norm_tendsto hG
  have hM : ∀ᶠ i in l, ‖Gh i‖ ≤ ‖G‖ + 1 := hG.norm.eventually_le_const (by linarith)
  constructor
  · intro g
    have hGi := hGh.strong g
    have hRi := (R.continuous.tendsto (G g)).comp hGi
    have hzero : Tendsto (fun i => Fh i g - R (Gh i g)) l (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      apply squeeze_zero' (Eventually.of_forall fun i => norm_nonneg _)
      · exact hR.mono fun i hi => hi g
      · simpa using hd.mul hGi.norm
    simpa only [Function.comp_apply, ContinuousLinearMap.comp_apply, sub_add_cancel, zero_add]
      using hzero.add hRi
  · refine ⟨(1 + ‖R‖) * (‖G‖ + 1), ?_⟩
    filter_upwards [hR, hM, hd.eventually_le_const zero_lt_one] with i hi hMi hdi
    apply (Fh i).opNorm_le_bound (by positivity)
    intro g
    have h₁ : ‖Fh i g - R (Gh i g)‖ ≤ ‖Gh i g‖ := by
      simpa only [one_mul] using (hi g).trans (mul_le_mul_of_nonneg_right hdi (norm_nonneg _))
    have h₂ := R.le_opNorm (Gh i g)
    have h₃ := (Gh i).le_opNorm g |>.trans (mul_le_mul_of_nonneg_right hMi (norm_nonneg _))
    calc
      ‖Fh i g‖ ≤ ‖Fh i g - R (Gh i g)‖ + ‖R (Gh i g)‖ := by
        simpa only [sub_add_cancel] using norm_add_le (Fh i g - R (Gh i g)) (R (Gh i g))
      _ ≤ (1 + ‖R‖) * ‖Gh i g‖ := by
        simpa only [add_mul, one_mul] using add_le_add h₁ h₂
      _ ≤ ((1 + ‖R‖) * (‖G‖ + 1)) * ‖g‖ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left h₃ (by positivity)

/-- The strong approximation coefficient obtained by combining an
inverse estimate with the Fortin bounds and the two-dimensional supremum
interpolation inequality. It scales as `h + h^(2/3)`. -/
noncomputable def fortinStrongCoefficient (C h : ℝ) : ℝ :=
  (C + 4 * C ^ 2) * h + (1 + C ^ 2 * ((1 + C) * C) ^ 2) * h ^ (2 / 3 : ℝ)

/-- The strong approximation coefficient vanishes as the mesh size tends
to zero. -/
theorem fortin_strong_coefficient_tendsto {l : Filter I} {h : I → ℝ}
    (hm : Tendsto h l (𝓝 0)) (C : ℝ) :
    Tendsto (fun i => fortinStrongCoefficient C (h i)) l (𝓝 0) := by
  have hn := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2 / 3)).tendsto 0 |>.comp hm
  unfold fortinStrongCoefficient
  simpa [Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)] using
    (tendsto_const_nhds (x := C + 4 * C ^ 2) |>.mul hm).add
      (tendsto_const_nhds (x := 1 + C ^ 2 * ((1 + C) * C) ^ 2) |>.mul hn)

/-- Combine the strong-norm estimates of a mesh approximation to a
graph-domain vector. Here `w` is its Ritz or mass approximation, `v` is
the exact vector, `p` its Fortin approximation and `b` its graph bound.
The two mesh inverse inequalities apply to `w - p`. The target norm
is controlled by the energy and supremum seminorms. -/
theorem fortin_strong_error (J : X →L[ℝ] H) (E L W : Seminorm ℝ X)
    (w v p : X) {h C b : ℝ} (hh : 0 < h) (hC : 0 ≤ C) (hb : 0 ≤ b)
    (hX : ∀ x, ‖x‖ ≤ E x + L x)
    (hmass : ‖J (w - v)‖ ≤ C * h ^ 2 * b)
    (hFmass : ‖J (v - p)‖ ≤ C * h ^ 2 * b)
    (hFenergy : E (v - p) ≤ C * h * b)
    (hFinvE : E (w - p) ≤ (C / h) * ‖J (w - p)‖)
    (hFinvL : L (w - p) ≤ (C / h) * ‖J (w - p)‖)
    (hFstable : W p ≤ C * W v) (hW : W v ≤ C * b)
    (hGN : L (v - p) ^ 3 ≤ C * ‖J (v - p)‖ * W (v - p) ^ 2) :
    ‖w - v‖ ≤ fortinStrongCoefficient C h * b := by
  have hdec : w - p = (w - v) + (v - p) := by abel
  have hdec' : w - v = (w - p) + -(v - p) := by abel
  have hx : ‖J (w - p)‖ ≤ 2 * C * h ^ 2 * b := by
    rw [hdec, map_add]
    exact (norm_add_le _ _).trans (by linarith only [hmass, hFmass])
  have hc := mul_le_mul_of_nonneg_left hx (div_nonneg hC hh.le)
  have hcancel : (C / h) * (2 * C * h ^ 2 * b) = 2 * C ^ 2 * h * b := by
    field_simp [hh.ne']
  rw [hcancel] at hc
  have hE : E (w - v) ≤ (C + 2 * C ^ 2) * h * b := by
    rw [hdec']
    have hj := map_add_le_add E (w - p) (-(v - p))
    rw [map_neg_eq_map] at hj
    exact hj.trans (by linarith only [hFinvE.trans hc, hFenergy])
  have hF : W (v - p) ≤ (1 + C) * C * b := by
    have hj := map_add_le_add W v (-p)
    rw [map_neg_eq_map, ← sub_eq_add_neg] at hj
    calc
      _ ≤ W v + W p := hj
      _ ≤ (1 + C) * W v := by linarith only [hFstable]
      _ ≤ (1 + C) * (C * b) := mul_le_mul_of_nonneg_left hW (by positivity)
      _ = _ := by ring
  let A := C ^ 2 * ((1 + C) * C) ^ 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hpow : (h ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = h ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hh.le,
      show (2 / 3 : ℝ) * (↑(3 : ℕ) : ℝ) = (↑(2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hGN' : L (v - p) ^ 3 ≤ A * h ^ 2 * b ^ 3 := by
    calc
      _ ≤ C * ‖J (v - p)‖ * W (v - p) ^ 2 := hGN
      _ ≤ C * (C * h ^ 2 * b) * (((1 + C) * C * b) ^ 2) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hFmass hC)
          (pow_le_pow_left₀ (apply_nonneg W _) hF 2) (by positivity) (by positivity)
      _ = _ := by dsimp [A]; ring
  have hl : L (v - p) ≤ (1 + A) * h ^ (2 / 3 : ℝ) * b := by
    apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
    have hA' : A ≤ (1 + A) ^ (3 : ℕ) := by
      nlinarith only [sq_nonneg A, mul_nonneg hA (sq_nonneg A)]
    calc
      _ ≤ A * h ^ 2 * b ^ 3 := hGN'
      _ ≤ (1 + A) ^ (3 : ℕ) * h ^ 2 * b ^ 3 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA' (by positivity)) (by positivity)
      _ = _ := by simp only [mul_pow, hpow]
  have hL : L (w - v) ≤ 2 * C ^ 2 * h * b + (1 + A) * h ^ (2 / 3 : ℝ) * b := by
    rw [hdec']
    have hj := map_add_le_add L (w - p) (-(v - p))
    rw [map_neg_eq_map] at hj
    exact hj.trans (add_le_add (hFinvL.trans hc) hl)
  calc
    _ ≤ E (w - v) + L (w - v) := hX (w - v)
    _ ≤ (C + 2 * C ^ 2) * h * b + (2 * C ^ 2 * h * b + (1 + A) * h ^ (2 / 3 : ℝ) * b) :=
      add_le_add hE hL
    _ = _ := by unfold fortinStrongCoefficient; dsimp [A]; ring

end OperatorLimit

section Steps

variable {I H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Fixed-step inverse spectral convergence yields strong convergence of
the lifted filters after Ritz reconstruction. The final equality
identifies the mass image of the lifted continuous filter with the real
heat semigroup on the common Hilbert basis. -/
theorem inverse_spectral_reconstructed_filter_limit {ι : Type*} [CompleteSpace H]
    (b : HilbertBasis ι ℝ H) {l : Filter I}
    (Fh : I → H →L[ℝ] X) (R : H →L[ℝ] X) (J : X →L[ℝ] H) (d : I → ℝ)
    {K : I → H →L[ℝ] H} {K₀ : H →L[ℝ] H} {τ : ℝ}
    (ht : 0 < τ) (hK : Tendsto K l (𝓝 K₀))
    (hp : ∀ᶠ i in l, (K i).IsPositive) (hp₀ : K₀.IsPositive)
    (hd : Tendsto d l (𝓝 0)) (hRK : J.comp R = K₀)
    (hRitz : ∀ᶠ i in l, ∀ g,
      ‖Fh i g - R (realOperatorCfc b (inverseHeatGraph τ) (K i) g)‖ ≤
        d i * ‖realOperatorCfc b (inverseHeatGraph τ) (K i) g‖) :
    let G := realOperatorCfc b (inverseHeatGraph τ) K₀
    StrongOperatorLimit l Fh (R.comp G) ∧ J.comp (R.comp G) = realOperatorCfc b (inverseHeat τ) K₀ := by
  dsimp only
  obtain ⟨_, hgraph⟩ := real_inverse_stokes_filters_tendsto b ht hK hp hp₀
  refine ⟨reconstructed_filter_strong_limit Fh _ _ R d hgraph hd hRitz, ?_⟩
  rw [← ContinuousLinearMap.comp_assoc, hRK]
  exact real_inverse_stokes_filter_reconstruction b ht hp₀

/-- Mass-orthogonal projectors converge strongly to the identity when
their ranges approximate a dense set of mass-space vectors. The comparator
may be the Ritz approximation of each graph-domain vector. -/
theorem mass_projectors_strong_limit {D : Type*} {l : Filter I}
    (K : I → Submodule ℝ H) [∀ i, (K i).HasOrthogonalProjection]
    (J : D → H) (hJ : DenseRange J) (R : I → D → H)
    (hR : ∀ d, Tendsto (fun i => R i d) l (𝓝 (J d)))
    (hmem : ∀ i d, R i d ∈ K i) :
    StrongOperatorLimit l (fun i => (K i).starProjection) (ContinuousLinearMap.id ℝ H) := by
  constructor
  · intro x
    change Tendsto (fun i => (K i).starProjection x) l (𝓝 x)
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨d, hd⟩ := Metric.denseRange_iff.mp hJ x (ε / 2) (by positivity)
    filter_upwards [(Metric.tendsto_nhds.mp (hR d)) (ε / 2) (by positivity)] with i hi
    have hp : (K i).starProjection (R i d) = R i d :=
      (K i).starProjection_eq_self_iff.mpr (hmem i d)
    have hbest := (K i)ᗮ.norm_starProjection_apply_le (x - R i d)
    rw [(K i).starProjection_orthogonal_val, map_sub, hp, sub_sub_sub_cancel_right] at hbest
    have ht := dist_triangle x (J d) (R i d)
    have hri : dist (J d) (R i d) < ε / 2 := (dist_comm _ _).trans_lt hi
    rw [dist_comm, dist_eq_norm]
    exact hbest.trans_lt (by rw [← dist_eq_norm]; linarith only [ht, hd, hri])
  · refine ⟨1, Eventually.of_forall fun i => ?_⟩
    exact (K i).starProjection.opNorm_le_bound zero_le_one
      (fun x => by simpa using (K i).norm_starProjection_apply_le x)

/-- LRIa-SAV written in the space `X` controlling convection. The filter
`F : H → X` acts on the old velocity and on the projected nonlinear force.
The inclusion `J : X → H` supplies the mass inner products for the scalar
solve. `P` is the Galerkin projection, or the identity in continuous space. -/
noncomputable def liftedLriaStep (J : X →L[ℝ] H) (F : H →L[ℝ] X)
    (B : X →L[ℝ] X →L[ℝ] H) (P : H →L[ℝ] H) (δ α : ℝ) (z : X × ℝ) : X × ℝ :=
  let w := F (J z.1)
  let f := F (P (B z.1 z.1))
  let S := scalar (J w) (J f) δ α z.2
  (w - (α * S) • f, S)

/-- LRIb-SAV written with raw nodes in the mass space. Only its filtered
argument `F z.1` must lie in the space controlling convection. -/
noncomputable def liftedLribStep (J : X →L[ℝ] H) (F : H →L[ℝ] X)
    (B : X →L[ℝ] X →L[ℝ] H) (P : H →L[ℝ] H) (δ α : ℝ) (z : H × ℝ) : H × ℝ :=
  let w := F z.1
  let f := P (B w w)
  let S := scalar (J w) f δ α z.2
  (velocity (J w) f α S, S)

/-- The embedded LRIa step solves the original SAV equations at the
current filtered velocity and filtered force. -/
theorem liftedLriaStep_isStep (J : X →L[ℝ] H) (F : H →L[ℝ] X)
    (B : X →L[ℝ] X →L[ℝ] H) (P : H →L[ℝ] H) {δ α : ℝ}
    (hδ : 0 ≤ δ) (z : X × ℝ) :
    IsStep (J (F (J z.1))) (J (F (P (B z.1 z.1)))) δ α z.2
      (J (liftedLriaStep J F B P δ α z).1) (liftedLriaStep J F B P δ α z).2 := by
  apply (step_iff_elimination _ _ _ hδ).mpr
  simp [liftedLriaStep, velocity]

/-- The mass-space LRIb step solves the original SAV equations with
convection evaluated at the filtered previous node. -/
theorem liftedLribStep_isStep (J : X →L[ℝ] H) (F : H →L[ℝ] X)
    (B : X →L[ℝ] X →L[ℝ] H) (P : H →L[ℝ] H) {δ α : ℝ}
    (hδ : 0 ≤ δ) (z : H × ℝ) :
    IsStep (J (F z.1)) (P (B (F z.1) (F z.1))) δ α z.2
      (liftedLribStep J F B P δ α z).1 (liftedLribStep J F B P δ α z).2 := by
  exact (step_iff_elimination _ _ _ hδ).mpr ⟨rfl, rfl⟩

private theorem scalar_tendsto {l : Filter I} {wh fh : I → H} {Sh : I → ℝ}
    {w f : H} {S δ α : ℝ} (hδ : 0 ≤ δ)
    (hw : Tendsto wh l (𝓝 w)) (hf : Tendsto fh l (𝓝 f)) (hS : Tendsto Sh l (𝓝 S)) :
    Tendsto (fun i => scalar (wh i) (fh i) δ α (Sh i)) l (𝓝 (scalar w f δ α S)) := by
  unfold scalar denominator
  have hn := hS.add (tendsto_const_nhds (x := α) |>.mul (hf.inner hw))
  have hd := tendsto_const_nhds (x := 1 + δ) |>.add
    (tendsto_const_nhds (x := α ^ 2) |>.mul (hf.norm.pow 2))
  have hpos := zero_lt_one.trans_le (one_le_denominator f (α := α) hδ)
  exact hn.div hd hpos.ne'

private theorem tendsto_nonlinear_force {l : Filter I} (B : X →L[ℝ] X →L[ℝ] H)
    {z : I → X} {x : X} (hz : Tendsto z l (𝓝 x)) :
    Tendsto (fun i => B (z i) (z i)) l (𝓝 (B x x)) :=
  (B.continuous.clm_apply continuous_id).tendsto x |>.comp hz

/-- For input velocities converging in the mass norm, the filtered stage
and its projected convection converge in the mass norm. The strong
operator limit of the lifted filters supplies convergence in the stronger
norm needed to evaluate convection. -/
theorem filtered_convection_tendsto {l : Filter I} (J : X →L[ℝ] H)
    (B : X →L[ℝ] X →L[ℝ] H) {Fh : I → H →L[ℝ] X} {F : H →L[ℝ] X}
    {Ph : I → H →L[ℝ] H} {P : H →L[ℝ] H} {uh : I → H} {u : H}
    (hF : StrongOperatorLimit l Fh F) (hP : StrongOperatorLimit l Ph P)
    (hu : Tendsto uh l (𝓝 u)) :
    Tendsto (fun i => J (Fh i (uh i))) l (𝓝 (J (F u))) ∧
    Tendsto (fun i => Ph i (B (Fh i (uh i)) (Fh i (uh i)))) l (𝓝 (P (B (F u) (F u)))) := by
  have hw := hF.apply hu
  exact ⟨(J.continuous.tendsto _).comp hw, hP.apply (tendsto_nonlinear_force B hw)⟩

private theorem liftedLriaStep_tendsto {l : Filter I} (J : X →L[ℝ] H)
    (B : X →L[ℝ] X →L[ℝ] H) {Fh : I → H →L[ℝ] X} {F : H →L[ℝ] X}
    {Ph : I → H →L[ℝ] H} {P : H →L[ℝ] H}
    (hF : StrongOperatorLimit l Fh F) (hP : StrongOperatorLimit l Ph P)
    {δ α : ℝ} (hδ : 0 ≤ δ) {zh : I → X × ℝ} {z : X × ℝ} (hz : Tendsto zh l (𝓝 z)) :
    Tendsto (fun i => liftedLriaStep J (Fh i) B (Ph i) δ α (zh i)) l
      (𝓝 (liftedLriaStep J F B P δ α z)) := by
  have hv := (continuous_fst.tendsto z).comp hz
  have hscalar := (continuous_snd.tendsto z).comp hz
  have hw := hF.apply ((J.continuous.tendsto _).comp hv)
  have hf := hF.apply (hP.apply (tendsto_nonlinear_force B hv))
  have hs := scalar_tendsto (α := α) hδ ((J.continuous.tendsto _).comp hw)
    ((J.continuous.tendsto _).comp hf) hscalar
  exact (hw.sub ((tendsto_const_nhds (x := α) |>.mul hs).smul hf)).prodMk_nhds hs

private theorem liftedLribStep_tendsto {l : Filter I} (J : X →L[ℝ] H)
    (B : X →L[ℝ] X →L[ℝ] H) {Fh : I → H →L[ℝ] X} {F : H →L[ℝ] X}
    {Ph : I → H →L[ℝ] H} {P : H →L[ℝ] H}
    (hF : StrongOperatorLimit l Fh F) (hP : StrongOperatorLimit l Ph P)
    {δ α : ℝ} (hδ : 0 ≤ δ) {zh : I → H × ℝ} {z : H × ℝ} (hz : Tendsto zh l (𝓝 z)) :
    Tendsto (fun i => liftedLribStep J (Fh i) B (Ph i) δ α (zh i)) l
      (𝓝 (liftedLribStep J F B P δ α z)) := by
  have hv := (continuous_fst.tendsto z).comp hz
  have hscalar := (continuous_snd.tendsto z).comp hz
  obtain ⟨hw, hf⟩ := filtered_convection_tendsto J B hF hP hv
  have hs := scalar_tendsto (α := α) hδ hw hf hscalar
  exact (hw.sub ((tendsto_const_nhds (x := α) |>.mul hs).smul hf)).prodMk_nhds hs

/-- Starting from `(u₀, 1)`, apply consecutively the indexed SAV step
maps. Index `n` labels the step from node `n` to node `n+1`. -/
def savTrajectory {V : Type*} (step : ℕ → V × ℝ → V × ℝ) (u₀ : V) : ℕ → V × ℝ
  | 0 => (u₀, 1)
  | n + 1 => step n (savTrajectory step u₀ n)

/-- At every fixed time node, the LRIa-SAV Galerkin nodes converge in the
convection space and in the scalar coordinate. The initial approximation
is strong in that space, and the filter maps from the mass space to it. -/
theorem lria_nodes_tendsto {l : Filter I} (J : X →L[ℝ] H) (B : X →L[ℝ] X →L[ℝ] H)
    {Fh : I → H →L[ℝ] X} {F : H →L[ℝ] X} {Ph : I → H →L[ℝ] H}
    (hF : StrongOperatorLimit l Fh F) (hP : StrongOperatorLimit l Ph (ContinuousLinearMap.id ℝ H))
    {u₀h : I → X} {u₀ : X} (hinit : Tendsto u₀h l (𝓝 u₀))
    {δ : ℝ} (hδ : 0 ≤ δ) (α : ℕ → ℝ) (n : ℕ) :
    Tendsto (fun i => savTrajectory (fun k => liftedLriaStep J (Fh i) B (Ph i) δ (α k))
      (u₀h i) n) l
      (𝓝 (savTrajectory (fun k => liftedLriaStep J F B (ContinuousLinearMap.id ℝ H) δ (α k)) u₀ n)) := by
  induction n with
  | zero => exact hinit.prodMk_nhds tendsto_const_nhds
  | succ n ih => exact liftedLriaStep_tendsto J B hF hP hδ ih

/-- At every fixed time node, the LRIb-SAV Galerkin nodes converge in the
mass space and in the scalar coordinate. Only the filtered stages enter
the convection space, so the initial approximation is measured in the
mass norm. -/
theorem lrib_nodes_tendsto {l : Filter I} (J : X →L[ℝ] H) (B : X →L[ℝ] X →L[ℝ] H)
    {Fh : I → H →L[ℝ] X} {F : H →L[ℝ] X} {Ph : I → H →L[ℝ] H}
    (hF : StrongOperatorLimit l Fh F) (hP : StrongOperatorLimit l Ph (ContinuousLinearMap.id ℝ H))
    {u₀h : I → H} {u₀ : H} (hinit : Tendsto u₀h l (𝓝 u₀))
    {δ : ℝ} (hδ : 0 ≤ δ) (α : ℕ → ℝ) (n : ℕ) :
    Tendsto (fun i => savTrajectory (fun k => liftedLribStep J (Fh i) B (Ph i) δ (α k))
      (u₀h i) n) l
      (𝓝 (savTrajectory (fun k => liftedLribStep J F B (ContinuousLinearMap.id ℝ H) δ (α k)) u₀ n)) := by
  induction n with
  | zero => exact hinit.prodMk_nhds tendsto_const_nhds
  | succ n ih => exact liftedLribStep_tendsto J B hF hP hδ ih

omit [InnerProductSpace ℝ H] in
/-- Strong nodal convergence passes the Galerkin error estimate to the
continuous-space scheme. A vanishing spatial error budget may enter the
finite-dimensional estimate. The same (C τ) bound holds at every node. -/
theorem nodal_rate_of_strong_limit {l : Filter I} [l.NeBot]
    (vh : I → ℕ → H) (Sh : I → ℕ → ℝ) (v u : ℕ → H) (S s : ℕ → ℝ)
    (r : I → ℝ) {C τ : ℝ} (N : ℕ) (hr : Tendsto r l (𝓝 0))
    (hv : ∀ n ≤ N, Tendsto (fun i => vh i n) l (𝓝 (v n)))
    (hS : ∀ n ≤ N, Tendsto (fun i => Sh i n) l (𝓝 (S n)))
    (herror : ∀ n ≤ N, ∀ᶠ i in l, ‖vh i n - u n‖ + |Sh i n - s n| ≤ C * τ + r i) :
    ∀ n ≤ N, ‖v n - u n‖ + |S n - s n| ≤ C * τ := by
  intro n hn
  have hL := ((hv n hn).sub (tendsto_const_nhds (x := u n))).norm.add
    (((hS n hn).sub (tendsto_const_nhds (x := s n))).abs)
  have hR := tendsto_const_nhds (x := C * τ) |>.add hr
  simpa only [add_zero] using le_of_tendsto_of_tendsto hL hR (herror n hn)

omit [InnerProductSpace ℝ H] in
private theorem nodal_rate_of_strong_state_limit {Y : Type*} [TopologicalSpace Y]
    {l : Filter I} [l.NeBot] (mass : Y → H) (hmass : Continuous mass)
    (zh : I → ℕ → Y × ℝ) (z : ℕ → Y × ℝ) (u : ℕ → H) (s : ℕ → ℝ)
    (r : I → ℝ) {C τ : ℝ} (N : ℕ) (hr : Tendsto r l (𝓝 0))
    (hz : ∀ n ≤ N, Tendsto (fun i => zh i n) l (𝓝 (z n)))
    (herror : ∀ n ≤ N, ∀ᶠ i in l, ‖mass (zh i n).1 - u n‖ + |(zh i n).2 - s n| ≤ C * τ + r i) :
    ∀ n ≤ N, ‖mass (z n).1 - u n‖ + |(z n).2 - s n| ≤ C * τ :=
  nodal_rate_of_strong_limit (fun i n => mass (zh i n).1) (fun i n => (zh i n).2)
    (fun n => mass (z n).1) u (fun n => (z n).2) s r N hr
    (fun n hn => ((hmass.comp continuous_fst).tendsto (z n)).comp (hz n hn))
    (fun n hn => (continuous_snd.tendsto (z n)).comp (hz n hn)) herror

/-- The LRIa continuous-space nodal error inherits the Galerkin rate.
The Galerkin steps use the lifted filter and the mass projection, and
the corresponding continuous steps use the identity projection. The
vanishing scalar budget `r` can represent the Galerkin spatial error. -/
theorem continuous_lria_nodal_rate {l : Filter I} [l.NeBot] (J : X →L[ℝ] H)
    (B : X →L[ℝ] X →L[ℝ] H)
    {Fh : I → H →L[ℝ] X} {F : H →L[ℝ] X} {Ph : I → H →L[ℝ] H}
    (hF : StrongOperatorLimit l Fh F) (hP : StrongOperatorLimit l Ph (ContinuousLinearMap.id ℝ H))
    {u₀h : I → X} {u₀ : X} (hinit : Tendsto u₀h l (𝓝 u₀))
    {δ : ℝ} (hδ : 0 ≤ δ) (α : ℕ → ℝ) (u : ℕ → H) (s : ℕ → ℝ)
    (r : I → ℝ) {C τ : ℝ} (N : ℕ) (hr : Tendsto r l (𝓝 0)) :
    let zh i := savTrajectory (fun k => liftedLriaStep J (Fh i) B (Ph i) δ (α k)) (u₀h i)
    let z := savTrajectory (fun k => liftedLriaStep J F B (ContinuousLinearMap.id ℝ H) δ (α k)) u₀
    (∀ n ≤ N, ∀ᶠ i in l, ‖J (zh i n).1 - u n‖ + |(zh i n).2 - s n| ≤ C * τ + r i) →
      ∀ n ≤ N, ‖J (z n).1 - u n‖ + |(z n).2 - s n| ≤ C * τ := by
  intro zh z herror
  exact nodal_rate_of_strong_state_limit J J.continuous zh z u s r N hr
    (fun n _ => lria_nodes_tendsto J B hF hP hinit hδ α n) herror

/-- The LRIb continuous-space nodal error inherits the Galerkin rate in
the mass space. Convection uses the lifted filter while the numerical
nodes are compared before filtering. -/
theorem continuous_lrib_nodal_rate {l : Filter I} [l.NeBot] (J : X →L[ℝ] H)
    (B : X →L[ℝ] X →L[ℝ] H)
    {Fh : I → H →L[ℝ] X} {F : H →L[ℝ] X} {Ph : I → H →L[ℝ] H}
    (hF : StrongOperatorLimit l Fh F) (hP : StrongOperatorLimit l Ph (ContinuousLinearMap.id ℝ H))
    {u₀h : I → H} {u₀ : H} (hinit : Tendsto u₀h l (𝓝 u₀))
    {δ : ℝ} (hδ : 0 ≤ δ) (α : ℕ → ℝ) (u : ℕ → H) (s : ℕ → ℝ)
    (r : I → ℝ) {C τ : ℝ} (N : ℕ) (hr : Tendsto r l (𝓝 0)) :
    let zh i := savTrajectory (fun k => liftedLribStep J (Fh i) B (Ph i) δ (α k)) (u₀h i)
    let z := savTrajectory (fun k => liftedLribStep J F B (ContinuousLinearMap.id ℝ H) δ (α k)) u₀
    (∀ n ≤ N, ∀ᶠ i in l, ‖(zh i n).1 - u n‖ + |(zh i n).2 - s n| ≤ C * τ + r i) →
      ∀ n ≤ N, ‖(z n).1 - u n‖ + |(z n).2 - s n| ≤ C * τ := by
  intro zh z herror
  exact nodal_rate_of_strong_state_limit id continuous_id zh z u s r N hr
    (fun n _ => lrib_nodes_tendsto J B hF hP hinit hδ α n) herror

end Steps

end LRISAV
