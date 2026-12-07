import LRISAV.ContinuumRegularity
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-! Identification of spectral Galerkin velocities with a given strong
solution by a projected mass-energy estimate. -/

namespace LRISAV

open Set Filter
open scoped RealInnerProductSpace Topology

variable {H G S : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [CompleteSpace S]

private theorem adjoint_isometry_contract (j : S →ₗᵢ[ℝ] H) (w : H) :
    ‖j.toContinuousLinearMap.adjoint w‖ ≤ ‖w‖ := by
  let p := j.toContinuousLinearMap.adjoint w
  have hp : ‖p‖ ^ 2 ≤ ‖w‖ * ‖p‖ := calc
    _ = ⟪p, p⟫ := (real_inner_self_eq_norm_sq _).symm
    _ = ⟪w, j p⟫ := j.toContinuousLinearMap.adjoint_inner_left p w
    _ ≤ _ := by simpa only [j.norm_map] using real_inner_le_norm w (j p)
  rcases (norm_nonneg p).eq_or_lt with heq | hpos
  · change ‖p‖ ≤ _
    rw [← heq]
    exact norm_nonneg _
  · exact le_of_mul_le_mul_right (by simpa only [pow_two] using hp) hpos

/-- Orthogonal mass projections converge strongly once each vector of a
dense set is eventually included in the Galerkin spaces. -/
theorem strong_mass_projection_of_dense_exhaustion {ι : Type*} {l : Filter ι}
    (Sᵢ : ι → Type*) [∀ i, NormedAddCommGroup (Sᵢ i)]
    [∀ i, InnerProductSpace ℝ (Sᵢ i)] [∀ i, CompleteSpace (Sᵢ i)]
    (j : ∀ i, Sᵢ i →ₗᵢ[ℝ] H) (s : Set H) (hs : Dense s)
    (hexhaust : ∀ x ∈ s, ∀ᶠ i in l, ∃ y, j i y = x) (x : H) :
    Tendsto (fun i => j i ((j i).toContinuousLinearMap.adjoint x)) l (𝓝 x) := by
  let P := fun i => (j i).toContinuousLinearMap.comp (j i).toContinuousLinearMap.adjoint
  have hcontr (i : ι) (w : H) : ‖P i w‖ ≤ ‖w‖ := by
    change ‖j i ((j i).toContinuousLinearMap.adjoint w)‖ ≤ ‖w‖
    rw [(j i).norm_map]
    exact adjoint_isometry_contract (j i) w
  have hfix (i : ι) (z : Sᵢ i) : P i (j i z) = j i z := by
    change j i ((j i).toContinuousLinearMap.adjoint (j i z)) = j i z
    congr 1
    apply ext_inner_right ℝ
    intro w
    calc
      _ = ⟪j i z, j i w⟫ := (j i).toContinuousLinearMap.adjoint_inner_left w (j i z)
      _ = _ := (j i).inner_map_map _ _
  change Tendsto (fun i => P i x) l (𝓝 x)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨y, hy, hxy⟩ := hs.exists_dist_lt x (show 0 < ε / 2 by positivity)
  filter_upwards [hexhaust y hy] with i hi
  obtain ⟨z, hz⟩ := hi
  have hfy : P i y = y := by rw [← hz, hfix]
  rw [dist_eq_norm] at hxy ⊢
  rw [show P i x - x = P i (x - y) - (x - y) by rw [map_sub, hfy]; abel]
  have h := (norm_sub_le (P i (x - y)) (x - y)).trans
    (add_le_add_right (hcontr i (x - y)) _)
  linarith only [h, hxy]

/-- Exhausting a Hilbert basis suffices for strong convergence of the
spectral mass projections. Finite linear combinations give the dense
test set and the exhaustion condition extends to them by induction. -/
theorem strong_mass_projection_of_spectral_exhaustion {ι κ : Type*} {l : Filter ι}
    (Sᵢ : ι → Type*) [∀ i, NormedAddCommGroup (Sᵢ i)]
    [∀ i, InnerProductSpace ℝ (Sᵢ i)] [∀ i, CompleteSpace (Sᵢ i)]
    (j : ∀ i, Sᵢ i →ₗᵢ[ℝ] H) (b : HilbertBasis κ ℝ H)
    (hexhaust : ∀ k, ∀ᶠ i in l, ∃ y, j i y = b k) (x : H) :
    Tendsto (fun i => j i ((j i).toContinuousLinearMap.adjoint x)) l (𝓝 x) := by
  let P := Submodule.span ℝ (Set.range b)
  have hd : Dense (P : Set H) := Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span
  apply strong_mass_projection_of_dense_exhaustion Sᵢ j P hd _ x
  intro y hy
  change y ∈ Submodule.span ℝ (Set.range b) at hy
  refine Submodule.span_induction (p := fun z _ => ∀ᶠ i in l, ∃ w, j i w = z) ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨k, rfl⟩
    exact hexhaust k
  · exact Eventually.of_forall fun i => ⟨0, map_zero (j i)⟩
  · intro x y _ _ hx hy
    filter_upwards [hx, hy] with i hxi hyi
    obtain ⟨a, ha⟩ := hxi
    obtain ⟨d, hd⟩ := hyi
    exact ⟨a + d, by rw [map_add, ha, hd]⟩
  · intro a y _ hy
    filter_upwards [hy] with i hyi
    obtain ⟨z, hz⟩ := hyi
    exact ⟨a • z, by rw [map_smul, hz]⟩

/-- The mass projection of the exact Stokes image equals the Stokes image
of the projected velocity when the subspace is invariant under the
self-adjoint inverse Stokes operator. -/
theorem spectral_projection_commutes (j : S →ₗᵢ[ℝ] H) (A : S →L[ℝ] S)
    (K : H →L[ℝ] H) (u a : H)
    (hSym : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫)
    (hK : ∀ x y, ⟪K x, y⟫ = ⟪x, K y⟫)
    (hExact : K a = u) (hDisc : ∀ z, K (j (A z)) = j z) :
    A (j.toContinuousLinearMap.adjoint u) = j.toContinuousLinearMap.adjoint a := by
  let P := j.toContinuousLinearMap.adjoint
  apply ext_inner_right ℝ
  intro z
  calc
    ⟪A (P u), z⟫ = ⟪P u, A z⟫ := hSym _ _
    _ = ⟪u, j (A z)⟫ := j.toContinuousLinearMap.adjoint_inner_left _ _
    _ = ⟪a, j z⟫ := by rw [← hExact, hK, hDisc]
    _ = ⟪P a, z⟫ := (j.toContinuousLinearMap.adjoint_inner_left _ _).symm

omit [CompleteSpace H] in
private theorem uniform_projection_on_compact {ι : Type*} {l : Filter ι}
    (P : ι → H →L[ℝ] H) (S₀ : Set H) (hS : IsCompact S₀)
    (hcontr : ∀ i x, ‖P i x‖ ≤ ‖x‖)
    (hconv : ∀ x ∈ S₀, Tendsto (fun i => P i x) l (𝓝 x))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ x ∈ S₀, ‖P i x - x‖ < ε := by
  have hε₀ : 0 < ε / 3 := by positivity
  obtain ⟨c, hcs, hc, hcover⟩ := hS.finite_cover_balls hε₀
  have heach (y : H) (hy : y ∈ c) : ∀ᶠ i in l, ‖P i y - y‖ < ε / 3 := by
    have h := Metric.tendsto_nhds.mp (hconv y (hcs hy)) _ hε₀
    simpa only [dist_eq_norm] using h
  filter_upwards [hc.eventually_all.mpr heach] with i hi
  intro x hx
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hcover hx)
  have hxy' : ‖x - y‖ < ε / 3 := by simpa only [Metric.mem_ball, dist_eq_norm] using hxy
  have hx₁ : ‖P i x - x‖ ≤ ‖x - y‖ + ‖P i y - y‖ + ‖x - y‖ := by
    rw [show P i x - x = (P i (x - y) + (P i y - y)) - (x - y) by rw [map_sub]; abel]
    exact (norm_sub_le _ _).trans (add_le_add_right
      ((norm_add_le _ _).trans (add_le_add_right (hcontr i _) _)) _)
  linarith only [hx₁, hxy', hi y hy]

private theorem scalar_energy_growth {T k : ℝ} (y dy : ℝ → ℝ)
    (hy : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (dy t) (Icc 0 T) t)
    (hineq : ∀ t ∈ Icc 0 T, dy t ≤ k * y t) (t : ℝ) (ht : t ∈ Icc 0 T) :
    y t ≤ Real.exp (k * t) * y 0 := by
  let Y := fun s : ℝ => Real.exp (-(k * s)) * y s
  let dY := fun s : ℝ => Real.exp (-(k * s)) * (dy s - k * y s)
  have hY (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivWithinAt Y (dY s) (Icc 0 T) s := by
    have he : HasDerivWithinAt (fun r => Real.exp (-(k * r)))
        (Real.exp (-(k * s)) * -k) (Icc 0 T) s := by
      simpa only [id_eq, mul_one] using (((hasDerivAt_id s).const_mul k).neg.exp).hasDerivWithinAt
    convert he.mul (hy s hs) using 1
    dsimp [dY]
    ring
  have hAnti : AntitoneOn Y (Icc 0 T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (fun s hs => (hY s hs).continuousWithinAt)
      (fun s hs => (hY s (interior_subset hs)).mono interior_subset)
    intro s hs
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (sub_nonpos.mpr (hineq s (interior_subset hs)))
  have h := hAnti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  change Real.exp (-(k * t)) * y t ≤ Real.exp (-(k * 0)) * y 0 at h
  rw [mul_zero, neg_zero, Real.exp_zero, one_mul, Real.exp_neg] at h
  rwa [← div_eq_inv_mul, div_le_iff₀ (Real.exp_pos _), mul_comm] at h

private theorem projection_energy_remainder (J : G →L[ℝ] H) (j : S →ₗᵢ[ℝ] H)
    (D : S →L[ℝ] G) (A : S →L[ℝ] S) (u a : H) (uE : G)
    (hStokes : ∀ x z, ⟪A x, z⟫ = ⟪D x, D z⟫)
    (hCompat : ∀ z, J (D z) = j z)
    (hExactForm : ∀ z, ⟪uE, z⟫ = ⟪a, J z⟫)
    (hComm : A (j.toContinuousLinearMap.adjoint u) = j.toContinuousLinearMap.adjoint a) :
    ‖D (j.toContinuousLinearMap.adjoint u) - uE‖ ≤ ‖uE‖ := by
  let p := j.toContinuousLinearMap.adjoint u
  have horth : ⟪uE, D p⟫ = ‖D p‖ ^ 2 := calc
    _ = ⟪a, J (D p)⟫ := hExactForm _
    _ = ⟪j.toContinuousLinearMap.adjoint a, p⟫ := by
      rw [hCompat]
      exact (j.toContinuousLinearMap.adjoint_inner_left p a).symm
    _ = ⟪A p, p⟫ := by rw [← hComm]
    _ = _ := by rw [hStokes, real_inner_self_eq_norm_sq]
  change ‖D p - uE‖ ≤ ‖uE‖
  apply le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
  rw [norm_sub_sq_real, real_inner_comm (uE) (D p), horth]
  linarith only [sq_nonneg ‖D p‖]

omit [CompleteSpace H] in
private theorem projected_convection_bound (J : G →L[ℝ] H)
    (c : G →ₗ[ℝ] G →ₗ[ℝ] G →ₗ[ℝ] ℝ) (q l4 : G → ℝ)
    (U u e r : G) {C : ℝ} (hC : 0 ≤ C) (hdecomp : U - u = e + r)
    (skew : ∀ a b z, c a b z = -c a z b)
    (holder_infty : ∀ b z, |c U b z| ≤ C * q U * ‖b‖ * ‖J z‖)
    (holder4 : ∀ a b z, |c a b z| ≤ C * l4 a * ‖b‖ * l4 z)
    (lady : ∀ a, (l4 a) ^ 2 ≤ C * ‖J a‖ * ‖a‖) :
    |c U U e - c u u e| ≤ (C * q U * ‖J r‖ +
      C ^ 2 * ‖u‖ * ‖J e‖ + C * l4 r * l4 u) * ‖e‖ := by
  have hcancel : c U e e = 0 := by linarith only [skew U e e]
  have hsplit : c U U e - c u u e = c U (U - u) e + c (U - u) u e := by
    simp only [map_sub, LinearMap.sub_apply]
    abel
  have hForm : c U U e - c u u e = -(c U e r) + c e u e - c r e u := by
    rw [hsplit, hdecomp]
    simp only [map_add, LinearMap.add_apply]
    rw [hcancel, zero_add, skew U r e, skew r u e]
    ring
  have hLady : |c e u e| ≤ C ^ 2 * ‖u‖ * ‖J e‖ * ‖e‖ := by
    calc
      _ ≤ C * l4 e * ‖u‖ * l4 e := holder4 _ _ _
      _ = (C * ‖u‖) * (l4 e) ^ 2 := by ring
      _ ≤ (C * ‖u‖) * (C * ‖J e‖ * ‖e‖) :=
        mul_le_mul_of_nonneg_left (lady e) (mul_nonneg hC (norm_nonneg _))
      _ = _ := by ring
  rw [hForm]
  calc
    _ ≤ |-(c U e r) + c e u e| + |c r e u| := abs_sub _ _
    _ ≤ |c U e r| + |c e u e| + |c r e u| := by
      have h := abs_add_le (-(c U e r)) (c e u e)
      rw [abs_neg] at h
      exact add_le_add_right h _
    _ ≤ C * q U * ‖e‖ * ‖J r‖ + C ^ 2 * ‖u‖ * ‖J e‖ * ‖e‖ +
        C * l4 r * ‖e‖ * l4 u :=
      add_le_add (add_le_add (holder_infty _ _) hLady) (holder4 _ _ _)
    _ = _ := by ring

private theorem square_sum_three_le (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith only [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

private noncomputable def spectralErrorCoefficient (C M Q Jnorm : ℝ) : ℝ :=
  3 * ((C * Q) ^ 2 + (C ^ 2 * M) ^ 2 + C ^ 4 * Jnorm * M ^ 3)

private theorem spectral_projected_error_bound
    (J : G →L[ℝ] H) (j : S →ₗᵢ[ℝ] H) (D : S →L[ℝ] G) (A : S →L[ℝ] S)
    (K : H →L[ℝ] H) (c : G →ₗ[ℝ] G →ₗ[ℝ] G →ₗ[ℝ] ℝ) (q l4 : G → ℝ)
    (U : ℝ → S) (Ue : ℝ → G) (u Au fh f : ℝ → H)
    {T C M Q ε : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) (hQ : 0 ≤ Q)
    (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hA : ∀ x z, ⟪A x, z⟫ = ⟪D x, D z⟫)
    (hK : ∀ x z, ⟪K x, z⟫ = ⟪x, K z⟫)
    (hKAu : ∀ t ∈ Icc 0 T, K (Au t) = u t)
    (hDisc : ∀ z, K (j (A z)) = j z)
    (hCompat : ∀ x, J (D x) = j x)
    (hExact : ∀ t ∈ Icc 0 T, J (Ue t) = u t)
    (hExactForm : ∀ t ∈ Icc 0 T, ∀ z, ⟪Ue t, z⟫ = ⟪Au t, J z⟫)
    (hUbound : ∀ t ∈ Icc 0 T, ‖Ue t‖ ≤ M)
    (hSup : ∀ t ∈ Icc 0 T, q (D (U t)) ≤ Q)
    (skew : ∀ a b z, c a b z = -c a z b)
    (holder_inf : ∀ t ∈ Icc 0 T, ∀ b z,
      |c (D (U t)) b z| ≤ C * q (D (U t)) * ‖b‖ * ‖J z‖)
    (holder4 : ∀ a b z, |c a b z| ≤ C * l4 a * ‖b‖ * l4 z)
    (lady : ∀ a, (l4 a) ^ 2 ≤ C * ‖J a‖ * ‖a‖)
    (testDisc : ∀ t ∈ Icc 0 T, ∀ z, ⟪fh t, j z⟫ = c (D (U t)) (D (U t)) (D z))
    (testExact : ∀ t ∈ Icc 0 T, ∀ z, ⟪f t, J z⟫ = c (Ue t) (Ue t) z)
    (hU0 : U 0 = j.toContinuousLinearMap.adjoint (u 0))
    (hU : ∀ t ∈ Icc 0 T, HasDerivWithinAt U
      (-A (U t) - j.toContinuousLinearMap.adjoint (fh t)) (Icc 0 T) t)
    (hu : ∀ t ∈ Icc 0 T, HasDerivWithinAt u (-Au t - f t) (Icc 0 T) t)
    (hTail : ∀ t ∈ Icc 0 T, ‖j (j.toContinuousLinearMap.adjoint (u t)) - u t‖ ≤ ε) :
    ∀ t ∈ Icc 0 T, ‖j (U t) - u t‖ ≤
      Real.sqrt (ε * Real.exp (spectralErrorCoefficient C M Q ‖J‖ * T)) + ε := by
  let P := j.toContinuousLinearMap.adjoint
  let p := fun t => P (u t)
  let e := fun t => U t - p t
  let r := fun t => D (p t) - Ue t
  let de := fun t => -A (e t) - P (fh t - f t)
  let y := fun t => ‖e t‖ ^ 2 + ε
  let dy := fun t => 2 * ⟪e t, de t⟫
  let k := spectralErrorCoefficient C M Q ‖J‖
  have hk : 0 ≤ k := by dsimp [k, spectralErrorCoefficient]; positivity
  have hSym (a b : S) : ⟪A a, b⟫ = ⟪a, A b⟫ := by
    rw [hA, real_inner_comm (A b) a, hA, real_inner_comm (D a) (D b)]
  have hP (t : ℝ) (ht : t ∈ Icc 0 T) : A (p t) = P (Au t) :=
    spectral_projection_commutes j A K (u t) (Au t) hSym hK (hKAu t ht) hDisc
  have hE (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivWithinAt e (de t) (Icc 0 T) t := by
    have h := (hU t ht).sub (P.hasFDerivAt.comp_hasDerivWithinAt t (hu t ht))
    have hdiff : (-A (U t) - P (fh t)) - P (-Au t - f t) = de t := by
      dsimp only [de, e]
      rw [map_sub P, map_sub P, map_neg, ← hP t ht, map_sub A]
      abel
    change HasDerivWithinAt e ((-A (U t) - P (fh t)) - P (-Au t - f t)) (Icc 0 T) t at h
    simpa only [hdiff] using h
  have hY (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivWithinAt y (dy t) (Icc 0 T) t :=
    (hE t ht).norm_sq.add_const ε
  have hYineq (t : ℝ) (ht : t ∈ Icc 0 T) : dy t ≤ k * y t := by
    have hr : ‖r t‖ ≤ M :=
      (projection_energy_remainder J j D A (u t) (Au t) (Ue t) hA hCompat
        (hExactForm t ht) (hP t ht)).trans (hUbound t ht)
    have hrJ : ‖J (r t)‖ ≤ ε := by
      dsimp only [r]
      rw [map_sub, hCompat, hExact t ht]
      exact hTail t ht
    have huJ : ‖J (Ue t)‖ ≤ ‖J‖ * M :=
      (J.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hUbound t ht) (norm_nonneg _))
    have heJ : ‖J (D (e t))‖ = ‖e t‖ := by rw [hCompat, j.norm_map]
    have hdec : D (U t) - Ue t = D (e t) + r t := by
      dsimp only [e, r]
      rw [map_sub D]
      abel
    have htF : ⟪P (fh t - f t), e t⟫ =
        c (D (U t)) (D (U t)) (D (e t)) - c (Ue t) (Ue t) (D (e t)) := by
      rw [j.toContinuousLinearMap.adjoint_inner_left, inner_sub_left]
      change ⟪fh t, j (e t)⟫ - ⟪f t, j (e t)⟫ = _
      rw [testDisc t ht, ← hCompat, testExact t ht]
    let a₁ := C * Q * ε
    let a₂ := C ^ 2 * M * ‖e t‖
    let a₃ := C * l4 (r t) * l4 (Ue t)
    let Θ := a₁ + a₂ + a₃
    have hF : |⟪P (fh t - f t), e t⟫| ≤ Θ * ‖D (e t)‖ := by
      rw [htF]
      have h := projected_convection_bound J c q l4 (D (U t)) (Ue t) (D (e t)) (r t)
        hC hdec skew (holder_inf t ht) holder4 lady
      rw [heJ] at h
      refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      apply add_le_add_right
      exact add_le_add
        (calc
          C * q (D (U t)) * ‖J (r t)‖ ≤ C * Q * ‖J (r t)‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hSup t ht) hC) (norm_nonneg _)
          _ ≤ a₁ := mul_le_mul_of_nonneg_left hrJ (mul_nonneg hC hQ))
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hUbound t ht) (sq_nonneg C)) (norm_nonneg _))
    have hDyeq : dy t = -2 * ‖D (e t)‖ ^ 2 - 2 * ⟪P (fh t - f t), e t⟫ := by
      dsimp only [dy]
      rw [real_inner_comm (de t) (e t), show de t = -A (e t) - P (fh t - f t) from rfl,
        inner_sub_left, inner_neg_left, hA, real_inner_self_eq_norm_sq]
      ring
    have hdBound : dy t ≤ Θ ^ 2 := by
      have hFneg := (neg_le_abs ⟪P (fh t - f t), e t⟫).trans hF
      nlinarith only [hDyeq, hFneg, sq_nonneg (Θ - ‖D (e t)‖), sq_nonneg ‖D (e t)‖]
    have hyle : ε ≤ y t := by dsimp [y]; linarith only [sq_nonneg ‖e t‖]
    have hye : ‖e t‖ ^ 2 ≤ y t := by dsimp [y]; linarith
    have h₁ : a₁ ^ 2 ≤ (C * Q) ^ 2 * y t := by
      have heps : ε ^ 2 ≤ ε := by nlinarith only [mul_le_mul_of_nonneg_right hε₁ hε]
      dsimp only [a₁]
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (heps.trans hyle) (sq_nonneg _)
    have h₂ : a₂ ^ 2 ≤ (C ^ 2 * M) ^ 2 * y t := by
      dsimp only [a₂]
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hye (sq_nonneg _)
    have h4r : (l4 (r t)) ^ 2 ≤ C * ε * M := by
      exact (lady _).trans (mul_le_mul (mul_le_mul_of_nonneg_left hrJ hC) hr
        (norm_nonneg _) (mul_nonneg hC hε))
    have h4u : (l4 (Ue t)) ^ 2 ≤ C * (‖J‖ * M) * M := by
      exact (lady _).trans (mul_le_mul (mul_le_mul_of_nonneg_left huJ hC) (hUbound t ht)
        (norm_nonneg _) (by positivity))
    have h₃ : a₃ ^ 2 ≤ (C ^ 4 * ‖J‖ * M ^ 3) * y t := by
      calc
        a₃ ^ 2 = C ^ 2 * ((l4 (r t)) ^ 2 * (l4 (Ue t)) ^ 2) := by dsimp [a₃]; ring
        _ ≤ C ^ 2 * ((C * ε * M) * (C * (‖J‖ * M) * M)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h4r h4u (sq_nonneg _) (by positivity)) (sq_nonneg _)
        _ = (C ^ 4 * ‖J‖ * M ^ 3) * ε := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hyle (by positivity)
    calc
      dy t ≤ Θ ^ 2 := hdBound
      _ ≤ 3 * (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) := square_sum_three_le _ _ _
      _ ≤ 3 * ((C * Q) ^ 2 * y t + (C ^ 2 * M) ^ 2 * y t +
        (C ^ 4 * ‖J‖ * M ^ 3) * y t) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁ h₂) h₃) (by norm_num)
      _ = _ := by dsimp [k, spectralErrorCoefficient]; ring
  have hy0 : y 0 = ε := by simp [y, e, p, P, hU0]
  intro t ht
  have h := scalar_energy_growth y dy hY hYineq t ht
  have hEbound : ‖e t‖ ^ 2 ≤ ε * Real.exp (k * T) := by
    have h₀ : ‖e t‖ ^ 2 ≤ y t := by dsimp [y]; linarith
    rw [hy0, mul_comm] at h
    exact (h₀.trans h).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hk)) hε)
  have habs : ‖e t‖ ≤ Real.sqrt (ε * Real.exp (k * T)) := by
    apply le_of_pow_le_pow_left₀ two_ne_zero (Real.sqrt_nonneg _)
    rwa [Real.sq_sqrt (by positivity)]
  rw [show j (U t) - u t = j (e t) + (j (p t) - u t) by
    dsimp only [e]; rw [j.map_sub]; abel]
  exact (norm_add_le _ _).trans (by rw [j.norm_map]; exact add_le_add habs (hTail t ht))

set_option maxHeartbeats 1000000 in
/-- Identify the spectral Galerkin velocity limit with the given strong
solution. The Galerkin and exact Stokes and convection forms agree on the
spectral subspaces. The exact velocity needs a bounded energy norm. Hölder
and Ladyzhenskaya use the uniform supremum bound only on the actual
Galerkin velocities. Pointwise convergence of the mass projections on the
exact trajectory becomes uniform on its compact image. The projected
energy estimate then proves strong mass convergence at every time. -/
theorem spectral_galerkin_velocity_limit {ι : Type*} {l : Filter ι}
    (Sᵢ : ι → Type*) [∀ i, NormedAddCommGroup (Sᵢ i)]
    [∀ i, InnerProductSpace ℝ (Sᵢ i)] [∀ i, CompleteSpace (Sᵢ i)]
    (J : G →L[ℝ] H) (j : ∀ i, Sᵢ i →ₗᵢ[ℝ] H)
    (D : ∀ i, Sᵢ i →L[ℝ] G) (A : ∀ i, Sᵢ i →L[ℝ] Sᵢ i)
    (K : H →L[ℝ] H) (c : G →ₗ[ℝ] G →ₗ[ℝ] G →ₗ[ℝ] ℝ) (q l4 : G → ℝ)
    (U : ∀ i, ℝ → Sᵢ i) (Ue : ℝ → G) (u Au : ℝ → H) (fh : ι → ℝ → H) (f : ℝ → H)
    {T C M Q : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) (hQ : 0 ≤ Q)
    (hA : ∀ i x z, ⟪A i x, z⟫ = ⟪D i x, D i z⟫)
    (hK : ∀ x z, ⟪K x, z⟫ = ⟪x, K z⟫)
    (hKAu : ∀ t ∈ Icc 0 T, K (Au t) = u t)
    (hDisc : ∀ i z, K (j i (A i z)) = j i z)
    (hCompat : ∀ i x, J (D i x) = j i x)
    (hExact : ∀ t ∈ Icc 0 T, J (Ue t) = u t)
    (hExactForm : ∀ t ∈ Icc 0 T, ∀ z, ⟪Ue t, z⟫ = ⟪Au t, J z⟫)
    (hUbound : ∀ t ∈ Icc 0 T, ‖Ue t‖ ≤ M)
    (hSup : ∀ i t, t ∈ Icc 0 T → q (D i (U i t)) ≤ Q)
    (skew : ∀ a b z, c a b z = -c a z b)
    (holder_inf : ∀ i t, t ∈ Icc 0 T → ∀ b z,
      |c (D i (U i t)) b z| ≤ C * q (D i (U i t)) * ‖b‖ * ‖J z‖)
    (holder4 : ∀ a b z, |c a b z| ≤ C * l4 a * ‖b‖ * l4 z)
    (lady : ∀ a, (l4 a) ^ 2 ≤ C * ‖J a‖ * ‖a‖)
    (testDisc : ∀ i t, t ∈ Icc 0 T → ∀ z, ⟪fh i t, j i z⟫ =
      c (D i (U i t)) (D i (U i t)) (D i z))
    (testExact : ∀ t ∈ Icc 0 T, ∀ z, ⟪f t, J z⟫ = c (Ue t) (Ue t) z)
    (hU0 : ∀ i, U i 0 = (j i).toContinuousLinearMap.adjoint (u 0))
    (hU : ∀ i t, t ∈ Icc 0 T → HasDerivWithinAt (U i)
      (-A i (U i t) - (j i).toContinuousLinearMap.adjoint (fh i t)) (Icc 0 T) t)
    (hu : ∀ t ∈ Icc 0 T, HasDerivWithinAt u (-Au t - f t) (Icc 0 T) t)
    (hProj : ∀ t ∈ Icc 0 T, Tendsto (fun i => j i ((j i).toContinuousLinearMap.adjoint (u t)))
      l (𝓝 (u t))) :
    ∀ t ∈ Icc 0 T, Tendsto (fun i => j i (U i t)) l (𝓝 (u t)) := by
  let P := fun i => (j i).toContinuousLinearMap.comp (j i).toContinuousLinearMap.adjoint
  let S₀ := u '' Icc 0 T
  let k := spectralErrorCoefficient C M Q ‖J‖
  have hcontr (i : ι) (x : H) : ‖P i x‖ ≤ ‖x‖ := by
    change ‖j i ((j i).toContinuousLinearMap.adjoint x)‖ ≤ ‖x‖
    rw [(j i).norm_map]
    exact adjoint_isometry_contract (j i) x
  have hcomp : IsCompact S₀ :=
    isCompact_Icc.image_of_continuousOn fun t ht => (hu t ht).continuousWithinAt
  have hConv (x : H) (hx : x ∈ S₀) : Tendsto (fun i => P i x) l (𝓝 x) := by
    obtain ⟨t, ht, htx⟩ := hx
    rw [← htx]
    exact hProj t ht
  intro t ht
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  let ε := min 1 (min (δ / 3) ((δ / 3) ^ 2 / Real.exp (k * T)))
  have hδ₁ : 0 < δ / 3 := by positivity
  have hε : 0 < ε := lt_min zero_lt_one (lt_min hδ₁ (div_pos (sq_pos_of_pos hδ₁) (Real.exp_pos _)))
  have hε₁ : ε ≤ 1 := min_le_left _ _
  have hεδ : ε ≤ δ / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have hεexp : ε ≤ (δ / 3) ^ 2 / Real.exp (k * T) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hroot : Real.sqrt (ε * Real.exp (k * T)) ≤ δ / 3 :=
    (Real.sqrt_le_sqrt ((le_div_iff₀ (Real.exp_pos _)).mp hεexp)).trans_eq
      (Real.sqrt_sq hδ₁.le)
  filter_upwards [uniform_projection_on_compact P S₀ hcomp hcontr hConv hε] with i hi
  have hTail (s : ℝ) (hs : s ∈ Icc 0 T) :
      ‖j i ((j i).toContinuousLinearMap.adjoint (u s)) - u s‖ ≤ ε :=
    (hi (u s) ⟨s, hs, rfl⟩).le
  have hb := spectral_projected_error_bound J (j i) (D i) (A i) K c q l4
    (U i) Ue u Au (fh i) f hC hM hQ hε.le hε₁ (hA i) hK hKAu (hDisc i) (hCompat i)
    hExact hExactForm hUbound (hSup i) skew (holder_inf i) holder4 lady (testDisc i) testExact
    (hU0 i) (hU i) hu hTail t ht
  rw [dist_eq_norm]
  change ‖j i (U i t) - u t‖ ≤ Real.sqrt (ε * Real.exp (k * T)) + ε at hb
  linarith only [hb, hroot, hεδ, hδ]

end LRISAV
