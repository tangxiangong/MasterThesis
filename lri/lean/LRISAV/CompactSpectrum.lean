import LRISAV.ContinuumRegularity
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Spectral basis of a compact positive injective operator. -/

namespace LRISAV

open Filter Set
open scoped RealInnerProductSpace Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem compact_attains_norm (A : H →L[ℝ] H) (hA : IsCompactOperator A) (hne : A ≠ 0) :
    ∃ x : H, ‖x‖ = 1 ∧ ‖A x‖ = ‖A‖ := by
  let ball := Metric.closedBall (0 : H) 1
  have hc := hA.isCompact_closure_image_closedBall (f := A.toLinearMap) 1
  have hnonempty : (closure (A '' ball)).Nonempty :=
    ⟨A 0, subset_closure ⟨0, by simp [ball], rfl⟩⟩
  obtain ⟨y, hy, hmax⟩ := hc.exists_isMaxOn hnonempty continuous_norm.continuousOn
  have hlow : ‖A‖ ≤ ‖y‖ := ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg _) fun v hv =>
    hmax (subset_closure ⟨v, by simpa [ball, dist_zero_right] using hv.le, rfl⟩)
  obtain ⟨seq, hmem, hlim⟩ := mem_closure_iff_seq_limit.mp hy
  choose x hx hxmap using hmem
  let l : Ultrafilter ℕ := Ultrafilter.of atTop
  obtain ⟨v, hv, hv₁⟩ := weak_limit_of_bounded l x (M := 1) fun n => by
    simpa [ball, dist_zero_right] using hx n
  have hstrong : Tendsto (A ∘ x) (l : Filter ℕ) (𝓝 y) := by
    rw [show A ∘ x = seq from funext hxmap]
    exact hlim.mono_left (Ultrafilter.of_le atTop)
  have hAv : A v = y := (hv.map A).unique fun w => hstrong.inner tendsto_const_nhds
  have hop := A.le_opNorm v
  rw [hAv] at hop
  have hp : 0 < ‖A‖ := norm_pos_iff.mpr hne
  have hunit : ‖v‖ = 1 := le_antisymm hv₁ (by nlinarith only [hop, hlow, hp])
  exact ⟨v, hunit, by rw [hAv]; exact le_antisymm (by simpa [hunit] using hop) hlow⟩

private theorem compact_positive_unit_eigenvector (A : H →L[ℝ] H) (hp : A.IsPositive)
    (hc : IsCompactOperator A) (hne : A ≠ 0) :
    ∃ (x : H) (eig : ℝ), 0 < eig ∧ ‖x‖ = 1 ∧ A x = eig • x := by
  obtain ⟨x, hx, hAx⟩ := compact_attains_norm A hc hne
  let Q := A.adjoint.comp A
  have hQ : IsSelfAdjoint Q := IsSelfAdjoint.star_mul_self A
  have hQinner (v : H) : Q.reApplyInnerSelf v = ‖A v‖ ^ 2 := by
    change RCLike.re ⟪A.adjoint (A v), v⟫ = _
    rw [A.adjoint_inner_left, ← norm_sq_eq_re_inner (𝕜 := ℝ)]
  have hMax : IsMaxOn Q.reApplyInnerSelf (Metric.sphere 0 ‖x‖) x := by
    intro v hv
    have hv₁ : ‖v‖ = 1 := by simpa [dist_zero_right, hx] using hv
    change Q.reApplyInnerSelf v ≤ Q.reApplyInnerSelf x
    rw [hQinner, hQinner, hAx]
    exact pow_le_pow_left₀ (norm_nonneg _) (by simpa [hv₁] using A.le_opNorm v) 2
  have hQx := hQ.eq_smul_self_of_isLocalExtrOn_real (Or.inr hMax.localize)
  have hAA : A (A x) = ‖A‖ ^ 2 • x := by
    change A.adjoint (A x) = _ at hQx
    rw [hp.isSelfAdjoint.adjoint_eq] at hQx
    simpa only [ContinuousLinearMap.rayleighQuotient, hQinner, hx, hAx, one_pow, div_one] using hQx
  let y := A x + ‖A‖ • x
  have hy : y ≠ 0 := by
    intro hzero
    have hf := congrArg (fun z => ⟪z, x⟫) hzero
    simp only [y, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hx, one_pow, mul_one, inner_zero_left] at hf
    linarith [hp.inner_nonneg_left x, norm_pos_iff.mpr hne]
  have hey : A y = ‖A‖ • y := by
    simp only [y, map_add, map_smul, hAA, smul_add, smul_smul, pow_two]
    exact add_comm _ _
  refine ⟨‖y‖⁻¹ • y, ‖A‖, norm_pos_iff.mpr hne, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
  · rw [map_smul, hey, smul_comm]

/-- A compact positive injective operator on a real Hilbert space has a
Hilbert basis of eigenvectors with strictly positive eigenvalues. The
orthogonal complement of any eigenfamily is invariant, so a maximal
orthonormal eigenfamily exhausts the whole space. -/
theorem compact_positive_hilbertBasis (A : H →L[ℝ] H) (hp : A.IsPositive)
    (hc : IsCompactOperator A) (hInj : Function.Injective A) :
    ∃ (s : Set H) (b : HilbertBasis s ℝ H) (eig : s → ℝ),
      (∀ i, 0 < eig i) ∧ ∀ i, A (b i) = eig i • b i := by
  classical
  let eigenvectors := {x : H | ∃ a : ℝ, 0 < a ∧ A x = a • x}
  let families := {s : Set H | Orthonormal ℝ (Subtype.val : s → H) ∧ s ⊆ eigenvectors}
  have hchains (c : Set (Set H)) (hc' : c ⊆ families) (hchain : IsChain (· ⊆ ·) c)
      (_ : c.Nonempty) : ∃ ub ∈ families, ∀ w ∈ c, w ⊆ ub := by
    refine ⟨⋃₀ c, ⟨orthonormal_sUnion_of_directed hchain.directedOn
      fun x hx => (hc' hx).1, ?_⟩, fun _ => Set.subset_sUnion_of_mem⟩
    exact Set.sUnion_subset fun x hx => (hc' hx).2
  obtain ⟨s, hs⟩ := zorn_subset_nonempty families hchains ∅
    ⟨orthonormal_empty ℝ H, empty_subset _⟩
  have hOrtho := hs.2.1.1
  let S := Submodule.span ℝ s
  let W := Sᗮ
  have hS (v : H) (hv : v ∈ S) : A v ∈ S := by
    refine Submodule.span_induction (p := fun x _ => A x ∈ S) ?_ ?_ ?_ ?_ hv
    · intro u hu
      obtain ⟨a, _, ha⟩ := hs.2.1.2 hu
      rw [ha]
      exact S.smul_mem _ (Submodule.subset_span hu)
    · simp
    · intro u v _ _ hu hv
      rw [map_add]
      exact S.add_mem hu hv
    · intro a u _ hu
      rw [map_smul]
      exact S.smul_mem a hu
  have hW (v : H) (hv : v ∈ W) : A v ∈ W := by
    refine (S.mem_orthogonal _).2 fun u hu => ?_
    exact (hp.isSelfAdjoint.isSymmetric u v).symm.trans
      ((S.mem_orthogonal _).1 hv _ (hS u hu))
  let B := W.orthogonalProjection.comp (A.comp W.subtypeL)
  have hB (v : W) : (B v : H) = A v :=
    congrArg Subtype.val (W.orthogonalProjection_mem_subspace_eq_self ⟨A v, hW v v.property⟩)
  have hWbot : W = ⊥ := by
    by_contra hne
    obtain ⟨z, hz, hzne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hBne : B ≠ 0 := by
      intro hzero
      have hz' : A z = 0 := by simpa [hzero] using (hB ⟨z, hz⟩).symm
      exact hzne (hInj (hz'.trans A.map_zero.symm))
    have hBc : IsCompactOperator B := (hc.comp_clm W.subtypeL).clm_comp W.orthogonalProjection
    obtain ⟨v, eig, heig, hv, hBv⟩ := compact_positive_unit_eigenvector B
      (hp.orthogonalProjection_comp W) hBc hBne
    have hvA : (v : H) ∈ eigenvectors :=
      ⟨eig, heig, (hB v).symm.trans (congrArg Subtype.val hBv)⟩
    have hpair (u : H) (hu : u ∈ s) : ⟪u, (v : H)⟫ = 0 :=
      (S.mem_orthogonal _).1 v.property _ (Submodule.subset_span hu)
    have hvnorm : ⟪(v : H), (v : H)⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq]
      change ‖v‖ ^ 2 = 1
      rw [hv, one_pow]
    have hvs : (v : H) ∉ s := fun h => by linarith only [hpair v h, hvnorm]
    have hnew : Orthonormal ℝ (Subtype.val : ↥(insert (v : H) s) → H) := by
      rw [orthonormal_subtype_iff_ite]
      intro a ha d hd
      rcases Set.mem_insert_iff.mp ha with rfl | ha
      · rcases Set.mem_insert_iff.mp hd with rfl | hd
        · simp [hvnorm]
        · rw [if_neg (ne_of_mem_of_not_mem hd hvs).symm, real_inner_comm]
          exact hpair d hd
      · rcases Set.mem_insert_iff.mp hd with rfl | hd
        · rw [if_neg (ne_of_mem_of_not_mem ha hvs)]
          exact hpair a ha
        · exact orthonormal_subtype_iff_ite.mp hOrtho a ha d hd
    have hfamily : insert (v : H) s ∈ families := ⟨hnew, Set.insert_subset hvA hs.2.1.2⟩
    have heq := hs.2.eq_of_ge hfamily (Set.subset_insert _ _)
    exact hvs (heq ▸ Set.mem_insert _ _)
  have hspan : (Submodule.span ℝ (Set.range (Subtype.val : s → H)))ᗮ = ⊥ := by
    simpa only [Subtype.range_coe_subtype, Set.setOf_mem_eq] using hWbot
  let b := HilbertBasis.mkOfOrthogonalEqBot hOrtho hspan
  choose eig heig heq using fun k : s => hs.2.1.2 k.property
  refine ⟨s, b, eig, heig, ?_⟩
  intro k
  have hb : ⇑b = (Subtype.val : s → H) := HilbertBasis.coe_mkOfOrthogonalEqBot _ _
  simpa only [hb] using heq k

end LRISAV
