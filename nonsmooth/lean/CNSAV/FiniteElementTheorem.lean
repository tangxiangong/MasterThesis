import CNSAV.FiniteElementSpatial
import CNSAV.MainStability

namespace CNSAV
open Set MeasureTheory
open scoped BigOperators

/-- The spatial assumptions and external Sobolev inputs used by the
proof, without any of the article's derived convection inequalities.
The ambient L² and Dirichlet spaces are E and X. Weak divergence lives
in the mixed Galerkin data and exact divergence in DivergenceRegime. -/
structure SobolevInputs
    {H V X E Ω F : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace Ω] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (J : H ≃L[ℝ] V) (mass : V →ₗᵢ[ℝ] E) (energy : H →ₗᵢ[ℝ] X) (inc : X →L[ℝ] E)
    (grad4 : Seminorm ℝ X) (linf : Seminorm ℝ V) (l4 : V → ℝ) (μ : Measure Ω)
    (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H) (h C ε χ : ℝ) where
  fields : VelocityFields (E := F) μ (energyNorm J) l4 (fun v => grad4 (energy (J.symm v))) linf
  regime : DivergenceRegime fields ε C χ
  poincare : ∀ x,‖inc x‖ ≤ C*‖x‖
  embed4 : ∀ v,l4 v ≤ C*energyNorm J v
  interpolate4 : ∀ v,l4 v ≤ C*Real.sqrt (‖v‖*energyNorm J v)
  maximumInverse : ∀ v,linf v ≤ C/h*‖v‖
  continuousGN : ∀ v,(linf v)^6 ≤ C*‖v‖^2*(grad4 (energy (J.symm v)))^4
  convection : ∀ a v z,convectionForm J b a v z=(fields.advective a v z-fields.advective a z v)/2

structure FiniteElementAssumptions
    {H V X E Ω F : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace Ω] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (J : H ≃L[ℝ] V) (mass : V →ₗᵢ[ℝ] E) (energy : H →ₗᵢ[ℝ] X) (inc : X →L[ℝ] E)
    (Z : Submodule ℝ X) (grad4 : Seminorm ℝ X) (linf : Seminorm ℝ V) (l4 : V → ℝ) (μ : Measure Ω)
    (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H) (h C ε χ : ℝ)
    extends SobolevInputs (F := F) J mass energy inc grad4 linf l4 μ b h C ε χ where
  lifting : StokesLiftData J mass energy inc Z grad4 h C

noncomputable def strongSum {H V : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (N : ℕ) (t : ℕ → ℝ) (J : H ≃L[ℝ] V) (U : ℕ → V) (S : ℕ → ℝ) :=
  (∑ i ∈ Finset.range N,stepSize t i*‖stokesOperator J (stepVelocity U i)‖^2) +
  (∑ i ∈ Finset.range N,stepSize t i*‖(1/stepSize t i) • (U (i+1)-U i)‖^2) +
  (∑ i ∈ Finset.range N,stepSize t i*((S (i+1)-S i)/stepSize t i)^2)

section
variable {H V : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace H] [CompleteSpace V] in
theorem errorDissipation_nonneg (N : ℕ) (t : ℕ → ℝ) (J : H ≃L[ℝ] V) (w : ℝ → H)
    (ν γ : ℝ) (hν : 0 ≤ ν) (hγ : 0 ≤ γ) (U : ℕ → V) (S : ℕ → ℝ)
    (zero : t 0=0) (mesh : StrictMono t) :
    0 ≤ errorDissipation N J w t ν γ U S := by
  have first : 0 ≤ t 1 := by rw [← zero]; exact mesh.monotone (Nat.zero_le _)
  have step i : 0 ≤ regK t i := sub_nonneg.mpr (mesh.monotone (by omega))
  unfold errorDissipation
  dsimp only
  refine add_nonneg (add_nonneg ?_ ?_) (Finset.sum_nonneg fun i _ => ?_)
  · positivity
  · positivity
  · have := step i
    positivity
end

set_option maxHeartbeats 1400000 in
/-- The article's convergence and strong stability theorem, starting
from the Fortin and mixed Stokes approximation, Sobolev and inverse
hypotheses. HillSuliSpatialError is the separately stated external
spatial-error result used for the total velocity error. -/
theorem main_from_finite_element_assumptions
    (T ν γ C E₀ G D R P α Cδ ε : ℝ)
    (hT : 0 < T) (hν : 0 < ν) (hγ : 0 < γ) (hC : 1 ≤ C) (hE : 0 ≤ E₀)
    (hG : 0 ≤ G) (hα : 3/4 < α) (hR : 0 ≤ R) (hd : 0 ≤ Cδ) (he : 0 < ε) (he₁ : ε ≤ 1/2) :
    ∃ c > 0, ∃ M ≥ 0, ∀ {H V X E Ω F : Type}
      [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      [NormedAddCommGroup X] [InnerProductSpace ℝ X]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      [MeasurableSpace Ω] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      (N : ℕ) (τ h χ : ℝ) (t : ℕ → ℝ) (J : H ≃L[ℝ] V) (mass : V →ₗᵢ[ℝ] E)
      (energy : H →ₗᵢ[ℝ] X) (inc : X →L[ℝ] E) (Z : Submodule ℝ X)
      (grad4 : Seminorm ℝ X) (linf : Seminorm ℝ V) (l4 : V → ℝ) (μ : Measure Ω)
      (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H) (u₀ : Z)
      (w y η ξ : ℝ → H) (U : ℕ → V) (S : ℕ → ℝ),
      0 < h → h ≤ 1 → 0 < τ → τ ≤ 1 → τ^2 ≤ c*h^χ → MeshBounds N t T τ α G D R P →
      t 1=t 2-t 1 → t 1 ≤ Cδ*τ^4 →
      FiniteElementAssumptions (F := F) J mass energy inc Z grad4 linf l4 μ b h C ε χ →
      ‖(u₀:X)‖ ≤ E₀ → w 0=energyProjection J mass (inc (u₀:X)) →
      (∀ x, HasDerivAt w (y x) x) → (∀ x,HasDerivAt y (η x) x) →
      (∀ x,HasDerivAt η (ξ x) x) → Continuous ξ →
      (∀ x,J (y x)+ν • stokesOperator J (J (w x))+convectionOperator J b (J (w x)) (J (w x))=0) →
      Trajectory (N+2) t ν γ (J (w 0)) (fun u v => stiffnessForm J u v)
        (fun u v z => convectionForm J b u v z) U S →
      (∀ i ≤ N+2,jointEnergy J w t γ U S i + errorDissipation N J w t ν γ U S ≤ M*τ^4) ∧
      (∀ i ≤ N+2,‖J.symm (U i)‖^2+(S i)^2 ≤ M) ∧
      (∀ i ≤ N+2,Real.sqrt (min 1 (t i))*(linf (U i))^2 ≤ M) ∧
      strongSum (N+2) t J U S ≤ M ∧
      (∀ (u : ℝ → E) (h1 : E → ℝ) (Cs : ℝ), 0 ≤ Cs → (∀ v,0 ≤ h1 v) →
        HillSuliSpatialError u (fun x => mass (J (w x))) h1 h Cs T →
        ∀ i, 0 < i → i ≤ N+2 →
          ‖u (t i)-mass (U i)‖ ≤ Real.sqrt M*τ^2+Cs*h^2*(min 1 (t i))^(-(1/2:ℝ)) ∧
          |Real.exp (-γ*t i)-S i| ≤ Real.sqrt M*τ^2) := by
  let Cs := interpolationConstant C
  let Cinv := Cs*(1+ν+1/Real.sqrt ν)
  let Cq := quadraticConstant C ε
  let L := (1+ν)*(C*(1+C))^2*E₀^2
  have c0 := zero_le_one.trans hC
  have s1 : 1 ≤ Cs := (le_max_left _ _).trans (le_max_right _ _)
  have s0 := zero_le_one.trans s1
  have sc : C ≤ Cs := le_max_left _ _
  have hI : 0 ≤ Cinv := by dsimp [Cinv]; positivity
  have hq : 0 ≤ Cq := by dsimp [Cq,quadraticConstant]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  obtain ⟨K,hK,controls⟩ := spatial_control_from_pairings ν Cs hν s1
  obtain ⟨c,hc,M,hM,proof⟩ := main_stability T ν γ K L G D R P α Cq Cδ Cinv hT hν hγ hK hL hG hα hR hq hd hI
  refine ⟨c,hc,M,hM,?_⟩
  intro H V X E Ω F _ _ _ _ _ _ _ _ _ _ _ _ _ _ N τ h χ t J mass energy inc Z grad4 linf l4 μ b u₀ w y η ξ U S
    hh hh1 hτ hτ1 coupling mesh equal startup data initialDatum initial hw hy hη cξ ode scheme
  let g4 := fun v => grad4 (energy (J.symm v))
  have norms := spatial_norms_from_lift J mass energy inc Z grad4 l4 linf h C hh hC data.lifting
    data.poincare data.fields.l4_nonneg data.embed4 data.interpolate4 data.continuousGN
  have fe := controls J b l4 g4 linf data.fields.advective data.fields.divergencePairing
    norms data.fields.derive_pairings data.convection
  have inv := inverse_control_from_estimates J linf h ν Cs hh hν s0
    (fun v => (data.lifting.inverse v).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right sc hh.le) (norm_nonneg _)))
    (fun v => (data.maximumInverse v).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right sc hh.le) (norm_nonneg _))) norms.agmon
  have quad := quadratic_from_incompressibility J b l4 g4 linf data.fields C h ε χ hC hh hh1 he he₁
    data.regime data.lifting.inverse data.interpolate4 data.convection
  have mass₀ : ‖J (w 0)‖ ≤ C*E₀ := by
    rw [initial]
    exact (projection_mass_stable J mass _).trans
      ((data.poincare _).trans (mul_le_mul_of_nonneg_left initialDatum c0))
  have energy₀ : ‖w 0‖ ≤ C*(1+C)*E₀ := by
    rw [initial]
    exact (projection_energy_stable J mass _ (data.lifting.fortin u₀) ‖(u₀:X)‖ h C hh c0
      data.lifting.inverse (data.lifting.fortinL2 _) (data.lifting.fortinH1 _)).trans
      (mul_le_mul_of_nonneg_left initialDatum (by positivity))
  have base : 0 ≤ (C*(1+C))^2*E₀^2 := by positivity
  have hb : (C*E₀)^2 ≤ (C*(1+C)*E₀)^2 := by
    apply pow_le_pow_left₀ (mul_nonneg c0 hE)
    nlinarith only [mul_nonneg (sq_nonneg C) hE]
  have i₀ : ‖J (w 0)‖^2 ≤ L := by
    dsimp [L]
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) mass₀ 2,hb,mul_nonneg hν.le base]
  have i₁ : ν*‖w 0‖^2 ≤ L := by
    dsimp [L]
    nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) energy₀ 2) hν.le,base]
  have result := proof N τ h χ t J b linf w y η ξ U S hh hh1 (divergence_exponent he.le data.regime) hτ hτ1
    coupling mesh equal startup fe inv quad hw hy hη cξ ode i₀ i₁ scheme
  obtain ⟨time,nodes,maxNorm,strong⟩ := result
  refine ⟨time,nodes,maxNorm,strong,?_⟩
  intro u h1 Ksp hs hn space i hi index
  have mem : t i ∈ Ioc 0 T := ⟨by rw [← mesh.zero]; exact mesh.increasing hi,
    by rw [← mesh.endTime]; exact mesh.increasing.monotone index⟩
  have err : jointEnergy J w t γ U S i ≤ M*τ^4 :=
    (le_add_of_nonneg_right (errorDissipation_nonneg N t J w ν γ hν.le hγ.le U S mesh.zero mesh.increasing)).trans
      (time i index)
  exact main_total mass J u w t U S h1 i hh.le hs hM mem hn space err

end CNSAV
