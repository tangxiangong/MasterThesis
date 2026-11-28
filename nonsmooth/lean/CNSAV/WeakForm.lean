import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

namespace CNSAV
open MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Domain integration of ((a·∇)b,c); Db is the weak derivative field
(which is the element gradient on the interior of an affine triangle). -/
noncomputable def advect (μ : Measure Ω) (a : Ω → E) (Db : Ω → E →L[ℝ] E) (c : Ω → E) :=
  ∫ x, ⟪Db x (a x), c x⟫ ∂μ

noncomputable def skewForm (μ : Measure Ω) (a b c : Ω → E) (Db Dc : Ω → E →L[ℝ] E) :=
  (advect μ a Db c-advect μ a Dc b)/2

theorem skew_swap (μ : Measure Ω) (a b c : Ω → E) (Db Dc : Ω → E →L[ℝ] E) :
    skewForm μ a b c Db Dc = - skewForm μ a c b Dc Db := by
  unfold skewForm; ring

theorem skew_self (μ : Measure Ω) (a b : Ω → E) (Db : Ω → E →L[ℝ] E) :
    skewForm μ a b b Db Db = 0 := by simp [skewForm]

theorem advect_bound (μ : Measure Ω) (a c : Ω → E) (Db : Ω → E →L[ℝ] E)
    (integrable : Integrable (fun x => ‖Db x‖*‖a x‖*‖c x‖) μ) :
    |advect μ a Db c| ≤ ∫ x, ‖Db x‖*‖a x‖*‖c x‖ ∂μ := by
  rw [← Real.norm_eq_abs]
  unfold advect
  apply le_trans (norm_integral_le_integral_norm _)
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => norm_nonneg _) integrable
  exact Filter.Eventually.of_forall fun x =>
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      ((Db x).le_opNorm (a x)) (norm_nonneg _))

/-- Hölder for the actual integrated convection density. Choosing the
three exponents as 4,2,4 or 2,4,4 gives the spatial pairings used in
the manuscript; infinite exponents are also permitted. -/
theorem advect_holder (μ : Measure Ω) (a c : Ω → E) (Db : Ω → E →L[ℝ] E)
    (p q r s : ℝ≥0∞) [ENNReal.HolderTriple p q r] [ENNReal.HolderTriple r s 1]
    (ha : AEStronglyMeasurable a μ) (hd : AEStronglyMeasurable Db μ)
    (hc : AEStronglyMeasurable c μ) :
    ‖advect μ a Db c‖ₑ ≤ eLpNorm Db p μ*eLpNorm a q μ*eLpNorm c s μ := by
  let v := fun x => Db x (a x)
  have ev : Continuous (fun q : (E →L[ℝ] E) × E => q.1 q.2) := by fun_prop
  have hv : AEStronglyMeasurable v μ := ev.comp_aestronglyMeasurable (hd.prodMk ha)
  have h₁ : eLpNorm v r μ ≤ eLpNorm Db p μ*eLpNorm a q μ := by
    simpa [v] using (eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm (p := p) (q := q) (r := r)
      hd ha (fun f x => f x) 1 (Filter.Eventually.of_forall (fun x => by
        simpa using (Db x).le_opNorm (a x))))
  have h₂ := eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm (p := r) (q := s) (r := 1)
    hv hc (fun u z => ⟪u,z⟫) 1 (Filter.Eventually.of_forall (fun x => by
      simpa using abs_real_inner_le_norm (v x) (c x)))
  have hi := enorm_integral_le_lintegral_enorm (μ := μ) (fun x => ⟪v x,c x⟫)
  rw [← eLpNorm_one_eq_lintegral_enorm] at hi
  simpa [advect,v] using hi.trans ((by simpa using h₂ :
    eLpNorm (fun x => ⟪v x,c x⟫) 1 μ ≤ eLpNorm v r μ*eLpNorm c s μ).trans
    (mul_le_mul_right' h₁ _))

/-- The weakly solenoidal space is the kernel of the entire pressure
test functional. Membership requires testing against every pressure. -/
noncomputable def solenoidalSpace {X Q : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Q] [Module ℝ Q]
    (div : X →ₗ[ℝ] Q →ₗ[ℝ] ℝ) : Submodule ℝ X := LinearMap.ker div

theorem mem_solenoidalSpace {X Q : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Q] [Module ℝ Q] (div : X →ₗ[ℝ] Q →ₗ[ℝ] ℝ) (v : X) :
    v ∈ solenoidalSpace div ↔ ∀ q, div v q=0 := by
  change div v=0 ↔ _
  constructor
  · intro h q; rw [h]; rfl
  · intro h; ext q; exact h q

/-- The velocity load is a functional on the solenoidal velocity space.
Mass inversion is its Riesz representation. -/
noncomputable def rieszLoad {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (g : V →L[ℝ] ℝ) : V := (InnerProductSpace.toDual ℝ V).symm g

theorem test_rieszLoad {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (g : V →L[ℝ] ℝ) (v : V) : ⟪rieszLoad g,v⟫ = g v :=
  InnerProductSpace.toDual_symm_apply

theorem projection_error_to_approximant {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (S : Submodule ℝ V) [S.HasOrthogonalProjection] (v : V) (vI : S) :
    ‖S.starProjection v-(vI:V)‖ ≤ ‖v-(vI:V)‖ := by
  have h := S.norm_starProjection_apply_le (v-(vI:V))
  simpa [map_sub] using h

/-- In the energy inner product, the dual norm of the stiffness
functional is exactly the H¹ seminorm. -/
theorem stiffness_dual_norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v : H) : ‖innerSL ℝ v‖ = ‖v‖ := innerSL_apply_norm ℝ v

end CNSAV
