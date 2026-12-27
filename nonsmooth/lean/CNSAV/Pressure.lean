import CNSAV.BodyForce
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Mixed pressure recovery and time-window estimates. The test space X
is the entire discrete velocity space with the Dirichlet norm. E is the
ambient velocity mass space, P the full mean-zero pressure space and Q
its finite element subspace. The pairing has sign (p, div v). -/
namespace CNSAV
open scoped RealInnerProductSpace BigOperators

variable {X E P Q : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]

/-- A mixed inf-sup pair, written with a bounded right inverse of the
projected divergence. C also bounds the divergence pairing. -/
structure PressurePair (X P Q : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] (C : ℝ) where
  /-- Isometric realization of mean-zero discrete pressures. -/
  embed : Q →ₗᵢ[ℝ] P
  /-- Pairing of the test divergence with arbitrary mean-zero pressures. -/
  test : X →ₗ[ℝ] P →ₗ[ℝ] ℝ
  /-- Right inverse of the projected divergence. -/
  lift : Q →ₗ[ℝ] X
  /-- Constant enlarged to include one. -/
  one_le : 1 ≤ C
  /-- Continuity on the full pressure space. -/
  bounded : ∀ v p, |test v p| ≤ C*‖p‖*‖v‖
  /-- Uniform inf-sup bound. -/
  stable : ∀ q, ‖lift q‖ ≤ C*‖q‖
  /-- Right inverse on the discrete pressure space. -/
  right : ∀ q r, test (lift q) (embed r) = ⟪r,q⟫

namespace PressurePair
variable {C : ℝ} (D : PressurePair X P Q C)

/-- Every linear momentum residual vanishing on the discrete kernel
has exactly one mean-zero pressure. This includes arbitrary weak loads. -/
theorem recover [FiniteDimensional ℝ Q] (L : X →ₗ[ℝ] ℝ)
    (kernel : ∀ v, (∀ q, D.test v (D.embed q)=0) → L v=0) :
    ∃! p : Q, ∀ v, D.test v (D.embed p)=L v := by
  letI := FiniteDimensional.complete ℝ Q
  let p := (InnerProductSpace.toDual ℝ Q).symm (L.comp D.lift).toContinuousLinearMap
  have hp (q : Q) : ⟪p,q⟫ = L (D.lift q) := InnerProductSpace.toDual_symm_apply
  refine ⟨p,?_,?_⟩
  · intro v
    let q := (InnerProductSpace.toDual ℝ Q).symm
      ((D.test v).comp D.embed.toLinearMap).toContinuousLinearMap
    have hq (r : Q) : ⟪q,r⟫ = D.test v (D.embed r) := InnerProductSpace.toDual_symm_apply
    have hz := kernel (v-D.lift q) (fun r => by
      rw [map_sub,LinearMap.sub_apply,D.right,← hq,real_inner_comm,sub_self])
    rw [map_sub,sub_eq_zero] at hz
    rw [← hq,real_inner_comm,hp,hz]
  · intro r hr
    apply ext_inner_right ℝ
    intro q
    rw [← D.right q r,hr,hp]

/-- Best-approximation estimate from a full-space momentum residual.
The comparison q can be any discrete pressure. -/
theorem estimate {p : P} {ph : Q} (q : Q) {R : ℝ} (hR : 0 ≤ R)
    (weak : ∀ v, |D.test v (p-D.embed ph)| ≤ R*‖v‖) :
    ‖p-D.embed ph‖ ≤ (1+C^2)*‖p-D.embed q‖+C*R := by
  let z := q-ph
  have hc := zero_le_one.trans D.one_le
  have hz : ‖z‖ ≤ C*(R+C*‖p-D.embed q‖) := by
    by_cases h : ‖z‖=0
    · rw [h]; positivity
    have eq : D.test (D.lift z) (p-D.embed ph)-D.test (D.lift z) (p-D.embed q)=‖z‖^2 := by
      rw [← map_sub,show p-D.embed ph-(p-D.embed q)=D.embed z by
        dsimp only [z]; rw [map_sub]; abel,D.right,real_inner_self_eq_norm_sq]
    have b := (abs_sub _ _).trans (add_le_add (weak (D.lift z))
      (D.bounded (D.lift z) (p-D.embed q)))
    rw [eq,abs_of_nonneg (sq_nonneg _)] at b
    apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg z) (Ne.symm h))
    nlinarith only [b,mul_le_mul_of_nonneg_left (D.stable z)
      (show 0 ≤ R+C*‖p-D.embed q‖ by positivity)]
  have tri := dist_triangle p (D.embed q) (D.embed ph)
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,← map_sub,D.embed.norm_map] at tri
  dsimp [z] at hz
  linarith only [tri,hz]

/-- Restore a physical pressure from either scaled stage or endpoint
multipliers. The coefficient c is θ k for the stage and k for the endpoint. -/
theorem unscale (a b : Q) (c r : ℝ) (hc : 0 < c) (v : X) :
    D.test v (D.embed ((1/c) • a-r • b)) =
      (D.test v (D.embed a)-c*r*D.test v (D.embed b))/c := by
  simp only [map_sub,map_smul,smul_eq_mul]
  field_simp

/-- The two mixed solves give the physical momentum equation on every
test, including non-solenoidal tests. M and K are mass and stiffness.
Use c = θ k in the matrix and λ = c (stage) or λ = k (endpoint) in the
first right-hand side. F and G are the full force and convection forms. -/
theorem mixed_elimination (M K : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (F G : X → ℝ)
    (a d old : X) (pa pd : Q) {c l : ℝ} (r : ℝ) (hl : 0 < l)
    (first : ∀ v, M a v+c*K a v-D.test v (D.embed pa) =
      M old v-(l-c)*K old v+l*F v)
    (second : ∀ v, M d v+c*K d v-D.test v (D.embed pd) = G v) (v : X) :
    let rate := (1/l) • (a-old)-r • d
    M rate v+K (old+c • rate) v+r*G v-D.test v (D.embed ((1/l) • pa-r • pd)) = F v := by
  intro rate
  rw [D.unscale pa pd l r hl]
  simp only [rate,map_add,map_sub,map_smul,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,smul_eq_mul]
  field_simp
  linear_combination first v - l*r * second v

/-- Full momentum tests per unit time. The operator values L and Lh
include diffusion and convection. Both equations use the same load. -/
structure Momentum (D : PressurePair X P Q C) (inc : X →ₗ[ℝ] E)
    (du dU : E) (L Lh F : X → ℝ) (p : P) (ph : Q) : Prop where
  /-- Integrated reference equation divided by interval length. -/
  reference : ∀ v, ⟪du,inc v⟫+L v-D.test v p=F v
  /-- Mixed numerical equation on the full test space. -/
  numerical : ∀ v, ⟪dU,inc v⟫+Lh v-D.test v (D.embed ph)=F v

/-- Subtraction removes the prescribed forcing, including its gradient part. -/
theorem Momentum.difference {D : PressurePair X P Q C} {inc : X →ₗ[ℝ] E}
    {du dU : E} {L Lh F : X → ℝ} {p : P} {ph : Q}
    (eq : D.Momentum inc du dU L Lh F p ph) (v : X) :
    D.test v (p-D.embed ph) = ⟪du-dU,inc v⟫+(L v-Lh v) := by
  rw [map_sub,inner_sub_left]
  linarith only [eq.reference v,eq.numerical v]

end PressurePair
end CNSAV
