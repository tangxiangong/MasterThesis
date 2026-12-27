import CNSAV.Discrete
import CNSAV.External

namespace CNSAV
open scoped RealInnerProductSpace BigOperators
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

noncomputable def predictor (r : ℝ) (u : ℕ → V) (i : ℕ) :=
  (1+r/2) • u (i+1)-(r/2) • u i

noncomputable def midpoint (u : ℕ → V) (i : ℕ) := stage (1/2) (u (i+2)) (u (i+1))

noncomputable def midpointS (s : ℕ → ℝ) (i : ℕ) :=
  (1/2)*s (i+2)+(1-(1/2))*s (i+1)

noncomputable def nodalEnergy (w U : ℕ → V) (s S : ℕ → ℝ) (i : ℕ) :=
  ‖w i-U i‖^2+(s i-S i)^2

/-- Local data after the two BE endpoints, which have indices 0 and 1
in this window. Both momentum equations use the same load, which has
already canceled in their difference. The scalar equations stay separate. -/
structure RegularSteps (N : ℕ) (w U : ℕ → V) (s S k r β : ℕ → ℝ)
    (ν γ : ℝ) (A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (rv : ℕ → V →ₗ[ℝ] ℝ) (rs : ℕ → ℝ) : Prop where
  /-- Numerical scalar balance. -/
  numericalScalar : ∀ i < N, S (i+2)-S (i+1)+k i*γ*midpointS S i =
    k i*β i*b (predictor (r i) U i) (predictor (r i) U i) (midpoint U i)
  /-- Sampled minus numerical momentum, including the residual. -/
  velocity : ∀ i < N, ∀ v, ⟪w (i+2)-w (i+1),v⟫+k i*ν*A (midpoint w i) v+
    k i*β i*midpointS s i*b (predictor (r i) w i) (predictor (r i) w i) v -
    (⟪U (i+2)-U (i+1),v⟫+k i*ν*A (midpoint U i) v+
      k i*β i*midpointS S i*b (predictor (r i) U i) (predictor (r i) U i) v)=k i*rv i v
  /-- Sampled scalar balance. -/
  scalar : ∀ i < N, s (i+2)-s (i+1)+k i*γ*midpointS s i=
    k i*(rs i+β i*b (predictor (r i) w i) (predictor (r i) w i) (midpoint w i))

set_option maxHeartbeats 1200000 in
/-- From weak FE equations and consistency/spatial bounds to the nodal
and accumulated temporal errors. The only mesh inverse coefficient H
multiplies the purely quadratic difference of the two predictors. -/
theorem regular_convergence (N : ℕ) (w U : ℕ → V) (s S k r β : ℕ → ℝ)
    (A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (h1 : V → ℝ) (rv : ℕ → V →ₗ[ℝ] ℝ) (rs ρ W : ℕ → ℝ)
    (ν γ R C H K τ M κA κR : ℝ) (hν : 0 < ν) (hγ : 0 < γ) (hR : 0 ≤ R)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hK : 1 ≤ K) (hM : 0 ≤ M)
    (data : RegularSteps N w U s S k r β ν γ A b rv rs)
    (hn : ∀ v, 0 ≤ h1 v) (ha : ∀ v, A v v=(h1 v)^2)
    (hk : ∀ i, 0 ≤ k i) (hw : ∀ i, 0 ≤ W i) (hρ : ∀ i, 0 ≤ ρ i)
    (ratio : ∀ i < N, 0 ≤ r i ∧ r i ≤ R)
    (resV : ∀ i < N, ∀ v, |rv i v| ≤ ρ i*h1 v)
    (resS : ∀ i < N, |rs i| ≤ ρ i)
    (scalarFactor : ∀ i < N, |β i*midpointS s i| ≤ K)
    (velFactor : ∀ i < N, |β i| *h1 (midpoint w i) ≤ K)
    (linear : ∀ i < N, ∀ d v, let X := predictor (r i) w i
      |b d X v+b X d v| ≤ (C*W i*‖d‖)*h1 v)
    (quadratic : ∀ d v, |b d d v| ≤ (H*‖d‖^2)*h1 v)
    (aBudget : ∀ j ≤ N, ∑ i ∈ Finset.range j, k i*(1+C^2*(W i)^2) ≤ κA)
    (rBudget : ∀ j ≤ N, max (nodalEnergy w U s S 0) (nodalEnergy w U s S 1)+
      ((2/ν+2/γ)*K^2)*(∑ i ∈ Finset.range j, k i*(ρ i)^2) ≤ κR*τ^4)
    (room : Real.exp (4*((2/ν+2/γ)*K^2)*(2*(1+R/2)^2)*κA)*κR ≤ M)
    (coupling : H^2*(2*(2*(1+R/2)^2)*M*τ^4) ≤ 1) :
    (∀ i ≤ N, max (nodalEnergy w U s S i) (nodalEnergy w U s S (i+1)) ≤ M*τ^4) ∧
    (∑ i ∈ Finset.range N, k i*(ν*(h1 (midpoint (fun j => w j-U j) i))^2+
      γ*(midpointS (fun j => s j-S j) i)^2)) ≤
      (κR+(4*((2/ν+2/γ)*K^2)*(2*(1+R/2)^2)*κA)*M)*τ^4 := by
  let E := nodalEnergy w U s S
  let P := (2/ν+2/γ)*K^2
  let Cr := 2*(1+R/2)^2
  let d := fun i => ‖predictor (r i) w i-predictor (r i) U i‖
  let D := fun i => C*W i*d i+H*(d i)^2
  let diss := fun i => k i*(ν*(h1 (midpoint (fun j => w j-U j) i))^2+
      γ*(midpointS (fun j => s j-S j) i)^2)
  have cp : 0 ≤ P := by dsimp [P]; positivity
  have cr : 0 ≤ Cr := by dsimp [Cr]; positivity
  have hd i : 0 ≤ d i := norm_nonneg _
  have hD i : 0 ≤ D i := by dsimp only [D]; have := hw i; have := hd i; positivity
  have tested (i) (hi : i < N) : E (i+2)-E (i+1)+diss i ≤
      P*(k i*(ρ i)^2)+(P*k i)*(D i)^2 := by
    let X := predictor (r i) w i
    let Y := predictor (r i) U i
    have bound := scheme_error_estimate A h1 (b X X) (b Y Y) (rv i)
      (w (i+2)) (w (i+1)) (U (i+2)) (U (i+1)) (s (i+2)) (s (i+1))
      (S (i+2)) (S (i+1)) (1/2) (k i) ν γ (β i) (rs i) (ρ i) (D i)
      (hk i) hν hγ ha (resV i hi) (fun v => convective_dual_difference b X Y h1 (C*W i) H
        (linear i hi _) (quadratic _) v) (data.numericalScalar i hi) (data.velocity i hi) (data.scalar i hi)
    dsimp only at bound
    have rhs := local_error_budget (rv := ρ i) (rs := rs i) (D := D i) (hρ i) (hD i)
      (abs_nonneg _) (mul_nonneg (abs_nonneg _) (hn (midpoint w i))) hν hγ le_rfl
      (resS i hi) (scalarFactor i hi) (velFactor i hi)
    have large : ρ i^2 ≤ K^2*ρ i^2 := by
      nlinarith [mul_nonneg (show 0 ≤ K^2-1 by nlinarith [sq_nonneg (K-1)]) (sq_nonneg (ρ i))]
    have coef : 0 ≤ 2/ν+2/γ := by positivity
    have rhs' : (2/ν+2/γ)*(ρ i^2+K^2*D i^2) ≤ P*(ρ i^2+D i^2) := by
      dsimp [P]; nlinarith [mul_le_mul_of_nonneg_left large coef]
    have last := mul_le_mul_of_nonneg_left (rhs.trans rhs') (hk i)
    dsimp only [E,nodalEnergy,diss,midpoint,midpointS] at last ⊢
    rw [mul_right_comm |β i| (D i) (h1 (stage (1/2) (w (i+2)) (w (i+1))))] at bound
    linarith only [bound.trans last]
  have weights j (hj : j ≤ N) :
      ∑ i ∈ Finset.range j, 4*(P*k i)*(1+C^2*W i^2)*Cr ≤ 4*P*Cr*κA := by
    calc
      _ = (4*P*Cr)*(∑ i ∈ Finset.range j,k i*(1+C^2*W i^2)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
      _ ≤ _ := mul_le_mul_of_nonneg_left (aBudget _ hj) (by positivity)
  apply temporal_induction N E diss D (fun i => C*W i*d i) (fun i => H*d i^2) d W
    (fun _ => H) (fun i => P*k i) (fun i => P*(k i*ρ i^2)) τ C Cr M (4*P*Cr*κA) κR
    hM cr (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
    (fun i => by dsimp only [diss]; have := hk i; positivity) hD hd
    (fun i => mul_nonneg cp (hk i)) (fun i => by have := hk i; positivity)
  · intro i hi
    exact extrapolated_error (z₁ := s (i+1)-S (i+1)) (z₂ := s i-S i) (ratio i hi).1
      (ratio i hi).2 |>.trans_eq (by dsimp only [Cr,E,nodalEnergy]; ring)
  · intro i hi; exact le_rfl
  · intro i hi; exact le_rfl
  · intro i hi; exact le_rfl
  · intro i hi; exact coupling
  · exact tested
  · exact weights
  · intro j hj; rw [← Finset.mul_sum]; exact rBudget j hj
  · exact room

set_option maxHeartbeats 900000 in
/-- Select all constants in the order used in the paper. Uniform
bounds for the exact stages, the integrated residual and the graded
weight precede the choice of c and M. χ=1 and χ=1+ε use the same proof. -/
theorem graded_cn_convergence (ν γ R C Cq K Wa R₀ Rρ : ℝ)
    (hν : 0 < ν) (hγ : 0 < γ) (hR : 0 ≤ R) (hC : 0 ≤ C) (hq : 0 ≤ Cq)
    (hK : 1 ≤ K) (hR₀ : 0 ≤ R₀) (hRρ : 0 ≤ Rρ) :
    ∃ c > 0, ∃ M ≥ 0, ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (N : ℕ) (τ h χ : ℝ) (w U : ℕ → V) (s S k r β : ℕ → ℝ)
      (A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
      (h1 : V → ℝ) (rv : ℕ → V →ₗ[ℝ] ℝ) (rs ρ W : ℕ → ℝ),
      0 < h → τ^2 ≤ c*h^χ → RegularSteps N w U s S k r β ν γ A b rv rs →
      (∀ v, 0 ≤ h1 v) → (∀ v, A v v=(h1 v)^2) →
      (∀ i, 0 ≤ k i) → (∀ i, 0 ≤ W i) → (∀ i, 0 ≤ ρ i) →
      (∀ i < N, 0 ≤ r i ∧ r i ≤ R) →
      (∀ i < N, ∀ v, |rv i v| ≤ ρ i*h1 v) → (∀ i < N, |rs i| ≤ ρ i) →
      (∀ i < N, |β i*midpointS s i| ≤ K) → (∀ i < N, |β i| *h1 (midpoint w i) ≤ K) →
      (∀ i < N, ∀ d v, let X := predictor (r i) w i
        |b d X v+b X d v| ≤ C*W i*‖d‖*h1 v) →
      (∀ d v, |b d d v| ≤ (Cq*h^(-χ)*‖d‖^2)*h1 v) →
      (∀ j ≤ N, ∑ i ∈ Finset.range j,k i*(1+C^2*W i^2) ≤ Wa) →
      max (nodalEnergy w U s S 0) (nodalEnergy w U s S 1) ≤ R₀*τ^4 →
      (∀ j ≤ N, ∑ i ∈ Finset.range j,k i*ρ i^2 ≤ Rρ*τ^4) →
      (∀ i ≤ N, max (nodalEnergy w U s S i) (nodalEnergy w U s S (i+1)) ≤ M*τ^4) ∧
      (∑ i ∈ Finset.range N,k i*(ν*(h1 (midpoint (fun j => w j-U j) i))^2+
        γ*(midpointS (fun j => s j-S j) i)^2)) ≤ M*τ^4 := by
  let P := (2/ν+2/γ)*K^2
  let Cr := 2*(1+R/2)^2
  let Aexp := 4*P*Cr*Wa
  let Rtot := R₀+P*Rρ
  let M₀ := Real.exp Aexp*Rtot
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hCr : 0 ≤ Cr := by dsimp [Cr]; positivity
  have hRt : 0 ≤ Rtot := by dsimp [Rtot]; positivity
  have hM : 0 ≤ M₀ := mul_nonneg (Real.exp_pos _).le hRt
  obtain ⟨c,hc,small⟩ := coupling_radius Cq Cr M₀ hq hCr hM
  let M := max M₀ (Rtot+Aexp*M₀)
  have m₀ : M₀ ≤ M := le_max_left _ _
  refine ⟨c,hc,M,hM.trans m₀,?_⟩
  intro V normV innerV N τ h χ w U s S k r β A b h1 rv rs ρ W hh coupled data hn ha hk hw hp hr
    resV resS sf vf lin quad weight start budget
  have rbound j (hj : j ≤ N) :
      max (nodalEnergy w U s S 0) (nodalEnergy w U s S 1)+P*(∑ i ∈ Finset.range j,k i*ρ i^2)
        ≤ Rtot*τ^4 := by
    dsimp [Rtot]; linarith [mul_le_mul_of_nonneg_left (budget j hj) hP]
  have ans := regular_convergence N w U s S k r β A b h1 rv rs ρ W ν γ R C
    (Cq*h^(-χ)) K τ M₀ Wa Rtot hν hγ hR hC (mul_nonneg hq (Real.rpow_nonneg hh.le _)) hK hM
    data hn ha hk hw hp hr resV resS sf vf lin quad weight rbound le_rfl (small h χ τ hh coupled)
  exact ⟨fun i hi => (ans.1 i hi).trans (mul_le_mul_of_nonneg_right m₀ (by positivity)),
    ans.2.trans (mul_le_mul_of_nonneg_right (le_max_right M₀ _) (by positivity))⟩

omit [InnerProductSpace ℝ V] in
/-- Finish the transfer from semidiscrete temporal error to continuous
velocity and scalar errors at the same observation time. -/
theorem total_nodal_errors (u w : ℝ → V) (U : V) (S γ t h C T M τ : ℝ)
    (h1 : V → ℝ) (hh : 0 ≤ h) (hC : 0 ≤ C) (hM : 0 ≤ M) (ht : t ∈ Set.Ioc 0 T)
    (hn : ∀ v, 0 ≤ h1 v) (spatial : HillSuliSpatialError u w h1 h C T)
    (joint : ‖w t-U‖^2+(Real.exp (-γ*t)-S)^2 ≤ M*τ^4) :
    ‖u t-U‖ ≤ Real.sqrt M*τ^2+C*h^2*(min 1 t)^(-(1/2:ℝ)) ∧
      |Real.exp (-γ*t)-S| ≤ Real.sqrt M*τ^2 := by
  have e := nodal_error (e := w t-U) (z := Real.exp (-γ*t)-S) (Real.sqrt_nonneg M)
    (τ := τ) (by simpa only [Real.sq_sqrt hM] using joint)
  exact ⟨total_velocity_error spatial ht hh hC hn e.1,e.2⟩

end CNSAV
