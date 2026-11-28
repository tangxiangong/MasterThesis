import CNSAV.Evolution
import Mathlib.Tactic.FieldSimp

namespace CNSAV
open scoped RealInnerProductSpace BigOperators
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Stiffness-polarization identity with endpoint and midpoint tests.
The stiffness energy is ⟪A v,v⟫, with A self-adjoint on V_h. -/
theorem stiffness_polarization (A : V →ₗ[ℝ] V) (u v : V) (θ : ℝ)
    (symm : ∀ x y, ⟪A x,y⟫ = ⟪x,A y⟫) :
    2*⟪u-v,A (θ • u+(1-θ) • v)⟫ =
      ⟪A u,u⟫-⟪A v,v⟫+(2*θ-1)*⟪A (u-v),u-v⟫ := by
  simp only [map_add,map_sub,map_smul, inner_add_right,inner_sub_right,inner_sub_left,
    real_inner_smul_right,symm]
  have cross : ⟪v,A u⟫ = ⟪u,A v⟫ := (real_inner_comm _ _).trans (symm u v)
  rw [cross]
  ring

/-- Testing the velocity equation by A Q and applying Young. g bounds
the complete explicit load βΣG, including the scalar coefficient. -/
theorem stokes_test {u old Q G : V} (A : V →ₗ[ℝ] V) {θ k ν : ℝ}
    (hk : 0 ≤ k) (hν : 0 < ν) (hθ : 0 ≤ 2*θ-1)
    (hA : ∀ v, 0 ≤ ⟪A v,v⟫) (symm : ∀ v w, ⟪A v,w⟫ = ⟪v,A w⟫)
    (stage : Q=θ • u+(1-θ) • old)
    (momentum : u-old+k • (ν • A Q+G) = 0) :
    ⟪A u,u⟫-⟪A old,old⟫+ν*k*‖A Q‖^2 ≤ (k/ν)*‖G‖^2 := by
  have pol := stiffness_polarization A u old θ symm
  rw [← stage] at pol
  have hv := congrArg (fun v : V => ⟪v,A Q⟫) momentum
  simp only [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,inner_zero_left] at hv
  have cs := (abs_le.mp (abs_real_inner_le_norm G (A Q))).1
  have young : 2*‖G‖*‖A Q‖ ≤ ν*‖A Q‖^2+‖G‖^2/ν := by
    rw [← sub_le_iff_le_add',le_div_iff₀ hν]
    nlinarith [sq_nonneg (‖G‖-ν*‖A Q‖)]
  have h := mul_le_mul_of_nonneg_left young hk
  have c := mul_le_mul_of_nonneg_left cs (by positivity : 0 ≤ 2*k)
  have d := mul_nonneg hθ (hA (u-old))
  simp only [div_eq_mul_inv] at h ⊢
  linarith

/-- Nodal inverse estimates are applied to the temporal error after its
L² estimate is known. Multiplication by t^(1/4) is represented by w. -/
theorem strong_nodes {U₁ Umax w e C I M W₁ Wmax τ : ℝ}
    (he : e ≤ C*τ^2) (hi : 0 ≤ I) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (M0 : 0 ≤ M) (coupling : I*(C*τ^2) ≤ M)
    (h1 : U₁ ≤ W₁+I*e) (hinf : w*Umax ≤ Wmax+w*(I*e)) :
    U₁ ≤ W₁+M ∧ w*Umax ≤ Wmax+M := by
  have small := (mul_le_mul_of_nonneg_left he hi).trans coupling
  constructor
  · linarith
  · nlinarith [mul_le_mul_of_nonneg_left small hw,mul_le_mul_of_nonneg_right hw1 M0]

/-- Nodal time-derivative bounds obtained directly from the two update
equations. The load G is unscaled and c bounds the numerical SAV factor. -/
theorem derivative_bounds {du AQ G Q : V} {ds ν γ β S c q₀ : ℝ}
    (hν : 0 ≤ ν)
    (hv : du = -(ν • AQ)-(β*S) • G) (hs : ds = -γ*S+β*⟪G,Q⟫)
    (factor : |β*S| ≤ c) (stage : ‖Q‖ ≤ q₀) :
    ‖du‖^2 ≤ 2*ν^2*‖AQ‖^2+2*c^2*‖G‖^2 ∧
    ds^2 ≤ 2*γ^2*S^2+2*β^2*q₀^2*‖G‖^2 := by
  constructor
  · rw [hv]
    have h := norm_sub_le (-(ν • AQ)) ((β*S) • G)
    rw [norm_neg,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hν] at h
    have hv' := h.trans (add_le_add_left (mul_le_mul_of_nonneg_right factor (norm_nonneg G)) _)
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hv' 2,sq_nonneg (ν*‖AQ‖-c*‖G‖)]
  · have dotbound := (abs_real_inner_le_norm G Q).trans
        (mul_le_mul_of_nonneg_left stage (norm_nonneg _))
    have hdot := pow_le_pow_left₀ (abs_nonneg _) dotbound 2
    rw [sq_abs] at hdot
    rw [hs]
    nlinarith [sq_nonneg (γ*S+β*⟪G,Q⟫),mul_le_mul_of_nonneg_left hdot (sq_nonneg β)]

/-- Sum the two nodal startup loads and the remaining midpoint loads.
Here w_i represents σ(t_{i-2})^(-1/4). -/
theorem load_budget (N : ℕ) (k w G : ℕ → ℝ) (δ G₁ G₂ C I L T : ℝ)
    (hδ : 0 ≤ δ) (hC : 0 ≤ C) (hk : ∀ i, 0 ≤ k i) (hG : ∀ i, 0 ≤ G i)
    (start₁ : G₁^2 ≤ C*I) (start₂ : G₂^2 ≤ C*I) (coupling : δ*I ≤ L)
    (load : ∀ i ∈ Finset.range N, G i ≤ C*(1+w i))
    (weighted : ∑ i ∈ Finset.range N, k i*(1+(w i)^2) ≤ T) :
    δ*(G₁^2+G₂^2)+∑ i ∈ Finset.range N,k i*(G i)^2 ≤ 2*C*L+2*C^2*T := by
  have hl := Finset.sum_le_sum (s := Finset.range N) (g := fun i => 2*C^2*(k i*(1+(w i)^2)))
    (fun i hi => by
      have hh := pow_le_pow_left₀ (hG i) (load i hi) 2
      have h' : (G i)^2 ≤ 2*C^2*(1+(w i)^2) := by
        nlinarith [mul_nonneg (sq_nonneg C) (sq_nonneg (1-w i))]
      exact (mul_le_mul_of_nonneg_left h' (hk i)).trans_eq (by ring))
  rw [← Finset.mul_sum] at hl
  nlinarith [mul_le_mul_of_nonneg_left start₁ hδ,mul_le_mul_of_nonneg_left start₂ hδ,
    mul_le_mul_of_nonneg_left coupling hC,
    mul_le_mul_of_nonneg_left weighted (by positivity : 0 ≤ 2*C^2)]

/-- Pure error convection in the strong load estimate. The two inverse
estimates produce (τ²/h)² even though ‖A d‖ need not be bounded. -/
theorem quadratic_strong {d₀ d₁ Ad q I C G : ℝ}
    (h₀ : 0 ≤ d₀) (h₁ : 0 ≤ d₁) (hA : 0 ≤ Ad) (hq : 0 ≤ q)
    (hI : 0 ≤ I) (hC : 0 ≤ C) (l2 : d₀ ≤ q)
    (h1 : d₁ ≤ q*I) (stokes : Ad ≤ q*I^2)
    (conv : G ≤ C*Real.sqrt d₀*d₁*Real.sqrt Ad) :
    G ≤ C*(q*I)^2 := by
  have prod := mul_le_mul l2 stokes hA hq
  have rt : Real.sqrt (d₀*Ad) ≤ q*I := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hq hI)).mp
    rw [Real.sq_sqrt (mul_nonneg h₀ hA)]
    linarith
  rw [Real.sqrt_mul h₀] at rt
  have z := mul_le_mul rt h1 h₁ (mul_nonneg hq hI)
  nlinarith [mul_le_mul_of_nonneg_left z hC]

/-- Expand the actual extrapolated numerical load with Y=X-d. Singular
weight W=σ(t_old)^(-1/4) is needed only on terms involving X. For the
pure error use q=O(τ²), I=O(h⁻¹) and the already proved bound on qI. -/
theorem extrapolated_strong_load (B : V →L[ℝ] V →L[ℝ] V) (A : V →L[ℝ] V) (h1 : V → ℝ)
    (X d : V) {K C q I W : ℝ} (hK : 1 ≤ K) (hC : 0 ≤ C) (hq : 0 ≤ q)
    (hI : 0 ≤ I) (hW : 0 ≤ W) (hn : ∀ v, 0 ≤ h1 v)
    (X0 : ‖X‖ ≤ K) (X1 : h1 X ≤ K) (XA : ‖A X‖ ≤ K*W^2)
    (d0 : ‖d‖ ≤ q) (d1 : h1 d ≤ q*I) (dA : ‖A d‖ ≤ q*I^2)
    (size : q ≤ K) (coupling : q*I ≤ K)
    (diagonal : ∀ v, ‖B v v‖ ≤ C*Real.sqrt ‖v‖*h1 v*Real.sqrt ‖A v‖)
    (mixed : ∀ a b, ‖B a b‖+‖B b a‖ ≤
      C*(Real.sqrt (‖a‖*h1 a)*Real.sqrt (h1 b)+h1 a*Real.sqrt ‖b‖)*Real.sqrt ‖A b‖) :
    ‖B (X-d) (X-d)‖ ≤ 4*C*K^3*(1+W) := by
  have k0 := zero_le_one.trans hK
  have kk : K ≤ K^2 := by nlinarith [mul_nonneg k0 (sub_nonneg.mpr hK)]
  have root {a : ℝ} (hp : 0 ≤ a) (aK : a ≤ K) : Real.sqrt a ≤ K := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) k0).mp
    rw [Real.sq_sqrt hp]; exact aK.trans kk
  have ax : Real.sqrt ‖A X‖ ≤ K*W := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg k0 hW)).mp
    rw [Real.sq_sqrt (norm_nonneg _),mul_pow]
    exact XA.trans (mul_le_mul_of_nonneg_right kk (sq_nonneg W))
  have rd : Real.sqrt (‖d‖*h1 d) ≤ K := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) k0).mp
    rw [Real.sq_sqrt (mul_nonneg (norm_nonneg _) (hn _)),sq]
    exact mul_le_mul (d0.trans size) (d1.trans coupling) (hn _) k0
  have pure := quadratic_strong (norm_nonneg d) (hn d) (norm_nonneg (A d)) hq hI hC
    d0 d1 dA (diagonal d)
  have dsum : ‖B d d‖ ≤ C*K^2 := pure.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg hq hI) coupling 2) hC)
  have cross₁ := mul_le_mul rd (root (hn X) X1) (Real.sqrt_nonneg _) k0
  have cross₂ := mul_le_mul (d1.trans coupling) (root (norm_nonneg X) X0) (Real.sqrt_nonneg _) k0
  have crossP : Real.sqrt (‖d‖*h1 d)*Real.sqrt (h1 X)+h1 d*Real.sqrt ‖X‖ ≤ 2*K^2 := by
    linarith
  have xP := mul_le_mul (root (norm_nonneg X) X0) X1 (hn _) k0
  have xbound : ‖B X X‖ ≤ C*K^3*W := by
    have p := mul_le_mul xP ax (Real.sqrt_nonneg _) (mul_nonneg k0 k0)
    nlinarith [diagonal X,mul_le_mul_of_nonneg_left p hC]
  have cross : ‖B d X‖+‖B X d‖ ≤ 2*C*K^3*W := by
    have p := mul_le_mul crossP ax (Real.sqrt_nonneg _) (by positivity)
    nlinarith [mixed d X,mul_le_mul_of_nonneg_left p hC]
  have id : B (X-d) (X-d)=B X X-(B d X+B X d)+B d d := by
    simp only [map_sub,ContinuousLinearMap.sub_apply]; abel
  rw [id]
  have tri := norm_add_le (B X X-(B d X+B X d)) (B d d)
  nlinarith [norm_sub_le (B X X) (B d X+B X d),norm_add_le (B d X) (B X d),
    mul_nonneg (mul_nonneg hC (sq_nonneg K)) (sub_nonneg.mpr hK),
    mul_nonneg hC (pow_nonneg k0 3),mul_nonneg (mul_nonneg hC (pow_nonneg k0 3)) hW]

/-- The startup load is allowed to be O(h⁻¹) in squared L² norm:
δ/h is uniformly bounded under the error theorem's coupling. -/
theorem startup_load_factor {δ τ I C K : ℝ} (hI : 0 ≤ I)
    (start : δ ≤ C*τ^4) (coupled : τ^2*I ≤ K) (hC : 0 ≤ C) :
    δ*I ≤ C*τ^2*K := by
  nlinarith [mul_le_mul_of_nonneg_right start hI,
    mul_le_mul_of_nonneg_left coupled (mul_nonneg hC (sq_nonneg τ))]

end CNSAV
