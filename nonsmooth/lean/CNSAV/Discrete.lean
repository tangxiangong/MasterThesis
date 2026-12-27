import CNSAV.Strong
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Discrete estimates for graded CN–SAV, including common loads in the error equations.
The real inner-product space models the discrete divergence-free velocity space. -/
namespace CNSAV
open scoped RealInnerProductSpace BigOperators

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

noncomputable def stage (θ : ℝ) (u v : V) := θ • u + (1 - θ) • v

theorem polarization (θ : ℝ) (u v : V) :
    2 * ⟪u-v, stage θ u v⟫ =
    ‖u‖^2 - ‖v‖^2 + (2*θ-1)*‖u-v‖^2 := by
  simp only [stage, inner_add_right, real_inner_smul_right, inner_sub_left,
    real_inner_self_eq_norm_sq, norm_sub_sq_real, real_inner_comm v u]
  ring

/-- Weak velocity equation for every test v, and the coupled scalar equation,
both multiplied by k. A is the viscosity stiffness form and g the *same*
assembled convection functional in each equation. -/
structure Step (θ k ν γ β : ℝ) (A : V → V → ℝ) (g : V → ℝ)
    (u old : V) (s prev : ℝ) : Prop where
  momentum : ∀ v, ⟪u-old,v⟫ + k*ν*A (stage θ u old) v +
    k*β*(θ*s+(1-θ)*prev)*g v = 0
  scalar : s-prev+k*γ*(θ*s+(1-θ)*prev) = k*β*g (stage θ u old)

theorem energy {θ k ν γ β : ℝ} {A : V → V → ℝ} {g : V → ℝ}
    {u old : V} {s prev : ℝ} (h : Step θ k ν γ β A g u old s prev) :
    let Q := stage θ u old
    let S := θ*s+(1-θ)*prev
    ‖u‖^2+s^2-(‖old‖^2+prev^2)+(2*θ-1)*(‖u-old‖^2+(s-prev)^2)
      +2*k*ν*A Q Q+2*k*γ*S^2 = 0 := by
  dsimp only
  linear_combination 2 * h.momentum (stage θ u old) +
    2 * (θ*s+(1-θ)*prev) * h.scalar - polarization θ u old

theorem nonincrease {θ k ν γ β : ℝ} {A : V → V → ℝ} {g : V → ℝ}
    {u old : V} {s prev : ℝ} (h : Step θ k ν γ β A g u old s prev)
    (hθ : 0 ≤ 2*θ-1) (hk : 0 ≤ k) (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (hA : ∀ v, 0 ≤ A v v) : ‖u‖^2+s^2 ≤ ‖old‖^2+prev^2 := by
  have hQ := hA (stage θ u old)
  have he := energy h
  dsimp only at he
  linarith [mul_nonneg hθ (add_nonneg (sq_nonneg ‖u-old‖) (sq_nonneg (s-prev))),
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hk) hν) hQ,
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hk) hγ)
      (sq_nonneg (θ*s+(1-θ)*prev))]

/-- Paper index n+1: n=0,1 are the two backward Euler starts. -/
noncomputable def theta (n : ℕ) : ℝ := if n < 2 then 1 else 1/2

noncomputable def history (t : ℕ → ℝ) (U : ℕ → V) (n : ℕ) : V :=
  if n < 2 then U n else
    let r := (t (n+1)-t n)/(t n-t (n-1))
    (1+r/2) • U n - (r/2) • U (n-1)

noncomputable def beta (γ : ℝ) (t : ℕ → ℝ) (n : ℕ) :=
  Real.exp (γ * (if n < 2 then t (n+1) else (t (n+1)+t n)/2))

/-- Galerkin trajectory in V_h. u₀ is the already projected P_h u⁰.
b is the trilinear convection form on that space. -/
structure Trajectory (N : ℕ) (t : ℕ → ℝ) (ν γ : ℝ) (u₀ : V)
    (A : V → V → ℝ) (b : V → V → V → ℝ) (U : ℕ → V) (S : ℕ → ℝ) : Prop where
  initialU : U 0 = u₀
  initialS : S 0 = 1
  increasing : ∀ n < N, t n < t (n+1)
  weak_step : ∀ n < N, Step (theta n) (t (n+1)-t n) ν γ (beta γ t n) A
    (b (history t U n) (history t U n)) (U (n+1)) (U n) (S (n+1)) (S n)

theorem trajectory_stability {N : ℕ} {t : ℕ → ℝ} {ν γ : ℝ} {u₀ : V}
    {A : V → V → ℝ} {b : V → V → V → ℝ} {U : ℕ → V} {S : ℕ → ℝ}
    (sol : Trajectory N t ν γ u₀ A b U S) (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (positive : ∀ v, 0 ≤ A v v) : ∀ n ≤ N, ‖U n‖^2+(S n)^2 ≤ ‖u₀‖^2+1 := by
  intro n
  induction n with
  | zero => simp [sol.initialU,sol.initialS]
  | succ n ih =>
    intro hn
    have hi : n < N := by omega
    have hθ : 0 ≤ 2*theta n-1 := by unfold theta; split <;> norm_num
    exact (nonincrease (sol.weak_step n hi) hθ (sub_nonneg.mpr (sol.increasing n hi).le)
      hν hγ positive).trans (ih hi.le)

/-- c=θk, ga=g(a), gd=g(d). Testing the second Stokes solve by d
gives gd=‖d‖²+θνk A(d,d) ≥ 0. -/
theorem schur {c γ b ga gd prev : ℝ} (hc : 0 ≤ c) (hγ : 0 ≤ γ) (hd : 0 ≤ gd) :
    let D := 1+c*γ+(c*b)^2*gd
    let S := (prev+c*b*ga)/D
    0 < D ∧ S-prev+c*γ*S = c*b*(ga-c*b*S*gd) := by
  dsimp only
  have h : 0 < 1+c*γ+(c*b)^2*gd := by positivity
  refine ⟨h, ?_⟩
  field_simp [ne_of_gt h]
  ring

/-- Given the inverse Stokes responses L a = old and L d = G, the
Schur reconstruction solves both stage equations. -/
theorem elimination (L : V →ₗ[ℝ] V) (g : V →ₗ[ℝ] ℝ)
    {a d old G : V} {c γ β prev : ℝ} (ha : L a = old) (hd : L d = G)
    (hc : 0 ≤ c) (hγ : 0 ≤ γ) (hgd : 0 ≤ g d) :
    let S := (prev+c*β*g a)/(1+c*γ+(c*β)^2*g d)
    let Q := a-(c*β*S) • d
    L Q + (c*β*S) • G = old ∧ S-prev+c*γ*S = c*β*g Q := by
  dsimp only
  constructor
  · simp [ha,hd]
  · simpa only [map_sub, map_smul, smul_eq_mul] using
      (schur (b := β) (ga := g a) (prev := prev) hc hγ hgd).2

/-- Unconditional solvability on V_h. The pressure has already been
eliminated by restricting tests to the discrete divergence-free space. -/
theorem unique_stage [FiniteDimensional ℝ V] (A : V →ₗ[ℝ] V)
    (G old : V) (c ν γ β prev : ℝ) (hc : 0 ≤ c) (hν : 0 ≤ ν)
    (hγ : 0 ≤ γ) (hA : ∀ v, 0 ≤ ⟪A v,v⟫) :
    let L := LinearMap.id (R := ℝ) (M := V) + (c*ν) • A
    ∃! p : V × ℝ, L p.1 + (c*β*p.2) • G = old ∧
      p.2-prev+c*γ*p.2 = c*β*⟪G,p.1⟫ := by
  let L : V →ₗ[ℝ] V := LinearMap.id + (c*ν) • A
  change ∃! p : V × ℝ, L p.1 + _ = old ∧ _
  have coercive (v : V) : ‖v‖^2 ≤ ⟪L v,v⟫ := by
    change _ ≤ ⟪v+(c*ν) • A v,v⟫
    rw [inner_add_left,real_inner_self_eq_norm_sq,real_inner_smul_left]
    linarith [mul_nonneg (mul_nonneg hc hν) (hA v)]
  have inj : Function.Injective L := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr
    (fun v hv => by
      have hh := coercive v
      rw [hv,inner_zero_left] at hh
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg v])))
  have surj := LinearMap.injective_iff_surjective.mp inj
  obtain ⟨a,ha⟩ := surj old
  obtain ⟨d,hd⟩ := surj G
  have gd : 0 ≤ ⟪G,d⟫ := by simpa [hd] using le_trans (sq_nonneg ‖d‖) (coercive d)
  let D := 1+c*γ+(c*β)^2*⟪G,d⟫
  have pos : 0 < D := by dsimp [D]; positivity
  let S := (prev+c*β*⟪G,a⟫)/D
  refine ⟨(a-(c*β*S) • d,S), ?_, ?_⟩
  · constructor
    · simp [ha,hd]
    · simpa only [inner_sub_right,real_inner_smul_right] using
        (schur (b := β) (ga := ⟪G,a⟫) (prev := prev) hc hγ gd).2
  · rintro ⟨v,z⟩ ⟨hv,hz⟩
    change L v+(c*β*z) • G = old at hv
    have vform : v = a-(c*β*z) • d := by
      apply inj
      simpa [ha,hd] using eq_sub_of_add_eq hv
    change z-prev+c*γ*z = c*β*⟪G,v⟫ at hz
    rw [vform,inner_sub_right,real_inner_smul_right] at hz
    have zform : z = S := by
      apply (eq_div_iff pos.ne').mpr
      dsimp [D]
      linarith only [hz]
    simp [vform,zform]

/-- Cancellation in the tested error equations (eq-joint-identity).
rv, de, dq, ge are pairings of Rv, D, D, and B(Y,Y) respectively. -/
theorem joint_error {v z k β ζ zs rv rs de dq ge : ℝ}
    (hv : v = 2*k*(rv-β*ζ*de-β*zs*ge))
    (hz : z = 2*k*zs*(rs+β*dq+β*ge)) :
    v+z = 2*k*(rv+rs*zs-β*ζ*de+β*zs*dq) := by rw [hv,hz]; ring

/-- Subtract the two weak systems *before* applying any inequalities.
x and y are the convection functionals built from the exact and numerical
histories. Testing by arbitrary v retains the exact stage scalar ζ in
front of (x-y), as required by the nonlinear induction. -/
theorem subtract_weak {w w₀ u u₀ Q q : V} {s s₀ S S₀ ζ Sstage k ν γ β rs : ℝ}
    (A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (x y rv : V →ₗ[ℝ] ℝ)
    (diff : ∀ v, ⟪w-w₀,v⟫+k*ν*A q v+k*β*ζ*x v -
      (⟪u-u₀,v⟫+k*ν*A Q v+k*β*Sstage*y v) = k*rv v)
    (es : s-s₀+k*γ*ζ = k*(rs+β*x q))
    (ns : S-S₀+k*γ*Sstage = k*β*y Q) :
    (∀ v, ⟪(w-u)-(w₀-u₀),v⟫+k*ν*A (q-Q) v =
      k*(rv v-β*ζ*((x-y) v)-β*(ζ-Sstage)*y v)) ∧
    (s-S)-(s₀-S₀)+k*γ*(ζ-Sstage) = k*(rs+β*((x-y) q)+β*y (q-Q)) := by
  constructor
  · intro v
    have h := diff v
    simp only [inner_sub_left] at h ⊢
    simp only [map_sub,LinearMap.sub_apply]
    linarith only [h]
  · simp only [map_sub,LinearMap.sub_apply]
    linarith

/-- Eq. (joint-identity) before applying Young's inequality. Here de, dq
are D paired with the error stage and the exact stage. The scalar equation
and the momentum equation share the numerical convection pairing ge. -/
theorem error_energy {e old : V} {z prev θ k ν γ β ζ rv rs de dq ge grad : ℝ}
    (hv : ⟪e-old,stage θ e old⟫ + k*ν*grad =
      k*(rv-β*ζ*de-β*(θ*z+(1-θ)*prev)*ge))
    (hs : z-prev+k*γ*(θ*z+(1-θ)*prev) = k*(rs+β*dq+β*ge)) :
    let Z := θ*z+(1-θ)*prev
    ‖e‖^2+z^2-(‖old‖^2+prev^2)+(2*θ-1)*(‖e-old‖^2+(z-prev)^2)
      +2*k*ν*grad+2*k*γ*Z^2 = 2*k*(rv+rs*Z-β*ζ*de+β*Z*dq) := by
  dsimp only
  linear_combination 2*hv + 2*(θ*z+(1-θ)*prev)*hs - polarization θ e old

/-- Bound the quadratic convection coefficient on the induction ball.
hInv represents h^(-χ), where χ=1 or 1+ε depending on the element pair. -/
theorem quadratic_load {d B C hInv : ℝ} (hd : 0 ≤ d)
    (hB : B ≤ C*hInv*d^2) (small : C*hInv*d ≤ 1) : B ≤ d := by
  nlinarith [mul_nonneg (sub_nonneg.mpr small) hd]

/-- Young absorption in the joint identity. Fv and Fs bound respectively
the velocity and scalar residual plus the two pairings involving D. -/
theorem joint_inequality {E prev J k ν γ V Z Fv Fs work : ℝ}
    (hk : 0 ≤ k) (hν : 0 < ν) (hγ : 0 < γ)
    (identity : E-prev+J+2*ν*k*V^2+2*γ*k*Z^2=2*k*work)
    (pairings : work ≤ Fv*V+Fs*Z) :
    E-prev+J+ν*k*V^2+γ*k*Z^2 ≤ k*(Fv^2/ν+Fs^2/γ) := by
  have young (a b c : ℝ) (hc : 0 < c) : 2*a*b ≤ c*b^2+a^2/c := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hc]
    nlinarith [sq_nonneg (a-c*b)]
  have hv := mul_le_mul_of_nonneg_left (young Fv V ν hν) hk
  have hs := mul_le_mul_of_nonneg_left (young Fs Z γ hγ) hk
  linarith [mul_le_mul_of_nonneg_left pairings (by positivity : 0 ≤ 2*k)]

/-- Derive the local joint inequality from the weak error equations for
all velocity tests. h1 is the energy norm, rvN and DN are dual norms.
The right side has no coefficient depending on the numerical velocity. -/
theorem tested_error_bound (h1 : V → ℝ) (stiff : V → V → ℝ)
    (rv D g : V → ℝ) (e old q : V) (z prev rs θ k ν γ β ζ rvN DN : ℝ)
    (hk : 0 ≤ k) (hν : 0 < ν) (hγ : 0 < γ)
    (hA : ∀ v, stiff v v=(h1 v)^2)
    (hR : ∀ v, |rv v| ≤ rvN*h1 v) (hD : ∀ v, |D v| ≤ DN*h1 v)
    (momentum : ∀ v, ⟪e-old,v⟫+k*ν*stiff (stage θ e old) v =
      k*(rv v-β*ζ*D v-β*(θ*z+(1-θ)*prev)*g v))
    (scalar : z-prev+k*γ*(θ*z+(1-θ)*prev) =
      k*(rs+β*D q+β*g (stage θ e old))) :
    let Q := stage θ e old
    let Z := θ*z+(1-θ)*prev
    ‖e‖^2+z^2-(‖old‖^2+prev^2)+(2*θ-1)*(‖e-old‖^2+(z-prev)^2)
      +ν*k*(h1 Q)^2+γ*k*Z^2 ≤
      k*((rvN+|β*ζ| *DN)^2/ν+(|rs|+|β| *DN*h1 q)^2/γ) := by
  let Q := stage θ e old
  let Z := θ*z+(1-θ)*prev
  have mom := momentum Q
  rw [hA Q] at mom
  have identity := error_energy mom scalar
  have term₁ := mul_le_mul_of_nonneg_left (hD Q) (abs_nonneg (β*ζ))
  have term₂ := mul_le_mul_of_nonneg_left (hD q) (abs_nonneg (β*Z))
  have t₁ := neg_abs_le (β*ζ*D Q)
  have t₂ := le_abs_self (β*Z*D q)
  have t₃ := le_abs_self (rs*Z)
  rw [abs_mul] at t₁ t₂ t₃
  rw [abs_mul β Z] at term₂ t₂
  have bound : rv Q+rs*Z-β*ζ*D Q+β*Z*D q ≤
      (rvN+|β*ζ| *DN)*h1 Q+(|rs|+|β| *DN*h1 q)*|Z| := by
    nlinarith [le_abs_self (rv Q),hR Q]
  have result := joint_inequality (E := ‖e‖^2+z^2) (prev := ‖old‖^2+prev^2)
    (J := (2*θ-1)*(‖e-old‖^2+(z-prev)^2)) (Z := |Z|) hk hν hγ (by
      simp only [sq_abs,Z]; dsimp only at identity; linarith only [identity]) bound
  simpa only [sq_abs] using result

/-- Local error estimate from the two scalar equations and the difference
of the tested momentum equations. A shared interval load cancels before
any norms or inequalities are applied. -/
theorem scheme_error_estimate (A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (h1 : V → ℝ)
    (x y rv : V →ₗ[ℝ] ℝ) (w w₀ u u₀ : V) (s s₀ S S₀ θ k ν γ β rs rvN DN : ℝ)
    (hk : 0 ≤ k) (hν : 0 < ν) (hγ : 0 < γ)
    (hA : ∀ v, A v v=(h1 v)^2)
    (hR : ∀ v, |rv v| ≤ rvN*h1 v) (hD : ∀ v, |(x-y) v| ≤ DN*h1 v)
    (numS : S-S₀+k*γ*(θ*S+(1-θ)*S₀)=k*β*y (stage θ u u₀))
    (diff : ∀ v, ⟪w-w₀,v⟫+k*ν*A (stage θ w w₀) v+k*β*(θ*s+(1-θ)*s₀)*x v -
      (⟪u-u₀,v⟫+k*ν*A (stage θ u u₀) v+k*β*(θ*S+(1-θ)*S₀)*y v) = k*rv v)
    (exactS : s-s₀+k*γ*(θ*s+(1-θ)*s₀)=k*(rs+β*x (stage θ w w₀))) :
    let e := w-u
    let old := w₀-u₀
    let z := s-S
    let prev := s₀-S₀
    let Q := stage θ e old
    let Z := θ*z+(1-θ)*prev
    ‖e‖^2+z^2-(‖old‖^2+prev^2)+(2*θ-1)*(‖e-old‖^2+(z-prev)^2)
      +ν*k*(h1 Q)^2+γ*k*Z^2 ≤
      k*((rvN+|β*(θ*s+(1-θ)*s₀)| *DN)^2/ν+
        (|rs|+|β| *DN*h1 (stage θ w w₀))^2/γ) := by
  have pair := subtract_weak A x y rv diff exactS numS
  have vel : stage θ (w-u) (w₀-u₀) = stage θ w w₀-stage θ u u₀ := by
    simp only [stage,smul_sub]; abel
  have scal : θ*(s-S)+(1-θ)*(s₀-S₀)=(θ*s+(1-θ)*s₀)-(θ*S+(1-θ)*S₀) := by ring
  apply tested_error_bound h1 (fun v z => A v z) rv (x-y) y (w-u) (w₀-u₀) (stage θ w w₀)
    (s-S) (s₀-S₀) rs θ k ν γ β (θ*s+(1-θ)*s₀) rvN DN hk hν hγ hA hR hD
  · intro v; rw [vel,scal]; exact pair.1 v
  · rw [vel,scal]; exact pair.2

/-- The nonlinear difference splits into a weighted linear part and the
quadratic part controlled by the small coupling constant. W=σ⁻¹/⁴. -/
theorem nonlinear_difference_bound {B lin quad d W C H E₁ E₂ Cr : ℝ}
    (hB : 0 ≤ B) (hd : 0 ≤ d)
    (triangle : B ≤ lin+quad) (linear : lin ≤ C*W*d)
    (quadratic : quad ≤ H*d^2) (small : H*d ≤ 1)
    (history : d^2 ≤ Cr*(E₁+E₂)) :
    B^2 ≤ 2*(1+C^2*W^2)*Cr*(E₁+E₂) := by
  have hq := quadratic_load (C := H) (hInv := 1) hd
    (by simpa using quadratic) (by simpa using small)
  have tight : B ≤ (1+C*W)*d := by linarith
  have hs := pow_le_pow_left₀ hB tight 2
  nlinarith [mul_nonneg (sq_nonneg d) (sq_nonneg (1-C*W)),
    mul_nonneg (by positivity : 0 ≤ 2*(1+C^2*W^2)) (sub_nonneg.mpr history)]

/-- The two-history bound yields the running-maximum update in the article. -/
theorem max_step {old older next F a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hF : 0 ≤ F) (h1 : old ≤ F) (h2 : older ≤ F)
    (step : next ≤ old+b+a*(old+older)) :
    max F next ≤ (1+2*a)*F+b := by
  apply max_le
  · nlinarith [mul_nonneg ha hF]
  · nlinarith [mul_nonneg ha (sub_nonneg.mpr h1),mul_nonneg ha (sub_nonneg.mpr h2)]

/-- Summing the tested discrete Stokes estimate bounds the accumulated
stage dissipation by the initial H¹ energy and the square-summable load. -/
theorem dissipation_sum (E D G : ℕ → ℝ) (n : ℕ)
    (step : ∀ i < n, E (i+1)-E i+D i ≤ G i) :
    E n + ∑ i ∈ Finset.range n, D i ≤ E 0 + ∑ i ∈ Finset.range n, G i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith [ih (fun i hi => step i (by omega)),step n (by omega)]

/-- Sum the Stokes and both derivative estimates over the actual
sequence of stages. At startup Q is the endpoint and on CN steps it
is the midpoint; no bound for the nodal Stokes image is substituted. -/
theorem strong_trajectory_budget (N : ℕ) (U G : ℕ → V) (S β θ k ds : ℕ → ℝ)
    (du : ℕ → V) (A : V →ₗ[ℝ] V) (ν γ K T L : ℝ)
    (hν : 0 < ν) (hk : ∀ i, 0 ≤ k i) (hθ : ∀ i, 0 ≤ 2*θ i-1)
    (symm : ∀ v w, ⟪A v,w⟫=⟪v,A w⟫) (pos : ∀ v, 0 ≤ ⟪A v,v⟫)
    (time : ∑ i ∈ Finset.range N,k i ≤ T)
    (load : ∑ i ∈ Finset.range N,k i*‖G i‖^2 ≤ L)
    (coeff : ∀ i < N, |β i*S i| ≤ K ∧ |β i| ≤ K ∧ |S i| ≤ K)
    (qbd : ∀ i < N, ‖stage (θ i) (U (i+1)) (U i)‖ ≤ K)
    (rate : ∀ i < N, U (i+1)-U i=k i • du i)
    (momentum : ∀ i < N, du i= -(ν • A (stage (θ i) (U (i+1)) (U i)))-(β i*S i) • G i)
    (scalar : ∀ i < N, ds i= -γ*S i+β i*⟪G i,stage (θ i) (U (i+1)) (U i)⟫) :
    let Q := fun i => stage (θ i) (U (i+1)) (U i)
    let M := (⟪A (U 0),U 0⟫+(K^2/ν)*L)/ν
    (∑ i ∈ Finset.range N,k i*‖A (Q i)‖^2) ≤ M ∧
    (∑ i ∈ Finset.range N,k i*‖du i‖^2) ≤ 2*ν^2*M+2*K^2*L ∧
    (∑ i ∈ Finset.range N,k i*(ds i)^2) ≤ 2*γ^2*K^2*T+2*K^4*L := by
  let Q := fun i => stage (θ i) (U (i+1)) (U i)
  let M := (⟪A (U 0),U 0⟫+(K^2/ν)*L)/ν
  have step (i) (hi : i < N) : ⟪A (U (i+1)),U (i+1)⟫-⟪A (U i),U i⟫+ν*(k i*‖A (Q i)‖^2)
      ≤ (K^2/ν)*(k i*‖G i‖^2) := by
    have eq : U (i+1)-U i+k i • (ν • A (Q i)+(β i*S i) • G i)=0 := by
      rw [rate i hi,momentum i hi]; dsimp [Q]; simp only [smul_sub,smul_neg,smul_add]; abel
    have h := stokes_test A (hk i) hν (hθ i) pos symm rfl eq
    rw [norm_smul,Real.norm_eq_abs,mul_pow] at h
    have bd := pow_le_pow_left₀ (abs_nonneg _) (coeff i hi).1 2
    simp only [div_eq_mul_inv] at h ⊢
    dsimp only [Q,stage]
    nlinarith [mul_le_mul_of_nonneg_right bd
      (by have := hk i; positivity : 0 ≤ k i*ν⁻¹*‖G i‖^2)]
  have total := dissipation_sum (fun i => ⟪A (U i),U i⟫)
    (fun i => ν*(k i*‖A (Q i)‖^2)) (fun i => (K^2/ν)*(k i*‖G i‖^2)) N step
  rw [← Finset.mul_sum,← Finset.mul_sum] at total
  have sA : (∑ i ∈ Finset.range N,k i*‖A (Q i)‖^2) ≤ M := by
    apply (le_div_iff₀ hν).mpr
    linarith [pos (U N),mul_le_mul_of_nonneg_left load (by positivity : 0 ≤ K^2/ν)]
  refine ⟨sA,?_⟩
  have rates (i) (hi : i < N) := derivative_bounds hν.le (momentum i hi) (scalar i hi) (coeff i hi).1 (qbd i hi)
  constructor
  · have each (i) (hi : i < N) : k i*‖du i‖^2 ≤ 2*ν^2*(k i*‖A (Q i)‖^2)+2*K^2*(k i*‖G i‖^2) := by
      have h : ‖du i‖^2 ≤ 2*ν^2*‖A (Q i)‖^2+2*K^2*‖G i‖^2 := (rates i hi).1
      linarith [mul_le_mul_of_nonneg_left h (hk i)]
    have sum := Finset.sum_le_sum (s := Finset.range N) (fun i hi => each i (Finset.mem_range.mp hi))
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at sum
    exact sum.trans (add_le_add (mul_le_mul_of_nonneg_left sA (by positivity))
      (mul_le_mul_of_nonneg_left load (by positivity)))
  · have each (i) (hi : i < N) : k i*(ds i)^2 ≤ 2*γ^2*K^2*k i+2*K^4*(k i*‖G i‖^2) := by
      have ss := pow_le_pow_left₀ (abs_nonneg _) (coeff i hi).2.2 2
      have bb := pow_le_pow_left₀ (abs_nonneg _) (coeff i hi).2.1 2
      rw [sq_abs] at ss bb
      have rate' := (rates i hi).2
      have bd : (ds i)^2 ≤ 2*γ^2*K^2+2*K^4*‖G i‖^2 := by
        nlinarith [mul_le_mul_of_nonneg_right ss (sq_nonneg γ),
          mul_le_mul_of_nonneg_right bb (mul_nonneg (sq_nonneg K) (sq_nonneg ‖G i‖))]
      linarith [mul_le_mul_of_nonneg_left bd (hk i)]
    have sum := Finset.sum_le_sum (s := Finset.range N) (fun i hi => each i (Finset.mem_range.mp hi))
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at sum
    exact sum.trans (add_le_add (mul_le_mul_of_nonneg_left time (by positivity))
      (mul_le_mul_of_nonneg_left load (by positivity)))

/-- From the paper's running-maximum recurrence, indexed from the end of
startup. a contains the integrable nonlinear weight; b the residual load. -/
theorem gronwall (F a b : ℕ → ℝ) (hF : 0 ≤ F 0)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (step : ∀ i, F (i+1) ≤ (1+a i)*F i+b i) (n : ℕ) :
    F n ≤ Real.exp (∑ i ∈ Finset.range n, a i) *
      (F 0 + ∑ i ∈ Finset.range n, b i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Real.exp_add]
    have ha' := ha n
    have ea : 1 + a n ≤ Real.exp (a n) := by linarith [Real.add_one_le_exp (a n)]
    have es : 1 ≤ Real.exp (∑ i ∈ Finset.range n, a i) := by
      apply Real.one_le_exp_iff.mpr
      exact Finset.sum_nonneg (fun i _ => ha i)
    have e : 1 ≤ Real.exp (∑ i ∈ Finset.range n, a i)*Real.exp (a n) :=
      one_le_mul_of_one_le_of_one_le es (by linarith)
    have base : 0 ≤ F 0 + ∑ i ∈ Finset.range n, b i :=
      add_nonneg hF (Finset.sum_nonneg (fun i _ => hb i))
    calc
      _ ≤ (1+a n)*F n+b n := step n
      _ ≤ Real.exp (a n)*(Real.exp (∑ i ∈ Finset.range n, a i)*
            (F 0+∑ i ∈ Finset.range n, b i))+b n :=
        add_le_add_right (le_trans (mul_le_mul_of_nonneg_left ih (by linarith))
          (mul_le_mul_of_nonneg_right ea (mul_nonneg (Real.exp_pos _).le base))) _
      _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr e) (hb n)]

/-- Close the noncircular induction in the manuscript. The step estimate
is available *only* inside the induction ball. Truncating at the first
prospective failure makes the ordinary Gronwall estimate applicable. -/
theorem bootstrap (F a b : ℕ → ℝ) (N : ℕ) (A R M : ℝ)
    (hF : 0 ≤ F 0) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (base : F 0 ≤ M)
    (weight : ∀ j ≤ N, ∑ i ∈ Finset.range j, a i ≤ A)
    (budget : ∀ j ≤ N, F 0+∑ i ∈ Finset.range j, b i ≤ R)
    (room : Real.exp A*R ≤ M)
    (step : ∀ i < N, (∀ j ≤ i, F j ≤ M) → F (i+1) ≤ (1+a i)*F i+b i) :
    ∀ j ≤ N, F j ≤ M := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    cases j with
    | zero => exact base
    | succ n =>
      have state (i : ℕ) : 0 ≤ F 0 + ∑ j ∈ Finset.range i, b j :=
        add_nonneg hF (Finset.sum_nonneg (fun j _ => hb j))
      let ac := fun i => if i ≤ n then a i else 0
      let bc := fun i => if i ≤ n then b i else 0
      have cut : ∀ i, F (min (i+1) (n+1)) ≤ (1+ac i)*F (min i (n+1))+bc i := by
        intro i
        by_cases hi : i ≤ n
        · simp only [ac,bc,if_pos hi,min_eq_left (by omega : i+1 ≤ n+1),
            min_eq_left (by omega : i ≤ n+1)]
          exact step i (by omega) (fun j hj' => ih j (by omega) (by omega))
        · simp [ac,bc,hi,min_eq_right (by omega : n+1 ≤ i),
            min_eq_right (by omega : n+1 ≤ i+1)]
      have h := gronwall (fun i => F (min i (n+1))) ac bc (by simpa using hF)
        (fun i => by dsimp [ac]; split <;> first | exact ha i | exact le_rfl)
        (fun i => by dsimp [bc]; split <;> first | exact hb i | exact le_rfl) cut (n+1)
      have ca : ∑ i ∈ Finset.range (n+1), ac i = ∑ i ∈ Finset.range (n+1), a i :=
        Finset.sum_congr rfl (fun i hi => if_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
      have cb : ∑ i ∈ Finset.range (n+1), bc i = ∑ i ∈ Finset.range (n+1), b i :=
        Finset.sum_congr rfl (fun i hi => if_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
      simp only [min_self,zero_min,ca,cb] at h
      exact h.trans ((mul_le_mul (Real.exp_le_exp.mpr (weight _ hj)) (budget _ hj)
        (state _) (Real.exp_pos _).le).trans room)

/-- The history bound used in the bootstrap follows from the actual
variable-step extrapolation, without any inverse estimate on an endpoint. -/
theorem extrapolated_error {w₁ w₂ u₁ u₂ : V} {z₁ z₂ r R : ℝ}
    (hr : 0 ≤ r) (hR : r ≤ R) :
    let X := (1+r/2) • w₁-(r/2) • w₂
    let Y := (1+r/2) • u₁-(r/2) • u₂
    ‖X-Y‖^2 ≤ 2*(1+R/2)^2*((‖w₁-u₁‖^2+z₁^2)+(‖w₂-u₂‖^2+z₂^2)) := by
  dsimp only
  rw [show (1+r/2) • w₁-(r/2) • w₂-((1+r/2) • u₁-(r/2) • u₂) =
    (1+r/2) • (w₁-u₁)-(r/2) • (w₂-u₂) by simp only [smul_sub]; abel]
  have h := norm_sub_le ((1+r/2) • (w₁-u₁)) ((r/2) • (w₂-u₂))
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ 1+r/2),
    abs_of_nonneg (by positivity : 0 ≤ r/2)] at h
  have t : ‖(1+r/2) • (w₁-u₁)-(r/2) • (w₂-u₂)‖ ≤ (1+R/2)*(‖w₁-u₁‖+‖w₂-u₂‖) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hR) (norm_nonneg (w₁-u₁)),
      mul_nonneg (sub_nonneg.mpr hR) (norm_nonneg (w₂-u₂)),norm_nonneg (w₂-u₂)]
  have hs := pow_le_pow_left₀ (norm_nonneg _) t 2
  nlinarith [mul_nonneg (sq_nonneg (1+R/2)) (sq_nonneg (‖w₁-u₁‖-‖w₂-u₂‖)),
    mul_nonneg (sq_nonneg (1+R/2)) (add_nonneg (sq_nonneg z₁) (sq_nonneg z₂))]

/-- Choose the coupling constant only after fixing the induction radius.
For H=C h^(-χ), this supplies the ball condition in temporal_induction.
The same proof covers χ=1 and χ=1+ε. -/
theorem coupling_radius (C Cr M : ℝ) (hc : 0 ≤ C) (hr : 0 ≤ Cr) (hm : 0 ≤ M) :
    ∃ c > 0, ∀ h χ τ : ℝ, 0 < h → τ^2 ≤ c*h^χ →
      (C*h^(-χ))^2*(2*Cr*M*τ^4) ≤ 1 := by
  let K := Real.sqrt (2*Cr*M)
  let c := 1/(1+C*K)
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have hc' : 0 < c := by dsimp [c]; positivity
  refine ⟨c,hc',?_⟩
  intro h χ τ hh hτ
  have hpow := Real.rpow_pos_of_pos hh χ
  have scaled : τ^2/h^χ ≤ c := (div_le_iff₀ hpow).mpr hτ
  have prod : C*K*(τ^2/h^χ) ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left scaled (mul_nonneg hc hK)).trans
    dsimp [c]
    rw [one_div,← div_eq_mul_inv,div_le_one (by positivity)]
    linarith
  have sq := pow_le_pow_left₀ (by positivity : 0 ≤ C*K*(τ^2/h^χ)) prod 2
  have Ksq : K^2=2*Cr*M := Real.sq_sqrt (by positivity)
  rw [mul_pow,mul_pow,Ksq,div_pow] at sq
  rw [Real.rpow_neg hh.le]
  simpa only [one_pow] using (by convert sq using 1; ring :
    (C*(h^χ)⁻¹)^2*(2*Cr*M*τ^4) ≤ (1:ℝ)^2)

/-- Two-step temporal induction, starting with the two BE endpoint
errors E 0 and E 1 (paper indices 1 and 2). D is the dual norm of the
nonlinear difference, J the dissipation. The coefficients a, b already
include the time step. Only the quadratic part sees the coupling bound. -/
theorem temporal_induction (N : ℕ) (E J D lin quad d W H k b : ℕ → ℝ)
    (τ C Cr M A R : ℝ) (hM : 0 ≤ M) (hCr : 0 ≤ Cr)
    (hE : ∀ i, 0 ≤ E i) (hJ : ∀ i, 0 ≤ J i) (hD : ∀ i, 0 ≤ D i)
    (hd : ∀ i, 0 ≤ d i) (hk : ∀ i, 0 ≤ k i) (hb : ∀ i, 0 ≤ b i)
    (history : ∀ i < N, (d i)^2 ≤ Cr*(E i+E (i+1)))
    (hlin : ∀ i < N, lin i ≤ C*W i*d i)
    (hquad : ∀ i < N, quad i ≤ H i*(d i)^2)
    (tri : ∀ i < N, D i ≤ lin i+quad i)
    (coupling : ∀ i < N, (H i)^2 * (2*Cr*M*τ^4) ≤ 1)
    (tested : ∀ i < N, E (i+2)-E (i+1)+J i ≤ b i+k i*(D i)^2)
    (weight : ∀ j ≤ N, ∑ i ∈ Finset.range j, 4*k i*(1+C^2*(W i)^2)*Cr ≤ A)
    (residual : ∀ j ≤ N, max (E 0) (E 1)+∑ i ∈ Finset.range j, b i ≤ R*τ^4)
    (room : Real.exp A*R ≤ M) :
    (∀ i ≤ N, max (E i) (E (i+1)) ≤ M*τ^4) ∧
    (∑ i ∈ Finset.range N, J i) ≤ (R+A*M)*τ^4 := by
  let F := fun i => max (E i) (E (i+1))
  let a := fun i => 4*k i*(1+C^2*(W i)^2)*Cr
  have hF i : 0 ≤ F i := (hE i).trans (le_max_left _ _)
  have ha i : 0 ≤ a i := by dsimp [a]; have := hk i; positivity
  have local_bound (i) (hi : i < N) (inside : F i ≤ M*τ^4) :
      k i*(D i)^2 ≤ a i*F i := by
    have h1 : E i ≤ F i := le_max_left _ _
    have h2 : E (i+1) ≤ F i := le_max_right _ _
    have hsize : (d i)^2 ≤ 2*Cr*M*τ^4 := by
      nlinarith [history i hi,mul_nonneg hCr (sub_nonneg.mpr (h1.trans inside)),
        mul_nonneg hCr (sub_nonneg.mpr (h2.trans inside))]
    have coeff := mul_le_mul_of_nonneg_left hsize (sq_nonneg (H i))
    have small : H i*d i ≤ 1 := by nlinarith [coupling i hi, sq_nonneg (H i*d i-1)]
    have dif := nonlinear_difference_bound (hD i) (hd i) (tri i hi)
      (hlin i hi) (hquad i hi) small (history i hi)
    have hk' := hk i
    dsimp [a]
    nlinarith [mul_le_mul_of_nonneg_left dif hk',
      mul_nonneg (by positivity : 0 ≤ k i*(1+C^2*(W i)^2)*Cr)
        (show 0 ≤ 2*F i-(E i+E (i+1)) by linarith)]
  have hr : Real.exp A*(R*τ^4) ≤ M*τ^4 := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right room (by positivity : 0 ≤ τ^4)
  have hr0 : 0 ≤ R*τ^4 := by
    have hh := residual 0 (Nat.zero_le N)
    simp only [Finset.range_zero,Finset.sum_empty,add_zero] at hh
    exact (hF 0).trans hh
  have A0 : 0 ≤ A := by simpa using weight 0 (Nat.zero_le N)
  have init : F 0 ≤ M*τ^4 := by
    have hh := residual 0 (Nat.zero_le N)
    simp only [Finset.range_zero,Finset.sum_empty,add_zero] at hh
    exact hh.trans ((le_mul_of_one_le_left hr0 (Real.one_le_exp_iff.mpr A0)).trans hr)
  have nodes := bootstrap F a b N A (R*τ^4) (M*τ^4) (hF 0) ha hb init weight residual hr
    (fun i hi inside => by
      have hprev : E (i+1) ≤ F i := le_max_right _ _
      have hnext := tested i hi
      have hload := local_bound i hi (inside i le_rfl)
      dsimp only [F]
      apply max_le
      · linarith [mul_nonneg (ha i) (hF i),hb i]
      · linarith [hJ i])
  refine ⟨nodes, ?_⟩
  have each (i) (hi : i < N) :
      E (i+2)-E (i+1)+J i ≤ b i+a i*(M*τ^4) := by
    have hh := nodes i hi.le
    linarith [tested i hi,local_bound i hi hh,mul_le_mul_of_nonneg_left hh (ha i)]
  have summed : ∀ j ≤ N, E (j+1)+∑ i ∈ Finset.range j, J i ≤
      E 1+(∑ i ∈ Finset.range j, b i)+(∑ i ∈ Finset.range j, a i)*(M*τ^4) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ]
      linarith [ih (by omega),each j (by omega)]
  have ww : ∑ i ∈ Finset.range N, a i ≤ A := weight N le_rfl
  have r := residual N le_rfl
  have start : E 1 ≤ max (E 0) (E 1) := le_max_right _ _
  nlinarith [summed N le_rfl,hE (N+1),mul_le_mul_of_nonneg_right ww
    (by positivity : 0 ≤ M*τ^4)]

/-- Norm estimate for the difference of the actual convective
functionals. Only the pure-error term uses the mesh inverse coefficient. -/
theorem convective_dual_difference (b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (X Y : V) (h1 : V → ℝ) (c H : ℝ)
    (lin : ∀ z, |b (X-Y) X z+b X (X-Y) z| ≤ (c*‖X-Y‖)*h1 z)
    (quad : ∀ z, |b (X-Y) (X-Y) z| ≤ (H*‖X-Y‖^2)*h1 z) (z : V) :
    |(b X X-b Y Y) z| ≤ (c*‖X-Y‖+H*‖X-Y‖^2)*h1 z := by
  have split : (b X X-b Y Y) z = (b (X-Y) X z+b X (X-Y) z)-b (X-Y) (X-Y) z := by
    simp only [map_sub,LinearMap.sub_apply]; ring
  rw [split,add_mul]
  exact (abs_sub _ _).trans (add_le_add (lin z) (quad z))

/-- Convert the dual-norm bound from a single tested step to the
right-hand side used by temporal_induction. ρ controls both residuals,
K controls the exact scalar factor and the exact velocity stage. -/
theorem local_error_budget {rv rs D ρ K b₁ b₂ ν γ : ℝ}
    (hrv : 0 ≤ rv) (hD : 0 ≤ D) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hν : 0 < ν) (hγ : 0 < γ) (r₁ : rv ≤ ρ) (r₂ : |rs| ≤ ρ)
    (f₁ : b₁ ≤ K) (f₂ : b₂ ≤ K) :
    (rv+b₁*D)^2/ν+(|rs|+b₂*D)^2/γ ≤
      (2/ν+2/γ)*(ρ^2+K^2*D^2) := by
  have one := pow_le_pow_left₀ (add_nonneg hrv (mul_nonneg hb₁ hD))
    (add_le_add r₁ (mul_le_mul_of_nonneg_right f₁ hD)) 2
  have two := pow_le_pow_left₀ (add_nonneg (abs_nonneg rs) (mul_nonneg hb₂ hD))
    (add_le_add r₂ (mul_le_mul_of_nonneg_right f₂ hD)) 2
  have y : (ρ+K*D)^2 ≤ 2*(ρ^2+K^2*D^2) := by nlinarith [sq_nonneg (ρ-K*D)]
  simp only [div_eq_mul_inv]
  nlinarith [mul_le_mul_of_nonneg_right (one.trans y) (inv_nonneg.mpr hν.le),
    mul_le_mul_of_nonneg_right (two.trans y) (inv_nonneg.mpr hγ.le)]

/-- Exact threshold for the initial-layer majorant in the graded residual sum. -/
theorem grading_threshold (α T : ℝ) (hT : 0 < T) :
    MeasureTheory.IntegrableOn (fun t : ℝ => t ^ (4*α-4)) (Set.Ioo 0 T) ↔
      3/4 < α := by
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff hT]
  constructor <;> intro h <;> linarith

/-- The two startup residuals cost 2δ C². For the remaining steps the
grading estimate gives kρ² ≤ τ⁴ w, with w summable for α > 3/4. -/
theorem residual_sum {n : ℕ} {δ τ C K W : ℝ} (load weight : ℕ → ℝ)
    (hδ : δ ≤ K*τ^4)
    (hl : ∀ i ∈ Finset.range n, load i ≤ τ^4*weight i)
    (hw : ∑ i ∈ Finset.range n, weight i ≤ W) :
    2*δ*C^2 + ∑ i ∈ Finset.range n, load i ≤ (2*K*C^2+W)*τ^4 := by
  have hsum := Finset.sum_le_sum hl
  rw [← Finset.mul_sum] at hsum
  nlinarith [mul_nonneg (sub_nonneg.mpr hδ) (sq_nonneg C),
    mul_nonneg (sub_nonneg.mpr hw) (sq_nonneg (τ^2))]

/-- Second order at the nodes once the finite-element consistency and
nonlinear estimates have put the running maximum into Gronwall form. -/
theorem temporal_bound (F a b : ℕ → ℝ) (n : ℕ) (A C τ : ℝ)
    (hF : 0 ≤ F 0) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (step : ∀ i, F (i+1) ≤ (1+a i)*F i+b i)
    (hA : ∑ i ∈ Finset.range n, a i ≤ A)
    (hbudget : F 0 + ∑ i ∈ Finset.range n, b i ≤ C*τ^4) :
    F n ≤ (Real.exp A*C)*τ^4 := by
  have hsum := add_nonneg hF (Finset.sum_nonneg (fun i (_ : i ∈ Finset.range n) => hb i))
  calc
    _ ≤ _ := gronwall F a b hF ha hb step n
    _ ≤ Real.exp A * (C*τ^4) := mul_le_mul (Real.exp_le_exp.mpr hA) hbudget
      hsum (Real.exp_pos _).le
    _ = _ := by ring

omit [InnerProductSpace ℝ V] in
theorem nodal_error {e : V} {z L τ : ℝ} (hL : 0 ≤ L)
    (h : ‖e‖^2 + z^2 ≤ L^2 * τ^4) : ‖e‖ ≤ L*τ^2 ∧ |z| ≤ L*τ^2 := by
  have hright := mul_nonneg hL (sq_nonneg τ)
  constructor
  · apply (sq_le_sq₀ (norm_nonneg e) hright).mp
    nlinarith [sq_nonneg z]
  · apply (sq_le_sq₀ (abs_nonneg z) hright).mp
    rw [sq_abs]
    nlinarith [sq_nonneg ‖e‖]

end CNSAV
