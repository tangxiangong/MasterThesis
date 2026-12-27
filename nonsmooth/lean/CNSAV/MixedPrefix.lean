import CNSAV.HistoryEstimate
import CNSAV.MeshBudget
import CNSAV.Consistency

/-! Localized joint energy with a provisional bound on the quadratic convection error. -/
namespace CNSAV
open scoped BigOperators RealInnerProductSpace

/-- The length of a CN prefix is bounded by the endpoint weight
`min 1 (t (j+2)) ^ p` for `p ≤ 1`, with a constant depending only on
the final time `T`. The sum starts after the two startup steps. -/
theorem mesh_prefix_length {N t T τ α G D R P} (mesh : MeshBounds N t T τ α G D R P)
    {p : ℝ} (hp : p ≤ 1) (j : ℕ) (hj : j ≤ N) :
    (∑ i ∈ Finset.range j, regK t i) ≤ max 1 T*(min 1 (t (j+2)))^p := by
  have sum (n : ℕ) : (∑ i ∈ Finset.range n, regK t i) = t (n+2)-t 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,ih]
      change t (n+2)-t 2+(t (n+3)-t (n+2))=t (n+3)-t 2
      ring
  have tpos (i : ℕ) : 0 < t (i+2) := by
    rw [← mesh.zero]
    exact mesh.increasing (by omega)
  have last : t (j+2) ≤ T := by
    rw [← mesh.endTime]
    exact mesh.increasing.monotone (by omega)
  have short : t (j+2) ≤ max 1 T*min 1 (t (j+2)) :=
    sigma_comparison (tpos j).le (by rw [one_mul]) last
  have power : min 1 (t (j+2)) ≤ (min 1 (t (j+2)))^p := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge (lt_min zero_lt_one (tpos j)) (min_le_left _ _) hp
  rw [sum]
  exact (sub_le_self _ (tpos 0).le).trans
    (short.trans (mul_le_mul_of_nonneg_left power (zero_le_one.trans (le_max_left 1 T))))

set_option maxHeartbeats 1000000 in
/-- Bound the joint error and the prefix dissipation of the regular CN steps.
The positive viscosity and scalar damping are `ν` and `γ`. The uniform
coefficient and budget bounds are controlled by `M`, and `R` bounds the
step ratios. The two startup endpoints have indices zero and one.
For any prefix of length `m`, the assumed dual bound on the pure quadratic
convection error is needed only on steps with indices less than `m`.
The resulting constant precedes the spaces, time grid, and prefix length. -/
theorem mixed_prefix_estimate {ν γ M R : ℝ} (hν : 0 < ν) (hγ : 0 < γ) (hM : 0 ≤ M) :
    ∃ Z ≥ 0, ∀ {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [NormedAddCommGroup V] [InnerProductSpace ℝ V] (J : H ≃L[ℝ] V)
      (N : ℕ) (τ : ℝ) (w U : ℕ → V) (s S k r β ρ W q rs : ℕ → ℝ)
      (b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (rv : ℕ → V →ₗ[ℝ] ℝ),
      let E := nodalEnergy w U s S
      (∀ i, 0 < k i) → (∀ i, 0 ≤ ρ i) → (∀ i, 0 ≤ W i) →
      RegularSteps N w U s S k r β ν γ (stiffnessForm J) b rv rs →
      (∀ i < N, 0 ≤ r i ∧ r i ≤ R) →
      (∀ i < N, |β i| ≤ M ∧ |β i*midpointS s i| ≤ M ∧ |β i| *‖J.symm (midpoint w i)‖ ≤ M) →
      (∀ i < N, ∀ z, |rv i z| ≤ ρ i*‖J.symm z‖) → (∀ i < N, |rs i| ≤ ρ i) →
      (∀ i < N, ∀ d z, let X := predictor (r i) w i
        |b d X z+b X d z| ≤ M*W i*‖d‖*‖J.symm z‖) →
      (∀ j ≤ N, max (E 0) (E 1)+(∑ i ∈ Finset.range j, k i*(ρ i)^2) ≤ M*τ^4*(q j)^2) →
      (∀ j ≤ N, (∑ i ∈ Finset.range j, k i*(1+(W i)^2)) ≤ M) →
      (∀ j ≤ N, ∑ i ∈ Finset.range j, k i ≤ M*(q j)^2) →
      ∀ m ≤ N,
        (∀ i < m, ∀ z, let d := predictor (r i) w i-predictor (r i) U i
          |b d d z| ≤ τ^2*‖J.symm z‖) →
        ∀ j ≤ m,
          max (E j) (E (j+1)+∑ i ∈ Finset.range j, k i*
            (ν*‖J.symm (midpoint (fun n => w n-U n) i)‖^2+γ*(midpointS (fun n => s n-S n) i)^2)) ≤
          Z*τ^4*(q j)^2 := by
  let P := 2/ν+2/γ
  let Cr := 2*(1+R/2)^2
  let A := 2*P*M^4*Cr
  let B := 2*P*M^2
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hCr : 0 ≤ Cr := by dsimp [Cr]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨Real.exp (2*(A*M))*((1+P+B)*M), by positivity, ?_⟩
  intro H V _ _ _ _ J N τ w U s S k r β ρ W q rs b rv E hk hρ hW data
    ratio coeff resV resS linear budget weights length m hm quadratic j hj
  let e := fun n => w n-U n
  let d := fun i => k i*(ν*‖J.symm (midpoint e i)‖^2+γ*(midpointS (fun n => s n-S n) i)^2)
  let a := fun i => A*(k i*(W i)^2)
  let c := fun i => P*(k i*(ρ i)^2)+B*τ^4*k i
  have epos (i : ℕ) : 0 ≤ E i := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have dpos (i : ℕ) : 0 ≤ d i := by have := hk i; dsimp [d]; positivity
  have apos (i : ℕ) : 0 ≤ a i := by have := hk i; dsimp [a]; positivity
  have cpos (i : ℕ) : 0 ≤ c i := by have := hk i; dsimp [c]; positivity
  have tested (i : ℕ) (hi : i < m) : E (i+2)-E (i+1)+d i ≤ c i+a i*(E i+E (i+1)) := by
    have hin := hi.trans_le hm
    let X := predictor (r i) w i
    let Y := predictor (r i) U i
    let L := M*W i*‖X-Y‖
    let D := L+τ^2
    have hL : 0 ≤ L := mul_nonneg (mul_nonneg hM (hW i)) (norm_nonneg _)
    have hD : 0 ≤ D := add_nonneg hL (sq_nonneg _)
    have diff (z : V) : |(b X X-b Y Y) z| ≤ D*‖J.symm z‖ := by
      have split : (b X X-b Y Y) z = (b (X-Y) X z+b X (X-Y) z)-b (X-Y) (X-Y) z := by
        simp only [map_sub,LinearMap.sub_apply]; ring
      rw [split]
      calc
        _ ≤ |b (X-Y) X z+b X (X-Y) z| + |b (X-Y) (X-Y) z| := abs_sub _ _
        _ ≤ L*‖J.symm z‖ + τ^2*‖J.symm z‖ :=
          add_le_add (linear i hin (X-Y) z) (quadratic i hi z)
        _ = _ := by dsimp only [D]; ring
    have test := scheme_error_estimate (stiffnessForm J) (fun z => ‖J.symm z‖) (b X X) (b Y Y)
      (rv i) (w (i+2)) (w (i+1)) (U (i+2)) (U (i+1)) (s (i+2)) (s (i+1)) (S (i+2)) (S (i+1))
      (1/2) (k i) ν γ (β i) (rs i) (ρ i) D (hk i).le hν hγ (stiffnessForm_norm J)
      (resV i hin) diff (data.numericalScalar i hin) (data.velocity i hin) (data.scalar i hin)
    dsimp only at test
    rw [mul_right_comm |β i| D ‖J.symm (stage (1/2) (w (i+2)) (w (i+1)))‖] at test
    have localBound := local_error_budget (rv := ρ i) (rs := rs i) (D := D)
      (hρ i) hD (abs_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _))
      hν hγ le_rfl (resS i hin) (coeff i hin).2.1 (coeff i hin).2.2
    have bound := test.trans (mul_le_mul_of_nonneg_left localBound (hk i).le)
    have ext := extrapolated_error (z₁ := s (i+1)-S (i+1)) (z₂ := s i-S i)
      (w₁ := w (i+1)) (w₂ := w i) (u₁ := U (i+1)) (u₂ := U i) (ratio i hin).1 (ratio i hin).2
    have pred : ‖X-Y‖^2 ≤ Cr*(E i+E (i+1)) := by
      apply ext.trans_eq
      dsimp [E,nodalEnergy,Cr]
      ring
    have sqD : D^2 ≤ 2*(L^2+τ^4) := by dsimp only [D]; nlinarith only [sq_nonneg (L-τ^2)]
    have hist : (k i)*P*(M^2*D^2) ≤ B*τ^4*k i+a i*(E i+E (i+1)) := calc
      _ ≤ (k i)*P*(M^2*(2*(L^2+τ^4))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left sqD (sq_nonneg M)) (mul_nonneg (hk i).le hP)
      _ = B*τ^4*k i+(2*P*k i*M^4*(W i)^2)*‖X-Y‖^2 := by dsimp only [B,L]; ring
      _ ≤ B*τ^4*k i+(2*P*k i*M^4*(W i)^2)*(Cr*(E i+E (i+1))) := by
        have := hk i
        exact add_le_add_left (mul_le_mul_of_nonneg_left pred (by positivity)) _
      _ = _ := by dsimp only [a,A]; ring
    dsimp only [E,nodalEnergy,midpoint,midpointS,d,e,c] at *
    linarith only [bound,hist]
  have gr := history_gronwall E d a c m epos dpos apos cpos tested j hj
  have hjN := hj.trans (hm : m ≤ N)
  have wsum : (∑ i ∈ Finset.range j, k i*(W i)^2) ≤ M := calc
    _ ≤ ∑ i ∈ Finset.range j, k i*(1+(W i)^2) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by linarith) (hk i).le
    _ ≤ M := weights j hjN
  have aw : (∑ i ∈ Finset.range j, a i) ≤ A*M := by
    simp only [a,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left wsum hA
  have sumR : (∑ i ∈ Finset.range j, k i*(ρ i)^2) ≤ M*τ^4*(q j)^2 := by
    have base : 0 ≤ max (E 0) (E 1) := (epos 0).trans (le_max_left _ _)
    linarith only [budget j hjN,base]
  have cw : max (E 0) (E 1)+∑ i ∈ Finset.range j, c i ≤ ((1+P+B)*M)*τ^4*(q j)^2 := by
    have base : max (E 0) (E 1) ≤ M*τ^4*(q j)^2 :=
      (le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => mul_nonneg (hk i).le (sq_nonneg _)))).trans
        (budget j hjN)
    have len := mul_le_mul_of_nonneg_left (length j hjN) (show 0 ≤ B*τ^4 by positivity)
    simp only [c,Finset.sum_add_distrib,← Finset.mul_sum]
    exact (add_le_add base (add_le_add (mul_le_mul_of_nonneg_left sumR hP) len)).trans_eq (by ring)
  apply gr.trans
  have initial : 0 ≤ max (E 0) (E 1)+∑ i ∈ Finset.range j, c i :=
    add_nonneg ((epos 0).trans (le_max_left _ _)) (Finset.sum_nonneg fun i _ => cpos i)
  convert mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left aw (by norm_num : (0:ℝ) ≤ 2)))
    cw initial (Real.exp_pos _).le using 1
  ring

end CNSAV
