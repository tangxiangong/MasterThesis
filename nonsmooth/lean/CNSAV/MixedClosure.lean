import CNSAV.MixedPrefix
import CNSAV.MidpointTail
import CNSAV.NodalSplit
import CNSAV.QuadraticImprovement
import CNSAV.Uncoupled

/-! Closing the nonlinear estimate using only midpoint dissipation and earlier nodes. -/
namespace CNSAV
open scoped BigOperators

/-- The two spatial estimates available for the predictor error. Exact divergence
gives the endpoint diagonal estimate. On a mixed space the product inequality
uses the exponent fixed by the grading parameter, independently of the mesh. -/
def PredictorControl {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (J : H ≃L[ℝ] V)
    (b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (α Q : ℝ) : Prop :=
  (∀ d v, |b d d v| ≤ Q*‖d‖*‖J.symm d‖*‖J.symm v‖) ∨
    (let ε := (2*α-3/2)/4
     ∀ a c z, |b a c z| + |b c a z| ≤
       Q*‖a‖^(1-ε)*‖J.symm a‖^ε*‖J.symm c‖*‖J.symm z‖)

set_option maxHeartbeats 2000000 in
/-- Given the regular CN steps and their startup, residual and geometry bounds,
recover the nodal energy norm and the localized joint energy and dissipation.
The numerical window begins at the first Euler endpoint. Both the time
threshold and the bound are chosen before the velocity spaces and grid. -/
theorem graded_regular_estimate {T α G D R P g V₀ S₀ ν γ M Q : ℝ}
    (hT : 0 < T) (ar : 3/4 < α ∧ α < 1) (hg : 0 < g) (hR : 0 ≤ R)
    (hν : 0 < ν) (hγ : 0 < γ) (hM : 0 ≤ M) (hQ : 0 ≤ Q) (qm : Q ≤ M) :
    ∃ K ≥ 0, ∃ τ₀ > 0, ∀ {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [NormedAddCommGroup V] [InnerProductSpace ℝ V] (J : H ≃L[ℝ] V)
      (N : ℕ) (t : ℕ → ℝ) (τ : ℝ) (w U : ℕ → V) (s S r β ρ W rs : ℕ → ℝ)
      (b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (rv : ℕ → V →ₗ[ℝ] ℝ),
      let E := nodalEnergy w U s S
      let k := regK t
      let q := fun i : ℕ => (min 1 (t (i+2)))^(2*α-3/2)
      TwoSidedMesh N t T τ α G D R P g V₀ S₀ → τ ≤ τ₀ →
      (∀ i, 0 ≤ ρ i) → (∀ i, 0 ≤ W i) →
      RegularSteps N w U s S k r β ν γ (stiffnessForm J) b rv rs →
      (∀ j ≤ 1, ‖J.symm (U j)‖ ≤ M) → ‖J.symm (w 1-U 1)‖ ≤ M →
      (∀ j ≤ N+1, ‖J.symm (w j)‖ ≤ M) →
      (∀ i < N, 0 ≤ r i ∧ r i ≤ 2*R) →
      (∀ i < N, |β i| ≤ M ∧ |β i*midpointS s i| ≤ M ∧ |β i| *‖J.symm (midpoint w i)‖ ≤ M) →
      (∀ i < N, ∀ z, |rv i z| ≤ ρ i*‖J.symm z‖) → (∀ i < N, |rs i| ≤ ρ i) →
      (∀ i < N, ∀ d z, let X := predictor (r i) w i
        |b d X z+b X d z| ≤ M*W i*‖d‖*‖J.symm z‖) →
      PredictorControl J b α Q →
      (∀ v z, |b v v z| ≤ M*‖J.symm v‖^2*‖J.symm z‖) →
      E 0 ≤ M*τ^4*(min 1 (t 1))^(4*α-3) →
      (∀ j ≤ N, max (E 0) (E 1)+(∑ i ∈ Finset.range j, k i*(ρ i)^2) ≤ M*τ^4*(q j)^2) →
      (∀ j ≤ N, (∑ i ∈ Finset.range j, k i*(1+(W i)^2)) ≤ M) →
      (∀ j ≤ N, (∑ i ∈ Finset.range j, ρ i) ≤ M) →
      (∀ j ≤ N, (∑ i ∈ Finset.range j, τ^2*(q (i+1)*(1+W i))) ≤ M*τ) →
      (∀ j ≤ N+1, ‖J.symm (U j)‖ ≤ K) ∧ ∀ j ≤ N,
        max (E j) (E (j+1)+∑ i ∈ Finset.range j, k i*
          (ν*‖J.symm (midpoint (fun n => w n-U n) i)‖^2+γ*(midpointS (fun n => s n-S n) i)^2)) ≤
        K*τ^4*(q j)^2 := by
  let μ := 2*α-3/2
  have hμ : 0 < μ := by dsimp [μ]; linarith [ar.1]
  let B := M+max 1 T
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have mb : M ≤ B := le_add_of_nonneg_right (le_max_of_le_left zero_le_one)
  obtain ⟨K₀,h₀,δ,hδ,exactBound⟩ := uncoupled_regular_estimate hν hγ hM (R := 2*R) (by positivity)
  obtain ⟨Z,hZ,prefixBound⟩ := mixed_prefix_estimate (R := 2*R) hν hγ hB
  obtain ⟨C,hC,tail⟩ := midpoint_tail (G := G) (D := D) (R := R) (P := P) (V₀ := V₀)
    (S₀ := S₀) hT ⟨ar.1.le,ar.2⟩ hg (show 0 ≤ Z/ν by positivity)
  let L := 2*M + Real.sqrt (M+Z) + C
  have hL : 0 ≤ L := by dsimp [L]; positivity
  obtain ⟨A,hA,splitNodes⟩ := nodal_split (S := S₀) (R := 2*R) (D := |D|) ar (by positivity) hL (abs_nonneg _)
  obtain ⟨η,hη,improve⟩ := quadratic_improvement ar hQ hA
  let K := K₀ + Z + M + A
  refine ⟨K,by dsimp [K]; positivity,min 1 (min δ η),lt_min zero_lt_one (lt_min hδ hη),?_⟩
  intro H V _ _ _ _ J N t τ w U s S r β ρ W rs b rv E k q mesh small hρ hW data start startErr
    wb ratio coeff resV resS linear control diag first budget weights residual count
  have hτ := mesh.tau_pos
  have hk i : 0 < k i := sub_pos.mpr (mesh.increasing (by omega : i+2 < i+3))
  have pos (i : ℕ) : 0 < min 1 (t (i+1)) :=
    lt_min zero_lt_one (by rw [← mesh.zero]; exact mesh.increasing (by omega))
  have hq i : 0 ≤ q i := Real.rpow_nonneg (pos (i+1)).le _
  have qsq i : (q i)^2 = (min 1 (t (i+2)))^(4*α-3) := by
    dsimp only [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (pos (i+1)).le]; congr 1; ring
  have up {x y : ℝ} (le : x ≤ y) (i : ℕ) :
      x*τ^4*(q i)^2 ≤ y*τ^4*(q i)^2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le (by positivity)) (sq_nonneg _)
  rcases control with exactQuad | prod
  · have mono : Monotone q := fun i j hij => Real.rpow_le_rpow (pos (i+1)).le
      (min_le_min_left _ (mesh.increasing.monotone (by omega))) hμ.le
    obtain ⟨nodes,energy⟩ := exactBound J N τ w U s S k r β ρ W q rs b rv hτ.le
      (small.trans ((min_le_right _ _).trans (min_le_left _ _))) hk hρ hW hq mono data
      start startErr wb ratio coeff resV resS linear (fun d v => (exactQuad d v).trans (by gcongr))
      diag budget weights residual count
    have le : K₀ ≤ K := by dsimp [K]; linarith
    exact ⟨fun j hj => (nodes j hj).trans le, fun j hj => (energy j hj).trans (up le j)⟩
  let e := fun i => w i-U i
  let y := fun i => ‖J.symm (midpoint e i)‖
  let d := fun i => k i*(ν*(y i)^2+γ*(midpointS (fun n => s n-S n) i)^2)
  have hd i : 0 ≤ d i := by dsimp [d]; have := hk i; positivity
  let ok := fun i => ∀ z, |b (predictor (r i) e i) (predictor (r i) e i) z| ≤ τ^2*‖J.symm z‖
  have localE (m : ℕ) (hm : m ≤ N) (past : ∀ i < m, ok i) (j : ℕ) (hj : j ≤ m) :
      max (E j) (E (j+1)+∑ i ∈ Finset.range j, d i) ≤ Z*τ^4*(q j)^2 := by
    refine prefixBound J N τ w U s S k r β ρ W q rs b rv hk hρ hW data ratio
      (fun i hi => ⟨(coeff i hi).1.trans mb,(coeff i hi).2.1.trans mb,(coeff i hi).2.2.trans mb⟩)
      resV resS (fun i hi v z => (linear i hi v z).trans (by have := hW i; gcongr))
      (fun l hl => (budget l hl).trans (up mb l)) (fun l hl => (weights l hl).trans mb)
      (fun l hl => by
        rw [qsq]
        exact (mesh_prefix_length mesh.toMeshBounds (show 4*α-3 ≤ 1 by linarith [ar.2]) l hl).trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hM) (Real.rpow_nonneg (pos (l+1)).le _)))
      m hm ?_ j hj
    intro i hi z
    have eq : predictor (r i) w i-predictor (r i) U i = predictor (r i) e i := by
      simp only [predictor,e,smul_sub]
      abel
    change |b _ _ z| ≤ _
    rw [eq]
    exact past i hi z
  have recover m (hm : m ≤ N) (past : ∀ i < m, ok i) :
      (∀ j ≤ m+1, ‖J.symm (e j)‖ ≤ A) ∧ (m < N → ok m) := by
    have mass (i : ℕ) (hi : i ≤ m+1) :
        ‖e i‖ ≤ L*τ^2*(min 1 (t (i+1)))^μ := by
      have en : E i ≤ (M+Z)*τ^4*(min 1 (t (i+1)))^(4*α-3) := by
        cases i with
        | zero =>
          exact first.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hZ) (by positivity))
            (Real.rpow_nonneg (pos 0).le _))
        | succ j =>
          have bnd := (le_max_right _ _).trans (localE m hm past j (by omega))
          rw [qsq] at bnd
          exact ((le_add_of_nonneg_right (Finset.sum_nonneg (s := Finset.range j)
            (fun a _ => hd a))).trans bnd).trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hM) (by positivity))
              (Real.rpow_nonneg (pos (j+1)).le _))
      have l : Real.sqrt (M+Z) ≤ L := by dsimp [L]; linarith
      apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right l (sq_nonneg τ))
        (Real.rpow_nonneg (pos i).le μ))
      apply (sq_le_sq₀ (norm_nonneg _) (by have := pos i; positivity)).mp
      have power : ((min 1 (t (i+1)))^μ)^2 = (min 1 (t (i+1)))^(4*α-3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (pos i).le]
        congr 1
        dsimp [μ]
        ring
      rw [mul_pow,mul_pow,Real.sq_sqrt (add_nonneg hM hZ),show (τ^2)^2=τ^4 by ring,power]
      exact (le_add_of_nonneg_right (sq_nonneg (s i-S i))).trans en
    have sum j (hj : j ≤ m) :
        ∑ i ∈ Finset.range j, regK t i*(y i)^2 ≤ Z/ν*τ^4*(min 1 (t (j+2)))^(4*α-3) := by
      have bnd := (le_max_right _ _).trans (localE m hm past j hj)
      have rhs : ∑ i ∈ Finset.range j, d i ≤ Z*τ^4*(q j)^2 :=
        (le_add_of_nonneg_left (show 0 ≤ E (j+1) from add_nonneg (sq_nonneg _) (sq_nonneg _))).trans bnd
      rw [qsq] at rhs
      rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hν,Finset.sum_mul]
      apply le_trans _ rhs
      refine Finset.sum_le_sum fun i _ => ?_
      dsimp only [d,k,y]
      have := hk i
      dsimp only [k] at this
      linarith only [mul_nonneg (mul_nonneg this.le hγ.le) (sq_nonneg (midpointS (fun n => s n-S n) i))]
    obtain ⟨nodes,components⟩ := splitNodes J m τ t e hτ (small.trans (min_le_left _ _)) mesh.increasing
      mesh.zero (by linarith [mesh.equal_start,mesh.start_le]) mesh.start_lower
      (fun i hi => (mesh.nodes i (by omega)).trans (mul_le_mul_of_nonneg_right (le_abs_self D)
        ((pos i).le.trans (min_le_right _ _))))
      (fun j hj => by
        dsimp only [e]
        rw [map_sub]
        exact (norm_sub_le _ _).trans (by dsimp [L]; linarith only [hC,wb j (by omega),start j hj,Real.sqrt_nonneg (M+Z)]))
      mass (fun j hj a ha =>
        (tail N t τ y j mesh hτ (hj.trans hm) (fun _ => norm_nonneg _)
          (fun l hl => sum l (hl.trans hj)) a ha).trans (by
            have lc : C ≤ L := by dsimp [L]; linarith [Real.sqrt_nonneg (M+Z)]
            have := (pos (a+1)).le.trans (min_le_right _ _)
            gcongr))
    refine ⟨nodes, fun hi => ?_⟩
    obtain ⟨a,c,eq,ha,ha₁,hc,hc₁⟩ := components (r m) (ratio m hi).1 (ratio m hi).2
    dsimp only [ok]
    rw [eq]
    exact improve J b τ a c hτ (small.trans ((min_le_right _ _).trans (min_le_right _ _)))
      prod ha ha₁ hc hc₁
  have allSteps (m : ℕ) (hm : m ≤ N) : ∀ i < m, ok i := by
    induction m with
    | zero => simp
    | succ m ih =>
      have past := ih (by omega)
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | eq
      · exact past i lt
      · subst i
        exact (recover m (by omega) past).2 hm
  have past := allSteps N le_rfl
  refine ⟨?_,fun j hj => (localE N le_rfl past j hj).trans (up (by dsimp [K]; linarith) j)⟩
  intro j hj
  rw [show U j = w j-e j by dsimp [e]; abel,map_sub]
  exact (norm_sub_le _ _).trans (by dsimp [K]; linarith [(recover N le_rfl past).1 j hj,wb j hj])

end CNSAV
