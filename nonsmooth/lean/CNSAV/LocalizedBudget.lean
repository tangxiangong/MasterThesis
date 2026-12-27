import CNSAV.ResidualBudget
import CNSAV.ExplicitMesh
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Prefix and unweighted consistency budgets for the graded CN steps. -/
namespace CNSAV
open Set MeasureTheory
open scoped BigOperators

/-- On a mesh with upper grading constant `G`, a pointwise squared defect
`ρ² ≤ C (k/σ)⁴` on the regular steps gives a prefix estimate with the
endpoint weight `min 1 (t (j+2)) ^ (4α-3)`. The constant is uniform in `j,N,τ`. -/
theorem localized_mesh_budget {N t T τ α G D R P} (mesh : MeshBounds N t T τ α G D R P)
    {ρ : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hG : 0 ≤ G) (hτ : 0 ≤ τ)
    (hα : 3/4 < α)
    (pointwise : ∀ i < N, (ρ i)^2 ≤ C*(regK t i/sigmaOld t i)^4) (j : ℕ) (hj : j ≤ N) :
    ∑ i ∈ Finset.range j, regK t i*ρ i^2 ≤
      (C*(G*max D T)^4/(4*α-3)*(max 1 T)^(4*α-3))*τ^4*(min 1 (t (j+2)))^(4*α-3) := by
  let a := fun i : ℕ => t (i+2)
  have mono : Monotone a := fun _ _ h => mesh.increasing.monotone (by omega)
  have pos (i : ℕ) : 0 < t (i+1) := by rw [← mesh.zero]; exact mesh.increasing (by omega)
  have last : a j ≤ T := by rw [← mesh.endTime]; exact mesh.increasing.monotone (by omega)
  have p : 0 < 4*α-3 := by linarith
  have comp (i) (hi : i ∈ Finset.Ico 0 j) : a (i+1) ≤ max D T*sigmaOld t i := by
    have hij := (Finset.mem_Ico.mp hi).2
    exact sigma_comparison (pos i).le (mesh.nodes i (by omega)) ((mono (by omega)).trans last)
  have bound := graded_residual_budget a ρ (sigmaOld t) 0 j (Nat.zero_le _)
    hα hτ hG hC (pos 1).le (le_refl (a j)) mono (fun i _ => sigma_pos mesh i)
    (fun i _ => pos (i+1)) (fun i hi => mesh.grade i ((Finset.mem_Ico.mp hi).2.trans_le hj))
    comp (fun i hi => pointwise i ((Finset.mem_Ico.mp hi).2.trans_le hj))
  rw [integral_rpow (Or.inl (by linarith : -1 < 4*α-4)),
    show 4*α-4+1=4*α-3 by ring,Real.zero_rpow p.ne',sub_zero] at bound
  have scale : a j ≤ max 1 T*min 1 (a j) := sigma_comparison (pos (j+1)).le
    (by simp : a j ≤ 1*a j) last
  have powder := Real.rpow_le_rpow (pos (j+1)).le scale p.le
  rw [Real.mul_rpow (by positivity) (le_min zero_le_one (pos (j+1)).le)] at powder
  have coeff : 0 ≤ C*(G*max D T)^4/(4*α-3)*τ^4 := by positivity
  rw [Nat.Ico_zero_eq_range] at bound
  apply bound.trans
  convert mul_le_mul_of_nonneg_left powder coeff using 1 <;> dsimp only [a] <;> ring

/-- Upper grading and node comparability bound the sum of the regular
defects `ρ` without step weights. The startup comparison
`τ ≤ S (t₂)^(1-α)` cancels the singular lower limit of the integral. -/
theorem unweighted_mesh_budget {N t T τ α G D R P} (mesh : MeshBounds N t T τ α G D R P)
    {ρ : ℕ → ℝ} {C S : ℝ} (hC : 0 ≤ C) (hG : 0 ≤ G) (hτ : 0 ≤ τ)
    (hα : 0 ≤ α) (ha : α < 1) (hT : 0 < T) (startup : τ ≤ S*(t 2)^(1-α))
    (pointwise : ∀ i < N, ρ i ≤ C*(regK t i/sigmaOld t i)^2) (j : ℕ) (hj : j ≤ N) :
    ∑ i ∈ Finset.range j, ρ i ≤ C*G*(max D T)^2*S/(1-α) := by
  let a := fun i : ℕ => t (i+2)
  let L := max D T
  have hL : 0 < L := hT.trans_le (le_max_right _ _)
  have pos (i : ℕ) : 0 < t (i+1) := by rw [← mesh.zero]; exact mesh.increasing (by omega)
  have apos (i : ℕ) : 0 < a i := pos (i+1)
  have mono : StrictMono a := fun _ _ hi => mesh.increasing (by omega)
  have kpos (i : ℕ) : 0 < regK t i := sub_pos.mpr (mono (Nat.lt_succ_self i))
  have bound := sum_majorant a 0 j (Nat.zero_le _) (fun x => x^(α-2))
    (fun i => ρ i/regK t i) (C*G*τ*L^2) (fun i _ => (mono (Nat.lt_succ_self i)).le)
    (fun i _ => intervalIntegral.intervalIntegrable_rpow (Or.inr (by
      rw [uIcc_of_le (mono.monotone (Nat.le_succ i))]
      exact fun hx => (apos i).not_ge hx.1)))
    (by
      intro i hi x hx
      have hij := (Finset.mem_Ico.mp hi).2
      have hin := hij.trans_le hj
      have hx0 := (apos i).trans_le hx.1
      have ho := sigma_pos mesh i
      have top : a (i+1) ≤ T := by rw [← mesh.endTime]; exact mesh.increasing.monotone (by omega)
      have cmp := hx.2.trans (sigma_comparison (pos i).le (mesh.nodes i hin) top)
      have gr := (mesh.grade i hin).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (apos i).le hx.1 hα) (mul_nonneg hG hτ))
      have ratio : 1/sigmaOld t i ≤ L/x := by
        apply (div_le_div_iff₀ ho hx0).mpr
        simpa only [one_mul] using cmp
      have sq := pow_le_pow_left₀ (by positivity : 0 ≤ 1/sigmaOld t i) ratio 2
      have combined := mul_le_mul gr sq (by positivity) (by positivity)
      apply (div_le_iff₀ (kpos i)).mpr
      apply (pointwise i hin).trans
      dsimp only
      rw [Real.rpow_sub hx0,Real.rpow_two]
      convert mul_le_mul_of_nonneg_left combined (mul_nonneg hC (kpos i).le) using 1 <;> ring)
  have nz : (0:ℝ) ∉ Set.uIcc (a 0) (a j) := by
    rw [uIcc_of_le (mono.monotone (Nat.zero_le _))]
    exact fun h => (apos 0).not_ge h.1
  rw [integral_rpow (Or.inr ⟨(by linarith : α-2 ≠ -1),nz⟩),
    show α-2+1=α-1 by ring,Nat.Ico_zero_eq_range] at bound
  have cancel (i : ℕ) : (a (i+1)-a i)*(ρ i/regK t i)=ρ i := by
    change regK t i*(ρ i/regK t i)=_
    field_simp [(kpos i).ne']
  dsimp only at bound
  simp_rw [cancel] at bound
  have root := mul_le_mul_of_nonneg_right startup (Real.rpow_nonneg (apos 0).le (α-1))
  change τ*(a 0)^(α-1) ≤ S*(a 0)^(1-α)*(a 0)^(α-1) at root
  rw [mul_assoc,← Real.rpow_add (apos 0),show 1-α+(α-1)=0 by ring,Real.rpow_zero,mul_one] at root
  have integralBound : ((a j)^(α-1)-(a 0)^(α-1))/(α-1) ≤ (a 0)^(α-1)/(1-α) := by
    rw [show α-1= -(1-α) by ring,div_neg,← neg_div]
    apply div_le_div_of_nonneg_right _ (by linarith)
    linarith [Real.rpow_nonneg (apos j).le (-(1-α))]
  apply bound.trans
  apply (mul_le_mul_of_nonneg_left integralBound (by positivity : 0 ≤ C*G*τ*L^2)).trans
  apply (le_div_iff₀ (by linarith : 0 < 1-α)).mpr
  convert mul_le_mul_of_nonneg_left root (by positivity : 0 ≤ C*G*L^2) using 1
  field_simp [show 1-α ≠ 0 by linarith]

/-- A lower grading bound with factor `g` converts the unweighted sum
of `σ^q` into an integral. The conditions on `q` allow both counting
powers `μ-1/4` and `μ` at the manuscript threshold `α>3/4`. -/
theorem mesh_counting_budget {N t T τ α G D R P} (mesh : MeshBounds N t T τ α G D R P)
    {g q : ℝ} (hg : 0 < g) (hq : q ≤ α) (integrable : -1 < q-α)
    (hT : 0 < T) (hτ : 0 ≤ τ)
    (lower : ∀ i < N, g*τ*(sigmaOld t i)^α ≤ regK t i) (j : ℕ) (hj : j ≤ N) :
    τ^2*(∑ i ∈ Finset.range j, (sigmaOld t i)^q) ≤
      ((max D T)^(α-q)/g*(∫ x in (0:ℝ)..T, x^(q-α)))*τ := by
  let a := fun i : ℕ => t (i+2)
  let L := max D T
  have hL : 0 < L := hT.trans_le (le_max_right _ _)
  have pos (i : ℕ) : 0 < t (i+1) := by rw [← mesh.zero]; exact mesh.increasing (by omega)
  have apos (i : ℕ) : 0 < a i := pos (i+1)
  have mono : StrictMono a := fun _ _ hi => mesh.increasing (by omega)
  have last : a j ≤ T := by rw [← mesh.endTime]; exact mesh.increasing.monotone (by omega)
  have kp (i : ℕ) : 0 < regK t i := sub_pos.mpr (mono (Nat.lt_succ_self i))
  have coeff : 0 ≤ L^(α-q)/g := by positivity
  have integ (a b : ℝ) : IntervalIntegrable (fun x : ℝ => x^(q-α)) volume a b :=
    intervalIntegral.intervalIntegrable_rpow' integrable
  have sum := sum_majorant a 0 j (Nat.zero_le _) (fun x => x^(q-α))
    (fun i => τ*(sigmaOld t i)^q/regK t i) (L^(α-q)/g)
    (fun i _ => (mono (Nat.lt_succ_self i)).le) (fun _ _ => integ _ _) (by
      intro i hi x hx
      have hin := (Finset.mem_Ico.mp hi).2.trans_le hj
      have ho := sigma_pos mesh i
      have hx0 := (apos i).trans_le hx.1
      have top : a (i+1) ≤ T := by rw [← mesh.endTime]; exact mesh.increasing.monotone (by omega)
      have cmp : x ≤ L*sigmaOld t i := hx.2.trans
        (sigma_comparison (pos i).le (mesh.nodes i hin) top)
      have powcmp := Real.rpow_le_rpow hx0.le cmp (sub_nonneg.mpr hq)
      rw [Real.mul_rpow hL.le ho.le] at powcmp
      have pair := mul_le_mul (lower i hin) powcmp (Real.rpow_nonneg hx0.le _) (kp i).le
      have positive := Real.rpow_pos_of_pos ho (α-q)
      have reduced : g*τ*(sigmaOld t i)^q*x^(α-q) ≤ regK t i*L^(α-q) := by
        apply le_of_mul_le_mul_right _ positive
        convert pair using 1
        · rw [show (sigmaOld t i)^α=(sigmaOld t i)^q*(sigmaOld t i)^(α-q) by
            rw [← Real.rpow_add ho]; congr 1; ring]
          ring
        · ring
      dsimp only
      rw [show q-α= -(α-q) by ring,Real.rpow_neg hx0.le]
      field_simp [(kp i).ne',hg.ne',(Real.rpow_pos_of_pos hx0 (α-q)).ne']
      apply (div_le_iff₀ (kp i)).mpr
      linarith only [reduced])
  have nonneg : 0 ≤ᵐ[volume.restrict (Ioc 0 T)] (fun x : ℝ => x^(q-α)) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
    exact Real.rpow_nonneg hx.1.le _
  have integral := intervalIntegral.integral_mono_interval (apos 0).le (mono.monotone (Nat.zero_le _))
    last nonneg (integ 0 T)
  dsimp only at sum
  rw [Nat.Ico_zero_eq_range] at sum
  have cancel (i : ℕ) : (a (i+1)-a i)*(τ*(sigmaOld t i)^q/regK t i)=τ*(sigmaOld t i)^q := by
    change regK t i*(_/regK t i)=_
    field_simp [(kp i).ne']
  simp_rw [cancel] at sum
  rw [← Finset.mul_sum] at sum
  convert mul_le_mul_of_nonneg_right (sum.trans (mul_le_mul_of_nonneg_left integral coeff)) hτ using 1
  ring

/-- Two-sided grading and equal BE startup, in addition to the regular
step and node bounds. All geometry constants are uniform over the mesh family. -/
structure TwoSidedMesh (N : ℕ) (t : ℕ → ℝ) (T τ α G D R P g V S : ℝ) : Prop
    extends MeshBounds N t T τ α G D R P where
  /-- The greatest step is positive. -/
  tau_pos : 0 < τ
  /-- Both backward Euler intervals have the same length. -/
  equal_start : t 1=t 2-t 1
  /-- The startup interval is at most the greatest step. -/
  start_le : t 1 ≤ τ
  /-- Upper startup scaling at the localized residual exponent. -/
  start_upper : (t 1)^(1-α) ≤ V*τ
  /-- Lower startup scaling at the lower integration endpoint. -/
  start_lower : τ ≤ S*(t 2)^(1-α)
  /-- Lower grading on every regular step. -/
  lower : ∀ i < N, g*τ*(sigmaOld t i)^α ≤ regK t i

/-- The manuscript's explicit mesh realizes the two-sided geometry for
every CN step count, including a mesh consisting solely of the BE steps. -/
theorem explicit_two_sided_mesh {T κ : ℝ} (hT : 0 < T) (hκ : 4 ≤ κ) (N : ℕ) :
    TwoSidedMesh N (gridNode T κ N) T (gridTau T κ N) (gridExponent κ)
      (Real.exp 1*κ*(T^(1/κ)/T)) ((1+Real.exp 1)^2) (Real.exp 1/2) 2
      (((T/2)^(1/κ)/T)/2) (κ*(T^(1/κ)/T)) (T/(T/2)^(1/κ)) := by
  let t := gridNode T κ N
  let τ := gridTau T κ N
  let α := gridExponent κ
  have kp : 0 < κ := by linarith
  have k2 : 2 ≤ κ := by linarith
  obtain ⟨taupos,equal,_,mesh⟩ := (explicit_mesh_for_time_estimates hT hκ).choose_spec.2 N
  have root := grid_delta_root_scaling hT k2 N
  have ex : 1-α=1/κ := by dsimp [α,gridExponent]; ring
  refine ⟨mesh,taupos,equal,?_,?_,?_,?_⟩
  · have bd := grid_steps_monotone hT (by linarith : 1 < κ) N (Nat.zero_le (N+1))
    simpa only [gridStep,gridNode,sub_zero] using bd
  · change (t 1)^(1-α) ≤ _
    rw [ex]; exact root.2
  · have power := Real.rpow_le_rpow (grid_positive hT kp N).le
      (mesh.increasing.monotone (by decide : 1 ≤ 2)) (by positivity : 0 ≤ 1/κ)
    have bound := root.1.trans power
    change (T/2)^(1/κ)/T*τ ≤ (t 2)^(1/κ) at bound
    change τ ≤ _*(t 2)^(1-α)
    rw [ex,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    rw [div_mul_eq_mul_div,div_le_iff₀ hT] at bound
    linarith only [bound]
  · intro i _
    apply le_trans _ (grid_local_scaling hT k2 N i).1
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.rpow_le_rpow (sigma_pos mesh i).le ((min_le_right _ _).trans
      (mesh.increasing.monotone (by omega))) (by linarith [(grid_exponent_closed hκ).1])

/-- Startup, residual and counting budgets on each prefix of a two-sided
graded mesh. The constant depends only on the geometry and defect constant
`C`, and the startup estimate uses its own node. -/
theorem graded_localized_budgets {T α G D R P g V S C : ℝ} (hT : 0 < T)
    (ar : 3/4 < α ∧ α < 1) (hG : 0 ≤ G) (hg : 0 < g) (hC : 0 ≤ C) :
    ∃ M ≥ 0, ∀ (N : ℕ) (t : ℕ → ℝ) (τ : ℝ) (ρ : ℕ → ℝ),
      let μ := 2*α-3/2
      TwoSidedMesh N t T τ α G D R P g V S →
      (∀ i < N, 0 ≤ ρ i ∧ ρ i ≤ C*(regK t i/sigmaOld t i)^2) →
      τ ≤ 1 → t 1 ≤ M*τ^4*(min 1 (t 1))^(4*α-3) ∧
      ∀ j ≤ N, (∑ i ∈ Finset.range j, regK t i*(ρ i)^2) ≤ M*τ^4*(min 1 (t (j+2)))^(4*α-3) ∧
        (∑ i ∈ Finset.range j, ρ i) ≤ M ∧
        τ^2*(∑ i ∈ Finset.range j, ((sigmaOld t i)^(μ-1/4)+(sigmaOld t i)^μ)) ≤ M*τ := by

  let μ := 2*α-3/2
  let p := 4*α-3
  let L := max D T
  let A := C^2*(G*L)^4/p*(max 1 T)^p
  let B := C*G*L^2*S/(1-α)
  let count := fun q : ℝ => L^(α-q)/g*(∫ x in (0:ℝ)..T,x^(q-α))
  let M := max (V^4) (max A (max B (count (μ-1/4)+count μ)))
  have a0 : 0 ≤ α := by linarith [ar.1]
  refine ⟨M,(by exact (show 0 ≤ V^4 by positivity).trans (le_max_left _ _)),?_⟩
  intro N t τ ρ _ mesh point small
  have delta : 0 < t 1 := by rw [← mesh.zero]; exact mesh.increasing (by decide)
  have dsmall := mesh.start_le.trans small
  have p1 : (1-α)*(4:ℕ)+p=1 := by dsimp [p]; ring
  have first : t 1 ≤ V^4*τ^4*(min 1 (t 1))^p := by
    rw [min_eq_right dsmall]
    have eqn : ((t 1)^(1-α))^4*(t 1)^p=t 1 := by
      rw [← Real.rpow_natCast,← Real.rpow_mul delta.le,← Real.rpow_add delta,p1,Real.rpow_one]
    conv_lhs => rw [← eqn]
    rw [← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.rpow_nonneg delta.le _) mesh.start_upper 4)
      (Real.rpow_nonneg delta.le _)
  refine ⟨first.trans (by gcongr; exact le_max_left _ _),?_⟩
  intro j hj
  have loc := localized_mesh_budget mesh.toMeshBounds (sq_nonneg C) hG mesh.tau_pos.le ar.1 (ρ := ρ)
    (fun i hi => by
      have sq := pow_le_pow_left₀ (point i hi).1 (point i hi).2 2
      convert sq using 1; ring) j hj
  have un := unweighted_mesh_budget mesh.toMeshBounds hC hG mesh.tau_pos.le a0 ar.2 hT mesh.start_lower
    (fun i hi => (point i hi).2) j hj
  have cnt (q : ℝ) (h1 : q ≤ α) (h2 : -1 < q-α) :=
    mesh_counting_budget mesh.toMeshBounds hg h1 h2 hT mesh.tau_pos.le mesh.lower j hj
  have c1 := cnt (μ-1/4) (by dsimp [μ]; linarith [ar.2]) (by dsimp [μ]; linarith [ar.1])
  have c2 := cnt μ (by dsimp [μ]; linarith [ar.2]) (by dsimp [μ]; linarith [ar.1])
  have aM : A ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have bM : B ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have cM : count (μ-1/4)+count μ ≤ M :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨loc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right aM (by positivity))
    (Real.rpow_nonneg (le_min zero_le_one ((sigma_pos mesh.toMeshBounds (j+1)).le.trans (min_le_right _ _))) _)),
    un.trans bM,?_⟩
  rw [Finset.sum_add_distrib,mul_add]
  exact (add_le_add c1 c2).trans ((add_mul _ _ τ) ▸ mul_le_mul_of_nonneg_right cM mesh.tau_pos.le)

/-- Convert the counting estimate with the older-node weight to the
endpoint scale of the localized joint estimate. Node comparability
controls the two-node shift, including across time one. -/
theorem endpoint_counting {N t T τ α G D R P} (mesh : MeshBounds N t T τ α G D R P)
    {μ M : ℝ} (hm : 0 ≤ μ) (hT : 0 < T) (j : ℕ) (hj : j ≤ N)
    (count : τ^2*(∑ i ∈ Finset.range j, ((sigmaOld t i)^(μ-1/4)+(sigmaOld t i)^μ)) ≤ M*τ) :
    ∑ i ∈ Finset.range j, τ^2*((min 1 (t (i+3)))^μ*(1+weightAt t i)) ≤
      ((max D T)^μ*M)*τ := by
  have hp : 0 < max D T := hT.trans_le (le_max_right _ _)
  have each i (hi : i ∈ Finset.range j) : (min 1 (t (i+3)))^μ*(1+weightAt t i) ≤
      (max D T)^μ*((sigmaOld t i)^(μ-1/4)+(sigmaOld t i)^μ) := by
    have n := (Finset.mem_range.mp hi).trans_le hj
    have old := sigma_pos mesh i
    have top : t (i+3) ≤ T := by rw [← mesh.endTime]; exact mesh.increasing.monotone (by omega)
    have comp := sigma_comparison (old.le.trans (min_le_right _ _)) (mesh.nodes i n) top
    have p := Real.rpow_le_rpow (sigma_pos mesh (i+2)).le ((min_le_right _ _).trans comp) hm
    change (min 1 (t (i+3)))^μ ≤ (max D T*sigmaOld t i)^μ at p
    rw [Real.mul_rpow hp.le old.le] at p
    have wid : weightAt t i=(sigmaOld t i)^(-(1/4:ℝ)) := by
      rw [weightAt,Real.sqrt_eq_rpow,one_div,← Real.rpow_neg_one,Real.sqrt_eq_rpow,
        ← Real.rpow_mul old.le,← Real.rpow_mul old.le]
      congr 1; norm_num
    have rhs := mul_le_mul_of_nonneg_right p (add_nonneg zero_le_one (Real.sqrt_nonneg _ :
      0 ≤ weightAt t i))
    apply rhs.trans_eq
    change (max D T)^μ*(sigmaOld t i)^μ*(1+weightAt t i)=_
    rw [wid,sub_eq_add_neg,Real.rpow_add old]
    ring
  rw [← Finset.mul_sum]
  have sum := Finset.sum_le_sum each
  rw [← Finset.mul_sum] at sum
  have s := mul_le_mul_of_nonneg_left sum (sq_nonneg τ)
  have c := mul_le_mul_of_nonneg_left count (Real.rpow_nonneg hp.le μ)
  linarith only [s,c]

end CNSAV
