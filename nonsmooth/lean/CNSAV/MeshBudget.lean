import CNSAV.Sampled

namespace CNSAV
open Set MeasureTheory
open scoped BigOperators

/-- The mesh hypotheses needed on the regular part, in original paper
indices. P and D are the step and node comparability constants. G absorbs
the fixed factor T^(-α). -/
structure MeshBounds (N : ℕ) (t : ℕ → ℝ) (T τ α G D R P : ℝ) : Prop where
  zero : t 0=0
  endTime : t (N+2)=T
  increasing : StrictMono t
  grade : ∀ i < N,regK t i ≤ G*τ*(t (i+2))^α
  nodes : ∀ i < N,t (i+3) ≤ D*t (i+1)
  ratio : ∀ i < N,regRatio t i/2 ≤ R
  patch : ∀ i < N,t (i+3)-t (i+1) ≤ P*regK t i

noncomputable def sigmaOld (t : ℕ → ℝ) (i : ℕ) := min 1 (t (i+1))

theorem sigma_pos {N t T τ α G D R P} (mesh : MeshBounds N t T τ α G D R P) (i : ℕ) :
    0 < sigmaOld t i := by
  have hp := mesh.increasing (Nat.zero_lt_succ i)
  rw [mesh.zero] at hp
  exact lt_min zero_lt_one hp

/-- Extract bounds for w,w',w'' on the *whole two-step interval*
from the four-layer estimates; constants are independent of the step. -/
theorem patch_smoothing {H : Type*} [NormedAddCommGroup H] (w y η : ℝ → H)
    {c b M : ℝ} (hc : 0 < c) (hM : 0 ≤ M)
    (energy : ∀ x ∈ Icc c b, ‖w x‖^2 ≤ M ∧ x^2*‖y x‖^2 ≤ M ∧ x^4*‖η x‖^2 ≤ M) :
    ∀ x ∈ Icc c b, ‖w x‖ ≤ Real.sqrt M ∧ ‖y x‖ ≤ Real.sqrt M*(1/min 1 c) ∧
      ‖η x‖ ≤ Real.sqrt M*(1/min 1 c)^2 := by
  intro x hx
  let d := min 1 c
  have hd : 0 < d := lt_min zero_lt_one hc
  have dx : d ≤ x := (min_le_right _ _).trans hx.1
  obtain ⟨hw,hy,hη⟩ := energy x hx
  have one : d*‖y x‖ ≤ Real.sqrt M := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [mul_pow,Real.sq_sqrt hM]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd.le dx 2) (sq_nonneg _)).trans hy
  have two : d^2*‖η x‖ ≤ Real.sqrt M := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [mul_pow,Real.sq_sqrt hM,show (d^2)^2=d^4 by ring]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd.le dx 4) (sq_nonneg _)).trans hη
  refine ⟨(Real.le_sqrt (norm_nonneg _) hM).mpr hw,?_,?_⟩
  · change ‖y x‖ ≤ Real.sqrt M*(1/d)
    rw [one_div,← div_eq_mul_inv,le_div_iff₀ hd]; linarith
  · change ‖η x‖ ≤ Real.sqrt M*(1/d)^2
    rw [one_div,inv_pow,← div_eq_mul_inv,le_div_iff₀ (pow_pos hd 2)]; linarith

/-- On every prefix of the Crank–Nicolson steps, node comparability
controls the accumulated weight with coefficient `K`. This estimate
also holds at critical grading and does not use a residual estimate. -/
theorem mesh_gronwall_budget {N t T τ α G D R P} (mesh : MeshBounds N t T τ α G D R P)
    (K : ℝ) (hT : 0 < T) (j : ℕ) (hj : j ≤ N) :
    (∑ i ∈ Finset.range j,regK t i*(1+K^2/Real.sqrt (sigmaOld t i))) ≤
      (1+K^2*Real.sqrt (max D T))*(∫ x in (0:ℝ)..T,1+x^(-(1/2:ℝ))) := by
  let a := fun i : ℕ => t (i+2)
  have mono : Monotone a := fun _ _ hij => mesh.increasing.monotone (by omega)
  have top : a j ≤ T := by rw [← mesh.endTime]; exact mesh.increasing.monotone (by omega)
  have pos (i : ℕ) : 0 < t (i+1) := by rw [← mesh.zero]; exact mesh.increasing (by omega)
  have comp i (hi : i ∈ Finset.Ico 0 j) : a (i+1) ≤ max D T*sigmaOld t i := by
    have ij := (Finset.mem_Ico.mp hi).2
    exact sigma_comparison (pos i).le (mesh.nodes i (ij.trans_le hj))
      ((mono (Nat.succ_le_of_lt ij)).trans top)
  have bound := gronwall_weight_budget a (sigmaOld t) 0 j (Nat.zero_le j)
    (C := K) (hT.trans_le (le_max_right D T)) (pos 1).le top mono
    (fun i _ => sigma_pos mesh i) (fun i _ => pos (i+1)) comp
  simpa only [Nat.Ico_zero_eq_range] using bound

/-- The residual and Gronwall budgets hold simultaneously on every
prefix; only local residual bounds and the stated mesh geometry enter. -/
theorem mesh_budgets {N t T τ α G D R P} (mesh : MeshBounds N t T τ α G D R P)
    (ρ : ℕ → ℝ) (C K : ℝ) (hC : 0 ≤ C) (hG : 0 ≤ G) (hτ : 0 ≤ τ)
    (hα : 3/4 < α) (hT : 0 < T)
    (local_bound : ∀ i < N,(ρ i)^2 ≤ C*(regK t i/sigmaOld t i)^4) :
    let L := max D T
    let Rtot := C*(G*L)^4*(∫ x in (0:ℝ)..T,x^(4*α-4))
    let Atot := (1+K^2*Real.sqrt L)*(∫ x in (0:ℝ)..T,1+x^(-(1/2:ℝ)))
    ∀ j ≤ N, (∑ i ∈ Finset.range j,regK t i*ρ i^2) ≤ Rtot*τ^4 ∧
      (∑ i ∈ Finset.range j,regK t i*(1+K^2/Real.sqrt (sigmaOld t i))) ≤ Atot := by
  intro L Rtot Atot j hj
  let a := fun i => t (i+2)
  have mono : Monotone a := fun i j hij => mesh.increasing.monotone (by omega)
  have top : a j ≤ T := by rw [← mesh.endTime]; exact mesh.increasing.monotone (by omega)
  have pos (i : ℕ) : 0 < t (i+1) := by rw [← mesh.zero]; exact mesh.increasing (by omega)
  have p : 0 ≤ a 0 := (pos 1).le
  have p' (i : ℕ) : 0 < a i := pos (i+1)
  have endbd i (hi : i ∈ Finset.Ico 0 j) : a (i+1) ≤ L*sigmaOld t i := by
    have ij := (Finset.mem_Ico.mp hi).2
    have tt := (mono (Nat.succ_le_of_lt ij)).trans top
    exact sigma_comparison (pos i).le (mesh.nodes i (by omega)) tt
  have h := graded_residual_budget a ρ (sigmaOld t) 0 j (Nat.zero_le _) hα hτ hG hC p top mono
    (fun i _ => sigma_pos mesh i) (fun i _ => p' i)
    (fun i hi => mesh.grade i ((Finset.mem_Ico.mp hi).2.trans_le hj)) endbd
    (fun i hi => local_bound i ((Finset.mem_Ico.mp hi).2.trans_le hj))
  exact ⟨by simpa only [Nat.Ico_zero_eq_range] using h, mesh_gronwall_budget mesh K hT j hj⟩

end CNSAV
