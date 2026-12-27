import CNSAV.ODETests

namespace CNSAV
open Set
open scoped RealInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Uniform Appendix estimate in energy variables. C controls spatial
convection estimates only: the diagonal L² bound, the symmetric L²
linearization, the two Hölder terms for b(v,u,v), and the H¹-dual
diagonal bound. These hypotheses concern arbitrary spatial vectors, not
the time derivatives or norms of the semidiscrete solution. The final
two bounds are the weighted gradient integrals used at critical grading. -/
theorem semidiscrete_smoothing_with_integrals {T C L : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C) (hL : 0 ≤ L) :
    ∃ M ≥ 1, ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (A : V →L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] V)
      (w y η ξ : ℝ → V), let g := fun v => ⟪A v,v⟫
      (∀ v u, ⟪A v,u⟫=⟪v,A u⟫) → (∀ v, 0 ≤ g v) → (∀ u v, ⟪B u v,v⟫=0) →
      (∀ v, ‖B v v‖^2 ≤ C*‖v‖*g v*‖A v‖) →
      (∀ u v, ‖B u v+B v u‖^2 ≤ C*g u*Real.sqrt (g v)*‖A v‖) →
      (∀ u v, |⟪B v u,v⟫| ≤ C*Real.sqrt (g u)*
        (‖v‖*Real.sqrt (g v)+Real.sqrt ‖v‖*(Real.sqrt (Real.sqrt (g v)))^3)) →
      (∀ u v, |⟪B u u,v⟫| ≤ Real.sqrt (C*(‖u‖*(Real.sqrt (g u))^3+‖u‖^2*g u))*Real.sqrt (g v)) →
      (∀ t, HasDerivAt w (y t) t) → (∀ t, HasDerivAt y (η t) t) →
      (∀ t, HasDerivAt η (ξ t) t) → Continuous ξ → (∀ t,y t+A (w t)+B (w t) (w t)=0) →
      ‖w 0‖^2 ≤ L → g (w 0) ≤ L →
      ∀ t ∈ Icc 0 T, g (w t) ≤ M ∧ t*‖A (w t)‖^2 ≤ M ∧ t*‖y t‖^2 ≤ M ∧
        t^2*g (y t) ≤ M ∧ t^4*g (η t) ≤ M ∧ (∫ x in (0:ℝ)..t,x*g (y x)) ≤ M ∧ (∫ x in (0:ℝ)..t,x^3*g (η x)) ≤ M := by
  obtain ⟨H,hH,base⟩ := ode_base (T := T) (K := C) hL
  let P := C*(1+H)
  let K := max (2*P^2+128*P^4) (max (C*H) C)
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have cK : C ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨D,d1,smoothing⟩ := ode_smoothing_with_integrals hT (hC.trans cK) hH
  let Z := C*(1+L)*H
  let M := max H (max D (4*D+4*Z^2*T))
  have dM : D ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨M,d1.trans dM,?_⟩
  intro V normV innerV A B w y η ξ
  dsimp only
  intro symm pos skew diag lin cross dual hw hy hη cξ ode e₀ g₀
  let g := fun v => ⟪A v,v⟫
  have cy := continuous_iff_continuousAt.mpr (fun x => (hy x).continuousAt)
  have start := base A B w y symm pos (fun v => skew v v) hw cy ode diag e₀ g₀
  let Dn := fun t => Real.sqrt (C*(‖y t‖*(Real.sqrt (g (y t)))^3+‖y t‖^2*g (y t)))
  have bounds := smoothing A B w y η ξ Dn symm pos skew hw hy hη cξ
    (by dsimp [Dn,g]; fun_prop) ode (fun t ht => (start t ht).2.2.2)
  have result := bounds (fun t ht v => by
      have gw := (start t ht).2.1
      have root : Real.sqrt (g (w t)) ≤ 1+H := by
        apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
        rw [Real.sq_sqrt (pos _)]; nlinarith [sq_nonneg H]
      have hr := mul_le_mul_of_nonneg_left root hC
      have raw : |⟪B v (w t),v⟫| ≤ P*‖v‖*Real.sqrt (g v)+P*Real.sqrt ‖v‖*(Real.sqrt (Real.sqrt (g v)))^3 := by
        have hv : 0 ≤ ‖v‖*Real.sqrt (g v)+Real.sqrt ‖v‖*(Real.sqrt (Real.sqrt (g v)))^3 := by positivity
        exact (cross (w t) v).trans ((mul_le_mul_of_nonneg_right hr hv).trans_eq (by dsimp [P]; ring))
      have hh := linear_energy_absorption (norm_nonneg v) (Real.sqrt_nonneg (g v)) raw
      rw [Real.sq_sqrt (pos v)] at hh
      exact hh.trans (add_le_add_left (mul_le_mul_of_nonneg_right
        (show 2*P^2+128*P^4 ≤ K from le_max_left _ _) (sq_nonneg ‖v‖)) _))
    (fun t ht v => by
      have h := lin (w t) v
      have z : C*⟪A (w t),w t⟫ ≤ K := (mul_le_mul_of_nonneg_left (start t ht).2.1 hC).trans
        ((le_max_left (C*H) C).trans (le_max_right _ _))
      nlinarith [mul_le_mul_of_nonneg_right z (mul_nonneg (Real.sqrt_nonneg ⟪A v,v⟫) (norm_nonneg (A v)))])
    (fun t _ v => dual (y t) v)
    (fun t _ => by
      have hz : 0 ≤ ‖y t‖*(Real.sqrt (g (y t)))^3+‖y t‖^2*g (y t) :=
        add_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (pos _))
      dsimp only [Dn]; rw [Real.sq_sqrt (mul_nonneg hC hz)]
      exact mul_le_mul_of_nonneg_right cK hz)
    (fun t _ => (diag (y t)).trans (by
      nlinarith [mul_le_mul_of_nonneg_right cK
        (mul_nonneg (mul_nonneg (norm_nonneg (y t)) (pos (y t))) (norm_nonneg (A (y t))))]))
  intro t ht
  obtain ⟨yb,hyb,_,hηb,iy,iη⟩ := result t ht
  have eg := start t ht
  have wbd : ‖w t‖ ≤ 1+L := by nlinarith [eg.1,sq_nonneg (‖w t‖-1)]
  have pbd : C*‖w t‖*g (w t) ≤ Z := by
    have hh := mul_le_mul wbd eg.2.1 (pos _) (by positivity)
    dsimp [Z,g]; nlinarith [mul_le_mul_of_nonneg_left hh hC]
  have load := (diag (w t)).trans (mul_le_mul_of_nonneg_right pbd (norm_nonneg (A (w t))))
  have eq : A (w t) = -(y t+B (w t) (w t)) := by
    rw [eq_neg_iff_add_eq_zero,← add_assoc,add_comm (A (w t)) (y t)]; exact ode t
  have tr : ‖A (w t)‖ ≤ ‖y t‖+‖B (w t) (w t)‖ := by rw [eq,norm_neg]; apply norm_add_le
  have ab : ‖A (w t)‖^2 ≤ 4*‖y t‖^2+4*Z^2 := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) tr 2,
      sq_nonneg (‖y t‖-‖B (w t) (w t)‖),sq_nonneg (‖A (w t)‖-2*Z)]
  refine ⟨eg.2.1.trans (le_max_left _ _),?_,yb.trans dM,hyb.trans dM,hηb.trans dM,iy.trans dM,iη.trans dM⟩
  apply le_trans _ ((le_max_right D (4*D+4*Z^2*T)).trans (le_max_right H _))
  nlinarith [mul_le_mul_of_nonneg_left ab ht.1,mul_le_mul_of_nonneg_left ht.2 (sq_nonneg Z)]

/-- Pointwise regularity of the semidiscrete trajectory. -/
theorem semidiscrete_smoothing {T C L : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C) (hL : 0 ≤ L) :
    ∃ M ≥ 1, ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (A : V →L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] V)
      (w y η ξ : ℝ → V), let g := fun v => ⟪A v,v⟫
      (∀ v u, ⟪A v,u⟫=⟪v,A u⟫) → (∀ v, 0 ≤ g v) → (∀ u v, ⟪B u v,v⟫=0) →
      (∀ v, ‖B v v‖^2 ≤ C*‖v‖*g v*‖A v‖) →
      (∀ u v, ‖B u v+B v u‖^2 ≤ C*g u*Real.sqrt (g v)*‖A v‖) →
      (∀ u v, |⟪B v u,v⟫| ≤ C*Real.sqrt (g u)*
        (‖v‖*Real.sqrt (g v)+Real.sqrt ‖v‖*(Real.sqrt (Real.sqrt (g v)))^3)) →
      (∀ u v, |⟪B u u,v⟫| ≤ Real.sqrt (C*(‖u‖*(Real.sqrt (g u))^3+‖u‖^2*g u))*Real.sqrt (g v)) →
      (∀ t, HasDerivAt w (y t) t) → (∀ t, HasDerivAt y (η t) t) →
      (∀ t, HasDerivAt η (ξ t) t) → Continuous ξ → (∀ t,y t+A (w t)+B (w t) (w t)=0) →
      ‖w 0‖^2 ≤ L → g (w 0) ≤ L →
      ∀ t ∈ Icc 0 T, g (w t) ≤ M ∧ t*‖A (w t)‖^2 ≤ M ∧ t*‖y t‖^2 ≤ M ∧
        t^2*g (y t) ≤ M ∧ t^4*g (η t) ≤ M := by
  obtain ⟨M,hM,bounds⟩ := semidiscrete_smoothing_with_integrals hT hC hL
  refine ⟨M,hM,?_⟩
  intro V _ _ A B w y η ξ g symm pos skew diag lin cross dual hw hy hη cξ ode e₀ g₀ t ht
  obtain ⟨a₁,a₂,a₃,a₄,a₅,_,_⟩ := bounds A B w y η ξ symm pos skew diag lin cross dual hw hy hη cξ ode e₀ g₀ t ht
  exact ⟨a₁,a₂,a₃,a₄,a₅⟩

end CNSAV
