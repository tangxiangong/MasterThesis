import CNSAV.SpatialAssembly

namespace CNSAV
open scoped RealInnerProductSpace

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

theorem convection_mixed_energy (J : H ≃L[ℝ] V) (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H)
    (l4 g4 : V → ℝ) (linf : Seminorm ℝ V) (adv div : V → V → V → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (norms : SpatialNorms J l4 g4 linf C)
    (holder : AdvectivePairings (energyNorm J) l4 g4 linf adv div)
    (skew : ∀ a v z,convectionForm J b a v z=(adv a v z-adv a z v)/2)
    (u v : V) :
    |⟪convectionOperator J b v u,v⟫| ≤ C^2*energyNorm J u*
      (‖v‖*energyNorm J v+Real.sqrt ‖v‖*(Real.sqrt (energyNorm J v))^3) := by
  let e := energyNorm J
  have en x : 0 ≤ e x := norm_nonneg _
  have s := norms.ladyzhenskaya v
  rw [Real.sqrt_mul (norm_nonneg _)] at s
  have sq := pow_le_pow_left₀ (norms.l4_nonneg v) s 2
  rw [mul_pow,mul_pow,Real.sq_sqrt (norm_nonneg v),Real.sq_sqrt (en v)] at sq
  have x := abs_sub (adv v u v) (adv v v u)
  rw [convection_pairing,skew,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  change |adv v u v-adv v v u|/2 ≤ C^2*e u*(‖v‖*e v+Real.sqrt ‖v‖*(Real.sqrt (e v))^3)
  have u₄ := norms.embed u
  have t := mul_le_mul s u₄ (norms.l4_nonneg u) (by positivity)
  nlinarith only [x,abs_nonneg (adv v u v),abs_nonneg (adv v v u),holder.l4_l2_l4 v u v,
    holder.l4_l2_l4 v v u,mul_le_mul_of_nonneg_right sq (en u),
    mul_le_mul_of_nonneg_right t (en v),
    congrArg (fun r => C^2*e u*Real.sqrt ‖v‖*Real.sqrt (e v)*r) (Real.sq_sqrt (en v))]

theorem convection_dual_energy (J : H ≃L[ℝ] V) (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H)
    (l4 g4 : V → ℝ) (linf : Seminorm ℝ V) (adv div : V → V → V → ℝ) {C : ℝ}
    (hC : 1 ≤ C) (norms : SpatialNorms J l4 g4 linf C)
    (holder : AdvectivePairings (energyNorm J) l4 g4 linf adv div)
    (skew : ∀ a v z,convectionForm J b a v z=(adv a v z-adv a z v)/2)
    (u v : V) :
    |⟪convectionOperator J b u u,v⟫|^2 ≤ (2*C^4)*
      (‖u‖*(energyNorm J u)^3+‖u‖^2*(energyNorm J u)^2)*(energyNorm J v)^2 := by
  let e := energyNorm J
  have en x : 0 ≤ e x := norm_nonneg _
  have c0 := zero_le_one.trans hC
  have u₄ := norms.ladyzhenskaya u
  have hp := pow_le_pow_left₀ (norms.l4_nonneg u) u₄ 2
  rw [mul_pow,Real.sq_sqrt (mul_nonneg (norm_nonneg u) (en u))] at hp
  have K := mul_le_mul u₄ (norms.embed v) (norms.l4_nonneg v) (by positivity)
  rw [convection_pairing,skew,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  let a := Real.sqrt (‖u‖*e u)*e u
  let d := ‖u‖*e u
  have high : |adv u u v-adv u v u|/2 ≤ C^2*(a+d)*e v := by
    dsimp [a,d]
    nlinarith only [abs_sub (adv u u v) (adv u v u),abs_nonneg (adv u u v),abs_nonneg (adv u v u),
      holder.l4_l2_l4 u u v,holder.l4_l2_l4 u v u,
      mul_le_mul_of_nonneg_right K (en u),mul_le_mul_of_nonneg_right hp (en v)]
  have normp : 0 ≤ |adv u u v-adv u v u|/2 := div_nonneg (abs_nonneg _) (by norm_num)
  have s := pow_le_pow_left₀ normp high 2
  have enSq : a^2=‖u‖*(e u)^3 := by
    dsimp [a]; rw [mul_pow,Real.sq_sqrt (mul_nonneg (norm_nonneg _) (en u))]; ring
  have hs : (a+d)^2 ≤ 2*(‖u‖*(e u)^3+‖u‖^2*(e u)^2) := by
    have dd : d^2=‖u‖^2*(e u)^2 := mul_pow _ _ _
    nlinarith only [sq_nonneg (a-d),enSq,dd]
  have m := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ C^4*(e v)^2)
  linarith only [s,m]

set_option maxHeartbeats 1200000 in
/-- Uniform spatial controls required by the full Galerkin theorem.
All convection estimates are derived from the elementary pairings and
the Poincaré, interpolation and Stokes estimates in SpatialNorms. -/
theorem spatial_control_from_pairings (ν C : ℝ) (hν : 0 < ν) (hc : 1 ≤ C) :
    ∃ K ≥ 0, ∀ {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      (J : H ≃L[ℝ] V) (b : H →L[ℝ] H →L[ℝ] StrongDual ℝ H)
      (l4 g4 : V → ℝ) (linf : Seminorm ℝ V) (adv div : V → V → V → ℝ),
      SpatialNorms J l4 g4 linf C →
      AdvectivePairings (energyNorm J) l4 g4 linf adv div →
      (∀ a v z,convectionForm J b a v z=(adv a v z-adv a z v)/2) →
      SpatialControl J b ν K := by
  let s := Real.sqrt ν
  let p := Real.sqrt s
  let L := 2*C^2
  let Kdiag := L^2/ν^2
  let Ksym := 4*L^2*C/(ν^2*s)
  let Kenergy := C^2/ν+C^2/(s*p^3)
  let Kdual := 2*C^4/(ν*s^3)+2*C^4/ν^2
  let Klinear := 2*(C+1)*C/s
  let K := C+C^2+Kdiag+Ksym+Kenergy+Kdual+Klinear
  have c0 := zero_le_one.trans hc
  have s0 : 0 < s := Real.sqrt_pos.mpr hν
  have p0 : 0 < p := Real.sqrt_pos.mpr s0
  have d0 : 0 ≤ Kdiag := by dsimp [Kdiag]; positivity
  have sy0 : 0 ≤ Ksym := by dsimp [Ksym]; positivity
  have en0 : 0 ≤ Kenergy := by dsimp [Kenergy]; positivity
  have du0 : 0 ≤ Kdual := by dsimp [Kdual]; positivity
  have l0 : 0 ≤ Klinear := by dsimp [Klinear]; positivity
  have k0 : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨K,k0,?_⟩
  intro H V _ _ _ _ _ _ J b l4 g4 linf adv div norms holder skew
  let e := energyNorm J
  let A := stokesOperator J
  let B := convectionOperator J b
  have e0 v : 0 ≤ e v := norm_nonneg _
  have mass v : ‖ν • A v‖=ν*‖A v‖ := by rw [norm_smul,Real.norm_of_nonneg hν.le]
  have stiff v : ⟪ν • A v,v⟫=ν*(e v)^2 := by rw [real_inner_smul_left,stokesOperator_energy]; rfl
  have root v : Real.sqrt ⟪ν • A v,v⟫=s*e v := by
    rw [stiff,Real.sqrt_mul hν.le,Real.sqrt_sq (e0 v)]
  have root₂ v : Real.sqrt (Real.sqrt ⟪ν • A v,v⟫)=p*Real.sqrt (e v) := by
    rw [root,Real.sqrt_mul s0.le]
  have raw := convection_strong_from_holder J b l4 g4 linf adv div hc norms holder skew
  have leK : C ≤ K ∧ C^2 ≤ K ∧ Kdiag ≤ K ∧ Ksym ≤ K ∧ Kenergy ≤ K ∧ Kdual ≤ K ∧ Klinear ≤ K := by
    dsimp only [K]; exact ⟨by linarith [sq_nonneg C],by linarith,
     by linarith [sq_nonneg C],by linarith [sq_nonneg C],by linarith [sq_nonneg C],
     by linarith [sq_nonneg C],by linarith [sq_nonneg C]⟩
  obtain ⟨kc,kc₂,kd,ks,ke,ku,kl⟩ := leK
  constructor
  · intro z
    have h := (norms.poincare (J z)).trans (mul_le_mul_of_nonneg_right kc (e0 _))
    simpa only [e,energyNorm,ContinuousLinearEquiv.symm_apply_apply] using h
  · intro u v
    have hh := skew (J u) (J v) (J v)
    simpa [convectionForm] using hh
  · intro u v
    apply (b u v).opNorm_le_bound (by positivity : 0 ≤ K*‖u‖*‖v‖)
    intro z
    have h := b111_from_holder adv e l4 c0 e0 norms.l4_nonneg norms.embed holder.l4_l2_l4
      (J u) (J v) (J z)
    rw [← skew] at h
    have r := mul_le_mul_of_nonneg_right kc₂ (by positivity : 0 ≤ ‖u‖*‖v‖*‖z‖)
    have q : ‖b u v z‖ ≤ C^2*‖u‖*‖v‖*‖z‖ := by simpa [convectionForm,e,energyNorm,Real.norm_eq_abs] using h
    linarith only [r,q]
  · intro v
    change ‖B v v‖^2 ≤ K*‖v‖*⟪ν • A v,v⟫*‖ν • A v‖
    have h := raw v v
    rw [Real.sqrt_mul (norm_nonneg v)] at h
    have h' : ‖B v v‖ ≤ L*Real.sqrt ‖v‖*(e v)*Real.sqrt ‖A v‖ := by
      change ‖B v v‖+‖B v v‖ ≤ _ at h
      nlinarith only [h,congrArg (fun r => L*Real.sqrt ‖v‖*Real.sqrt ‖A v‖*r) (Real.sq_sqrt (e0 v))]
    have sq := pow_le_pow_left₀ (norm_nonneg _) h' 2
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (norm_nonneg v),Real.sq_sqrt (norm_nonneg _)] at sq
    have coeff := (div_le_iff₀ (pow_pos hν 2)).mp kd
    rw [mass,stiff]
    nlinarith only [sq,mul_le_mul_of_nonneg_right coeff (by positivity : 0 ≤ ‖v‖*(e v)^2*‖A v‖)]
  · intro u v
    change ‖B u v+B v u‖^2 ≤ K*⟪ν • A u,u⟫*Real.sqrt ⟪ν • A v,v⟫*‖ν • A v‖
    have strong := (norm_add_le (B u v) (B v u)).trans (raw u v)
    have h := linearized_from_strong (L := L) hc (by dsimp [L]; positivity) (e0 u) (e0 v) (norm_nonneg (A v))
      (norm_nonneg _) (norms.poincare u) (norms.poincare v) (norm_nonneg u) strong
    have coeff := (div_le_iff₀ (mul_pos (pow_pos hν 2) s0)).mp ks
    rw [mass,root,stiff]
    nlinarith only [h,mul_le_mul_of_nonneg_right coeff (by have := e0 v; positivity : 0 ≤ (e u)^2*e v*‖A v‖)]
  · intro u v
    change |⟪B v u,v⟫| ≤ K*Real.sqrt ⟪ν • A u,u⟫*
      (‖v‖*Real.sqrt ⟪ν • A v,v⟫+Real.sqrt ‖v‖*(Real.sqrt (Real.sqrt ⟪ν • A v,v⟫))^3)
    rw [root₂,root,root]
    have c₁ : C^2 ≤ K*ν := by
      apply (div_le_iff₀ hν).mp
      exact (le_add_of_nonneg_right (div_nonneg (sq_nonneg C) (mul_nonneg s0.le (pow_nonneg p0.le 3)))).trans ke
    have c₂ : C^2 ≤ K*(s*p^3) := by
      apply (div_le_iff₀ (mul_pos s0 (pow_pos p0 3))).mp
      exact (le_add_of_nonneg_left (div_nonneg (sq_nonneg C) hν.le)).trans ke
    have ss : s^2=ν := Real.sq_sqrt hν.le
    have q₁ := mul_le_mul_of_nonneg_right c₁ (by have := e0 u; have := e0 v; positivity : 0 ≤ e u*‖v‖*e v)
    have q₂ := mul_le_mul_of_nonneg_right c₂ (by have := e0 u; positivity : 0 ≤ e u*Real.sqrt ‖v‖*(Real.sqrt (e v))^3)
    have sc := congrArg (fun r => r*K*e u*‖v‖*e v) ss
    have rawE := convection_mixed_energy J b l4 g4 linf adv div c0 norms holder skew u v
    change _ ≤ K*(s*e u)*(‖v‖*(s*e v)+Real.sqrt ‖v‖*(p*Real.sqrt (e v))^3)
    change |⟪B v u,v⟫| ≤ C^2*e u*(‖v‖*e v+Real.sqrt ‖v‖*(Real.sqrt (e v))^3) at rawE
    linarith only [rawE,q₁,q₂,sc]
  · intro u v
    change |⟪B u u,v⟫| ≤ Real.sqrt (K*(‖u‖*(Real.sqrt ⟪ν • A u,u⟫)^3+‖u‖^2*⟪ν • A u,u⟫))*Real.sqrt ⟪ν • A v,v⟫
    rw [root,root,stiff]
    have pos : 0 ≤ K*(‖u‖*(s*e u)^3+‖u‖^2*(ν*(e u)^2)) := by have := e0 u; positivity
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg s0.le (e0 v)))).mp
    rw [mul_pow,Real.sq_sqrt pos,show (s*e v)^2=ν*(e v)^2 by rw [mul_pow,Real.sq_sqrt hν.le]]
    have c₁ : 2*C^4 ≤ K*(ν*s^3) := by
      apply (div_le_iff₀ (mul_pos hν (pow_pos s0 3))).mp
      exact (le_add_of_nonneg_right (div_nonneg (by positivity) (sq_nonneg ν))).trans ku
    have c₂ : 2*C^4 ≤ K*ν^2 := by
      apply (div_le_iff₀ (pow_pos hν 2)).mp
      exact (le_add_of_nonneg_left (div_nonneg (by positivity) (mul_nonneg hν.le (pow_nonneg s0.le 3)))).trans ku
    have q₁ := mul_le_mul_of_nonneg_right c₁ (by have := e0 u; positivity : 0 ≤ ‖u‖*(e u)^3*(e v)^2)
    have q₂ := mul_le_mul_of_nonneg_right c₂ (by positivity : 0 ≤ ‖u‖^2*(e u)^2*(e v)^2)
    have rawD := convection_dual_energy J b l4 g4 linf adv div hc norms holder skew u v
    change |⟪B u u,v⟫|^2 ≤ 2*C^4*(‖u‖*(e u)^3+‖u‖^2*(e u)^2)*(e v)^2 at rawD
    linarith only [q₁,q₂,rawD]
  · intro x d v
    change |convectionForm J b d x v+convectionForm J b x d v| ≤
      K*(Real.sqrt (‖x‖*‖ν • A x‖)+Real.sqrt (e x*‖ν • A x‖))*‖d‖*e v
    rw [skew,skew,mass,mul_left_comm ‖x‖,mul_left_comm (e x),Real.sqrt_mul hν.le,Real.sqrt_mul hν.le]
    have divsym : div x d v=div x v d := by linarith only [holder.parts x d v,holder.parts x v d]
    have hdiv : |div x d v| ≤ 2*g4 x*l4 v*‖d‖ := divsym ▸ holder.div_l4_l4_l2 x v d
    have mix := linear_convection_pairing (norm_nonneg d) (norms.g4_nonneg x) (e0 v)
      (apply_nonneg linf x) c0 (norms.embed v) (holder.parts x d v)
      (holder.l2_l4_l4 d x v) (holder.l2_l2_linf d v x) (holder.linf_l2_l2 x v d) hdiv
    have interp := add_le_add (norms.agmon x) (norms.gradient x)
    have coeff := (div_le_iff₀ s0).mp kl
    have m := mul_le_mul_of_nonneg_right coeff
      (by have := e0 v; positivity : 0 ≤ (Real.sqrt (‖x‖*‖A x‖)+Real.sqrt (e x*‖A x‖))*‖d‖*e v)
    change |(adv d x v-adv d v x)/2+(adv x d v-adv x v d)/2| ≤
      K*(s*Real.sqrt (‖x‖*‖A x‖)+s*Real.sqrt (e x*‖A x‖))*‖d‖*e v
    nlinarith only [mix,m,mul_le_mul_of_nonneg_right interp
      (by have := e0 v; positivity : 0 ≤ 2*(C+1)*‖d‖*e v)]

end CNSAV
