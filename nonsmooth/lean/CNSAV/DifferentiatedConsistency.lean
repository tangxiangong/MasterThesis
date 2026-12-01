import CNSAV.ResidualBudget
import CNSAV.PredictorBounds

/-! Positive-time velocity consistency from the twice-differentiated weak equation. -/
namespace CNSAV
open Set MeasureTheory

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Differentiating the mass-dual evolution for `w` twice identifies its
third derivative `ξ`. On a positive-time patch, the three smoothing
bounds for `w,y,η` control this derivative in the dual norm. -/
theorem weak_third_derivative (J : H ≃L[ℝ] V) (B : H →L[ℝ] H →L[ℝ] StrongDual ℝ H)
    (w y η ξ : ℝ → H) {ν K L inv : ℝ} (hν : 0 ≤ ν) (hL : 0 ≤ L)
    (hw : ∀ t, HasDerivAt w (y t) t) (hy : ∀ t, HasDerivAt y (η t) t)
    (hη : ∀ t, HasDerivAt η (ξ t) t)
    (ode : ∀ t,J (y t)+ν • stokesOperator J (J (w t))+convectionOperator J B (J (w t)) (J (w t))=0)
    (conv : ∀ u v, ‖B u v‖ ≤ L*‖u‖*‖v‖) (t : ℝ)
    (smooth : ‖w t‖ ≤ K ∧ ‖y t‖ ≤ K*inv ∧ ‖η t‖ ≤ K*inv^2) :
    ‖massDual J (J (ξ t))‖ ≤ (ν*K+4*L*K^2)*inv^2 := by
  let I := (massDual J).comp J.toContinuousLinearMap
  let A := ν • innerSL ℝ (E := H)
  have weak : (fun x => I (y x))=fun x => -(A (w x)+B (w x) (w x)) := by
    funext x
    have h := congrArg (massDual J) (ode x)
    simp only [map_add,map_smul,map_zero,mass_stokes_is_stiffness,mass_convection_is_form] at h
    apply eq_neg_of_add_eq_zero_left
    simpa only [← add_assoc] using h
  have first : (fun x => I (η x))=fun x => -(A (y x)+(B (w x) (y x)+B (y x) (w x))) := by
    funext x
    have der := I.hasFDerivAt.comp_hasDerivAt x (hy x)
    change HasDerivAt (fun x => I (y x)) (I (η x)) x at der
    rw [weak] at der
    exact der.unique (((A.hasFDerivAt.comp_hasDerivAt x (hw x)).add
      (B.hasDerivAt_of_bilinear (hw x) (hw x))).neg)
  have der := I.hasFDerivAt.comp_hasDerivAt t (hη t)
  change HasDerivAt (fun x => I (η x)) (I (ξ t)) t at der
  rw [first] at der
  have eq := der.unique (((A.hasFDerivAt.comp_hasDerivAt t (hy t)).add
    (convection_second B w y η (hw t) (hy t))).neg)
  change ‖I (ξ t)‖ ≤ _
  rw [eq,norm_neg]
  apply (norm_add_le _ _).trans
  have st : ‖A (η t)‖ ≤ ν*(K*inv^2) := by
    dsimp [A]; rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hν,innerSL_apply_norm]
    exact mul_le_mul_of_nonneg_left smooth.2.2 hν
  linarith only [st,convection_curvature B (w t) (y t) (η t) K L inv hL conv smooth.1 smooth.2.1 smooth.2.2]

/-- For the stepsize `k=z-a`, estimate the midpoint-derivative defect
in the discrete dual norm by integrating the third derivative along
`[a,z]`. The smoothing estimate is needed only inside that interval. -/
theorem midpoint_derivative_defect (J : H ≃L[ℝ] V) (w y η ξ : ℝ → H) {a z M : ℝ}
    (haz : a < z) (hw : ∀ t, HasDerivAt w (y t) t) (hy : ∀ t, HasDerivAt y (η t) t)
    (hη : ∀ t, HasDerivAt η (ξ t) t) (cξ : Continuous ξ)
    (bound : ∀ x ∈ Icc a z, ‖massDual J (J (ξ x))‖ ≤ M) :
    ‖(1/(z-a)) • massDual J (J (w z-w a))-massDual J (J (y ((a+z)/2)))‖ ≤
      3/2*M*(z-a)^2 := by
  let I := (massDual J).comp J.toContinuousLinearMap
  have integral := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => I (w x)) (f' := fun x => I (y x)) (a := a) (b := z)
    (fun x _ => I.hasFDerivAt.comp_hasDerivAt x (hw x))
    ((I.continuous.comp (continuous_iff_continuousAt.mpr (fun x => (hy x).continuousAt))).intervalIntegrable _ _)
  have mid := midpoint_average (fun x => I (y x)) (fun x => I (η x)) (fun x => I (ξ x))
    haz (fun x => I.hasFDerivAt.comp_hasDerivAt x (hy x))
    (fun x => I.hasFDerivAt.comp_hasDerivAt x (hη x)) (I.continuous.comp cξ) bound
  rw [integral,← map_sub] at mid
  exact mid

/-- A single uniform constant bounds both sampled defects. The velocity
proof evaluates the weak equation at the midpoint and uses its third
derivative only through the dual estimate on the positive-time patch. -/
theorem differentiated_sampled_residual (T ν γ K L G D R P α : ℝ)
    (hν : 0 ≤ ν) (hγ : 0 ≤ γ) (hK : 0 ≤ K) (hL : 0 ≤ L) :
    ∃ C ≥ 0, ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      (N : ℕ) (τ : ℝ) (t : ℕ → ℝ) (J : H ≃L[ℝ] V)
      (B : H →L[ℝ] H →L[ℝ] StrongDual ℝ H) (w y η ξ : ℝ → H),
      MeshBounds N t T τ α G D R P →
      (∀ v,B v v v=0) → (∀ u v,‖B u v‖ ≤ L*‖u‖*‖v‖) →
      (∀ x, HasDerivAt w (y x) x) → (∀ x, HasDerivAt y (η x) x) →
      (∀ x, HasDerivAt η (ξ x) x) → Continuous ξ →
      (∀ x,J (y x)+ν • stokesOperator J (J (w x))+convectionOperator J B (J (w x)) (J (w x))=0) →
      (∀ x ∈ Icc 0 T,‖w x‖^2 ≤ K^2 ∧ x^2*‖y x‖^2 ≤ K^2 ∧ x^4*‖η x‖^2 ≤ K^2) →
      ∀ i < N, residualSize J B w t ν γ i ≤ C*(regK t i/sigmaOld t i)^2 := by
  let Kx := (1+2*R)*K
  let C₃ := 3/2*(ν*K+4*L*K^2)
  let Cv := ν*K+Real.exp (γ*T)*γ^2*(L*Kx^2)+2*L*Kx*((1+R)*K*P^2)
  let Cs := γ^3/2+Real.exp (γ*T)*L*Kx^2*(K+(1+R)*K*P^2)
  refine ⟨max 0 (C₃+Cv+Cs),le_max_left _ _,?_⟩
  intro H _ _ _ V _ _ _ N τ t J B w y η ξ mesh skew conv hw hy hη cξ ode smooth i hi
  let a := t (i+2)
  let z := t (i+3)
  let c := t (i+1)
  let k := z-a
  let m := (a+z)/2
  let inv := 1/sigmaOld t i
  let r := k/(2*(a-c))
  let X := (1+r) • w a-r • w c
  let W := (1/2:ℝ) • (w a+w z)
  let I := (massDual J).comp J.toContinuousLinearMap
  have ca : c < a := mesh.increasing (by omega)
  have az : a < z := mesh.increasing (by omega)
  have c0 : 0 < c := by rw [← mesh.zero]; exact mesh.increasing (by omega)
  have zT : z ≤ T := by rw [← mesh.endTime]; exact mesh.increasing.monotone (by omega)
  have patch := patch_smoothing w y η c0 (sq_nonneg K) (fun x hx => smooth x
    ((Icc_subset_Icc c0.le zT) hx))
  rw [Real.sqrt_sq hK] at patch
  have hm : m ∈ Icc c z := by constructor <;> dsimp [m] <;> linarith
  have sub : Icc a z ⊆ Icc c z := Icc_subset_Icc_left ca.le
  have der := midpoint_derivative_defect J w y η ξ az hw hy hη cξ (fun x hx =>
    weak_third_derivative J B w y η ξ hν hL hw hy hη ode conv x (patch x (sub hx)))
  change ‖(1/k) • I (w z-w a)-I (y m)‖ ≤ _ at der
  have mid := midpoint_endpoints w y η az.le (fun x _ => hw x) (fun x _ => hy x)
    (fun x hx => (patch x (sub hx)).2.2)
  have diff : ‖innerSL ℝ (W-w m)‖ ≤ K*(k*inv)^2 := by
    rw [innerSL_apply_norm]; dsimp only at mid
    convert mid using 1; dsimp [k,inv,sigmaOld,c]; ring
  have rdef : regRatio t i/2=r := by dsimp [regRatio,regK,r,k,z,a,c]; field_simp
  have ratio : r ≤ R := rdef ▸ mesh.ratio i hi
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr az.le) (mul_nonneg (by norm_num) (sub_nonneg.mpr ca.le))
  have hR := hr.trans ratio
  have xbd := predictor_norm (w a) (w c) hr ratio hK (patch a ⟨ca.le,az.le⟩).1 (patch c ⟨le_rfl,ca.le.trans az.le⟩).1
  have km : K ≤ Kx := by dsimp [Kx]; nlinarith only [mul_nonneg hR hK]
  have ex := extrapolation_bound w y η ca az (fun x _ => hw x) (fun x _ => hy x) (fun x hx => (patch x hx).2.2)
  change ‖X-w m‖ ≤ (1+r)*(K*inv^2)*(z-c)^2 at ex
  have p2 := pow_le_pow_left₀ (sub_nonneg.mpr (ca.le.trans az.le)) (mesh.patch i hi) 2
  change (z-c)^2 ≤ (P*k)^2 at p2
  have extra : ‖X-w m‖ ≤ ((1+R)*K*P^2)*(k*inv)^2 := by
    nlinarith only [ex,mul_le_mul_of_nonneg_left p2 (by positivity : 0 ≤ (1+r)*(K*inv^2)),
      mul_nonneg (sub_nonneg.mpr ratio) (by positivity : 0 ≤ K*inv^2*(P*k)^2)]
  have convdiff := convection_consistency B X (w m) hL (hK.trans km) (by positivity) conv xbd
    ((patch m hm).1.trans km) extra
  have bx : ‖B X X‖ ≤ L*Kx^2 := by
    nlinarith only [conv X X,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg X) xbd 2) hL]
  have hinv : 1 ≤ inv := (le_div_iff₀ (sigma_pos mesh i)).mpr (by simpa only [one_mul] using min_le_left (1:ℝ) (t (i+1)))
  have vd := velocity_defect (Bmid := B (w m) (w m)) (Bav := B (w m) (w m))
    (K₄ := 2*L*Kx*((1+R)*K*P^2)) hν (by positivity) hinv diff
    (exponential_defect (c0.trans ca).le az.le zT hγ) bx (by simp only [sub_self,norm_zero,add_zero]; linarith only [convdiff])
  simp only [sub_self,add_zero] at vd
  have eq := congrArg (massDual J) (ode m)
  simp only [map_add,map_smul,map_zero,mass_stokes_is_stiffness,mass_convection_is_form] at eq
  have id : sampledVelocityResidual J B t w ν γ i =
      ((1/k) • I (w z-w a)-I (y m))+
      (ν • innerSL ℝ (W-w m)+(Real.cosh (γ*k/2)-1) • B X X+(B X X-B (w m) (w m))) := by
    dsimp only [sampledVelocityResidual]
    rw [sampled_midpoint,sampled_midpoint_scalar,regular_beta,scalar_factor]
    have xid : predictor (regRatio t i) (sampleNodes t w) i=X := by unfold predictor; rw [rdef]; rfl
    rw [xid]
    change (1/k) • I (w z-w a)+ν • innerSL ℝ W+Real.cosh (γ*k/2) • B X X=_
    change I (y m)+ν • innerSL ℝ (w m)+B (w m) (w m)=0 at eq
    simp only [map_sub,smul_sub]
    linear_combination (norm := module) eq
  have sc := (sampled_consistency J B t w y η i ca az (c0.trans ca).le zT hγ hν hK hL hinv
    (mesh.ratio _ hi) (mesh.patch _ hi) skew conv hw hy
    (continuous_iff_continuousAt.mpr (fun x => (hη x).continuousAt)) (fun x _ => ode x) patch).2
  change |sampledScalarResidual B t w γ i| ≤ Cs*(k*inv)^2 at sc
  unfold residualSize
  rw [id]
  apply (add_le_add_right (norm_add_le _ _) _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right 0 (C₃+Cv+Cs)) (sq_nonneg _))
  change _ ≤ (C₃+Cv+Cs)*(k/sigmaOld t i)^2
  change ‖_‖ ≤ Cv*(k*inv)^2 at vd
  change ‖_‖ ≤ 3/2*((ν*K+4*L*K^2)*inv^2)*k^2 at der
  dsimp only [C₃,inv,k] at der vd sc ⊢
  apply (add_le_add (add_le_add der vd) sc).trans_eq
  ring

end CNSAV
