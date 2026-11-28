import CNSAV.Kernels
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Module

namespace CNSAV
open Set MeasureTheory intervalIntegral
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Subtract one affine tangent on the two-step patch. Two applications
of the mean value theorem give a uniform remainder on the whole patch.
The derivative bound is local to [c,b], so c may tend to zero with the mesh. -/
theorem patch_taylor (f d dd : ℝ → V) {c a b M : ℝ} (ha : a ∈ Icc c b)
    (df : ∀ x ∈ Icc c b, HasDerivAt f (d x) x)
    (d2 : ∀ x ∈ Icc c b, HasDerivAt d (dd x) x)
    (bound : ∀ x ∈ Icc c b, ‖dd x‖ ≤ M) :
    ∀ x ∈ Icc c b, ‖f x-(f a+(x-a) • d a)‖ ≤ M*(b-c)^2 := by
  let R := fun x : ℝ => f x-(x-a) • d a
  have Mpos := (norm_nonneg _).trans (bound a ha)
  have len : 0 ≤ b-c := by linarith [ha.1,ha.2]
  have delta (x) (hx : x ∈ Icc c b) : ‖x-a‖ ≤ b-c := by
    rw [Real.norm_eq_abs,abs_le]; constructor <;> linarith [hx.1,hx.2,ha.1,ha.2]
  have grad (x) (hx : x ∈ Icc c b) : ‖d x-d a‖ ≤ M*(b-c) := by
    apply le_trans ((convex_Icc c b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => (d2 z hz).hasDerivWithinAt) bound ha hx)
    exact mul_le_mul_of_nonneg_left (delta x hx) Mpos
  have hR (x) (hx : x ∈ Icc c b) : HasDerivAt R (d x-d a) x := by
    simpa [R] using (df x hx).sub (((hasDerivAt_id' x).sub_const a).smul_const (d a))
  intro x hx
  have h := (convex_Icc c b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (hR z hz).hasDerivWithinAt) grad ha hx
  simp only [R,sub_self,zero_smul,sub_zero] at h
  rw [show f x-(f a+(x-a) • d a) = (f x-(x-a) • d a)-f a by abel]
  calc
    _ ≤ M*(b-c)*‖x-a‖ := h
    _ ≤ M*(b-c)*(b-c) := mul_le_mul_of_nonneg_left (delta x hx) (mul_nonneg Mpos len)
    _ = _ := by ring

/-- Since the extrapolation and the midpoint agree on affine functions,
only remainders on the preceding two intervals enter. -/
theorem extrapolation_bound (f d dd : ℝ → V) {c a b M : ℝ} (hc : c < a) (hb : a < b)
    (df : ∀ x ∈ Icc c b, HasDerivAt f (d x) x)
    (d2 : ∀ x ∈ Icc c b, HasDerivAt d (dd x) x)
    (bound : ∀ x ∈ Icc c b, ‖dd x‖ ≤ M) :
    let r := (b-a)/(2*(a-c))
    ‖(1+r) • f a-r • f c-f ((a+b)/2)‖ ≤ (1+r)*M*(b-c)^2 := by
  let r := (b-a)/(2*(a-c))
  let m := (a+b)/2
  let R := fun x => f x-(f a+(x-a) • d a)
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hb.le) (mul_nonneg (by norm_num) (sub_nonneg.mpr hc.le))
  have hm : m ∈ Icc c b := by constructor <;> dsimp [m] <;> linarith
  have ht := patch_taylor f d dd (show a ∈ Icc c b from ⟨hc.le,hb.le⟩) df d2 bound
  have ac : r*(c-a) = -(m-a) := by
    dsimp [r,m]; field_simp [ne_of_gt (sub_pos.mpr hc)]; ring
  have identity : (1+r) • f a-r • f c-f m = -(r • R c)-R m := by
    dsimp [R]; rw [smul_sub,smul_add,smul_smul,ac,add_smul,one_smul,neg_smul]; abel
  change ‖(1+r) • f a-r • f c-f m‖ ≤ _
  rw [identity]
  have h := norm_sub_le (-(r • R c)) (R m)
  rw [norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr] at h
  have l : ‖R c‖ ≤ M*(b-c)^2 := ht c ⟨le_rfl,hc.le.trans hb.le⟩
  have u : ‖R m‖ ≤ M*(b-c)^2 := ht m hm
  change _ ≤ (1+r)*M*(b-c)^2
  linarith [mul_le_mul_of_nonneg_left l hr]

theorem midpoint_endpoints (f d dd : ℝ → V) {a b M : ℝ} (hab : a ≤ b)
    (df : ∀ t ∈ Icc a b, HasDerivAt f (d t) t)
    (d2 : ∀ t ∈ Icc a b, HasDerivAt d (dd t) t) (bound : ∀ t ∈ Icc a b, ‖dd t‖ ≤ M) :
    let m := (a+b)/2
    ‖(1/2:ℝ) • (f a+f b)-f m‖ ≤ M*(b-a)^2 := by
  let m := (a+b)/2
  let R := fun x => f x-(f m+(x-m) • d m)
  have hm : m ∈ Icc a b := by constructor <;> dsimp [m] <;> linarith
  have h := patch_taylor f d dd hm df d2 bound
  have cancel : (a-m) • d m+(b-m) • d m=0 := by
    rw [← add_smul,show a-m+(b-m)=0 by dsimp [m]; ring,zero_smul]
  have id : (1/2:ℝ) • (f a+f b)-f m = (1/2:ℝ) • (R a+R b) := by
    dsimp [R]
    linear_combination (norm := module) (1/2:ℝ) • cancel
  change ‖(1/2:ℝ) • (f a+f b)-f m‖ ≤ _
  rw [id,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  have ha : ‖R a‖ ≤ M*(b-a)^2 := h a (left_mem_Icc.mpr hab)
  have hb : ‖R b‖ ≤ M*(b-a)^2 := h b (right_mem_Icc.mpr hab)
  linarith [norm_add_le (R a) (R b)]

theorem midpoint_average [CompleteSpace V] (f d dd : ℝ → V) {a b M : ℝ} (hab : a < b)
    (df : ∀ x, HasDerivAt f (d x) x) (d2 : ∀ x, HasDerivAt d (dd x) x)
    (cdd : Continuous dd) (bound : ∀ t ∈ Icc a b, ‖dd t‖ ≤ M) :
    ‖(1/(b-a)) • (∫ x in a..b, f x)-f ((a+b)/2)‖ ≤ 3/2*M*(b-a)^2 := by
  have hm := midpoint_endpoints f d dd hab.le (fun x _ => df x) (fun x _ => d2 x) bound
  have ht := banach_trapezoid f d dd df d2 cdd hab bound
  rw [add_comm (f b) (f a),norm_sub_rev] at ht
  have tri := dist_triangle ((1/(b-a)) • (∫ x in a..b, f x)) ((1/2:ℝ) • (f a+f b)) (f ((a+b)/2))
  simp only [dist_eq_norm] at tri
  dsimp only at hm
  linarith

end CNSAV
