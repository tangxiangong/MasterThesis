import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Seminorm
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The divergence-free Galerkin space and its two projections

The energy Hilbert space `V` carries the viscosity-weighted gradient inner product
and embeds into the mass Hilbert space `H` by `J`. Ritz projection uses the inner
product of `V`. Mass projection uses the (generally different) inner product of
the image of the finite element space under `J`.
-/

namespace LRISAV.FiniteElement

open scoped RealInnerProductSpace

section Divergence

variable {X Q : Type*}
variable [AddCommGroup X] [Module ℝ X]
variable [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]

/-- A weakly discrete-solenoidal velocity is exactly solenoidal when its
divergence lies in the pressure space. -/
theorem weak_divergence_iff (Xh : Submodule ℝ X) (Qh : Submodule ℝ Q)
    (D : X →ₗ[ℝ] Q) (hD : ∀ x ∈ Xh, D x ∈ Qh) {x : X} (hx : x ∈ Xh) :
    (∀ q ∈ Qh, ⟪D x, q⟫ = 0) ↔ D x = 0 := by
  constructor
  · intro hw
    exact inner_self_eq_zero.mp (hw (D x) (hD x hx))
  · intro h q _
    rw [h, inner_zero_left]

/-- A divergence-commuting Fortin map sends the exactly solenoidal
subspace into the weakly discrete-solenoidal subspace. -/
theorem fortin_preserves_kernel (Xh : Submodule ℝ X) (Qh : Submodule ℝ Q)
    [Qh.HasOrthogonalProjection] (D : X →ₗ[ℝ] Q) (F : X →ₗ[ℝ] Xh)
    (hF : ∀ x, D (F x) = Qh.starProjection (D x)) {x : X} (hx : D x = 0) :
    D (F x) = 0 ∧ ∀ q ∈ Qh, ⟪D (F x), q⟫ = 0 := by
  have h : D (F x) = 0 := by rw [hF, hx, map_zero]
  exact ⟨h, fun q _ => by rw [h, inner_zero_left]⟩

end Divergence

variable {V H : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- Cancel a nonnegative norm in a squared-norm bound, handling the zero
case without dividing by the norm. -/
private theorem cancel_norm_factor {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ 2 ≤ b * a) : a ≤ b := by
  rcases ha.eq_or_lt with hzero | hpos
  · simpa [← hzero] using hb
  · exact le_of_mul_le_mul_right (by simpa [pow_two] using h) hpos

/-- In any real inner product space, the projection residual is at most the
error of any competing approximation in the same subspace. -/
theorem projection_error_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Submodule ℝ E) [K.HasOrthogonalProjection] (v : E) {w : E} (hw : w ∈ K) :
    ‖v - K.starProjection v‖ ≤ ‖v - w‖ := by
  have ho : K.starProjection w = w := K.starProjection_eq_self_iff.mpr hw
  have hr := Submodule.norm_starProjection_apply_le Kᗮ (v - w)
  rwa [K.starProjection_orthogonal_val, map_sub, ho, sub_sub_sub_cancel_right] at hr

section Ritz

variable [CompleteSpace V] [CompleteSpace H]
variable (J : V →L[ℝ] H) (K : Submodule ℝ V) [K.HasOrthogonalProjection]

/-- Ritz orthogonality and the stationary Stokes reconstruction give the
Aubin–Nitsche identity for the squared mass error. Here `F` is the
Fortin map restricted to the solenoidal space. -/
theorem ritz_mass_error_identity (F : V →ₗ[ℝ] K) (v : V) :
    let e := v - K.starProjection v
    let z := J.adjoint (J e)
    ‖J e‖ ^ 2 = ⟪e, z - F z⟫ := by
  dsimp only
  let e := v - K.starProjection v
  let z := J.adjoint (J e)
  change ‖J e‖ ^ 2 = ⟪e, z - F z⟫
  have ho : ⟪e, (F z : V)⟫ = 0 :=
    K.starProjection_inner_eq_zero v _ (F z).property
  rw [inner_sub_right, ho, sub_zero]
  rw [show z = J.adjoint (J e) from rfl, J.adjoint_inner_right, real_inner_self_eq_norm_sq]

/-- The base Fortin approximation bound and the `H²` regularity of the
stationary Stokes inverse give the joint Ritz estimate. The nonnegative
`q` is the `H²` norm on the input and the reconstructed domain. -/
theorem ritz_error (F : V →ₗ[ℝ] K) (q : V → ℝ) (v : V)
    {h Cₐ Cᵣ : ℝ} (hh : 0 ≤ h) (hCₐ : 0 ≤ Cₐ) (hCᵣ : 0 ≤ Cᵣ)
    (happrox : ‖v - F v‖ ≤ Cₐ * h * q v)
    (hdualApprox : ∀ f, ‖J.adjoint f - F (J.adjoint f)‖ ≤ Cₐ * h * q (J.adjoint f))
    (hregularity : ∀ f, q (J.adjoint f) ≤ Cᵣ * ‖f‖) :
    ‖J (v - K.starProjection v)‖ + h * ‖v - K.starProjection v‖ ≤
      (Cₐ ^ 2 * Cᵣ + Cₐ) * h ^ 2 * q v := by
  let e := v - K.starProjection v
  let z := J.adjoint (J e)
  have hg : ‖e‖ ≤ Cₐ * h * q v :=
    (projection_error_le K v (F v).property).trans happrox
  have hz : ‖z - F z‖ ≤ Cₐ * h * (Cᵣ * ‖J e‖) :=
    (hdualApprox _).trans (mul_le_mul_of_nonneg_left (hregularity _) (mul_nonneg hCₐ hh))
  have hsq : ‖J e‖ ^ 2 ≤ (‖e‖ * (Cₐ * h * Cᵣ)) * ‖J e‖ := calc
    _ = ⟪e, z - F z⟫ := ritz_mass_error_identity J K F v
    _ ≤ ‖e‖ * ‖z - F z‖ := real_inner_le_norm _ _
    _ ≤ ‖e‖ * (Cₐ * h * (Cᵣ * ‖J e‖)) := mul_le_mul_of_nonneg_left hz (norm_nonneg _)
    _ = _ := by ring
  have hm := cancel_norm_factor (norm_nonneg _)
    (mul_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg hCₐ hh) hCᵣ)) hsq
  change ‖J e‖ + h * ‖e‖ ≤ _
  calc
    _ ≤ ‖e‖ * (Cₐ * h * Cᵣ) + h * ‖e‖ :=
      add_le_add_right hm _
    _ ≤ (Cₐ * h * q v) * (Cₐ * h * Cᵣ) + h * (Cₐ * h * q v) :=
      add_le_add (mul_le_mul_of_nonneg_right hg (by positivity))
        (mul_le_mul_of_nonneg_left hg hh)
    _ = _ := by ring

end Ritz

section Mass

variable (J : V →L[ℝ] H) (K : Submodule ℝ V)

/-- Inclusion of the finite element subspace in the mass space. -/
def massEmbedding : K →ₗ[ℝ] H := J.toLinearMap.comp K.subtype

/-- The finite element subspace realized with the ambient mass inner product. -/
def massSpace : Submodule ℝ H := LinearMap.range (massEmbedding J K)

instance [FiniteDimensional ℝ K] : FiniteDimensional ℝ (massSpace J K) :=
  LinearMap.finiteDimensional_range _

/-- Identify the same discrete velocity in the energy and mass realizations. -/
noncomputable def massEquiv (hJ : Function.Injective J) : K ≃ₗ[ℝ] massSpace J K :=
  LinearEquiv.ofInjective (massEmbedding J K) (fun _ _ h => Subtype.ext (hJ h))

/-- The inclusion coordinate of the mass-space velocity. -/
@[simp] theorem massEquiv_coe (hJ : Function.Injective J) (v : K) :
    ((massEquiv J K hJ v : massSpace J K) : H) = J v := rfl

variable [FiniteDimensional ℝ K] (hJ : Function.Injective J)

/-- The mass-orthogonal projection, returned as a discrete energy-space
velocity so its energy norm remains meaningful. -/
noncomputable def massProjection : H →ₗ[ℝ] K :=
  (massEquiv J K hJ).symm.toLinearMap.comp (massSpace J K).orthogonalProjection.toLinearMap

/-- Mass projection sends the mass coordinate of a discrete velocity to
that velocity itself. -/
@[simp] theorem massProjection_apply_embedding (v : K) :
    massProjection J K hJ (J v) = v := by
  change (massEquiv J K hJ).symm
    ((massSpace J K).orthogonalProjection (massEquiv J K hJ v)) = v
  rw [Submodule.orthogonalProjection_mem_subspace_eq_self, LinearEquiv.symm_apply_apply]

/-- Mass orthogonality tested against a discrete velocity. -/
theorem massProjection_inner (f : H) (v : K) :
    ⟪J (massProjection J K hJ f), J v⟫ = ⟪f, J v⟫ := by
  change ⟪((massEquiv J K hJ ((massEquiv J K hJ).symm
    ((massSpace J K).orthogonalProjection f)) : massSpace J K) : H), J v⟫ = _
  rw [LinearEquiv.apply_symm_apply]
  exact (massSpace J K).inner_orthogonalProjection_eq_of_mem_right (massEquiv J K hJ v) f

/-- Orthogonal projection is contractive in the mass norm. -/
theorem massProjection_contraction (f : H) :
    ‖J (massProjection J K hJ f)‖ ≤ ‖f‖ := by
  change ‖((massEquiv J K hJ ((massEquiv J K hJ).symm
    ((massSpace J K).orthogonalProjection f)) : massSpace J K) : H)‖ ≤ _
  rw [LinearEquiv.apply_symm_apply]
  exact (massSpace J K).norm_orthogonalProjection_apply_le f

/-- The inverse estimate and the order-`h` Fortin bound imply
`H¹` stability of the mass projection in the energy norm. -/
theorem massProjection_stability (F : V →ₗ[ℝ] K) {h Cᵢ Cₐ Cₛ : ℝ}
    (hh : 0 < h) (hCᵢ : 0 ≤ Cᵢ)
    (hinverse : ∀ w : K, ‖w‖ ≤ (Cᵢ / h) * ‖J w‖)
    (happrox : ∀ v, ‖J (v - F v)‖ ≤ Cₐ * h * ‖v‖)
    (hstable : ∀ v, ‖F v‖ ≤ Cₛ * ‖v‖) (v : V) :
    ‖massProjection J K hJ (J v)‖ ≤ (Cᵢ * Cₐ + Cₛ) * ‖v‖ := by
  let P := massProjection J K hJ
  have hsplit : P (J v) - F v = P (J (v - F v)) := by
    rw [map_sub, map_sub, massProjection_apply_embedding]
  calc
    _ ≤ ‖P (J v) - F v‖ + ‖F v‖ := by
      simpa using norm_add_le (P (J v) - F v) (F v)
    _ ≤ (Cᵢ / h) * ‖J (P (J v) - F v)‖ + ‖F v‖ :=
      add_le_add_right (hinverse _) _
    _ = (Cᵢ / h) * ‖J (P (J (v - F v)))‖ + ‖F v‖ := by
      change (Cᵢ / h) * ‖J ↑(P (J v) - F v)‖ + ‖F v‖ = _
      rw [hsplit]
    _ ≤ (Cᵢ / h) * ‖J (v - F v)‖ + ‖F v‖ :=
      add_le_add_right (mul_le_mul_of_nonneg_left (massProjection_contraction J K hJ _)
        (div_nonneg hCᵢ hh.le)) _
    _ ≤ (Cᵢ / h) * (Cₐ * h * ‖v‖) + Cₛ * ‖v‖ :=
      add_le_add (mul_le_mul_of_nonneg_left (happrox v) (div_nonneg hCᵢ hh.le))
        (hstable v)
    _ = _ := by field_simp

/-- The Galerkin Stokes operator obtained by taking the adjoint of the
inverse mass-coordinate map. -/
noncomputable def discreteStokes : K →ₗ[ℝ] massSpace J K :=
  (massEquiv J K hJ).symm.toLinearMap.adjoint

/-- The variational definition of the discrete Stokes operator in the
mass inner product. -/
theorem discreteStokes_inner (u v : K) :
    ⟪(discreteStokes J K hJ u : H), J v⟫ = ⟪u, v⟫ := by
  change ⟪(massEquiv J K hJ).symm.toLinearMap.adjoint u, massEquiv J K hJ v⟫ = _
  rw [LinearMap.adjoint_inner_left]
  simp

/-- Recover the energy-space finite element velocity from its mass-space
realization. Its norm is the viscosity-weighted gradient norm. -/
noncomputable def energyCoordinate : massSpace J K →L[ℝ] K :=
  LinearMap.toContinuousLinearMap (massEquiv J K hJ).symm.toLinearMap

/-- Mapping an energy coordinate to the mass space recovers its underlying
velocity. -/
@[simp] theorem energyCoordinate_coe (u : massSpace J K) :
    J (energyCoordinate J K hJ u) = (u : H) := by
  change J ((massEquiv J K hJ).symm u) = _
  rw [← massEquiv_coe J K hJ, LinearEquiv.apply_symm_apply]

/-- Recover the original finite element vector from its mass-space copy. -/
@[simp] theorem energyCoordinate_massEquiv (u : K) :
    energyCoordinate J K hJ (massEquiv J K hJ u) = u :=
  (massEquiv J K hJ).symm_apply_apply u

/-- The discrete Stokes operator on the finite element mass space. -/
noncomputable def massStokes : massSpace J K →L[ℝ] massSpace J K :=
  (LinearMap.toContinuousLinearMap (discreteStokes J K hJ)).comp (energyCoordinate J K hJ)

/-- The mass-space Stokes action agrees with the action on energy
coordinates. -/
@[simp] theorem massStokes_massEquiv (u : K) :
    massStokes J K hJ (massEquiv J K hJ u) = discreteStokes J K hJ u := by
  change discreteStokes J K hJ (energyCoordinate J K hJ (massEquiv J K hJ u)) = _
  rw [energyCoordinate_massEquiv]

/-- The mass-space Stokes pairing is the discrete energy inner product. -/
theorem massStokes_inner (u v : massSpace J K) :
    ⟪massStokes J K hJ u, v⟫ =
      ⟪energyCoordinate J K hJ u, energyCoordinate J K hJ v⟫ := by
  change ⟪(discreteStokes J K hJ (energyCoordinate J K hJ u) : H), (v : H)⟫ = _
  rw [← energyCoordinate_coe J K hJ v, discreteStokes_inner]

/-- The diagonal mass-space Stokes pairing is the squared energy norm. -/
theorem massStokes_inner_self (u : massSpace J K) :
    ⟪massStokes J K hJ u, u⟫ = ‖energyCoordinate J K hJ u‖ ^ 2 := by
  rw [massStokes_inner, real_inner_self_eq_norm_sq]

/-- The discrete Stokes operator is symmetric in the mass inner product. -/
theorem massStokes_symmetric : (massStokes J K hJ).toLinearMap.IsSymmetric := by
  intro u v
  change ⟪massStokes J K hJ u, v⟫ = ⟪u, massStokes J K hJ v⟫
  rw [real_inner_comm (massStokes J K hJ v) u, massStokes_inner, massStokes_inner, real_inner_comm]

variable [CompleteSpace V] [CompleteSpace H]

/-- If `u = J.adjoint f` is the weak Stokes reconstruction of `f`,
applying the discrete Stokes operator to its Ritz projection gives the
mass projection of `f`. -/
theorem stokes_ritz_identity (f : H) :
    discreteStokes J K hJ (K.orthogonalProjection (J.adjoint f)) =
      (massSpace J K).orthogonalProjection f := by
  apply ext_inner_right ℝ
  intro w
  obtain ⟨v, rfl⟩ := (massEquiv J K hJ).surjective w
  change ⟪(discreteStokes J K hJ (K.orthogonalProjection (J.adjoint f)) : H), J v⟫ =
    ⟪((massSpace J K).orthogonalProjection f : H), J v⟫
  rw [discreteStokes_inner, Submodule.inner_orthogonalProjection_eq_of_mem_right,
    J.adjoint_inner_left]
  exact (massSpace J K).inner_orthogonalProjection_eq_of_mem_right (massEquiv J K hJ v) f |>.symm

/-- Reconstructing the load of a discrete velocity and Ritz projecting it
recovers the discrete velocity exactly. -/
theorem ritz_reconstruction (v : K) :
    K.orthogonalProjection (J.adjoint (discreteStokes J K hJ v : H)) = v := by
  apply ext_inner_right ℝ
  intro w
  rw [Submodule.inner_orthogonalProjection_eq_of_mem_right, J.adjoint_inner_left,
    discreteStokes_inner]

omit [CompleteSpace V] [CompleteSpace H] in
/-- The mesh inverse bound with factor `d = Cᵢ / h` yields the
discrete Stokes bounds `‖Aₕ w‖ ≤ d ‖w‖` and `‖Aₕ w‖ ≤ d² ‖J w‖`. -/
theorem discreteStokes_inverse {d : ℝ} (hd : 0 ≤ d)
    (hinverse : ∀ w : K, ‖w‖ ≤ d * ‖J w‖) (v : K) :
    ‖discreteStokes J K hJ v‖ ≤ d * ‖v‖ ∧
      ‖discreteStokes J K hJ v‖ ≤ d ^ 2 * ‖J v‖ := by
  let a := discreteStokes J K hJ v
  let w := (massEquiv J K hJ).symm a
  have hw : J w = (a : H) := by
    rw [← massEquiv_coe J K hJ w]
    exact congrArg Subtype.val ((massEquiv J K hJ).apply_symm_apply a)
  have hsq : ‖a‖ ^ 2 ≤ d * ‖v‖ * ‖a‖ := calc
    _ = ⟪(a : H), (a : H)⟫ := (real_inner_self_eq_norm_sq _).symm
    _ = ⟪v, w⟫ := by
      have h := discreteStokes_inner J K hJ v w
      rwa [hw] at h
    _ ≤ ‖v‖ * ‖w‖ := real_inner_le_norm _ _
    _ ≤ ‖v‖ * (d * ‖J w‖) := mul_le_mul_of_nonneg_left (hinverse _) (norm_nonneg _)
    _ = _ := by
      rw [hw]
      change ‖v‖ * (d * ‖a‖) = _
      ring
  have h := cancel_norm_factor (norm_nonneg _) (mul_nonneg hd (norm_nonneg _)) hsq
  refine ⟨h, h.trans ?_⟩
  calc
    _ ≤ d * (d * ‖J v‖) := mul_le_mul_of_nonneg_left (hinverse v) hd
    _ = _ := by ring

/-- `H¹` reconstruction bound from `H¹` stability of the mass projector.
The gradient norm is the energy norm, with viscosity included. -/
theorem reconstruction_gradient {Cₚ : ℝ} (hCₚ : 0 ≤ Cₚ)
    (hstable : ∀ v, ‖massProjection J K hJ (J v)‖ ≤ Cₚ * ‖v‖) (v : K) :
    ‖J.adjoint (discreteStokes J K hJ v : H)‖ ≤ Cₚ * ‖v‖ := by
  let a := discreteStokes J K hJ v
  let z := J.adjoint (a : H)
  have hsq : ‖z‖ ^ 2 ≤ Cₚ * ‖v‖ * ‖z‖ := calc
    _ = ⟪z, z⟫ := (real_inner_self_eq_norm_sq _).symm
    _ = ⟪(a : H), J z⟫ := J.adjoint_inner_left _ _
    _ = ⟪(a : H), J (massProjection J K hJ (J z))⟫ := by
      have hw : J ((massEquiv J K hJ).symm a) = (a : H) := by
        rw [← massEquiv_coe J K hJ, LinearEquiv.apply_symm_apply]
      have hp := massProjection_inner J K hJ (J z) ((massEquiv J K hJ).symm a)
      rw [hw] at hp
      rw [real_inner_comm (J z) (a : H),
        real_inner_comm (J (massProjection J K hJ (J z))) (a : H)]
      exact hp.symm
    _ = ⟪v, massProjection J K hJ (J z)⟫ := discreteStokes_inner J K hJ _ _
    _ ≤ ‖v‖ * ‖massProjection J K hJ (J z)‖ := real_inner_le_norm _ _
    _ ≤ ‖v‖ * (Cₚ * ‖z‖) := mul_le_mul_of_nonneg_left (hstable _) (norm_nonneg _)
    _ = _ := by ring
  exact cancel_norm_factor (norm_nonneg _) (mul_nonneg hCₚ (norm_nonneg _)) hsq

end Mass

section DiscreteSobolev

variable (J : V →L[ℝ] H) (K : Submodule ℝ V) [FiniteDimensional ℝ K]
variable (hJ : Function.Injective J) [CompleteSpace V] [CompleteSpace H]

private theorem le_sqrt_mul_of_sq_le {x C X : ℝ} (hC : 0 ≤ C) (hX : 0 ≤ X)
    (hx : x ^ 2 ≤ C * X) : x ≤ Real.sqrt C * Real.sqrt X := by
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  rwa [mul_pow, Real.sq_sqrt hC, Real.sq_sqrt hX]

private theorem le_of_cube_bound {x C X : ℝ} (hC : 0 ≤ C) (hX : 0 ≤ X)
    (hx : x ^ 3 ≤ C * X ^ 3) : x ≤ (1 + C) * X := by
  apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
  rw [mul_pow]
  apply hx.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  nlinarith only [sq_nonneg C, mul_nonneg hC (sq_nonneg C)]

omit [CompleteSpace V] in
private theorem seminorm_sub_le (p : Seminorm ℝ V) (x y : V) :
    p (x - y) ≤ p x + p y := by
  simpa only [sub_eq_add_neg, map_neg_eq_map] using map_add_le_add p x (-y)

set_option maxHeartbeats 1500000 in
/-- Finite element Agmon and gradient-`L⁴` estimates from raw Fortin,
stationary Stokes regularity, continuous interpolation and element inverse
inequalities. The real function `q` is the `H²` norm on reconstructed
velocities, and `L`, `W`, `G) are the `L∞`, `W¹,⁴`,
and gradient-`L⁴` seminorms, respectively. The constants in the
conclusions depend only on the common input bound `C` and are explicit.
The continuous interpolation inequalities are written in powers two,
three and four to avoid fractional powers in their composition. -/
theorem discrete_sobolev (F : V →ₗ[ℝ] K) (q : V → ℝ) (L W G : Seminorm ℝ V)
    {h C : ℝ} (hh : 0 < h) (hC : 0 ≤ C)
    (hq : ∀ f, 0 ≤ q (J.adjoint f)) (hreg : ∀ f, q (J.adjoint f) ≤ C * ‖f‖)
    (hFmass1 : ∀ x, ‖J (x - F x)‖ ≤ C * h * ‖x‖)
    (hFenergyStable : ∀ x, ‖F x‖ ≤ C * ‖x‖)
    (hFmass2 : ∀ f, ‖J (J.adjoint f - F (J.adjoint f))‖ ≤ C * h ^ 2 * q (J.adjoint f))
    (hFenergy2 : ∀ f, ‖J.adjoint f - F (J.adjoint f)‖ ≤ C * h * q (J.adjoint f))
    (hFstable4 : ∀ f, W (F (J.adjoint f)) ≤ C * W (J.adjoint f))
    (hInverse : ∀ w : K, ‖w‖ ≤ (C / h) * ‖J w‖)
    (hInvSup : ∀ w : K, L w ≤ (C / h) * ‖J w‖)
    (hInvGrad : ∀ w : K, G w ^ 2 ≤ (C / h) * ‖w‖ ^ 2)
    (hAgmon : ∀ f, L (J.adjoint f) ^ 2 ≤ C * ‖J (J.adjoint f)‖ * q (J.adjoint f))
    (hGN : ∀ f, L (J.adjoint f - F (J.adjoint f)) ^ 3 ≤
      C * ‖J (J.adjoint f - F (J.adjoint f))‖ * W (J.adjoint f - F (J.adjoint f)) ^ 2)
    (hInterpMass : ∀ f, W (J.adjoint f) ^ 4 ≤ C * ‖J (J.adjoint f)‖ * q (J.adjoint f) ^ 3)
    (hInterpEnergy : ∀ f, W (J.adjoint f) ^ 2 ≤ C * ‖J.adjoint f‖ * q (J.adjoint f))
    (hGradient : ∀ x, G x ≤ W x) (v : K) :
    let D := C ^ 2
    let R := (C ^ 2 * C + C) * C
    let M := 1 + R * D
    let B := (C * D * (1 + C) ^ 2) ^ 2 * (C ^ 4 * M) * D ^ 2
    let a := ‖J v‖
    let b := ‖discreteStokes J K hJ v‖
    L v ≤ (Real.sqrt (C ^ 2 * M) + Real.sqrt (1 + B) +
      Real.sqrt ((C * (R + D)) ^ 2 * D)) * Real.sqrt (a * b) ∧
      G v ≤ (Real.sqrt (C ^ 4 * (D + C)) + Real.sqrt (C ^ 2 * (2 * D) ^ 2)) *
        Real.sqrt (‖v‖ * b) := by
  dsimp only
  let D := C ^ 2
  let R := (C ^ 2 * C + C) * C
  let M := 1 + R * D
  let B := (C * D * (1 + C) ^ 2) ^ 2 * (C ^ 4 * M) * D ^ 2
  let load := discreteStokes J K hJ v
  let a := ‖J v‖
  let b := ‖load‖
  let z := J.adjoint (load : H)
  let r := z - (F z : V)
  let w := v - F z
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hQ : q z ≤ C * b := hreg _
  have hqz : 0 ≤ q z := hq _
  have hinv := discreteStokes_inverse J K hJ (d := C / h)
    (div_nonneg hC hh.le) hInverse v
  have hstep : h * b ≤ C * ‖v‖ := by
    have hi := mul_le_mul_of_nonneg_left hinv.1 hh.le
    convert hi using 1
    field_simp
  have hstep2 : h ^ 2 * b ≤ D * a := by
    have hi := mul_le_mul_of_nonneg_left hinv.2 (sq_nonneg h)
    convert hi using 1
    dsimp [D, a]
    field_simp
  have hzRitz : K.starProjection z = (v : V) :=
    congrArg Subtype.val (ritz_reconstruction J K hJ v)
  have hMassRitz : ‖J (z - v)‖ ≤ R * h ^ 2 * b := calc
    _ ≤ ‖J (z - v)‖ + h * ‖z - v‖ := le_add_of_nonneg_right (by positivity)
    _ ≤ (C ^ 2 * C + C) * h ^ 2 * q z := by
      simpa only [hzRitz] using
        ritz_error J K F q z hh.le hC hC (hFenergy2 _) hFenergy2 hreg
    _ ≤ (C ^ 2 * C + C) * h ^ 2 * (C * b) := by gcongr
    _ = _ := by dsimp only [R]; ring
  have hEnergyRitz : ‖z - v‖ ≤ D * h * b := calc
    _ = ‖z - K.starProjection z‖ := by rw [hzRitz]
    _ ≤ ‖z - F z‖ := projection_error_le K z (F z).property
    _ ≤ C * h * q z := hFenergy2 _
    _ ≤ C * h * (C * b) := by gcongr
    _ = _ := by dsimp only [D]; ring
  have hMassZ : ‖J z‖ ≤ M * a := calc
    _ = ‖J (z - v) + J v‖ := by rw [map_sub, sub_add_cancel]
    _ ≤ ‖J (z - v)‖ + a := norm_add_le _ _
    _ ≤ R * (h ^ 2 * b) + a := by
      rw [← mul_assoc]
      exact add_le_add_right hMassRitz _
    _ ≤ R * (D * a) + a := by gcongr
    _ = _ := by dsimp only [M]; ring
  have hMassR : ‖J r‖ ≤ D * h ^ 2 * b := calc
    _ ≤ C * h ^ 2 * q z := hFmass2 _
    _ ≤ C * h ^ 2 * (C * b) := by gcongr
    _ = _ := by dsimp only [D]; ring
  have hEnergyR : ‖r‖ ≤ D * h * b := calc
    _ ≤ C * h * q z := hFenergy2 _
    _ ≤ C * h * (C * b) := by gcongr
    _ = _ := by dsimp only [D]; ring
  have hDecomp : (v : V) = z - r + w := by
    dsimp [r, w]
    abel
  have hWcast : (w : V) = ((v : V) - z) + r := by
    dsimp [w, r]
    abel
  have hMassW : ‖J w‖ ≤ (R + D) * h ^ 2 * b := calc
    _ = ‖J ((v : V) - z) + J r‖ := by rw [hWcast, map_add]
    _ ≤ ‖J ((v : V) - z)‖ + ‖J r‖ := norm_add_le _ _
    _ = ‖J (z - v)‖ + ‖J r‖ := by simp only [map_sub]; rw [norm_sub_rev (J v)]
    _ ≤ R * h ^ 2 * b + D * h ^ 2 * b := add_le_add hMassRitz hMassR
    _ = _ := by ring
  have hEnergyW : ‖w‖ ≤ 2 * D * h * b := calc
    _ = ‖((v : V) - z) + r‖ := by change ‖(w : V)‖ = _; rw [hWcast]
    _ ≤ ‖(v : V) - z‖ + ‖r‖ := norm_add_le _ _
    _ = ‖z - v‖ + ‖r‖ := by rw [norm_sub_rev (v : V)]
    _ ≤ D * h * b + D * h * b := add_le_add hEnergyRitz hEnergyR
    _ = _ := by ring
  have hSupZ : L z ^ 2 ≤ C ^ 2 * M * (a * b) := calc
    _ ≤ C * ‖J z‖ * q z := hAgmon _
    _ ≤ C * (M * a) * (C * b) := by gcongr
    _ = _ := by ring
  have hNormW4 : W r ≤ (1 + C) * W z := calc
    _ ≤ W z + W (F z) := seminorm_sub_le W _ _
    _ ≤ W z + C * W z := add_le_add_left (hFstable4 (load : H)) _
    _ = _ := by ring
  have hInterp : W z ^ 4 ≤ (C ^ 4 * M) * (a * b ^ 3) := calc
    _ ≤ C * ‖J z‖ * q z ^ 3 := hInterpMass _
    _ ≤ C * (M * a) * (C * b) ^ 3 := by gcongr
    _ = _ := by ring
  have hSupRCube : L r ^ 3 ≤ (C * D * (1 + C) ^ 2) * (h ^ 2 * b) * W z ^ 2 := calc
    _ ≤ C * ‖J r‖ * W r ^ 2 := hGN (load : H)
    _ ≤ C * (D * h ^ 2 * b) * ((1 + C) * W z) ^ 2 := by
      have hz0 := apply_nonneg W z
      have hr0 := apply_nonneg W r
      gcongr
    _ = _ := by ring
  have hSupR : L r ^ 2 ≤ (1 + B) * (a * b) := by
    apply le_of_cube_bound hB (mul_nonneg ha hb)
    have hr0 := apply_nonneg L r
    calc
      _ = (L r ^ 3) ^ 2 := by ring
      _ ≤ ((C * D * (1 + C) ^ 2) * (h ^ 2 * b) * W z ^ 2) ^ 2 := by gcongr
      _ = (C * D * (1 + C) ^ 2) ^ 2 * (h ^ 2 * b) ^ 2 * W z ^ 4 := by ring
      _ ≤ (C * D * (1 + C) ^ 2) ^ 2 * (D * a) ^ 2 * ((C ^ 4 * M) * (a * b ^ 3)) := by
        gcongr
      _ = _ := by dsimp only [B]; ring
  have hSupWLinear : L w ≤ (C * (R + D)) * (h * b) := calc
    _ ≤ (C / h) * ‖J w‖ := hInvSup w
    _ ≤ (C / h) * ((R + D) * h ^ 2 * b) := by gcongr
    _ = _ := by field_simp
  have hSupW : L w ^ 2 ≤ (C * (R + D)) ^ 2 * D * (a * b) := calc
    _ ≤ ((C * (R + D)) * (h * b)) ^ 2 := by
      have hn := apply_nonneg L (w : V)
      gcongr
    _ = (C * (R + D)) ^ 2 * (h ^ 2 * b) * b := by ring
    _ ≤ (C * (R + D)) ^ 2 * (D * a) * b := by gcongr
    _ = _ := by ring
  have hP := massProjection_stability J K hJ F hh hC hInverse hFmass1 hFenergyStable
  have hGradZ : ‖z‖ ≤ (D + C) * ‖v‖ := by
    simpa only [D, pow_two] using reconstruction_gradient J K hJ
      (by positivity : 0 ≤ C * C + C) hP v
  have hGradF : G (F z) ^ 2 ≤ C ^ 4 * (D + C) * (‖v‖ * b) := calc
    _ ≤ (C * W z) ^ 2 := by
      have hn := apply_nonneg G (F z : V)
      gcongr
      exact (hGradient _).trans (hFstable4 (load : H))
    _ = C ^ 2 * W z ^ 2 := by ring
    _ ≤ C ^ 2 * (C * ‖z‖ * q z) := by
      exact mul_le_mul_of_nonneg_left (hInterpEnergy _) (sq_nonneg _)
    _ ≤ C ^ 2 * (C * ((D + C) * ‖v‖) * (C * b)) := by gcongr
    _ = _ := by ring
  have hGradW : G w ^ 2 ≤ C ^ 2 * (2 * D) ^ 2 * (‖v‖ * b) := calc
    _ ≤ (C / h) * ‖w‖ ^ 2 := hInvGrad _
    _ ≤ (C / h) * (2 * D * h * b) ^ 2 := by gcongr
    _ = C * (2 * D) ^ 2 * (h * b) * b := by field_simp
    _ ≤ C * (2 * D) ^ 2 * (C * ‖v‖) * b := by gcongr
    _ = _ := by ring
  constructor
  · have hz := le_sqrt_mul_of_sq_le (by positivity : 0 ≤ C ^ 2 * M) (by positivity) hSupZ
    have hr := le_sqrt_mul_of_sq_le (by positivity : 0 ≤ 1 + B) (by positivity) hSupR
    have hw := le_sqrt_mul_of_sq_le (by positivity : 0 ≤ (C * (R + D)) ^ 2 * D)
      (by positivity) hSupW
    calc
      L v = L (z - r + w) := congrArg L hDecomp
      _ ≤ L (z - r) + L w := map_add_le_add L _ _
      _ ≤ (L z + L r) + L w := add_le_add_right (seminorm_sub_le L _ _) _
      _ ≤ _ := by
        rw [add_mul, add_mul]
        exact add_le_add (add_le_add hz hr) hw
  · have hf := le_sqrt_mul_of_sq_le (by positivity : 0 ≤ C ^ 4 * (D + C))
      (by positivity) hGradF
    have hw := le_sqrt_mul_of_sq_le (by positivity : 0 ≤ C ^ 2 * (2 * D) ^ 2)
      (by positivity) hGradW
    calc
      G v = G ((F z : V) + w) := by rw [hDecomp, show z - r = (F z : V) by
        dsimp [r]
        abel]
      _ ≤ G (F z) + G w := map_add_le_add G _ _
      _ ≤ _ := by
        rw [add_mul]
        exact add_le_add hf hw

end DiscreteSobolev

section StokesConsequences

variable (J : V →L[ℝ] H) (K : Submodule ℝ V) [FiniteDimensional ℝ K]
variable [CompleteSpace V] [CompleteSpace H]

/-- The Ritz estimate gives operator-norm convergence of the lifted inverse
discrete Stokes operator on the common mass space. Its realization is
`J ∘ Rₕ ∘ J†`, while the continuous inverse is `J ∘ J†`. -/
theorem stokes_inverse_approximation (F : V →ₗ[ℝ] K) (q : V → ℝ)
    {h Cₐ Cᵣ : ℝ} (hh : 0 ≤ h) (hCₐ : 0 ≤ Cₐ) (hCᵣ : 0 ≤ Cᵣ)
    (hF : ∀ f, ‖J.adjoint f - F (J.adjoint f)‖ ≤ Cₐ * h * q (J.adjoint f))
    (hreg : ∀ f, q (J.adjoint f) ≤ Cᵣ * ‖f‖) :
    ‖J.comp (K.starProjection.comp J.adjoint) - J.comp J.adjoint‖ ≤
      ((Cₐ ^ 2 * Cᵣ + Cₐ) * Cᵣ) * h ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro f
  let u := J.adjoint f
  let e := u - K.starProjection u
  have hm : ‖J e‖ ≤ (Cₐ ^ 2 * Cᵣ + Cₐ) * h ^ 2 * q u :=
    (le_add_of_nonneg_right (mul_nonneg hh (norm_nonneg e))).trans
      (ritz_error J K F q u hh hCₐ hCᵣ (hF f) hF hreg)
  calc
    _ = ‖J e‖ := by
      change ‖J (K.starProjection u) - J u‖ = ‖J (u - K.starProjection u)‖
      rw [map_sub, norm_sub_rev]
    _ ≤ (Cₐ ^ 2 * Cᵣ + Cₐ) * h ^ 2 * q u := hm
    _ ≤ (Cₐ ^ 2 * Cᵣ + Cₐ) * h ^ 2 * (Cᵣ * ‖f‖) := by
      exact mul_le_mul_of_nonneg_left (hreg f) (by positivity)
    _ = _ := by ring

variable (hJ : Function.Injective J)

omit [CompleteSpace V] [CompleteSpace H] in
/-- The discrete Stokes Rayleigh quotient has a uniform positive lower bound
from the continuous energy-to-mass embedding. The bound is expressed
without division so it also applies to the zero velocity. -/
theorem discrete_stokes_lower_bound (v : K) :
    ‖J v‖ ^ 2 ≤ ‖J‖ ^ 2 * ⟪(discreteStokes J K hJ v : H), J v⟫ := by
  rw [discreteStokes_inner, real_inner_self_eq_norm_sq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (J.le_opNorm (v : V)) 2

/-- For physical initial data `u₀ = J† f`, the mass-projected initial
velocity has a mesh-independent discrete Stokes graph bound. The proof
uses exact Ritz commutation, the inverse inequality and the derived Ritz
mass error. -/
theorem initial_discrete_graph_bound (F : V →ₗ[ℝ] K) (q : V → ℝ)
    {h Cᵢ Cₐ Cᵣ : ℝ} (hh : 0 < h) (hCᵢ : 0 ≤ Cᵢ) (hCₐ : 0 ≤ Cₐ) (hCᵣ : 0 ≤ Cᵣ)
    (hInverse : ∀ w : K, ‖w‖ ≤ (Cᵢ / h) * ‖J w‖)
    (hF : ∀ f, ‖J.adjoint f - F (J.adjoint f)‖ ≤ Cₐ * h * q (J.adjoint f))
    (hreg : ∀ f, q (J.adjoint f) ≤ Cᵣ * ‖f‖) (f : H) :
    ‖discreteStokes J K hJ (massProjection J K hJ (J (J.adjoint f)))‖ ≤
      (1 + Cᵢ ^ 2 * ((Cₐ ^ 2 * Cᵣ + Cₐ) * Cᵣ)) * ‖f‖ := by
  let u := J.adjoint f
  let P := massProjection J K hJ
  let r := K.orthogonalProjection u
  let A := discreteStokes J K hJ
  let C := (Cₐ ^ 2 * Cᵣ + Cₐ) * Cᵣ
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have he : ‖J (u - r)‖ ≤ C * h ^ 2 * ‖f‖ := by
    have h := ContinuousLinearMap.le_opNorm (J.comp (K.starProjection.comp J.adjoint) -
      J.comp J.adjoint) f
    change ‖J (r : V) - J u‖ ≤ _ at h
    rw [map_sub, norm_sub_rev]
    exact h.trans (mul_le_mul_of_nonneg_right
      (stokes_inverse_approximation J K F q hh.le hCₐ hCᵣ hF hreg) (norm_nonneg _))
  have hp : P (J u) - r = P (J (u - r)) := by
    rw [map_sub, map_sub]
    change P (J u) - r = P (J u) - massProjection J K hJ (J r)
    rw [massProjection_apply_embedding]
  have hr : ‖A r‖ ≤ ‖f‖ := by
    rw [show A r = (massSpace J K).orthogonalProjection f from stokes_ritz_identity J K hJ f]
    exact (massSpace J K).norm_orthogonalProjection_apply_le f
  have hpr : ‖J ((P (J u) - r : K) : V)‖ ≤ C * h ^ 2 * ‖f‖ := by
    rw [hp]
    exact (massProjection_contraction J K hJ _).trans he
  have hinv := (discreteStokes_inverse J K hJ (div_nonneg hCᵢ hh.le)
    hInverse (P (J u) - r)).2
  calc
    ‖A (P (J u))‖ = ‖A r + A (P (J u) - r)‖ := by rw [map_sub, add_sub_cancel]
    _ ≤ ‖A r‖ + ‖A (P (J u) - r)‖ := norm_add_le _ _
    _ ≤ ‖f‖ + (Cᵢ / h) ^ 2 * ‖J ((P (J u) - r : K) : V)‖ := add_le_add hr hinv
    _ ≤ ‖f‖ + (Cᵢ / h) ^ 2 * (C * h ^ 2 * ‖f‖) := by gcongr
    _ = _ := by dsimp only [C]; field_simp

end StokesConsequences

end LRISAV.FiniteElement
