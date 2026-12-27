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

/-- An energy approximation of a Stokes reconstruction gives the same
bound for its Ritz projection by best approximation. -/
theorem ritz_energy_error_of_exists (q : V → ℝ) {h C : ℝ}
    (happrox : ∀ f, ∃ w : K, ‖J.adjoint f - w‖ ≤ C * h * q (J.adjoint f))
    (f : H) : ‖J.adjoint f - K.starProjection (J.adjoint f)‖ ≤ C * h * q (J.adjoint f) := by
  obtain ⟨w, hw⟩ := happrox f
  exact (projection_error_le K _ w.property).trans hw

/-- Ritz orthogonality gives the Aubin–Nitsche identity with a Ritz-projected
dual Stokes reconstruction as the test. -/
theorem ritz_mass_error_identity (v : V) :
    let e := v - K.starProjection v
    let z := J.adjoint (J e)
    ‖J e‖ ^ 2 = ⟪e, z - K.starProjection z⟫ := by
  dsimp only
  let e := v - K.starProjection v
  let z := J.adjoint (J e)
  change ‖J e‖ ^ 2 = ⟪e, z - K.starProjection z⟫
  have ho : ⟪e, K.starProjection z⟫ = 0 :=
    K.starProjection_inner_eq_zero v _ (K.starProjection_apply_mem z)
  rw [inner_sub_right, ho, sub_zero]
  rw [show z = J.adjoint (J e) from rfl, J.adjoint_inner_right, real_inner_self_eq_norm_sq]

/-- The Ritz residual of any energy-space velocity gains one order in the
mass norm from energy approximation of the dual Stokes reconstruction. -/
theorem ritz_mass_error (q : V → ℝ) (v : V)
    {h Cₐ Cᵣ : ℝ} (hh : 0 ≤ h) (hCₐ : 0 ≤ Cₐ) (hCᵣ : 0 ≤ Cᵣ)
    (hdualApprox : ∀ f, ‖J.adjoint f - K.starProjection (J.adjoint f)‖ ≤ Cₐ * h * q (J.adjoint f))
    (hregularity : ∀ f, q (J.adjoint f) ≤ Cᵣ * ‖f‖) :
    ‖J (v - K.starProjection v)‖ ≤ Cₐ * Cᵣ * h * ‖v - K.starProjection v‖ := by
  let e := v - K.starProjection v
  let z := J.adjoint (J e)
  have hz : ‖z - K.starProjection z‖ ≤ Cₐ * h * (Cᵣ * ‖J e‖) :=
    (hdualApprox _).trans (mul_le_mul_of_nonneg_left (hregularity _) (mul_nonneg hCₐ hh))
  have hsq : ‖J e‖ ^ 2 ≤ (Cₐ * Cᵣ * h * ‖e‖) * ‖J e‖ := calc
    _ = ⟪e, z - K.starProjection z⟫ := ritz_mass_error_identity J K v
    _ ≤ ‖e‖ * ‖z - K.starProjection z‖ := real_inner_le_norm _ _
    _ ≤ ‖e‖ * (Cₐ * h * (Cᵣ * ‖J e‖)) := mul_le_mul_of_nonneg_left hz (norm_nonneg _)
    _ = _ := by ring
  exact cancel_norm_factor (norm_nonneg _) (by positivity) hsq

/-- On the Stokes domain, first-order Ritz approximation in the energy
norm and stationary Stokes regularity give the joint Ritz estimate. -/
theorem ritz_error (q : V → ℝ) (v : V)
    {h Cₐ Cᵣ : ℝ} (hh : 0 ≤ h) (hCₐ : 0 ≤ Cₐ) (hCᵣ : 0 ≤ Cᵣ)
    (happrox : ‖v - K.starProjection v‖ ≤ Cₐ * h * q v)
    (hdualApprox : ∀ f, ‖J.adjoint f - K.starProjection (J.adjoint f)‖ ≤ Cₐ * h * q (J.adjoint f))
    (hregularity : ∀ f, q (J.adjoint f) ≤ Cᵣ * ‖f‖) :
    ‖J (v - K.starProjection v)‖ + h * ‖v - K.starProjection v‖ ≤
      (Cₐ ^ 2 * Cᵣ + Cₐ) * h ^ 2 * q v := by
  let e := v - K.starProjection v
  have hm := ritz_mass_error J K q v hh hCₐ hCᵣ hdualApprox hregularity
  change ‖J e‖ + h * ‖e‖ ≤ _
  calc
    _ ≤ Cₐ * Cᵣ * h * ‖e‖ + h * ‖e‖ := add_le_add_right hm _
    _ ≤ Cₐ * Cᵣ * h * (Cₐ * h * q v) + h * (Cₐ * h * q v) :=
      add_le_add (mul_le_mul_of_nonneg_left happrox (by positivity))
        (mul_le_mul_of_nonneg_left happrox hh)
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

/-- Energy stability of the mass projection follows from the Ritz duality
estimate and the inverse inequality. The energy orthogonal projection
serves as the comparison in the mass projection estimate. -/
theorem massProjection_stability_from_energy_approximation
    [CompleteSpace V] [CompleteSpace H] (q : V → ℝ)
    {h Cᵢ Cₐ Cᵣ : ℝ} (hh : 0 < h) (hCᵢ : 0 ≤ Cᵢ) (hCₐ : 0 ≤ Cₐ) (hCᵣ : 0 ≤ Cᵣ)
    (hinverse : ∀ w : K, ‖w‖ ≤ (Cᵢ / h) * ‖J w‖)
    (happrox : ∀ f, ‖J.adjoint f - K.starProjection (J.adjoint f)‖ ≤ Cₐ * h * q (J.adjoint f))
    (hreg : ∀ f, q (J.adjoint f) ≤ Cᵣ * ‖f‖) (v : V) :
    ‖massProjection J K hJ (J v)‖ ≤ (Cᵢ * (Cₐ * Cᵣ) + 1) * ‖v‖ := by
  apply massProjection_stability J K hJ K.orthogonalProjection.toLinearMap hh hCᵢ hinverse
  · intro z
    have hdual := ritz_mass_error J K q z hh.le hCₐ hCᵣ happrox hreg
    have hz : ‖z - K.starProjection z‖ ≤ ‖z‖ := by
      simpa only [sub_zero] using projection_error_le K z (K.zero_mem : (0 : V) ∈ K)
    exact hdual.trans (mul_le_mul_of_nonneg_left hz (by positivity))
  · intro z
    simpa only [one_mul] using K.norm_orthogonalProjection_apply_le z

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

/-- Primitive estimates for the element-average proof of discrete interpolation.
The field space contains the gradients, their piecewise constant averages and
their differences. The energy norm absorbs the fixed viscosity. The inverse
bound is applied to the polynomial gradient minus an elementwise constant. -/
structure CellGradientData (J : V →L[ℝ] H) (K : Submodule ℝ V)
    (q : V → ℝ) (G : Seminorm ℝ V) (h C : ℝ) where
  /-- The ambient space of piecewise gradient fields. -/
  Field : Type
  /-- The field space is an additive group. -/
  [addField : AddCommGroup Field]
  /-- The field space is real linear. -/
  [moduleField : Module ℝ Field]
  /-- The gradient of a discrete velocity. -/
  discreteGradient : K →ₗ[ℝ] Field
  /-- The gradient of a continuous Stokes reconstruction. -/
  reconstructedGradient : H →ₗ[ℝ] Field
  /-- The operator that averages each component on each element. -/
  average : Field →ₗ[ℝ] Field
  /-- The spatial L² seminorm of gradient fields. -/
  normTwo : Seminorm ℝ Field
  /-- The spatial L⁴ seminorm of gradient fields. -/
  normFour : Seminorm ℝ Field
  /-- The gradient error in L² is bounded by the energy error. -/
  energy : ∀ (v : K) f, normTwo (discreteGradient v - reconstructedGradient f) ≤
    ‖(v : V) - J.adjoint f‖
  /-- The field seminorm agrees with the gradient-L⁴ seminorm on differences. -/
  four : ∀ (v : K) f, normFour (discreteGradient v - reconstructedGradient f) =
    G ((v : V) - J.adjoint f)
  /-- Jensen's inequality gives contractivity of the averages in L⁴. -/
  contraction : ∀ g, normFour (average g) ≤ normFour g
  /-- The elementwise Poincaré inequality on the reconstructed gradient. -/
  approximation : ∀ f, normTwo (reconstructedGradient f - average (reconstructedGradient f)) ≤
    C * h * q (J.adjoint f)
  /-- The squared L⁴ inverse bound for an elementwise polynomial. -/
  inverse : ∀ v f, normFour (discreteGradient v - average (reconstructedGradient f)) ^ 2 ≤
    (C / h) * normTwo (discreteGradient v - average (reconstructedGradient f)) ^ 2

attribute [instance] CellGradientData.addField CellGradientData.moduleField

omit [FiniteDimensional ℝ K] in
/-- Bound the difference between a finite element gradient and the cell
averages of a Stokes reconstruction by squaring the polynomial inverse
inequality and applying the L² triangle inequality. -/
theorem CellGradientData.remainder {q : V → ℝ} {G : Seminorm ℝ V} {h C : ℝ}
    (cells : CellGradientData J K q G h C) (hh : 0 < h) (hC : 0 ≤ C) (v : K) (f : H) :
    cells.normFour (cells.discreteGradient v -
      cells.average (cells.reconstructedGradient f)) ^ 2 ≤
      (C / h) * (‖(v : V) - J.adjoint f‖ + C * h * q (J.adjoint f)) ^ 2 := by
  let d := cells.discreteGradient v
  let z := cells.reconstructedGradient f
  have decomp : d - cells.average z = (d - z) + (z - cells.average z) := by abel
  have hTwo : cells.normTwo (d - cells.average z) ≤ ‖(v : V) - J.adjoint f‖ +
      C * h * q (J.adjoint f) := calc
    _ ≤ cells.normTwo (d - z) + cells.normTwo (z - cells.average z) := by
      rw [decomp]
      exact map_add_le_add cells.normTwo _ _
    _ ≤ _ := add_le_add (cells.energy v f) (cells.approximation f)
  exact (cells.inverse v f).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (apply_nonneg cells.normTwo _) hTwo 2) (div_nonneg hC hh.le))

private theorem le_sqrt_mul_of_sq_le {x C X : ℝ} (hC : 0 ≤ C) (hX : 0 ≤ X)
    (hx : x ^ 2 ≤ C * X) : x ≤ Real.sqrt C * Real.sqrt X := by
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  rwa [mul_pow, Real.sq_sqrt hC, Real.sq_sqrt hX]

omit [FiniteDimensional ℝ K] in
/-- Split the gradient difference at the cell averages of the reconstruction.
The two reconstruction terms cost at most twice the original gradient norm. -/
theorem CellGradientData.gradient_error {q : V → ℝ} {G : Seminorm ℝ V} {h C : ℝ}
    (cells : CellGradientData J K q G h C) (hh : 0 < h) (hC : 0 ≤ C)
    (v : K) (f : H) :
    G ((v : V) - J.adjoint f) ≤ Real.sqrt (C / h) *
        (‖(v : V) - J.adjoint f‖ + C * h * q (J.adjoint f)) +
      2 * G (J.adjoint f) := by
  let d := cells.discreteGradient v
  let z := cells.reconstructedGradient f
  let Z := ‖(v : V) - J.adjoint f‖ + C * h * q (J.adjoint f)
  have hZ : 0 ≤ Z := (apply_nonneg cells.normTwo (d - cells.average z)).trans (by
    calc
      _ ≤ cells.normTwo (d - z) + cells.normTwo (z - cells.average z) := by
        rw [show d - cells.average z = (d - z) + (z - cells.average z) by abel]
        exact map_add_le_add cells.normTwo _ _
      _ ≤ _ := add_le_add (cells.energy v f) (cells.approximation f))
  have rem := le_sqrt_mul_of_sq_le (div_nonneg hC hh.le) (sq_nonneg Z)
    (cells.remainder J K hh hC v f)
  rw [Real.sqrt_sq hZ] at rem
  have hg : cells.normFour z = G (J.adjoint f) := by
    simpa only [map_zero, Submodule.coe_zero, zero_sub, map_neg_eq_map] using
      cells.four (0 : K) f
  have havg : cells.normFour (cells.average z - z) ≤
      cells.normFour (cells.average z) + cells.normFour z := by
    simpa only [sub_eq_add_neg, map_neg_eq_map] using
      map_add_le_add cells.normFour (cells.average z) (-z)
  rw [← cells.four v f]
  calc
    cells.normFour (d - z) =
        cells.normFour ((d - cells.average z) + (cells.average z - z)) := by
      congr 1
      abel
    _ ≤ cells.normFour (d - cells.average z) + cells.normFour (cells.average z - z) :=
      map_add_le_add cells.normFour _ _
    _ ≤ Real.sqrt (C / h) * Z + (cells.normFour (cells.average z) + cells.normFour z) :=
      add_le_add rem havg
    _ ≤ Real.sqrt (C / h) * Z + (cells.normFour z + cells.normFour z) :=
      add_le_add_left (add_le_add_right (cells.contraction z) _) _
    _ = _ := by rw [hg]; ring

private theorem le_of_cube_bound {x C X : ℝ} (hC : 0 ≤ C) (hX : 0 ≤ X)
    (hx : x ^ 3 ≤ C * X ^ 3) : x ≤ (1 + C) * X := by
  apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
  rw [mul_pow]
  apply hx.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  nlinarith only [sq_nonneg C, mul_nonneg hC (sq_nonneg C)]

/-- Mesh-independent coefficient in discrete gradient-L⁴ interpolation. -/
noncomputable def gradientCoefficient (C : ℝ) : ℝ :=
  Real.sqrt (C ^ 2 * (1 + C ^ 3)) + Real.sqrt (C ^ 2 * (2 * C ^ 2) ^ 2)

/-- Mesh-independent coefficient in the discrete Agmon inequality. -/
noncomputable def agmonCoefficient (C : ℝ) : ℝ :=
  Real.sqrt (1 + (C * gradientCoefficient C ^ 2) ^ 2)

set_option maxHeartbeats 1000000 in
/-- Element averages of a Stokes reconstruction give the discrete gradient-L⁴
inequality. Applying continuous Gagliardo–Nirenberg to the discrete velocity
and testing its discrete Stokes equation then gives discrete Agmon. The only
approximation used here is the order-h Ritz energy error of the
reconstruction. -/
theorem discrete_sobolev (q : V → ℝ) (L G : Seminorm ℝ V)
    {h C : ℝ} (hh : 0 < h) (hC : 0 ≤ C)
    (hq : ∀ f, 0 ≤ q (J.adjoint f)) (hreg : ∀ f, q (J.adjoint f) ≤ C * ‖f‖)
    (hRitzEnergy : ∀ f, ‖J.adjoint f - K.starProjection (J.adjoint f)‖ ≤ C * h * q (J.adjoint f))
    (hInverse : ∀ w : K, ‖w‖ ≤ (C / h) * ‖J w‖)
    (cells : CellGradientData J K q G h C)
    (hGN : ∀ (v : K) f, L ((v : V) - J.adjoint f) ^ 3 ≤
      C * ‖J ((v : V) - J.adjoint f)‖ * G ((v : V) - J.adjoint f) ^ 2)
    (hInterpEnergy : ∀ f, G (J.adjoint f) ^ 2 ≤ C * ‖J.adjoint f‖ * q (J.adjoint f))
    (v : K) :
    let a := ‖J v‖
    let b := ‖discreteStokes J K hJ v‖
    L v ≤ agmonCoefficient C * Real.sqrt (a * b) ∧
      G v ≤ gradientCoefficient C * Real.sqrt (‖v‖ * b) := by
  dsimp only
  let load := discreteStokes J K hJ v
  let a := ‖J v‖
  let b := ‖load‖
  let z := J.adjoint (load : H)
  let d := cells.discreteGradient v
  let g := cells.reconstructedGradient (load : H)
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hqz : 0 ≤ q z := hq _
  have hQ : q z ≤ C * b := hreg _
  have hinv := discreteStokes_inverse J K hJ (d := C / h)
    (div_nonneg hC hh.le) hInverse v
  have hstep : h * b ≤ C * ‖v‖ := by
    have hi := mul_le_mul_of_nonneg_left hinv.1 hh.le
    convert hi using 1
    field_simp
  have hzRitz : K.starProjection z = (v : V) :=
    congrArg Subtype.val (ritz_reconstruction J K hJ v)
  have hEnergyRitz : ‖z - v‖ ≤ C ^ 2 * h * b := calc
    _ = ‖z - K.starProjection z‖ := by rw [hzRitz]
    _ ≤ C * h * q z := hRitzEnergy _
    _ ≤ C * h * (C * b) := by gcongr
    _ = _ := by ring
  have hz : ‖z‖ ≤ (1 + C ^ 3) * ‖v‖ := calc
    _ = ‖(z - v) + (v : V)‖ := by rw [sub_add_cancel]
    _ ≤ ‖z - v‖ + ‖v‖ := norm_add_le _ _
    _ ≤ C ^ 2 * (h * b) + ‖v‖ := by
      rw [← mul_assoc]
      exact add_le_add_right hEnergyRitz _
    _ ≤ C ^ 2 * (C * ‖v‖) + ‖v‖ := by gcongr
    _ = _ := by ring
  have hGradZ : G z ^ 2 ≤ C ^ 2 * (1 + C ^ 3) * (‖v‖ * b) := calc
    _ ≤ C * ‖z‖ * q z := hInterpEnergy _
    _ ≤ C * ((1 + C ^ 3) * ‖v‖) * (C * b) := by gcongr
    _ = _ := by ring
  have hGradD : cells.normFour (d - cells.average g) ^ 2 ≤
      C ^ 2 * (2 * C ^ 2) ^ 2 * (‖v‖ * b) := calc
    _ ≤ (C / h) * (‖(v : V) - z‖ + C * h * q z) ^ 2 := cells.remainder J K hh hC v _
    _ ≤ (C / h) * ((2 * C ^ 2) * h * b) ^ 2 := by
      have he : ‖(v : V) - z‖ ≤ C ^ 2 * h * b := by rwa [norm_sub_rev]
      have qB : C * h * q z ≤ C ^ 2 * h * b := calc
        _ ≤ C * h * (C * b) := by gcongr
        _ = _ := by ring
      apply mul_le_mul_of_nonneg_left _ (div_nonneg hC hh.le)
      apply pow_le_pow_left₀ (by positivity) _
      linarith only [he, qB]
    _ = C * (2 * C ^ 2) ^ 2 * (h * b) * b := by field_simp
    _ ≤ C * (2 * C ^ 2) ^ 2 * (C * ‖v‖) * b := by gcongr
    _ = _ := by ring
  have hd : cells.normFour d = G v := by
    simpa only [map_zero, sub_zero] using cells.four v (0 : H)
  have hg : cells.normFour g = G z := by
    simpa only [map_zero, Submodule.coe_zero, zero_sub, map_neg_eq_map] using
      cells.four (0 : K) (load : H)
  have gradient : G v ≤ gradientCoefficient C * Real.sqrt (‖v‖ * b) := calc
    _ = cells.normFour ((d - cells.average g) + cells.average g) := by rw [sub_add_cancel, hd]
    _ ≤ cells.normFour (d - cells.average g) + cells.normFour (cells.average g) :=
      map_add_le_add cells.normFour _ _
    _ ≤ cells.normFour (d - cells.average g) + G z := by
      rw [← hg]
      exact add_le_add_left (cells.contraction g) _
    _ ≤ _ := by
      unfold gradientCoefficient
      rw [add_mul]
      rw [add_comm (cells.normFour (d - cells.average g)) (G z)]
      exact add_le_add (le_sqrt_mul_of_sq_le (by positivity) (by positivity) hGradZ)
        (le_sqrt_mul_of_sq_le (by positivity) (by positivity) hGradD)
  refine ⟨?_, gradient⟩
  have henergy : ‖v‖ ^ 2 ≤ a * b := calc
    _ = ⟪v, v⟫ := (real_inner_self_eq_norm_sq _).symm
    _ = ⟪(load : H), J v⟫ := (discreteStokes_inner J K hJ v v).symm
    _ ≤ ‖(load : H)‖ * ‖J v‖ := real_inner_le_norm _ _
    _ = _ := by change b * a = a * b; ring
  have hgn : L v ^ 3 ≤ C * a * G v ^ 2 := by
    simpa only [map_zero, sub_zero] using hGN v (0 : H)
  have hsquare : G v ^ 2 ≤ gradientCoefficient C ^ 2 * (‖v‖ * b) := by
    have hh := pow_le_pow_left₀ (apply_nonneg G _) gradient 2
    rwa [mul_pow, Real.sq_sqrt (by positivity)] at hh
  have hc : 0 ≤ gradientCoefficient C := by unfold gradientCoefficient; positivity
  apply le_sqrt_mul_of_sq_le (by positivity) (mul_nonneg ha hb)
  apply le_of_cube_bound (sq_nonneg (C * gradientCoefficient C ^ 2)) (mul_nonneg ha hb)
  calc
    (L v ^ 2) ^ 3 = (L v ^ 3) ^ 2 := by ring
    _ ≤ (C * a * G v ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hgn 2
    _ ≤ (C * a * (gradientCoefficient C ^ 2 * (‖v‖ * b))) ^ 2 := by gcongr
    _ = (C * gradientCoefficient C ^ 2) ^ 2 * (a ^ 2 * b ^ 2) * ‖v‖ ^ 2 := by ring
    _ ≤ (C * gradientCoefficient C ^ 2) ^ 2 * (a ^ 2 * b ^ 2) * (a * b) := by gcongr
    _ = _ := by ring

end DiscreteSobolev

section StokesConsequences

variable (J : V →L[ℝ] H) (K : Submodule ℝ V) [FiniteDimensional ℝ K]
variable [CompleteSpace V] [CompleteSpace H]

/-- The Ritz estimate gives operator-norm convergence of the lifted inverse
discrete Stokes operator on the common mass space. Its realization is
`J ∘ Rₕ ∘ J†`, while the continuous inverse is `J ∘ J†`. -/
theorem stokes_inverse_approximation (q : V → ℝ)
    {h Cₐ Cᵣ : ℝ} (hh : 0 ≤ h) (hCₐ : 0 ≤ Cₐ) (hCᵣ : 0 ≤ Cᵣ)
    (hF : ∀ f, ‖J.adjoint f - K.starProjection (J.adjoint f)‖ ≤ Cₐ * h * q (J.adjoint f))
    (hreg : ∀ f, q (J.adjoint f) ≤ Cᵣ * ‖f‖) :
    ‖J.comp (K.starProjection.comp J.adjoint) - J.comp J.adjoint‖ ≤
      ((Cₐ ^ 2 * Cᵣ + Cₐ) * Cᵣ) * h ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro f
  let u := J.adjoint f
  let e := u - K.starProjection u
  have hm : ‖J e‖ ≤ (Cₐ ^ 2 * Cᵣ + Cₐ) * h ^ 2 * q u :=
    (le_add_of_nonneg_right (mul_nonneg hh (norm_nonneg e))).trans
      (ritz_error J K q u hh hCₐ hCᵣ (hF f) hF hreg)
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
theorem initial_discrete_graph_bound (q : V → ℝ)
    {h Cᵢ Cₐ Cᵣ : ℝ} (hh : 0 < h) (hCᵢ : 0 ≤ Cᵢ) (hCₐ : 0 ≤ Cₐ) (hCᵣ : 0 ≤ Cᵣ)
    (hInverse : ∀ w : K, ‖w‖ ≤ (Cᵢ / h) * ‖J w‖)
    (hF : ∀ f, ‖J.adjoint f - K.starProjection (J.adjoint f)‖ ≤ Cₐ * h * q (J.adjoint f))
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
      (stokes_inverse_approximation J K q hh.le hCₐ hCᵣ hF hreg) (norm_nonneg _))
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
