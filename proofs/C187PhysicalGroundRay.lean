/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Authors: Mark Gladden
-/

module

public import C187DiagonalNorm
public import C187PhysicalWeakResolvent
import all C187PhysicalWeakResolvent

/-! From a simple largest inverse eigenvalue to the minimizing ray of the
actual perturbed closed oscillator form. -/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace C187.PassB

variable {N M : ℕ}

set_option maxHeartbeats 1000000

/-- The forward weak inverse identities on the physical form domain at coupling `g`. -/
def PhysicalWeakResolventEquation (ωx ωy g : ℝ) (w : KatoPlane → ℝ) (shift : ℝ)
    (R : ConfigurationL2 N M →L[ℝ] ConfigurationL2 N M) : Prop :=
  ∀ f, R f ∈ physicalFormDomain ωx ωy w ∧
    ∀ v ∈ physicalFormDomain ωx ωy w,
      physicalForm ωx ωy g w (R f) v + shift * ⟪R f, v⟫_ℝ = ⟪f, v⟫_ℝ

/-- A positive inverse eigenvalue `eigenvalue` gives a physical form-domain eigenmode
with energy `eigenvalue⁻¹ - shift`. The proof uses the exact closed graph realization. -/
theorem physicalWeakEigenmode_of_inverseEigenpair
    {w : KatoPlane → ℝ} (hw : Measurable w) (hrel : PhysicalRelativePairBound N M w)
    {ωx ωy g shift : ℝ} {R : ConfigurationL2 N M →L[ℝ] ConfigurationL2 N M}
    (hR : PhysicalWeakResolventEquation ωx ωy g w shift R)
    {u : ConfigurationL2 N M} {eigenvalue : ℝ} (hInvPos : 0 < eigenvalue) (hEig : R u = eigenvalue • u) :
    u ∈ physicalFormDomain ωx ωy w ∧
      ∀ v ∈ physicalFormDomain ωx ωy w,
        physicalForm ωx ωy g w u v = (eigenvalue⁻¹ - shift) * ⟪u, v⟫_ℝ := by
  let H := ConfigurationL2 N M
  let J := oscillatorHilbertState N M ωx ωy
  let A := shiftedFormBilin hw hrel ωx ωy g shift
  have hA (x y : oscillatorHilbertGraph N M ωx ωy) :
      A x y = physicalForm ωx ωy g w (J x) (J y) + shift * ⟪J x, J y⟫_ℝ :=
    shiftedFormBilin_apply hw hrel x y
  obtain ⟨z, hz⟩ := exists_oscillatorHilbertState_eq hrel (hR u).1
  change J z = R u at hz
  have hx : J (eigenvalue⁻¹ • z) = u := by
    rw [map_smul, hz, hEig, smul_smul, inv_mul_cancel₀ hInvPos.ne', one_smul]
  refine ⟨hx ▸ oscillatorHilbertState_mem_formDomain hrel (eigenvalue⁻¹ • z), ?_⟩
  intro v hv
  obtain ⟨y, hy⟩ := exists_oscillatorHilbertState_eq hrel hv
  change J y = v at hy
  subst v
  have hAz : A z y = ⟪u, J y⟫_ℝ := calc
    _ = physicalForm ωx ωy g w (J z) (J y) + shift * ⟪J z, J y⟫_ℝ := hA z y
    _ = physicalForm ωx ωy g w (R u) (J y) + shift * ⟪R u, J y⟫_ℝ :=
      congrArg (fun q : H ↦ physicalForm ωx ωy g w q (J y) + shift * ⟪q, J y⟫_ℝ) hz
    _ = _ := (hR u).2 (J y) (oscillatorHilbertState_mem_formDomain hrel y)
  have hshifted : physicalForm ωx ωy g w u (J y) + shift * ⟪u, J y⟫_ℝ =
      eigenvalue⁻¹ * ⟪u, J y⟫_ℝ := calc
    _ = physicalForm ωx ωy g w (J (eigenvalue⁻¹ • z)) (J y) + shift * ⟪J (eigenvalue⁻¹ • z), J y⟫_ℝ :=
      congrArg (fun q : H ↦ physicalForm ωx ωy g w q (J y) + shift * ⟪q, J y⟫_ℝ) hx.symm
    _ = A (eigenvalue⁻¹ • z) y := (hA _ _).symm
    _ = eigenvalue⁻¹ * A z y := by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    _ = _ := congrArg (eigenvalue⁻¹ * ·) hAz
  rw [sub_mul]
  exact eq_sub_of_add_eq hshifted

/-- An inverse norm bound transfers to the actual perturbed Rayleigh quotient.
Coercivity in the graph controls the equality case at the same mass shift. -/
theorem physicalRayleighBound_of_inverseBound
    {w : KatoPlane → ℝ} (hw : Measurable w) (hrel : PhysicalRelativePairBound N M w)
    {ωx ωy g shift : ℝ} {R : ConfigurationL2 N M →L[ℝ] ConfigurationL2 N M}
    (hR : PhysicalWeakResolventEquation ωx ωy g w shift R)
    (hcoercive : ∀ z : oscillatorHilbertGraph N M ωx ωy,
      (1 / 4 : ℝ) * ‖z‖ ^ 2 ≤
        shiftedPhysicalEnergy ωx ωy g w shift (oscillatorHilbertState N M ωx ωy z))
    {u : ConfigurationL2 N M} (hu : u ∈ physicalFormDomain ωx ωy w)
    {k : ℝ} (hk : 0 < k) (hb : ‖R u‖ ≤ k⁻¹ * ‖u‖) :
    (k - shift) * ‖u‖ ^ 2 ≤ physicalForm ωx ωy g w u u ∧
      (physicalForm ωx ωy g w u u = (k - shift) * ‖u‖ ^ 2 → R u = k⁻¹ • u) := by
  let H := ConfigurationL2 N M
  let J := oscillatorHilbertState N M ωx ωy
  let A := shiftedFormBilin hw hrel ωx ωy g shift
  have hA (x y : oscillatorHilbertGraph N M ωx ωy) :
      A x y = physicalForm ωx ωy g w (J x) (J y) + shift * ⟪J x, J y⟫_ℝ :=
    shiftedFormBilin_apply hw hrel x y
  have hSymm x y : A x y = A y x := by
    calc
      _ = physicalForm ωx ωy g w (J x) (J y) + shift * ⟪J x, J y⟫_ℝ := hA x y
      _ = physicalForm ωx ωy g w (J y) (J x) + shift * ⟪J y, J x⟫_ℝ := by
        rw [physicalForm_symmetric ωx ωy g w (J x) (J y), real_inner_comm (J x) (J y)]
      _ = _ := (hA y x).symm
  have hPos (z : oscillatorHilbertGraph N M ωx ωy) : (1 / 4 : ℝ) * ‖J z‖ ^ 2 ≤ A z z := by
    have hNorm : ‖J z‖ ≤ ‖z‖ := by
      change ‖z.val.fst‖ ≤ ‖z.val‖
      exact WithLp.norm_fst_le _ z.val
    have hSquare := (sq_le_sq₀ (norm_nonneg (J z)) (norm_nonneg z)).mpr hNorm
    have hz : A z z = shiftedPhysicalEnergy ωx ωy g w shift (J z) :=
      (hA z z).trans (congrArg (fun r : ℝ ↦ physicalForm ωx ωy g w (J z) (J z) + shift * r)
        (real_inner_self_eq_norm_sq (J z)))
    exact (mul_le_mul_of_nonneg_left hSquare (by norm_num)).trans ((hcoercive z).trans_eq hz.symm)
  obtain ⟨x, hx⟩ := exists_oscillatorHilbertState_eq hrel hu
  obtain ⟨y, hy⟩ := exists_oscillatorHilbertState_eq hrel (hR u).1
  change J x = u at hx
  change J y = R u at hy
  have hsolve (z : oscillatorHilbertGraph N M ωx ωy) : A y z = ⟪J x, J z⟫_ℝ := calc
    _ = physicalForm ωx ωy g w (J y) (J z) + shift * ⟪J y, J z⟫_ℝ := hA y z
    _ = physicalForm ωx ωy g w (R u) (J z) + shift * ⟪R u, J z⟫_ℝ :=
      congrArg (fun q : H ↦ physicalForm ωx ωy g w q (J z) + shift * ⟪q, J z⟫_ℝ) hy
    _ = ⟪u, J z⟫_ℝ := (hR u).2 _ (oscillatorHilbertState_mem_formDomain hrel z)
    _ = _ := congrArg (fun q : H ↦ ⟪q, J z⟫_ℝ) hx.symm
  have hb' : ‖J y‖ ≤ k⁻¹ * ‖J x‖ := by rwa [hy, hx]
  have hAx : A x x = physicalForm ωx ωy g w u u + shift * ‖u‖ ^ 2 := calc
    _ = physicalForm ωx ωy g w (J x) (J x) + shift * ⟪J x, J x⟫_ℝ := hA x x
    _ = physicalForm ωx ωy g w u u + shift * ⟪u, u⟫_ℝ :=
      congrArg (fun q : H ↦ physicalForm ωx ωy g w q q + shift * ⟪q, q⟫_ℝ) hx
    _ = _ := by rw [real_inner_self_eq_norm_sq]
  have h := shifted_form_bound_of_inverse_bound A J.toLinearMap hSymm
    (by norm_num : (0 : ℝ) < 1 / 4) hPos x y hk hsolve hb'
  change k * ‖J x‖ ^ 2 ≤ A x x ∧
    (A x x = k * ‖J x‖ ^ 2 → J y = k⁻¹ • J x) at h
  rw [hAx, hx, hy] at h
  constructor
  · rw [sub_mul]
    exact sub_le_iff_le_add.mpr h.1
  · intro heq
    apply h.2
    rw [heq, sub_mul, sub_add_cancel]

/-- A unit simple top eigenpair of the exact physical weak inverse is the
unit physical ground state. Equality in the sharp form bound is precisely its ray. -/
theorem physicalGroundRay_of_topInverseEigenpair
    {w : KatoPlane → ℝ} (hw : Measurable w) (hrel : PhysicalRelativePairBound N M w)
    {ωx ωy g shift : ℝ} {R : ConfigurationL2 N M →L[ℝ] ConfigurationL2 N M}
    (hR : PhysicalWeakResolventEquation ωx ωy g w shift R)
    (hcoercive : ∀ z : oscillatorHilbertGraph N M ωx ωy,
      (1 / 4 : ℝ) * ‖z‖ ^ 2 ≤
        shiftedPhysicalEnergy ωx ωy g w shift (oscillatorHilbertState N M ωx ωy z))
    {ψ : ConfigurationL2 N M} (hψ : ‖ψ‖ = 1) (hInvPos : 0 < ‖R‖)
    (hEig : R ψ = ‖R‖ • ψ)
    (hSimple : ∀ v : ConfigurationL2 N M, R v = ‖R‖ • v → ∃ c : ℝ, v = c • ψ) :
    let E := ‖R‖⁻¹ - shift
    ψ ∈ physicalFormDomain ωx ωy w ∧ ‖ψ‖ = 1 ∧
      (∀ v ∈ physicalFormDomain ωx ωy w,
        physicalForm ωx ωy g w ψ v = E * ⟪ψ, v⟫_ℝ) ∧
      (∀ v : ConfigurationL2 N M, v ∈ physicalFormDomain ωx ωy w →
        E * ‖v‖ ^ 2 ≤ physicalForm ωx ωy g w v v) ∧
      (∀ v : ConfigurationL2 N M, v ∈ physicalFormDomain ωx ωy w →
        (physicalForm ωx ωy g w v v = E * ‖v‖ ^ 2 ↔ ∃ c : ℝ, v = c • ψ)) := by
  dsimp only
  have hMode := physicalWeakEigenmode_of_inverseEigenpair hw hrel hR hInvPos hEig
  refine ⟨hMode.1, hψ, hMode.2, ?_, ?_⟩
  · intro v hv
    have h := physicalRayleighBound_of_inverseBound hw hrel hR hcoercive hv
      (inv_pos.mpr hInvPos) (by simpa only [inv_inv] using R.le_opNorm v)
    exact h.1
  · intro v hv
    constructor
    · intro heq
      have h := physicalRayleighBound_of_inverseBound hw hrel hR hcoercive hv
        (inv_pos.mpr hInvPos) (by simpa only [inv_inv] using R.le_opNorm v)
      exact hSimple v (by simpa only [inv_inv] using h.2 heq)
    · rintro ⟨c, rfl⟩
      have hEig' : R (c • ψ) = ‖R‖ • (c • ψ) := by
        simp only [map_smul, hEig, smul_smul, mul_comm c ‖R‖]
      have hMode' := physicalWeakEigenmode_of_inverseEigenpair hw hrel hR hInvPos hEig'
      exact (hMode'.2 _ hMode'.1).trans
        (congrArg ((‖R‖⁻¹ - shift) * ·) (real_inner_self_eq_norm_sq _))

end C187.PassB

end
