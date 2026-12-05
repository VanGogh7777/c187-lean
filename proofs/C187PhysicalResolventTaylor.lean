/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Authors: Mark Gladden
-/

module

public import C187AffineInverseLaw
public import C187CompactHilbertState
public import C187UniformPhysicalShift
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import all C187CompactWeakResolvent
import Mathlib.Tactic.Ring

/-! Operator-norm expansion of the physical Kato form resolvent at zero coupling. -/

@[expose] public section

open MeasureTheory InnerProductSpace
open scoped InnerProductSpace
set_option maxHeartbeats 1000000

namespace C187.PassB

private theorem affine_of_inner {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (L B E : X →L[ℝ] X) (g : ℝ)
    (h : ∀ z y : X, ⟪L z, y⟫_ℝ =
      ⟪B z, y⟫_ℝ + g * (⟪E z, y⟫_ℝ - ⟪B z, y⟫_ℝ)) :
    L = B + g • (E - B) := by
  apply ContinuousLinearMap.ext
  intro z
  apply ext_inner_right (𝕜 := ℝ)
  intro y
  change ⟪L z, y⟫_ℝ = ⟪B z + g • (E z - B z), y⟫_ℝ
  rw [inner_add_left, real_inner_smul_left, inner_sub_left]
  exact h z y

private theorem inverse_norm_le_four {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] (e : X ≃L[ℝ] X)
    (h : ∀ z : X, (1 / 4 : ℝ) * ‖z‖ ^ 2 ≤ ⟪e z, z⟫_ℝ) :
    ‖e.symm.toContinuousLinearMap‖ ≤ 4 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro f
  let z := e.symm f
  change ‖z‖ ≤ 4 * ‖f‖
  have he : e z = f := e.apply_symm_apply f
  have hzBound := h z
  rw [he] at hzBound
  have hh := hzBound.trans (real_inner_le_norm f z)
  by_cases hz : ‖z‖ = 0
  · rw [hz]
    positivity
  have hz' : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz)
  have hp : ((1 / 4 : ℝ) * ‖z‖) * ‖z‖ ≤ ‖f‖ * ‖z‖ := by
    simpa only [pow_two, mul_assoc] using hh
  have hb := (mul_le_mul_iff_left₀ hz').mp hp
  linarith

private theorem graph_inverse_taylor {X H : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (J : X →L[ℝ] H) (form : ℝ → X → X → ℝ) {G : ℝ} (hG : 1 ≤ G)
    (hforms : ∀ g, |g| ≤ G → ∃ A : X →L[ℝ] X →L[ℝ] ℝ,
      IsCoercive A ∧ ∀ x y, A x y = form g x y)
    (hdiag : ∀ g, |g| ≤ G → ∀ x, (1 / 4 : ℝ) * ‖x‖ ^ 2 ≤ form g x x)
    (haff : ∀ g x y, form g x y = form 0 x y + g * (form 1 x y - form 0 x y)) :
    ∃ (S : ℝ → H →L[ℝ] X) (D : H →L[ℝ] H) (C : ℝ), 0 ≤ C ∧
      ∀ g, |g| ≤ G →
        (∀ f : H, (∀ y, form g (S g f) y = ⟪f, J y⟫_ℝ) ∧
          ∀ x, (∀ y, form g x y = ⟪f, J y⟫_ℝ) → x = S g f) ∧
        ‖J.comp (S g) - J.comp (S 0) - g • D‖ ≤ C * g ^ 2 := by
  let A (g : ℝ) (hg : |g| ≤ G) : X →L[ℝ] X →L[ℝ] ℝ := Classical.choose (hforms g hg)
  have hA (g : ℝ) (hg : |g| ≤ G) : IsCoercive (A g hg) :=
    (Classical.choose_spec (hforms g hg)).1
  let e (g : ℝ) (hg : |g| ≤ G) : X ≃L[ℝ] X :=
    (hA g hg).continuousLinearEquivOfBilin
  have hE (g : ℝ) (hg : |g| ≤ G) (x y : X) : ⟪e g hg x, y⟫_ℝ = form g x y :=
    ((hA g hg).continuousLinearEquivOfBilin_apply x y).trans
      ((Classical.choose_spec (hforms g hg)).2 x y)
  have hzero : |(0 : ℝ)| ≤ G := by rw [abs_zero]; linarith
  have hone : |(1 : ℝ)| ≤ G := by simpa only [abs_one] using hG
  let B := (e 0 hzero).toContinuousLinearMap
  let W := (e 1 hone).toContinuousLinearMap - B
  have hAff (g : ℝ) (hg : |g| ≤ G) :
      (e g hg).toContinuousLinearMap = B + g • W := by
    refine affine_of_inner (e g hg).toContinuousLinearMap B (e 1 hone).toContinuousLinearMap
      g (fun x y ↦ ?_)
    change ⟪e g hg x, y⟫_ℝ = ⟪e 0 hzero x, y⟫_ℝ +
      g * (⟪e 1 hone x, y⟫_ℝ - ⟪e 0 hzero x, y⟫_ℝ)
    rw [hE g hg, hE 1 hone, hE 0 hzero]
    exact haff g x y
  have hInv (g : ℝ) (hg : |g| ≤ G) : ‖(e g hg).symm.toContinuousLinearMap‖ ≤ 4 :=
    inverse_norm_le_four (e g hg) fun x ↦ (hdiag g hg x).trans_eq (hE g hg x x).symm
  let S (g : ℝ) : H →L[ℝ] X :=
    if hg : |g| ≤ G then (e g hg).symm.toContinuousLinearMap.comp J.adjoint else 0
  have hS (g : ℝ) (hg : |g| ≤ G) (f : H) : S g f = (e g hg).symm (J.adjoint f) := by
    simp only [S, dite_eq_left hg, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  have hEq (g : ℝ) (hg : |g| ≤ G) (f : H) (y : X) : form g (S g f) y = ⟪f, J y⟫_ℝ := by
    rw [← hE g hg, hS g hg, (e g hg).apply_symm_apply, J.adjoint_inner_left]
  let P := (e 0 hzero).symm.toContinuousLinearMap
  let D := -J.comp ((P * W * P).comp J.adjoint)
  let C := ‖J‖ * ‖J.adjoint‖ * (64 * ‖W‖ ^ 2)
  refine ⟨S, D, C, by dsimp [C]; positivity, fun g hg ↦ ⟨fun f ↦ ⟨hEq g hg f, ?_⟩, ?_⟩⟩
  · intro x hx
    have heq : e g hg x = J.adjoint f := by
      apply ext_inner_right (𝕜 := ℝ)
      intro y
      rw [hE g hg, J.adjoint_inner_left]
      exact hx y
    rw [hS g hg, ← heq, (e g hg).symm_apply_apply]
  · simp only [S, dite_eq_left hg, dite_eq_left hzero]
    change ‖J.comp ((e g hg).symm.toContinuousLinearMap.comp J.adjoint) -
      J.comp (P.comp J.adjoint) - g • (-J.comp ((P * W * P).comp J.adjoint))‖ ≤ C * g ^ 2
    rw [smul_neg, sub_neg_eq_add]
    have h := compressed_affineInverse_firstOrder_norm_le J J.adjoint B W
      (e 0 hzero) (e g hg) g rfl (hAff g hg) (hInv 0 hzero) (hInv g hg)
    dsimp only at h
    refine h.trans_eq ?_
    dsimp [C]
    ring

/-- A common mass shift gives the physical bounded-interval resolvent family
an exact first-order operator-norm expansion with a quadratic remainder. -/
theorem exists_firstOrder_physicalWeakResolvent_withCoercivity {N M : ℕ} {w : KatoPlane → ℝ}
    (hw : Measurable w) (hrel : PhysicalRelativePairBound N M w)
    {ωx ωy : ℝ} (hx : 0 < ωx) (hy : 0 < ωy) {G : ℝ} (hG : 0 ≤ G) :
    let H := ConfigurationL2 N M
    ∃ s > (0 : ℝ), ∃ (R : ℝ → H →L[ℝ] H) (D : H →L[ℝ] H), ∃ C ≥ (0 : ℝ),
      (∀ g, |g| ≤ G → ∀ z : oscillatorHilbertGraph N M ωx ωy,
        (1 / 4 : ℝ) * ‖z‖ ^ 2 ≤
          shiftedPhysicalEnergy ωx ωy g w s (oscillatorHilbertState N M ωx ωy z)) ∧
      ∀ g : ℝ, |g| ≤ G →
        IsCompactOperator (R g) ∧ IsSelfAdjoint (R g) ∧
        (∀ f : H, 0 ≤ ⟪R g f, f⟫_ℝ) ∧
        (∀ f, R g f ∈ physicalFormDomain ωx ωy w ∧
          (∀ v ∈ physicalFormDomain ωx ωy w,
            physicalForm ωx ωy g w (R g f) v +
              s * ⟪R g f, v⟫_ℝ = ⟪f, v⟫_ℝ) ∧
          (∀ u ∈ physicalFormDomain ωx ωy w,
            (∀ v ∈ physicalFormDomain ωx ωy w,
              physicalForm ωx ωy g w u v + s * ⟪u, v⟫_ℝ = ⟪f, v⟫_ℝ) → u = R g f)) ∧
        ‖R g - R 0 - g • D‖ ≤ C * g ^ 2 := by
  let H : Type := ConfigurationL2 N M
  let X : Type := oscillatorHilbertGraph N M ωx ωy
  let J : X →L[ℝ] H := oscillatorHilbertState N M ωx ωy
  let bound := max G 1
  have hBound : 0 ≤ bound := hG.trans (le_max_left G 1)
  obtain ⟨s, hs, hlo⟩ := exists_uniform_physicalCoerciveShift hrel ωx ωy hBound
  let form (g : ℝ) (x y : X) : ℝ :=
    physicalForm ωx ωy g w (J x) (J y) + s * ⟪J x, J y⟫_ℝ
  have hforms (g : ℝ) (hg : |g| ≤ bound) :
      ∃ A : X →L[ℝ] X →L[ℝ] ℝ, IsCoercive A ∧ ∀ x y, A x y = form g x y :=
    exists_coercive_graphBilin_at_shift hw hrel ωx ωy g s (hlo g hg)
  have hdiag (g : ℝ) (hg : |g| ≤ bound) (x : X) :
      (1 / 4 : ℝ) * ‖x‖ ^ 2 ≤ form g x x := by
    unfold form
    rw [real_inner_self_eq_norm_sq]
    exact hlo g hg x
  have haff (g : ℝ) (x y : X) : form g x y = form 0 x y + g * (form 1 x y - form 0 x y) := by
    unfold form physicalForm weightedSchrodingerForm
    ring
  obtain ⟨S, D, C, hC, hS⟩ :=
    graph_inverse_taylor (X := X) (H := H) J form (le_max_right G 1) hforms hdiag haff
  let R (g : ℝ) : H →L[ℝ] H := J.comp (S g)
  refine ⟨s, hs, R, D, C, hC,
    fun g hg z ↦ hlo g (hg.trans (le_max_left G 1)) z, fun g hg ↦ ?_⟩
  have hgb := hg.trans (le_max_left G 1)
  obtain ⟨heq, herr⟩ := hS g hgb
  have hDom (f : H) : R g f ∈ physicalFormDomain ωx ωy w :=
    oscillatorHilbertState_mem_formDomain hrel (S g f)
  have hTest (f v : H) (hv : v ∈ physicalFormDomain ωx ωy w) :
      physicalForm ωx ωy g w (R g f) v + s * ⟪R g f, v⟫_ℝ = ⟪f, v⟫_ℝ := by
    obtain ⟨y, rfl⟩ := exists_oscillatorHilbertState_eq hrel hv
    exact (heq f).1 y
  refine ⟨(isCompactOperator_oscillatorHilbertState hx hy).comp_clm (S g),
    physicalWeakResolvent_isSelfAdjoint (fun f ↦ ⟨hDom f, hTest f⟩), ?_,
    fun f ↦ ⟨hDom f, hTest f, ?_⟩, herr⟩
  · intro f
    have hnonneg : 0 ≤ form g (S g f) (S g f) :=
      (mul_nonneg (by norm_num) (sq_nonneg _)).trans (hdiag g hgb (S g f))
    rw [(heq f).1 (S g f)] at hnonneg
    exact (real_inner_comm (R g f) f) ▸ hnonneg
  · intro u hu hsol
    obtain ⟨x, rfl⟩ := exists_oscillatorHilbertState_eq hrel hu
    have hx' := (heq f).2 x fun y ↦ hsol _ (oscillatorHilbertState_mem_formDomain hrel y)
    exact congrArg J hx'

/-- A common mass shift gives the physical bounded-interval resolvent family
an exact first-order operator-norm expansion with a quadratic remainder. -/
theorem exists_firstOrder_physicalWeakResolvent {N M : ℕ} {w : KatoPlane → ℝ}
    (hw : Measurable w) (hrel : PhysicalRelativePairBound N M w)
    {ωx ωy : ℝ} (hx : 0 < ωx) (hy : 0 < ωy) {G : ℝ} (hG : 0 ≤ G) :
    let H := ConfigurationL2 N M
    ∃ s > (0 : ℝ), ∃ (R : ℝ → H →L[ℝ] H) (D : H →L[ℝ] H), ∃ C ≥ (0 : ℝ),
      ∀ g : ℝ, |g| ≤ G →
        IsCompactOperator (R g) ∧ IsSelfAdjoint (R g) ∧
        (∀ f : H, 0 ≤ ⟪R g f, f⟫_ℝ) ∧
        (∀ f, R g f ∈ physicalFormDomain ωx ωy w ∧
          (∀ v ∈ physicalFormDomain ωx ωy w,
            physicalForm ωx ωy g w (R g f) v +
              s * ⟪R g f, v⟫_ℝ = ⟪f, v⟫_ℝ) ∧
          (∀ u ∈ physicalFormDomain ωx ωy w,
            (∀ v ∈ physicalFormDomain ωx ωy w,
              physicalForm ωx ωy g w u v + s * ⟪u, v⟫_ℝ = ⟪f, v⟫_ℝ) → u = R g f)) ∧
        ‖R g - R 0 - g • D‖ ≤ C * g ^ 2 := by
  obtain ⟨s, hs, R, D, C, hC, _, hRest⟩ :=
    exists_firstOrder_physicalWeakResolvent_withCoercivity hw hrel hx hy hG
  exact ⟨s, hs, R, D, C, hC, hRest⟩

end C187.PassB

end
