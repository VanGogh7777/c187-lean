/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Authors: Mark Gladden
-/

module

public import C187NativeGraphBasics

@[expose] public section


/-! Positive real ambient inverses on the native bounded-cutoff graph. -/

open scoped InnerProductSpace

namespace C187.PassB

variable {N M : ℕ} {ωx ωy : ℝ}
local notation "Graph" => oscillatorHilbertGraph N M ωx ωy
local notation "State" => ConfigurationL2 N M
local notation "J" => oscillatorHilbertState N M ωx ωy

set_option maxHeartbeats 400000 in
/-- A larger mass shift has an exact weak inverse for the same bounded physical form. -/
theorem exists_native_cutoff_mass_inverse
    {B : Graph →L[ℝ] Graph →L[ℝ] ℝ}
    (hB : ∀ z, (1 / 4 : ℝ) * ‖z‖ * ‖z‖ ≤ B z z)
    (hSym : ∀ x y, B x y = B y x) {q : ℝ} (hq : 0 ≤ q) :
    ∃ C : Graph →L[ℝ] Graph →L[ℝ] ℝ, ∃ S : State →L[ℝ] Graph,
      (∀ x y, C x y = B x y + q * ⟪J x, J y⟫_ℝ) ∧
      (∀ x y, C x y = C y x) ∧
      (∀ z, (1 / 4 : ℝ) * ‖z‖ * ‖z‖ ≤ C z z) ∧
      (∀ f y, C (S f) y = ⟪f, J y⟫_ℝ) := by
  let Q : LinearMap.BilinForm ℝ Graph := weakGraphInnerPull (J).toLinearMap
  have hProj (x : Graph) : ‖J x‖ ≤ ‖x‖ := by
    change ‖x.val.fst‖ ≤ ‖x.val‖
    exact WithLp.norm_fst_le _ x.val
  have hBound (x y : Graph) : ‖Q x y‖ ≤ 1 * ‖x‖ * ‖y‖ := by
    have hRead : Q x y = ⟪J x, J y⟫_ℝ := weakGraphInnerPull_apply (J).toLinearMap x y
    rw [hRead, Real.norm_eq_abs, one_mul]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hProj x) (hProj y) (norm_nonneg _) (norm_nonneg _))
  let P : Graph →L[ℝ] Graph →L[ℝ] ℝ := Q.mkContinuous₂ 1 hBound
  let C : Graph →L[ℝ] Graph →L[ℝ] ℝ := B + q • P
  have hRead (x y : Graph) : C x y = B x y + q * ⟪J x, J y⟫_ℝ := by
    have hP : P x y = ⟪J x, J y⟫_ℝ := weakGraphInnerPull_apply (J).toLinearMap x y
    change B x y + q * P x y = B x y + q * ⟪J x, J y⟫_ℝ
    exact congrArg (fun a : ℝ => B x y + q * a) hP
  have hC (z : Graph) : (1 / 4 : ℝ) * ‖z‖ * ‖z‖ ≤ C z z :=
    (hB z).trans ((le_add_of_nonneg_right (mul_nonneg hq real_inner_self_nonneg)).trans_eq
      (hRead z z).symm)
  have hCcoer : IsCoercive C := ⟨1 / 4, by norm_num, hC⟩
  have hSolver := exists_weakGraphBilin_solver (X := Graph) (H := State) hCcoer J
  rcases hSolver with ⟨S, hS⟩
  have hCSym (x y : Graph) : C x y = C y x := by
    have hmass : q * ⟪J x, J y⟫_ℝ = q * ⟪J y, J x⟫_ℝ :=
      congrArg (q * ·) (real_inner_comm _ _)
    exact (hRead x y).trans ((congrArg₂ (· + ·) (hSym x y) hmass).trans (hRead y x).symm)
  exact ⟨C, S, hRead, hCSym, hC, hS⟩

end C187.PassB




end
