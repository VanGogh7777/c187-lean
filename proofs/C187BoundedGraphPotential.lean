/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Authors: Mark Gladden
-/

module

public import C187HilbertFormGraph

@[expose] public section


/-! The bounded multiplication pairing on the exact real weak-gradient graph. -/

open Filter MeasureTheory
open scoped InnerProductSpace

namespace C187.PassB

variable {N M : ℕ}

local notation "X" => Configuration N M
local notation "Graph" => oscillatorHilbertGraph N M 0 0
local notation "J" => oscillatorHilbertState N M 0 0

theorem integrable_boundedLpMultiplier {W : X → ℝ} {C : ℝ}
    (hW : Measurable W) (hC : ∀ x, ‖W x‖ ≤ C) (z y : ConfigurationL2 N M) :
    Integrable (fun x => W x * z x * y x) := by
  have h : Integrable (fun x => z x * y x) := (Lp.memLp z).integrable_mul (Lp.memLp y)
  have h' := h.mul_bdd (c := C) hW.aestronglyMeasurable (ae_of_all _ hC)
  exact h'.congr (ae_of_all _ fun x => by
    change (z x * y x) * W x = W x * z x * y x
    ring)

private theorem compatible_bounded_graphMultiplier_symm {W : X → ℝ} (z y : Graph) :
    (∫ x, W x * J z x * J y x) = ∫ x, W x * J y x * J z x := by
  apply integral_congr_ae
  exact ae_of_all _ fun x => by ring

noncomputable def boundedLpPotentialBilin {W : X → ℝ} {C : ℝ}
    (hW : Measurable W) (hC : ∀ x, ‖W x‖ ≤ C) :
    LinearMap.BilinForm ℝ (ConfigurationL2 N M) := by
  let P (z y : ConfigurationL2 N M) : ℝ := ∫ x, W x * z x * y x
  have hInt := integrable_boundedLpMultiplier hW hC
  have hSym (z y : ConfigurationL2 N M) : P z y = P y z := by
    apply integral_congr_ae
    exact ae_of_all _ fun x => by dsimp [P]; ring
  have hAdd (z y v : ConfigurationL2 N M) : P (z + y) v = P z v + P y v := by
    unfold P
    calc
      _ = ∫ x, W x * z x * v x + W x * y x * v x := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add z y] with x hx
        rw [show (z + y) x = z x + y x from hx]
        ring
      _ = _ := integral_add (hInt z v) (hInt y v)
  have hSmul (a : ℝ) (z v : ConfigurationL2 N M) : P (a • z) v = a • P z v := by
    change (∫ x, W x * (a • z) x * v x) = a * ∫ x, W x * z x * v x
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul a z] with x hx
    change W x * (a • z) x * v x = a * (W x * z x * v x)
    rw [show (a • z) x = a * z x from hx]
    ring
  exact LinearMap.mk₂ ℝ P hAdd hSmul
    (fun z y v => by rw [hSym z (y + v), hAdd, hSym y z, hSym v z])
    (fun a z y => by rw [hSym z (a • y), hSmul, hSym y z])

/-- The bounded real multiplier pairing on the antisymmetric weak-gradient graph. -/
noncomputable def boundedGraphPotentialBilin {W : X → ℝ} {C : ℝ}
    (hW : Measurable W) (hC : ∀ x, ‖W x‖ ≤ C) : LinearMap.BilinForm ℝ Graph :=
  (boundedLpPotentialBilin hW hC).compl₁₂ (J).toLinearMap (J).toLinearMap

theorem boundedGraphPotentialBilin_apply {W : X → ℝ} {C : ℝ}
    (hW : Measurable W) (hC : ∀ x, ‖W x‖ ≤ C) (z y : Graph) :
    boundedGraphPotentialBilin hW hC z y = ∫ x, W x * J z x * J y x := rfl

theorem boundedGraphPotentialBilin_symm {W : X → ℝ} {C : ℝ}
    (hW : Measurable W) (hC : ∀ x, ‖W x‖ ≤ C) (z y : Graph) :
    boundedGraphPotentialBilin hW hC z y = boundedGraphPotentialBilin hW hC y z := by
  rw [boundedGraphPotentialBilin_apply, boundedGraphPotentialBilin_apply]
  exact compatible_bounded_graphMultiplier_symm z y

set_option maxHeartbeats 600000 in
theorem boundedGraphPotentialBilin_diag_le {W : X → ℝ} {C : ℝ}
    (hW : Measurable W) (hC : ∀ x, ‖W x‖ ≤ C) (z : Graph) :
    boundedGraphPotentialBilin hW hC z z ≤ C * ‖J z‖ ^ 2 := by
  rw [boundedGraphPotentialBilin_apply]
  have hi : Integrable (fun x => J z x * J z x) :=
    (Lp.memLp (J z)).integrable_mul (Lp.memLp (J z))
  calc
    _ ≤ ∫ x, C * (J z x * J z x) := by
      apply integral_mono (integrable_boundedLpMultiplier hW hC (J z) (J z)) (hi.const_mul C)
      intro x
      change W x * J z x * J z x ≤ C * (J z x * J z x)
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hC x))
      simpa only [pow_two] using sq_nonneg (J z x)
    _ = _ := by
      rw [integral_const_mul, ← real_inner_self_eq_norm_sq, L2.inner_def]
      simp only [RCLike.inner_apply, RCLike.conj_to_real]

end C187.PassB


end
