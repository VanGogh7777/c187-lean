/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Authors: Mark Gladden
-/

module

public import C187HilbertFormGraph
import all C187ClosedPhysicalForm

/-! Uniform coercivity on a bounded coupling interval for the physical
C187 Hilbert graph. -/

@[expose] public section

open MeasureTheory

set_option maxHeartbeats 600000

namespace C187.PassB

variable {N M : ℕ}

/-- One positive mass shift gives the same coercivity constant on the physical
Hilbert graph for every `|g| ≤ G`. -/
theorem exists_uniform_physicalCoerciveShift {w : KatoPlane → ℝ} (hrel : PhysicalRelativePairBound N M w)
    (ωx ωy : ℝ) {G : ℝ} (hG : 0 ≤ G) :
    ∃ shift > (0 : ℝ), ∀ g : ℝ, |g| ≤ G → ∀ z : oscillatorHilbertGraph N M ωx ωy,
      (1 / 4) * ‖z‖ ^ 2 ≤
        shiftedPhysicalEnergy ωx ωy g w shift (oscillatorHilbertState N M ωx ωy z) := by
  let ε : ℝ := 1 / (2 * (G + 1))
  have hε : 0 < ε := by unfold ε; positivity
  have he : G * ε ≤ 1 / 2 := by
    unfold ε
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨C, hC, hBound⟩ := hrel ε hε
  let shift := G * C + 1
  refine ⟨shift, by unfold shift; positivity, fun g hg z ↦ ?_⟩
  let y := oscillatorHilbertData N M z
  have hy : y ∈ oscillatorGraph ωx ωy := z.property
  let u := oscillatorHilbertState N M ωx ωy z
  let kin := (1 / 2) * ∑ i, ‖y.2.1 i‖ ^ 2
  let p := ∫ x, configurationPairWeight w x * u x * u x
  have hkin : 0 ≤ kin := by
    unfold kin
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hK : physicalKinetic u = kin := physicalKinetic_eq_graph hy
  have hD : HasL2WeakPartials u := ⟨_, hy.1, fun i ↦ Lp.memLp (y.2.1 i)⟩
  have hP : |p| ≤ ε * kin + C * ‖u‖ ^ 2 := by
    rw [← hK]
    exact abs_pair_integral_le_absolute.trans (hBound u hD).2
  have hgε : |g| * ε ≤ 1 / 2 := (mul_le_mul_of_nonneg_right hg hε.le).trans he
  have hgC : |g| * C ≤ G * C := mul_le_mul_of_nonneg_right hg hC.le
  have hscaled : |g * p| ≤ (1 / 2) * kin + (G * C) * ‖u‖ ^ 2 := by
    rw [abs_mul]
    calc
      _ ≤ |g| * (ε * kin + C * ‖u‖ ^ 2) := mul_le_mul_of_nonneg_left hP (abs_nonneg _)
      _ = (|g| * ε) * kin + (|g| * C) * ‖u‖ ^ 2 := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hgε hkin)
        (mul_le_mul_of_nonneg_right hgC (sq_nonneg _))
  have hform : shiftedPhysicalEnergy ωx ωy g w shift u =
      kin + ‖y.2.2‖ ^ 2 + g * p + shift * ‖u‖ ^ 2 := by
    change physicalKinetic u + (∫ x, oscillatorWeight ωx ωy x * u x * u x) +
      g * p + shift * ‖u‖ ^ 2 = _
    rw [hK, show (∫ x, oscillatorWeight ωx ωy x * u x * u x) = ‖y.2.2‖ ^ 2 from
      oscillatorWeight_integral_eq_graph hy]
  have hnorm : ‖z‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + kin + ‖y.2.2‖ ^ 2) :=
    (oscillatorHilbertData_norm_comparison (z : OscillatorHilbertSpace N M)).2
  change (1 / 4) * ‖z‖ ^ 2 ≤ shiftedPhysicalEnergy ωx ωy g w shift u
  rw [hform]
  unfold shift
  nlinarith only [(abs_le.mp hscaled).1, hnorm, sq_nonneg ‖u‖, sq_nonneg ‖y.2.2‖]

end C187.PassB

end
