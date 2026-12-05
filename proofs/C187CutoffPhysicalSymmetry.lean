/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Authors: Mark Gladden
-/

module

public import C187BrownianCutoffLimit
public import C187PhysicalSymmetry

@[expose] public section


/-! The exact signed and trap cutoffs inherit the physical permutation symmetry. -/

open Filter MeasureTheory

namespace C187.PassB

variable {N M : ℕ}

/-- The total cutoff preserves the actual almost-everywhere physical
potential symmetry under each separate species permutation. -/
theorem signedPhysicalCutoff_relabel {w : KatoPlane → ℝ} (hw : Measurable w)
    (heven : ∀ᵐ z ∂volume, w (-z) = w z) (p : SpeciesPermutations N M)
    (ωx ωy g : ℝ) (n : ℕ) :
    let W := signedTrapPairCutoff (oscillatorWeight ωx ωy) (configurationPairWeight w) g n
    (fun x => W (relabel p x)) =ᵐ[volume] W := by
  intro W
  filter_upwards [configurationPairWeight_relabel hw heven p] with x hx
  change signedTrapPairCutoff (oscillatorWeight ωx ωy) (configurationPairWeight w) g n (relabel p x) =
    signedTrapPairCutoff (oscillatorWeight ωx ωy) (configurationPairWeight w) g n x
  change configurationPairWeight w (relabel p x) = configurationPairWeight w x at hx
  rw [signedTrapPairCutoff, signedTrapPairCutoff, oscillatorWeight_relabel, hx]

end C187.PassB


end
