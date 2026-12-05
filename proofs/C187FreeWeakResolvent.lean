/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Authors: Mark Gladden
-/

module

public import C187FreeSquaredReal
public import C187FreeMixedWeakForm

@[expose] public section


/-! The weak free resolvent identity on real square-integrable forcing data. -/

open MeasureTheory
open scoped InnerProductSpace

namespace C187.PassB

variable {L : ℕ}

local notation "Y" => KatoEuclideanConfiguration L

/-- The exact real free multiplier satisfies the shifted weak equation
against every real test with square-integrable weak derivatives. -/
theorem actual_freeSquaredMultiplier_weak_resolvent {rate : ℝ} (hrate : 0 < rate)
    {f : Y → ℝ} (hf : MemLp f 2 volume) :
    let S := freeKineticInvSqrt (E := Y) hrate
    let u : Y → ℝ := fun x ↦ (S (S (complexifyL2 hf)) x).re
    ∀ {v : Y → ℝ} {Du Dv : (Fin L ⊕ Fin L) → Y → ℝ} (hv : MemLp v 2 volume)
      (hDu : ∀ i, MemLp (Du i) 2 volume) (hDv : ∀ i, MemLp (Dv i) 2 volume)
      (_hWu : HasWeakPartials u Du) (_hWv : HasWeakPartials v Dv),
      freeMixedWeakForm (ι := Fin L ⊕ Fin L) rate (Lp.memLp (S (S (complexifyL2 hf)))).re hv hDu hDv =
        ⟪hf.toLp f, hv.toLp v⟫_ℝ := by
  intro S u v Du Dv hv hDu hDv hWu hWv
  exact freeMixedWeakForm_eq_resolvent_forcing (ι := Fin L ⊕ Fin L) hrate hf
    (Lp.memLp (S (S (complexifyL2 hf)))).re hv hDu hDv hWu hWv
    (freeSquaredKineticInvSqrt_complexify_re (L := L) hrate hf).symm

end C187.PassB

end
