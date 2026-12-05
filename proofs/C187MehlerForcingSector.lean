/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Authors: Mark Gladden
-/

module

public import C187PhysicalForcingCutoff
public import C187PhysicalOccupationSpectrum
public import C187PhysicalSymmetry

@[expose] public section


/-! Bounded approximants of the physical forcing retain the exact species signs. -/

open MeasureTheory

namespace C187.PassB

variable {N M : ℕ} {ωx ωy : ℝ}
local notation "X" => Configuration N M
local notation "State" => ConfigurationL2 N M
local notation "Graph" => oscillatorHilbertGraph N M ωx ωy
local notation "J" => oscillatorHilbertState N M ωx ωy

set_option maxHeartbeats 550000 in
/-- A bounded magnitude cutoff of the pair forcing on the physical graph retains
separate antisymmetry, allowing the exact native heat identity on each approximant. -/
theorem physical_forcing_cutoff_mem_sector {w : KatoPlane → ℝ} (hw : Measurable w)
    (heven : ∀ᵐ z ∂volume, w (-z) = w z) (hRel : PhysicalRelativePairBound N M w)
    (x : Graph) (n : ℕ) (F : State)
    (hF : (F : X → ℝ) =ᵐ[volume] fun q =>
      if |configurationPairWeight w q| ≤ (n : ℝ) then configurationPairWeight w q * J x q else 0) :
    F ∈ antisymmetricConfigurationSubmodule N M := by
  apply (mem_antisymmetricConfigurationSubmodule F).2
  intro p
  have hX := (oscillatorHilbertState_mem_formDomain hRel x).2.2.2 p
  have hPerm := configurationPairWeight_relabel hw heven p
  have hFp := (relabel p).measurePreserving.quasiMeasurePreserving.ae_eq_comp hF
  filter_upwards [hF, hFp, hPerm, hX] with y hy hp hV hx
  change F y = _ at hy
  change F (relabel p y) = (if |configurationPairWeight w (relabel p y)| ≤ (n : ℝ) then
    configurationPairWeight w (relabel p y) * J x (relabel p y) else 0) at hp
  change configurationPairWeight w (relabel p y) = _ at hV
  change J x (relabel p y) = _ at hx
  rw [hp, hy, hV, hx]
  split_ifs <;> ring

end C187.PassB


end
