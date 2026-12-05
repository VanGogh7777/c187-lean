/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Authors: Mark Gladden
-/

module

public import C187NativeMehlerForcingCutoff
public import C187CompactResolventHeatSymmetry
public import C187DualHeatApproximation

@[expose] public section


/-! At positive time the exact native cutoff heat images have an L² limit. -/

open Filter MeasureTheory InnerProductSpace
open scoped Topology NNReal InnerProductSpace

namespace C187.PassB

variable {N M : ℕ} {ωx ωy s : ℝ}
local notation "State" => ConfigurationL2 N M
local notation "G" => oscillatorHilbertGraph N M ωx ωy
local notation "J" => oscillatorHilbertState N M ωx ωy
local notation "Op" => State →L[ℝ] State

set_option maxHeartbeats 950000 in
attribute [local irreducible] oscillatorHilbertState compactResolventHeat in
/-- The native positive-time heat of actual square-integrable approximants
converges in L² to the form-dual heat. The limit is still in the physical sector. -/
theorem exists_native_heat_limit_of_form_cutoffs {w : KatoPlane → ℝ}
    (hrel : PhysicalRelativePairBound N M w) (T : State →L[ℝ] G) (R : Op)
    (hR : R = (J).comp T) (hPos : R.IsPositive) (hCompact : IsCompactOperator R)
    (t : ℝ≥0) (ht : 0 < (t : ℝ)) (F : ℕ → State) {f : StrongDual ℝ G}
    (hCut : Tendsto (fun n => (toDual ℝ State (F n)).comp J) atTop (𝓝 f)) :
    let heat := @compactResolventHeat State _ _ _ R hCompact hPos.isSymmetric s t
    ∃ (lift : State →L[ℝ] G) (D : StrongDual ℝ G →L[ℝ] State),
      (J).comp lift = heat ∧ (∀ (g : StrongDual ℝ G) (v : State), ⟪D g, v⟫_ℝ = g (lift v)) ∧
      Tendsto (fun n => heat (F n)) atTop (𝓝 (D f)) ∧ D f ∈ antisymmetricConfigurationSubmodule N M := by
  intro heat
  obtain ⟨B, hB⟩ := @exists_compactResolventHeat_factor State _ _ _ R hCompact hPos.isSymmetric s t ht
  let lift : State →L[ℝ] G := T.comp B
  have hLift : (J).comp lift = heat := (congrArg (fun A : Op => A.comp B) hR).symm.trans hB
  have hDual : ∃ D : StrongDual ℝ G →L[ℝ] State,
      ∀ (g : StrongDual ℝ G) (v : State), ⟪D g, v⟫_ℝ = g (lift v) :=
    exists_dual_of_heat_graph_lift (H := State) (W := G) lift
  obtain ⟨D, hD⟩ := hDual
  have hSym : heat.IsSymmetric := @compactResolventHeat_isSymmetric State _ _ _ R hCompact hPos.isSymmetric s t
  have hLimit : Tendsto (fun n => heat (F n)) atTop (𝓝 (D f)) :=
    tendsto_heat_of_graphDual_cutoffs (H := State) (F := G) J lift heat D hLift hSym hD F hCut
  have hSector : ∀ᶠ n in atTop, heat (F n) ∈ antisymmetricConfigurationSubmodule N M :=
    Eventually.of_forall fun n => @native_positive_heat_mem_sector N M ωx ωy s w hrel T R hR
      hPos hCompact t ht (F n)
  have hClosed : IsClosed (antisymmetricConfigurationSubmodule N M : Set State) := by
    convert isClosed_antisymmetricSector (N := N) (M := M) using 1
    exact Set.ext fun u => mem_antisymmetricConfigurationSubmodule u
  exact ⟨lift, D, hLift, hD, hLimit, hClosed.mem_of_tendsto hLimit hSector⟩

end C187.PassB


end
