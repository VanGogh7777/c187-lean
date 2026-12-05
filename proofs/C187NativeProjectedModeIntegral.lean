/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Authors: Mark Gladden
-/

module

public import C187NativeMehlerDualLimit
public import C187ProjectedHeatModeIntegral

@[expose] public section


/-! Testing the physical Eq. (11) integral on a graph mode above the ground ray. -/

open Set MeasureTheory InnerProductSpace
open scoped InnerProductSpace NNReal

namespace C187.PassB

variable {N M : ℕ} {ωx ωy s : ℝ}
local notation "State" => ConfigurationL2 N M
local notation "G" => oscillatorHilbertGraph N M ωx ωy
local notation "J" => oscillatorHilbertState N M ωx ωy
local notation "Op" => State →L[ℝ] State

set_option maxHeartbeats 850000 in
attribute [local irreducible] oscillatorHilbertState compactResolventHeat in
/-- The same graph inclusion used in the physical heat is injective. Equal
state projections give equal unperturbed shifted pairings, and coercivity
recovers the whole graph element. -/
theorem native_zero_trapped_graph_state_injective {w : KatoPlane → ℝ} (hs : 0 < s)
    (A : G →L[ℝ] G →L[ℝ] ℝ) (hA : @trappedGraphPair N M ωx ωy 0 w s A) :
    Function.Injective J := by
  have hAc := @trappedGraphPair_zero_coercive N M ωx ωy s w hs A hA
  intro x y hEq
  refine weakGraph_eq_of_same_pairing (E := G) (B := A) hAc (fun z => ?_)
  let F (u : State) := physicalForm ωx ωy 0 w u (J z) + s * ⟪u, J z⟫_ℝ
  exact (hA x z).trans ((congrArg F hEq).trans (hA y z).symm)

set_option maxHeartbeats 950000 in
attribute [local irreducible] oscillatorHilbertState compactResolventHeat in
/-- The ground-subtracted integral of the native form-dual heat has exactly
the reduced spectral coefficient when tested on a physical graph mode above
the ground energy. The formula integrates over all positive times. -/
theorem native_form_dual_ground_subtracted_mode_integral {w : KatoPlane → ℝ} (hs : 0 < s)
    (A : G →L[ℝ] G →L[ℝ] ℝ) (hA : @trappedGraphPair N M ωx ωy 0 w s A)
    (R : Op) (hPos : R.IsPositive) (hCompact : IsCompactOperator R)
    (D : ℝ → StrongDual ℝ G →L[ℝ] State) (f : StrongDual ℝ G)
    (hRead : ∀ t : ℝ, 0 < t → ∃ L : State →L[ℝ] G,
      (J).comp L = @compactResolventHeat State _ _ _ R hCompact hPos.isSymmetric s t.toNNReal ∧
        ∀ (g : StrongDual ℝ G) (v : State), ⟪D t g, v⟫_ℝ = g (L v))
    (z₀ z : G) {E₀ E : ℝ} (hEn : E₀ < E) (hEs : 0 < E + s)
    (hOrth : ⟪J z₀, J z⟫_ℝ = 0) (hMode : R (J z) = (E + s)⁻¹ • J z) :
    (∫ t in Ioi (0 : ℝ), Real.exp (t * E₀) * ⟪D t f, J z⟫_ℝ - f z₀ * ⟪J z₀, J z⟫_ℝ) =
      (E - E₀)⁻¹ * f z := by
  have hJ : Function.Injective J := @native_zero_trapped_graph_state_injective N M ωx ωy s w hs A hA
  have hModePair (t : ℝ) (ht : 0 < t) : ⟪D t f, J z⟫_ℝ = Real.exp (-t * E) * f z := by
    obtain ⟨L, hLift, hPair⟩ := hRead t ht
    let S := @compactResolventHeat State _ _ _ R hCompact hPos.isSymmetric s t.toNNReal
    have he : S (J z) = Real.exp (-t * E) • J z := by
      have h := @compactResolventHeat_apply_positive_eigenvector State _ _ _ R hCompact hPos.isSymmetric
        s t.toNNReal (E + s)⁻¹ (inv_pos.mpr hEs) (J z) hMode
      rw [inv_inv, add_sub_cancel_right, Real.coe_toNNReal t ht.le] at h
      simpa only [neg_mul] using h
    exact graph_dual_heat_eigenmode_pair (H := State) (F := G) J hJ S L (D t) hLift hPair he f
  exact graph_dual_heat_projected_integral_mode (H := State) (F := G) J D f z₀ z hEn hOrth hModePair

end C187.PassB


end
