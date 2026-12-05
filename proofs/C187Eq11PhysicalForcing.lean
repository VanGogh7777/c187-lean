/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Authors: Mark Gladden
-/

module

public import C187Eq11NativeRowReadback
public import C187PhysicalKatoAdapter

@[expose] public section


/-! Positive-time Mehler readback of the actual all-pair forcing, at the
scope of a bounded representative of the native physical graph state. -/

open Filter MeasureTheory InnerProductSpace
open scoped Topology NNReal InnerProductSpace

namespace C187.PassB

variable {N M : ℕ} {ωx ωy s : ℝ}
local notation "X" => Configuration N M
local notation "State" => ConfigurationL2 N M
local notation "G" => oscillatorHilbertGraph N M ωx ωy
local notation "J" => oscillatorHilbertState N M ωx ωy
local notation "Op" => State →L[ℝ] State

set_option maxHeartbeats 1450000 in
attribute [local irreducible] oscillatorHilbertState compactResolventHeat in
/-- For the native physical all-pair form applied to a bounded physical state,
the literal uncut Mehler integral is the continuous representative at each
positive time, even when the uncut forcing is outside L². -/
theorem exists_native_harmonicMehler_of_physical_pair_forcing
    {w : KatoPlane → ℝ} (hw : Measurable w)
    (heven : ∀ᵐ z ∂volume, w (-z) = w z)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hx : 0 < ωx) (hy : 0 < ωy) (hs : 0 < s)
    (A : G →L[ℝ] G →L[ℝ] ℝ) (T : State →L[ℝ] G) (R : Op)
    (hR : R = (J).comp T) (hA : @trappedGraphPair N M ωx ωy 0 w s A)
    (hT : ∀ f y, A (T f) y = ⟪f, J y⟫_ℝ)
    (hPos : R.IsPositive) (hCompact : IsCompactOperator R)
    (x₀ : G) {φ : X → ℝ} (hφm : Measurable φ)
    (hRep : (J x₀ : X → ℝ) =ᵐ[volume] φ)
    {B : ℝ} (hB : 0 ≤ B) (hφ : ∀ y, |φ y| ≤ B)
    (f : StrongDual ℝ G)
    (hf : ∀ y : G, f y = physicalPairFormValue w (J x₀) (J y))
    (t : ℝ≥0) (ht : 0 < (t : ℝ)) :
    let q : X → ℝ := fun x => ∫ y,
      @configurationHarmonicMehler N M ωx ωy t x y * (@configurationPairWeight N M w y * φ y)
    ∃ (lift : State →L[ℝ] G) (D : StrongDual ℝ G →L[ℝ] State),
      (J).comp lift = @compactResolventHeat State _ _ _ R hCompact hPos.isSymmetric s t ∧
      (∀ (g : StrongDual ℝ G) (v : State), ⟪D g, v⟫_ℝ = g (lift v)) ∧
      q =ᵐ[volume] (D f : X → ℝ) ∧ Continuous q ∧
      (∀ x, Integrable (fun y =>
        @configurationHarmonicMehler N M ωx ωy t x y * (@configurationPairWeight N M w y * φ y))) := by
  intro q
  let W : X → ℝ := @configurationPairWeight N M w
  let U (y : X) : ℝ := W y * φ y
  have hrel : PhysicalRelativePairBound N M w := physicalRelativePairBound_of_kato hw hKato
  obtain ⟨F, hF, hCut⟩ := @exists_physical_forcing_cutoff N M ωx ωy w hw hrel x₀ f hf
  have hSector (n : ℕ) : F n ∈ antisymmetricConfigurationSubmodule N M :=
    @physical_forcing_cutoff_mem_sector N M ωx ωy w hw heven hrel x₀ n (F n) (hF n)
  have hExact (n : ℕ) : (F n : X → ℝ) =ᵐ[volume] fun y =>
      if |W y| ≤ (n : ℝ) then U y else 0 := by
    filter_upwards [hF n, hRep] with y hy hφy
    change F n y = if |W y| ≤ (n : ℝ) then W y * J x₀ y else 0 at hy
    rw [hy, hφy]
  have hDom (y : X) : |U y| ≤ B * |W y| := by
    dsimp [U]
    rw [abs_mul, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hφ y) (abs_nonneg _)
  have hBound (n : ℕ) : ∀ᵐ y ∂volume, |F n y| ≤ B * |W y| := by
    filter_upwards [hExact n] with y hy
    rw [hy]
    split_ifs
    · exact hDom y
    · simpa only [abs_zero] using mul_nonneg hB (abs_nonneg (W y))
  have hLim : ∀ᵐ y ∂volume, Tendsto (fun n => F n y) atTop (𝓝 (U y)) := by
    filter_upwards [ae_all_iff.2 hExact] with y hy
    obtain ⟨n, hn⟩ := exists_nat_ge |W y|
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop n).mono fun m hm => ?_)
    have hle : |W y| ≤ (m : ℝ) := hn.trans (Nat.cast_le.mpr hm)
    simpa only [hle, ite_true] using (hy m).symm
  have hUm : AEStronglyMeasurable U volume :=
    ((measurable_configurationPairWeight hw).mul hφm).aestronglyMeasurable
  exact @exists_native_formDual_heat_ae_eq_uncut_harmonicRow N M ωx ωy s w hw hKato
    hrel hx hy hs A T R hR hA hT hPos hCompact t ht F U hSector B hB hUm
    (ae_of_all _ hDom) hBound hLim f hCut

end C187.PassB


end
