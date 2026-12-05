/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Authors: Mark Gladden
-/

module

public import C187Eq11GroundSubtractedShortTime
public import C187Eq11BoundedPhysicalEigenRep
public import C187PhysicalHeatContinuous

@[expose] public section


/-! Equation (9) supplies the bounded eigenstate representative needed for
the positive-time part of the literal uncut reduced heat formula. -/

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ENNReal NNReal InnerProductSpace

namespace C187.PassB

variable {N M : ℕ} {ωx ωy s : ℝ}
local notation "X" => Configuration N M
local notation "Z" => KatoConfiguration (N + M)
local notation "State" => ConfigurationL2 N M
local notation "G" => oscillatorHilbertGraph N M ωx ωy
local notation "J" => oscillatorHilbertState N M ωx ωy
local notation "Op" => State →L[ℝ] State

/-- The positive-time literal row is the continuous representative of
the form-dual transpose of the same native heat. -/
def NativePhysicalForcingRow (R : Op) (hPos : R.IsPositive) (hCompact : IsCompactOperator R)
    (t : ℝ≥0) (w : KatoPlane → ℝ) (φ : X → ℝ) (f : StrongDual ℝ G) : Prop :=
  let q : X → ℝ := fun x => ∫ y : X, @configurationHarmonicMehler N M ωx ωy t x y *
    (@configurationPairWeight N M w y * φ y)
  ∃ (lift : State →L[ℝ] G) (D : StrongDual ℝ G →L[ℝ] State),
    (J).comp lift = @compactResolventHeat State _ _ _ R hCompact hPos.isSymmetric s t ∧
    (∀ (g : StrongDual ℝ G) (v : State), ⟪D g, v⟫_ℝ = g (lift v)) ∧
    q =ᵐ[volume] (D f : X → ℝ) ∧ Continuous q ∧
    (∀ x : X, Integrable (fun y : X => @configurationHarmonicMehler N M ωx ωy t x y *
      (@configurationPairWeight N M w y * φ y)) (volume : Measure X))

set_option maxHeartbeats 1450000 in
attribute [local irreducible] oscillatorHilbertState compactResolventHeat
  continuousConfigBrownianFeynmanKacValue in
/-- On the actual zero-coupling physical heat of Eq. (9), the all-pair
forcing of a native positive-resolvent-eigenvalue state has the literal
continuous uncut Mehler integral on every positive-time slice. -/
theorem exists_physical_zero_heat_eigen_forcing_mehler_row
    {w : KatoPlane → ℝ} (hw : Measurable w)
    (heven : ∀ᵐ z ∂volume, w (-z) = w z)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hx : 0 < ωx) (hy : 0 < ωy) :
    ∃ s > (0 : ℝ), ∃ (A : G →L[ℝ] G →L[ℝ] ℝ) (T : State →L[ℝ] G) (R : Op)
      (hPos : R.IsPositive) (hCompact : IsCompactOperator R),
      R = (J).comp T ∧ @trappedGraphPair N M ωx ωy 0 w s A ∧
      (∀ f y, A (T f) y = ⟪f, J y⟫_ℝ) ∧
      ∀ (x₀ : G) {r : ℝ}, 0 < r → R (J x₀) = r • J x₀ →
      ∀ (f : StrongDual ℝ G), (∀ y : G, f y = physicalPairFormValue w (J x₀) (J y)) →
      ∃ (φ : X → ℝ) (B : ℝ), 0 ≤ B ∧ Continuous φ ∧
        (J x₀ : X → ℝ) =ᵐ[volume] φ ∧ (∀ y, |φ y| ≤ B) ∧
        (∀ (x : X) (δ : ℝ),
          (∫⁻ t in Ioc 0 δ, ENNReal.ofReal |∫ y : X,
            @configurationHarmonicMehler N M ωx ωy t x y *
            (@configurationPairWeight N M w y * φ y)|) ≤
              ENNReal.ofReal B * configurationKato (N + M) w δ) ∧
        ∀ (t : ℝ≥0), 0 < (t : ℝ) →
        @NativePhysicalForcingRow N M ωx ωy s R hPos hCompact t w φ f := by
  obtain ⟨s, hs, A, T, R, hPos, hCompact, hR, hA, hT, hEq⟩ :=
    @exists_physical_uncut_heat_sector_continuous N M ωx ωy w hw.aemeasurable heven hKato hx hy 0
  refine ⟨s, hs, A, T, R, hPos, hCompact, hR, hA, hT, ?_⟩
  intro x₀ r hr hEigen f hf
  let u : State := J x₀
  let t₀ : ℝ≥0 := 1
  have ht₀ : 0 < (t₀ : ℝ) := by norm_num [t₀]
  let c := Real.exp (-((t₀ : ℝ) * (r⁻¹ - s)))
  let P : X → ℝ := fun x => continuousConfigBrownianFeynmanKacValue (labeledPositions x)
    t₀ (fun a : Z => boundedCutoffPathTrap (N + M) ωx ωy a + (0 : ℝ) * pairPotential w a)
    (physicalLabeledL2 N M u)
  have hrel : PhysicalRelativePairBound N M w := physicalRelativePairBound_of_kato hw hKato
  have hSector := (@oscillatorHilbertState_mem_formDomain N M ωx ωy w hrel x₀).2.2.2
  have hRead := hEq u hSector (physicalLabeledL2 N M u) (ae_eq_physicalLabeledL2 u) t₀ ht₀
  have hHeat : @physicalCompactHeat N M R hPos hCompact s t₀ u = c • u :=
    @compactResolventHeat_apply_positive_eigenvector State _ _ _ R hCompact
      hPos.isSymmetric s t₀ r hr u hEigen
  have hRead' : Continuous P ∧ P =ᵐ[volume] (c • u : State) :=
    ⟨hRead.1, hHeat ▸ hRead.2⟩
  obtain ⟨φ, B, hB, hφc, hRep, hφ⟩ :=
    @exists_bounded_continuous_rep_of_physical_heat_eigenstate N M ωx ωy w hw hKato u c
      (Real.exp_pos _) t₀ ht₀ 0 hRead'
  have hPath : @ZeroHeatPathReadback N M ωx ωy w
      (@compactResolventHeat State _ _ _ R hCompact hPos.isSymmetric s) := by
    intro v hv term hterm t ht
    exact hEq v ((mem_antisymmetricConfigurationSubmodule v).mp hv) term hterm t ht
  have hShort := @physical_pair_harmonicRow_short_bound N M ωx ωy s w hw heven hKato
    hx hy hs A T R hR hA hT hPos hCompact hPath x₀ φ hφc.measurable hRep B hB hφ f hf
  refine ⟨φ, B, hB, hφc, hRep, hφ, hShort, fun t ht => ?_⟩
  exact @exists_native_harmonicMehler_of_physical_pair_forcing N M ωx ωy s w hw heven hKato
    hx hy hs A T R hR hA hT hPos hCompact x₀ φ hφc.measurable hRep B hB hφ f hf t ht

end C187.PassB


end
