/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Authors: Mark Gladden
-/

module

public import C187Eq11RowCutoffLimit
public import C187NativeMehlerDualLimit
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

@[expose] public section


/-! The continuous uncut harmonic row integral represents the actual native
form-dual evolution at every fixed positive time. -/

open Filter MeasureTheory InnerProductSpace
open scoped Topology NNReal InnerProductSpace

namespace C187.PassB

variable {N M : ℕ} {ωx ωy s : ℝ}
local notation "X" => Configuration N M
local notation "State" => ConfigurationL2 N M
local notation "G" => oscillatorHilbertGraph N M ωx ωy
local notation "J" => oscillatorHilbertState N M ωx ωy
local notation "Op" => State →L[ℝ] State

set_option maxHeartbeats 1200000 in
attribute [local irreducible] oscillatorHilbertState compactResolventHeat in
/-- The native bounded-sector heat applied to a square-integrable forcing
has the literal continuous oscillator Mehler row as its representative. -/
theorem native_harmonicHeat_ae_eq_row_of_pair_bound
    {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hrel : PhysicalRelativePairBound N M w) (hx : 0 < ωx) (hy : 0 < ωy) (hs : 0 < s)
    (A : G →L[ℝ] G →L[ℝ] ℝ) (T : State →L[ℝ] G) (R : Op)
    (hR : R = (J).comp T) (hA : @trappedGraphPair N M ωx ωy 0 w s A)
    (hT : ∀ f y, A (T f) y = ⟪f, J y⟫_ℝ)
    (hPos : R.IsPositive) (hCompact : IsCompactOperator R)
    (t : ℝ≥0) (ht : 0 < (t : ℝ)) (F : State)
    (hSector : F ∈ antisymmetricConfigurationSubmodule N M)
    {B : ℝ} (hB : 0 ≤ B) (hF : ∀ᵐ y ∂volume, |F y| ≤ B * |@configurationPairWeight N M w y|) :
    (fun x : X => ∫ y, @configurationHarmonicMehler N M ωx ωy t x y * F y) =ᵐ[volume]
      (@compactResolventHeat State _ _ _ R hCompact hPos.isSymmetric s t F : X → ℝ) := by
  have hRegular := @configurationHarmonicMehler_action_regular N M ωx ωy t hx hy ht w hw hKato
    (F : X → ℝ) (Lp.aestronglyMeasurable F) B hB hF
  let P : X → ℝ := fun x => ∫ y, @configurationHarmonicMehler N M ωx ωy t x y * F y
  have hP : MemLp P 2 volume := hRegular.2.2
  let h := @compactResolventHeat State _ _ _ R hCompact hPos.isSymmetric s t F
  have heq : h = hP.toLp P := by
    apply ext_inner_right ℝ
    intro g
    have hPair := @native_zero_coupling_heat_eq_harmonicMehler N M ωx ωy s w hrel hx hy hs
      A T R hR hA hT hPos hCompact t ht F hSector g
    change ⟪h, g⟫_ℝ = ∫ x : X, P x * g x at hPair
    rw [hPair, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hP.coeFn_toLp] with x hPx
    simp only [hPx, RCLike.inner_apply, conj_trivial]
    ring
  change P =ᵐ[volume] (h : X → ℝ)
  rw [heq]
  exact hP.coeFn_toLp.symm

set_option maxHeartbeats 1450000 in
attribute [local irreducible] oscillatorHilbertState compactResolventHeat in
/-- The literal harmonic kernel integral of the uncut forcing equals the
native form-dual heat, as its continuous spatial representative. -/
theorem exists_native_formDual_heat_ae_eq_uncut_harmonicRow
    {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hrel : PhysicalRelativePairBound N M w) (hx : 0 < ωx) (hy : 0 < ωy) (hs : 0 < s)
    (A : G →L[ℝ] G →L[ℝ] ℝ) (T : State →L[ℝ] G) (R : Op)
    (hR : R = (J).comp T) (hA : @trappedGraphPair N M ωx ωy 0 w s A)
    (hT : ∀ f y, A (T f) y = ⟪f, J y⟫_ℝ)
    (hPos : R.IsPositive) (hCompact : IsCompactOperator R)
    (t : ℝ≥0) (ht : 0 < (t : ℝ)) (F : ℕ → State) (U : X → ℝ)
    (hSector : ∀ n, F n ∈ antisymmetricConfigurationSubmodule N M)
    {B : ℝ} (hB : 0 ≤ B) (hUm : AEStronglyMeasurable U volume)
    (hU : ∀ᵐ y ∂volume, |U y| ≤ B * |@configurationPairWeight N M w y|)
    (hF : ∀ n, ∀ᵐ y ∂volume, |F n y| ≤ B * |@configurationPairWeight N M w y|)
    (hLim : ∀ᵐ y ∂volume, Tendsto (fun n => F n y) atTop (𝓝 (U y)))
    {f : StrongDual ℝ G}
    (hCut : Tendsto (fun n => (toDual ℝ State (F n)).comp J) atTop (𝓝 f)) :
    let q : X → ℝ := fun x => ∫ y, @configurationHarmonicMehler N M ωx ωy t x y * U y
    ∃ (lift : State →L[ℝ] G) (D : StrongDual ℝ G →L[ℝ] State),
      (J).comp lift = @compactResolventHeat State _ _ _ R hCompact hPos.isSymmetric s t ∧
      (∀ (g : StrongDual ℝ G) (v : State), ⟪D g, v⟫_ℝ = g (lift v)) ∧
      q =ᵐ[volume] (D f : X → ℝ) ∧ Continuous q ∧
      (∀ x, Integrable (fun y => @configurationHarmonicMehler N M ωx ωy t x y * U y)) := by
  intro q
  obtain ⟨lift, D, hLift, hD, hL2, _⟩ :=
    @exists_native_heat_limit_of_form_cutoffs N M ωx ωy s w hrel T R hR hPos hCompact t ht F f hCut
  let heat := @compactResolventHeat State _ _ _ R hCompact hPos.isSymmetric s t
  let P (n : ℕ) (x : X) := ∫ y, @configurationHarmonicMehler N M ωx ωy t x y * F n y
  have hP (n : ℕ) : P n =ᵐ[volume] (heat (F n) : X → ℝ) :=
    @native_harmonicHeat_ae_eq_row_of_pair_bound N M ωx ωy s w hw hKato hrel hx hy hs
      A T R hR hA hT hPos hCompact t ht (F n) (hSector n) B hB (hF n)
  have hBoth := @configurationHarmonicMehler_action_regular N M ωx ωy t hx hy ht w hw hKato U hUm B hB hU
  refine ⟨lift, D, hLift, hD, ?_, hBoth.2.1, hBoth.1⟩
  obtain ⟨ns, hns, hAE⟩ := (tendstoInMeasure_of_tendsto_Lp hL2).exists_seq_tendsto_ae
  have hAll : ∀ᵐ x ∂volume, ∀ n, P n x = heat (F n) x := ae_all_iff.2 hP
  filter_upwards [hAE, hAll] with x hx' hEqual
  have hPoint : Tendsto (fun n => P n x) atTop (𝓝 (q x)) :=
    @tendsto_configurationHarmonicMehler_row_cutoff N M ωx ωy t hx hy ht w hw hKato
      (fun n => (F n : X → ℝ)) U (fun n => Lp.aestronglyMeasurable (F n)) B hF hLim x
  have hSub : Tendsto (fun n => heat (F (ns n)) x) atTop (𝓝 (q x)) :=
    ((hPoint.comp hns.tendsto_atTop)).congr' (Eventually.of_forall fun n => hEqual (ns n))
  exact tendsto_nhds_unique hSub hx'

end C187.PassB


end
