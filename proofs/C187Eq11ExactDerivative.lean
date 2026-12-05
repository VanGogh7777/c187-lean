/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Authors: Mark Gladden
-/

module

public import C187Eq11PhysicalIntegral
public import C187Eq11GroundCompactDerivative
public import C187Eq11PhysicalWeakBinding
public import C187Eq11UniformProjectedShortTime

@[expose] public section


/-! The native reduced inverse and its exact ground-subtracted harmonic
Mehler representation for the selected Pass B manuscript. -/

open Filter InnerProductSpace MeasureTheory Set C187.Occupation
open scoped ENNReal InnerProductSpace NNReal Topology

namespace C187.PassB

variable {N M : ℕ} {ωx ωy s : ℝ}
local notation "X" => Configuration N M
local notation "Z" => KatoConfiguration (N + M)
local notation "State" => ConfigurationL2 N M
local notation "G" => oscillatorHilbertGraph N M ωx ωy
local notation "J" => oscillatorHilbertState N M ωx ωy
local notation "Op" => State →L[ℝ] State

noncomputable def groundSubtractedMehlerRow (w : KatoPlane → ℝ) (E c : ℝ)
    (φ : X → ℝ) (t : ℝ) (x : X) : ℝ :=
  Real.exp (t*E) * (∫ y : X, @configurationHarmonicMehler N M ωx ωy t x y *
    (@configurationPairWeight N M w y * φ y)) - c * φ x

set_option maxHeartbeats 1000000 in
attribute [local irreducible] oscillatorHilbertState compactResolventHeat
  continuousConfigBrownianFeynmanKacValue in
private theorem exists_eq11_bounded_ground_rep
    {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (R : Op) (hPos : R.IsPositive) (hCompact : IsCompactOperator R)
    (z : G) (E : ℝ) (hE : 0 < E + s)
    (hEigR : R (J z) = (E+s)⁻¹ • J z)
    (read : @ZeroHeatPathReadback N M ωx ωy w (compactResolventHeat R hCompact hPos.isSymmetric s))
    (hSector : J z ∈ antisymmetricConfigurationSubmodule N M)
    (φ : X → ℝ) (hφc : Continuous φ) (hφ : (J z : X → ℝ) =ᵐ[volume] φ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : X, |φ x| ≤ B := by
  let S := @compactResolventHeat State _ _ _ R hCompact hPos.isSymmetric s
  let t₀ : ℝ≥0 := 1
  have ht₀ : 0 < (t₀ : ℝ) := by norm_num [t₀]
  let c := Real.exp (-((t₀ : ℝ)*E))
  let P : X → ℝ := fun x => continuousConfigBrownianFeynmanKacValue (labeledPositions x)
    t₀ (fun a : Z => boundedCutoffPathTrap (N+M) ωx ωy a + (0 : ℝ) * pairPotential w a)
    (physicalLabeledL2 N M (J z))
  have hP := read (J z) hSector (physicalLabeledL2 N M (J z)) (ae_eq_physicalLabeledL2 (J z)) t₀ ht₀
  have hEig : S t₀ (J z) = c • J z := by
    have h := @compactResolventHeat_apply_positive_eigenvector State _ _ _ R hCompact
      hPos.isSymmetric s t₀ (E+s)⁻¹ (inv_pos.mpr hE) (J z) hEigR
    simpa only [inv_inv, add_sub_cancel_right, c] using h
  have hRep : Continuous P ∧ P =ᵐ[volume] (c • J z : State) :=
    ⟨hP.1, hEig ▸ hP.2⟩
  obtain ⟨ψ, B, hB, hψc, hψ, hBound⟩ :=
    @exists_bounded_continuous_rep_of_physical_heat_eigenstate N M ωx ωy w hw hKato
      (J z) c (Real.exp_pos _) t₀ ht₀ 0 hRep
  have hEq := Measure.eq_of_ae_eq (hψ.symm.trans hφ) hψc hφc
  exact ⟨B, hB, hEq ▸ hBound⟩

set_option maxHeartbeats 2600000 in
attribute [local irreducible] oscillatorHilbertState compactResolventHeat in
private theorem exists_eq11_literal_integrand
    {w : KatoPlane → ℝ} (hw : Measurable w) (heven : ∀ᵐ z ∂volume, w (-z) = w z)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hx : 0 < ωx) (hy : 0 < ωy) (hs : 0 < s)
    (A : G →L[ℝ] G →L[ℝ] ℝ) (T : State →L[ℝ] G) (R : Op)
    (hR : R = (J).comp T) (hA : @trappedGraphPair N M ωx ωy 0 w s A)
    (hT : ∀ u y, A (T u) y = ⟪u, J y⟫_ℝ)
    (hPos : R.IsPositive) (hCompact : IsCompactOperator R)
    (read : @ZeroHeatPathReadback N M ωx ωy w (compactResolventHeat R hCompact hPos.isSymmetric s))
    (z : G) (E : ℝ) (hEn : 0 ≤ E) (hEigR : R (J z) = (E+s)⁻¹ • J z)
    (φ : X → ℝ) (hφc : Continuous φ) (hφ : (J z : X → ℝ) =ᵐ[volume] φ)
    (f : StrongDual ℝ G) (hf : ∀ y : G, f y = physicalPairFormValue w (J z) (J y)) :
    let p := @groundSubtractedMehlerRow N M ωx ωy w E (f z) φ
    ∃ (L : ℝ≥0 → State →L[ℝ] G) (D : ℝ≥0 → StrongDual ℝ G →L[ℝ] State),
      (∀ t : ℝ≥0, 0 < (t : ℝ) →
        (J).comp (L t) = compactResolventHeat R hCompact hPos.isSymmetric s t) ∧
      (∀ (t : ℝ≥0), 0 < (t : ℝ) → ∀ (f : StrongDual ℝ G) (v : State),
        ⟪D t f, v⟫_ℝ = f (L t v)) ∧
      (∀ t : ℝ, 0 < t → Continuous (p t) ∧ p t =ᵐ[volume]
        ((Real.exp (t*E) • D t.toNNReal f - f z • J z : State) : X → ℝ)) ∧
      (∀ x, Measurable (fun t => p t x)) ∧
      Tendsto (fun δ => ⨆ x : X, ∫⁻ t in Ioc 0 δ, ENNReal.ofReal |p t x|)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  classical
  let p := @groundSubtractedMehlerRow N M ωx ωy w E (f z) φ
  have hE : 0 < E+s := add_pos_of_nonneg_of_pos hEn hs
  have hrel : PhysicalRelativePairBound N M w := physicalRelativePairBound_of_kato hw hKato
  have hSector := (@oscillatorHilbertState_mem_formDomain N M ωx ωy w hrel z).2.2.2
  obtain ⟨B, hB, hBound⟩ := @exists_eq11_bounded_ground_rep N M ωx ωy s w hw hKato R hPos
    hCompact z E hE hEigR read ((mem_antisymmetricConfigurationSubmodule (J z)).mpr hSector) φ hφc hφ
  have hShort := @physical_pair_harmonicRow_short_bound N M ωx ωy s w hw heven hKato
    hx hy hs A T R hR hA hT hPos hCompact read z φ hφc.measurable hφ B hB hBound f hf
  have hForcing (t : ℝ≥0) (ht : 0 < (t : ℝ)) :
      @NativePhysicalForcingRow N M ωx ωy s R hPos hCompact t w φ f :=
    @exists_native_harmonicMehler_of_physical_pair_forcing N M ωx ωy s w hw heven hKato
      hx hy hs A T R hR hA hT hPos hCompact z φ hφc.measurable hφ B hB hBound f hf t ht
  have hMaps (t : ℝ≥0) : ∃ L : State →L[ℝ] G, ∃ D : StrongDual ℝ G →L[ℝ] State,
      0 < (t : ℝ) →
      (J).comp L = compactResolventHeat R hCompact hPos.isSymmetric s t ∧
      (∀ f' v, ⟪D f',v⟫_ℝ = f' (L v)) ∧
      Continuous (p t) ∧ p t =ᵐ[volume] ((Real.exp ((t : ℝ)*E) • D f - f z • J z : State) : X → ℝ) := by
    by_cases ht : 0 < (t : ℝ)
    · let row : X → ℝ := fun x => ∫ y : X, @configurationHarmonicMehler N M ωx ωy t x y *
        (@configurationPairWeight N M w y * φ y)
      have hf₀ := hForcing t ht
      change ∃ (L : State →L[ℝ] G) (D : StrongDual ℝ G →L[ℝ] State),
        (J).comp L = compactResolventHeat R hCompact hPos.isSymmetric s t ∧
        (∀ (f' : StrongDual ℝ G) (v : State), ⟪D f',v⟫_ℝ = f' (L v)) ∧
        row =ᵐ[volume] (D f : X → ℝ) ∧ Continuous row ∧ _ at hf₀
      obtain ⟨L, D, hL, hD, hRow, hC, _⟩ := hf₀
      refine ⟨L, D, fun _ => ⟨hL, hD, ?_, ?_⟩⟩
      · exact (continuous_const.mul hC).sub (continuous_const.mul hφc)
      · filter_upwards [hRow, hφ, Lp.coeFn_sub
            (Real.exp ((t : ℝ)*E) • D f) (f z • J z),
          Lp.coeFn_smul (Real.exp ((t : ℝ)*E)) (D f), Lp.coeFn_smul (f z) (J z)] with x hx h₀ hSub h₁ h₂
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hSub h₁ h₂
        change Real.exp ((t : ℝ)*E) * row x - (f z) * φ x = _
        exact (congrArg₂ (fun a b : ℝ => Real.exp ((t : ℝ)*E) * a - f z * b) hx h₀.symm).trans
          ((congrArg₂ Sub.sub h₁ h₂).symm.trans hSub.symm)
    · exact ⟨0, 0, fun h => (ht h).elim⟩
  choose L D hLD using hMaps
  refine ⟨L, D, fun t ht => (hLD t ht).1, fun t ht => (hLD t ht).2.1, ?_, ?_, ?_⟩
  · intro t ht
    have ht' : 0 < (t.toNNReal : ℝ) := by rwa [Real.coe_toNNReal _ ht.le]
    simpa only [Real.coe_toNNReal _ ht.le] using (hLD t.toNNReal ht').2.2
  · intro x
    have hm := @measurable_configurationHarmonicMehler_row_spaceTime N M ωx ωy
      (fun y => @configurationPairWeight N M w y * φ y)
      ((measurable_configurationPairWeight hw).mul hφc.measurable)
    have hRow := hm.comp (measurable_id.prodMk (measurable_const (a := x)))
    exact ((Real.continuous_exp.measurable.comp (measurable_id.mul_const E)).mul hRow).sub measurable_const
  · exact @tendsto_physical_groundSubtracted_harmonicRow_short N M w hw hKato
      ωx ωy E hEn (f z) φ B hBound hShort

set_option maxHeartbeats 4000000 in
attribute [local irreducible] oscillatorHilbertState compactResolventHeat in
/-- For the normalized compact Taylor derivative on the literal trapped
sector, the negative derivative is the absolutely convergent time integral
of the exact uncut, ground-subtracted Mehler row. The same form vector
satisfies the physical reduced weak equation. -/
theorem exists_physical_reduced_derivative_of_uncut_mehler_and_branch
    {w : KatoPlane → ℝ} (hw : Measurable w) (heven : ∀ᵐ z ∂volume, w (-z) = w z)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hN : 2 ≤ N) (hM : 2 ≤ M) (hx : 0 < ωx)
    (hy : ((max N M - 1 : ℕ) : ℝ) * ωx < ωy) :
    let E := sectorFillingEnergy ωx ωy (groundFilling N) (groundFilling M)
    ∃ (z x₁ : G) (rep : ℝ → X → ℝ) (drep : X → ℝ) (f : StrongDual ℝ G),
      rep 0 = zeroCouplingWavefunction ωx ωy ∧
      (J z : X → ℝ) =ᵐ[volume] rep 0 ∧
      IsGappedPhysicalGroundState ωx ωy 0 w E (J z) ∧
      drep =ᵐ[volume] (J x₁ : X → ℝ) ∧ Continuous drep ∧ ⟪J z,J x₁⟫_ℝ = 0 ∧
      (∀ y : G, f y = physicalPairFormValue w (J z) (J y)) ∧
      (∀ y : G, physicalForm ωx ωy 0 w (J x₁) (J y) - E * ⟪J x₁,J y⟫_ℝ =
        -(f y - f z * ⟪J z,J y⟫_ℝ)) ∧
      (∀ (K : Set X) (hK : IsCompact K),
        let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
        ∃ (repK : ℝ → C(K, ℝ)) (dK : C(K, ℝ)),
          (∀ g k, repK g k = rep g k.val) ∧ (∀ k, dK k = drep k.val) ∧
          C187.HasQuadraticExpansion repK (repK 0) dK) ∧
      (∀ x : X, IntegrableOn (fun t => @groundSubtractedMehlerRow N M ωx ωy w E (f z) (rep 0) t x)
        (Ioi (0 : ℝ)) ∧
        drep x = -(∫ t in Ioi (0 : ℝ), @groundSubtractedMehlerRow N M ωx ωy w E (f z) (rep 0) t x)) ∧
      (∀ (K : Set X), IsCompact K →
        TendstoUniformlyOn (fun ab : ℝ × ℝ => fun x => ∫ t in Ioc ab.1 ab.2,
          @groundSubtractedMehlerRow N M ωx ωy w E (f z) (rep 0) t x)
          (fun x => -drep x) ((𝓝[>] (0 : ℝ)) ×ˢ atTop) K) ∧
      IsContinuousPhysicalGroundBranch ωx ωy w rep := by
  let E := sectorFillingEnergy ωx ωy (groundFilling N) (groundFilling M)
  have hωy : 0 < ωy := lt_of_le_of_lt (mul_nonneg (by positivity) hx.le) hy
  have hEn : 0 ≤ E := by
    dsimp only [E]
    rw [sector_ground_filling_energy]
    positivity
  have h := @exists_physical_compact_reduced_derivative_with_ground_and_branch N M ωx ωy w hw.aemeasurable
    heven hKato hN hM hx hy 1 (by norm_num)
  obtain ⟨z, x₁, rep, drep, hrep, hz, hGround, hAE, hd, hOrth, hCompactExpansion, ⟨f, hf, hWeak⟩, hBranch⟩ := h
  obtain ⟨s, hs, A, T, R, hPos, hCompact, hR, hA, hT, hEq⟩ :=
    @exists_physical_uncut_heat_sector_continuous N M ωx ωy w hw.aemeasurable heven hKato hx hωy 0
  let S := @compactResolventHeat State _ _ _ R hCompact hPos.isSymmetric s
  have hPath : @ZeroHeatPathReadback N M ωx ωy w S := by
    intro v hv term hterm t ht
    exact hEq v ((mem_antisymmetricConfigurationSubmodule v).mp hv) term hterm t ht
  have hrel : PhysicalRelativePairBound N M w := physicalRelativePairBound_of_kato hw hKato
  have hE : 0 < E+s := add_pos_of_nonneg_of_pos hEn hs
  have hGround' : IsGappedPhysicalGroundState ωx ωy 0 w E (J z) := hGround
  obtain ⟨hEig, hW, hKer⟩ :=
    @physical_weak_ground_and_reduced_resolvent_binding N M ωx ωy s w hrel hs A T R hR hA hT
      E hE z x₁ hGround' f hWeak
  have hφc : Continuous (rep 0) := by rw [hrep]; exact continuous_zeroCouplingWavefunction N M ωx ωy
  let p := @groundSubtractedMehlerRow N M ωx ωy w E (f z) (rep 0)
  obtain ⟨L, D, hL, hD, hp, hm, hShort⟩ :=
    @exists_eq11_literal_integrand N M ωx ωy s w hw heven hKato hx hωy hs A T R hR hA hT
      hPos hCompact hPath z E hEn hEig (rep 0) hφc hz f hf
  have hu : ⟪-(J x₁),J z⟫_ℝ = 0 := by rw [inner_neg_left, real_inner_comm (J z) (J x₁), hOrth, neg_zero]
  have hq : Continuous (fun x => -drep x) := hd.neg
  have hqAE : (fun x => -drep x) =ᵐ[volume] ((-(J x₁) : State) : X → ℝ) := by
    filter_upwards [hAE, Lp.coeFn_neg (J x₁)] with x hx hNeg
    exact (congrArg Neg.neg hx).trans hNeg.symm
  obtain ⟨hInt, hRep, hUniform⟩ := @physical_eq11_improper_integral N M ωx ωy s w hw hKato hrel hs A T R hR
    hA hT hPos hCompact z E hE hEig hGround' hPath L D hL hD f p hp hm hShort
    (-(J x₁)) hW hu hKer (fun x => -drep x) hq hqAE
  refine ⟨z, x₁, rep, drep, f, hrep, hz, hGround, hAE, hd, hOrth, hf, hWeak,
    hCompactExpansion, (fun x => ⟨hInt x, ?_⟩), hUniform, hBranch⟩
  have hX := congrFun hRep x
  exact (neg_neg (drep x)).symm.trans (congrArg Neg.neg hX.symm)


set_option maxHeartbeats 900000 in
attribute [local irreducible] oscillatorHilbertState compactResolventHeat in
/-- The previous exact Eq. (11) interface. -/
theorem exists_physical_reduced_derivative_of_uncut_mehler
    {w : KatoPlane → ℝ} (hw : Measurable w) (heven : ∀ᵐ z ∂volume, w (-z) = w z)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hN : 2 ≤ N) (hM : 2 ≤ M) (hx : 0 < ωx)
    (hy : ((max N M - 1 : ℕ) : ℝ) * ωx < ωy) :
    let E := sectorFillingEnergy ωx ωy (groundFilling N) (groundFilling M)
    ∃ (z x₁ : G) (rep : ℝ → X → ℝ) (drep : X → ℝ) (f : StrongDual ℝ G),
      rep 0 = zeroCouplingWavefunction ωx ωy ∧
      (J z : X → ℝ) =ᵐ[volume] rep 0 ∧
      IsGappedPhysicalGroundState ωx ωy 0 w E (J z) ∧
      drep =ᵐ[volume] (J x₁ : X → ℝ) ∧ Continuous drep ∧ ⟪J z,J x₁⟫_ℝ = 0 ∧
      (∀ y : G, f y = physicalPairFormValue w (J z) (J y)) ∧
      (∀ y : G, physicalForm ωx ωy 0 w (J x₁) (J y) - E * ⟪J x₁,J y⟫_ℝ =
        -(f y - f z * ⟪J z,J y⟫_ℝ)) ∧
      (∀ (K : Set X) (hK : IsCompact K),
        let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
        ∃ (repK : ℝ → C(K, ℝ)) (dK : C(K, ℝ)),
          (∀ g k, repK g k = rep g k.val) ∧ (∀ k, dK k = drep k.val) ∧
          C187.HasQuadraticExpansion repK (repK 0) dK) ∧
      (∀ x : X, IntegrableOn (fun t => @groundSubtractedMehlerRow N M ωx ωy w E (f z) (rep 0) t x)
        (Ioi (0 : ℝ)) ∧
        drep x = -(∫ t in Ioi (0 : ℝ), @groundSubtractedMehlerRow N M ωx ωy w E (f z) (rep 0) t x)) ∧
      ∀ (K : Set X), IsCompact K →
        TendstoUniformlyOn (fun ab : ℝ × ℝ => fun x => ∫ t in Ioc ab.1 ab.2,
          @groundSubtractedMehlerRow N M ωx ωy w E (f z) (rep 0) t x)
          (fun x => -drep x) ((𝓝[>] (0 : ℝ)) ×ˢ atTop) K := by
  obtain ⟨z,x₁,rep,drep,f,h0,hAE,hGround,hdAE,hd,hOrth,hf,hWeak,hComp,hEq,hUniform,_⟩ :=
    @exists_physical_reduced_derivative_of_uncut_mehler_and_branch N M ωx ωy w hw heven hKato hN hM hx hy
  exact ⟨z,x₁,rep,drep,f,h0,hAE,hGround,hdAE,hd,hOrth,hf,hWeak,hComp,hEq,hUniform⟩

end C187.PassB



end
