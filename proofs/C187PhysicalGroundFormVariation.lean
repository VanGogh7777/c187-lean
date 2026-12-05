/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Authors: Mark Gladden
-/

module

public import C187WeakBranchDerivative
public import C187CommonGraphForms
public import C187KatoGroundRayBranch

@[expose] public section


/-! The actual physical first variation on the oscillator form graph. -/

open Filter MeasureTheory InnerProductSpace
open scoped Topology InnerProductSpace

namespace C187.PassB

variable {N M : ℕ} {ωx ωy : ℝ}
local notation "State" => ConfigurationL2 N M
local notation "Graph" => oscillatorHilbertGraph N M ωx ωy
local notation "J" => oscillatorHilbertState N M ωx ωy

private theorem zero_physicalForm_swap (w : KatoPlane → ℝ) (u v : State) :
    physicalForm ωx ωy 0 w u v = physicalForm ωx ωy 0 w v u := by
  have hk : (∑ i : Fin (N + M) × Fin 2, ∫ x, formPartials u i x * formPartials v i x) =
      ∑ i : Fin (N + M) × Fin 2, ∫ x, formPartials v i x * formPartials u i x :=
    Finset.sum_congr rfl fun _ _ => integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
  have hU : (∫ x, oscillatorWeight ωx ωy x * u x * v x) = ∫ x, oscillatorWeight ωx ωy x * v x * u x :=
    integral_congr_ae (ae_of_all _ fun _ => mul_right_comm _ _ _)
  unfold physicalForm weightedSchrodingerForm
  simp only [zero_mul, add_zero, hk, hU]

attribute [local irreducible] configurationPairWeight oscillatorHilbertState physicalKinetic in
set_option maxHeartbeats 1000000 in
/-- The physical branch derivative belongs to the actual form graph. Its weak equation
has the rank-one projected pair forcing with a negative sign, and the energy derivative
is the diagonal pair form. This does not require the product forcing to be in L². -/
theorem physical_ground_form_variation {w : KatoPlane → ℝ}
    (hw : AEMeasurable w volume) (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    {φ : ℝ → State} {u d : State} {energy : ℝ → ℝ} {E E₁ : ℝ}
    (hφ : C187.HasQuadraticExpansion φ u d) (hE : C187.HasQuadraticExpansion energy E E₁)
    (hGround : ∀ᶠ g in 𝓝 (0 : ℝ), IsGappedPhysicalGroundState ωx ωy g w (energy g) (φ g)) :
    ∃ x₀ x₁ : Graph, J x₀ = u ∧ J x₁ = d ∧ ⟪u, d⟫_ℝ = 0 ∧
      E₁ = physicalPairFormValue w u u ∧
      ∃ f : StrongDual ℝ Graph, (∀ y : Graph, f y = physicalPairFormValue w u (J y)) ∧
        ∀ y : Graph, physicalForm ωx ωy 0 w d (J y) - E * ⟪d, J y⟫_ℝ =
          -(f y - f x₀ * ⟪u, J y⟫_ℝ) := by
  let v := hw.mk w
  have hwv : w =ᵐ[volume] v := hw.ae_eq_mk
  have hKatoV : Tendsto (planarKato v) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rwa [← planarKato_congr_ae hwv]
  have hRel : PhysicalRelativePairBound N M v :=
    physicalRelativePairBound_of_kato hw.measurable_mk hKatoV
  have hDom := @physicalFormDomain_congr_ae N M w v hwv ωx ωy
  have hForm (g : ℝ) (f k : State) : physicalForm ωx ωy g w f k = physicalForm ωx ωy g v f k :=
    physicalForm_congr_ae hwv ωx ωy g f k
  have hPair (f k : State) : physicalPairFormValue w f k = physicalPairFormValue v f k := by
    exact integral_congr_ae ((configurationPairWeight_congr_ae (N := N) (M := M) hwv).mono
      fun q hq => congrArg (fun a : ℝ => a * f q * k q) hq)
  obtain ⟨s, _, hForms⟩ := exists_common_physicalGraphForms
    (N := N) (M := M) (ωx := ωx) (ωy := ωy) (w := v) hw.measurable_mk hRel
  have hs₀ : |(0 : ℝ)| ≤ 1 := by norm_num
  have hs₁ : |(1 : ℝ)| ≤ 1 := by norm_num
  have hFirst := hForms 0 hs₀
  have hSecond := hForms 1 hs₁
  obtain ⟨B₀, hb₀⟩ := hFirst
  obtain ⟨B₁, hb₁⟩ := hSecond
  unfold IsShiftedPhysicalGraphForm at hb₀ hb₁
  have hB₀co := hb₀.1
  have hB₀ := hb₀.2
  have hB₁ := hb₁.2
  let V : Graph →L[ℝ] Graph →L[ℝ] ℝ := B₁ - B₀
  have hV (x y : Graph) : V x y = physicalPairFormValue v (J x) (J y) := by
    change B₁ x y - B₀ x y = _
    refine (congrArg₂ (· - ·) (hB₁ x y) (hB₀ x y)).trans ?_
    unfold physicalPairFormValue physicalForm weightedSchrodingerForm
    ring
  have hB (x y : Graph) : B₀ x y =
      physicalForm ωx ωy 0 w (J x) (J y) + s * ⟪J x, J y⟫_ℝ := by
    exact (hB₀ x y).trans (congrArg (· + s * ⟪J x, J y⟫_ℝ) (hForm 0 (J x) (J y)).symm)
  have hW (x y : Graph) : V x y = physicalPairFormValue w (J x) (J y) :=
    (hV x y).trans (hPair (J x) (J y)).symm
  have hAffine (g : ℝ) (f k : State) : physicalForm ωx ωy g w f k =
      physicalForm ωx ωy 0 w f k + g * physicalPairFormValue w f k := by
    unfold physicalForm weightedSchrodingerForm physicalPairFormValue
    ring
  have hJDom (y : Graph) : J y ∈ physicalFormDomain ωx ωy w := by
    rw [hDom]
    exact oscillatorHilbertState_mem_formDomain hRel y
  have hLift : ∀ᶠ g in 𝓝 (0 : ℝ), ∃ x : Graph, J x = φ g ∧
      ∀ y : Graph, B₀ x y + g * V x y = (energy g + s) * ⟪φ g, J y⟫_ℝ := by
    filter_upwards [hGround] with g hg
    have hState : φ g ∈ physicalFormDomain ωx ωy v := hDom ▸ hg.1
    have hExists : ∃ x : Graph, J x = φ g :=
      @exists_oscillatorHilbertState_eq N M ωx ωy v hRel (φ g) hState
    obtain ⟨x, hx⟩ := hExists
    refine ⟨x, hx, fun y => ?_⟩
    have hPairing := congrArg₂ (· + g * ·) (hB x y) (hW x y)
    have h := hg.2.2.1 (J y) (hJDom y)
    rw [hAffine] at h
    refine hPairing.trans ?_
    rw [hx]
    linarith only [h]
  have hEs : C187.HasQuadraticExpansion (fun g => energy g + s) (E + s) E₁ := by
    unfold C187.HasQuadraticExpansion at hE ⊢
    refine hE.congr_left fun g => ?_
    simp only [smul_eq_mul]
    ring
  have hDiff : ∃ x₀ x₁ : Graph, J x₀ = u ∧ J x₁ = d ∧
      ∀ y : Graph, V x₀ y + B₀ x₁ y = E₁ * ⟪u, J y⟫_ℝ + (E + s) * ⟪d, J y⟫_ℝ :=
    C187.exists_weak_branch_bilin_derivative (X := Graph) (H := State) J B₀ V hB₀co hφ hEs hLift
  obtain ⟨x₀, x₁, hx₀, hx₁, hDerivative⟩ := hDiff
  have hOrth := C187.inner_eq_zero_of_deriv_norm_one hφ (hGround.mono fun _ hg => hg.2.1)
  have hWeak (y : Graph) : physicalForm ωx ωy 0 w d (J y) - E * ⟪d, J y⟫_ℝ =
      E₁ * ⟪u, J y⟫_ℝ - physicalPairFormValue w u (J y) := by
    let L (p q : State) := physicalPairFormValue w p (J y) +
      (physicalForm ωx ωy 0 w q (J y) + s * ⟪q, J y⟫_ℝ)
    have hLeft : V x₀ y + B₀ x₁ y = L u d :=
      (congrArg₂ (· + ·) (hW x₀ y) (hB x₁ y)).trans (congrArg₂ L hx₀ hx₁)
    have h : L u d = _ := hLeft.symm.trans (hDerivative y)
    dsimp only [L] at h
    linarith only [h]
  have h₀ : IsGappedPhysicalGroundState ωx ωy 0 w E u :=
    (congrArg₂ (IsGappedPhysicalGroundState ωx ωy 0 w) hE.at_zero hφ.at_zero) ▸ hGround.self_of_nhds
  have hEnergy : E₁ = physicalPairFormValue w u u := by
    have hWeak₀ : physicalForm ωx ωy 0 w d u - E * ⟪d, u⟫_ℝ =
        E₁ * ⟪u, u⟫_ℝ - physicalPairFormValue w u u :=
      (congrArg (fun z : State => physicalForm ωx ωy 0 w d z - E * ⟪d, z⟫_ℝ =
        E₁ * ⟪u, z⟫_ℝ - physicalPairFormValue w u z) hx₀) ▸ hWeak x₀
    have hDomD : d ∈ physicalFormDomain ωx ωy w := hx₁ ▸ hJDom x₁
    have hQ : physicalForm ωx ωy 0 w d u = 0 :=
      (zero_physicalForm_swap (ωx := ωx) (ωy := ωy) w d u).trans
        ((h₀.2.2.1 d hDomD).trans (by rw [hOrth, mul_zero]))
    have hSelf : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, h₀.2.1, one_pow]
    have hOrth' : ⟪d, u⟫_ℝ = 0 := (real_inner_comm u d).trans hOrth
    have h := (congrArg₂ (fun a b : ℝ => a - E * b) hQ hOrth').symm.trans hWeak₀
    linarith only [h.trans (congrArg (fun z : ℝ => E₁ * z - physicalPairFormValue w u u) hSelf)]
  have hForce (y : Graph) : V x₀ y = physicalPairFormValue w u (J y) :=
    (hW x₀ y).trans (congrArg (fun z : State => physicalPairFormValue w z (J y)) hx₀)
  refine ⟨x₀, x₁, hx₀, hx₁, hOrth, hEnergy, V x₀, ?_, ?_⟩
  · exact hForce
  · intro y
    have hDiag := (hForce x₀).trans (congrArg (physicalPairFormValue w u) hx₀)
    linarith only [hWeak y, congrArg (· * ⟪u, J y⟫_ℝ) (hEnergy.trans hDiag.symm), hForce y]

end C187.PassB


end
