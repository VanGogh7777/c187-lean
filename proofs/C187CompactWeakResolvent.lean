/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Authors: Mark Gladden
-/

module

public import C187CompactHilbertState
public import C187UniformPhysicalShift
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import all C187PhysicalWeakResolvent

@[expose] public section

open MeasureTheory InnerProductSpace
open scoped InnerProductSpace

set_option maxHeartbeats 1200000

namespace C187.PassB

variable {N M : ℕ}

private theorem exists_coercive_graphBilin_at_shift {w : KatoPlane → ℝ}
    (hw : Measurable w) (hrel : PhysicalRelativePairBound N M w) (ωx ωy g s : ℝ)
    (hDiag : ∀ z : oscillatorHilbertGraph N M ωx ωy,
      (1 / 4) * ‖z‖ ^ 2 ≤ shiftedPhysicalEnergy ωx ωy g w s (oscillatorHilbertState N M ωx ωy z)) :
    let X := FormVector N M ωx ωy
    let J := oscillatorHilbertState N M ωx ωy
    ∃ A : X →L[ℝ] X →L[ℝ] ℝ, IsCoercive A ∧ ∀ z y : X,
      A z y = physicalForm ωx ωy g w (J z) (J y) + s * ⟪J z, J y⟫_ℝ := by
  dsimp only
  let X := FormVector N M ωx ωy
  let J : X →L[ℝ] ConfigurationL2 N M := oscillatorHilbertState N M ωx ωy
  obtain ⟨t, _, A₀, _, hA₀⟩ := @exists_continuous_shiftedForm N M w hw hrel ωx ωy g
  let Mass : X →L[ℝ] X →L[ℝ] ℝ := (innerSL ℝ).bilinearComp J J
  have hMass (z y : X) : Mass z y = ⟪J z, J y⟫_ℝ := rfl
  let A : X →L[ℝ] X →L[ℝ] ℝ := A₀ + (s - t) • Mass
  have hPair (z y : X) : A z y = physicalForm ωx ωy g w (J z) (J y) + s * ⟪J z, J y⟫_ℝ := by
    simp only [A, add_apply, smul_apply, smul_eq_mul]
    calc
      _ = (physicalForm ωx ωy g w (J z) (J y) + t * ⟪J z, J y⟫_ℝ) +
          (s - t) * ⟪J z, J y⟫_ℝ :=
        congrArg₂ (fun (a b : ℝ) ↦ a + (s - t) * b) (hA₀ z y) (hMass z y)
      _ = _ := by ring
  refine ⟨A, ⟨1 / 4, by norm_num, fun z ↦ ?_⟩, hPair⟩
  have he : A z z = shiftedPhysicalEnergy ωx ωy g w s (J z) :=
    (hPair z z).trans (congrArg (fun r : ℝ ↦ physicalForm ωx ωy g w (J z) (J z) + s * r)
      (real_inner_self_eq_norm_sq (J z)))
  calc
    (1 / 4 : ℝ) * ‖z‖ * ‖z‖ = (1 / 4) * ‖z‖ ^ 2 := by ring
    _ ≤ shiftedPhysicalEnergy ωx ωy g w s (J z) := hDiag z
    _ = A z z := he.symm

/-- Exact compact self-adjoint weak resolvents for every coupling in a bounded
interval, all with the same strictly positive shift. -/
theorem exists_compact_physicalWeakResolvent_on_interval {w : KatoPlane → ℝ}
    (hw : Measurable w) (hrel : PhysicalRelativePairBound N M w)
    {ωx ωy : ℝ} (hx : 0 < ωx) (hy : 0 < ωy) {G : ℝ} (hG : 0 ≤ G) :
    ∃ s > (0 : ℝ), ∀ g : ℝ, |g| ≤ G →
      ∃ R : ConfigurationL2 N M →L[ℝ] ConfigurationL2 N M,
        IsCompactOperator R ∧ IsSelfAdjoint R ∧
        ∀ f, R f ∈ physicalFormDomain ωx ωy w ∧
          (∀ v ∈ physicalFormDomain ωx ωy w,
            physicalForm ωx ωy g w (R f) v + s * ⟪R f, v⟫_ℝ = ⟪f, v⟫_ℝ) ∧
          (∀ u ∈ physicalFormDomain ωx ωy w,
            (∀ v ∈ physicalFormDomain ωx ωy w,
              physicalForm ωx ωy g w u v + s * ⟪u, v⟫_ℝ = ⟪f, v⟫_ℝ) → u = R f) := by
  obtain ⟨s, hs, hUniform⟩ := @exists_uniform_physicalCoerciveShift N M w hrel ωx ωy G hG
  refine ⟨s, hs, fun g hg ↦ ?_⟩
  obtain ⟨A, hA, hPair⟩ := @exists_coercive_graphBilin_at_shift N M w hw hrel ωx ωy g s (hUniform g hg)
  let X := FormVector N M ωx ωy
  let J : X →L[ℝ] ConfigurationL2 N M := oscillatorHilbertState N M ωx ωy
  obtain ⟨S, hS⟩ := solve_coercive_bilin (X := X) (H := ConfigurationL2 N M) hA J
  let R := J.comp S
  have hJ : IsCompactOperator J := isCompactOperator_oscillatorHilbertState hx hy
  have hD (f : ConfigurationL2 N M) : R f ∈ physicalFormDomain ωx ωy w :=
    oscillatorHilbertState_mem_formDomain hrel (S f)
  have hWeak (f u : ConfigurationL2 N M) (hu : u ∈ physicalFormDomain ωx ωy w) :
      physicalForm ωx ωy g w (R f) u + s * ⟪R f, u⟫_ℝ = ⟪f, u⟫_ℝ := by
    obtain ⟨y, rfl⟩ := exists_oscillatorHilbertState_eq hrel hu
    exact (hPair (S f) y).symm.trans ((hS f).1 y)
  refine ⟨R, hJ.comp_clm S, physicalWeakResolvent_isSelfAdjoint (fun f ↦ ⟨hD f, hWeak f⟩),
    fun f ↦ ⟨hD f, hWeak f, ?_⟩⟩
  intro u hu hsol
  obtain ⟨z, rfl⟩ := exists_oscillatorHilbertState_eq hrel hu
  have hz : z = S f := (hS f).2 z fun y ↦
    (hPair z y).trans (hsol (J y) (oscillatorHilbertState_mem_formDomain hrel y))
  exact congrArg J hz

end C187.PassB

end
