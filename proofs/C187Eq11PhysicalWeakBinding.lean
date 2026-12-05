/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Authors: Mark Gladden
-/

module

public import C187NativeProjectedModeIntegral
public import C187PhysicalCompactReducedDerivative

@[expose] public section


/-! Ground-mode and reduced-inverse readback for the exact shifted trapped
weak resolvent. -/

open Filter MeasureTheory InnerProductSpace
open scoped Topology InnerProductSpace

namespace C187.PassB

variable {N M : ℕ} {ωx ωy s : ℝ}
local notation "X" => Configuration N M
local notation "State" => ConfigurationL2 N M
local notation "G" => oscillatorHilbertGraph N M ωx ωy
local notation "J" => oscillatorHilbertState N M ωx ωy
local notation "Op" => State →L[ℝ] State

private theorem physicalForm_swap (w : KatoPlane → ℝ) (u v : State) :
    physicalForm ωx ωy 0 w u v = physicalForm ωx ωy 0 w v u := by
  have hk : (∑ i : Fin (N+M) × Fin 2, ∫ x, formPartials u i x * formPartials v i x) =
      ∑ i : Fin (N+M) × Fin 2, ∫ x, formPartials v i x * formPartials u i x := by
    apply Finset.sum_congr rfl
    intro i _
    exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)
  have hw (W : X → ℝ) :
      (∫ x, W x * u x * v x) = ∫ x, W x * v x * u x :=
    integral_congr_ae (Eventually.of_forall fun _ => mul_right_comm _ _ _)
  unfold physicalForm weightedSchrodingerForm
  rw [hk, hw (oscillatorWeight ωx ωy), hw (configurationPairWeight w)]

set_option maxHeartbeats 1700000 in
attribute [local irreducible] oscillatorHilbertState in
theorem physical_weak_ground_and_reduced_resolvent_binding {w : KatoPlane → ℝ}
    (hrel : PhysicalRelativePairBound N M w) (hs : 0 < s)
    (A : G →L[ℝ] G →L[ℝ] ℝ) (T : State →L[ℝ] G) (R : Op)
    (hR : R = (J).comp T) (hA : @trappedGraphPair N M ωx ωy 0 w s A)
    (hT : ∀ v y, A (T v) y = ⟪v,J y⟫_ℝ)
    (E : ℝ) (hE : 0 < E+s) (z x₁ : G)
    (hGround : IsGappedPhysicalGroundState ωx ωy 0 w E (J z))
    (f : StrongDual ℝ G)
    (hWeak : ∀ y : G, physicalForm ωx ωy 0 w (J x₁) (J y) - E * ⟪J x₁,J y⟫_ℝ =
      -(f y - f z * ⟪J z,J y⟫_ℝ)) :
    R (J z) = (E+s)⁻¹ • J z ∧
    (∀ v : State, f (T v) - f z * ⟪J z,R v⟫_ℝ =
      ⟪-(J x₁),v⟫_ℝ - (E+s) * ⟪-(J x₁),R v⟫_ℝ) ∧
    (∀ v : State, R v = 0 → ⟪-(J x₁),v⟫_ℝ = 0) := by
  have hAc := @trappedGraphPair_zero_coercive N M ωx ωy s w hs A hA
  have hJ := @native_zero_trapped_graph_state_injective N M ωx ωy s w hs A hA
  have hComp (v : State) : R v = J (T v) := congrArg (fun Q : Op => Q v) hR
  have hSym (y z' : G) : A y z' = A z' y := by
    calc
      A y z' = physicalForm ωx ωy 0 w (J y) (J z') + s * ⟪J y,J z'⟫_ℝ := hA y z'
      _ = physicalForm ωx ωy 0 w (J z') (J y) + s * ⟪J z',J y⟫_ℝ :=
        congrArg₂ (· + s * ·) (physicalForm_swap (ωx := ωx) (ωy := ωy) w (J y) (J z'))
          (real_inner_comm _ _)
      _ = A z' y := (hA z' y).symm
  have hEigen (y : G) : A ((E+s)⁻¹ • z) y = ⟪J z,J y⟫_ℝ := by
    have hForm := hGround.2.2.1 (J y)
      (@oscillatorHilbertState_mem_formDomain N M ωx ωy w hrel y)
    have hAz : A z y = (E+s) * ⟪J z,J y⟫_ℝ := by rw [hA z y, hForm, add_mul]
    have hScale := congrArg (fun Q : G →L[ℝ] ℝ => Q y) (A.map_smul (E+s)⁻¹ z)
    change A ((E+s)⁻¹ • z) y = (E+s)⁻¹ * A z y at hScale
    let I : ℝ := ⟪J z,J y⟫_ℝ
    calc
      _ = (E+s)⁻¹ * A z y := hScale
      _ = (E+s)⁻¹ * ((E+s) * I) := congrArg ((E+s)⁻¹ * ·) hAz
      _ = I := by rw [← mul_assoc, inv_mul_cancel₀ hE.ne', one_mul]
  have hJoin : T (J z) = (E+s)⁻¹ • z :=
    weakGraph_eq_of_same_pairing (E := G) (B := A) hAc (fun y => (hT (J z) y).trans (hEigen y).symm)
  refine ⟨(hComp _).trans ((congrArg (fun x : G => J x) hJoin).trans ((J).map_smul _ _)), ?_, ?_⟩
  · intro v
    have hout := hWeak (T v)
    have hA' := (hA x₁ (T v)).symm
    rw [hSym x₁ (T v), hT v x₁, real_inner_comm (J x₁)] at hA'
    have hPair : f (T v) - f z * ⟪J z,J (T v)⟫_ℝ =
        -⟪J x₁,v⟫_ℝ + (E+s) * ⟪J x₁,J (T v)⟫_ℝ := by linarith only [hout, hA']
    calc
      _ = f (T v) - f z * ⟪J z,J (T v)⟫_ℝ :=
        congrArg (fun q : State => f (T v) - f z * ⟪J z,q⟫_ℝ) (hComp v)
      _ = -⟪J x₁,v⟫_ℝ + (E+s) * ⟪J x₁,J (T v)⟫_ℝ := hPair
      _ = _ := by
        have h₁ : ⟪-(J x₁),v⟫_ℝ = -⟪J x₁,v⟫_ℝ := inner_neg_left _ _
        have h₂ : ⟪-(J x₁),R v⟫_ℝ = -⟪J x₁,J (T v)⟫_ℝ :=
          (inner_neg_left _ _).trans (congrArg (fun q : State => -⟪J x₁,q⟫_ℝ) (hComp v))
        calc
          _ = -⟪J x₁,v⟫_ℝ - (E+s) * (-⟪J x₁,J (T v)⟫_ℝ) := by ring
          _ = _ := congrArg₂ (fun a b : ℝ => a - (E+s) * b) h₁.symm h₂.symm
  · intro v hv
    have hTv : T v = 0 := hJ ((hComp v).symm.trans (hv.trans (J).map_zero.symm))
    have hh : ⟪v,J x₁⟫_ℝ = 0 := by rw [← hT v x₁, hTv, map_zero, zero_apply]
    rw [inner_neg_left, (real_inner_comm v (J x₁)).trans hh, neg_zero]

end C187.PassB


end
