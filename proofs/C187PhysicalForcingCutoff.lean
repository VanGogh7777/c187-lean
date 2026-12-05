/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Authors: Mark Gladden
-/

module

public import C187PhysicalCutoffResidual
public import C187ReducedFormBilinData

@[expose] public section


/-! The exact singular pair forcing is a form-dual norm limit of L² forcings. -/

open Filter MeasureTheory InnerProductSpace Set
open scoped Topology InnerProductSpace

namespace C187.PassB

private theorem tendsto_dual_of_eventual_unit_bound {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : StrongDual ℝ Y} {F : ℕ → StrongDual ℝ Y}
    (h : ∀ a > (0 : ℝ), ∀ᶠ n in atTop, ∀ y : Y, ‖y‖ ≤ 1 → |(F n - f) y| < a) :
    Tendsto F atTop (𝓝 f) := by
  apply tendsto_iff_norm_sub_tendsto_zero.2
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n =>
    ha.trans_le (norm_nonneg (F n - f)), ?_⟩
  intro a ha
  have hHalf : 0 < a / 2 := by positivity
  filter_upwards [h (a / 2) hHalf] with n hn
  have hn' : ‖F n - f‖ ≤ a / 2 := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm hHalf.le
    intro y hy
    exact (hn y hy.le).le
  exact hn'.trans_lt (by linarith)

variable {N M : ℕ} {ωx ωy : ℝ}
local notation "State" => ConfigurationL2 N M
local notation "Graph" => oscillatorHilbertGraph N M ωx ωy
local notation "J" => oscillatorHilbertState N M ωx ωy

attribute [local irreducible] configurationPairWeight oscillatorHilbertState in
set_option maxHeartbeats 1200000 in
/-- Bounded magnitude cutoffs of the complete signed pair field times the fixed state
converge in the oscillator form dual. The original forcing need not be square-integrable. -/
theorem exists_physical_forcing_cutoff {w : KatoPlane → ℝ} (hw : Measurable w)
    (hRel : PhysicalRelativePairBound N M w) (x : Graph) (f : StrongDual ℝ Graph)
    (hf : ∀ y : Graph, f y = physicalPairFormValue w (J x) (J y)) :
    ∃ F : ℕ → State,
      (∀ n, (F n : Configuration N M → ℝ) =ᵐ[volume] fun q =>
        if |configurationPairWeight w q| ≤ (n : ℝ) then configurationPairWeight w q * J x q else 0) ∧
      Tendsto (fun n => (toDual ℝ State (F n)).comp J) atTop (𝓝 f) := by
  let V := configurationPairWeight (N := N) (M := M) w
  have hV : Measurable V := measurable_configurationPairWeight hw
  let tail (n : ℕ) : Set (Configuration N M) := {q | (n : ℝ) < |V q|}
  have hTail (n : ℕ) : MeasurableSet (tail n) :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hV)
  let G (n : ℕ) : Configuration N M → ℝ := (tail n)ᶜ.indicator fun q => V q * J x q
  have hG (n : ℕ) : MemLp (G n) 2 volume := by
    refine MemLp.of_le_mul (c := (n : ℝ)) (Lp.memLp (J x))
      ((hV.aestronglyMeasurable.mul (Lp.aestronglyMeasurable (J x))).indicator (hTail n).compl) ?_
    apply ae_of_all
    intro q
    dsimp only [G]
    by_cases hq : q ∈ tail n
    · rw [indicator_of_notMem (notMem_compl_iff.mpr hq), norm_zero]
      positivity
    · rw [indicator_of_mem (show q ∈ (tail n)ᶜ from hq), norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (le_of_not_gt hq) (norm_nonneg _)
  let F (n : ℕ) := (hG n).toLp (G n)
  refine ⟨F, ?_, ?_⟩
  · intro n
    refine ((hG n).coeFn_toLp).trans (ae_of_all volume fun q => ?_)
    dsimp only [G]
    by_cases hq : q ∈ tail n
    · rw [indicator_of_notMem (notMem_compl_iff.mpr hq), ite_eq_right (not_le.mpr hq)]
    · rw [indicator_of_mem (show q ∈ (tail n)ᶜ from hq), ite_eq_left (le_of_not_gt hq)]
  have hTest (n : ℕ) (y : Graph) : ((toDual ℝ State (F n)).comp J - f) y =
      -physicalPairCutoffResidual w n (J x) (J y) := by
    have hInt : Integrable (fun q => V q * J x q * J y q) :=
      (oscillatorHilbertState_mem_formDomain hRel x).2.2.1.integrable_mul
        (oscillatorHilbertState_mem_formDomain hRel y).2.2.1 hV.aemeasurable
        (Lp.memLp (J x)) (Lp.memLp (J y))
    have hApprox : ⟪F n, J y⟫_ℝ = ∫ q in (tail n)ᶜ, V q * J x q * J y q := by
      rw [L2.inner_def, ← integral_indicator (hTail n).compl]
      apply integral_congr_ae
      filter_upwards [(hG n).coeFn_toLp] with q hq
      rw [Real.inner_apply, hq]
      by_cases hqt : q ∈ tail n
      · simp [G, notMem_compl_iff.mpr hqt]
      · simp [G, hqt]
    change ⟪F n, J y⟫_ℝ - f y = _
    refine (congrArg₂ (· - ·) hApprox (hf y)).trans ?_
    change (∫ q in (tail n)ᶜ, V q * J x q * J y q) - (∫ q, V q * J x q * J y q) =
      -(∫ q in tail n, V q * J x q * J y q)
    have hCompl : (∫ q in (tail n)ᶜ, V q * J x q * J y q) =
        (∫ q, V q * J x q * J y q) - ∫ q in tail n, V q * J x q * J y q :=
      setIntegral_compl (hTail n) hInt
    refine (congrArg (· - (∫ q, V q * J x q * J y q)) hCompl).trans ?_
    ring
  let dualN (n : ℕ) : StrongDual ℝ Graph := (toDual ℝ State (F n)).comp J
  have hUnit (a : ℝ) (ha : 0 < a) : ∀ᶠ n in atTop,
      ∀ y : Graph, ‖y‖ ≤ 1 → |(dualN n - f) y| < a := by
    have hResidual := physicalCutoff_residual_graphUnit
      (N := N) (M := M) (ωx := ωx) (ωy := ωy) (w := w) hw hRel x ha
    filter_upwards [hResidual] with n hn
    intro y hy
    have hAbs : |(dualN n - f) y| = |physicalPairCutoffResidual w n (J x) (J y)| :=
      (congrArg abs (hTest n y)).trans (abs_neg _)
    exact hAbs.trans_lt (hn y hy)
  exact tendsto_dual_of_eventual_unit_bound (Y := Graph) (f := f) (F := dualN) hUnit

end C187.PassB


end
