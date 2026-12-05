/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Authors: Mark Gladden
-/

module

public import C187KatoResolventTaylor
public import C187PhysicalSimpleBranch

@[expose] public section


/-! The two-sided simple branch of the physical closed-form resolvent. -/

open Filter MeasureTheory C187.Occupation
open scoped Topology InnerProductSpace

namespace C187.PassB

set_option maxHeartbeats 1200000

/-- Under the printed oscillator gap and planar Kato hypotheses, the actual
closed-form resolvent has a simple normalized near-zero branch with the
printed initial wavefunction and quadratic L² and energy remainders. -/
theorem exists_physicalKatoSimpleBranch {N M : ℕ} {w : KatoPlane → ℝ}
    (hw : AEMeasurable w volume) (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    {ωx ωy : ℝ} (hN : 2 ≤ N) (hM : 2 ≤ M) (hx : 0 < ωx)
    (hy : ((max N M - 1 : ℕ) : ℝ) * ωx < ωy) :
    let H := ConfigurationL2 N M
    let E₀ := sectorFillingEnergy ωx ωy (groundFilling N) (groundFilling M)
    ∃ s > (0 : ℝ), ∃ (R : ℝ → H →L[ℝ] H) (D : H →L[ℝ] H)
      (u φ₁ : H) (φ : ℝ → H) (E₁ : ℝ),
      C187.HasQuadraticExpansion R (R 0) D ∧ 0 < ‖R 0‖ ∧
      (⇑u) =ᵐ[volume] zeroCouplingWavefunction ωx ωy ∧
      C187.HasQuadraticExpansion φ u φ₁ ∧
      C187.HasQuadraticExpansion (fun g ↦ ‖R g‖⁻¹ - s) E₀ E₁ ∧
      ∀ᶠ g : ℝ in 𝓝 0, ‖φ g‖ = 1 ∧ 0 < ⟪u, φ g⟫_ℝ ∧
        R g (φ g) = ‖R g‖ • φ g ∧
        (∀ v : H, R g v = ‖R g‖ • v → ∃ a : ℝ, v = a • φ g) ∧
        IsCompactOperator (R g) ∧ (R g).IsSymmetric ∧
        (∀ v : H, 0 ≤ ⟪R g v, v⟫_ℝ) ∧
        (∀ z : oscillatorHilbertGraph N M ωx ωy, (1 / 4 : ℝ) * ‖z‖ ^ 2 ≤
          shiftedPhysicalEnergy ωx ωy g w s (oscillatorHilbertState N M ωx ωy z)) ∧
        ∀ f, R g f ∈ physicalFormDomain ωx ωy w ∧
          (∀ v ∈ physicalFormDomain ωx ωy w,
            physicalForm ωx ωy g w (R g f) v +
              s * ⟪R g f, v⟫_ℝ = ⟪f, v⟫_ℝ) ∧
          (∀ u ∈ physicalFormDomain ωx ωy w,
            (∀ v ∈ physicalFormDomain ωx ωy w,
              physicalForm ωx ωy g w u v + s * ⟪u, v⟫_ℝ = ⟪f, v⟫_ℝ) → u = R g f) := by
  let wₘ := hw.mk w
  have hKatoₘ : Tendsto (planarKato wₘ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    change Tendsto (planarKato (hw.mk w)) (𝓝[>] (0 : ℝ)) (𝓝 0)
    rwa [← planarKato_congr_ae hw.ae_eq_mk]
  have hRel : PhysicalRelativePairBound N M wₘ :=
    physicalRelativePairBound_of_kato hw.measurable_mk hKatoₘ
  have hωy : 0 < ωy := (mul_nonneg (by positivity) hx.le).trans_lt hy
  obtain ⟨s, hs, R, D, hR, hCoerc, hFam⟩ :=
    exists_firstOrder_physicalKatoWeakResolvent_withCoercivity (N := N) (M := M)
      hw.measurable_mk.aemeasurable hKatoₘ hx hωy (G := 1) zero_lt_one
  have hInit := hFam 0 (by norm_num)
  have hNear : ∀ᶠ g : ℝ in 𝓝 0, |g| ≤ 1 :=
    Filter.mem_of_superset (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one) (by
      intro g hg
      change |g| ≤ 1
      exact le_of_lt (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hg))
  have hPos : ∀ᶠ g : ℝ in 𝓝 0, IsCompactOperator (R g) ∧ (R g).IsSymmetric ∧
      ∀ x : ConfigurationL2 N M, 0 ≤ ⟪R g x, x⟫_ℝ := hNear.mono fun g hg ↦
    ⟨(hFam g hg).1, ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (hFam g hg).2.1,
      (hFam g hg).2.2.1⟩
  obtain ⟨u, φ₁, φ, E₁, hNormPos, hu, hφ, hEnergy, hEig⟩ :=
    physicalSimpleBranch_of_weakResolvent hw.measurable_mk hRel hN hM hx hy hs R D
      hInit.2.2.2 (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hInit.2.1) hR hPos
  have hDom := physicalFormDomain_congr_ae (N := N) (M := M) hw.ae_eq_mk ωx ωy
  have hForm (g : ℝ) : physicalForm (N := N) (M := M) ωx ωy g w =
      physicalForm ωx ωy g wₘ := funext fun u₁ => funext fun u₂ =>
    physicalForm_congr_ae hw.ae_eq_mk ωx ωy g u₁ u₂
  refine ⟨s, hs, R, D, u, φ₁, φ, E₁, hR, hNormPos, hu, hφ, hEnergy, ?_⟩
  filter_upwards [hNear, hEig, hPos] with g hg he hpg
  refine ⟨he.1, he.2.1, he.2.2.1, he.2.2.2, hpg.1, hpg.2.1, hpg.2.2, ?_, ?_⟩
  · intro z
    change (1 / 4 : ℝ) * ‖z‖ ^ 2 ≤
      physicalForm ωx ωy g w (oscillatorHilbertState N M ωx ωy z)
        (oscillatorHilbertState N M ωx ωy z) +
      s * ‖oscillatorHilbertState N M ωx ωy z‖ ^ 2
    rw [hForm g]
    exact hCoerc g hg z
  · rw [hDom, hForm g]
    exact (hFam g hg).2.2.2

end C187.PassB


end
