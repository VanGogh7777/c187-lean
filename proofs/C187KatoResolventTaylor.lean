/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Authors: Mark Gladden
-/

module

public import C187PhysicalResolventTaylor
public import C187CompactKatoWeakResolvent
public import C187GroundBranchTaylor

@[expose] public section


/-! The physical first-order compact resolvent for the full measurable planar Kato class. -/

open Filter MeasureTheory Asymptotics
open scoped Topology InnerProductSpace

namespace C187.PassB

set_option maxHeartbeats 1000000

/-- The actual measurable planar Kato weak resolvent is positive, compact and
self-adjoint at a common shift and has a quadratic operator-norm remainder. -/
theorem exists_firstOrder_physicalKatoWeakResolvent_withCoercivity {N M : ℕ} {w : KatoPlane → ℝ}
    (hw : AEMeasurable w volume) (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    {ωx ωy : ℝ} (hx : 0 < ωx) (hy : 0 < ωy) {G : ℝ} (hG : 0 < G) :
    let H := ConfigurationL2 N M
    ∃ s > (0 : ℝ), ∃ (R : ℝ → H →L[ℝ] H) (D : H →L[ℝ] H),
      C187.HasQuadraticExpansion R (R 0) D ∧
      (∀ g, |g| ≤ G → ∀ z : oscillatorHilbertGraph N M ωx ωy,
        (1 / 4 : ℝ) * ‖z‖ ^ 2 ≤
          shiftedPhysicalEnergy ωx ωy g w s (oscillatorHilbertState N M ωx ωy z)) ∧
      ∀ g : ℝ, |g| ≤ G →
        IsCompactOperator (R g) ∧ IsSelfAdjoint (R g) ∧
        (∀ f : H, 0 ≤ ⟪R g f, f⟫_ℝ) ∧
        (∀ f, R g f ∈ physicalFormDomain ωx ωy w ∧
          (∀ v ∈ physicalFormDomain ωx ωy w,
            physicalForm ωx ωy g w (R g f) v +
              s * ⟪R g f, v⟫_ℝ = ⟪f, v⟫_ℝ) ∧
          (∀ u ∈ physicalFormDomain ωx ωy w,
            (∀ v ∈ physicalFormDomain ωx ωy w,
              physicalForm ωx ωy g w u v + s * ⟪u, v⟫_ℝ = ⟪f, v⟫_ℝ) → u = R g f)) := by
  let v := hw.mk w
  have hv : Tendsto (planarKato v) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    change Tendsto (planarKato (hw.mk w)) (𝓝[>] (0 : ℝ)) (𝓝 0)
    rwa [← planarKato_congr_ae hw.ae_eq_mk]
  have hDom := physicalFormDomain_congr_ae (N := N) (M := M) hw.ae_eq_mk ωx ωy
  have hForm (g : ℝ) : physicalForm (N := N) (M := M) ωx ωy g w =
      physicalForm ωx ωy g v := funext fun u₁ => funext fun u₂ =>
    physicalForm_congr_ae hw.ae_eq_mk ωx ωy g u₁ u₂
  have hRel : PhysicalRelativePairBound N M v :=
    physicalRelativePairBound_of_kato hw.measurable_mk hv
  obtain ⟨s, hs, R, D, C, _, hCoerc, hR⟩ :=
    exists_firstOrder_physicalWeakResolvent_withCoercivity hw.measurable_mk hRel hx hy hG.le
  refine ⟨s, hs, R, D, ?_, ?_, fun g hg ↦ ?_⟩
  · unfold C187.HasQuadraticExpansion
    refine IsBigO.of_bound C ?_
    have hsmall : ∀ᶠ g : ℝ in 𝓝 0, |g| < G := by
      exact Filter.mem_of_superset (Metric.ball_mem_nhds (0 : ℝ) hG) (by
        intro g hg
        change |g| < G
        simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hg)
    filter_upwards [hsmall] with g hg
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg g)]
    exact (hR g hg.le).2.2.2.2
  · intro g hg z
    change (1 / 4 : ℝ) * ‖z‖ ^ 2 ≤
      physicalForm ωx ωy g w (oscillatorHilbertState N M ωx ωy z)
        (oscillatorHilbertState N M ωx ωy z) +
      s * ‖oscillatorHilbertState N M ωx ωy z‖ ^ 2
    rw [hForm g]
    exact hCoerc g hg z
  · rw [hDom, hForm g]
    obtain ⟨hc, hs, hp, htest, _⟩ := hR g hg
    exact ⟨hc, hs, hp, htest⟩

/-- The actual measurable planar Kato weak resolvent is positive, compact and
self-adjoint at a common shift and has a quadratic operator-norm remainder. -/
theorem exists_firstOrder_physicalKatoWeakResolvent {N M : ℕ} {w : KatoPlane → ℝ}
    (hw : AEMeasurable w volume) (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    {ωx ωy : ℝ} (hx : 0 < ωx) (hy : 0 < ωy) {G : ℝ} (hG : 0 < G) :
    let H := ConfigurationL2 N M
    ∃ s > (0 : ℝ), ∃ (R : ℝ → H →L[ℝ] H) (D : H →L[ℝ] H),
      C187.HasQuadraticExpansion R (R 0) D ∧
      ∀ g : ℝ, |g| ≤ G →
        IsCompactOperator (R g) ∧ IsSelfAdjoint (R g) ∧
        (∀ f : H, 0 ≤ ⟪R g f, f⟫_ℝ) ∧
        (∀ f, R g f ∈ physicalFormDomain ωx ωy w ∧
          (∀ v ∈ physicalFormDomain ωx ωy w,
            physicalForm ωx ωy g w (R g f) v +
              s * ⟪R g f, v⟫_ℝ = ⟪f, v⟫_ℝ) ∧
          (∀ u ∈ physicalFormDomain ωx ωy w,
            (∀ v ∈ physicalFormDomain ωx ωy w,
              physicalForm ωx ωy g w u v + s * ⟪u, v⟫_ℝ = ⟪f, v⟫_ℝ) → u = R g f)) := by
  obtain ⟨s, hs, R, D, hR, _, hRest⟩ :=
    exists_firstOrder_physicalKatoWeakResolvent_withCoercivity hw hKato hx hy hG
  exact ⟨s, hs, R, D, hR, hRest⟩

end C187.PassB


end
