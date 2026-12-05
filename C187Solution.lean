/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Authors: Mark Gladden
-/

module

public import C187HeadlineModel
import C187TheoremOne

/-!
# Additive-or-two-domains classification for weakly interacting fermions
-/

public section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace ENNReal

namespace C187.Headline

/-- Theorem 1 for the literal all-pair physical form in both coupling signs. -/
theorem theoremOne_additive_or_two_domains {N M : ℕ} {ωx ωy : ℝ}
    (hN : 2 ≤ N) (hM : 2 ≤ M) (hx : 0 < ωx)
    (hy : ((max N M - 1 : ℕ) : ℝ) * ωx < ωy)
    {w : KatoPlane → ℝ} (hw : AEMeasurable w volume) (heven : ∀ᵐ z ∂volume, w (-z) = w z)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    ∃ rep : ℝ → Configuration N M → ℝ,
      rep 0 = zeroCouplingWavefunction ωx ωy ∧
      Nat.card (NodalDomains (rep 0)) = N.factorial * M.factorial ∧
      ∃ gStar : ℝ, 0 < gStar ∧ ∀ g : ℝ, |g| < gStar →
        (∃ (E : ℝ) (ψ : ConfigurationL2 N M), Continuous (rep g) ∧
          rep g =ᵐ[volume] (⇑ψ) ∧ IsGappedPhysicalGroundState ωx ωy g w E ψ) ∧
        (g ≠ 0 →
          (TrapAxisAdditive w → Nat.card (NodalDomains (rep g)) = N.factorial * M.factorial) ∧
          (¬ TrapAxisAdditive w → Nat.card (NodalDomains (rep g)) = 2)) :=
  C187.PassB.theoremOne_additive_or_two_domains hN hM hx hy hw heven hKato

end C187.Headline

end
