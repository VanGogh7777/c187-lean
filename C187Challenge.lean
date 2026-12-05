/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Additive-or-two-domains classification for weakly interacting fermions
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace ENNReal

namespace C187.Headline

/-- Nodal domains are components of the nonzero set in the full labeled space. -/
abbrev NodalDomains {X : Type*} [TopologicalSpace X] (ψ : X → ℝ) :=
  ConnectedComponents {x : X // ψ x ≠ 0}

abbrev KatoPlane := ℝ × ℝ

abbrev KatoConfiguration (L : ℕ) := Fin L → KatoPlane

noncomputable def relativeHeat (s : ℝ) (z : KatoPlane) : ℝ≥0∞ :=
  ENNReal.ofReal ((4 * Real.pi * s)⁻¹ *
    Real.exp (-(z.1 ^ 2 + z.2 ^ 2) / (4 * s)))

noncomputable def pairHeatAverage (w : KatoPlane → ℝ) (s : ℝ) (a : KatoPlane) : ℝ≥0∞ :=
  ∫⁻ z, relativeHeat s (a - z) * ENNReal.ofReal |w z|

def labeledPairs (L : ℕ) : Finset (Fin L × Fin L) :=
  Finset.univ.filter (fun p => p.1 < p.2)

noncomputable def pairPotential {L : ℕ} (w : KatoPlane → ℝ) (x : KatoConfiguration L) : ℝ :=
  ∑ p ∈ labeledPairs L, w (x p.1 - x p.2)

noncomputable def planarKato (w : KatoPlane → ℝ) (T : ℝ) : ℝ≥0∞ :=
  ⨆ a : KatoPlane, ∫⁻ s in Ioc 0 T, pairHeatAverage w s a

abbrev Configuration (N M : ℕ) := EuclideanSpace ℝ (Fin (N + M) × Fin 2)

abbrev SpeciesPermutations (N M : ℕ) := Equiv.Perm (Fin N) × Equiv.Perm (Fin M)

def particleRelabel (p : SpeciesPermutations N M) : Equiv.Perm (Fin (N + M)) :=
  finSumFinEquiv.permCongr (Equiv.Perm.sumCongrHom (Fin N) (Fin M) p)

noncomputable def relabel (p : SpeciesPermutations N M) :
    Configuration N M ≃ₗᵢ[ℝ] Configuration N M :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ ((particleRelabel p).prodCongr (Equiv.refl (Fin 2)))

def permutationSign (p : SpeciesPermutations N M) : ℝ :=
  ((Equiv.Perm.sign p.1 * Equiv.Perm.sign p.2 : ℤˣ) : ℤ)

noncomputable abbrev ConfigurationL2 (N M : ℕ) := Lp ℝ 2 (volume : Measure (Configuration N M))

section WeakDerivatives

variable {ι : Type*} [Fintype ι]

def HasWeakPartials (ψ : EuclideanSpace ℝ ι → ℝ)
    (D : ι → EuclideanSpace ℝ ι → ℝ) : Prop :=
  ∀ i (φ : EuclideanSpace ℝ ι → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
    (∫ x, ψ x * (fderiv ℝ φ x) (EuclideanSpace.basisFun ι ℝ i)) = -(∫ x, D i x * φ x)

def HasL2WeakPartials (u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ ι))) : Prop :=
  ∃ D : ι → EuclideanSpace ℝ ι → ℝ, HasWeakPartials (u : EuclideanSpace ℝ ι → ℝ) D ∧ ∀ i, MemLp (D i) 2 volume

noncomputable def formPartials (u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ ι))) :
    ι → EuclideanSpace ℝ ι → ℝ := by
  classical
  exact if h : HasL2WeakPartials u then h.choose else 0

def WeightFinite (W f : EuclideanSpace ℝ ι → ℝ) : Prop := Integrable (fun x ↦ |W x| * f x ^ 2)

noncomputable def weightedSchrodingerForm (U V : EuclideanSpace ℝ ι → ℝ) (g : ℝ)
    (u v : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ ι))) : ℝ :=
  (1 / 2) * (∑ i, ∫ x, formPartials u i x * formPartials v i x) +
    (∫ x, U x * u x * v x) + g * (∫ x, V x * u x * v x)

end WeakDerivatives

variable {N M : ℕ}

def antisymmetricFormDomain (U V : Configuration N M → ℝ) : Set (ConfigurationL2 N M) :=
  {u | HasL2WeakPartials u ∧ WeightFinite U u ∧ WeightFinite V u ∧
    ∀ p : SpeciesPermutations N M, (fun x ↦ u (relabel p x)) =ᵐ[volume]
      (fun x ↦ permutationSign p * u x)}

def labeledPositions (x : Configuration N M) : KatoConfiguration (N + M) :=
  fun a ↦ (x (a, 0), x (a, 1))

noncomputable def oscillatorWeight (ωx ωy : ℝ) (x : Configuration N M) : ℝ :=
  ∑ a : Fin (N + M), (ωx ^ 2 * (x (a, 0)) ^ 2 + ωy ^ 2 * (x (a, 1)) ^ 2) / 2

noncomputable def configurationPairWeight (w : KatoPlane → ℝ) (x : Configuration N M) : ℝ :=
  pairPotential w (labeledPositions x)

noncomputable def physicalFormDomain (ωx ωy : ℝ) (w : KatoPlane → ℝ) : Set (ConfigurationL2 N M) :=
  antisymmetricFormDomain (oscillatorWeight ωx ωy) (configurationPairWeight w)

noncomputable def physicalForm (ωx ωy g : ℝ) (w : KatoPlane → ℝ)
    (u v : ConfigurationL2 N M) : ℝ :=
  weightedSchrodingerForm (oscillatorWeight ωx ωy) (configurationPairWeight w) g u v

def trapAxis (a : Fin 2) (x : Configuration N M) (i : Fin (N + M)) : ℝ :=
  x (i, a)

def longitudinalFirst (x : Configuration N M) (i : Fin N) : ℝ :=
  trapAxis 0 x (Fin.castAdd M i)

def longitudinalSecond (x : Configuration N M) (i : Fin M) : ℝ :=
  trapAxis 0 x (Fin.natAdd N i)

noncomputable def oscillatorSlaterConstant (ω : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt ((ω / Real.pi) ^ ((n : ℝ) / 2) *
    (2 * ω) ^ ((n : ℝ) * ((n : ℝ) - 1) / 2) /
    ((n.factorial : ℝ) * ∏ j : Fin n, (j.val.factorial : ℝ)))

noncomputable def transverseOscillatorOrbital (ω y : ℝ) : ℝ :=
  (ω / Real.pi) ^ (1 / 4 : ℝ) * Real.exp (-ω * y ^ 2 / 2)

noncomputable def oscillatorSlater {n : ℕ} (ωx ωy : ℝ) (x y : Fin n → ℝ) : ℝ :=
  oscillatorSlaterConstant ωx n * Real.exp (-ωx * (∑ i, (x i) ^ 2) / 2) *
    (Matrix.vandermonde x).det * ∏ i, transverseOscillatorOrbital ωy (y i)

noncomputable def zeroCouplingWavefunction (ωx ωy : ℝ) (x : Configuration N M) : ℝ :=
  oscillatorSlater ωx ωy (longitudinalFirst x) (fun i ↦ trapAxis 1 x (Fin.castAdd M i)) *
  oscillatorSlater ωx ωy (longitudinalSecond x) (fun i ↦ trapAxis 1 x (Fin.natAdd N i))

def IsGappedPhysicalGroundState {N M : ℕ} (ωx ωy g : ℝ) (w : KatoPlane → ℝ)
    (E : ℝ) (ψ : ConfigurationL2 N M) : Prop :=
  ψ ∈ physicalFormDomain ωx ωy w ∧ ‖ψ‖ = 1 ∧
  (∀ v : ConfigurationL2 N M, v ∈ physicalFormDomain ωx ωy w →
    physicalForm ωx ωy g w ψ v = E * ⟪ψ, v⟫_ℝ) ∧
  (∀ v : ConfigurationL2 N M, v ∈ physicalFormDomain ωx ωy w →
    E * ‖v‖ ^ 2 ≤ physicalForm ωx ωy g w v v) ∧
  (∀ v : ConfigurationL2 N M, v ∈ physicalFormDomain ωx ωy w →
    (physicalForm ωx ωy g w v v = E * ‖v‖ ^ 2 ↔ ∃ c : ℝ, v = c • ψ)) ∧
  ∃ Δ : ℝ, 0 < Δ ∧ ∀ v : ConfigurationL2 N M, v ∈ physicalFormDomain ωx ωy w →
    ⟪ψ, v⟫_ℝ = 0 → (E + Δ) * ‖v‖ ^ 2 ≤ physicalForm ωx ωy g w v v

def TrapAxisAdditive (w : KatoPlane → ℝ) : Prop :=
  ∃ F H : ℝ → ℝ, ∀ᵐ z ∂volume, w z = F z.1 + H z.2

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
          (¬ TrapAxisAdditive w → Nat.card (NodalDomains (rep g)) = 2)) := by
  sorry

end C187.Headline

end
