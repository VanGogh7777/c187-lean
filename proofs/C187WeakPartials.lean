/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Distributional coordinate derivatives on Euclidean configuration space. -/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace C187

variable {ι : Type*} [Fintype ι]

/-- The coordinate derivatives represented by the functions (D_i), tested
against smooth compactly supported functions with Lebesgue measure. -/
def HasWeakPartials (ψ : EuclideanSpace ℝ ι → ℝ)
    (D : ι → EuclideanSpace ℝ ι → ℝ) : Prop :=
  ∀ i (φ : EuclideanSpace ℝ ι → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, ψ x * (fderiv ℝ φ x) (EuclideanSpace.basisFun ι ℝ i)) = -(∫ x, D i x * φ x)

end C187

end
