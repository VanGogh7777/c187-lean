# Weakly interacting fermion nodal classification

This formalizes Theorem 1 of Mark Gladden's *Exact fermion nodal classification
and explicit weak-coupling intervals in a harmonic trap*, CXS61-09a Pass B,
9 November 2026. The adopted manuscript is available in
[paper/c187_cxs61-09a_pass_b.pdf](paper/c187_cxs61-09a_pass_b.pdf).

The result concerns the actual ground state of the all-pair Schrödinger
form in the separately antisymmetric labeled sector. Under the printed
frequency and global Kato hypotheses there is a two-sided interval of
simple, gapped ground states with continuous representatives. The nodal
count is (N!M!) at zero coupling and for additive interactions in the
fixed trap axes. Otherwise it is two at sufficiently small nonzero
coupling of either sign.

- `C187Challenge.lean` specifies the standalone model and theorem.
- `C187Solution.lean` proves `C187.Headline.theoremOne_additive_or_two_domains`.
- `C187Audit.lean` checks the theorem's axioms.
- `proofs/` contains the native analytic and topological argument and shared
  Hermite oscillator support from the AbPh C112 proof library.

The project uses Lean 4.36.0 and the pinned Mathlib revision in
`lake-manifest.json`. The code and included manuscript are Apache-2.0.
Mark Gladden is the author and maintainer. AI systems assisted research
and developed Lean proofs under human direction. An independent review
checked alignment with the adopted manuscript.
