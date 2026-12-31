# syllogistic

[![CI](https://github.com/moenarch-research/syllogistic/actions/workflows/ci.yml/badge.svg)](https://github.com/moenarch-research/syllogistic/actions/workflows/ci.yml)

Aristotle’s assertoric syllogistic, in Lean 4 on top of Mathlib: the four categorical forms, their models, a calculus with a completeness theorem, and the 256 moods.

**[Tour with examples](https://moenarch-research.github.io/syllogistic/)** · [all definitions and theorems](https://moenarch-research.github.io/syllogistic/reference/)

## Contents

| Module | What it covers |
| --- | --- |
| [`Syllogistic.Basic`](Syllogistic/Basic.lean) | the forms A, E, I and O; models; consequence, relative to a set of terms that are assumed not to be empty; the square of opposition with and without this assumption; Venn models |
| [`Syllogistic.Consistency`](Syllogistic/Consistency.lean) | when categorical sentences can be true together; compactness; a decision procedure for finite lists of premises |
| [`Syllogistic.Calculus`](Syllogistic/Calculus.lean) | direct and indirect deductions, and the smaller system of Corcoran and Smiley; soundness and completeness for arbitrary sets of premises; the reduction to Barbara and Celarent; what direct deductions cannot do |
| [`Syllogistic.Mood`](Syllogistic/Mood.lean) | the 256 moods; the 24 and the 15 valid ones; the rules of distribution, quality and quantity; small models |
| [`Syllogistic.Reduction`](Syllogistic/Reduction.lean) | deductions for the valid moods; the four that have no direct deduction from the perfect moods by conversion; Łukasiewicz’s rejection of the 232 invalid moods |

For example:

```lean
theorem derivable_iff_entails (hΓ : ∀ ψ ∈ Γ, ψ.Distinct) (hφ : φ.Distinct) :
    Derivable Γ φ ↔ Entails Set.univ Γ φ

theorem Mood.card_valid : Fintype.card {σ : Mood // σ.Valid} = 24

theorem Mood.valid_iff_rules (σ : Mood) : σ.Valid ↔ σ.Rules
```

Consequence from a finite list of premises is decidable, for any number of terms, so `by decide` settles it:

```lean
example : ¬ Entails Set.univ {ψ | ψ ∈ [A 0 1, A 2 1]} (I 0 (2 : ℕ)) := by decide
```

## Use

Add this to `lakefile.toml`:

```toml
[[require]]
name = "Syllogistic"
git = "https://github.com/moenarch-research/syllogistic"
rev = "v0.1.0"
```

Then `import Syllogistic`, or a single module. Version 0.1.0 is built with Lean 4.37.1 and Mathlib v4.37.1. Names may still change before 1.0.

## Scope

`Entails N Γ φ` assumes that the terms in the set `N` are not empty. With all terms in `N` this is traditional consequence, and with none it is the modern one. The consistency criterion and the decision procedure work for every `N`. The calculus is for the traditional case only; there is no calculus for modern consequence here.

The systems have no law of identity “every `a` is `a`”, which Aristotle does not state. The completeness theorem `derivable_iff_entails` is therefore for sentences with two different terms. A second one, `derivable_identities_iff_entails`, covers all sentences and adds the identities as premises.

Premises form sets. In Smiley’s own notion of deduction every premise is used. This part of his paper is not covered.

Łukasiewicz states his rules of rejection for formulas of propositional logic whose atoms are categorical sentences. Here they are stated for inferences from premises to a conclusion, and the theorem is about the moods. Słupecki’s rule, which is needed for longer formulas, is not covered.

Modal syllogistic, singular terms and negated terms are not covered.

## Checks

CI builds the library with warnings as errors, runs the Batteries linters, and replays the proofs with `leanchecker`. A test makes sure that every declaration uses at most Lean’s standard axioms `propext`, `Classical.choice` and `Quot.sound`, so there is no `sorry`.

A second workflow runs `lake check --paranoid`. It replays the library, with everything it uses from Lean and Mathlib, through Lean’s kernel and the independent checkers lean4lean, nanoda, con-leche and con-ron.

To run the checks yourself:

```sh
lake exe cache get
lake build --wfail
lake test
lake lint
lake check --paranoid # slow, needs bubblewrap
```

The theorems about all moods are proved with `decide +kernel`: Lean’s kernel evaluates the decision procedure.

## Related work

* [syllogistic_lean](https://github.com/damianspendel/syllogistic_lean) (Lean 4, without Mathlib) has the 24 and 15 valid moods, decided over 256 Venn models, and Aristotle’s calculus with nested indirect proofs. Soundness and completeness for the 256 syllogisms are exercises with solutions, and a web page shows each mood with its diagram. Here completeness is for arbitrary sets of premises, also infinite ones, and the decision procedure is for any finite list of premises. The rules of distribution, the limits of direct deduction and rejection are proved here; there the rules are a suggested exercise.
* [Lean_Scripture](https://github.com/docxology/Lean_Scripture) counts the 24 and 15 valid forms over finite models, with the traditional names (`lean/Scripture/Core/Logic/Syllogistic.lean`). It has no calculus for them.
* The term logic files in [formal-papers](https://github.com/google-deepmind/formal-papers) of Google DeepMind (`PaperLib/Logic/ProofTheory/TermLogic`) treat algebraic versions of term logic, with a term complement.

## Origin

Written for moenarch-research.

## References

* Aristotle, *Prior Analytics*, book I
* J. Corcoran, *Completeness of an ancient logic*, Journal of Symbolic Logic 37 (1972)
* J. Łukasiewicz, *Aristotle’s Syllogistic from the Standpoint of Modern Formal Logic* (1951)
* T. Parsons and G. Ciola, *The Traditional Square of Opposition*, Stanford Encyclopedia of Philosophy
* P. Simons, *Jan Łukasiewicz*, Stanford Encyclopedia of Philosophy
* T. J. Smiley, *What is a syllogism?*, Journal of Philosophical Logic 2 (1973)
* R. Smith, *Aristotle’s Logic*, Stanford Encyclopedia of Philosophy

## Licence

[Apache 2.0](LICENSE)
