/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import Syllogistic

/-!
# Do some poodles bite?

Here are two arguments about dogs.

* Every poodle is a dog. Some dogs bite. So some poodles bite.
* Every poodle is a dog. Some poodles bite. So some dogs bite.

They look alike, and all their sentences may well be true. But in the first argument the
conclusion does not follow from the premises, and in the second it does. How can one tell?

An argument with two premises and three terms (here: poodle, dog, biter) is a **syllogism**.
Aristotle asked which of them are valid, and how the valid ones can be proved from a few that need
no proof. This page goes through both questions with the dogs.
-/

namespace SyllogisticTest.Tour

open Syllogistic Sentence

/-!
# Four kinds of sentence

All the sentences have a subject term and a predicate term, and there are four kinds. Since the
Middle Ages they are named by the vowels A, E, I and O.

| sentence | meaning |
| --- | --- |
| `A s p` | every `s` is a `p` |
| `E s p` | no `s` is a `p` |
| `I s p` | some `s` is a `p` |
| `O s p` | some `s` is not a `p` |

A **model** gives each term a set of things. The sentence `A s p` is true in it if the set of `s` is
contained in the set of `p`, and `I s p` is true if the two sets have a thing in common.
-/

/-- The terms of the example. -/
inductive Term
  | poodle | dog | biter
  deriving DecidableEq

open Term

/-!
![Poodles inside dogs, biters overlap only the dogs](docs/dogs.svg)

In this picture every poodle is a dog, and some dogs bite, namely Rex. But no poodle bites. So the
premises of the first argument are true and its conclusion is false. One such model is enough to
refute an argument. If there is none, the conclusion **follows** from the premises.
-/

/-- The picture as a model with two animals: 0 is Bella and 1 is Rex. -/
def picture : Term → Set (Fin 2)
  | poodle => {0}
  | dog => Set.univ
  | biter => {1}

example : Holds picture (A poodle dog) ∧ Holds picture (I dog biter) ∧
    ¬ Holds picture (I poodle biter) := by
  simp [Holds, picture]

/-!
`Entails N Γ φ` says that `φ` follows from the set `Γ` of premises: `φ` is true in every model in
which they are true and no term in the set `N` is empty. For now, no term at all may be empty.
For a finite list of premises this can be decided, however many terms and premises there are, and
Lean finds the answer to both arguments by itself.
-/

example : ¬ Entails Set.univ {ψ | ψ ∈ [A poodle dog, I dog biter]} (I poodle biter) :=
  by decide

example : Entails Set.univ {ψ | ψ ∈ [A poodle dog, I poodle biter]} (I dog biter) :=
  by decide

/-!
# When there are no poodles

Every poodle is a dog. Every poodle bites. So some dogs bite. Is that right?

It is, if there are any poodles: such a poodle is a dog that bites. But if there are none, the
premises are true, because nothing speaks against them, and perhaps no dog bites. In the
traditional reading of Aristotle’s logic no term is empty. Modern logic allows empty terms, and
then this argument is not valid.
The set `N` says which terms are taken to be non-empty.
-/

instance : DecidablePred (· ∈ ({poodle} : Set Term)) :=
  fun t => inferInstanceAs (Decidable (t = poodle))

/-- With the assumption that there are poodles. -/
example : Entails {poodle} {ψ | ψ ∈ [A poodle dog, A poodle biter]} (I dog biter) :=
  by decide

/-- Without any assumption. -/
example : ¬ Entails ∅ {ψ | ψ ∈ [A poodle dog, A poodle biter]} (I dog biter) := by
  decide

/-!
# Of 256 patterns 24 are valid

Which words stand in an argument does not matter, only its pattern. The term that occurs in both
premises is called the **middle term**; in the first argument it is “dog”. It can be subject or
predicate in each premise, which gives four **figures**. There are four kinds of sentence for each
of the premises and for the conclusion. That makes 4 × 4 × 4 × 4 = 256 patterns, called **moods**.

| | first premise | second premise | conclusion |
| --- | --- | --- | --- |
| figure 1 | M, P | S, M | S, P |
| figure 2 | P, M | S, M | S, P |
| figure 3 | M, P | M, S | S, P |
| figure 4 | P, M | M, S | S, P |

The valid moods have had names since the Middle Ages. The vowels give the kinds of the three
sentences, so Barbara is A, A, A in the first figure, and Disamis is I, A, I in the third. The
second argument about dogs is Disamis: some poodles bite, every poodle is a dog, so some dogs bite.
-/

/-- The first argument has the kinds I, A, I in the first figure. -/
def firstArgument : Mood := ⟨.I, .A, .I, .first⟩

/-- Disamis. -/
def secondArgument : Mood := ⟨.I, .A, .I, .third⟩

example : ¬ firstArgument.Valid ∧ secondArgument.Valid := by decide

/-- 24 moods are valid if no term is empty, and 15 if terms may be empty. -/
example : Fintype.card {σ : Mood // σ.Valid} = 24 ∧
    Fintype.card {σ : Mood // σ.ModernValid} = 15 :=
  ⟨Mood.card_valid, Mood.card_modernValid⟩

/-!
# What is wrong with the first argument

Its premise “some dogs bite” is about some dogs, and “every poodle is a dog” does not speak about
all dogs either. So the two premises may be about different dogs. The tradition says: the middle
term is not **distributed**. A sentence distributes its subject if it is of the kind A or E, and
its predicate if it is of the kind E or O.
-/

example : ¬ firstArgument.majorPremise.Distributes .M ∧
    ¬ firstArgument.minorPremise.Distributes .M := by decide

/-!
There are six such rules. The middle term is distributed at least once. A term that is distributed
in the conclusion is distributed in its premise; this is one rule for the subject and one for the
predicate. The premises are not both negative (E or O). If one premise is negative, so is the
conclusion. If the conclusion is negative, so is one of the premises.

The library proves that these rules are exact: they exclude all invalid moods, and no valid one.
-/

example (σ : Mood) : σ.Valid ↔ σ.Rules := Mood.valid_iff_rules σ

/-!
# A proof in three steps

A valid argument can also be proved step by step. Aristotle starts from four moods of the first
figure, which he calls perfect. Two of them are

* Barbara: every `m` is a `p`, every `s` is an `m`, so every `s` is a `p`;
* Darii: every `m` is a `p`, some `s` is an `m`, so some `s` is a `p`.

The others are Celarent and Ferio, with “no `m` is a `p`” as the first premise. Then there are
rules of **conversion**, which exchange subject and predicate: from “some poodles bite” to “some
biters are poodles”, from “no `s` is a `p`” to “no `p` is an `s`”, and from “every `s` is a `p`” to
“some `p` is an `s`”.

`Direct Γ φ` says that these rules lead from the premises `Γ` to `φ`. Here is the second argument:
some biters are poodles, so some biters are dogs, so some dogs bite.
-/

/-- Convert, use Darii, convert the result. -/
example : Direct {A poodle dog, I poodle biter} (I dog biter) :=
  have h₁ : Direct {A poodle dog, I poodle biter} (A poodle dog) := .prem (.inl rfl)
  have h₂ : Direct {A poodle dog, I poodle biter} (I poodle biter) := .prem (.inr rfl)
  .convI (.darii h₁ (.convI h₂))

/-!
# Four moods need a detour

Every poodle is a dog. Some animals that bite are not dogs. So some animals that bite are not
poodles. This is valid, and its name is Baroco. But the rules above do not lead to the conclusion.
Aristotle gives an indirect proof: suppose that every biter is a poodle. Every poodle is a dog, so
by Barbara every biter is a dog. But some are not.
-/

/-- The premises, with the opposite of the conclusion, lead to `A biter dog`. This contradicts the
premise `O biter dog`. -/
example : Derivable {A poodle dog, O biter dog} (O biter poodle) :=
  .inr ⟨A biter dog, .barbara (m := poodle) (.prem (by simp))
      (.prem (by simp [contra, Form.contra])),
    .prem (by simp [contra, Form.contra])⟩

/-- A mood has a direct proof by these rules if and only if it is valid and not in the list
`Mood.indirect`: Baroco, Bocardo, Camestros and Camenos. -/
example (σ : Mood) : Direct σ.premises σ.conclusion ↔ σ.Valid ∧ σ ∉ Mood.indirect :=
  Mood.direct_iff σ

/-!
`Derivable Γ φ` allows direct proofs, and indirect ones in which the opposite of the conclusion is
assumed once, at the beginning. Is that enough for everything that follows? Yes: the system is
**complete**. This holds for any number of premises, even infinitely many, if in each sentence the
two terms are different and no term is empty.
-/

example {T : Type} {Γ : Set (Sentence T)} {φ : Sentence T}
    (hΓ : ∀ ψ ∈ Γ, ψ.Distinct) (hφ : φ.Distinct) :
    Derivable Γ φ ↔ Entails Set.univ Γ φ :=
  derivable_iff_entails hΓ hφ

/-!
The condition on the terms is needed. “Every dog is a dog” is always true, but Aristotle has no rule
for it, and it cannot be derived from nothing (`not_derivable_identity`). If such sentences are
added as premises, the condition can be dropped (`derivable_identities_iff_entails`).

What about the 232 invalid moods? They can be refuted by models, as above. Łukasiewicz found
another way: a second set of rules, which derives that something does not follow. In
`Mood.rejected_iff_not_valid` it is proved that these rules reject the 232 invalid moods and no
others.
-/

end SyllogisticTest.Tour
