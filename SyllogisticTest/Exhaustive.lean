/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import Syllogistic

/-! Checks that run through all cases inside Lean's kernel. -/

namespace SyllogisticTest.Exhaustive

open Syllogistic Syllogistic.Sentence Mood

/-! ### Immediate inferences

All inferences from one premise to a conclusion over two terms, compared with a direct search
through all models with two points. This tests the decision procedure against the definition of
truth. -/

/-- All sentences over two terms. -/
def sentences : List (Sentence Bool) :=
  [.A, .E, .I, .O].flatMap fun k => [false, true].flatMap fun s => [false, true].map fun p =>
    ⟨k, s, p⟩

/-- Truth, computed for finite sets. -/
def eval (x y : Finset (Fin 2)) : Sentence Bool → Bool
  | ⟨k, s, p⟩ =>
    let a := if s then x else y
    let b := if p then x else y
    match k with
    | .A => a ⊆ b
    | .E => a ∩ b = ∅
    | .I => a ∩ b ≠ ∅
    | .O => ¬ a ⊆ b

/-- `eval` is truth in the sense of the library. -/
example : ∀ x y : Finset (Fin 2), ∀ φ ∈ sentences,
    eval x y φ = true ↔ Holds (fun t => {i | i ∈ if t then x else y}) φ := by
  have (x y : Finset (Fin 2)) (φ : Sentence Bool) : eval x y φ = true ↔
      Holds (fun t => {i | i ∈ if t then x else y}) φ := by
    obtain ⟨_ | _, _ | _, _ | _⟩ := φ <;>
      simp [eval, Holds, Finset.subset_iff, Finset.ext_iff, imp_iff_not_or]
  exact fun x y φ _ => this x y φ

/-- No term empty: 9 pairs of non-empty sets. -/
example : ∀ φ ∈ sentences, ∀ ψ ∈ sentences, Entails Set.univ {χ | χ ∈ [φ]} ψ ↔
    ∀ x y : Finset (Fin 2), x ≠ ∅ → y ≠ ∅ → eval x y φ → eval x y ψ := by decide +kernel

/-- Terms may be empty: 16 pairs of sets. -/
example : ∀ φ ∈ sentences, ∀ ψ ∈ sentences, Entails ∅ {χ | χ ∈ [φ]} ψ ↔
    ∀ x y : Finset (Fin 2), eval x y φ → eval x y ψ := by decide +kernel

/-! ### The moods -/

/-- The lists have no repetitions. -/
example : traditional.Nodup ∧ modern.length = 15 ∧ existential.length = 9 := by decide

/-- Six valid moods in each figure. -/
example : ∀ f : Figure, (traditional.filter (·.figure = f)).length = 6 := by decide

/-- Which term has to be non-empty: the minor term for the five weakened moods, the middle term for
Darapti, Felapton and Fesapo, and the major term for Bamalip. -/
example : ∀ σ ∈ existential, ∀ r : Role, σ.ValidFor {r} ↔ r =
    if σ.concl = .I ∧ σ.figure = .fourth then .P
    else if σ.figure = .third ∨ σ.major = .E ∧ σ.figure = .fourth then .M else .S := by
  decide +kernel

/-- Two points are not enough in `valid_iff_threePoint`: from "no `P` is `M`" and "no `S` is `M`"
the sentence "some `S` is `P`" does not follow, but it is true in all models with two points and no
empty term. -/
example : ¬ (⟨.E, .E, .I, .second⟩ : Mood).Valid ∧ ∀ s m p : Finset (Fin 2),
    (s ≠ ∅ ∧ m ≠ ∅ ∧ p ≠ ∅) ∧ p ∩ m = ∅ ∧ s ∩ m = ∅ → s ∩ p ≠ ∅ :=
  ⟨by decide, by decide +kernel⟩

/-! ### Each rule is needed

For each of the six rules there is an invalid mood that breaks this rule and no other. -/

/-- The rules of `Mood.Rules` as a list of truth values. -/
def ruleList (σ : Mood) : List Bool :=
  [σ.majorPremise.Distributes .M ∨ σ.minorPremise.Distributes .M,
    σ.conclusion.Distributes .P → σ.majorPremise.Distributes .P,
    σ.conclusion.Distributes .S → σ.minorPremise.Distributes .S,
    ¬ (σ.major.Negative ∧ σ.minor.Negative),
    σ.major.Negative ∨ σ.minor.Negative → σ.concl.Negative,
    σ.concl.Negative → σ.major.Negative ∨ σ.minor.Negative]

example : ruleList ⟨.A, .A, .I, .second⟩ = [false, true, true, true, true, true] := by decide
example : ruleList ⟨.A, .E, .E, .first⟩ = [true, false, true, true, true, true] := by decide
example : ruleList ⟨.A, .A, .A, .third⟩ = [true, true, false, true, true, true] := by decide
example : ruleList ⟨.E, .E, .E, .first⟩ = [true, true, true, false, true, true] := by decide
example : ruleList ⟨.A, .E, .I, .second⟩ = [true, true, true, true, false, true] := by decide
example : ruleList ⟨.A, .A, .O, .fourth⟩ = [true, true, true, true, true, false] := by decide

end SyllogisticTest.Exhaustive
