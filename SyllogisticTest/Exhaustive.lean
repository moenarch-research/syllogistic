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

/-! ### Chains -/

/-- The `A` sentences over three terms whose pairs belong to a relation given by nine truth
values. -/
def arrows (r : Fin 9 → Bool) : List (Sentence (Fin 3)) :=
  (List.finRange 9).filterMap fun i =>
    if r i then some (A ⟨i / 3, by omega⟩ ⟨i % 3, by omega⟩) else none

/-- Whether there is a way from `a` to `b` with no more than two steps. With three terms more are
not needed. -/
def twoSteps (r : Fin 9 → Bool) (a b : Fin 3) : Bool :=
  let step (x y : Fin 3) : Bool := x = y || r ⟨3 * x + y, by omega⟩
  (List.finRange 3).any fun c => step a c && step c b

/-- The search for chains agrees with this for all 512 relations. -/
example : ∀ r ∈ (List.range 512).map (fun k (i : Fin 9) => k.testBit i), ∀ a b,
    hasChain (arrows r) a b = twoSteps r a b := by decide +kernel

/-! ### The moods -/

/-- The three terms of the first model: `S` and `P` are disjoint, and both lie in `M`. The list has
all true sentences about two different terms. -/
example : ∀ k : Form, ∀ s p : Role, s ≠ p → (Holds overlap ⟨k, s, p⟩ ↔ (⟨k, s, p⟩ : Sentence Role) ∈
    [E .S .P, E .P .S, O .S .P, O .P .S, A .S .M, A .P .M, I .S .M, I .M .S, I .P .M, I .M .P,
      O .M .S, O .M .P]) := by decide +kernel

/-- In the second model all three terms are disjoint. -/
example : ∀ k : Form, ∀ s p : Role, s ≠ p → (Holds apart ⟨k, s, p⟩ ↔ k = .E ∨ k = .O) := by
  decide +kernel

/-- `assign a b c` puts `a`, `b` and `c` in the places of the minor, the middle and the major
term. -/
example : [Role.S, .M, .P].map (assign .P .S .M) = [.P, .S, .M] := by decide

/-- A mood holds in a model unless its premises are true there and its conclusion is false. The
undistributed middle fails in the first model, and two negative premises fail in the second. In the
other one the premises are false. -/
example : ¬ (⟨.A, .A, .I, .second⟩ : Mood).HoldsIn overlap ∧
    (⟨.A, .A, .I, .second⟩ : Mood).HoldsIn apart ∧
    ¬ (⟨.E, .E, .I, .second⟩ : Mood).HoldsIn apart ∧
    (⟨.E, .E, .I, .second⟩ : Mood).HoldsIn overlap := by decide

/-- With all assignments of the terms the two models refute exactly the invalid moods. -/
example : (∀ σ : Mood, σ.Valid ↔ ∀ a b c : Role,
    σ.HoldsIn (overlap ∘ assign a b c) ∧ σ.HoldsIn (apart ∘ assign a b c)) := by decide +kernel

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
