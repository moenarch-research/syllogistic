/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import Syllogistic
import Mathlib.Tactic.FinCases

/-! Sanity checks: positive and negative instances of the definitions, and models that meet the
hypotheses of the main theorems. -/

namespace SyllogisticTest.Sanity

open Syllogistic Syllogistic.Sentence

/-! ### Truth -/

/-- Two overlapping sets, `{0, 1}` and `{1, 2}`: only the particular sentences are true. -/
def cross : Bool → Set (Fin 3)
  | false => {x | x = 0 ∨ x = 1}
  | true => {x | x = 1 ∨ x = 2}

example : ¬ Holds cross (A false true) ∧ ¬ Holds cross (E false true) ∧
    Holds cross (I false true) ∧ Holds cross (O false true) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Holds, cross]

/-- `A` and `O` do not convert simply: `{0} ⊂ {0, 1}`. -/
example : ∃ m : Bool → Set Bool, (∀ t, (m t).Nonempty) ∧
    Holds m (A true false) ∧ ¬ Holds m (A false true) ∧
    Holds m (O false true) ∧ ¬ Holds m (O true false) := by
  refine ⟨fun t => if t then {true} else Set.univ, fun t => ⟨true, ?_⟩, ?_⟩
  · cases t <;> simp
  · simp [Holds]

/-- With an empty subject the two readings of `A` and `O` differ. -/
example : Holds (fun _ : Bool => (∅ : Set ℕ)) (A true false) ∧
    ¬ HoldsImport (fun _ : Bool => (∅ : Set ℕ)) (A true false) ∧
    ¬ Holds (fun _ : Bool => (∅ : Set ℕ)) (O true false) ∧
    HoldsImport (fun _ : Bool => (∅ : Set ℕ)) (O true false) := by
  simp [Holds, HoldsImport]

/-- The distinctness of the terms matters in `entailsImport_iff_entails`: "every `a` is `a`" is not
valid in the reading with import. -/
example : Entails Set.univ ∅ (A () ()) ∧ ¬ EntailsImport ∅ (A () ()) :=
  ⟨fun _ _ _ _ _ hx => hx, fun h => by
    simpa [HoldsImport] using h (fun _ => (∅ : Set ℕ)) (by simp)⟩

/-! ### Clashes and the canonical model -/

/-- A consistent set of premises with all four forms: its canonical model makes them true. -/
example : ¬ Clash Set.univ {ψ | ψ ∈ [A 0 1, E 1 2, I 3 0, O 3 (0 : ℕ)]} := by
  have := hasClash_iff (fun _ => true) [A 0 1, E 1 2, I 3 0, O 3 (0 : ℕ)]
  rw [show {t : ℕ | (fun _ => true) t = true} = Set.univ by simp] at this
  rw [← this]
  decide

/-- The three kinds of clash. -/
example : Clash ∅ ({A 0 1, A 1 2, O 0 2} : Set (Sentence ℕ)) :=
  .chain (a := 0) (b := 2) (.tail (b := 1) (.single (by simp)) (by simp)) (by simp)

example : Clash Set.univ ({A 0 1, E 0 1} : Set (Sentence ℕ)) :=
  .nonempty (c := 0) (a := 0) (b := 1) (.inl trivial) .refl (.single (by simp)) (by simp)

example : Clash ∅ ({I 0 1, A 0 2, A 1 3, E 2 3} : Set (Sentence ℕ)) :=
  .some (c := 0) (d := 1) (a := 2) (b := 3) (by simp) (.inl (.single (by simp)))
    (.inr (.single (by simp))) (by simp)

/-- The second kind needs a term that is not empty: `A 0 1` and `E 0 1` alone are satisfiable if `0`
may be empty. -/
example : ¬ Clash ∅ ({A 0 1, E 0 1} : Set (Sentence ℕ)) := by
  rw [← satisfiable_iff_not_clash]
  exact ⟨Empty, fun _ => ∅, by simp, by simp [Holds]⟩

/-! ### The calculus -/

/-- Not everything is derivable. -/
example : ¬ Derivable ({A 0 1, A 2 1} : Set (Sentence ℕ)) (I 0 2) := by
  intro h
  obtain ⟨x, hx, hx'⟩ := h.sound (fun t => if t = 1 then Set.univ else {ULift.up t})
    (fun t _ => by split_ifs <;> simp) (by simp [Holds])
  simp only [show (0 : ℕ) ≠ 1 by decide, show (2 : ℕ) ≠ 1 by decide, ite_false,
    Set.mem_singleton_iff] at hx hx'
  simp [hx] at hx'

/-- The assumption of `derivable_iff_entails` is met by the premises of every mood. -/
example (σ : Mood) : (∀ ψ ∈ σ.premises, ψ.Distinct) ∧ σ.conclusion.Distinct :=
  ⟨σ.distinct_premises, σ.distinct_conclusion⟩

/-- The two limits of direct deduction are not vacuous: with the needed `E` premise there is a
direct deduction of an `O` sentence. -/
example : Direct ({E 0 1, I 2 0} : Set (Sentence ℕ)) (O 2 1) :=
  .ferio (m := 0) (.prem (by simp)) (.prem (by simp))

/-! ### Terms -/

/-- `Distributes` for the four forms. -/
example : ∀ t : Bool,
    ((A false true).Distributes t ↔ t = false) ∧ (E false true).Distributes t ∧
    ¬ (I false true).Distributes t ∧ ((O false true).Distributes t ↔ t = true) := by decide

/-- A term that is not distributed cannot be made smaller: "some are" becomes false. -/
example : Holds cross (I false true) ∧ (∅ : Set (Fin 3)) ⊆ cross true ∧
    ¬ Holds (fun t => if t then ∅ else cross t) (I false true) := by
  simp [Holds, cross]

/-! ### Rejection -/

/-- The third term of the axioms has to be different from the others: with `s = p` the conclusion
`I s s` would follow. -/
example : Entails Set.univ {A 1 0, A 1 0} (I 1 (1 : ℕ)) := fun _ _ hm _ =>
  let ⟨x, hx⟩ := hm 1 trivial
  ⟨x, hx, hx⟩

end SyllogisticTest.Sanity
