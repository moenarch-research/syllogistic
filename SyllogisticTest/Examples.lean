/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import Syllogistic

/-! Worked examples. Statements about consequence are settled by the decision procedure, inside
Lean's kernel. -/

namespace SyllogisticTest.Examples

open Syllogistic Syllogistic.Sentence

/-- Terms for the examples. -/
inductive Word
  | man | mortal | greek | animal | horse | stone | monster | chimera | swan | white
  deriving DecidableEq

open Word

/-! ### Syllogisms with words -/

/-- Barbara: all men are mortal, all Greeks are men, so all Greeks are mortal. No term has to be
non-empty. -/
example : Entails ∅ {ψ | ψ ∈ [A man mortal, A greek man]} (A greek mortal) := by decide

/-- The conclusion in the other direction does not follow. -/
example : ¬ Entails Set.univ {ψ | ψ ∈ [A man mortal, A greek man]} (A mortal greek) := by decide

/-- The undistributed middle: all men are animals, all horses are animals, but it does not follow
that some horses are men. -/
example : ¬ Entails Set.univ {ψ | ψ ∈ [A man animal, A horse animal]} (I horse man) := by decide

instance : DecidablePred (· ∈ ({chimera} : Set Word)) :=
  fun t => inferInstanceAs (Decidable (t = chimera))

/-- "Some monsters are chimeras" follows from "all chimeras are monsters" only if there are
chimeras. (The example is from Smith's article in the Stanford Encyclopedia.) -/
example : ¬ Entails ∅ {ψ | ψ ∈ [A chimera monster]} (I monster chimera) ∧
    Entails {chimera} {ψ | ψ ∈ [A chimera monster]} (I monster chimera) := by
  constructor <;> decide

/-- Contradictory premises have every sentence as a consequence. -/
example : Entails ∅ {ψ | ψ ∈ [A swan white, O swan white]} (E man man) := by decide

/-- Premises that are consistent in modern logic and not in traditional logic: all swans are white,
and no swans are white. There are then no swans. -/
example : Satisfiable ∅ {A swan white, E swan white} ∧
    ¬ Satisfiable Set.univ {A swan white, E swan white} := by
  refine ⟨⟨Empty, fun _ => ∅, by simp, by simp [Holds]⟩, ?_⟩
  rintro ⟨D, m, hm, h⟩
  exact contraries_A_E m swan white (hm _ trivial) (by simpa using h)

/-! ### Aristotle's method of disproof

He shows that a pair of premises gives no conclusion about `S` and `P` by two examples: in one all
`S` are `P`, and in the other no `S` is `P`. For the first figure with the premises `A M P`, `E S M`
he takes animal, man, horse and animal, man, stone (*Prior Analytics* I.4). -/

/-- Things: a man, a horse and a stone. -/
def ext : Word → Set (Fin 3)
  | man => {x | x = 0}
  | horse => {x | x = 1}
  | stone => {x | x = 2}
  | animal => {x | x = 0 ∨ x = 1}
  | _ => Set.univ

example : Holds ext (A man animal) ∧ Holds ext (E horse man) ∧ Holds ext (A horse animal) := by
  simp [Holds, ext]

example : Holds ext (A man animal) ∧ Holds ext (E stone man) ∧ Holds ext (E stone animal) := by
  simp [Holds, ext]

/-- So none of the four conclusions follows from this pair of premises. -/
example : ∀ k : Form, ¬ (⟨.A, .E, k, .first⟩ : Mood).Valid := by decide

/-! ### Deductions -/

/-- Camestres in the steps of *Prior Analytics* 27a9-12: convert the negative premise, use Celarent,
convert the result. -/
example {T : Type} (m n x : T) : Direct {A n m, E x m} (E x n) := by
  have h₁ : Direct {A n m, E x m} (A n m) := .prem (.inl rfl)
  have h₂ : Direct {A n m, E x m} (E x m) := .prem (.inr rfl)
  have h₃ : Direct {A n m, E x m} (E m x) := .convE h₂
  have h₄ : Direct {A n m, E x m} (E n x) := .celarent h₃ h₁
  exact .convE h₄

/-- Baroco, indirectly, in the steps of 27a36-b1. -/
example {T : Type} (m n x : T) : Derivable {A n m, O x m} (O x n) :=
  .inr ⟨A x m, .barbara (m := n) (.prem (by simp)) (.prem (by simp [contra, Form.contra])),
    .prem (by simp [contra, Form.contra])⟩

/-- A sorites with six terms. The terms are numbers, so there are infinitely many. -/
example : Entails Set.univ {ψ | ψ ∈ [A 0 1, A 1 2, A 2 3, A 3 4, E 4 5]} (E 5 (0 : ℕ)) := by decide

/-- By completeness the consequence has a deduction. -/
example : Derivable {ψ | ψ ∈ [A 0 1, A 1 2, A 2 3, A 3 4, E 4 5]} (E 5 (0 : ℕ)) :=
  (derivable_iff_entails (by simp [Sentence.Distinct]) (by simp [Sentence.Distinct])).mpr
    (by decide)

/-- If one link is taken out, the conclusion does not follow. -/
example : ¬ Entails Set.univ {ψ | ψ ∈ [A 0 1, A 1 2, A 3 4, E 4 5]} (E 5 (0 : ℕ)) := by decide

/-- Infinitely many premises: "every `n` is `n + 1`" for all `n`. Completeness applies here too. -/
example : Derivable (Set.range fun n : ℕ => A n (n + 1)) (I 100 0) := by
  refine (derivable_iff_entails ?_ (by simp [Sentence.Distinct])).mpr fun D m hm h => ?_
  · rintro _ ⟨n, rfl⟩
    simp [Sentence.Distinct]
  · have key : ∀ n, m 0 ⊆ m n := by
      intro n
      induction n with
      | zero => exact subset_rfl
      | succ n ih => exact ih.trans (h _ ⟨n, rfl⟩)
    obtain ⟨x, hx⟩ := hm 0 trivial
    exact ⟨x, key 100 hx, hx⟩

/-! ### Rejection -/

/-- An illicit major term in the first figure, "all `M` are `P`, no `S` is `M`, so no `S` is `P`",
is rejected. -/
example : Rejected (⟨.A, .E, .E, .first⟩ : Mood).premises (E .S .P) :=
  (Mood.rejected_iff_not_valid ⟨.A, .E, .E, .first⟩).mpr (by decide)

end SyllogisticTest.Examples
