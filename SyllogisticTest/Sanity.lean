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

/-- Renaming the terms, also so that two terms become one. -/
example : (O 1 2 : Sentence ℕ).map (· * 10) = O 10 20 ∧ (A 1 2 : Sentence ℕ).map (fun _ => ()) =
    A () () := ⟨rfl, rfl⟩

/-- The regions of the diagram of `cross`: the three points lie in the first set only, in both, and
in the second only. No point lies outside of both. -/
example : regions cross = {{false}, {false, true}, {true}} := by
  have h (x : Fin 3) : {t | x ∈ cross t} = if x = 0 then {false} else if x = 1 then
      {false, true} else ({true} : Set Bool) := by
    fin_cases x <;> ext t <;> cases t <;> simp [cross]
  ext r
  simp only [regions, h, Set.mem_range, Fin.exists_fin_succ]
  simp [eq_comm]

/-- The set for a term consists of the regions inside of it. -/
example : ({false} : Set Bool) ∈ venn (regions cross) false ∧
    ({false} : Set Bool) ∉ venn (regions cross) true ∧
    ({false, true} : Set Bool) ∈ venn (regions cross) true ∧
    (∅ : Set Bool) ∉ venn (regions cross) true := by
  refine ⟨mem_venn_regions.mpr ⟨0, by simp [cross], ?_⟩, fun h => by simpa using h.2,
    mem_venn_regions.mpr ⟨1, by simp [cross], ?_⟩, fun h => h.2⟩ <;>
    ext t <;> cases t <;> simp [cross]

/-! ### Clashes and the canonical model -/

/-- A chain follows the `A` sentences in their direction. Every term is linked with itself. -/
example : let Γ : Set (Sentence ℕ) := {ψ | ψ ∈ [A 0 1, A 1 2, E 2 3, I 4 0]}
    Chain Γ 0 2 ∧ ¬ Chain Γ 2 0 ∧ ¬ Chain Γ 0 3 ∧ ¬ Chain Γ 4 0 ∧ Chain Γ 7 7 := by
  simp only [← hasChain_iff]; decide

/-- The canonical model of `A 0 1`, `I 2 0` and `O 4 1`, where `0` must not be empty. The points
are the terms with an element of their own, here `0` because of the assumption and `4` because of
the `O` sentence, and the pairs of the `I` sentences. A point lies in all terms that a chain leads
to. -/
example : let M := canonical {0} {ψ | ψ ∈ [A 0 1, I 2 0, O 4 (1 : ℕ)]}
    .inl 0 ∈ M 0 ∧ .inl 0 ∈ M 1 ∧ .inl 0 ∉ M 2 ∧ .inl 1 ∉ M 1 ∧ .inl 4 ∈ M 4 ∧ .inl 4 ∉ M 1 ∧
    .inr (2, 0) ∈ M 1 ∧ .inr (2, 0) ∈ M 2 ∧ .inr (2, 0) ∉ M 4 ∧ .inr (0, 2) ∉ M 0 := by
  simp only [inl_mem_canonical, inr_mem_canonical, ← hasChain_iff]
  simp [hasChain]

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

/-- Darii is one of Aristotle's four perfect deductions. Without it as a rule there is no direct
deduction, but still an indirect one. -/
example : let Γ : Set (Sentence ℕ) := {A 0 1, I 2 0}
    Direct Γ (I 2 1) ∧ ¬ DirectBC Γ (I 2 1) ∧ DerivableBC Γ (I 2 1) := by
  intro Γ
  refine ⟨.darii (m := 0) (.prem (by simp [Γ])) (.prem (by simp [Γ])), fun h => ?_, ?_⟩
  · have key : ∀ φ, DirectBC Γ φ → φ ∈ [A 0 1, I 2 0, I 0 2, I 1 0, I 0 1] := by
      intro φ h
      induction h with
      | prem h => rcases h with rfl | rfl <;> simp
      | barbara _ _ ih ih' => simp at ih ih'; omega
      | celarent _ _ ih => simp at ih
      | convE _ ih => simp at ih
      | convI _ ih => simp at ih ⊢; omega
      | convA _ ih => simp at ih ⊢; omega
    exact absurd (key _ h) (by decide)
  · refine .inr ⟨E 2 0, .convE (.celarent (m := 1) (.convE (.prem ?_)) (.prem ?_)), .prem ?_⟩ <;>
      simp [Γ, contra, Form.contra]

/-- Neither calculus derives the converse of an `A` sentence. -/
example : ¬ DerivableBC ({A 0 1} : Set (Sentence ℕ)) (A 1 0) := fun h => by
  rw [derivableBC_iff_derivable (by simp [Distinct]) (by simp [Distinct]),
    derivable_iff_entails (by simp [Distinct]) (by simp [Distinct])] at h
  obtain h := h.holds (fun t : ℕ => {x : ULift.{0} Bool | x.down = true ∨ t = 1})
    (fun t _ => ⟨⟨true⟩, .inl rfl⟩) (by simp [Holds])
  simpa [Holds] using h ⟨false⟩ (.inr rfl)

/-- The calculus with nested indirect proofs. Bocardo has a proof there, the converse of an `A`
sentence has none, and the premises are used. -/
example : Proves ({O 0 1, A 0 2} : Set (Sentence ℕ)) (O 2 1) ∧
    ¬ Proves ({A 0 1} : Set (Sentence ℕ)) (A 1 0) ∧
    ¬ Proves ({A 0 2} : Set (Sentence ℕ)) (O 2 1) := by
  refine ⟨.bocardo (m := 0) (.prem (by simp)) (.prem (by simp)), fun h => ?_, fun h => ?_⟩
  · have := h.holds (M := fun t : ℕ => {x : Bool | x = true ∨ t = 1}) (fun t => ⟨true, .inl rfl⟩)
      (by simp [Holds])
    simpa [Holds] using this false (.inr rfl)
  · obtain ⟨_, _, h⟩ := h.holds (M := fun _ : ℕ => (Set.univ : Set Unit)) (fun _ => ⟨(), trivial⟩)
      (by simp [Holds])
    exact h trivial

/-- Nesting gives nothing new for sentences with two different terms. -/
example {T : Type} {Γ : Set (Sentence T)} {φ : Sentence T} (hΓ : ∀ ψ ∈ Γ, ψ.Distinct)
    (hφ : φ.Distinct) : Proves Γ φ ↔ Derivable Γ φ :=
  (Proves.iff_entails hΓ hφ).trans (derivable_iff_entails hΓ hφ).symm

/-- The sentences `A a a`, and no others. -/
example : A 3 3 ∈ identities ℕ ∧ A 3 4 ∉ identities ℕ ∧ I 3 3 ∉ identities ℕ := by
  simp [identities]

/-- The two limits of direct deduction are not vacuous: with the needed `E` premise there is a
direct deduction of an `O` sentence. -/
example : Direct ({E 0 1, I 2 0} : Set (Sentence ℕ)) (O 2 1) :=
  .ferio (m := 0) (.prem (by simp)) (.prem (by simp))

/-! ### Terms -/

example : Form.A.Universal ∧ Form.E.Universal ∧ ¬ Form.I.Universal ∧ ¬ Form.O.Universal ∧
    ¬ Form.A.Negative ∧ Form.E.Negative ∧ ¬ Form.I.Negative ∧ Form.O.Negative := by decide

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
