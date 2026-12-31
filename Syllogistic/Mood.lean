/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Syllogistic.Consistency
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Insert

/-!
# The 256 moods

A mood has two premises and a conclusion, each of one of the four forms, and a figure, which says
where the middle term stands. So there are `4 * 4 * 4 * 4 = 256` moods. The decision procedure of
`Syllogistic.Consistency` settles all of them inside Lean's kernel.

## Main statements

* `Mood.valid_iff_mem_traditional`, `Mood.card_valid`: the 24 moods that are valid if no term is
  empty.
* `Mood.modernValid_iff_mem_modern`, `Mood.card_modernValid`: the 15 that are valid without this
  assumption.
* `Mood.Valid.exists_term`: each of the 24 needs at most one of the three terms not to be empty.
* `Mood.Valid.entails`: a valid mood is valid for all terms in all models.
* `Mood.valid_iff_rules`, `Mood.modernValid_iff_rules`: the traditional rules of distribution,
  quality and quantity characterise validity exactly.
* `Mood.valid_iff_threePoint`, `Mood.modernValid_iff_threePoint`: models with three points are
  enough.

## References

* R. Smith, *Aristotle's Logic*, Stanford Encyclopedia of Philosophy
* J. Łukasiewicz, *Aristotle's Syllogistic from the Standpoint of Modern Formal Logic*, 1951
-/

@[expose] public section

universe u w

namespace Syllogistic

open Sentence

/-- The three terms of a syllogism. -/
inductive Role
  /-- The minor term: the subject of the conclusion. -/
  | S
  /-- The middle term, which occurs in both premises. -/
  | M
  /-- The major term: the predicate of the conclusion. -/
  | P
  deriving DecidableEq, Fintype, Repr

/-- The four figures. They differ in the place of the middle term. Aristotle counts only the first
three. He mentions inferences that belong to the fourth, but does not make a figure of them. -/
inductive Figure
  /-- The middle term is subject of the major and predicate of the minor premise. -/
  | first
  /-- The middle term is the predicate of both premises. -/
  | second
  /-- The middle term is the subject of both premises. -/
  | third
  /-- The middle term is predicate of the major and subject of the minor premise. -/
  | fourth
  deriving DecidableEq, Fintype, Repr

/-- A mood: the forms of the premises and of the conclusion, and the figure. -/
structure Mood where
  /-- The form of the major premise, which contains the major term. -/
  major : Form
  /-- The form of the minor premise, which contains the minor term. -/
  minor : Form
  /-- The form of the conclusion. -/
  concl : Form
  /-- The figure. -/
  figure : Figure
  deriving DecidableEq, Fintype, Repr

namespace Mood

/-- The major premise, about the terms `M` and `P`. -/
def majorPremise (σ : Mood) : Sentence Role :=
  match σ.figure with
  | .first | .third => ⟨σ.major, .M, .P⟩
  | .second | .fourth => ⟨σ.major, .P, .M⟩

/-- The minor premise, about the terms `S` and `M`. -/
def minorPremise (σ : Mood) : Sentence Role :=
  match σ.figure with
  | .first | .second => ⟨σ.minor, .S, .M⟩
  | .third | .fourth => ⟨σ.minor, .M, .S⟩

/-- The conclusion, with subject `S` and predicate `P`. -/
def conclusion (σ : Mood) : Sentence Role := ⟨σ.concl, .S, .P⟩

/-- The set of the two premises. -/
def premises (σ : Mood) : Set (Sentence Role) := {σ.majorPremise, σ.minorPremise}

/-- The mood is valid, if the terms in `N` are assumed not to be empty. -/
def ValidFor (N : Set Role) (σ : Mood) : Prop := Entails N σ.premises σ.conclusion

/-- The mood is valid in traditional syllogistic, where no term is empty. -/
def Valid (σ : Mood) : Prop := σ.ValidFor Set.univ

/-- The mood is valid without any assumption that terms are not empty. -/
def ModernValid (σ : Mood) : Prop := σ.ValidFor ∅

theorem premises_eq (σ : Mood) : σ.premises = {ψ | ψ ∈ [σ.majorPremise, σ.minorPremise]} := by
  ext; simp [premises]

instance (N : Set Role) [DecidablePred (· ∈ N)] : DecidablePred (ValidFor N) := fun σ =>
  decidable_of_iff (Entails N {ψ | ψ ∈ [σ.majorPremise, σ.minorPremise]} σ.conclusion) <| by
    rw [ValidFor, premises_eq]

instance : DecidablePred Valid := fun σ =>
  inferInstanceAs (Decidable (ValidFor Set.univ σ))

instance : DecidablePred ModernValid := fun σ =>
  inferInstanceAs (Decidable (ValidFor ∅ σ))

/-- A valid mood is a valid inference for all terms, in models of every universe. The terms need
not be different from each other. -/
theorem Valid.entails {σ : Mood} (h : σ.Valid) {T : Type u} {D : Type w} (f : Role → T)
    (m : T → Set D) (hm : ∀ r, (m (f r)).Nonempty) (h₁ : Holds m (σ.majorPremise.map f))
    (h₂ : Holds m (σ.minorPremise.map f)) : Holds m (σ.conclusion.map f) := by
  rw [holds_map] at *
  exact Entails.holds h _ (fun r _ => hm r) (by simp [premises, h₁, h₂])

/-! ### The valid moods -/

/-- The 15 moods that are valid without existence assumptions. -/
def modern : List Mood :=
  [⟨.A, .A, .A, .first⟩,  -- Barbara
   ⟨.E, .A, .E, .first⟩,  -- Celarent
   ⟨.A, .I, .I, .first⟩,  -- Darii
   ⟨.E, .I, .O, .first⟩,  -- Ferio
   ⟨.E, .A, .E, .second⟩, -- Cesare
   ⟨.A, .E, .E, .second⟩, -- Camestres
   ⟨.E, .I, .O, .second⟩, -- Festino
   ⟨.A, .O, .O, .second⟩, -- Baroco
   ⟨.I, .A, .I, .third⟩,  -- Disamis
   ⟨.A, .I, .I, .third⟩,  -- Datisi
   ⟨.O, .A, .O, .third⟩,  -- Bocardo
   ⟨.E, .I, .O, .third⟩,  -- Ferison
   ⟨.A, .E, .E, .fourth⟩, -- Camenes
   ⟨.I, .A, .I, .fourth⟩, -- Dimaris
   ⟨.E, .I, .O, .fourth⟩] -- Fresison

/-- The 9 further moods that are valid if no term is empty. The first five weaken the conclusion of
another mood from universal to particular. -/
def existential : List Mood :=
  [⟨.A, .A, .I, .first⟩,  -- Barbari
   ⟨.E, .A, .O, .first⟩,  -- Celaront
   ⟨.E, .A, .O, .second⟩, -- Cesaro
   ⟨.A, .E, .O, .second⟩, -- Camestros
   ⟨.A, .E, .O, .fourth⟩, -- Camenos
   ⟨.A, .A, .I, .third⟩,  -- Darapti
   ⟨.E, .A, .O, .third⟩,  -- Felapton
   ⟨.A, .A, .I, .fourth⟩, -- Bamalip
   ⟨.E, .A, .O, .fourth⟩] -- Fesapo

/-- The 24 moods that are valid in traditional syllogistic. -/
def traditional : List Mood := modern ++ existential

/-- There are 256 moods. -/
theorem card_mood : Fintype.card Mood = 256 := by decide +kernel

/-- **The valid moods**, if no term is empty, are the 24 traditional ones. -/
theorem valid_iff_mem_traditional : ∀ σ : Mood, σ.Valid ↔ σ ∈ traditional := by decide +kernel

/-- **The valid moods** of modern logic, where terms may be empty, are the 15 in `modern`. -/
theorem modernValid_iff_mem_modern : ∀ σ : Mood, σ.ModernValid ↔ σ ∈ modern := by decide +kernel

/-- Exactly 24 of the 256 moods are valid if no term is empty. -/
theorem card_valid : Fintype.card {σ : Mood // σ.Valid} = 24 :=
  (Fintype.card_congr (Equiv.subtypeEquivRight valid_iff_mem_traditional)).trans (by decide +kernel)

/-- Exactly 15 of the 256 moods are valid if terms may be empty. -/
theorem card_modernValid : Fintype.card {σ : Mood // σ.ModernValid} = 15 :=
  (Fintype.card_congr (Equiv.subtypeEquivRight modernValid_iff_mem_modern)).trans
    (by decide +kernel)

/-- Each traditional mood needs at most one of its three terms not to be empty. -/
theorem Valid.exists_term {σ : Mood} (h : σ.Valid) : ∃ r : Role, σ.ValidFor {r} :=
  have key : ∀ σ ∈ traditional, ∃ r : Role, σ.ValidFor {r} := by decide +kernel
  key σ ((valid_iff_mem_traditional σ).mp h)

/-! ### The traditional rules -/

end Mood

/-- `A` and `E` are universal, `I` and `O` are particular. -/
def Form.Universal (k : Form) : Prop := k = .A ∨ k = .E
  deriving Decidable

/-- `E` and `O` are negative, `A` and `I` are affirmative. -/
def Form.Negative (k : Form) : Prop := k = .E ∨ k = .O
  deriving Decidable

/-- The sentence distributes the term `t`: it is the subject of a universal sentence, or the
predicate of a negative one. -/
def Sentence.Distributes {T : Type u} (φ : Sentence T) (t : T) : Prop :=
  φ.form.Universal ∧ φ.subj = t ∨ φ.form.Negative ∧ φ.pred = t

instance {T : Type u} [DecidableEq T] (φ : Sentence T) : DecidablePred φ.Distributes :=
  fun _ => inferInstanceAs (Decidable (_ ∨ _))

/-- What it means for `Distributes` to be a semantic notion: if the extension of a distributed term
is made smaller, the sentence stays true. -/
theorem Holds.of_distributes {T : Type u} {D : Type w} {m m' : T → Set D} {φ : Sentence T} {t : T}
    (h : Holds m φ) (ht : φ.Distributes t) (hne : φ.subj ≠ φ.pred) (hsub : m' t ⊆ m t)
    (hrest : ∀ u ≠ t, m' u = m u) : Holds m' φ := by
  obtain ⟨_ | _, s, p⟩ := φ <;>
    simp only [Sentence.Distributes, Form.Universal, Form.Negative, reduceCtorEq, or_false,
      false_or, true_and, false_and] at ht
  · subst ht
    rw [Holds, hrest p hne.symm]
    exact fun x hx => h x (hsub hx)
  · rcases ht with rfl | rfl
    · rw [Holds, hrest p hne.symm]
      exact fun x hx => h x (hsub hx)
    · rw [Holds, hrest s hne]
      exact fun x hx hx' => h x hx (hsub hx')
  · subst ht
    rw [Holds, hrest s hne]
    exact h.imp fun x hx => ⟨hx.1, fun hx' => hx.2 (hsub hx')⟩

namespace Mood

/-- The traditional rules for a syllogism. -/
structure Rules (σ : Mood) : Prop where
  /-- The middle term is distributed in at least one premise. -/
  middle : σ.majorPremise.Distributes .M ∨ σ.minorPremise.Distributes .M
  /-- If the major term is distributed in the conclusion, it is distributed in its premise. -/
  major : σ.conclusion.Distributes .P → σ.majorPremise.Distributes .P
  /-- If the minor term is distributed in the conclusion, it is distributed in its premise. -/
  minor : σ.conclusion.Distributes .S → σ.minorPremise.Distributes .S
  /-- The premises are not both negative. -/
  not_both_negative : ¬ (σ.major.Negative ∧ σ.minor.Negative)
  /-- If a premise is negative, the conclusion is negative. -/
  negative_of_premise : σ.major.Negative ∨ σ.minor.Negative → σ.concl.Negative
  /-- If the conclusion is negative, a premise is negative. -/
  premise_of_negative : σ.concl.Negative → σ.major.Negative ∨ σ.minor.Negative

instance : DecidablePred Rules := fun σ => decidable_of_iff
  ((σ.majorPremise.Distributes .M ∨ σ.minorPremise.Distributes .M) ∧
    (σ.conclusion.Distributes .P → σ.majorPremise.Distributes .P) ∧
    (σ.conclusion.Distributes .S → σ.minorPremise.Distributes .S) ∧
    ¬ (σ.major.Negative ∧ σ.minor.Negative) ∧
    (σ.major.Negative ∨ σ.minor.Negative → σ.concl.Negative) ∧
    (σ.concl.Negative → σ.major.Negative ∨ σ.minor.Negative))
  ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩, fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩⟩

/-- **The rules are exact**: a mood is valid in traditional syllogistic iff it obeys the rules of
distribution and quality. -/
theorem valid_iff_rules (σ : Mood) : σ.Valid ↔ σ.Rules :=
  have key : ∀ σ : Mood, σ ∈ traditional ↔ σ.Rules := by decide +kernel
  (valid_iff_mem_traditional σ).trans (key σ)

/-- **The rules for modern logic**: one rule of quantity is added. From two universal premises there
is no particular conclusion. -/
theorem modernValid_iff_rules (σ : Mood) : σ.ModernValid ↔
    σ.Rules ∧ (σ.major.Universal ∧ σ.minor.Universal → σ.concl.Universal) :=
  have key : ∀ σ : Mood, σ ∈ modern ↔
      σ.Rules ∧ (σ.major.Universal ∧ σ.minor.Universal → σ.concl.Universal) := by decide +kernel
  (modernValid_iff_mem_modern σ).trans (key σ)

/-- **Aristotle's observations on quantity and quality.** They are listed in section 5.5 of the
article *Aristotle's Logic* in the Stanford Encyclopedia. A valid mood has a universal premise and
an affirmative one; for a universal conclusion both premises are universal; for an affirmative
conclusion both are affirmative; and for a negative conclusion exactly one is negative. -/
theorem Valid.quantity_and_quality {σ : Mood} (h : σ.Valid) :
    (σ.major.Universal ∨ σ.minor.Universal) ∧
    (¬ σ.major.Negative ∨ ¬ σ.minor.Negative) ∧
    (σ.concl.Universal → σ.major.Universal ∧ σ.minor.Universal) ∧
    (¬ σ.concl.Negative → ¬ σ.major.Negative ∧ ¬ σ.minor.Negative) ∧
    (σ.concl.Negative → (σ.major.Negative ↔ ¬ σ.minor.Negative)) := by
  revert h
  rw [valid_iff_mem_traditional]
  revert σ
  decide +kernel

/-! ### Small models -/

/-- The mood holds in the model `m`: if the premises are true, so is the conclusion. -/
def HoldsIn {D : Type w} (m : Role → Set D) (σ : Mood) : Prop :=
  Holds m σ.majorPremise → Holds m σ.minorPremise → Holds m σ.conclusion

instance {D : Type w} [Fintype D] (m : Role → Set D) [∀ r, DecidablePred (· ∈ m r)] :
    DecidablePred (HoldsIn m) :=
  fun _ => inferInstanceAs (Decidable (_ → _ → _))

/-- A valid mood holds in every model in which the terms of `N` are not empty. -/
theorem ValidFor.holdsIn {N : Set Role} {σ : Mood} (h : σ.ValidFor N) {D : Type w}
    {m : Role → Set D} (hm : ∀ r ∈ N, (m r).Nonempty) : σ.HoldsIn m :=
  fun h₁ h₂ => Entails.holds h m hm (by simp [premises, h₁, h₂])

/-- A model in which `S` and `P` apply to one point each, and `M` to both of these. No term applies
to the third point. -/
def overlap : Role → Set (Fin 3)
  | .S => {x | x = 0}
  | .M => {x | x = 0 ∨ x = 1}
  | .P => {x | x = 1}

/-- A model with three points: each term applies to one of them. -/
def apart : Role → Set (Fin 3)
  | .S => {x | x = 0}
  | .M => {x | x = 1}
  | .P => {x | x = 2}

instance : ∀ r, DecidablePred (· ∈ overlap r)
  | .S => fun x => inferInstanceAs (Decidable (x = 0))
  | .M => fun x => inferInstanceAs (Decidable (x = 0 ∨ x = 1))
  | .P => fun x => inferInstanceAs (Decidable (x = 1))

instance : ∀ r, DecidablePred (· ∈ apart r)
  | .S => fun x => inferInstanceAs (Decidable (x = 0))
  | .M => fun x => inferInstanceAs (Decidable (x = 1))
  | .P => fun x => inferInstanceAs (Decidable (x = 2))

instance {D : Type w} (m : Role → Set D) [∀ r, DecidablePred (· ∈ m r)] (f : Role → Role) :
    ∀ r, DecidablePred (· ∈ (m ∘ f) r) :=
  fun r x => inferInstanceAs (Decidable (x ∈ m (f r)))

/-- The function on the three terms with the values `a`, `b` and `c`. -/
def assign (a b c : Role) : Role → Role
  | .S => a
  | .M => b
  | .P => c

/-- **Two countermodels are enough.** Every mood that is not valid fails in `overlap` or in `apart`,
after its terms have been replaced suitably. -/
theorem exists_countermodel : ∀ σ : Mood, σ ∉ traditional →
    ∃ a b c : Role, ¬ σ.HoldsIn (overlap ∘ assign a b c) ∨ ¬ σ.HoldsIn (apart ∘ assign a b c) := by
  decide +kernel

theorem nonempty_overlap (r : Role) : (overlap r).Nonempty := by
  cases r
  exacts [⟨0, rfl⟩, ⟨0, .inl rfl⟩, ⟨1, rfl⟩]

theorem nonempty_apart (r : Role) : (apart r).Nonempty := by
  cases r
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

/-- **Three points are enough**, if no term is empty: a mood is valid iff it holds in all models
whose terms are non-empty subsets of a set with three elements. -/
theorem valid_iff_threePoint (σ : Mood) : σ.Valid ↔
    ∀ m : Role → Set (Fin 3), (∀ r, (m r).Nonempty) → σ.HoldsIn m := by
  refine ⟨fun h m hm => ValidFor.holdsIn h fun r _ => hm r, fun h => ?_⟩
  by_contra hσ
  obtain ⟨a, b, c, h' | h'⟩ :=
    exists_countermodel σ (mt (valid_iff_mem_traditional σ).mpr hσ)
  · exact h' (h _ fun r => nonempty_overlap _)
  · exact h' (h _ fun r => nonempty_apart _)

/-- **Three points are enough** in modern logic as well, with subsets that may be empty. -/
theorem modernValid_iff_threePoint (σ : Mood) : σ.ModernValid ↔
    ∀ m : Role → Set (Fin 3), σ.HoldsIn m := by
  refine ⟨fun h m => ValidFor.holdsIn h (by simp), fun h => ?_⟩
  have hσ := (valid_iff_mem_traditional σ).mp ((valid_iff_threePoint σ).mpr fun m _ => h m)
  rcases List.mem_append.mp hσ with hσ | hσ
  · exact (modernValid_iff_mem_modern σ).mpr hσ
  -- the 9 other moods infer a particular conclusion from universal premises; they fail if all
  -- terms are empty
  · have key : ∀ σ ∈ existential, σ.major.Universal ∧ σ.minor.Universal ∧ ¬ σ.concl.Universal := by
      decide +kernel
    have empty {φ : Sentence Role} :
        Holds (fun _ => (∅ : Set (Fin 3))) φ ↔ φ.form.Universal := by
      obtain ⟨_ | _, s, p⟩ := φ <;> simp [Holds, Form.Universal]
    obtain ⟨h₁, h₂, h₃⟩ := key σ hσ
    refine absurd (empty.mp (h (fun _ => ∅) (empty.mpr ?_) (empty.mpr ?_))) h₃
    · unfold majorPremise; split <;> exact h₁
    · unfold minorPremise; split <;> exact h₂

end Mood

end Syllogistic
