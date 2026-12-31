/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Image
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Tactic.DeriveFintype

/-!
# Categorical sentences

The language of Aristotle's assertoric syllogistic has four forms of sentence, with a subject term
and a predicate term:

* `A s p`: every `s` is `p`;
* `E s p`: no `s` is `p`;
* `I s p`: some `s` is `p`;
* `O s p`: some `s` is not `p`.

The subject is written first. (Aristotle puts the predicate first: "`P` belongs to every `S`".)

A model gives each term a set of things. Aristotle's inferences need terms that are not empty. The
set `N` in `Entails N Γ φ` says which terms are assumed not to be empty: `N = univ` gives the
traditional notion of consequence, and `N = ∅` the modern one, in which every term may be empty.

## Main statements

* `holds_contra`: `A` and `O`, and likewise `E` and `I`, are contradictories.
* `contraries_A_E`, `subcontraries_I_O`, `subalternation_A_I`, `subalternation_E_O`: the rest of the
  square of opposition, for terms that are not empty.
* `modern_square_fails`: with an empty subject none of these four relations holds.
* `holdsImport_square`: if the import is put into the meaning of `A` and its contradictory `O`,
  the square holds for all terms.
* `entails_iff_venn`: it is enough to look at the models whose points are sets of terms, that is, at
  the ways to shade a Venn diagram.

## References

* Aristotle, *Prior Analytics* I.1–7, and *De Interpretatione* 6–7
* T. Parsons and G. Ciola, *The Traditional Square of Opposition*, Stanford Encyclopedia of
  Philosophy
* R. Smith, *Aristotle's Logic*, Stanford Encyclopedia of Philosophy
-/

@[expose] public section

universe u v w

namespace Syllogistic

/-- The four forms of a categorical sentence. -/
inductive Form
  /-- Every `s` is `p`. -/
  | A
  /-- No `s` is `p`. -/
  | E
  /-- Some `s` is `p`. -/
  | I
  /-- Some `s` is not `p`. -/
  | O
  deriving DecidableEq, Fintype, Repr

/-- The form of the contradictory sentence. -/
def Form.contra : Form → Form
  | .A => .O
  | .E => .I
  | .I => .E
  | .O => .A

/-- A categorical sentence over the terms `T`. -/
structure Sentence (T : Type u) where
  /-- The form: `A`, `E`, `I` or `O`. -/
  form : Form
  /-- The subject term. -/
  subj : T
  /-- The predicate term. -/
  pred : T
  deriving DecidableEq, Repr

namespace Sentence

variable {T : Type u} {U : Type v}

/-- Every `s` is `p`. -/
@[match_pattern] abbrev A (s p : T) : Sentence T := ⟨.A, s, p⟩

/-- No `s` is `p`. -/
@[match_pattern] abbrev E (s p : T) : Sentence T := ⟨.E, s, p⟩

/-- Some `s` is `p`. -/
@[match_pattern] abbrev I (s p : T) : Sentence T := ⟨.I, s, p⟩

/-- Some `s` is not `p`. -/
@[match_pattern] abbrev O (s p : T) : Sentence T := ⟨.O, s, p⟩

/-- The contradictory sentence: `A` and `O` are exchanged, and `E` and `I`. -/
def contra (φ : Sentence T) : Sentence T := ⟨φ.form.contra, φ.subj, φ.pred⟩

@[simp] theorem contra_A (s p : T) : (A s p).contra = O s p := rfl
@[simp] theorem contra_E (s p : T) : (E s p).contra = I s p := rfl
@[simp] theorem contra_I (s p : T) : (I s p).contra = E s p := rfl
@[simp] theorem contra_O (s p : T) : (O s p).contra = A s p := rfl

/-- The contradictory of the contradictory is the sentence itself. -/
@[simp]
theorem contra_contra (φ : Sentence T) : φ.contra.contra = φ := by
  obtain ⟨_ | _, s, p⟩ := φ <;> rfl

@[simp] theorem subj_contra (φ : Sentence T) : φ.contra.subj = φ.subj := rfl
@[simp] theorem pred_contra (φ : Sentence T) : φ.contra.pred = φ.pred := rfl

/-- Replace the terms of a sentence. -/
def map (f : T → U) (φ : Sentence T) : Sentence U := ⟨φ.form, f φ.subj, f φ.pred⟩

@[simp]
theorem map_mk (f : T → U) (k : Form) (s p : T) :
    map f ⟨k, s, p⟩ = ⟨k, f s, f p⟩ := rfl

theorem map_contra (f : T → U) (φ : Sentence T) : φ.contra.map f = (φ.map f).contra := rfl

end Sentence

open Sentence

variable {T : Type u} {U : Type v} {D : Type w}

/-- Truth of a sentence in a model, which gives each term its extension. -/
def Holds (m : T → Set D) : Sentence T → Prop
  | ⟨.A, s, p⟩ => ∀ x ∈ m s, x ∈ m p
  | ⟨.E, s, p⟩ => ∀ x ∈ m s, x ∉ m p
  | ⟨.I, s, p⟩ => ∃ x ∈ m s, x ∈ m p
  | ⟨.O, s, p⟩ => ∃ x ∈ m s, x ∉ m p

instance Holds.decidable [Fintype D] (m : T → Set D) [∀ t, DecidablePred (· ∈ m t)] :
    DecidablePred (Holds m)
  | ⟨.A, s, p⟩ => inferInstanceAs (Decidable (∀ x, x ∈ m s → x ∈ m p))
  | ⟨.E, s, p⟩ => inferInstanceAs (Decidable (∀ x, x ∈ m s → x ∉ m p))
  | ⟨.I, s, p⟩ => inferInstanceAs (Decidable (∃ x, x ∈ m s ∧ x ∈ m p))
  | ⟨.O, s, p⟩ => inferInstanceAs (Decidable (∃ x, x ∈ m s ∧ x ∉ m p))

/-- **Contradictories.** The contradictory sentence is true exactly when the sentence is false. -/
@[simp]
theorem holds_contra (m : T → Set D) (φ : Sentence T) : Holds m φ.contra ↔ ¬ Holds m φ := by
  obtain ⟨_ | _, s, p⟩ := φ <;> simp [contra, Form.contra, Holds]

/-- Truth after a renaming of the terms is truth in the model with the terms renamed. -/
theorem holds_map (m : U → Set D) (f : T → U) (φ : Sentence T) :
    Holds m (φ.map f) ↔ Holds (m ∘ f) φ := by
  obtain ⟨_ | _, s, p⟩ := φ <;> rfl

/-- `φ` follows from the premises `Γ`, if the terms in `N` are assumed not to be empty. The case
`N = univ` is consequence in traditional syllogistic, and `N = ∅` is consequence in modern logic. -/
def Entails (N : Set T) (Γ : Set (Sentence T)) (φ : Sentence T) : Prop :=
  ∀ ⦃D : Type u⦄ (m : T → Set D), (∀ t ∈ N, (m t).Nonempty) → (∀ ψ ∈ Γ, Holds m ψ) → Holds m φ

/-- The sentences in `Γ` can be true together, with no term of `N` empty. -/
def Satisfiable (N : Set T) (Γ : Set (Sentence T)) : Prop :=
  ∃ (D : Type u) (m : T → Set D), (∀ t ∈ N, (m t).Nonempty) ∧ ∀ ψ ∈ Γ, Holds m ψ

/-- A sentence follows iff its contradictory cannot be added to the premises. -/
theorem entails_iff_not_satisfiable {N : Set T} {Γ : Set (Sentence T)} {φ : Sentence T} :
    Entails N Γ φ ↔ ¬ Satisfiable N (insert φ.contra Γ) := by
  simp only [Entails, Satisfiable, Set.forall_mem_insert, holds_contra]
  grind

/-- More existence assumptions and more premises give more consequences. -/
theorem Entails.mono {N N' : Set T} {Γ Γ' : Set (Sentence T)} {φ : Sentence T}
    (h : Entails N Γ φ) (hN : N ⊆ N') (hΓ : Γ ⊆ Γ') : Entails N' Γ' φ :=
  fun _ m hm hΓ' => h m (fun t ht => hm t (hN ht)) fun ψ hψ => hΓ' ψ (hΓ hψ)

/-! ### The square of opposition -/

section Square

variable (m : T → Set D) (s p : T)

/-- `A` and `E` are **contraries**: they are not both true, if the subject is not empty. -/
theorem contraries_A_E (hs : (m s).Nonempty) : ¬ (Holds m (A s p) ∧ Holds m (E s p)) :=
  fun ⟨h₁, h₂⟩ => h₂ _ hs.some_mem (h₁ _ hs.some_mem)

/-- `I` and `O` are **subcontraries**: they are not both false, if the subject is not empty. -/
theorem subcontraries_I_O (hs : (m s).Nonempty) : Holds m (I s p) ∨ Holds m (O s p) := by
  obtain ⟨x, hx⟩ := hs
  by_cases hp : x ∈ m p
  · exact .inl ⟨x, hx, hp⟩
  · exact .inr ⟨x, hx, hp⟩

/-- **Subalternation**: `I` follows from `A`, if the subject is not empty. -/
theorem subalternation_A_I (hs : (m s).Nonempty) (h : Holds m (A s p)) : Holds m (I s p) :=
  ⟨_, hs.some_mem, h _ hs.some_mem⟩

/-- **Subalternation**: `O` follows from `E`, if the subject is not empty. -/
theorem subalternation_E_O (hs : (m s).Nonempty) (h : Holds m (E s p)) : Holds m (O s p) :=
  ⟨_, hs.some_mem, h _ hs.some_mem⟩

/-- Contraries can both be false and subcontraries can both be true: it is so in a model with two
things of which one is `p` and all are `s`, for different terms `s` and `p`. -/
theorem exists_I_and_O (h : s ≠ p) : ∃ m : T → Set Bool, (∀ t, (m t).Nonempty) ∧
    Holds m (I s p) ∧ Holds m (O s p) ∧ ¬ Holds m (A s p) ∧ ¬ Holds m (E s p) := by
  classical
  refine ⟨fun t => if t = p then {true} else Set.univ, fun t => ⟨true, ?_⟩, ?_⟩
  · dsimp only; split <;> simp
  · simp [Holds, h]

variable {m s} in
/-- **The modern square.** If the subject is empty, `A` and `E` are both true, and `I` and `O` are
both false. So the four relations above fail; only the contradictories are left. -/
theorem modern_square_fails (hs : m s = ∅) :
    Holds m (A s p) ∧ Holds m (E s p) ∧ ¬ Holds m (I s p) ∧ ¬ Holds m (O s p) := by
  simp [Holds, hs]

/-- Without existence assumptions neither form of subalternation is a valid inference. -/
theorem not_entails_subalternation {s p : T} :
    ¬ Entails ∅ {A s p} (I s p) ∧ ¬ Entails ∅ {E s p} (O s p) := by
  constructor <;> intro h <;>
    simpa [Holds] using h (fun _ => (∅ : Set PEmpty)) (by simp) (by simp [Holds])

/-- The simple conversion of `E`. -/
theorem holds_E_comm : Holds m (E s p) ↔ Holds m (E p s) :=
  ⟨fun h x hp hs => h x hs hp, fun h x hs hp => h x hp hs⟩

/-- The simple conversion of `I`. -/
theorem holds_I_comm : Holds m (I s p) ↔ Holds m (I p s) :=
  exists_congr fun _ => and_comm

end Square

/-! ### Import as part of the meaning -/

/-- Another reading of the four forms, described in the article of Parsons and Ciola: "every `s`
is `p`" says that there are some `s`, and its contradictory "not every `s` is `p`" does not. Terms
may be empty. -/
def HoldsImport (m : T → Set D) : Sentence T → Prop
  | ⟨.A, s, p⟩ => (m s).Nonempty ∧ ∀ x ∈ m s, x ∈ m p
  | ⟨.E, s, p⟩ => ∀ x ∈ m s, x ∉ m p
  | ⟨.I, s, p⟩ => ∃ x ∈ m s, x ∈ m p
  | ⟨.O, s, p⟩ => (m s).Nonempty → ∃ x ∈ m s, x ∉ m p

/-- In the reading with import, too, a sentence and its contradictory have opposite truth values. -/
@[simp]
theorem holdsImport_contra (m : T → Set D) (φ : Sentence T) :
    HoldsImport m φ.contra ↔ ¬ HoldsImport m φ := by
  obtain ⟨_ | _, s, p⟩ := φ <;> simp [contra, Form.contra, HoldsImport]

/-- The two readings agree on a sentence whose subject is not empty. -/
theorem holdsImport_iff_holds {m : T → Set D} {φ : Sentence T} (h : (m φ.subj).Nonempty) :
    HoldsImport m φ ↔ Holds m φ := by
  obtain ⟨_ | _, s, p⟩ := φ <;> simp_all [HoldsImport, Holds]

/-- **The full square without existence assumptions.** In the second reading `A` and `E` are never
both true, `I` and `O` are never both false, and each universal sentence implies the particular
one, also for empty terms. (Contradictories: `holdsImport_contra`.) -/
theorem holdsImport_square (m : T → Set D) (s p : T) :
    ¬ (HoldsImport m (A s p) ∧ HoldsImport m (E s p)) ∧
    (HoldsImport m (I s p) ∨ HoldsImport m (O s p)) ∧
    (HoldsImport m (A s p) → HoldsImport m (I s p)) ∧
    (HoldsImport m (E s p) → HoldsImport m (O s p)) := by
  simp only [HoldsImport, Set.Nonempty]
  grind

/-- Consequence for the second reading, over all models. -/
def EntailsImport (Γ : Set (Sentence T)) (φ : Sentence T) : Prop :=
  ∀ ⦃D : Type u⦄ (m : T → Set D), (∀ ψ ∈ Γ, HoldsImport m ψ) → HoldsImport m φ

/-! ### Venn models -/

/-- The Venn model of a set `R` of regions. A region is given by the terms that apply to its points,
and `R` contains the regions that are not empty. -/
def venn (R : Set (Set T)) (t : T) : Set (Set T) := {r ∈ R | t ∈ r}

/-- The regions of the Venn diagram that have a point in the model. -/
def regions (m : T → Set D) : Set (Set T) := Set.range fun x => {t | x ∈ m t}

/-- The set for `t` in the diagram of a model consists of the regions of the elements of `t`. -/
theorem mem_venn_regions {m : T → Set D} {t : T} {r : Set T} :
    r ∈ venn (regions m) t ↔ ∃ x ∈ m t, {u | x ∈ m u} = r := by
  constructor
  · rintro ⟨⟨x, rfl⟩, hx⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, rfl⟩, hx⟩

/-- A model and its Venn model make the same sentences true. -/
theorem holds_venn_regions (m : T → Set D) (φ : Sentence T) :
    Holds (venn (regions m)) φ ↔ Holds m φ := by
  have key (x : D) (p : T) : {u | x ∈ m u} ∈ venn (regions m) p ↔ x ∈ m p :=
    ⟨fun h => h.2, fun h => ⟨⟨x, rfl⟩, h⟩⟩
  have hA (s : T) (P : Set T → Prop) :
      (∀ r ∈ venn (regions m) s, P r) ↔ ∀ x ∈ m s, P {u | x ∈ m u} :=
    ⟨fun h x hx => h _ ((key x s).mpr hx), fun h r hr => by
      obtain ⟨x, hx, rfl⟩ := mem_venn_regions.mp hr
      exact h x hx⟩
  have hE (s : T) (P : Set T → Prop) :
      (∃ r ∈ venn (regions m) s, P r) ↔ ∃ x ∈ m s, P {u | x ∈ m u} := by
    simpa using not_congr (hA s fun r => ¬ P r)
  obtain ⟨_ | _, s, p⟩ := φ
  · exact (hA s _).trans (forall₂_congr fun x _ => key x p)
  · exact (hA s _).trans (forall₂_congr fun x _ => not_congr (key x p))
  · exact (hE s _).trans (exists_congr fun x => and_congr_right fun _ => key x p)
  · exact (hE s _).trans (exists_congr fun x => and_congr_right fun _ => not_congr (key x p))

/-- A term is empty in the diagram iff it is empty in the model. -/
theorem nonempty_venn_regions (m : T → Set D) (t : T) :
    (venn (regions m) t).Nonempty ↔ (m t).Nonempty := by
  simp only [Set.Nonempty, mem_venn_regions]
  grind

/-- **Venn diagrams are enough.** To test a consequence it suffices to go through the sets of
non-empty regions. For `n` terms there are `2 ^ n` regions, so finitely many cases. -/
theorem entails_iff_venn {N : Set T} {Γ : Set (Sentence T)} {φ : Sentence T} :
    Entails N Γ φ ↔ ∀ R : Set (Set T), (∀ t ∈ N, (venn R t).Nonempty) →
      (∀ ψ ∈ Γ, Holds (venn R) ψ) → Holds (venn R) φ := by
  refine ⟨fun h R => h (venn R), fun h D m hm hΓ => ?_⟩
  have := h (regions m)
  simp only [holds_venn_regions, nonempty_venn_regions] at this
  exact this hm hΓ

/-- Terms can be replaced in a consequence. -/
theorem Entails.map {N : Set T} {Γ : Set (Sentence T)} {φ : Sentence T} (h : Entails N Γ φ)
    (f : T → U) : Entails (f '' N) (Sentence.map f '' Γ) (φ.map f) := by
  intro D m hm hΓ
  have := entails_iff_venn.mp h (regions (m ∘ f))
  simp only [holds_venn_regions, nonempty_venn_regions, ← holds_map] at this
  exact this (fun t ht => hm _ ⟨t, ht, rfl⟩) fun ψ hψ => hΓ _ ⟨ψ, hψ, rfl⟩

end Syllogistic
