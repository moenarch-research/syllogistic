/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Syllogistic.Consistency

/-!
# Aristotle's calculus

Corcoran (1972) and Smiley (1973) read Aristotle's proofs as deductions in a system of rules. The
rules here are stated as in the article of Smith.

* A **direct deduction** (`Direct`) goes from the premises to the conclusion by the perfect moods of
  the first figure (Barbara, Celarent, Darii, Ferio) and by conversion.
* An **indirect deduction** adds the contradictory of the conclusion to the premises, and goes from
  there directly to two contradictory sentences. `Derivable` allows both.

Aristotle reduces the system to the two universal moods. `DirectBC` and `DerivableBC` have only
Barbara and Celarent as syllogistic rules. Corcoran and Smiley go one step further and also leave
out the conversion of `I`, which has an indirect proof. `Proves` has their rules: Barbara, Celarent,
the conversions of `E` and `A`, and indirect proof. In it indirect proofs can be nested.

None of the systems has the law of identity `A a a`, which Aristotle does not mention. This matters
only for sentences whose two terms are the same. Corcoran's language excludes them. Here they are
allowed, and there are two completeness theorems: one for premises and conclusions with distinct
terms, and one for all sentences, in which the identities are added as premises.

All systems here are for terms that are not empty.

## Main statements

* `Derivable.sound`: soundness, for every set of premises.
* `derivable_iff_entails`: **completeness** for sentences with distinct terms, for every set of
  premises. One indirect step at the end of the proof is enough.
* `derivable_identities_iff_entails`: completeness for all sentences, with the identities as
  premises.
* `derivableBC_iff_derivable`, `Proves.darii`, `Proves.ferio`: the reduction to Barbara and
  Celarent.
* `Direct.mem_of_forall_E_notMem`, `Direct.form_of_only_E`: two limits of direct deduction. They
  show that Baroco and Bocardo need an indirect proof.
* `entailsImport_iff_entails`: the reading of the four forms in which `A` has existential import
  gives the same consequences, without the assumption that terms are not empty.

## References

* J. Corcoran, *Completeness of an ancient logic*, Journal of Symbolic Logic 37, 1972
* T. J. Smiley, *What is a syllogism?*, Journal of Philosophical Logic 2, 1973
* R. Smith, *Aristotle's Logic*, Stanford Encyclopedia of Philosophy
-/

@[expose] public section

universe u v w

namespace Syllogistic

open Sentence

variable {T : Type u} {D : Type w} {Γ Δ : Set (Sentence T)} {φ ψ : Sentence T} {s m p : T}

/-! ### Direct deductions -/

/-- Direct deductions from the premises `Γ`: the four perfect moods and the three conversions. -/
inductive Direct (Γ : Set (Sentence T)) : Sentence T → Prop
  /-- A premise. -/
  | prem {φ : Sentence T} : φ ∈ Γ → Direct Γ φ
  /-- Barbara: every `m` is `p`, every `s` is `m`, so every `s` is `p`. -/
  | barbara {s m p : T} : Direct Γ (A m p) → Direct Γ (A s m) → Direct Γ (A s p)
  /-- Celarent: no `m` is `p`, every `s` is `m`, so no `s` is `p`. -/
  | celarent {s m p : T} : Direct Γ (E m p) → Direct Γ (A s m) → Direct Γ (E s p)
  /-- Darii: every `m` is `p`, some `s` is `m`, so some `s` is `p`. -/
  | darii {s m p : T} : Direct Γ (A m p) → Direct Γ (I s m) → Direct Γ (I s p)
  /-- Ferio: no `m` is `p`, some `s` is `m`, so some `s` is not `p`. -/
  | ferio {s m p : T} : Direct Γ (E m p) → Direct Γ (I s m) → Direct Γ (O s p)
  /-- Simple conversion of `E`. -/
  | convE {s p : T} : Direct Γ (E s p) → Direct Γ (E p s)
  /-- Simple conversion of `I`. -/
  | convI {s p : T} : Direct Γ (I s p) → Direct Γ (I p s)
  /-- Conversion of `A`, which weakens it to a particular sentence. -/
  | convA {s p : T} : Direct Γ (A s p) → Direct Γ (I p s)

/-- Direct deductions with Barbara and Celarent as the only syllogistic rules. -/
inductive DirectBC (Γ : Set (Sentence T)) : Sentence T → Prop
  /-- A premise. -/
  | prem {φ : Sentence T} : φ ∈ Γ → DirectBC Γ φ
  /-- Barbara: every `m` is `p`, every `s` is `m`, so every `s` is `p`. -/
  | barbara {s m p : T} : DirectBC Γ (A m p) → DirectBC Γ (A s m) → DirectBC Γ (A s p)
  /-- Celarent: no `m` is `p`, every `s` is `m`, so no `s` is `p`. -/
  | celarent {s m p : T} : DirectBC Γ (E m p) → DirectBC Γ (A s m) → DirectBC Γ (E s p)
  /-- Simple conversion of `E`. -/
  | convE {s p : T} : DirectBC Γ (E s p) → DirectBC Γ (E p s)
  /-- Simple conversion of `I`. -/
  | convI {s p : T} : DirectBC Γ (I s p) → DirectBC Γ (I p s)
  /-- Conversion of `A`, which weakens it to a particular sentence. -/
  | convA {s p : T} : DirectBC Γ (A s p) → DirectBC Γ (I p s)

/-- `φ` has a direct or an indirect deduction from `Γ`. An indirect one derives two contradictory
sentences, directly, from `Γ` and the contradictory of `φ`. -/
def Derivable (Γ : Set (Sentence T)) (φ : Sentence T) : Prop :=
  Direct Γ φ ∨ ∃ ψ, Direct (insert φ.contra Γ) ψ ∧ Direct (insert φ.contra Γ) ψ.contra

/-- Like `Derivable`, with Barbara and Celarent as the only syllogistic rules. -/
def DerivableBC (Γ : Set (Sentence T)) (φ : Sentence T) : Prop :=
  DirectBC Γ φ ∨ ∃ ψ, DirectBC (insert φ.contra Γ) ψ ∧ DirectBC (insert φ.contra Γ) ψ.contra

/-- A direct deduction with Barbara and Celarent only is a direct deduction. -/
theorem DirectBC.direct (h : DirectBC Γ φ) : Direct Γ φ := by
  induction h with
  | prem h => exact .prem h
  | barbara _ _ h₁ h₂ => exact .barbara h₁ h₂
  | celarent _ _ h₁ h₂ => exact .celarent h₁ h₂
  | convE _ h => exact .convE h
  | convI _ h => exact .convI h
  | convA _ h => exact .convA h

/-- A deduction with Barbara and Celarent only is a deduction. -/
theorem DerivableBC.derivable (h : DerivableBC Γ φ) : Derivable Γ φ :=
  h.imp DirectBC.direct fun ⟨ψ, h₁, h₂⟩ => ⟨ψ, h₁.direct, h₂.direct⟩

/-- A deduction from premises that are derivable themselves can be joined with their deductions. -/
theorem Direct.trans (h : Direct Γ φ) (hΓ : ∀ ψ ∈ Γ, Direct Δ ψ) : Direct Δ φ := by
  induction h with
  | prem h => exact hΓ _ h
  | barbara _ _ h₁ h₂ => exact .barbara h₁ h₂
  | celarent _ _ h₁ h₂ => exact .celarent h₁ h₂
  | darii _ _ h₁ h₂ => exact .darii h₁ h₂
  | ferio _ _ h₁ h₂ => exact .ferio h₁ h₂
  | convE _ h => exact .convE h
  | convI _ h => exact .convI h
  | convA _ h => exact .convA h

/-- More premises have more direct deductions. -/
theorem Direct.mono (h : Direct Γ φ) (hΓ : Γ ⊆ Δ) : Direct Δ φ :=
  h.trans fun _ hψ => .prem (hΓ hψ)

/-- More premises have more deductions. -/
theorem Derivable.mono (h : Derivable Γ φ) (hΓ : Γ ⊆ Δ) : Derivable Δ φ :=
  h.imp (·.mono hΓ) fun ⟨ψ, h₁, h₂⟩ =>
    ⟨ψ, h₁.mono (Set.insert_subset_insert hΓ), h₂.mono (Set.insert_subset_insert hΓ)⟩

/-! ### Soundness -/

/-- Soundness of direct deduction in a model without empty terms. -/
theorem Direct.holds (h : Direct Γ φ) {M : T → Set D} (hM : ∀ t, (M t).Nonempty)
    (hΓ : ∀ ψ ∈ Γ, Holds M ψ) : Holds M φ := by
  induction h with
  | prem h => exact hΓ _ h
  | barbara _ _ h₁ h₂ => exact fun x hx => h₁ x (h₂ x hx)
  | celarent _ _ h₁ h₂ => exact fun x hx => h₁ x (h₂ x hx)
  | darii _ _ h₁ h₂ => exact h₂.imp fun x hx => ⟨hx.1, h₁ x hx.2⟩
  | ferio _ _ h₁ h₂ => exact h₂.imp fun x hx => ⟨hx.1, h₁ x hx.2⟩
  | convE _ h => exact (holds_E_comm M _ _).mp h
  | convI _ h => exact (holds_I_comm M _ _).mp h
  | convA _ h => exact ⟨_, h _ (hM _).some_mem, (hM _).some_mem⟩

/-- **Soundness**, in models of any universe: what is derivable from true premises is true, if no
term is empty. -/
theorem Derivable.holds (h : Derivable Γ φ) {M : T → Set D} (hM : ∀ t, (M t).Nonempty)
    (hΓ : ∀ ψ ∈ Γ, Holds M ψ) : Holds M φ := by
  rcases h with h | ⟨ψ, h₁, h₂⟩
  · exact h.holds hM hΓ
  · by_contra hφ
    have hΓ' := Set.forall_mem_insert.mpr ⟨(holds_contra M φ).mpr hφ, hΓ⟩
    exact (holds_contra M ψ).mp (h₂.holds hM hΓ') (h₁.holds hM hΓ')

/-- **Soundness** of the calculus for traditional consequence. -/
theorem Derivable.sound (h : Derivable Γ φ) : Entails Set.univ Γ φ :=
  fun _ _ hM hΓ => h.holds (fun t => hM t (Set.mem_univ t)) hΓ

/-! ### Completeness -/

/-- A chain gives a deduction by Barbara, unless it is empty. This is the sorites. -/
theorem Chain.directBC {a b : T} (h : Chain Γ a b) : a = b ∨ DirectBC Γ (A a b) := by
  induction h with
  | refl => exact .inl rfl
  | tail _ h ih =>
    rcases ih with rfl | ih
    · exact .inr (.prem h)
    · exact .inr (.barbara (.prem h) ih)

/-- If the premises clash, two contradictory sentences have direct deductions. The assumption
excludes the only case in which this fails: that the clash consists of `E a a` or `O a a` alone. -/
theorem Clash.exists_directBC (h : Clash Set.univ Γ)
    (hΓ : ∀ a, E a a ∈ Γ ∨ O a a ∈ Γ → A a a ∈ Γ) :
    ∃ ψ, DirectBC Γ ψ ∧ DirectBC Γ ψ.contra := by
  -- the subject of an `E` sentence can be moved back along a chain
  have back {a b c : T} (h : DirectBC Γ (E a b)) (hc : Chain Γ c a) : DirectBC Γ (E c b) := by
    rcases hc.directBC with rfl | hc
    · exact h
    · exact .celarent h hc
  have both {a b c d : T} (h : DirectBC Γ (E a b)) (hc : Chain Γ c a) (hd : Chain Γ d b) :
      DirectBC Γ (E c d) := .convE (back (.convE (back h hc)) hd)
  -- two chains from one term to `a` and `b`, against `E a b`
  have one {a b c : T} (hab : E a b ∈ Γ) (ha : Chain Γ c a) (hb : Chain Γ c b) :
      ∃ ψ, DirectBC Γ ψ ∧ DirectBC Γ ψ.contra := by
    rcases ha.directBC with rfl | ha
    · rcases hb.directBC with rfl | hb
      · exact ⟨_, .prem hab, .convA (.prem (hΓ c (.inl hab)))⟩
      · exact ⟨_, .prem hab, .convI (.convA hb)⟩
    · exact ⟨E c a, back (.convE (.prem hab)) hb, .convI (.convA ha)⟩
  cases h with
  | @chain a b h₁ h₂ =>
    rcases h₁.directBC with rfl | h₁
    · exact ⟨_, .prem (hΓ a (.inr h₂)), .prem h₂⟩
    · exact ⟨_, h₁, .prem h₂⟩
  | nonempty _ h₂ h₃ h₄ => exact one h₄ h₂ h₃
  | some h₁ h₂ h₃ h₄ =>
    rcases h₂ with h₂ | h₂ <;> rcases h₃ with h₃ | h₃
    · exact one h₄ h₂ h₃
    · exact ⟨_, both (.prem h₄) h₂ h₃, .prem h₁⟩
    · exact ⟨_, .convE (both (.prem h₄) h₂ h₃), .prem h₁⟩
    · exact one h₄ h₂ h₃

/-- **Completeness.** If `φ` follows from `Γ`, then `φ` has an indirect deduction from `Γ`, and
Barbara and Celarent suffice as syllogistic rules. The set `Γ` can be infinite. The assumption
is met if no sentence has twice the same term, and also if all identities `A a a` are premises. -/
theorem derivableBC_of_entails (h : Entails Set.univ Γ φ)
    (hΓ : ∀ a, E a a ∈ insert φ.contra Γ ∨ O a a ∈ insert φ.contra Γ →
      A a a ∈ insert φ.contra Γ) : DerivableBC Γ φ :=
  .inr ((entails_iff_clash.mp h).exists_directBC hΓ)

/-- The two terms of the sentence are different. -/
def Sentence.Distinct (φ : Sentence T) : Prop := φ.subj ≠ φ.pred

private theorem harmless_of_distinct (hΓ : ∀ ψ ∈ Γ, ψ.Distinct) (hφ : φ.Distinct) (a : T) :
    E a a ∈ insert φ.contra Γ ∨ O a a ∈ insert φ.contra Γ → A a a ∈ insert φ.contra Γ := by
  have : ∀ ψ ∈ insert φ.contra Γ, ψ.Distinct := Set.forall_mem_insert.mpr ⟨hφ, hΓ⟩
  exact fun h => absurd rfl (h.elim (this _) (this _))

/-- **Soundness and completeness** for premises and conclusions whose two terms are different. This
is the language of Corcoran's paper. -/
theorem derivable_iff_entails (hΓ : ∀ ψ ∈ Γ, ψ.Distinct) (hφ : φ.Distinct) :
    Derivable Γ φ ↔ Entails Set.univ Γ φ :=
  ⟨Derivable.sound, fun h => (derivableBC_of_entails h (harmless_of_distinct hΓ hφ)).derivable⟩

/-- **Reduction to the universal moods of the first figure.** Darii and Ferio can be left out. -/
theorem derivableBC_iff_derivable (hΓ : ∀ ψ ∈ Γ, ψ.Distinct) (hφ : φ.Distinct) :
    DerivableBC Γ φ ↔ Derivable Γ φ :=
  ⟨DerivableBC.derivable, fun h => derivableBC_of_entails h.sound (harmless_of_distinct hΓ hφ)⟩

/-- The identities: every `a` is `a`. -/
def identities (T : Type u) : Set (Sentence T) := Set.range fun a => A a a

/-- **Soundness and completeness** for all sentences and all sets of premises, if the identities
`A a a` are added as premises. -/
theorem derivable_identities_iff_entails :
    Derivable (Γ ∪ identities T) φ ↔ Entails Set.univ Γ φ := by
  constructor
  · intro h D m hm hΓ
    refine h.sound m hm fun ψ hψ => ?_
    rcases hψ with hψ | ⟨a, rfl⟩
    · exact hΓ ψ hψ
    · exact fun x hx => hx
  · intro h
    have hid (a : T) : A a a ∈ Γ ∪ identities T := .inr ⟨a, rfl⟩
    exact (derivableBC_of_entails (h.mono subset_rfl Set.subset_union_left)
      fun a _ => Set.mem_insert_of_mem _ (hid a)).derivable

/-- The assumption on the terms in `derivable_iff_entails` cannot be dropped: the identity is valid,
and it is not derivable without premises. -/
theorem not_derivable_identity (a : T) :
    Entails Set.univ ∅ (A a a) ∧ ¬ Derivable ∅ (A a a) := by
  refine ⟨fun _ _ _ _ _ hx => hx, ?_⟩
  -- from no premises nothing follows directly, and from `O a a` only `O a a`
  have key {Γ : Set (Sentence T)} (hΓ : Γ ⊆ {O a a}) {ψ : Sentence T} (h : Direct Γ ψ) :
      ψ = O a a := by
    induction h with
    | prem h => exact hΓ h
    | _ => simp_all
  rintro (h | ⟨ψ, h₁, h₂⟩)
  · simpa using key (Set.empty_subset _) h
  · have h₁ := key (by simp) h₁
    have h₂ := key (by simp) h₂
    simp [h₁] at h₂

/-! ### Nested indirect proofs -/

/-- The system with the rules of Smiley: Barbara, Celarent, the conversions of `E` and `A`, and
indirect proof, which can be used anywhere in a deduction. Contexts are sets, so that premises may
be left unused; in Smiley's own notion of deduction every premise is used. -/
inductive Proves : Set (Sentence T) → Sentence T → Prop
  /-- A premise. -/
  | prem {Γ : Set (Sentence T)} {φ : Sentence T} : φ ∈ Γ → Proves Γ φ
  /-- Barbara. -/
  | barbara {Γ : Set (Sentence T)} {s m p : T} : Proves Γ (A m p) → Proves Γ (A s m) →
      Proves Γ (A s p)
  /-- Celarent. -/
  | celarent {Γ : Set (Sentence T)} {s m p : T} : Proves Γ (E m p) → Proves Γ (A s m) →
      Proves Γ (E s p)
  /-- Simple conversion of `E`. -/
  | convE {Γ : Set (Sentence T)} {s p : T} : Proves Γ (E s p) → Proves Γ (E p s)
  /-- Conversion of `A`. -/
  | convA {Γ : Set (Sentence T)} {s p : T} : Proves Γ (A s p) → Proves Γ (I p s)
  /-- Indirect proof: `φ` holds if its contradictory leads to two contradictory sentences. -/
  | indirect {Γ : Set (Sentence T)} {φ ψ : Sentence T} : Proves (insert φ.contra Γ) ψ →
      Proves (insert φ.contra Γ) ψ.contra → Proves Γ φ

namespace Proves

/-- More premises prove more. -/
theorem mono (h : Proves Γ φ) (hΓ : Γ ⊆ Δ) : Proves Δ φ := by
  induction h generalizing Δ with
  | prem h => exact .prem (hΓ h)
  | barbara _ _ h₁ h₂ => exact .barbara (h₁ hΓ) (h₂ hΓ)
  | celarent _ _ h₁ h₂ => exact .celarent (h₁ hΓ) (h₂ hΓ)
  | convE _ h => exact .convE (h hΓ)
  | convA _ h => exact .convA (h hΓ)
  | indirect _ _ h₁ h₂ =>
    exact .indirect (h₁ (Set.insert_subset_insert hΓ)) (h₂ (Set.insert_subset_insert hΓ))

/-- The simple conversion of `I` is derived from that of `E`. -/
theorem convI (h : Proves Γ (I s p)) : Proves Γ (I p s) :=
  .indirect (.convE (.prem (Set.mem_insert _ _))) (h.mono (Set.subset_insert _ _))

/-- **Darii reduces to the universal moods.** Suppose no `s` is `p`. Then by Camestres (that is, by
Celarent and conversion) no `s` is `m`, against the minor premise. -/
theorem darii (h₁ : Proves Γ (A m p)) (h₂ : Proves Γ (I s m)) : Proves Γ (I s p) :=
  .indirect (ψ := E s m)
    (.convE (.celarent (.convE (.prem (Set.mem_insert _ _))) (h₁.mono (Set.subset_insert _ _))))
    (h₂.mono (Set.subset_insert _ _))

/-- **Ferio reduces to the universal moods.** Suppose every `s` is `p`. Then by Cesare (that is, by
conversion and Celarent) no `s` is `m`, against the minor premise. -/
theorem ferio (h₁ : Proves Γ (E m p)) (h₂ : Proves Γ (I s m)) : Proves Γ (O s p) :=
  .indirect (ψ := E s m)
    (.celarent (.convE (h₁.mono (Set.subset_insert _ _))) (.prem (Set.mem_insert _ _)))
    (h₂.mono (Set.subset_insert _ _))

/-- A direct deduction is a proof in the calculus with nested indirect proofs. -/
theorem of_direct (h : Direct Γ φ) : Proves Γ φ := by
  induction h with
  | prem h => exact .prem h
  | barbara _ _ h₁ h₂ => exact .barbara h₁ h₂
  | celarent _ _ h₁ h₂ => exact .celarent h₁ h₂
  | darii _ _ h₁ h₂ => exact .darii h₁ h₂
  | ferio _ _ h₁ h₂ => exact .ferio h₁ h₂
  | convE _ h => exact .convE h
  | convI _ h => exact .convI h
  | convA _ h => exact .convA h

/-- Every deduction in the sense of `Derivable` can be written with the rules of `Proves`. -/
theorem of_derivable (h : Derivable Γ φ) : Proves Γ φ :=
  h.elim of_direct fun ⟨_, h₁, h₂⟩ => .indirect (of_direct h₁) (of_direct h₂)

/-- Soundness of the calculus with nested indirect proofs, in a model without empty terms. -/
theorem holds (h : Proves Γ φ) {M : T → Set D} (hM : ∀ t, (M t).Nonempty)
    (hΓ : ∀ ψ ∈ Γ, Holds M ψ) : Holds M φ := by
  induction h with
  | prem h => exact hΓ _ h
  | barbara _ _ h₁ h₂ => exact fun x hx => h₁ hΓ x (h₂ hΓ x hx)
  | celarent _ _ h₁ h₂ => exact fun x hx => h₁ hΓ x (h₂ hΓ x hx)
  | convE _ h => exact (holds_E_comm M _ _).mp (h hΓ)
  | convA _ h => exact ⟨_, h hΓ _ (hM _).some_mem, (hM _).some_mem⟩
  | @indirect _ φ ψ _ _ h₁ h₂ =>
    by_contra hφ
    have hΓ' := Set.forall_mem_insert.mpr ⟨(holds_contra M φ).mpr hφ, hΓ⟩
    exact (holds_contra M ψ).mp (h₂ hΓ') (h₁ hΓ')

/-- **Soundness and completeness** of the system with nested indirect proofs. -/
theorem iff_entails (hΓ : ∀ ψ ∈ Γ, ψ.Distinct) (hφ : φ.Distinct) :
    Proves Γ φ ↔ Entails Set.univ Γ φ :=
  ⟨fun h _ _ hM => h.holds fun t => hM t (Set.mem_univ t),
    fun h => of_derivable ((derivable_iff_entails hΓ hφ).mpr h)⟩

end Proves

/-! ### What direct deductions cannot do -/

/-- Without `E` premises a direct deduction gives no new `O` sentence. -/
theorem Direct.mem_of_forall_E_notMem (hΓ : ∀ a b, E a b ∉ Γ) (h : Direct Γ (O s p)) :
    O s p ∈ Γ := by
  have key {ψ : Sentence T} (h : Direct Γ ψ) : ψ.form ≠ .E ∧ (ψ.form = .O → ψ ∈ Γ) := by
    induction h with
    | @prem φ h =>
      refine ⟨fun hE => hΓ φ.subj φ.pred ?_, fun _ => h⟩
      rwa [E, ← hE]
    | _ => simp_all
  exact (key h).2 rfl

/-- If a term `s` occurs in the premises only in `E` sentences, then no direct deduction gives a
sentence of another form with the subject `s`. -/
theorem Direct.form_of_only_E (hΓ : ∀ ψ ∈ Γ, ψ.subj = s ∨ ψ.pred = s → ψ.form = .E)
    (h : Direct Γ φ) (hφ : φ.subj = s) : φ.form = .E := by
  have key {ψ : Sentence T} (h : Direct Γ ψ) :
      (ψ.subj = s → ψ.form = .E) ∧ (ψ.pred = s → ψ.form = .E ∨ ψ.form = .O) := by
    induction h with
    | prem h => exact ⟨fun h' => hΓ _ h (.inl h'), fun h' => .inl (hΓ _ h (.inr h'))⟩
    | _ => simp_all
  exact (key h).1 hφ

/-- **Baroco needs an indirect proof**: every `p` is `m`, some `s` is not `m`, so some `s` is not
`p`. -/
theorem not_direct_baroco (h : m ≠ p) : ¬ Direct {A p m, O s m} (O s p) := fun h' =>
  absurd (h'.mem_of_forall_E_notMem (by simp)) (by simp [h.symm])

/-- **Bocardo needs an indirect proof**: some `m` is not `p`, every `m` is `s`, so some `s` is not
`p`. -/
theorem not_direct_bocardo (h : s ≠ m) : ¬ Direct {O m p, A m s} (O s p) := fun h' =>
  absurd (h'.mem_of_forall_E_notMem (by simp)) (by simp [h])

/-! ### The reading with import -/

/-- Direct deduction is sound for the reading with import, also if terms are empty. -/
theorem Direct.holdsImport (h : Direct Γ φ) {M : T → Set D} (hΓ : ∀ ψ ∈ Γ, HoldsImport M ψ) :
    HoldsImport M φ := by
  induction h with
  | prem h => exact hΓ _ h
  | barbara _ _ h₁ h₂ => exact ⟨h₂.1, fun x hx => h₁.2 x (h₂.2 x hx)⟩
  | celarent _ _ h₁ h₂ => exact fun x hx => h₁ x (h₂.2 x hx)
  | darii _ _ h₁ h₂ => exact h₂.imp fun x hx => ⟨hx.1, h₁.2 x hx.2⟩
  | ferio _ _ h₁ h₂ => exact fun _ => h₂.imp fun x hx => ⟨hx.1, h₁ x hx.2⟩
  | convE _ h => exact fun x hx hx' => h x hx' hx
  | convI _ h => exact h.imp fun x hx => ⟨hx.2, hx.1⟩
  | convA _ h => exact h.1.imp fun x hx => ⟨h.2 x hx, hx⟩

/-- The calculus is also sound for the reading in which `A` says that its subject is not empty.
Here the terms may be empty. -/
theorem Derivable.soundImport (h : Derivable Γ φ) : EntailsImport Γ φ := by
  intro D M hΓ
  rcases h with h | ⟨ψ, h₁, h₂⟩
  · exact h.holdsImport hΓ
  · by_contra hφ
    have hΓ' := Set.forall_mem_insert.mpr ⟨(holdsImport_contra M φ).mpr hφ, hΓ⟩
    exact (holdsImport_contra M ψ).mp (h₂.holdsImport hΓ') (h₁.holdsImport hΓ')

/-- **Two ways to have import.** For sentences with distinct terms, the same consequences hold if
all terms are assumed not to be empty, and if instead `A` is read as saying that its subject is not
empty. -/
theorem entailsImport_iff_entails (hΓ : ∀ ψ ∈ Γ, ψ.Distinct) (hφ : φ.Distinct) :
    EntailsImport Γ φ ↔ Entails Set.univ Γ φ := by
  refine ⟨fun h D M hM hψ => ?_, fun h => ((derivable_iff_entails hΓ hφ).mpr h).soundImport⟩
  have hM t := hM t (Set.mem_univ t)
  exact (holdsImport_iff_holds (hM _)).mp <|
    h M fun ψ hψ' => (holdsImport_iff_holds (hM _)).mpr (hψ ψ hψ')

end Syllogistic
