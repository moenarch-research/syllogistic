/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Syllogistic.Calculus
public import Syllogistic.Mood

/-!
# Reduction and rejection of moods

Aristotle proves the valid moods by reducing them to the first figure, and shows by examples that
the others are not valid. Both halves are done here inside a calculus.

**Reduction.** Of the 24 valid moods, 20 have a direct deduction: one that uses only the four
perfect moods and the three conversions, which are the rules of `Direct`. The other four are Baroco
and Bocardo, and the two weakened moods Camestros and Camenos. They need an indirect proof. For the
weakened two this depends on the choice of rules: with a rule that leads from `E s p` to `O s p`
they would be direct.

**Rejection.** Łukasiewicz gives rules by which the invalid moods are rejected inside the system.
Two forms are rejected as axioms, both in the second figure: `A p m, A s m` does not give `I s p`,
and `E p m, E s m` does not give `I s p`. Rejection is passed on backwards along deductions
("detachment") and backwards along substitutions. Łukasiewicz works with formulas of propositional
logic whose atoms are categorical sentences. Here the rules are stated for inferences `Γ ⊢ φ`.

## Main statements

* `Mood.direct_iff`: which moods have a direct deduction by the rules of `Direct`.
* `Mood.derivableBC_iff_valid`: every valid mood reduces to Barbara and Celarent.
* `Proves.baroco`, `Proves.bocardo`: Aristotle's indirect proofs.
* `Rejected.not_entails`: what is rejected does not follow.
* `Mood.rejected_iff_not_valid`: all 232 invalid moods are rejected, and no valid one is.

## References

* R. Smith, *Aristotle's Logic*, Stanford Encyclopedia of Philosophy
* J. Łukasiewicz, *Aristotle's Syllogistic from the Standpoint of Modern Formal Logic*, 1951
* P. Simons, *Jan Łukasiewicz*, Stanford Encyclopedia of Philosophy
-/

@[expose] public section

universe u

namespace Syllogistic

open Sentence

variable {T : Type u} {Γ Δ : Set (Sentence T)} {φ ψ : Sentence T} {s m p : T}

/-! ### Direct reductions

The theorems have the medieval names of the moods. For the moods that are not weakened, the initial
letter is that of the perfect mood that is used. The weakened Celaront and Cesaro are reduced to
Ferio here.
-/

namespace Direct

/-! First figure, weakened -/

/-- Barbari: every `m` is `p`, every `s` is `m`, so some `s` is `p`. -/
theorem barbari (h₁ : Direct Γ (A m p)) (h₂ : Direct Γ (A s m)) : Direct Γ (I s p) :=
  .convI (.convA (.barbara h₁ h₂))

/-- Celaront: no `m` is `p`, every `s` is `m`, so some `s` is not `p`. -/
theorem celaront (h₁ : Direct Γ (E m p)) (h₂ : Direct Γ (A s m)) : Direct Γ (O s p) :=
  .ferio h₁ (.convI (.convA h₂))

/-! Second figure -/

/-- Cesare: no `p` is `m`, every `s` is `m`, so no `s` is `p`. -/
theorem cesare (h₁ : Direct Γ (E p m)) (h₂ : Direct Γ (A s m)) : Direct Γ (E s p) :=
  .celarent (.convE h₁) h₂

/-- Camestres: every `p` is `m`, no `s` is `m`, so no `s` is `p`. -/
theorem camestres (h₁ : Direct Γ (A p m)) (h₂ : Direct Γ (E s m)) : Direct Γ (E s p) :=
  .convE (.celarent (.convE h₂) h₁)

/-- Festino: no `p` is `m`, some `s` is `m`, so some `s` is not `p`. -/
theorem festino (h₁ : Direct Γ (E p m)) (h₂ : Direct Γ (I s m)) : Direct Γ (O s p) :=
  .ferio (.convE h₁) h₂

/-- Cesaro: no `p` is `m`, every `s` is `m`, so some `s` is not `p`. -/
theorem cesaro (h₁ : Direct Γ (E p m)) (h₂ : Direct Γ (A s m)) : Direct Γ (O s p) :=
  .festino h₁ (.convI (.convA h₂))

/-! Third figure -/

/-- Darapti: every `m` is `p`, every `m` is `s`, so some `s` is `p`. -/
theorem darapti (h₁ : Direct Γ (A m p)) (h₂ : Direct Γ (A m s)) : Direct Γ (I s p) :=
  .darii h₁ (.convA h₂)

/-- Felapton: no `m` is `p`, every `m` is `s`, so some `s` is not `p`. -/
theorem felapton (h₁ : Direct Γ (E m p)) (h₂ : Direct Γ (A m s)) : Direct Γ (O s p) :=
  .ferio h₁ (.convA h₂)

/-- Disamis: some `m` is `p`, every `m` is `s`, so some `s` is `p`. -/
theorem disamis (h₁ : Direct Γ (I m p)) (h₂ : Direct Γ (A m s)) : Direct Γ (I s p) :=
  .convI (.darii h₂ (.convI h₁))

/-- Datisi: every `m` is `p`, some `m` is `s`, so some `s` is `p`. -/
theorem datisi (h₁ : Direct Γ (A m p)) (h₂ : Direct Γ (I m s)) : Direct Γ (I s p) :=
  .darii h₁ (.convI h₂)

/-- Ferison: no `m` is `p`, some `m` is `s`, so some `s` is not `p`. -/
theorem ferison (h₁ : Direct Γ (E m p)) (h₂ : Direct Γ (I m s)) : Direct Γ (O s p) :=
  .ferio h₁ (.convI h₂)

/-! Fourth figure -/

/-- Bamalip: every `p` is `m`, every `m` is `s`, so some `s` is `p`. -/
theorem bamalip (h₁ : Direct Γ (A p m)) (h₂ : Direct Γ (A m s)) : Direct Γ (I s p) :=
  .convA (.barbara h₂ h₁)

/-- Camenes: every `p` is `m`, no `m` is `s`, so no `s` is `p`. -/
theorem camenes (h₁ : Direct Γ (A p m)) (h₂ : Direct Γ (E m s)) : Direct Γ (E s p) :=
  .convE (.celarent h₂ h₁)

/-- Dimaris: some `p` is `m`, every `m` is `s`, so some `s` is `p`. -/
theorem dimaris (h₁ : Direct Γ (I p m)) (h₂ : Direct Γ (A m s)) : Direct Γ (I s p) :=
  .convI (.darii h₂ h₁)

/-- Fesapo: no `p` is `m`, every `m` is `s`, so some `s` is not `p`. -/
theorem fesapo (h₁ : Direct Γ (E p m)) (h₂ : Direct Γ (A m s)) : Direct Γ (O s p) :=
  .ferio (.convE h₁) (.convA h₂)

/-- Fresison: no `p` is `m`, some `m` is `s`, so some `s` is not `p`. -/
theorem fresison (h₁ : Direct Γ (E p m)) (h₂ : Direct Γ (I m s)) : Direct Γ (O s p) :=
  .ferio (.convE h₁) (.convI h₂)

end Direct

/-! ### Indirect reductions -/

namespace Proves

/-- **Baroco**, as Aristotle proves it. Suppose every `s` is `p`. Every `p` is `m`, so by Barbara
every `s` is `m`, against the minor premise. -/
theorem baroco (h₁ : Proves Γ (A p m)) (h₂ : Proves Γ (O s m)) : Proves Γ (O s p) :=
  .indirect (.barbara (h₁.mono (Set.subset_insert _ _)) (.prem (Set.mem_insert _ _)))
    (h₂.mono (Set.subset_insert _ _))

/-- **Bocardo**, as Aristotle proves it. Suppose every `s` is `p`. Every `m` is `s`, so by Barbara
every `m` is `p`, against the major premise. -/
theorem bocardo (h₁ : Proves Γ (O m p)) (h₂ : Proves Γ (A m s)) : Proves Γ (O s p) :=
  .indirect (.barbara (.prem (Set.mem_insert _ _)) (h₂.mono (Set.subset_insert _ _)))
    (h₁.mono (Set.subset_insert _ _))

/-- Subalternation of negative sentences: suppose every `s` is `p`; then some `p` is `s`, but no `p`
is `s`. -/
theorem subalternation_E_O (h : Proves Γ (E s p)) : Proves Γ (O s p) :=
  .indirect (.convE (h.mono (Set.subset_insert _ _))) (.convA (.prem (Set.mem_insert _ _)))

/-- Camestros: every `p` is `m`, no `s` is `m`, so some `s` is not `p`. -/
theorem camestros (h₁ : Proves Γ (A p m)) (h₂ : Proves Γ (E s m)) : Proves Γ (O s p) :=
  .subalternation_E_O (.convE (.celarent (.convE h₂) h₁))

/-- Camenos: every `p` is `m`, no `m` is `s`, so some `s` is not `p`. -/
theorem camenos (h₁ : Proves Γ (A p m)) (h₂ : Proves Γ (E m s)) : Proves Γ (O s p) :=
  .subalternation_E_O (.convE (.celarent h₂ h₁))

end Proves

namespace Mood

/-- The terms of each premise of a mood are different. -/
theorem distinct_premises (σ : Mood) : ∀ ψ ∈ σ.premises, ψ.Distinct := by
  obtain ⟨k, l, n, _ | _⟩ := σ <;>
    simp [premises, majorPremise, minorPremise, Sentence.Distinct]

/-- The terms of the conclusion of a mood are different. -/
theorem distinct_conclusion (σ : Mood) : σ.conclusion.Distinct := by
  simp [conclusion, Sentence.Distinct]

/-- **All moods reduce to the universal moods of the first figure**: a mood is valid iff its
conclusion is derivable from its premises by Barbara, Celarent, conversion and at most one indirect
step. -/
theorem derivableBC_iff_valid (σ : Mood) : DerivableBC σ.premises σ.conclusion ↔ σ.Valid :=
  (derivableBC_iff_derivable σ.distinct_premises σ.distinct_conclusion).trans
    (derivable_iff_entails σ.distinct_premises σ.distinct_conclusion)

/-- The valid moods without a direct deduction. -/
def indirect : List Mood :=
  [⟨.A, .O, .O, .second⟩, -- Baroco
   ⟨.O, .A, .O, .third⟩,  -- Bocardo
   ⟨.A, .E, .O, .second⟩, -- Camestros
   ⟨.A, .E, .O, .fourth⟩] -- Camenos

/-- **Where indirect proof is needed.** A mood has a direct deduction from the perfect moods by
conversion iff it is valid and not one of Baroco, Bocardo, Camestros and Camenos. This is about the
rules of `Direct`. A rule that leads from `E s p` to `O s p` would make the last two direct. -/
theorem direct_iff (σ : Mood) :
    Direct σ.premises σ.conclusion ↔ σ.Valid ∧ σ ∉ indirect := by
  constructor
  · refine fun h => ⟨Derivable.sound (.inl h), fun hσ => ?_⟩
    simp only [indirect, List.mem_cons, List.not_mem_nil, or_false] at hσ
    rcases hσ with rfl | rfl | rfl | rfl
    · exact not_direct_baroco (by simp) h
    · exact not_direct_bocardo (by simp) h
    all_goals
      exact absurd (h.form_of_only_E (s := .S) (by simp [premises, majorPremise, minorPremise]) rfl)
        (by simp [conclusion])
  · rw [valid_iff_mem_traditional]
    rintro ⟨h, h'⟩
    have h₁ : Direct σ.premises σ.majorPremise := .prem (by simp [premises])
    have h₂ : Direct σ.premises σ.minorPremise := .prem (by simp [premises])
    simp only [traditional, modern, existential, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .barbara h₁ h₂
    · exact .celarent h₁ h₂
    · exact .darii h₁ h₂
    · exact .ferio h₁ h₂
    · exact .cesare h₁ h₂
    · exact .camestres h₁ h₂
    · exact .festino h₁ h₂
    · simp [indirect] at h'
    · exact .disamis h₁ h₂
    · exact .datisi h₁ h₂
    · simp [indirect] at h'
    · exact .ferison h₁ h₂
    · exact .camenes h₁ h₂
    · exact .dimaris h₁ h₂
    · exact .fresison h₁ h₂
    · exact .barbari h₁ h₂
    · exact .celaront h₁ h₂
    · exact .cesaro h₁ h₂
    · simp [indirect] at h'
    · simp [indirect] at h'
    · exact .darapti h₁ h₂
    · exact .felapton h₁ h₂
    · exact .bamalip h₁ h₂
    · exact .fesapo h₁ h₂

end Mood

/-! ### Rejection -/

/-- Łukasiewicz's rules of rejection, for inferences. `Rejected Γ φ` says that the step from the
premises `Γ` to `φ` is rejected. -/
inductive Rejected : Set (Sentence T) → Sentence T → Prop
  /-- First axiom: from `A p m` and `A s m` one may not infer `I s p`. -/
  | affirmative {s m p : T} : s ≠ m → m ≠ p → s ≠ p → Rejected {A p m, A s m} (I s p)
  /-- Second axiom: from `E p m` and `E s m` one may not infer `I s p`. -/
  | negative {s m p : T} : s ≠ m → m ≠ p → s ≠ p → Rejected {E p m, E s m} (I s p)
  /-- Detachment: if the inference from `Γ` to `φ` would provably lead to the rejected inference
  from `Δ` to `ψ`, it is rejected. In propositional logic, "if `Γ` implies `φ` then `Δ` implies `ψ`"
  is a theorem if `Δ` with the contradictory of `ψ` proves all of `Γ` and the contradictory of
  `φ`. -/
  | detach {Γ Δ : Set (Sentence T)} {φ ψ : Sentence T} : Rejected Δ ψ →
      (∀ χ ∈ insert φ.contra Γ, Derivable (insert ψ.contra Δ ∪ identities T) χ) → Rejected Γ φ
  /-- Substitution: if a substitution instance is rejected, so is the inference itself. -/
  | subst {Γ : Set (Sentence T)} {φ : Sentence T} (f : T → T) :
      Rejected (Sentence.map f '' Γ) (φ.map f) → Rejected Γ φ

/-- **Rejection is sound**: if an inference is rejected, its conclusion does not follow. -/
theorem Rejected.not_entails (h : Rejected Γ φ) : ¬ Entails Set.univ Γ φ := by
  classical
  induction h with
  | @affirmative s m p h₁ h₂ h₃ =>
    rw [entails_iff_not_satisfiable, not_not]
    refine ⟨ULift Bool, fun t => if t = s then {⟨true⟩} else if t = p then {⟨false⟩} else Set.univ,
      fun t _ => ?_, ?_⟩
    · dsimp only; split_ifs <;> simp
    · simp [Holds, contra, Form.contra, h₁.symm, h₂, h₃.symm]
  | @negative s m p h₁ h₂ h₃ =>
    rw [entails_iff_not_satisfiable, not_not]
    exact ⟨T, fun t => {t}, by simp, by
      simp [Holds, contra, Form.contra, h₁, h₂.symm, h₃]⟩
  | detach _ h ih =>
    refine fun h' => ih (entails_iff_not_satisfiable.mpr fun ⟨D, M, hM, hΔ⟩ => ?_)
    have hΓ : ∀ χ ∈ insert _ _, Holds M χ := fun χ hχ => (h χ hχ).sound M hM fun θ hθ => by
      rcases hθ with hθ | ⟨a, rfl⟩
      · exact hΔ θ hθ
      · exact fun x hx => hx
    rw [Set.forall_mem_insert] at hΓ
    exact (holds_contra M _).mp hΓ.1 (h' M hM hΓ.2)
  | subst f _ ih =>
    refine fun h => ih ((h.map f).mono (Set.subset_univ _) subset_rfl)

namespace Mood

/-- The premises of the first rejected axiom, with the contradictory of its conclusion, have as
consequences all sentences that are true in the model `overlap`. -/
theorem entails_of_holds_overlap : ∀ (k : Form) (a b : Role), Holds overlap ⟨k, a, b⟩ →
    Entails Set.univ {ψ | ψ ∈ [E .S .P, A .P .M, A .S .M]} ⟨k, a, b⟩ := by
  decide +kernel

/-- The same for the second rejected axiom and the model `apart`. -/
theorem entails_of_holds_apart : ∀ (k : Form) (a b : Role), Holds apart ⟨k, a, b⟩ →
    Entails Set.univ {ψ | ψ ∈ [E .S .P, E .P .M, E .S .M]} ⟨k, a, b⟩ := by
  decide +kernel

/-- **All invalid moods are rejected.** By the two axioms, detachment and substitution, exactly the
moods are rejected that are not valid in traditional syllogistic. These are 232. -/
theorem rejected_iff_not_valid (σ : Mood) :
    Rejected σ.premises σ.conclusion ↔ ¬ σ.Valid := by
  refine ⟨Rejected.not_entails, fun h => ?_⟩
  -- a mood that fails in a model `m` after the substitution `f` can be led back to an axiom from
  -- which everything follows that is true in `m`
  have step {m : Role → Set (Fin 3)} {f : Role → Role} {Δ : Set (Sentence Role)}
      {ψ : Sentence Role} (hm : ∀ k a b, Holds m ⟨k, a, b⟩ →
        Entails Set.univ (insert ψ.contra Δ) ⟨k, a, b⟩)
      (hΔ : Rejected Δ ψ) (h : ¬ σ.HoldsIn (m ∘ f)) : Rejected σ.premises σ.conclusion := by
    refine .subst f (.detach hΔ fun χ hχ => derivable_identities_iff_entails.mpr (hm _ _ _ ?_))
    simp only [HoldsIn, ← holds_map, Classical.not_imp] at h
    obtain ⟨h₁, h₂, h₃⟩ := h
    simp only [premises, Set.image_pair, Set.mem_insert_iff, Set.mem_singleton_iff] at hχ
    rcases hχ with rfl | rfl | rfl
    exacts [(holds_contra _ _).mpr h₃, h₁, h₂]
  obtain ⟨a, b, c, h | h⟩ := exists_countermodel σ (mt (valid_iff_mem_traditional σ).mpr h)
  · refine step (fun k a b hk => (entails_of_holds_overlap k a b hk).mono subset_rfl ?_)
      (.affirmative (s := .S) (m := .M) (p := .P) (by decide) (by decide) (by decide)) h
    simp [Set.subset_def]
  · refine step (fun k a b hk => (entails_of_holds_apart k a b hk).mono subset_rfl ?_)
      (.negative (s := .S) (m := .M) (p := .P) (by decide) (by decide) (by decide)) h
    simp [Set.subset_def]

/-- There are 232 invalid moods. -/
theorem card_not_valid : Fintype.card {σ : Mood // ¬ σ.Valid} = 232 := by
  rw [Fintype.card_subtype_compl, card_mood, card_valid]

end Mood

end Syllogistic
