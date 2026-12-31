/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Syllogistic.Basic
public import Mathlib.Data.List.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Logic.Relation

/-!
# When sentences are consistent, and how to decide consequence

A set of categorical sentences is inconsistent only for a simple reason. Three patterns, all built
from chains `A a₁ a₂, A a₂ a₃, …`, cover all cases (`Clash`). If none of them occurs, a model can be
written down (`canonical`). This is the argument of Smiley's 1973 paper, extended to an arbitrary
set `N` of terms that are assumed not to be empty.

## Main statements

* `satisfiable_iff_not_clash`: a set of sentences is satisfiable iff it contains no clash.
* `entails_iff_clash`: `φ` follows from `Γ` iff `Γ` with the contradictory of `φ` contains a clash.
* `Entails.holds`: consequence does not depend on the universe of the models.
* `entails_iff_exists_finite`: consequence is compact.
* `Entails.decidable`: consequence from a finite list of premises is decidable, by a function that
  runs inside Lean's kernel.

## References

* T. J. Smiley, *What is a syllogism?*, Journal of Philosophical Logic 2, 1973
-/

@[expose] public section

universe u v w

namespace Syllogistic

open Sentence Relation

variable {T : Type u} {D : Type w} {N : Set T} {Γ Δ : Set (Sentence T)} {φ : Sentence T}

/-! ### Chains -/

/-- There is a chain `A a a₁, A a₁ a₂, …, A aₙ b` in `Γ`. The empty chain links each term with
itself. -/
def Chain (Γ : Set (Sentence T)) : T → T → Prop := ReflTransGen fun a b => A a b ∈ Γ

theorem Chain.mono (h : Γ ⊆ Δ) {a b : T} (hab : Chain Γ a b) : Chain Δ a b :=
  ReflTransGen.mono (fun _ _ h' => h h') _ _ hab

/-- A chain gives an inclusion in every model of `Γ`. -/
theorem Chain.subset {m : T → Set D} (hm : ∀ ψ ∈ Γ, Holds m ψ) {a b : T} (h : Chain Γ a b) :
    m a ⊆ m b := by
  induction h with
  | refl => exact subset_rfl
  | tail _ h ih => exact ih.trans (hm _ h)

/-- A chain that is not empty starts with the subject of a premise. -/
theorem Chain.eq_or_exists {a b : T} (h : Chain Γ a b) : a = b ∨ ∃ c, A a c ∈ Γ :=
  (ReflTransGen.cases_head h).imp id fun ⟨c, h, _⟩ => ⟨c, h⟩

/-! ### Clashes -/

/-- The three ways in which sentences can contradict each other, if the terms in `N` are not
empty. -/
inductive Clash (N : Set T) (Γ : Set (Sentence T)) : Prop
  /-- A chain from `a` to `b`, against `O a b`. -/
  | chain {a b : T} : Chain Γ a b → O a b ∈ Γ → Clash N Γ
  /-- Chains from `c` to `a` and to `b`, against `E a b`, where `c` is not empty: either by
  assumption, or because a premise `O c d` says so. -/
  | nonempty {a b c : T} : (c ∈ N ∨ ∃ d, O c d ∈ Γ) → Chain Γ c a → Chain Γ c b → E a b ∈ Γ →
      Clash N Γ
  /-- `I c d`, with chains from `c` or `d` to `a` and to `b`, against `E a b`. -/
  | some {a b c d : T} : I c d ∈ Γ → (Chain Γ c a ∨ Chain Γ d a) → (Chain Γ c b ∨ Chain Γ d b) →
      E a b ∈ Γ → Clash N Γ

/-- A clash remains if premises or non-empty terms are added. -/
theorem Clash.mono {N' : Set T} (h : Clash N Γ) (hN : N ⊆ N') (hΓ : Γ ⊆ Δ) : Clash N' Δ := by
  cases h with
  | chain h₁ h₂ => exact .chain (h₁.mono hΓ) (hΓ h₂)
  | nonempty h₁ h₂ h₃ h₄ =>
    exact .nonempty (h₁.imp (@hN _) fun ⟨d, h⟩ => ⟨d, hΓ h⟩) (h₂.mono hΓ) (h₃.mono hΓ) (hΓ h₄)
  | some h₁ h₂ h₃ h₄ =>
    exact .some (hΓ h₁) (h₂.imp (.mono hΓ) (.mono hΓ)) (h₃.imp (.mono hΓ) (.mono hΓ)) (hΓ h₄)

/-- Sentences with a clash are not all true, in a model of any universe. -/
theorem Clash.not_holds (h : Clash N Γ) (m : T → Set D) (hN : ∀ t ∈ N, (m t).Nonempty) :
    ¬ ∀ ψ ∈ Γ, Holds m ψ := by
  intro hm
  cases h with
  | chain h₁ h₂ =>
    obtain ⟨x, hx, hx'⟩ := hm _ h₂
    exact hx' (h₁.subset hm hx)
  | nonempty h₁ h₂ h₃ h₄ =>
    obtain ⟨x, hx⟩ : (m _).Nonempty :=
      h₁.elim (hN _) fun ⟨d, h⟩ => let ⟨x, hx, _⟩ := hm _ h; ⟨x, hx⟩
    exact hm _ h₄ x (h₂.subset hm hx) (h₃.subset hm hx)
  | some h₁ h₂ h₃ h₄ =>
    obtain ⟨x, hc, hd⟩ := hm _ h₁
    exact hm _ h₄ x (h₂.elim (·.subset hm hc) (·.subset hm hd))
      (h₃.elim (·.subset hm hc) (·.subset hm hd))

/-- The canonical model of `Γ`. It has one point for each term `c` that must not be empty; this
point falls under all terms that a chain reaches from `c`. And it has one point for each premise
`I c d`, which falls under all terms that a chain reaches from `c` or from `d`. -/
def canonical (N : Set T) (Γ : Set (Sentence T)) (a : T) : Set (T ⊕ T × T) :=
  {x | x.elim (fun c => (c ∈ N ∨ ∃ d, O c d ∈ Γ) ∧ Chain Γ c a)
    fun y => I y.1 y.2 ∈ Γ ∧ (Chain Γ y.1 a ∨ Chain Γ y.2 a)}

@[simp]
theorem inl_mem_canonical {a c : T} :
    Sum.inl c ∈ canonical N Γ a ↔ (c ∈ N ∨ ∃ d, O c d ∈ Γ) ∧ Chain Γ c a := Iff.rfl

@[simp]
theorem inr_mem_canonical {a c d : T} :
    Sum.inr (c, d) ∈ canonical N Γ a ↔ I c d ∈ Γ ∧ (Chain Γ c a ∨ Chain Γ d a) := Iff.rfl

theorem nonempty_canonical {t : T} (ht : t ∈ N) : (canonical N Γ t).Nonempty :=
  ⟨.inl t, .inl ht, .refl⟩

/-- If there is no clash, the canonical model makes all sentences true. -/
theorem holds_canonical (h : ¬ Clash N Γ) : ∀ ψ ∈ Γ, Holds (canonical N Γ) ψ := by
  rintro ⟨_ | _, a, b⟩ hψ
  · rintro (c | ⟨c, d⟩)
    · exact fun ⟨h₁, h₂⟩ => ⟨h₁, h₂.tail hψ⟩
    · exact fun ⟨h₁, h₂⟩ => ⟨h₁, h₂.imp (·.tail hψ) (·.tail hψ)⟩
  · rintro (c | ⟨c, d⟩)
    · exact fun ⟨h₁, h₂⟩ ⟨_, h₃⟩ => h (.nonempty h₁ h₂ h₃ hψ)
    · exact fun ⟨h₁, h₂⟩ ⟨_, h₃⟩ => h (.some h₁ h₂ h₃ hψ)
  · exact ⟨.inr (a, b), ⟨hψ, .inl .refl⟩, hψ, .inr .refl⟩
  · exact ⟨.inl a, ⟨.inr ⟨b, hψ⟩, .refl⟩, fun ⟨_, h'⟩ => h (.chain h' hψ)⟩

/-- **Consistency.** Categorical sentences can be true together iff none of the three clashes
occurs. -/
theorem satisfiable_iff_not_clash : Satisfiable N Γ ↔ ¬ Clash N Γ :=
  ⟨fun ⟨_, m, hN, hm⟩ h => h.not_holds m hN hm,
    fun h => ⟨_, canonical N Γ, fun _ => nonempty_canonical, holds_canonical h⟩⟩

/-- A sentence follows iff its contradictory gives a clash with the premises. -/
theorem entails_iff_clash : Entails N Γ φ ↔ Clash N (insert φ.contra Γ) := by
  rw [entails_iff_not_satisfiable, satisfiable_iff_not_clash, not_not]

/-- `Entails` speaks about models in the universe of the terms. The consequence then holds in the
models of every universe. -/
theorem Entails.holds (h : Entails N Γ φ) (m : T → Set D) (hN : ∀ t ∈ N, (m t).Nonempty)
    (hm : ∀ ψ ∈ Γ, Holds m ψ) : Holds m φ := by
  by_contra hφ
  exact (entails_iff_clash.mp h).not_holds m hN
    (Set.forall_mem_insert.mpr ⟨(holds_contra m φ).mpr hφ, hm⟩)

/-! ### Compactness -/

/-- A chain uses finitely many premises. -/
theorem Chain.exists_finite {a b : T} (h : Chain Γ a b) :
    ∃ Δ ⊆ Γ, Δ.Finite ∧ Chain Δ a b := by
  induction h with
  | refl => exact ⟨∅, Set.empty_subset _, Set.finite_empty, .refl⟩
  | tail _ h ih =>
    obtain ⟨Δ, h₁, h₂, h₃⟩ := ih
    exact ⟨insert _ Δ, Set.insert_subset h h₁, h₂.insert _,
      (h₃.mono (Set.subset_insert _ _)).tail (Set.mem_insert _ _)⟩

/-- A clash uses only finitely many sentences. -/
theorem Clash.exists_finite (h : Clash N Γ) : ∃ Δ ⊆ Γ, Δ.Finite ∧ Clash N Δ := by
  have either {c d a : T} (h : Chain Γ c a ∨ Chain Γ d a) :
      ∃ Δ ⊆ Γ, Δ.Finite ∧ (Chain Δ c a ∨ Chain Δ d a) := by
    rcases h with h | h <;> obtain ⟨Δ, h₁, h₂, h₃⟩ := h.exists_finite
    · exact ⟨Δ, h₁, h₂, .inl h₃⟩
    · exact ⟨Δ, h₁, h₂, .inr h₃⟩
  cases h with
  | chain h₁ h₂ =>
    obtain ⟨Δ, i₁, i₂, i₃⟩ := h₁.exists_finite
    exact ⟨insert _ Δ, Set.insert_subset h₂ i₁, i₂.insert _,
      .chain (i₃.mono (Set.subset_insert _ _)) (Set.mem_insert _ _)⟩
  | @nonempty a b c h₁ h₂ h₃ h₄ =>
    obtain ⟨Δ, i₁, i₂, i₃⟩ := h₂.exists_finite
    obtain ⟨Δ', j₁, j₂, j₃⟩ := h₃.exists_finite
    have base : ∃ Θ ⊆ Γ, Θ.Finite ∧ (c ∈ N ∨ ∃ d, O c d ∈ Θ) := by
      rcases h₁ with h | ⟨d, h⟩
      · exact ⟨∅, Set.empty_subset _, Set.finite_empty, .inl h⟩
      · exact ⟨{O c d}, by simpa using h, Set.finite_singleton _, .inr ⟨d, rfl⟩⟩
    obtain ⟨Θ, k₁, k₂, k₃⟩ := base
    refine ⟨insert (E a b) (Θ ∪ (Δ ∪ Δ')), Set.insert_subset h₄ (by simp [*]),
      (k₂.union (i₂.union j₂)).insert _, .nonempty (a := a) (b := b) (c := c) ?_
      (i₃.mono (by grind)) (j₃.mono (by grind)) (by simp)⟩
    exact k₃.imp id fun ⟨d, h⟩ => ⟨d, by simp [h]⟩
  | @some a b c d h₁ h₂ h₃ h₄ =>
    obtain ⟨Δ, i₁, i₂, i₃⟩ := either h₂
    obtain ⟨Δ', j₁, j₂, j₃⟩ := either h₃
    exact ⟨insert (I c d) (insert (E a b) (Δ ∪ Δ')),
      Set.insert_subset h₁ (Set.insert_subset h₄ (by simp [*])),
      ((i₂.union j₂).insert _).insert _, .some (Set.mem_insert _ _)
      (i₃.imp (.mono (by grind)) (.mono (by grind)))
      (j₃.imp (.mono (by grind)) (.mono (by grind))) (by simp)⟩

/-- **Compactness.** What follows from a set of premises follows from finitely many of them. -/
theorem entails_iff_exists_finite : Entails N Γ φ ↔ ∃ Δ ⊆ Γ, Δ.Finite ∧ Entails N Δ φ := by
  refine ⟨fun h => ?_, fun ⟨Δ, h₁, _, h₂⟩ => h₂.mono subset_rfl h₁⟩
  obtain ⟨Δ, h₁, h₂, h₃⟩ := (entails_iff_clash.mp h).exists_finite
  exact ⟨Δ \ {φ.contra}, by grind, h₂.sdiff, entails_iff_clash.mpr
    (h₃.mono subset_rfl fun ψ hψ => by grind)⟩

/-! ### A decision procedure -/

section Decide

variable [DecidableEq T]

/-- Is there a chain from `a` to `b` in the list? A new premise `A x y` gives a new chain only if
there are chains from `a` to `x` and from `y` to `b` already. -/
def hasChain : List (Sentence T) → T → T → Bool
  | [], a, b => a = b
  | ⟨.A, x, y⟩ :: Γ, a, b => hasChain Γ a b || (hasChain Γ a x && hasChain Γ y b)
  | ⟨_, _, _⟩ :: Γ, a, b => hasChain Γ a b

/-- The search for chains is correct. -/
theorem hasChain_iff (Γ : List (Sentence T)) (a b : T) :
    hasChain Γ a b ↔ Chain {ψ | ψ ∈ Γ} a b := by
  induction Γ generalizing a b with
  | nil =>
    simp only [hasChain, decide_eq_true_eq]
    refine ⟨fun h => h ▸ .refl, fun h => ?_⟩
    cases h with
    | refl => rfl
    | tail _ h => simp at h
  | cons ψ Γ ih =>
    have weaken {a b : T} (h : Chain {ψ | ψ ∈ Γ} a b) : Chain {χ | χ ∈ ψ :: Γ} a b :=
      h.mono fun χ hχ => List.mem_cons_of_mem _ hχ
    have other (hψ : ∀ x y, ψ ≠ A x y) :
        Chain {ψ | ψ ∈ Γ} a b ↔ Chain {χ | χ ∈ ψ :: Γ} a b :=
      ⟨weaken, ReflTransGen.mono (fun x y h =>
        (List.mem_cons.mp h).resolve_left fun h => hψ x y h.symm) _ _⟩
    obtain ⟨_ | _, x, y⟩ := ψ
    · simp only [hasChain, Bool.or_eq_true, Bool.and_eq_true, ih]
      constructor
      · rintro (h | ⟨h₁, h₂⟩)
        · exact weaken h
        · exact ((weaken h₁).tail List.mem_cons_self).trans (weaken h₂)
      · intro h
        clear other
        induction h with
        | refl => exact .inl .refl
        | @tail c d _ h ih' =>
          rcases List.mem_cons.mp h with h | h
          · obtain ⟨rfl, rfl⟩ : c = x ∧ d = y := by simpa using h
            exact .inr ⟨ih'.elim id And.left, .refl⟩
          · exact ih'.imp (·.tail h) fun ⟨h₁, h₂⟩ => ⟨h₁, h₂.tail h⟩
    all_goals exact (ih a b).trans (other (by simp))

/-- Search a list of sentences for a clash. -/
def hasClash (N : T → Bool) (Γ : List (Sentence T)) : Bool :=
  Γ.any fun ψ => match ψ with
    | ⟨.O, a, b⟩ => hasChain Γ a b
    | ⟨.E, a, b⟩ => Γ.any fun χ => match χ with
      | ⟨.I, c, d⟩ => (hasChain Γ c a || hasChain Γ d a) && (hasChain Γ c b || hasChain Γ d b)
      | ⟨k, c, _⟩ => (N c || k = .O) && hasChain Γ c a && hasChain Γ c b
    | _ => false

/-- The search for clashes is correct. -/
theorem hasClash_iff (N : T → Bool) (Γ : List (Sentence T)) :
    hasClash N Γ ↔ Clash {t | N t} {ψ | ψ ∈ Γ} := by
  constructor
  · intro h
    obtain ⟨⟨_ | _, a, b⟩, hψ, h⟩ := List.any_eq_true.mp h
    · simp at h
    · obtain ⟨⟨_ | _, c, d⟩, hχ, h⟩ := List.any_eq_true.mp h
      all_goals simp only [Bool.and_eq_true, Bool.or_eq_true, hasChain_iff] at h
      · exact .nonempty (.inl (by simpa using h.1.1)) h.1.2 h.2 hψ
      · exact .nonempty (.inl (by simpa using h.1.1)) h.1.2 h.2 hψ
      · exact .some hχ h.1 h.2 hψ
      · exact .nonempty (.inr ⟨d, hχ⟩) h.1.2 h.2 hψ
    · simp at h
    · exact .chain ((hasChain_iff _ _ _).mp h) hψ
  · intro h
    cases h with
    | @chain a b h₁ h₂ => exact List.any_eq_true.mpr ⟨_, h₂, (hasChain_iff _ _ _).mpr h₁⟩
    | @nonempty a b c h₁ h₂ h₃ h₄ =>
      refine List.any_eq_true.mpr ⟨_, h₄, List.any_eq_true.mpr ?_⟩
      -- a premise whose subject is `c`, and which is of the form `O` if `c` is not in `N`
      obtain ⟨χ, hχ, rfl, hk⟩ : ∃ χ ∈ Γ, χ.subj = c ∧ (N c ∨ χ.form = .O) := by
        rcases h₁ with h₁ | ⟨d, h₁⟩
        · rcases h₂.eq_or_exists with rfl | ⟨d, h⟩
          · exact ⟨_, h₄, rfl, .inl h₁⟩
          · exact ⟨_, h, rfl, .inl h₁⟩
        · exact ⟨_, h₁, rfl, .inr rfl⟩
      refine ⟨χ, hχ, ?_⟩
      obtain ⟨_ | _, c, d⟩ := χ <;>
        simp_all only [Bool.and_eq_true, Bool.or_eq_true, hasChain_iff, decide_eq_true_eq] <;>
        simp
    | some h₁ h₂ h₃ h₄ =>
      refine List.any_eq_true.mpr ⟨_, h₄, List.any_eq_true.mpr ⟨_, h₁, ?_⟩⟩
      simpa only [Bool.and_eq_true, Bool.or_eq_true, hasChain_iff] using ⟨h₂, h₃⟩

/-- **Decidability.** Consequence from a finite list of premises is decidable. The terms can be of
any type with decidable equality, also an infinite one. -/
instance Entails.decidable (N : Set T) [DecidablePred (· ∈ N)] (Γ : List (Sentence T))
    (φ : Sentence T) : Decidable (Entails N {ψ | ψ ∈ Γ} φ) :=
  decidable_of_iff (hasClash (fun t => decide (t ∈ N)) (φ.contra :: Γ)) <| by
    rw [hasClash_iff, entails_iff_clash]
    simp only [decide_eq_true_eq, List.mem_cons]
    exact Iff.rfl

end Decide

end Syllogistic
