import BalancedTreePowers.Defs
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Finite uniform experiments and the necessary conditions for a copy. -/
noncomputable section
open Finset
open scoped Classical
namespace BC

def chance {α : Type} [Fintype α] (P : α → Prop) : ℝ :=
  ((univ.filter P).card : ℝ) / Fintype.card α

abbrev Word (Ω : Type) (L : ℕ) := Fin L → Ω
abbrev ClassWords (Ω : Type) (L N : ℕ) := Fin N → Word Ω L

def links {Ω : Type} {L : ℕ} (R : Ω → Ω → Prop) (x y : Word Ω L) : Prop :=
  ∀ h, R (x h) (y h)

def good {Ω : Type} {L N : ℕ} (t : ℕ) (x : ClassWords Ω L N) : Prop :=
  ∀ a b, a ≠ b → (univ.filter fun i => x a i = x b i).card ≤ t

def compatible {Ω : Type} {L c k : ℕ} (τ : Ω → Ω)
    (v : Fin c → Word Ω L) (y : Fin k → Word Ω L) : Prop :=
  ∀ i j h, τ (v i h) ≠ y j h

def eqPairs {Ω : Type} (a b d : Ω) : ℕ :=
  (if a = b then 1 else 0) + (if a = d then 1 else 0) + (if b = d then 1 else 0)

structure Alphabet (Ω : Type) [Fintype Ω] where
  card : Fintype.card Ω = 2^512
  R : Ω → Ω → Prop
  sym : ∀ a b, R a b ↔ R b a
  τ : Ω → Ω
  inj : Function.Injective τ
  excl : ∀ a b z, R a z → R b z → τ a ≠ b
  single : ∀ a, chance (fun z => R a z) = 1 / 2
  triple : ∀ a b d, chance (fun z => R a z ∧ R b z ∧ R d z) ≤
    (2 : ℝ) ^ eqPairs a b d / 2^3

abbrev Near (c k : ℕ) := (Fin c ⊕ Fin 2 × Fin 2) ⊕ Fin k
abbrev Far (k : ℕ) := Fin k × Fin 2

def trace (c k : ℕ) {N : ℕ} (E : Fin N → Fin N → Prop) : Prop :=
  ∃ (f : Near c k → Fin N) (g : Far k → Fin N),
    Function.Injective f ∧ Function.Injective g ∧
    (∀ (i : Fin c) (j : Fin k), ∃ w, E (f (.inl (.inl i))) w ∧ E (f (.inr j)) w) ∧
    (∀ p : Far k, E (f (.inr p.1)) (g p) ∧
      E (f (.inl (.inr (p.2, 0)))) (g p) ∧ E (f (.inl (.inr (p.2, 1)))) (g p))

def host {N : ℕ} (E : Fin N → Fin N → Prop) : SimpleGraph (Fin N ⊕ Fin N) where
  Adj a b := match a, b with
    | .inl i, .inr j => E i j
    | .inr j, .inl i => E i j
    | _, _ => False
  symm := ⟨by rintro (i|i) (j|j) h <;> exact h⟩
  loopless := ⟨by rintro (i|i) h <;> exact h⟩

end BC
