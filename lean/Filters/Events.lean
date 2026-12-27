import Filters.Alphabet

noncomputable section
namespace Filters
open Finset BC Incidence
open scoped Classical

variable {Ω : Type} [Fintype Ω] {b v κ r J c k L N : ℕ}
    (R : Ω → Ω → Prop)

abbrev Ind (N : ℕ) := Fin N ⊕ Fin N
abbrev Trial (Ω : Type) (L N : ℕ) := Ind N → Word Ω L

def edge (x : Trial Ω L N) (i j : Fin N) := BC.links R (x (.inl i)) (x (.inr j))

def Safe (b r : ℕ) (x : Trial Ω L N) : Prop :=
  ∀ (h : ℕ), h ≤ r → ∀ f : Fin h → Ind N, Function.Injective f →
    wordCap R b r (fun i => x (f i)) ≤ (2*(prob b)^h)^L

namespace Pattern
variable (P : Pattern)

abbrev Family (c L : ℕ) (Ω : Type) := P.Root c → Word Ω L
abbrev Copies (k L : ℕ) (Ω : Type) := Fin k → Fin L → P.V → Ω
abbrev Record (c k L : ℕ) (Ω : Type) := P.Part c k → Word Ω L

def reads (y : P.Family c L Ω) (x : P.V) (j : Fin (slots c (P.roots x))) :=
  y ⟨x,j⟩

def needs (y : P.Family c L Ω) (l : Fin L) (x : P.V) : Finset Ω :=
  allowed (c:=c) R (P.roots x) (fun j => y ⟨x,j⟩ l)

def Trace (y : P.Family c L Ω) (z : P.Copies k L Ω) : Prop :=
  ∀ i l, placements R (P.needs R y l) P.edges (z i l)

def Clean (b r : ℕ) (y : P.Family c L Ω) : Prop :=
  ∀ x, acceptable (c:=c) R b r (P.roots x) (P.reads y x)


def split (c k L : ℕ) (Ω : Type) :
    P.Record c k L Ω ≃ P.Family c L Ω × P.Copies k L Ω where
  toFun w := (fun x => w (.inl x),fun i l x => w (.inr (i,x)) l)
  invFun z
    | .inl a => z.1 a
    | .inr (i,x) => fun l => z.2 i l x
  left_inv w := by funext a; cases a <;> rfl
  right_inv _ := rfl

def Occurs (w : P.Record c k L Ω) : Prop :=
  P.Trace R (P.split c k L Ω w).1 (P.split c k L Ω w).2

def Hit (b r : ℕ) (w : P.Record c k L Ω) : Prop :=
  P.Clean R b r (P.split c k L Ω w).1 ∧ P.Occurs R w

def Appears (c k : ℕ) (x : Trial Ω L N) : Prop :=
  ∃ f : P.Part c k → Ind N, Function.Injective f ∧ P.Occurs R (x ∘ f)


lemma clean_of_safe (b : ℕ) (hr : P.price ≤ r) {x : Trial Ω L N} (hs : Safe R b r x)
    {f : P.Part c k → Ind N} (hf : Function.Injective f) :
    P.Clean R b r (P.split c k L Ω (x ∘ f)).1 := by
  intro i h
  let g := fun j : Fin (slots c (P.roots i)) => f (.inl ⟨i,j⟩)
  have hg : Function.Injective g := by
    intro a b he
    have hh := Sum.inl.inj (hf he)
    simpa using hh
  have ha : slots c (P.roots i) = P.roots i := by simp [slots,h]
  have hp := hs _ (ha.le.trans ((P.roots_le i).trans hr)) g hg
  apply hp.trans
  exact (congrArg (fun n : ℕ => (2*(prob b)^n)^L) ha).le

end Pattern
end Filters
