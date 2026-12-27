import Bands.Basic

noncomputable section
namespace Bands
open BalancedTreePowers
open scoped Classical
variable {c k N : ℕ} (B : Pattern)

abbrev Pattern.Input (y : B.Y) := Fin (B.arity y) ⊕ ↥(B.nbr y)

def inputs (y : B.Y) (j : Fin k) : B.Input y → B.Near c k
  | .inl a => .inl (.inr ⟨y,a⟩)
  | .inr x => .inr (x.val,j)

lemma inputs_inj (y : B.Y) (j : Fin k) :
    Function.Injective (inputs (c:=c) B y j) := by
  rintro (a|i) (b|l) h <;> simp [inputs] at h ⊢ <;> exact h

def requireHub {Z : Type} (E : Fin N → Z → Prop) (f : B.Near c k → Fin N)
    (p : B.Far k) (z : Z) : Prop :=
  ∀ a : B.Input p.1, E (f (inputs B p.1 p.2 a)) z

abbrev Placement (c k N : ℕ) := (B.Near c k → Fin N) × (B.Far k → Fin N)

def appears (c k : ℕ) (E : Fin N → Fin N → Prop) : Prop :=
  ∃ a : Placement B c k N, Function.Injective a.1 ∧ Function.Injective a.2 ∧
    (∀ (x : B.X) (j : Fin c) (l : Fin k), ∃ w,
      E (a.1 (.inl (.inl (x,j)))) w ∧ E (a.1 (.inr (x,l))) w) ∧
    ∀ p, requireHub B E a.1 p (a.2 p)

end Bands
