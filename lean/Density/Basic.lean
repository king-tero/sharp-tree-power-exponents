import Counterexample.Averaging
import Counterexample.Padding
import Counterexample.Growth

/-! The incidence relation and the tree fragment visible to the random graph. -/
noncomputable section
namespace Density
open BC BalancedTreePowers
open scoped Classical

abbrev Row (q D : ℕ) := Fin D → Fin q
abbrev Query (q D : ℕ) := Fin D × Fin q

def incidence {q D : ℕ} (x : Row q D) (z : Query q D) : Prop := x z.1 = z.2
def agrees {q D : ℕ} (x y : Row q D) : Prop := ∃ i, x i = y i
def common {q D : ℕ} (S : Finset (Row q D)) (x : Row q D) : Prop :=
  ∀ y ∈ S, agrees y x

abbrev Rows (q D L N : ℕ) := ClassWords (Row q D) L N
abbrev Queries (q D L N : ℕ) := ClassWords (Query q D) L N

def test {q D L : ℕ} (x : Word (Row q D) L) (z : Word (Query q D) L) : Prop :=
  ∀ h, incidence (x h) (z h)

def Safe (I : Type) [Fintype I] {q D L N : ℕ} (x : Rows q D L N) : Prop :=
  ∀ f : I → Fin N, Function.Injective f →
    chance (fun z : Word (Query q D) L => ∀ i, test (x (f i)) z) ≤
      (2:ℝ)^L / (q:ℝ)^(Fintype.card I * L)

abbrev Hub (u g : ℕ) := Unit ⊕ Fin u × Fin g
abbrev Core (u g : ℕ) := Fin u ⊕ Hub u g
abbrev Roots (u g r c : ℕ) := (Fin u × Fin c) ⊕ (Hub u g × Fin r)
abbrev Near (u g r c k : ℕ) := Roots u g r c ⊕ (Fin u × Fin k)
abbrev Far (u g k : ℕ) := Hub u g × Fin k

def bundles {u g r c k q D N L : ℕ} (f : Near u g r c k → Fin N) (x : Rows q D L N) : Prop :=
  ∀ (i : Fin u) (j : Fin c) (l : Fin k) (h : Fin L),
    agrees (x (f (.inl (.inl (i,j)))) h) (x (f (.inr (i,l))) h)

end Density
