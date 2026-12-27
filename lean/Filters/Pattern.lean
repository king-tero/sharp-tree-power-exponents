import Density.Growth

/-! Count a fixed set of positions in each copy. Ordinary root slots
test adjacency. Slots at an unmarked position test distance two. -/
noncomputable section
namespace Filters
open Finset BalancedTreePowers
open scoped Classical

def slots (c r : ℕ) := if r = 0 then c else r
def charge (r : ℕ) := if r = 0 then 1 else r

lemma charge_pos (r : ℕ) : 0 < charge r := by unfold charge; split <;> omega
lemma charge_ge (r : ℕ) : r ≤ charge r := by unfold charge; split <;> omega

structure Pattern where
  V : Type
  [finite : Fintype V]
  [eqd : DecidableEq V]
  ne : Nonempty V
  edges : Finset (V × V)
  loopless : ∀ x ∈ edges, x.1 ≠ x.2
  directed : ∀ x ∈ edges, x.swap ∉ edges
  roots : V → ℕ

attribute [instance] Pattern.finite Pattern.eqd Pattern.ne
namespace Pattern
variable (P : Pattern)
abbrev Root (c : ℕ) := (i : P.V) × Fin (slots c (P.roots i))
abbrev Part (c k : ℕ) := P.Root c ⊕ (Fin k × P.V)
abbrev size := Fintype.card P.V
def demand := ∑ v, charge (P.roots v)
def price := P.edges.card + P.demand


structure Fragment {W : Type} [Fintype W] [DecidableEq W]
    (T : RootedTree W) (c : ℕ) where
  base : P.V → W
  root : P.Root c → W
  base_inj : Function.Injective base
  root_inj : Function.Injective root
  interior : ∀ a, base a ∈ T.interior
  rooted : ∀ a, root a ∈ T.roots
  edge : ∀ x ∈ P.edges, T.tree.Adj (base x.1) (base x.2)
  near : ∀ (i : P.V) (l : Fin (slots c (P.roots i))), P.roots i ≠ 0 →
    T.tree.Adj (root ⟨i,l⟩) (base i)
  far : ∀ (i : P.V) (l : Fin (slots c (P.roots i))), P.roots i = 0 →
    ∃ w ∈ T.interior, T.tree.Adj (root ⟨i,l⟩) w ∧ T.tree.Adj (base i) w

lemma size_pos : 0 < P.size := Fintype.card_pos

lemma size_le : P.size ≤ P.price := by
  refine le_trans ?_ (Nat.le_add_left _ _)
  simpa [size,demand] using (sum_le_sum (s:=univ) fun i _ =>
    (show 1 ≤ charge (P.roots i) from charge_pos _))

lemma roots_le (v : P.V) : P.roots v ≤ P.price :=
  (charge_ge _).trans ((single_le_sum (f:=fun i => charge (P.roots i))
    (fun _ _ => Nat.zero_le _) (mem_univ v)).trans (Nat.le_add_left _ _))

lemma root_card {c : ℕ} (hc : 0 < c) : Fintype.card (P.Root c) ≤ c * P.price := by
  rw [Fintype.card_sigma]
  refine le_trans ?_ (Nat.mul_le_mul_left c (Nat.le_add_left _ P.edges.card))
  rw [demand,mul_sum]
  refine sum_le_sum fun v _ => ?_
  rw [Fintype.card_fin]
  by_cases h : P.roots v = 0
  · simp [slots,charge,h]
  · simp only [slots,charge,h,ite_false]
    exact Nat.le_mul_of_pos_left _ hc

lemma part_card {c k : ℕ} (hc : 0 < c) :
    Fintype.card (P.Part c k) ≤ c * P.price + k * P.size := by
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  exact Nat.add_le_add_right (P.root_card hc) _

end Pattern
end Filters
