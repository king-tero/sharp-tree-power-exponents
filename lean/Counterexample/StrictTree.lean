import Counterexample.StrictParent

namespace BC
open BalancedTreePowers

inductive LargerVertex (c d : ℕ) where
  | centre : LargerVertex c d
  | hub : Fin 2 → LargerVertex c d
  | chain : Fin c → Fin d → LargerVertex c d
  | hubRoot : Fin 2 → Fin 2 → LargerVertex c d
  | chainRoot : Fin c → Fin d → LargerVertex c d
  | extraRoot : Fin c → LargerVertex c d
  deriving DecidableEq, Fintype

namespace Larger
open LargerVertex
variable {c d : ℕ} [NeZero d]

def last (d : ℕ) [NeZero d] : Fin d := ⟨d-1, by have := NeZero.pos d; omega⟩

def parent : LargerVertex c d → LargerVertex c d
  | centre => centre
  | hub _ => centre
  | chain i j => if h : j.val = 0 then centre else chain i ⟨j.val-1, by omega⟩
  | hubRoot i _ => hub i
  | chainRoot i j => chain i j
  | extraRoot i => chain i (last d)

def rank : LargerVertex c d → ℕ
  | centre => 0
  | hub _ => 1
  | chain _ j => j.val+1
  | hubRoot _ _ => 2
  | chainRoot _ j => j.val+2
  | extraRoot _ => d+1

theorem decrease (v : LargerVertex c d) (hv : v ≠ centre) : rank (parent v) < rank v := by
  cases v with
  | centre => exact False.elim (hv rfl)
  | hub i => simp [parent,rank]
  | chain i j =>
    simp only [parent]
    split <;> simp only [rank] <;> omega
  | hubRoot i j => simp [parent,rank]
  | chainRoot i j => simp [parent,rank]
  | extraRoot i => simpa [parent,rank,last] using NeZero.pos d

def graph (c d : ℕ) [NeZero d] : SimpleGraph (LargerVertex c d) :=
  ParentTree.graph centre parent rank decrease

instance : DecidableRel (graph c d).Adj := inferInstanceAs
  (DecidableRel (ParentTree.graph (centre : LargerVertex c d) parent rank decrease).Adj)

def IsRoot : LargerVertex c d → Prop
  | hubRoot _ _ => True
  | chainRoot _ _ => True
  | extraRoot _ => True
  | _ => False

instance : DecidablePred (@IsRoot c d) := fun v => by cases v <;> simp [IsRoot] <;> infer_instance

def roots (c d : ℕ) : Finset (LargerVertex c d) := Finset.univ.filter IsRoot

omit [NeZero d] in
@[simp] theorem mem_roots (v : LargerVertex c d) : v ∈ roots c d ↔ IsRoot v := by simp [roots]

end Larger

open LargerVertex

def largerTree (c d : ℕ) [NeZero d] : RootedTree (LargerVertex c d) where
  tree := Larger.graph c d
  isTree := ParentTree.isTree centre Larger.parent Larger.rank Larger.decrease
  roots := Larger.roots c d
  roots_nonempty := ⟨hubRoot 0 0, by simp [Larger.IsRoot]⟩
  roots_indep := by
    intro u v hu hv
    simp only [Larger.mem_roots] at hu hv
    cases u <;> cases v <;> simp_all [Larger.IsRoot, Larger.graph, ParentTree.graph, Larger.parent]
  interior_nonempty := ⟨centre, by simp [Larger.roots, Larger.IsRoot]⟩

namespace Larger
variable {c d : ℕ} [NeZero d]

instance : DecidableRel (largerTree c d).tree.Adj := inferInstanceAs (DecidableRel (graph c d).Adj)

@[simp] theorem tree_graph : (largerTree c d).tree = graph c d := rfl
@[simp] theorem tree_roots : (largerTree c d).roots = roots c d := rfl
@[simp] theorem mem_interior (v : LargerVertex c d) :
    v ∈ (largerTree c d).interior ↔ ¬ IsRoot v := by
  simp [RootedTree.mem_interior_iff]

inductive Interior (c d : ℕ) where
  | centre : Interior c d
  | hub : Fin 2 → Interior c d
  | chain : Fin c → Fin d → Interior c d
  deriving DecidableEq, Fintype

def interiorVertex : Interior c d → LargerVertex c d
  | .centre => .centre
  | .hub i => .hub i
  | .chain i j => .chain i j

def interiorEquiv : Interior c d ≃ {v : LargerVertex c d // v ∈ (largerTree c d).interior} where
  toFun v := ⟨interiorVertex v, by cases v <;> simp [interiorVertex,IsRoot]⟩
  invFun
    | ⟨.centre,_⟩ => .centre
    | ⟨.hub i,_⟩ => .hub i
    | ⟨.chain i j,_⟩ => .chain i j
    | ⟨.hubRoot _ _,h⟩ => False.elim ((mem_interior _).mp h trivial)
    | ⟨.chainRoot _ _,h⟩ => False.elim ((mem_interior _).mp h trivial)
    | ⟨.extraRoot _,h⟩ => False.elim ((mem_interior _).mp h trivial)
  left_inv v := by cases v <;> rfl
  right_inv v := by
    rcases v with ⟨v,hv⟩
    cases v with
    | centre => rfl
    | hub i => rfl
    | chain i j => rfl
    | hubRoot i j => exact False.elim ((mem_interior _).mp hv trivial)
    | chainRoot i j => exact False.elim ((mem_interior _).mp hv trivial)
    | extraRoot i => exact False.elim ((mem_interior _).mp hv trivial)

theorem card_vertices (c d : ℕ) : Fintype.card (LargerVertex c d) = 2*c*d+c+7 := by
  have h := Fintype.card_congr (LargerVertex.proxyTypeEquiv c d)
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin,
    Fintype.card_sigma, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
  nlinarith

theorem card_interior : (largerTree c d).interior.card = c*d+3 := by
  have h := Fintype.card_congr (@interiorEquiv c d _)
  have hi := Fintype.card_congr (Interior.proxyTypeEquiv c d)
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin,
    Fintype.card_sigma, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hi
  rw [Fintype.card_coe] at h
  omega

theorem edge_count : edgeCount (graph c d) = 2*c*d+c+6 := by
  have h := edgeCount_of_isTree (largerTree c d).isTree
  rw [tree_graph, card_vertices] at h
  omega

theorem density : (largerTree c d).density = 2+(c:ℝ)/((c:ℝ)*d+3) := by
  rw [RootedTree.density, tree_graph, edge_count, card_interior]
  push_cast
  have hp : (0:ℝ) < (c:ℝ)*d+3 := by positivity
  field_simp
  ring

end Larger
end BC
