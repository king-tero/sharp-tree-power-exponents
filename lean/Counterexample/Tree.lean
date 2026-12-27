import Counterexample.Shape
import Mathlib.Tactic.FinCases

namespace BC
open Vertex BalancedTreePowers

inductive Interior (c : ℕ) where
  | centre : Interior c
  | hub : Fin 2 → Interior c
  | feeder : Fin c → Interior c
  deriving DecidableEq, Fintype

def interiorVertex {c : ℕ} : Interior c → Vertex c
  | .centre => .centre
  | .hub i => .hub i
  | .feeder i => .feeder i

@[simp] theorem interiorVertex_not_root {c : ℕ} (v : Interior c) :
    ¬ IsRoot (interiorVertex v) := by cases v <;> simp [interiorVertex, IsRoot]

theorem interiorVertex_injective {c : ℕ} : Function.Injective (@interiorVertex c) := by
  intro u v h
  cases u <;> cases v <;> simp_all [interiorVertex]

def ownedEdge {c : ℕ} (v : Interior c) (j : Fin 2) : Sym2 (Vertex c) :=
  match v with
  | .centre => s(centre, hub j)
  | .hub i => s(hub i, hubRoot i j)
  | .feeder i => if j = 0 then s(feeder i, centre) else s(feeder i, feederRoot i)

theorem ownedEdge_mem {c : ℕ} (v : Interior c) (j : Fin 2) :
    ownedEdge v j ∈ (graph c).edgeSet := by
  cases v with
  | centre => simp [ownedEdge, SimpleGraph.mem_edgeSet, Parent]
  | hub i => simp [ownedEdge, SimpleGraph.mem_edgeSet, Parent]
  | feeder i => fin_cases j <;> simp [ownedEdge, SimpleGraph.mem_edgeSet, Parent]

theorem owner_mem_ownedEdge {c : ℕ} (v : Interior c) (j : Fin 2) :
    interiorVertex v ∈ ownedEdge v j := by
  cases v with
  | centre => simp [ownedEdge, interiorVertex]
  | hub i => simp [ownedEdge, interiorVertex]
  | feeder i => fin_cases j <;> simp [ownedEdge, interiorVertex]

theorem ownedEdge_injective {c : ℕ} :
    Function.Injective (fun p : Interior c × Fin 2 => ownedEdge p.1 p.2) := by
  rintro ⟨v,j⟩ ⟨w,l⟩ h
  cases v <;> cases w <;> fin_cases j <;> fin_cases l <;>
    simp_all [ownedEdge]

theorem parent_edge_owned {c : ℕ} {u v : Vertex c} (h : Parent u v) :
    ∃ p : Interior c × Fin 2, ownedEdge p.1 p.2 = s(u,v) := by
  cases u with
  | centre => cases v <;> simp [Parent] at h
  | hub i =>
    cases v <;> simp [Parent] at h
    exact ⟨(.centre,i), by simp [ownedEdge]⟩
  | feeder i =>
    cases v <;> simp [Parent] at h
    exact ⟨(.feeder i,0), by simp [ownedEdge]⟩
  | hubRoot i j =>
    cases v <;> simp [Parent] at h
    subst h
    exact ⟨(.hub i,j), by simp [ownedEdge]⟩
  | feederRoot i =>
    cases v <;> simp [Parent] at h
    subst h
    exact ⟨(.feeder i,1), by simp [ownedEdge]⟩

def edgeMap {c : ℕ} (p : Interior c × Fin 2) : (graph c).edgeSet :=
  ⟨ownedEdge p.1 p.2, ownedEdge_mem p.1 p.2⟩

theorem edgeMap_bijective (c : ℕ) : Function.Bijective (@edgeMap c) := by
  constructor
  · intro p q h
    exact ownedEdge_injective (congrArg Subtype.val h)
  · rintro ⟨e,he⟩
    induction e using Sym2.ind with
    | _ u v =>
      change (graph c).Adj u v at he
      rcases he with h | h
      · obtain ⟨p,hp⟩ := parent_edge_owned h
        exact ⟨p, Subtype.ext hp⟩
      · obtain ⟨p,hp⟩ := parent_edge_owned h
        exact ⟨p, Subtype.ext (hp.trans Sym2.eq_swap)⟩

theorem card_vertices (c : ℕ) : Fintype.card (Vertex c) = 2*c+7 := by
  have h := Fintype.card_congr (Vertex.proxyTypeEquiv c)
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin,
    Fintype.card_sigma, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
  omega

theorem card_interior_type (c : ℕ) : Fintype.card (Interior c) = c+3 := by
  have h := Fintype.card_congr (Interior.proxyTypeEquiv c)
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin] at h
  omega

theorem edge_count (c : ℕ) : edgeCount (graph c) = 2*c+6 := by
  classical
  rw [edgeCount_eq_card_edgeFinset, SimpleGraph.edgeFinset_card]
  have h := Fintype.card_congr (Equiv.ofBijective (@edgeMap c) (edgeMap_bijective c))
  simp only [Fintype.card_prod, Fintype.card_fin, card_interior_type] at h
  omega

theorem graph_connected (c : ℕ) : (graph c).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨centre, ?_⟩
  intro v
  have hh (i : Fin 2) : (graph c).Reachable centre (hub i) :=
    SimpleGraph.Adj.reachable (by simp [Parent])
  have hf (i : Fin c) : (graph c).Reachable centre (feeder i) :=
    SimpleGraph.Adj.reachable (by simp [Parent])
  cases v with
  | centre => exact SimpleGraph.Reachable.refl _
  | hub i => exact hh i
  | feeder i => exact hf i
  | hubRoot i j => exact (hh i).trans (SimpleGraph.Adj.reachable (by simp [Parent]))
  | feederRoot i => exact (hf i).trans (SimpleGraph.Adj.reachable (by simp [Parent]))

theorem graph_isTree (c : ℕ) : (graph c).IsTree := by
  classical
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨graph_connected c, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← SimpleGraph.edgeFinset_card, ← edgeCount_eq_card_edgeFinset, edge_count, card_vertices]

def roots (c : ℕ) : Finset (Vertex c) := Finset.univ.filter IsRoot

@[simp] theorem mem_roots {c : ℕ} (v : Vertex c) : v ∈ roots c ↔ IsRoot v := by
  simp [roots]

def tree (c : ℕ) : RootedTree (Vertex c) where
  tree := graph c
  isTree := graph_isTree c
  roots := roots c
  roots_nonempty := ⟨hubRoot 0 0, by simp [IsRoot]⟩
  roots_indep := by
    intro u v hu hv
    simp only [mem_roots] at hu hv
    cases u <;> cases v <;> simp_all [IsRoot, Parent]
  interior_nonempty := ⟨centre, by simp [roots, IsRoot]⟩

instance tree_decidableAdj (c : ℕ) : DecidableRel (tree c).tree.Adj :=
  inferInstanceAs (DecidableRel (graph c).Adj)

@[simp] theorem tree_graph (c : ℕ) : (tree c).tree = graph c := rfl
@[simp] theorem tree_roots (c : ℕ) : (tree c).roots = roots c := rfl
@[simp] theorem mem_tree_interior {c : ℕ} (v : Vertex c) :
    v ∈ (tree c).interior ↔ ¬ IsRoot v := by
  simp [RootedTree.mem_interior_iff]


def interiorEquiv (c : ℕ) : Interior c ≃ {v : Vertex c // v ∈ (tree c).interior} where
  toFun v := ⟨interiorVertex v, by simp⟩
  invFun
    | ⟨.centre, _⟩ => .centre
    | ⟨.hub i, _⟩ => .hub i
    | ⟨.feeder i, _⟩ => .feeder i
    | ⟨.hubRoot _ _, h⟩ => False.elim ((mem_tree_interior _).mp h trivial)
    | ⟨.feederRoot _, h⟩ => False.elim ((mem_tree_interior _).mp h trivial)
  left_inv v := by cases v <;> rfl
  right_inv v := by
    rcases v with ⟨v,hv⟩
    cases v with
    | centre => rfl
    | hub i => rfl
    | feeder i => rfl
    | hubRoot i j => exact False.elim ((mem_tree_interior _).mp hv trivial)
    | feederRoot i => exact False.elim ((mem_tree_interior _).mp hv trivial)

@[simp] theorem interiorEquiv_val {c : ℕ} (v : Interior c) :
    ((interiorEquiv c) v).1 = interiorVertex v := rfl

theorem card_tree_interior (c : ℕ) : (tree c).interior.card = c+3 := by
  have h := Fintype.card_congr (interiorEquiv c)
  simpa only [Fintype.card_coe, card_interior_type] using h.symm

theorem card_tree_roots (c : ℕ) : (tree c).roots.card = c+4 := by
  have h := (tree c).card_roots_add_card_interior
  rw [card_tree_interior, card_vertices] at h
  omega

theorem density (c : ℕ) : (tree c).density = 2 := by
  rw [RootedTree.density, tree_graph, edge_count, card_tree_interior]
  push_cast
  field_simp
  ring

theorem meetCount_ge (c : ℕ) (U : Finset (Vertex c))
    (hU : U ⊆ (tree c).interior) : 2 * U.card ≤ (tree c).meetCount U := by
  classical
  let owner : U → Interior c := fun v => (interiorEquiv c).symm ⟨v.1,hU v.2⟩
  have owner_val (v : U) : interiorVertex (owner v) = v.1 := by
    have h := congrArg Subtype.val ((interiorEquiv c).apply_symm_apply ⟨v.1,hU v.2⟩)
    exact h
  let f : U × Fin 2 → (tree c).edgesMeeting U := fun p =>
    ⟨ownedEdge (owner p.1) p.2, by
      rw [RootedTree.mem_edgesMeeting_iff]
      refine ⟨ownedEdge_mem _ _, p.1.1, p.1.2, ?_⟩
      rw [← owner_val p.1]
      exact owner_mem_ownedEdge _ _⟩
  have hf : Function.Injective f := by
    rintro ⟨v,i⟩ ⟨w,j⟩ h
    have he : (owner v,i) = (owner w,j) := ownedEdge_injective
      (show ownedEdge (owner v) i = ownedEdge (owner w) j from congrArg Subtype.val h)
    have howner : owner v = owner w := congrArg Prod.fst he
    have hij : i = j := congrArg Prod.snd he
    have hvw : v = w := Subtype.ext (by
      rw [← owner_val v, ← owner_val w, howner])
    exact Prod.ext hvw hij
  have hc := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe,
    RootedTree.meetCount, Nat.mul_comm] using hc

theorem balanced (c : ℕ) : (tree c).IsBalanced := by
  intro U hU
  rw [density]
  exact_mod_cast meetCount_ge c U hU


theorem root_degree_one (c : ℕ) (v : Vertex c) (hv : v ∈ (tree c).roots) :
    (graph c).degree v = 1 := by
  classical
  rw [tree_roots, mem_roots] at hv
  cases v with
  | centre => exact False.elim hv
  | hub i => exact False.elim hv
  | feeder i => exact False.elim hv
  | hubRoot i j =>
    have hn : (graph c).neighborFinset (hubRoot i j) = {hub i} := by
      ext w
      cases w <;> simp [Parent, eq_comm]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hn]
    simp
  | feederRoot i =>
    have hn : (graph c).neighborFinset (feederRoot i) = {feeder i} := by
      ext w
      cases w <;> simp [Parent, eq_comm]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hn]
    simp

theorem degree_ge_two_of_distinct_neighbors {c : ℕ} {v a b : Vertex c}
    (ha : (graph c).Adj v a) (hb : (graph c).Adj v b) (hab : a ≠ b) :
    2 ≤ (graph c).degree v := by
  classical
  have hs : ({a,b} : Finset (Vertex c)) ⊆ (graph c).neighborFinset v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · simpa using ha
    · simpa using hb
  have h := Finset.card_le_card hs
  simpa [hab] using h

theorem interior_degree_ge_two (c : ℕ) (v : Vertex c) (hv : v ∈ (tree c).interior) :
    2 ≤ (graph c).degree v := by
  classical
  rw [mem_tree_interior] at hv
  cases v with
  | centre =>
    exact degree_ge_two_of_distinct_neighbors
      (a := hub 0) (b := hub 1) (by simp [Parent]) (by simp [Parent]) (by simp)
  | hub i =>
    exact degree_ge_two_of_distinct_neighbors
      (a := hubRoot i 0) (b := hubRoot i 1) (by simp [Parent]) (by simp [Parent]) (by simp)
  | feeder i =>
    exact degree_ge_two_of_distinct_neighbors
      (a := centre) (b := feederRoot i) (by simp [Parent]) (by simp [Parent]) (by simp)
  | hubRoot i j => exact False.elim (hv trivial)
  | feederRoot i => exact False.elim (hv trivial)

theorem roots_iff_degree_one (c : ℕ) (v : Vertex c) :
    v ∈ (tree c).roots ↔ (tree c).tree.degree v = 1 := by
  constructor
  · exact root_degree_one c v
  · intro h
    by_contra hv
    have hi : v ∈ (tree c).interior := (tree c).mem_interior_iff.mpr hv
    have hdeg := interior_degree_ge_two c v hi
    change (graph c).degree v = 1 at h
    omega

theorem centre_no_root_neighbor (c : ℕ) :
    ¬ ∃ r ∈ (tree c).roots, (tree c).tree.Adj centre r := by
  rintro ⟨r,hr,ha⟩
  rw [tree_roots, mem_roots] at hr
  change (graph c).Adj centre r at ha
  cases r <;> simp_all [IsRoot, Parent]

theorem noncentre_has_root_neighbor (c : ℕ) (v : Vertex c)
    (hv : v ∈ (tree c).interior) (hne : v ≠ centre) :
    ∃ r ∈ (tree c).roots, (tree c).tree.Adj v r := by
  rw [mem_tree_interior] at hv
  cases v with
  | centre => exact False.elim (hne rfl)
  | hub i => exact ⟨hubRoot i 0, by simp [IsRoot], by simp [Parent]⟩
  | feeder i => exact ⟨feederRoot i, by simp [IsRoot], by simp [Parent]⟩
  | hubRoot i j => exact False.elim (hv trivial)
  | feederRoot i => exact False.elim (hv trivial)

theorem exactly_one_bare (c : ℕ) :
    ∃! v : Vertex c, v ∈ (tree c).interior ∧
      ¬ ∃ r ∈ (tree c).roots, (tree c).tree.Adj v r := by
  refine ⟨centre, ⟨by simp [IsRoot], centre_no_root_neighbor c⟩, ?_⟩
  intro v hv
  by_contra hne
  exact hv.2 (noncentre_has_root_neighbor c v hv.1 hne)

end BC
