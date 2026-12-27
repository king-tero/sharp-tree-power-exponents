import Density.Scope

noncomputable section
namespace Density
open BalancedTreePowers SimpleGraph Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]

def bareSet (T : RootedTree V) : Finset V :=
  T.interior.filter (fun v => ∀ a ∈ T.roots, ¬T.tree.Adj v a)

abbrev Bare (T : RootedTree V) := {v : V // v ∈ bareSet T}
abbrev PadVertex (T : RootedTree V) := V ⊕ Bare T

def padGraph (T : RootedTree V) : SimpleGraph (PadVertex T) where
  Adj a b := match a, b with
    | .inl u, .inl v => T.tree.Adj u v
    | .inl u, .inr v => u = v.val
    | .inr u, .inl v => u.val = v
    | .inr _, .inr _ => False
  symm := ⟨by rintro (u|u) (v|v) h; exact T.tree.symm.symm _ _ h; exact h.symm; exact h.symm; exact h⟩
  loopless := ⟨by rintro (v|v) h; exact T.tree.loopless.irrefl v h; exact h⟩

def padRoots (T : RootedTree V) : Finset (PadVertex T) :=
  T.roots.image Sum.inl ∪ univ.image Sum.inr

lemma mem_bareSet (T : RootedTree V) (v : V) :
    v ∈ bareSet T ↔ v ∈ T.interior ∧ ∀ a ∈ T.roots, ¬T.tree.Adj v a := by
  classical
  simp [bareSet]

@[simp] lemma inl_mem_padRoots (T : RootedTree V) (v : V) :
    Sum.inl v ∈ padRoots T ↔ v ∈ T.roots := by
  classical
  simp [padRoots]

@[simp] lemma inr_mem_padRoots (T : RootedTree V) (v : Bare T) :
    Sum.inr v ∈ padRoots T := by
  classical
  simp [padRoots]

lemma padGraph_connected (T : RootedTree V) : (padGraph T).Connected := by
  classical
  let f : T.tree →g padGraph T := ⟨Sum.inl, fun h => h⟩
  let p : PadVertex T → V := Sum.elim id Subtype.val
  have h (x : PadVertex T) : (padGraph T).Reachable x (Sum.inl (p x)) := by
    cases x with
    | inl v => exact SimpleGraph.Reachable.refl _
    | inr v => exact (show (padGraph T).Adj (Sum.inr v) (Sum.inl v.val) from rfl).reachable
  have : Nonempty (PadVertex T) := ⟨Sum.inl T.baseRoot⟩
  exact ⟨fun x y => (h x).trans (((T.isTree.connected (p x) (p y)).map f).trans (h y).symm)⟩

def oldEdge (T : RootedTree V) : Sym2 V → Sym2 (PadVertex T) := Sym2.map Sum.inl
def leafEdge (T : RootedTree V) (v : Bare T) : Sym2 (PadVertex T) := s(Sum.inl v.val, Sum.inr v)

lemma oldEdge_injective (T : RootedTree V) : Function.Injective (oldEdge T) :=
  Sym2.map.injective Sum.inl_injective

lemma leafEdge_injective (T : RootedTree V) : Function.Injective (leafEdge T) := by
  intro u v h
  rcases Sym2.eq_iff.mp h with h | h
  · exact Sum.inr.inj h.2
  · cases h.1

lemma padGraph_edges (T : RootedTree V) :
    (padGraph T).edgeFinset = T.tree.edgeFinset.image (oldEdge T) ∪ univ.image (leafEdge T) := by
  classical
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    cases x with
    | inl u =>
      cases y with
      | inl v =>
        simp only [mem_union, mem_image, mem_univ, true_and, mem_edgeFinset]
        simp only [mem_edgeSet, padGraph, oldEdge, leafEdge]
        constructor
        · intro h
          exact Or.inl ⟨s(u,v), h, rfl⟩
        · rintro (⟨e, he, h⟩ | ⟨a, h⟩)
          · have heq : e = s(u,v) := (oldEdge_injective T) h
            simpa [heq] using he
          · rcases Sym2.eq_iff.mp h with h | h <;> simp_all
      | inr v =>
        simp only [mem_union, mem_image, mem_univ, true_and, mem_edgeFinset]
        simp only [mem_edgeSet, padGraph, oldEdge, leafEdge]
        constructor
        · intro h
          exact Or.inr ⟨v, by rw [h]⟩
        · rintro (⟨e, _, h⟩ | ⟨a, h⟩)
          · induction e using Sym2.ind with
            | _ a b => rcases Sym2.eq_iff.mp h with h | h <;> simp_all
          · rcases Sym2.eq_iff.mp h with h | h
            · have ha : a = v := Sum.inr.inj h.2
              simpa [ha] using Sum.inl.inj h.1.symm
            · cases h.1
    | inr u =>
      cases y with
      | inl v =>
        simp only [mem_union, mem_image, mem_univ, true_and, mem_edgeFinset]
        simp only [mem_edgeSet, padGraph, oldEdge, leafEdge]
        constructor
        · intro h
          exact Or.inr ⟨u, by rw [h]; exact Sym2.eq_swap⟩
        · rintro (⟨e, _, h⟩ | ⟨a, h⟩)
          · induction e using Sym2.ind with
            | _ a b => rcases Sym2.eq_iff.mp h with h | h <;> simp_all
          · rcases Sym2.eq_iff.mp h with h | h
            · cases h.1
            · have ha : a = u := Sum.inr.inj h.2
              simpa [ha] using Sum.inl.inj h.1
      | inr v =>
        simp only [mem_union, mem_image, mem_univ, true_and, mem_edgeFinset]
        simp only [mem_edgeSet, padGraph, oldEdge, leafEdge]
        constructor
        · exact False.elim
        · rintro (⟨e, _, h⟩ | ⟨a, h⟩)
          · induction e using Sym2.ind with
            | _ a b => rcases Sym2.eq_iff.mp h with h | h <;> simp_all
          · rcases Sym2.eq_iff.mp h with h | h <;> simp_all

lemma padGraph_edge_disjoint (T : RootedTree V) :
    Disjoint (T.tree.edgeFinset.image (oldEdge T)) (univ.image (leafEdge T)) := by
  classical
  rw [Finset.disjoint_left]
  intro e ho hn
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ho
  obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hn
  induction a using Sym2.ind with
  | _ x y =>
    rcases Sym2.eq_iff.mp hv with h | h <;> simp_all [oldEdge, leafEdge]

lemma padGraph_edgeCount (T : RootedTree V) :
    edgeCount (padGraph T) = edgeCount T.tree + Fintype.card (Bare T) := by
  classical
  rw [edgeCount_eq_card_edgeFinset, padGraph_edges,
    Finset.card_union_of_disjoint (padGraph_edge_disjoint T),
    Finset.card_image_of_injective _ (oldEdge_injective T),
    Finset.card_image_of_injective _ (leafEdge_injective T), Finset.card_univ,
    edgeCount_eq_card_edgeFinset]

lemma padGraph_isTree (T : RootedTree V) : (padGraph T).IsTree := by
  classical
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨padGraph_connected T, ?_⟩
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card]
  change edgeCount (padGraph T) + 1 = Fintype.card (V ⊕ Bare T)
  rw [padGraph_edgeCount, Fintype.card_sum]
  have h := edgeCount_of_isTree T.isTree
  omega

def padTree (T : RootedTree V) : RootedTree (PadVertex T) where
  tree := padGraph T
  isTree := padGraph_isTree T
  roots := padRoots T
  roots_nonempty := by
    obtain ⟨v, hv⟩ := T.roots_nonempty
    exact ⟨Sum.inl v, (inl_mem_padRoots T v).mpr hv⟩
  roots_indep := by
    rintro (u|u) (v|v) hu hv h
    · exact T.roots_indep ((inl_mem_padRoots T u).mp hu) ((inl_mem_padRoots T v).mp hv) h
    · have hvI := (mem_bareSet T v.val).mp v.property |>.1
      have huR := (inl_mem_padRoots T u).mp hu
      exact (T.mem_interior_iff.mp hvI) (h ▸ huR)
    · have huI := (mem_bareSet T u.val).mp u.property |>.1
      have hvR := (inl_mem_padRoots T v).mp hv
      exact (T.mem_interior_iff.mp huI) (h.symm ▸ hvR)
    · exact h
  interior_nonempty := by
    obtain ⟨v, hv⟩ := T.interior_nonempty
    exact ⟨Sum.inl v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      fun h => (T.mem_interior_iff.mp hv) ((inl_mem_padRoots T v).mp h)⟩⟩

@[simp] lemma padTree_inl_interior (T : RootedTree V) (v : V) :
    Sum.inl v ∈ (padTree T).interior ↔ v ∈ T.interior := by
  rw [RootedTree.mem_interior_iff, RootedTree.mem_interior_iff]
  exact not_congr (inl_mem_padRoots T v)

@[simp] lemma padTree_inr_not_interior (T : RootedTree V) (v : Bare T) :
    Sum.inr v ∉ (padTree T).interior := by
  rw [RootedTree.mem_interior_iff]
  exact not_not.mpr (inr_mem_padRoots T v)

lemma padTree_has_root (T : RootedTree V) : (padTree T).EveryNonRootHasRootNeighbour := by
  classical
  rintro (v|v) hv
  · have hvI := (padTree_inl_interior T v).mp hv
    by_cases hb : v ∈ bareSet T
    · exact ⟨Sum.inr ⟨v,hb⟩, inr_mem_padRoots T _, rfl⟩
    · have hh : ∃ a ∈ T.roots, T.tree.Adj v a := by
        by_contra h
        apply hb
        exact (mem_bareSet T v).mpr ⟨hvI, fun a ha hadj => h ⟨a,ha,hadj⟩⟩
      obtain ⟨a, ha, hv_a⟩ := hh
      exact ⟨Sum.inl a, (inl_mem_padRoots T a).mpr ha, hv_a⟩
  · exact ((padTree_inr_not_interior T v) hv).elim

end Density
