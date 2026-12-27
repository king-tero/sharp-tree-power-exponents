import Counterexample.StrictTree

namespace BC.Larger
open LargerVertex BalancedTreePowers
variable {c d : ℕ} [NeZero d]

theorem parent_not_root (v : LargerVertex c d) : ¬ IsRoot (parent v) := by
  cases v with
  | chain i j => simp only [parent]; split <;> simp [IsRoot]
  | centre => simp [parent, IsRoot]
  | hub i => simp [parent, IsRoot]
  | hubRoot i j => simp [parent, IsRoot]
  | chainRoot i j => simp [parent, IsRoot]
  | extraRoot i => simp [parent, IsRoot]

omit [NeZero d] in
theorem root_ne_centre (v : LargerVertex c d) (hv : IsRoot v) : v ≠ centre := by
  cases v <;> simp_all [IsRoot]

theorem root_neighbor (v : LargerVertex c d) (hv : IsRoot v) :
    (graph c d).neighborFinset v = {parent v} := by
  classical
  ext w
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
  change ((v ≠ centre ∧ parent v = w) ∨ (w ≠ centre ∧ parent w = v)) ↔ w = parent v
  have hn : parent w ≠ v := fun h => parent_not_root w (h.symm ▸ hv)
  simp [root_ne_centre v hv, hn, eq_comm]

theorem root_degree_one (v : LargerVertex c d) (hv : v ∈ (largerTree c d).roots) :
    (largerTree c d).tree.degree v = 1 := by
  classical
  change (graph c d).degree v = 1
  rw [← SimpleGraph.card_neighborFinset_eq_degree, root_neighbor v (by simpa using hv)]
  simp

theorem degree_ge_two {v a b : LargerVertex c d}
    (ha : (graph c d).Adj v a) (hb : (graph c d).Adj v b) (hab : a ≠ b) :
    2 ≤ (graph c d).degree v := by
  classical
  have hs : ({a,b} : Finset (LargerVertex c d)) ⊆ (graph c d).neighborFinset v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · simpa using ha
    · simpa using hb
  have h := Finset.card_le_card hs
  simpa [hab] using h

theorem interior_degree_ge_two (v : LargerVertex c d) (hv : v ∈ (largerTree c d).interior) :
    2 ≤ (largerTree c d).tree.degree v := by
  classical
  rw [mem_interior] at hv
  change 2 ≤ (graph c d).degree v
  cases v with
  | centre =>
    exact degree_ge_two (a := hub 0) (b := hub 1)
      (by simp [graph,ParentTree.graph,parent]) (by simp [graph,ParentTree.graph,parent]) (by simp)
  | hub i =>
    exact degree_ge_two (a := hubRoot i 0) (b := hubRoot i 1)
      (by simp [graph,ParentTree.graph,parent]) (by simp [graph,ParentTree.graph,parent]) (by simp)
  | chain i j =>
    have hp : (graph c d).Adj (chain i j) (parent (chain i j)) := Or.inl ⟨by simp,rfl⟩
    exact degree_ge_two (a := parent (chain i j)) (b := chainRoot i j) hp
      (Or.inr ⟨by simp,rfl⟩) (by
        intro h
        exact parent_not_root (chain i j) (h.symm ▸ (show IsRoot (chainRoot i j) from trivial)))
  | hubRoot i j => exact False.elim (hv trivial)
  | chainRoot i j => exact False.elim (hv trivial)
  | extraRoot i => exact False.elim (hv trivial)

theorem roots_iff_degree_one (v : LargerVertex c d) :
    v ∈ (largerTree c d).roots ↔ (largerTree c d).tree.degree v = 1 := by
  constructor
  · exact root_degree_one v
  · intro h
    by_contra hv
    have hi := (largerTree c d).mem_interior_iff.mpr hv
    have hdeg := interior_degree_ge_two v hi
    omega

theorem centre_no_root_neighbor :
    ¬ ∃ r ∈ (largerTree c d).roots, (largerTree c d).tree.Adj centre r := by
  rintro ⟨r,hr,ha⟩
  have hroot : IsRoot r := by simpa using hr
  rcases ha with ⟨hn,_⟩ | ⟨_,hp⟩
  · exact hn rfl
  · cases r <;> simp_all [IsRoot,parent]

theorem noncentre_has_root_neighbor (v : LargerVertex c d)
    (hv : v ∈ (largerTree c d).interior) (hne : v ≠ centre) :
    ∃ r ∈ (largerTree c d).roots, (largerTree c d).tree.Adj v r := by
  rw [mem_interior] at hv
  cases v with
  | centre => exact False.elim (hne rfl)
  | hub i => exact ⟨hubRoot i 0, by simp [IsRoot], Or.inr ⟨by simp,rfl⟩⟩
  | chain i j => exact ⟨chainRoot i j, by simp [IsRoot], Or.inr ⟨by simp,rfl⟩⟩
  | hubRoot i j => exact False.elim (hv trivial)
  | chainRoot i j => exact False.elim (hv trivial)
  | extraRoot i => exact False.elim (hv trivial)

theorem exactly_one_bare :
    ∃! v : LargerVertex c d, v ∈ (largerTree c d).interior ∧
      ¬ ∃ r ∈ (largerTree c d).roots, (largerTree c d).tree.Adj v r := by
  refine ⟨centre, ⟨by simp [IsRoot], centre_no_root_neighbor⟩, ?_⟩
  intro v hv
  by_contra hne
  exact hv.2 (noncentre_has_root_neighbor v hv.1 hne)

end BC.Larger
