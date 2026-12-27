import Counterexample.Tree

namespace BC
open BalancedTreePowers

namespace ParentTree
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (root : V) (parent : V → V) (rank : V → ℕ)
variable (decrease : ∀ v, v ≠ root → rank (parent v) < rank v)

def graph : SimpleGraph V where
  Adj u v := (u ≠ root ∧ parent u = v) ∨ (v ≠ root ∧ parent v = u)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by
    intro v h
    rcases h with ⟨hv,hp⟩ | ⟨hv,hp⟩ <;>
      have hd := decrease v hv <;> rw [hp] at hd <;> exact (lt_irrefl _ hd)⟩

instance : DecidableRel (graph root parent rank decrease).Adj := fun u v =>
  inferInstanceAs (Decidable ((u ≠ root ∧ parent u = v) ∨ (v ≠ root ∧ parent v = u)))

def edgeMap (v : {v : V // v ≠ root}) : (graph root parent rank decrease).edgeSet :=
  ⟨s(v.1,parent v.1), Or.inl ⟨v.2,rfl⟩⟩

omit [Fintype V] in
theorem edgeMap_bijective : Function.Bijective (edgeMap root parent rank decrease) := by
  constructor
  · intro u v h
    have he := congrArg Subtype.val h
    change s(u.1,parent u.1) = s(v.1,parent v.1) at he
    rcases Sym2.eq_iff.mp he with hsame | hswap
    · exact Subtype.ext hsame.1
    · have hu := decrease u.1 u.2
      have hv := decrease v.1 v.2
      have hru := congrArg rank hswap.1
      have hrv := congrArg rank hswap.2
      omega
  · rintro ⟨e,he⟩
    induction e using Sym2.ind with
    | _ u v =>
      rcases he with ⟨hu,hp⟩ | ⟨hv,hp⟩
      · exact ⟨⟨u,hu⟩, Subtype.ext (by simp [edgeMap, hp])⟩
      · exact ⟨⟨v,hv⟩, Subtype.ext (by simp [edgeMap, hp, Sym2.eq_swap])⟩

omit [Fintype V] in
theorem connected : (graph root parent rank decrease).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨root, ?_⟩
  intro v
  induction h : rank v using Nat.strong_induction_on generalizing v with
  | h n ih =>
    by_cases hv : v = root
    · subst v; exact SimpleGraph.Reachable.refl _
    · have hp := ih (rank (parent v)) (by rw [← h]; exact decrease v hv) (parent v) rfl
      exact hp.trans (SimpleGraph.Adj.reachable (Or.inr ⟨hv,rfl⟩))

theorem isTree : (graph root parent rank decrease).IsTree := by
  classical
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨connected root parent rank decrease, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have he := Fintype.card_congr (Equiv.ofBijective (edgeMap root parent rank decrease)
    (edgeMap_bijective root parent rank decrease))
  have hc : Fintype.card {v : V // v ≠ root} + 1 = Fintype.card V := by
    have h := Fintype.card_subtype_compl (fun v : V => v = root)
    have ht : Fintype.card {v : V // v = root} = 1 := by simp
    rw [ht] at h
    have hp : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨root⟩
    rw [h]
    omega
  omega

end ParentTree
end BC
