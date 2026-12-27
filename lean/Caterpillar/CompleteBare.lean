import Caterpillar.CompleteChains

noncomputable section
namespace Density.Skeleton
open BalancedTreePowers Finset
open scoped Classical
variable {ρ : ℝ} {I : Type} [Fintype I] [DecidableEq I] (S : Skeleton ρ I)

theorem bare_inl_iff (i : I) : Sum.inl i ∈ bareSet S.tree ↔ S.roots i=0 := by
  rw [mem_bareSet]
  simp only [S.inl_interior, true_and]
  constructor
  · intro h
    by_contra hn
    let r : S.Root := ⟨i,⟨0,Nat.pos_of_ne_zero hn⟩⟩
    exact h (.inr r) (S.inr_root r) (S.root_adj r).symm
  · intro h v hv hadj
    cases v with
    | inl j => simp [IsRoot] at hv
    | inr r =>
      have he : r.1=i := by
        simpa [tree,graph,BC.ParentTree.graph,parentV] using hadj
      have hh := r.2.isLt
      have hz : S.roots r.1=0 := (congrArg S.roots he).trans h
      have hh' : (r.2:ℕ)<0 := hz ▸ hh
      omega

theorem bareCount_eq : Envelope.bareCount S.tree = (univ.filter fun i => S.roots i=0).card := by
  unfold Envelope.bareCount
  rw [show bareSet S.tree = univ.filter (fun v => v ∈ bareSet S.tree) from by ext; simp]
  rw [Finset.card_filter]
  change (∑ v : S.Vertex, if v ∈ bareSet S.tree then 1 else 0) = _
  rw [Fintype.sum_sum_type]
  have hr (r : S.Root) : Sum.inr r ∉ bareSet S.tree := by
    intro h
    have hi := ((mem_bareSet _ _).mp h).1
    simp [IsRoot] at hi
  simp only [S.bare_inl_iff,hr,ite_false,Finset.sum_const_zero,add_zero]
  exact (Finset.card_filter _ _).symm

end Density.Skeleton
