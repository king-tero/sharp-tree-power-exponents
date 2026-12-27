import Density.UpperPad

noncomputable section
namespace Density
open BalancedTreePowers SimpleGraph Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]

def innerEdges (T : RootedTree V) (U : Finset V) : Finset (Sym2 V) :=
  T.tree.edgeFinset.filter (fun e => e.toFinset ⊆ U)

lemma innerEdges_card (T : RootedTree V) (U : Finset V) (hne : U.Nonempty) :
    (innerEdges T U).card + 1 ≤ U.card := by
  classical
  have : Nonempty (U : Set V) := by
    obtain ⟨v,hv⟩ := hne
    exact ⟨⟨v,hv⟩⟩
  let H := T.tree.induce (U : Set V)
  obtain ⟨F, hHF, _, hF⟩ := SimpleGraph.connected_top.exists_isTree_le_of_le_of_isAcyclic
    (show H ≤ ⊤ from le_top) (T.isTree.isAcyclic.induce (U : Set V))
  have hc := edgeCount_mono hHF
  have ht := edgeCount_of_isTree hF
  have hI : (innerEdges T U).card = edgeCount H := by
    rw [innerEdges, SimpleGraph.card_filter_edgeFinset_toFinset_subset]
    rfl
  rw [hI]
  simpa using (Nat.add_le_add_right hc 1).trans_eq ht

lemma eCount_le_inner_sum (T : RootedTree V) (U : Finset V) :
    T.eCount U ≤ (innerEdges T U).card + ∑ v ∈ U, T.eCount {v} := by
  classical
  have hs : T.edgesOn U ⊆ innerEdges T U ∪ U.biUnion (fun v => T.edgesOn {v}) := by
    intro e he
    have he' := Finset.mem_filter.mp he
    rcases he'.2 with hi | ⟨v,hv,a,ha,heq⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he'.1, fun x hx => hi x (by simpa using hx)⟩)
    · apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr
      refine ⟨v,hv,?_⟩
      exact Finset.mem_filter.mpr ⟨he'.1, Or.inr ⟨v, by simp, a,ha,heq⟩⟩
  exact (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left Finset.card_biUnion_le _))

lemma eCount_singleton_bare (T : RootedTree V) {v : V} (hv : v ∈ bareSet T) :
    T.eCount {v} = 0 := by
  classical
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  have he' := Finset.mem_filter.mp he
  rcases he'.2 with hi | ⟨u,hu,a,ha,heq⟩
  · induction e using Sym2.ind with
    | _ a b =>
      have ha : a = v := Finset.mem_singleton.mp (hi a (Sym2.mem_mk_left a b))
      have hb : b = v := Finset.mem_singleton.mp (hi b (Sym2.mem_mk_right a b))
      have hadj := (SimpleGraph.mem_edgeSet T.tree).mp (SimpleGraph.mem_edgeFinset.mp he'.1)
      subst a
      subst b
      exact T.tree.loopless.irrefl v hadj
  · have huv : u = v := Finset.mem_singleton.mp hu
    subst u
    rw [heq] at he'
    have hadj := (SimpleGraph.mem_edgeSet T.tree).mp (SimpleGraph.mem_edgeFinset.mp he'.1)
    exact ((mem_bareSet T v).mp hv).2 a ha hadj

lemma eCount_singleton_le (T : RootedTree V) (hbal : T.IsBalanced) {r : ℕ}
    (hu : T.density < (r : ℝ)+1) {v : V} (hv : v ∈ T.interior) :
    T.eCount {v} ≤ r := by
  have hb := T.le_maxDensity (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
  rw [(T.isBalanced_iff_maxDensity_eq_density).mp hbal] at hb
  simp only [Finset.card_singleton, Nat.cast_one, div_one] at hb
  have h : (T.eCount {v} : ℝ) < (r : ℝ)+1 := hb.trans_lt hu
  have hn : T.eCount {v} < r+1 := by exact_mod_cast h
  omega

lemma eCount_second_bound (T : RootedTree V) (hbal : T.IsBalanced) {r : ℕ}
    (hu : T.density < (r : ℝ)+1) (U : Finset V) (hU : U ⊆ T.interior) (hne : U.Nonempty) :
    T.eCount U ≤ U.card - 1 + r * (U \ bareSet T).card := by
  classical
  have hs : ∑ v ∈ U, T.eCount {v} = ∑ v ∈ U \ bareSet T, T.eCount {v} := by
    apply Eq.symm
    apply Finset.sum_subset Finset.sdiff_subset
    intro v hv hvnot
    apply eCount_singleton_bare T
    by_contra h
    exact hvnot (Finset.mem_sdiff.mpr ⟨hv,h⟩)
  have hb : ∑ v ∈ U \ bareSet T, T.eCount {v} ≤ r * (U \ bareSet T).card := by
    calc
      _ ≤ ∑ _v ∈ U \ bareSet T, r := Finset.sum_le_sum fun v hv =>
        eCount_singleton_le T hbal hu (hU (Finset.mem_sdiff.mp hv).1)
      _ = _ := by simp [Nat.mul_comm]
  have hi := innerEdges_card T U hne
  have he := eCount_le_inner_sum T U
  rw [hs] at he
  omega

end Density
