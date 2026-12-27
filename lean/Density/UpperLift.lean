import Density.UpperCount

noncomputable section
namespace Density
open BalancedTreePowers SimpleGraph Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]

lemma padTree_edgesOn_image (T : RootedTree V) (U : Finset V) :
    (padTree T).edgesOn (U.image Sum.inl) =
      (T.edgesOn U).image (oldEdge T) ∪
        (univ.filter (fun b : Bare T => b.val ∈ U)).image (leafEdge T) := by
  classical
  let P : Sym2 (PadVertex T) → Prop := fun e =>
    ∀ x ∈ e, x ∈ U.image Sum.inl ∪ padRoots T
  have hc : (padTree T).edgesOn (U.image Sum.inl) = (padGraph T).edgeFinset.filter P := by
    ext e
    rw [RootedTree.mem_edgesOn_iff_subset_union_roots]
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
    rfl
  have ho (e : Sym2 V) : P (oldEdge T e) ↔ ∀ v ∈ e, v ∈ U ∪ T.roots := by
    constructor
    · intro h v hv
      have hh := h (Sum.inl v) (Sym2.mem_map.mpr ⟨v,hv,rfl⟩)
      simpa only [Finset.mem_union, Finset.mem_image, Sum.inl.injEq, exists_eq_right,
        inl_mem_padRoots] using hh
    · intro h x hx
      obtain ⟨v,hv,rfl⟩ := Sym2.mem_map.mp hx
      have hh := h v hv
      simpa only [Finset.mem_union, Finset.mem_image, Sum.inl.injEq, exists_eq_right,
        inl_mem_padRoots] using hh
  have hn (b : Bare T) : P (leafEdge T b) ↔ b.val ∈ U := by
    constructor
    · intro h
      have hh := h (Sum.inl b.val) (Sym2.mem_mk_left _ _)
      have hbI := (mem_bareSet T b.val).mp b.property |>.1
      simpa only [Finset.mem_union, Finset.mem_image, Sum.inl.injEq, exists_eq_right,
        inl_mem_padRoots, T.mem_interior_iff.mp hbI, or_false] using hh
    · intro h x hx
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨b.val,h,rfl⟩)
      · exact Finset.mem_union_right _ (inr_mem_padRoots T b)
  have hof : T.tree.edgeFinset.filter (fun e => P (oldEdge T e)) = T.edgesOn U := by
    ext e
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset,
      RootedTree.mem_edgesOn_iff_subset_union_roots, ho]
  have hnf : univ.filter (fun b : Bare T => P (leafEdge T b)) =
      univ.filter (fun b : Bare T => b.val ∈ U) := by
    ext b
    simp only [Finset.mem_filter, hn]
  rw [hc, padGraph_edges, Finset.filter_union, Finset.filter_image,
    Finset.filter_image, hof, hnf]

lemma padTree_eCount_image (T : RootedTree V) (U : Finset V) :
    (padTree T).eCount (U.image Sum.inl) = T.eCount U + (U ∩ bareSet T).card := by
  classical
  let B := univ.filter (fun b : Bare T => b.val ∈ U)
  have hi : B.image Subtype.val = U ∩ bareSet T := by
    ext v
    simp only [B, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
    constructor
    · rintro ⟨b,hb,rfl⟩
      exact ⟨hb,b.property⟩
    · rintro ⟨hu,hb⟩
      exact ⟨⟨v,hb⟩,hu,rfl⟩
  have hb : B.card = (U ∩ bareSet T).card := by
    rw [← hi, Finset.card_image_of_injective _ Subtype.val_injective]
  have hd : Disjoint ((T.edgesOn U).image (oldEdge T)) (B.image (leafEdge T)) := by
    apply (padGraph_edge_disjoint T).mono
    · exact Finset.image_subset_image (Finset.filter_subset _ _)
    · exact Finset.image_subset_image (Finset.filter_subset _ _)
  unfold RootedTree.eCount
  rw [padTree_edgesOn_image, Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injective _ (oldEdge_injective T),
    Finset.card_image_of_injective _ (leafEdge_injective T), hb]

lemma padTree_interior_image (T : RootedTree V) :
    (padTree T).interior = T.interior.image Sum.inl := by
  classical
  ext x
  cases x with
  | inl v => simp
  | inr v => simp

lemma padTree_subset_image (T : RootedTree V) (W : Finset (PadVertex T))
    (hW : W ⊆ (padTree T).interior) :
    ∃ U : Finset V, U ⊆ T.interior ∧ W = U.image Sum.inl ∧ U.card = W.card := by
  classical
  let U := T.interior.filter (fun v => Sum.inl v ∈ W)
  have he : W = U.image Sum.inl := by
    ext x
    cases x with
    | inl v =>
      simp only [Finset.mem_image, Sum.inl.injEq, exists_eq_right, U, Finset.mem_filter]
      exact ⟨fun h => ⟨(padTree_inl_interior T v).mp (hW h),h⟩, And.right⟩
    | inr v =>
      have h : Sum.inr v ∉ W := fun hv => (padTree_inr_not_interior T v) (hW hv)
      simp [h]
  exact ⟨U, Finset.filter_subset _ _, he, by rw [he, Finset.card_image_of_injective _ Sum.inl_injective]⟩

end Density
