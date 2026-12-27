import Counterexample.StrictWeights

noncomputable section
namespace BC.Larger
open LargerVertex BalancedTreePowers Finset
variable {c d : ℕ} [NeZero d]

def selected (U : Finset (LargerVertex c d)) : Finset (LargerVertex c d) :=
  univ.filter (fun w => w ≠ centre ∧ w ∈ U ∪ roots c d ∧ parent w ∈ U ∪ roots c d)

theorem selected_card (U : Finset (LargerVertex c d)) :
    (selected U).card = (largerTree c d).eCount U := by
  classical
  unfold RootedTree.eCount
  refine Finset.card_bij (fun w _ => s(w,parent w)) ?_ ?_ ?_
  · intro w hw
    simp only [selected,mem_filter,mem_univ,true_and] at hw
    rw [RootedTree.mem_edgesOn_iff_subset_union_roots]
    refine ⟨Or.inl ⟨hw.1,rfl⟩, ?_⟩
    intro v hv
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact hw.2.1
    · exact hw.2.2
  · intro u hu v hv h
    simp only [selected,mem_filter,mem_univ,true_and] at hu hv
    have he : ParentTree.edgeMap (centre : LargerVertex c d) parent rank decrease ⟨u,hu.1⟩ =
        ParentTree.edgeMap centre parent rank decrease ⟨v,hv.1⟩ := Subtype.ext h
    exact congrArg Subtype.val ((ParentTree.edgeMap_bijective centre parent rank decrease).1 he)
  · intro e he
    have hmem := ((largerTree c d).mem_edgesOn_iff_subset_union_roots U e).mp he
    obtain ⟨w,hw⟩ := (ParentTree.edgeMap_bijective (centre : LargerVertex c d) parent rank decrease).2 ⟨e,hmem.1⟩
    have hwval : s(w.1,parent w.1)=e := congrArg Subtype.val hw
    refine ⟨w.1, ?_, hwval⟩
    simp only [selected,mem_filter,mem_univ,true_and]
    refine ⟨w.2, ?_, ?_⟩
    · exact hmem.2 w.1 (hwval ▸ Sym2.mem_mk_left _ _)
    · exact hmem.2 (parent w.1) (hwval ▸ Sym2.mem_mk_right _ _)

def payment (w v : LargerVertex c d) : ℝ :=
  (if w=v then childShare w else 0) + childMass w v

theorem payment_column (v : LargerVertex c d) : ∑ w, payment w v = mass v := by
  classical
  simp only [payment,Finset.sum_add_distrib]
  have h : (∑ w : LargerVertex c d, if w=v then childShare w else 0) = childShare v := by simp
  rw [h]
  by_cases hv : v=centre
  · subst v; simp [mass,childShare]
  · simp [mass,hv]

theorem payment_nonneg (w v : LargerVertex c d) : 0 ≤ payment w v := by
  unfold payment childMass
  split_ifs <;> have h0 := childShare_nonneg w <;> have h1 := childShare_lt_one w <;> linarith

theorem payment_root (w r : LargerVertex c d) (hr : IsRoot r) : payment w r = 0 := by
  unfold payment childMass
  have hp : parent w ≠ r := fun h => parent_not_root w (h.symm ▸ hr)
  have hs : childShare r=0 := by cases r <;> simp_all [IsRoot,childShare]
  by_cases hw : w=r
  · subst w; simp [hs,hp]
  · simp [hw,hp]

theorem payment_support (w v : LargerVertex c d) (h1 : w ≠ v) (h2 : parent w ≠ v) :
    payment w v=0 := by simp [payment,childMass,h1,h2]

def payTo (U : Finset (LargerVertex c d)) (w : LargerVertex c d) : ℝ :=
  ∑ v ∈ U, payment w v

theorem payTo_nonneg (U : Finset (LargerVertex c d)) (w : LargerVertex c d) : 0 ≤ payTo U w :=
  Finset.sum_nonneg (fun v _ => payment_nonneg w v)

theorem payTo_formula (U : Finset (LargerVertex c d)) (w : LargerVertex c d) (hw : w ≠ centre) :
    payTo U w = (if w ∈ U then childShare w else 0) +
      (if parent w ∈ U then 1-childShare w else 0) := by
  classical
  simp only [payTo,payment,childMass,Finset.sum_add_distrib]
  simp [hw,Finset.sum_ite_eq]

theorem selected_payment (U : Finset (LargerVertex c d)) (w : LargerVertex c d)
    (hw : w ∈ selected U) : payTo U w = 1 := by
  classical
  simp only [selected,mem_filter,mem_univ,true_and] at hw
  rw [payTo_formula U w hw.1]
  have hp : ¬IsRoot (parent w) := parent_not_root w
  have hpU : parent w ∈ U := by
    rcases Finset.mem_union.mp hw.2.2 with h | h
    · exact h
    · exact False.elim (hp ((mem_roots _).mp h))
  simp only [hpU,ite_true]
  by_cases hwU : w∈U
  · simp [hwU]
  · have hr : IsRoot w := by
      rcases Finset.mem_union.mp hw.2.1 with h | h
      · exact False.elim (hwU h)
      · exact (mem_roots _).mp h
    have hs : childShare w=0 := by cases w <;> simp_all [IsRoot,childShare]
    simp [hwU,hs]

theorem total_payment (U : Finset (LargerVertex c d)) (hU : U ⊆ (largerTree c d).interior) :
    ∑ w, payTo U w = (2+delta c d)*(U.card:ℝ) := by
  classical
  unfold payTo
  rw [Finset.sum_comm]
  simp_rw [payment_column]
  calc
    ∑ v ∈ U, mass v = ∑ _v ∈ U, (2+delta c d) :=
      Finset.sum_congr rfl (fun v hv => vertex_mass v (hU hv))
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

theorem crossing_index (U : Finset (LargerVertex c d))
    (hU : U ⊆ (largerTree c d).interior) (hUne : U.Nonempty)
    (hproper : U ≠ (largerTree c d).interior) :
    ∃ w ∈ (largerTree c d).interior, w ≠ centre ∧
      ((w∈U ∧ parent w∉U) ∨ (w∉U ∧ parent w∈U)) := by
  classical
  by_contra hn
  have hedge (v : LargerVertex c d) (hv : v∈(largerTree c d).interior) (hne : v≠centre) :
      v∈U ↔ parent v∈U := by
    constructor
    · intro hvU
      by_contra hp
      exact hn ⟨v,hv,hne,Or.inl ⟨hvU,hp⟩⟩
    · intro hp
      by_contra hvU
      exact hn ⟨v,hv,hne,Or.inr ⟨hvU,hp⟩⟩
  have hcst (v : LargerVertex c d) (hv : v∈(largerTree c d).interior) :
      v∈U ↔ centre∈U := by
    induction h : rank v using Nat.strong_induction_on generalizing v with
    | h n ih =>
      by_cases hve : v=centre
      · subst v; rfl
      · have hpI : parent v∈(largerTree c d).interior := (mem_interior _).mpr (parent_not_root v)
        exact (hedge v hv hve).trans
          (ih (rank (parent v)) (by rw [← h]; exact decrease v hve) (parent v) hpI rfl)
  obtain ⟨v,hv⟩ := hUne
  have hcU : centre∈U := (hcst v (hU hv)).mp hv
  have hall : (largerTree c d).interior ⊆ U := fun w hw => (hcst w hw).mpr hcU
  exact hproper (Finset.Subset.antisymm hU hall)

theorem eCount_strict (hc : 0<c) (U : Finset (LargerVertex c d))
    (hU : U ⊆ (largerTree c d).interior) (hUne : U.Nonempty)
    (hproper : U ≠ (largerTree c d).interior) :
    ((largerTree c d).eCount U:ℝ) < (largerTree c d).density*(U.card:ℝ) := by
  classical
  obtain ⟨w,hwI,hw,hcross⟩ := crossing_index U hU hUne hproper
  have hpI : parent w∈(largerTree c d).interior := (mem_interior _).mpr (parent_not_root w)
  have hnot : w∉selected U := by
    intro hs
    simp only [selected,mem_filter,mem_univ,true_and] at hs
    have hwU : w∈U := by
      rcases Finset.mem_union.mp hs.2.1 with h | h
      · exact h
      · exact False.elim (((mem_interior _).mp hwI) ((mem_roots _).mp h))
    have hpU : parent w∈U := by
      rcases Finset.mem_union.mp hs.2.2 with h | h
      · exact h
      · exact False.elim (((mem_interior _).mp hpI) ((mem_roots _).mp h))
    rcases hcross with h | h
    · exact h.2 hpU
    · exact h.1 hwU
  have hpos : 0<payTo U w := by
    rw [payTo_formula U w hw]
    rcases hcross with ⟨hwU,hpU⟩ | ⟨hwU,hpU⟩
    · simpa [hwU,hpU] using childShare_pos hc w hwI hw
    · have hlt := childShare_lt_one w
      simp [hwU,hpU]
      linarith
  have hsum := Finset.sum_lt_sum_of_subset (Finset.subset_univ (selected U))
    (Finset.mem_univ w) hnot hpos (fun j _ _ => payTo_nonneg U j)
  have hleft : (∑ w∈selected U, payTo U w) = ((largerTree c d).eCount U:ℝ) := by
    calc
      ∑ w∈selected U, payTo U w = ∑ _w∈selected U, (1:ℝ) :=
        Finset.sum_congr rfl (fun w hw => selected_payment U w hw)
      _ = _ := by simp [selected_card]
  rw [hleft,total_payment U hU] at hsum
  simpa [density,delta] using hsum

theorem density_mul_card : (largerTree c d).density*((largerTree c d).interior.card:ℝ) =
    (edgeCount (largerTree c d).tree:ℝ) := by
  unfold RootedTree.density
  exact div_mul_cancel₀ _ (by exact_mod_cast Nat.ne_of_gt (largerTree c d).card_interior_pos)

theorem eCount_le (hc : 0<c) (U : Finset (LargerVertex c d))
    (hU : U ⊆ (largerTree c d).interior) :
    ((largerTree c d).eCount U:ℝ) ≤ (largerTree c d).density*(U.card:ℝ) := by
  by_cases he : U=∅
  · subst U; simp [RootedTree.eCount_empty]
  by_cases hi : U=(largerTree c d).interior
  · subst U
    rw [RootedTree.eCount_interior,density_mul_card]
  · exact (eCount_strict hc U hU (Finset.nonempty_iff_ne_empty.mpr he) hi).le

theorem balanced (hc : 0<c) : (largerTree c d).IsBalanced := by
  intro U hU
  let W := (largerTree c d).interior \ U
  have hw := eCount_le hc W Finset.sdiff_subset
  have hcard : (W.card:ℝ)+(U.card:ℝ)=((largerTree c d).interior.card:ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hU
  have hW_eq : (largerTree c d).interior \ W=U := Finset.sdiff_sdiff_eq_self hU
  have he := (largerTree c d).eCount_add_meetCount_sdiff W
  rw [hW_eq] at he
  have heR : ((largerTree c d).eCount W:ℝ)+((largerTree c d).meetCount U:ℝ)=
      (edgeCount (largerTree c d).tree:ℝ) := by exact_mod_cast he
  have ht := @density_mul_card c d _
  have hm := congrArg (fun x : ℝ => (largerTree c d).density*x) hcard
  rw [mul_add] at hm
  linarith

theorem strict_balanced (hc : 0<c) (U : Finset (LargerVertex c d))
    (hU : U ⊆ (largerTree c d).interior) (hUne : U.Nonempty)
    (hproper : U ≠ (largerTree c d).interior) :
    (largerTree c d).density*(U.card:ℝ) < ((largerTree c d).meetCount U:ℝ) := by
  let W := (largerTree c d).interior \ U
  have hW_eq : (largerTree c d).interior \ W=U := Finset.sdiff_sdiff_eq_self hU
  have hWne : W.Nonempty := by
    by_contra hn
    have hz : W=∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    rw [hz,Finset.sdiff_empty] at hW_eq
    exact hproper hW_eq.symm
  have hWproper : W ≠ (largerTree c d).interior := by
    intro heq
    obtain ⟨u,hu⟩ := hUne
    have hwu : u∈W := heq ▸ hU hu
    exact (Finset.mem_sdiff.mp hwu).2 hu
  have hw := eCount_strict hc W Finset.sdiff_subset hWne hWproper
  have hcard : (W.card:ℝ)+(U.card:ℝ)=((largerTree c d).interior.card:ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hU
  have he := (largerTree c d).eCount_add_meetCount_sdiff W
  rw [hW_eq] at he
  have heR : ((largerTree c d).eCount W:ℝ)+((largerTree c d).meetCount U:ℝ)=
      (edgeCount (largerTree c d).tree:ℝ) := by exact_mod_cast he
  have ht := @density_mul_card c d _
  have hm := congrArg (fun x : ℝ => (largerTree c d).density*x) hcard
  rw [mul_add] at hm
  linarith

end BC.Larger
