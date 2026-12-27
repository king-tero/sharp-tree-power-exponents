import Density.Fragment
import Counterexample.StrictParent

noncomputable section
namespace Density
open BalancedTreePowers Finset
open scoped Classical

structure Skeleton (ρ : ℝ) (I : Type) [Fintype I] [DecidableEq I] where
  top : I
  parent : I → I
  height : I → ℕ
  top_height : height top = 0
  step : ∀ i, i ≠ top → height (parent i)+1=height i
  roots : I → ℕ
  roots_pos : ∃ i, 0<roots i
  load : I → ℝ
  range : ∀ i, 0≤load i ∧ load i≤1
  mass : ∀ i, (roots i:ℝ)+(if i=top then 0 else 1-load i)+
    (∑ j, if j≠top ∧ parent j=i then load j else 0)=ρ

namespace Skeleton
variable {ρ : ℝ} {I : Type} [Fintype I] [DecidableEq I] (S : Skeleton ρ I)
abbrev Root := (i : I) × Fin (S.roots i)
abbrev Vertex := I ⊕ S.Root

def parentV : S.Vertex → S.Vertex
  | .inl i => .inl (S.parent i)
  | .inr r => .inl r.1

def heightV : S.Vertex → ℕ
  | .inl i => S.height i
  | .inr r => S.height r.1+1

theorem decrease (v : S.Vertex) (hv : v≠.inl S.top) :
    S.heightV (S.parentV v)<S.heightV v := by
  cases v with
  | inl i =>
    have h := S.step i (by simpa using hv)
    simp only [heightV,parentV]
    omega
  | inr r => simp [heightV,parentV]

def graph : SimpleGraph S.Vertex :=
  BC.ParentTree.graph (.inl S.top) S.parentV S.heightV S.decrease
instance : DecidableRel S.graph.Adj := inferInstanceAs
  (DecidableRel (BC.ParentTree.graph (.inl S.top) S.parentV S.heightV S.decrease).Adj)

def IsRoot : S.Vertex → Prop
  | .inl _ => False
  | .inr _ => True

def rootSet : Finset S.Vertex := univ.filter S.IsRoot
@[simp] theorem mem_rootSet (v : S.Vertex) : v∈S.rootSet ↔ S.IsRoot v := by simp [rootSet]

def tree : RootedTree S.Vertex where
  tree := S.graph
  isTree := BC.ParentTree.isTree (Sum.inl S.top : S.Vertex) S.parentV S.heightV S.decrease
  roots := S.rootSet
  roots_nonempty := by
    obtain ⟨i,hi⟩ := S.roots_pos
    exact ⟨.inr ⟨i,⟨0,hi⟩⟩,by simp [IsRoot]⟩
  roots_indep := by
    rintro (i|r) (j|s) hr hs
    · simp [IsRoot] at hr
    · simp [IsRoot] at hr
    · simp [IsRoot] at hs
    · simp [graph,BC.ParentTree.graph,parentV]
  interior_nonempty := ⟨.inl S.top,by simp [rootSet,IsRoot]⟩

@[simp] theorem tree_graph : S.tree.tree=S.graph := rfl
@[simp] theorem tree_roots : S.tree.roots=S.rootSet := rfl
@[simp] theorem mem_interior (v : S.Vertex) : v∈S.tree.interior ↔ ¬S.IsRoot v := by
  simp [RootedTree.mem_interior_iff]
@[simp] theorem inl_interior (i : I) : Sum.inl i∈S.tree.interior := by simp [IsRoot]
@[simp] theorem inr_root (r : S.Root) : Sum.inr r∈S.tree.roots := by simp [IsRoot]
theorem parent_not_root (v : S.Vertex) : ¬S.IsRoot (S.parentV v) := by cases v <;> simp [parentV,IsRoot]

def share : S.Vertex → ℝ
  | .inl i => if i=S.top then 0 else 1-S.load i
  | .inr _ => 0

theorem share_range (v : S.Vertex) : 0≤S.share v ∧ S.share v≤1 := by
  cases v with
  | inl i =>
    simp only [share]
    split <;> have h := S.range i <;> constructor <;> linarith
  | inr r => simp [share]
@[simp] theorem share_top : S.share (.inl S.top)=0 := by simp [share]

def payment (w v : S.Vertex) : ℝ :=
  (if w=v then S.share w else 0)+
    (if w≠.inl S.top ∧ S.parentV w=v then 1-S.share w else 0)

theorem payment_nonneg (w v : S.Vertex) : 0≤S.payment w v := by
  unfold payment
  split_ifs <;> have h := S.share_range w <;> linarith
@[simp] theorem payment_top (v : S.Vertex) : S.payment (.inl S.top) v=0 := by
  simp [payment,share]

theorem payment_column (i : I) : ∑ w, S.payment w (.inl i)=ρ := by
  simp only [payment,Finset.sum_add_distrib]
  have hfirst : (∑ w : S.Vertex, if w=Sum.inl i then S.share w else 0)=S.share (.inl i) := by simp
  rw [hfirst]
  simp only [Fintype.sum_sum_type,parentV,share,Fintype.sum_sigma]
  simp only [ne_eq,Sum.inl.injEq,Sum.inr_ne_inl,not_false_eq_true,true_and]
  have hown (j : I) :
      (if j≠S.top ∧ S.parent j=i then 1-(if j=S.top then 0 else 1-S.load j) else 0)=
      (if j≠S.top ∧ S.parent j=i then S.load j else 0) := by
    by_cases hj : j=S.top <;> simp [hj]
  simp_rw [hown]
  simp only [sub_zero,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,
    mul_ite,mul_one,mul_zero]
  have hr : (∑ j : I, (S.roots j:ℝ)*(if j=i then 1 else 0))=(S.roots i:ℝ) := by simp
  simp only [mul_ite,mul_one,mul_zero] at hr
  rw [hr]
  have hm := S.mass i
  linarith

def selected (U : Finset S.Vertex) : Finset S.Vertex :=
  univ.filter (fun w => w≠.inl S.top ∧ w∈U∪S.rootSet ∧ S.parentV w∈U∪S.rootSet)

theorem selected_card (U : Finset S.Vertex) : (S.selected U).card=S.tree.eCount U := by
  unfold RootedTree.eCount
  refine Finset.card_bij (fun w _ => s(w,S.parentV w)) ?_ ?_ ?_
  · intro w hw
    simp only [selected,mem_filter,mem_univ,true_and] at hw
    rw [RootedTree.mem_edgesOn_iff_subset_union_roots]
    refine ⟨Or.inl ⟨hw.1,rfl⟩,?_⟩
    intro v hv
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact hw.2.1
    · exact hw.2.2
  · intro u hu v hv h
    simp only [selected,mem_filter,mem_univ,true_and] at hu hv
    have he : BC.ParentTree.edgeMap (.inl S.top : S.Vertex) S.parentV S.heightV S.decrease ⟨u,hu.1⟩ =
        BC.ParentTree.edgeMap (.inl S.top) S.parentV S.heightV S.decrease ⟨v,hv.1⟩ := Subtype.ext h
    exact congrArg Subtype.val ((BC.ParentTree.edgeMap_bijective (.inl S.top) S.parentV S.heightV S.decrease).1 he)
  · intro e he
    have hm := (S.tree.mem_edgesOn_iff_subset_union_roots U e).mp he
    obtain ⟨w,hw⟩ := (BC.ParentTree.edgeMap_bijective (.inl S.top : S.Vertex) S.parentV S.heightV S.decrease).2 ⟨e,hm.1⟩
    have heq : s(w.1,S.parentV w.1)=e := congrArg Subtype.val hw
    refine ⟨w.1,?_,heq⟩
    simp only [selected,mem_filter,mem_univ,true_and]
    exact ⟨w.2,hm.2 _ (heq ▸ Sym2.mem_mk_left _ _),hm.2 _ (heq ▸ Sym2.mem_mk_right _ _)⟩

def payTo (U : Finset S.Vertex) (w : S.Vertex) : ℝ := ∑ v∈U, S.payment w v

theorem payTo_nonneg (U : Finset S.Vertex) (w : S.Vertex) : 0≤S.payTo U w :=
  Finset.sum_nonneg (fun v _ => S.payment_nonneg w v)

@[simp] theorem payTo_top (U : Finset S.Vertex) : S.payTo U (.inl S.top)=0 := by simp [payTo]

theorem payTo_formula (U : Finset S.Vertex) (w : S.Vertex) (hw : w≠.inl S.top) :
    S.payTo U w=(if w∈U then S.share w else 0)+(if S.parentV w∈U then 1-S.share w else 0) := by
  simp only [payTo,payment,Finset.sum_add_distrib]
  simp [hw,Finset.sum_ite_eq]

theorem selected_payment (U : Finset S.Vertex) (w : S.Vertex) (hw : w∈S.selected U) :
    S.payTo U w=1 := by
  simp only [selected,mem_filter,mem_univ,true_and] at hw
  rw [S.payTo_formula U w hw.1]
  have hpU : S.parentV w∈U := by
    rcases Finset.mem_union.mp hw.2.2 with h | h
    · exact h
    · exact False.elim (S.parent_not_root w ((S.mem_rootSet _).mp h))
  simp only [hpU,ite_true]
  by_cases hwU : w∈U
  · simp [hwU]
  · have hr : S.IsRoot w := by
      rcases Finset.mem_union.mp hw.2.1 with h | h
      · exact False.elim (hwU h)
      · exact (S.mem_rootSet _).mp h
    have hs : S.share w=0 := by cases w <;> simp_all [IsRoot,share]
    simp [hwU,hs]

theorem selected_sum (U : Finset S.Vertex) :
    (∑ w∈S.selected U,S.payTo U w)=(S.tree.eCount U:ℝ) := by
  calc
    ∑ w∈S.selected U,S.payTo U w = ∑ _w∈S.selected U,(1:ℝ) :=
      Finset.sum_congr rfl (fun w hw => S.selected_payment U w hw)
    _ = _ := by simp [S.selected_card]

theorem total_payment (U : Finset S.Vertex) (hU : U⊆S.tree.interior) :
    ∑ w,S.payTo U w=ρ*(U.card:ℝ) := by
  unfold payTo
  rw [Finset.sum_comm]
  have hc (v : S.Vertex) (hv : v∈U) : ∑ w,S.payment w v=ρ := by
    have hi := hU hv
    cases v with
    | inl i => exact S.payment_column i
    | inr r => simp [IsRoot] at hi
  calc
    ∑ v∈U,∑ w,S.payment w v = ∑ _v∈U,ρ := Finset.sum_congr rfl hc
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]; ring

theorem eCount_le (U : Finset S.Vertex) (hU : U⊆S.tree.interior) :
    (S.tree.eCount U:ℝ)≤ρ*(U.card:ℝ) := by
  rw [← S.selected_sum U,← S.total_payment U hU]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun w _ _ => S.payTo_nonneg U w)

theorem total_density : (edgeCount S.tree.tree:ℝ)=ρ*(S.tree.interior.card:ℝ) := by
  have hall (w : S.Vertex) (hw : w∉S.selected S.tree.interior) :
      S.payTo S.tree.interior w=0 := by
    by_cases ht : w=.inl S.top
    · subst w; simp
    · exfalso
      apply hw
      simp only [selected,mem_filter,mem_univ,true_and]
      refine ⟨ht,?_,?_⟩
      · cases w <;> simp [IsRoot]
      · cases w <;> simp [parentV,IsRoot]
  have hs : (∑ w∈S.selected S.tree.interior,S.payTo S.tree.interior w)=
      ∑ w,S.payTo S.tree.interior w :=
    Finset.sum_subset (Finset.subset_univ _) (fun w _ hw => hall w hw)
  rw [S.selected_sum,S.tree.eCount_interior,S.total_payment _ Finset.Subset.rfl] at hs
  exact hs

theorem density : S.tree.density=ρ := by
  unfold RootedTree.density
  rw [S.total_density]
  exact mul_div_cancel_right₀ _ (by exact_mod_cast Nat.ne_of_gt S.tree.card_interior_pos)

theorem balanced : S.tree.IsBalanced := by
  intro U hU
  let W := S.tree.interior \ U
  have hw := S.eCount_le W Finset.sdiff_subset
  have hcard : (W.card:ℝ)+(U.card:ℝ)=(S.tree.interior.card:ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hU
  have hW : S.tree.interior \ W=U := Finset.sdiff_sdiff_eq_self hU
  have he := S.tree.eCount_add_meetCount_sdiff W
  rw [hW] at he
  have heR : (S.tree.eCount W:ℝ)+(S.tree.meetCount U:ℝ)=(edgeCount S.tree.tree:ℝ) := by exact_mod_cast he
  have ht := S.total_density
  have hm := congrArg (fun x : ℝ => ρ*x) hcard
  rw [mul_add] at hm
  rw [S.density]
  linarith

theorem meetCount_singleton (v : S.Vertex) : S.tree.meetCount {v}=S.tree.tree.degree v := by
  unfold RootedTree.meetCount RootedTree.edgesMeeting
  rw [← SimpleGraph.card_incidenceFinset_eq_degree,SimpleGraph.incidenceFinset_eq_filter]
  congr 1
  ext e
  simp only [Finset.mem_filter,SimpleGraph.mem_edgeFinset,Finset.mem_singleton,exists_eq_left]

theorem leafRooted (hρ : 2≤ρ) : LeafRooted S.tree := by
  intro v
  constructor
  · intro hv
    have hr : S.IsRoot v := by simpa using hv
    cases v with
    | inl i => exact False.elim hr
    | inr r =>
      have hn : S.tree.tree.neighborFinset (.inr r)={.inl r.1} := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset,Finset.mem_singleton]
        cases w <;> simp [tree,graph,BC.ParentTree.graph,parentV,eq_comm]
      rw [← SimpleGraph.card_neighborFinset_eq_degree,hn]
      simp
  · intro hd
    by_contra hv
    have hi : v∈S.tree.interior := S.tree.mem_interior_iff.mpr hv
    have hb := S.balanced {v} (by simpa using hi)
    rw [S.density,S.meetCount_singleton,Finset.card_singleton,Nat.cast_one,mul_one,hd,Nat.cast_one] at hb
    linarith

def parity (v : S.Vertex) : Bool := decide (S.heightV v % 2=0)

theorem parent_step (v : S.Vertex) (hv : v≠.inl S.top) :
    S.heightV (S.parentV v)+1=S.heightV v := by
  cases v with
  | inl i => exact S.step i (by simpa using hv)
  | inr r => rfl

theorem parity_proper {v w : S.Vertex} (h : S.graph.Adj v w) : S.parity v≠S.parity w := by
  rcases h with ⟨hv,hp⟩ | ⟨hw,hp⟩
  · have hs := S.parent_step v hv
    rw [hp] at hs
    intro he
    simp only [parity,decide_eq_decide] at he
    omega
  · have hs := S.parent_step w hw
    rw [hp] at hs
    intro he
    simp only [parity,decide_eq_decide] at he
    omega

theorem opposite (side : S.Vertex→Bool)
    (hside : ∀ v w,S.graph.Adj v w→side v≠side w)
    (v w : S.Vertex) (hv : S.heightV v%2=0) (hw : S.heightV w%2=1) : side v≠side w := by
  have hp : S.parity v≠S.parity w := by simp [parity,hv,hw]
  rcases RootedTree.two_coloring_unique_of_connected S.tree.isTree.connected
      (fun {_ _} h => hside _ _ h) (fun {_ _} h => S.parity_proper h) with h | h
  · intro he
    exact hp ((h v).symm.trans (he.trans (h w)))
  · intro he
    have hn : Bool.not (S.parity v)=Bool.not (S.parity w) := (h v).symm.trans (he.trans (h w))
    exact hp (by simpa using congrArg Bool.not hn)

theorem adj_parent (i : I) (hi : i≠S.top) :
    S.tree.tree.Adj (.inl i) (.inl (S.parent i)) := Or.inl ⟨by simpa using hi,rfl⟩

theorem root_adj (r : S.Root) : S.tree.tree.Adj (.inr r) (.inl r.1) :=
  Or.inl ⟨by simp,rfl⟩

end Skeleton
end Density
