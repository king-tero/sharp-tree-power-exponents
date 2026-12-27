import BalancedTreePowers.Defs
import BalancedTreePowers.Prob
import BalancedTreePowers.Numerical
import BalancedTreePowers.Walk
import BalancedTreePowers.Setup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Low-Density Regime `1 < λ < 2` (Appendix A of `powers.tex`)

Complete formalization of Appendix A (*Densities below two*, `powers.tex` lines 1687–1850):
1. Connected components of `D` (pending) and `I \ D` (old) in a `ConnectedPiece`,
   edge-counting identity `∑_U |∂U| + 1 = c + s`, rooted-tree orientation away from `root ∈ D`,
   and distinct pending-child selection `U ↦ y_U`.
2. Unrestricted per-component local-label base law `lowBaseLaw`, exact `regLaw` marginal on
   each old component `U`, and exact tree-walk factorization `eq:forest` across the cut edges.
3. Successive resampling stage (`StageState lam mc D`):
   - Base case `D = Finset.univ` (walk injectivity with `o(1)` collision loss).
   - Terminal contradiction `D = ∅ → False` via `ne_univ_of_diffuse_component`.
   - Inductive step `D.Nonempty → StageState lam mc D → ∃ D' ⊂ D, StageState lam mc D'`:
     * Trial kernels `Q_U` (`eq:trial`) and ordinary labels at `D \ Y_sel` on an extended space;
     * Positive event `A` of all successes + all walk images and `I`-labels distinct;
     * Joint non-predictability of `X_D` from `W` on `A` (`eq:pending` via `low_density_subset_ineq`);
     * Diffuseness preservation for all old coordinates `u ∉ D` given `W` on `A`;
     * Extraction of a maximal jointly predicted subset `D' ⊂ D` along a subsequence;
     * Marginalization onto new components of `I \ D'` and auxiliary-coin transfer of `E'`.
4. Main results:
   - `no_minimal_counterexample_low_density : ∀ lam, 1 < lam → lam < 2 → IsEmpty (MinimalCounterexample lam)`
   - `theoremTwoStmt_low_density` (closing `TheoremTwoStmt` whenever `1 ≤ λ_* < 2`).
-/

namespace BalancedTreePowers

open Filter Finset SimpleGraph

/-! ## §A.1 Connected Components of `D` and `I \ D`, Edge Count, and Child Selection -/

section TreeComponents

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Connected component of `v` inside the induced subgraph `P.tree[S]` (empty when `v ∉ S`). -/
noncomputable def ConnectedPiece.compOf (P : ConnectedPiece I) (S : Finset I) (v : I) : Finset I := by
  classical
  exact Finset.univ.filter (fun w =>
    ∃ hv : v ∈ S, ∃ hw : w ∈ S, (P.tree.induce (S : Set I)).Reachable ⟨v, hv⟩ ⟨w, hw⟩)

/-- Finset of connected components of the induced subgraph `P.tree[S]`. -/
noncomputable def ConnectedPiece.compsOf (P : ConnectedPiece I) (S : Finset I) : Finset (Finset I) := by
  classical exact S.image (P.compOf S)

lemma ConnectedPiece.mem_compOf_iff (P : ConnectedPiece I) (S : Finset I) {v w : I} :
    w ∈ P.compOf S v ↔
      ∃ hv : v ∈ S, ∃ hw : w ∈ S, (P.tree.induce (S : Set I)).Reachable ⟨v, hv⟩ ⟨w, hw⟩ := by
  classical simp [ConnectedPiece.compOf]

lemma ConnectedPiece.mem_compOf_self (P : ConnectedPiece I) {S : Finset I} {v : I} (hv : v ∈ S) :
    v ∈ P.compOf S v :=
  (P.mem_compOf_iff S).mpr ⟨hv, hv, SimpleGraph.Reachable.refl _⟩

lemma ConnectedPiece.compOf_subset (P : ConnectedPiece I) (S : Finset I) (v : I) :
    P.compOf S v ⊆ S := by
  intro w hw
  rcases (P.mem_compOf_iff S).mp hw with ⟨_, hwS, _⟩
  exact hwS

lemma ConnectedPiece.compOf_eq_of_mem (P : ConnectedPiece I) {S : Finset I} {v w : I}
    (hw : w ∈ P.compOf S v) : P.compOf S w = P.compOf S v := by
  rcases (P.mem_compOf_iff S).mp hw with ⟨hvS, hwS, hvw⟩
  ext z
  simp only [P.mem_compOf_iff S]
  constructor
  · rintro ⟨_, hzS, hwz⟩
    exact ⟨hvS, hzS, hvw.trans hwz⟩
  · rintro ⟨_, hzS, hvz⟩
    exact ⟨hwS, hzS, hvw.symm.trans hvz⟩

lemma ConnectedPiece.compOf_mem_compsOf (P : ConnectedPiece I) {S : Finset I} {v : I} (hv : v ∈ S) :
    P.compOf S v ∈ P.compsOf S := by
  classical exact Finset.mem_image.mpr ⟨v, hv, rfl⟩

lemma ConnectedPiece.compOf_eq_of_mem_compsOf (P : ConnectedPiece I) {S C : Finset I}
    (hC : C ∈ P.compsOf S) {v : I} (hv : v ∈ C) : P.compOf S v = C := by
  classical
  rcases Finset.mem_image.mp hC with ⟨u, _, rfl⟩
  exact P.compOf_eq_of_mem hv

lemma ConnectedPiece.subset_of_mem_compsOf (P : ConnectedPiece I) {S C : Finset I}
    (hC : C ∈ P.compsOf S) : C ⊆ S := by
  classical
  rcases Finset.mem_image.mp hC with ⟨u, _, rfl⟩
  exact P.compOf_subset S u

lemma ConnectedPiece.compOf_isConnectedSub (P : ConnectedPiece I) {S : Finset I} {v : I}
    (hv : v ∈ S) : P.IsConnectedSub (P.compOf S v) := by
  refine ⟨⟨v, P.mem_compOf_self hv⟩, ?_⟩
  have hne : Nonempty (P.compOf S v) := ⟨⟨v, P.mem_compOf_self hv⟩⟩
  refine ⟨fun a b => ?_⟩
  rcases (P.mem_compOf_iff S).mp a.2 with ⟨hvS, haS, hva⟩
  rcases (P.mem_compOf_iff S).mp b.2 with ⟨_, hbS, hvb⟩
  obtain ⟨w⟩ := hva.symm.trans hvb
  have hlift : ∀ {x y : S} (p : (P.tree.induce (S : Set I)).Walk x y)
      (hx : x.1 ∈ P.compOf S v),
      ∃ hy : y.1 ∈ P.compOf S v,
        (P.tree.induce (P.compOf S v : Set I)).Reachable ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
    intro x y p
    induction p with
    | nil => intro hx; exact ⟨hx, SimpleGraph.Reachable.refl _⟩
    | @cons x₁ y₁ z hxy rest ih =>
      intro hx
      have hy : y₁.1 ∈ P.compOf S v := by
        rcases (P.mem_compOf_iff S).mp hx with ⟨hvS', hxS', hvx⟩
        exact (P.mem_compOf_iff S).mpr ⟨hvS', y₁.2, hvx.trans hxy.reachable⟩
      obtain ⟨hz, hreach⟩ := ih hy
      have hadj : (P.tree.induce (P.compOf S v : Set I)).Adj ⟨x₁.1, hx⟩ ⟨y₁.1, hy⟩ := hxy
      refine ⟨hz, SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable hadj) hreach⟩
  obtain ⟨_, hr⟩ := hlift w a.2
  exact hr

lemma ConnectedPiece.compsOf_isConnectedSub (P : ConnectedPiece I) {S C : Finset I}
    (hC : C ∈ P.compsOf S) : P.IsConnectedSub C := by
  classical
  rcases Finset.mem_image.mp hC with ⟨v, hv, rfl⟩
  exact P.compOf_isConnectedSub hv

lemma ConnectedPiece.compsOf_disjoint (P : ConnectedPiece I) {S C₁ C₂ : Finset I}
    (h1 : C₁ ∈ P.compsOf S) (h2 : C₂ ∈ P.compsOf S) (hne : C₁ ≠ C₂) : Disjoint C₁ C₂ := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  exact hne ((P.compOf_eq_of_mem_compsOf h1 hv1).symm.trans (P.compOf_eq_of_mem_compsOf h2 hv2))

lemma ConnectedPiece.biUnion_compsOf (P : ConnectedPiece I) (S : Finset I) :
    (P.compsOf S).biUnion id = S := by
  ext v
  simp only [Finset.mem_biUnion, id_eq]
  constructor
  · rintro ⟨C, hC, hvC⟩
    exact P.subset_of_mem_compsOf hC hvC
  · intro hvS
    exact ⟨P.compOf S v, P.compOf_mem_compsOf hvS, P.mem_compOf_self hvS⟩

lemma ConnectedPiece.sum_card_compsOf (P : ConnectedPiece I) (S : Finset I) :
    ∑ C ∈ P.compsOf S, C.card = S.card := by
  rw [← Finset.card_biUnion (fun C₁ h1 C₂ h2 hne => P.compsOf_disjoint h1 h2 hne)]
  exact congrArg Finset.card (P.biUnion_compsOf S)

lemma ConnectedPiece.mem_comp_of_adj (P : ConnectedPiece I) {S C : Finset I}
    (hC : C ∈ P.compsOf S) {u w : I} (hu : u ∈ C) (hwS : w ∈ S) (hadj : P.tree.Adj u w) :
    w ∈ C := by
  have heq := P.compOf_eq_of_mem_compsOf hC hu
  rw [← heq]
  have huS : u ∈ S := P.subset_of_mem_compsOf hC hu
  exact (P.mem_compOf_iff S).mpr ⟨huS, hwS, SimpleGraph.Adj.reachable hadj⟩

lemma ConnectedPiece.boundaryExt_subset_of_oldComp (P : ConnectedPiece I) {D U : Finset I}
    (hU : U ∈ P.compsOf (Finset.univ \ D)) {y : I} (hy : y ∈ P.boundaryExt U) : y ∈ D := by
  rcases (P.mem_boundaryExt_iff.mp hy) with ⟨hy_notU, u, huU, huy⟩
  by_contra hy_notD
  have hyS : y ∈ Finset.univ \ D := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy_notD⟩
  exact hy_notU (P.mem_comp_of_adj hU huU hyS huy)

lemma ConnectedPiece.oldComp_subset_newComp (P : ConnectedPiece I) {D D' U : Finset I}
    (hsub : D' ⊆ D) (hU : U ∈ P.compsOf (Finset.univ \ D)) {u : I} (hu : u ∈ U) :
    U ⊆ P.compOf (Finset.univ \ D') u := by
  have hSsub : Finset.univ \ D ⊆ Finset.univ \ D' := Finset.sdiff_subset_sdiff Subset.rfl hsub
  have huD' : u ∈ Finset.univ \ D' := hSsub (P.subset_of_mem_compsOf hU hu)
  intro w hw
  have heq := P.compOf_eq_of_mem_compsOf hU hu
  rw [← heq] at hw
  rcases (P.mem_compOf_iff (Finset.univ \ D)).mp hw with ⟨_, hwS, hreach⟩
  obtain ⟨p⟩ := hreach
  have hlift : ∀ {a b : (Finset.univ \ D : Finset I)}
      (q : (P.tree.induce ((Finset.univ \ D : Finset I) : Set I)).Walk a b),
      (P.tree.induce ((Finset.univ \ D' : Finset I) : Set I)).Reachable ⟨a.1, hSsub a.2⟩ ⟨b.1, hSsub b.2⟩ := by
    intro a b q
    induction q with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons x y z hxy _ ih =>
      have hadj : (P.tree.induce ((Finset.univ \ D' : Finset I) : Set I)).Adj ⟨x.1, hSsub x.2⟩ ⟨y.1, hSsub y.2⟩ := hxy
      exact SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable hadj) ih
  exact (P.mem_compOf_iff (Finset.univ \ D')).mpr ⟨huD', hSsub hwS, hlift p⟩

lemma ConnectedPiece.boundaryExt_mem_newComp (P : ConnectedPiece I) {D D' U : Finset I}
    (hsub : D' ⊆ D) (hU : U ∈ P.compsOf (Finset.univ \ D)) {u y : I}
    (hu : u ∈ U) (hy : y ∈ P.boundaryExt U) (hy_notD' : y ∉ D') :
    y ∈ P.compOf (Finset.univ \ D') u := by
  have hU_sub := P.oldComp_subset_newComp hsub hU hu
  have huD' : u ∈ Finset.univ \ D' :=
    Finset.sdiff_subset_sdiff Subset.rfl hsub (P.subset_of_mem_compsOf hU hu)
  have hV_mem : P.compOf (Finset.univ \ D') u ∈ P.compsOf (Finset.univ \ D') :=
    P.compOf_mem_compsOf huD'
  rcases (P.mem_boundaryExt_iff.mp hy) with ⟨_, u', hu'U, hu'y⟩
  exact P.mem_comp_of_adj hV_mem (hU_sub hu'U) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy_notD'⟩) hu'y

/-- **Edge count identity (`powers.tex`, line 1725):**
`∑_{U ∈ compsOf (I \ D)} |∂U| + 1 = c + s`, where `c = |compsOf D|` and `s = |compsOf (I \ D)|`. -/
theorem ConnectedPiece.sum_boundaryExt_card_add_one (P : ConnectedPiece I) (D : Finset I) :
    (∑ U ∈ P.compsOf (Finset.univ \ D), (P.boundaryExt U).card) + 1 =
      (P.compsOf D).card + (P.compsOf (Finset.univ \ D)).card := by
  classical
  let E_all := P.tree.edgeFinset
  let E_D := E_all.filter (fun e => ∀ v ∈ e, v ∈ D)
  let E_old := E_all.filter (fun e => ∀ v ∈ e, v ∉ D)
  let E_cut := E_all.filter (fun e => (∃ u ∈ e, u ∉ D) ∧ (∃ y ∈ e, y ∈ D))
  -- Step 1: Partition `E_all` into `E_D`, `E_old`, and `E_cut`.
  have hcard_all : E_all.card = E_D.card + E_old.card + E_cut.card := by
    have hunion : E_all = E_D ∪ E_old ∪ E_cut := by
      ext e
      simp only [E_D, E_old, E_cut, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro he
        induction e using Sym2.ind with
        | _ a b =>
          by_cases ha : a ∈ D <;> by_cases hb : b ∈ D
          · left; left; exact ⟨he, fun v hv => by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption⟩
          · right; exact ⟨he, ⟨b, Sym2.mem_mk_right _ _, hb⟩, ⟨a, Sym2.mem_mk_left _ _, ha⟩⟩
          · right; exact ⟨he, ⟨a, Sym2.mem_mk_left _ _, ha⟩, ⟨b, Sym2.mem_mk_right _ _, hb⟩⟩
          · left; right; exact ⟨he, fun v hv => by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption⟩
      · rintro ((⟨he, _⟩ | ⟨he, _⟩) | ⟨he, _⟩) <;> exact he
    have hd1 : Disjoint E_D E_old := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      induction e using Sym2.ind with
      | _ a b =>
        exact (Finset.mem_filter.mp h2).2 a (Sym2.mem_mk_left _ _)
          ((Finset.mem_filter.mp h1).2 a (Sym2.mem_mk_left _ _))
    have hd2 : Disjoint (E_D ∪ E_old) E_cut := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      rcases (Finset.mem_filter.mp h2).2 with ⟨⟨u, hu, huD⟩, ⟨y, hy, hyD⟩⟩
      rcases Finset.mem_union.mp h1 with hD | hold
      · exact huD ((Finset.mem_filter.mp hD).2 u hu)
      · exact (Finset.mem_filter.mp hold).2 y hy hyD
    rw [hunion, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  -- Step 2: Helper counting internal edges of ANY subset `S`: `|E(S)| + |compsOf S| = |S|`.
  have hcomp_edges : ∀ S : Finset I,
      (E_all.filter (fun e => ∀ v ∈ e, v ∈ S)).card + (P.compsOf S).card = S.card := by
    intro S
    let ES := E_all.filter (fun e => ∀ v ∈ e, v ∈ S)
    let EC (C : Finset I) : Finset (Sym2 I) := E_all.filter (fun e => ∀ v ∈ e, v ∈ C)
    have hbiU : ES = (P.compsOf S).biUnion EC := by
      ext e
      simp only [ES, EC, E_all, Finset.mem_filter, Finset.mem_biUnion, SimpleGraph.mem_edgeFinset]
      constructor
      · intro ⟨he, hall⟩
        induction e using Sym2.ind with
        | _ a b =>
          have haS : a ∈ S := hall a (Sym2.mem_mk_left _ _)
          have hbS : b ∈ S := hall b (Sym2.mem_mk_right _ _)
          have hC := P.compOf_mem_compsOf haS
          refine ⟨P.compOf S a, hC, he, fun v hv => ?_⟩
          rcases Sym2.mem_iff.mp hv with rfl | rfl
          · exact P.mem_compOf_self haS
          · exact P.mem_comp_of_adj hC (P.mem_compOf_self haS) hbS he
      · rintro ⟨C, hC, he, hall⟩
        exact ⟨he, fun v hv => P.subset_of_mem_compsOf hC (hall v hv)⟩
    have hdisj : Set.PairwiseDisjoint (P.compsOf S : Set (Finset I)) EC := by
      intro C₁ h1 C₂ h2 hne
      change Disjoint (EC C₁) (EC C₂)
      rw [Finset.disjoint_left]
      intro e he1 he2
      induction e using Sym2.ind with
      | _ a b =>
        exact Finset.disjoint_left.mp (P.compsOf_disjoint h1 h2 hne)
          ((Finset.mem_filter.mp he1).2 a (Sym2.mem_mk_left _ _))
          ((Finset.mem_filter.mp he2).2 a (Sym2.mem_mk_left _ _))
    have hEC_tree : ∀ C ∈ P.compsOf S, (EC C).card + 1 = C.card := by
      intro C hC
      have hconn := P.compsOf_isConnectedSub hC
      have ht := edgeCount_of_isTree (P.restrictSub C hconn).isTree
      rw [Fintype.card_coe] at ht
      have heq : edgeCount (P.restrictSub C hconn).tree = (EC C).card := by
        change edgeCount (P.tree.induce (C : Set I)) = (EC C).card
        rw [edgeCount_induce_eq_card_filter]
      omega
    rw [show (E_all.filter (fun e => ∀ v ∈ e, v ∈ S)) = ES from rfl,
      hbiU, Finset.card_biUnion hdisj, ← P.sum_card_compsOf S]
    calc
      (∑ C ∈ P.compsOf S, (EC C).card) + (P.compsOf S).card
          = ∑ C ∈ P.compsOf S, ((EC C).card + 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      _ = ∑ C ∈ P.compsOf S, C.card := Finset.sum_congr rfl hEC_tree
  have hED_eq : E_D.card + (P.compsOf D).card = D.card := hcomp_edges D
  have hEold_eq : E_old.card + (P.compsOf (Finset.univ \ D)).card = (Finset.univ \ D).card := by
    have heq : E_old = E_all.filter (fun e => ∀ v ∈ e, v ∈ Finset.univ \ D) := by
      ext e; simp [E_old]
    rw [heq]; exact hcomp_edges (Finset.univ \ D)
  -- Step 3: Bijection between `E_cut` and `Σ U : compsOf (I \ D), boundaryExt U`!
  have hEcut_eq : E_cut.card = ∑ U ∈ P.compsOf (Finset.univ \ D), (P.boundaryExt U).card := by
    let cutOf (U : Finset I) : Finset (Sym2 I) :=
      if hU : U ∈ P.compsOf (Finset.univ \ D) then
        (P.boundaryExt U).attach.image (fun y => s((P.boundaryNbr (P.compsOf_isConnectedSub hU) y).1, y.1))
      else ∅
    have hbiU : E_cut = (P.compsOf (Finset.univ \ D)).biUnion cutOf := by
      ext e
      simp only [E_cut, E_all, Finset.mem_filter, Finset.mem_biUnion, SimpleGraph.mem_edgeFinset]
      constructor
      · rintro ⟨he, ⟨u, hu, huD⟩, ⟨y, hy, hyD⟩⟩
        have hne : u ≠ y := fun h => huD (h ▸ hyD)
        have he_eq : e = s(u, y) := by
          induction e using Sym2.ind with
          | _ a b =>
            rcases Sym2.mem_iff.mp hu with rfl | rfl <;> rcases Sym2.mem_iff.mp hy with rfl | rfl
            · exact False.elim (hne rfl)
            · rfl
            · exact Sym2.eq_swap
            · exact False.elim (hne rfl)
        subst he_eq
        have huS : u ∈ Finset.univ \ D := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huD⟩
        let U := P.compOf (Finset.univ \ D) u
        have hU : U ∈ P.compsOf (Finset.univ \ D) := P.compOf_mem_compsOf huS
        have hUconn := P.compsOf_isConnectedSub hU
        have huU : u ∈ U := P.mem_compOf_self huS
        have hy_notU : y ∉ U := fun h => (Finset.mem_sdiff.mp (P.subset_of_mem_compsOf hU h)).2 hyD
        have hyB : y ∈ P.boundaryExt U := P.mem_boundaryExt_iff.mpr ⟨hy_notU, u, huU, he⟩
        have hnbr : (P.boundaryNbr hUconn ⟨y, hyB⟩).1 = u :=
          ((P.existsUnique_boundaryNbr hUconn hyB).unique
            ⟨(P.boundaryNbr hUconn ⟨y, hyB⟩).2, P.boundaryNbr_adj hUconn ⟨y, hyB⟩⟩ ⟨huU, he⟩)
        refine ⟨U, hU, ?_⟩
        simp only [cutOf, hU, ↓reduceDIte, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        exact ⟨y, hyB, by rw [hnbr]⟩
      · rintro ⟨U, hU, he⟩
        simp only [cutOf, hU, ↓reduceDIte, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at he
        rcases he with ⟨y, hyB, rfl⟩
        have hUconn := P.compsOf_isConnectedSub hU
        have hadj := P.boundaryNbr_adj hUconn ⟨y, hyB⟩
        have huD : (P.boundaryNbr hUconn ⟨y, hyB⟩).1 ∉ D :=
          (Finset.mem_sdiff.mp (P.subset_of_mem_compsOf hU (P.boundaryNbr hUconn ⟨y, hyB⟩).2)).2
        have hyD : y ∈ D := P.boundaryExt_subset_of_oldComp hU hyB
        exact ⟨hadj, ⟨_, Sym2.mem_mk_left _ _, huD⟩, ⟨y, Sym2.mem_mk_right _ _, hyD⟩⟩
    have hdisj : Set.PairwiseDisjoint (P.compsOf (Finset.univ \ D) : Set (Finset I)) cutOf := by
      intro U₁ h1 U₂ h2 hne
      have h1' : U₁ ∈ P.compsOf (Finset.univ \ D) := Finset.mem_coe.mp h1
      have h2' : U₂ ∈ P.compsOf (Finset.univ \ D) := Finset.mem_coe.mp h2
      change Disjoint (cutOf U₁) (cutOf U₂)
      rw [Finset.disjoint_left]
      intro e he1 he2
      simp only [cutOf, h1', h2', ↓reduceDIte, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at he1 he2
      rcases he1 with ⟨y₁, hy₁, rfl⟩
      rcases he2 with ⟨y₂, hy₂, heq⟩
      have hu1 := (P.boundaryNbr (P.compsOf_isConnectedSub h1') ⟨y₁, hy₁⟩).2
      have hu2 := (P.boundaryNbr (P.compsOf_isConnectedSub h2') ⟨y₂, hy₂⟩).2
      have hy1D := P.boundaryExt_subset_of_oldComp h1' hy₁
      have hu2_notD := (Finset.mem_sdiff.mp (P.subset_of_mem_compsOf h2' hu2)).2
      rcases Sym2.eq_iff.mp heq with ⟨hu_eq, _⟩ | ⟨huy, _⟩
      · exact Finset.disjoint_left.mp (P.compsOf_disjoint h1' h2' hne) hu1 (hu_eq ▸ hu2)
      · exact hu2_notD (huy ▸ hy1D)
    rw [hbiU, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun U hU => ?_
    simp only [cutOf, hU, ↓reduceDIte]
    rw [Finset.card_image_of_injective]
    · exact Finset.card_attach
    · intro y₁ y₂ heq
      have hy1D := P.boundaryExt_subset_of_oldComp hU y₁.2
      have hu2_notD := (Finset.mem_sdiff.mp (P.subset_of_mem_compsOf hU
        (P.boundaryNbr (P.compsOf_isConnectedSub hU) y₂).2)).2
      rcases Sym2.eq_iff.mp heq with ⟨_, hy_eq⟩ | ⟨_, hyu⟩
      · exact Subtype.ext hy_eq
      · exact False.elim (hu2_notD (hyu ▸ hy1D))
  -- Step 4: Combine via `E_all.card + 1 = Fintype.card I` and `D.card + (univ \ D).card = Fintype.card I`!
  have htree_e : E_all.card + 1 = Fintype.card I := by
    have h := edgeCount_of_isTree P.isTree
    rwa [edgeCount_eq_card_edgeFinset] at h
  have hpart_I : D.card + (Finset.univ \ D).card = Fintype.card I := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ D)
    rw [Finset.card_univ] at h
    omega
  omega

/-! ### Rooted-Tree Structure of Connected Subsets & Distinct Pending-Child Selection -/

/-- A vertex `u ∈ U` minimizing distance from `root` in `P.tree`. -/
noncomputable def ConnectedPiece.topVert (P : ConnectedPiece I) (root : I)
    {U : Finset I} (hU : P.IsConnectedSub U) : U :=
  ⟨(Finset.exists_min_image U (P.depth root) hU.1).choose,
   (Finset.exists_min_image U (P.depth root) hU.1).choose_spec.1⟩

lemma ConnectedPiece.depth_topVert_le (P : ConnectedPiece I) (root : I)
    {U : Finset I} (hU : P.IsConnectedSub U) {u : I} (hu : u ∈ U) :
    P.tree.dist root (P.topVert root hU).1 ≤ P.tree.dist root u :=
  (Finset.exists_min_image U (P.depth root) hU.1).choose_spec.2 u hu

lemma ConnectedPiece.topVert_eq_of_mem (P : ConnectedPiece I) {root : I}
    {U : Finset I} (hU : P.IsConnectedSub U) (hroot : root ∈ U) :
    (P.topVert root hU).1 = root := by
  have hle := P.depth_topVert_le root hU hroot
  rw [SimpleGraph.dist_self] at hle
  have h0 : P.tree.dist root (P.topVert root hU).1 = 0 := by omega
  exact ((P.dist_eq_zero_iff root _).mp h0).symm

/-- If `t` is a strict ancestor of `b` (away from `root`), then `t` is a weak ancestor of
`P.parent root b`. -/
lemma ConnectedPiece.isDescendant_parent_of_ne (P : ConnectedPiece I) (root : I) {t b : I}
    (hdesc : P.IsDescendant root t b) (hne : b ≠ t) :
    P.IsDescendant root t (P.parent root b) := by
  obtain ⟨q, hq, _⟩ := P.isTree.existsUnique_path b t
  have hqlen := P.path_length_eq_dist q hq
  cases q with
  | nil => exact False.elim (hne rfl)
  | @cons _ c _ hbc rest =>
    have hrest_len := P.path_length_eq_dist rest hq.of_cons
    simp only [Walk.length_cons] at hqlen
    have hdist_tb : P.tree.dist t b = P.tree.dist t c + 1 := by
      rw [P.tree.dist_comm (u := t) (v := b), P.tree.dist_comm (u := t) (v := c)]
      omega
    rcases P.isTree.dist_eq_dist_add_one_of_adj root hbc with hup | hdn
    · have hc_eq : c = P.parent root b := P.eq_parent_of_isParent ⟨P.tree.symm.symm _ _ hbc, hup⟩
      rw [← hc_eq]
      unfold ConnectedPiece.IsDescendant at hdesc ⊢
      omega
    · exfalso
      have htri := P.dist_triangle root t c
      unfold ConnectedPiece.IsDescendant at hdesc
      omega

/-- Every vertex of a connected subset `U` is a descendant of `topVert root U` in the traversal
away from `root`. -/
lemma ConnectedPiece.isDescendant_topVert (P : ConnectedPiece I) (root : I)
    {U : Finset I} (hU : P.IsConnectedSub U) {u : I} (hu : u ∈ U) :
    P.IsDescendant root (P.topVert root hU).1 u := by
  let t := P.topVert root hU
  obtain ⟨w⟩ := hU.2 ⟨u, hu⟩ t
  have hrev : ∀ {v z : U} (q : (P.tree.induce (U : Set I)).Walk v z),
      z = t → P.IsDescendant root t.1 v.1 := by
    intro v z q
    induction q with
    | nil => rintro rfl; exact P.isDescendant_refl root t.1
    | @cons a b _ hab _ ih =>
      intro hzt
      have ih' := ih hzt
      have hab' : P.tree.Adj a.1 b.1 := hab
      rcases P.isTree.dist_eq_dist_add_one_of_adj root hab' with hup | hdn
      · exact P.isDescendant_trans ih' (P.isDescendant_of_isParent ⟨P.tree.symm.symm _ _ hab', hup⟩)
      · by_cases hbt : b.1 = t.1
        · exfalso
          have hle := P.depth_topVert_le root hU a.2
          change P.tree.dist root t.1 ≤ P.tree.dist root a.1 at hle
          rw [hbt] at hdn
          omega
        · have ha_par : a.1 = P.parent root b.1 := P.eq_parent_of_isParent ⟨hab', hdn⟩
          rw [ha_par]
          exact P.isDescendant_parent_of_ne root ih' hbt
  exact hrev w rfl

/-- For every non-top vertex `u ∈ U` of a connected subset `U`, its parent toward `root` lies in `U`. -/
lemma ConnectedPiece.parent_mem_of_ne_topVert (P : ConnectedPiece I) (root : I)
    {U : Finset I} (hU : P.IsConnectedSub U) {u : I} (hu : u ∈ U)
    (hne : u ≠ (P.topVert root hU).1) : P.parent root u ∈ U := by
  let t := P.topVert root hU
  obtain ⟨q_raw⟩ := hU.2 ⟨u, hu⟩ t
  let qU := q_raw.bypass
  have hqU_path : qU.IsPath := q_raw.bypass_isPath
  let emb : P.tree.induce (U : Set I) ↪g P.tree := SimpleGraph.Embedding.induce (U : Set I)
  have hdesc := P.isDescendant_topVert root hU hu
  have hstep : ∀ {a b : U} (q : (P.tree.induce (U : Set I)).Walk a b),
      q.IsPath → a.1 = u → b = t → P.parent root u ∈ U := by
    intro a b q hqp ha hb
    cases q with
    | nil => exact False.elim (hne (ha.symm.trans (congrArg Subtype.val hb)))
    | @cons _ c _ huc rest =>
      subst hb
      have hq_map : ((Walk.cons huc rest).map emb.toHom).IsPath := hqp.map emb.injective
      have hrest_path : rest.IsPath := hqp.of_cons
      have hrest_map : (rest.map emb.toHom).IsPath := hrest_path.map emb.injective
      have hlen1 := P.path_length_eq_dist ((Walk.cons huc rest).map emb.toHom) hq_map
      have hlen2 := P.path_length_eq_dist (rest.map emb.toHom) hrest_map
      rw [Walk.map_cons, Walk.length_cons] at hlen1
      change (rest.map emb.toHom).length + 1 = P.tree.dist a.1 t.1 at hlen1
      change (rest.map emb.toHom).length = P.tree.dist c.1 t.1 at hlen2
      rw [ha] at hlen1
      have hdist_tu : P.tree.dist t.1 u = P.tree.dist t.1 c.1 + 1 := by
        rw [P.tree.dist_comm (u := t.1) (v := u), P.tree.dist_comm (u := t.1) (v := c.1)]
        omega
      have huc' : P.tree.Adj u c.1 := ha ▸ huc
      rcases P.isTree.dist_eq_dist_add_one_of_adj root huc' with hup | hdn
      · have hc_eq : c.1 = P.parent root u := P.eq_parent_of_isParent ⟨P.tree.symm.symm _ _ huc', hup⟩
        rw [← hc_eq]
        exact c.2
      · exfalso
        have htri := P.dist_triangle root t.1 c.1
        unfold ConnectedPiece.IsDescendant at hdesc
        change P.tree.dist root t.1 + P.tree.dist t.1 u = P.tree.dist root u at hdesc
        omega
  exact hstep qU hqU_path rfl rfl

/-- Inside a connected subset `U`, the restricted parent agrees with the ambient parent from `root`
at every non-top vertex `u ∈ U`. -/
lemma ConnectedPiece.restrictSub_parent_eq (P : ConnectedPiece I) (root : I)
    {U : Finset I} (hU : P.IsConnectedSub U) {u : U} (hne : u ≠ P.topVert root hU) :
    ((P.restrictSub U hU).parent (P.topVert root hU) u).1 = P.parent root u.1 := by
  let t := P.topVert root hU
  have hne1 : u.1 ≠ t.1 := fun h => hne (Subtype.ext h)
  have hpar_mem : P.parent root u.1 ∈ U := P.parent_mem_of_ne_topVert root hU u.2 hne1
  have hu_ne_root : u.1 ≠ root := by
    intro h0
    have hle := P.depth_topVert_le root hU u.2
    change P.tree.dist root t.1 ≤ P.tree.dist root u.1 at hle
    rw [h0, SimpleGraph.dist_self] at hle
    exact hne1 (h0.trans ((P.dist_eq_zero_iff root t.1).mp (by omega)))
  have hpar_adj : (P.restrictSub U hU).tree.Adj ⟨P.parent root u.1, hpar_mem⟩ u :=
    P.parent_adj root hu_ne_root
  let emb : (P.restrictSub U hU).tree ↪g P.tree := SimpleGraph.Embedding.induce (U : Set I)
  have hdist_eq : ∀ a b : U, (P.restrictSub U hU).tree.dist a b = P.tree.dist a.1 b.1 := by
    intro a b
    obtain ⟨q, hq, _⟩ := (P.restrictSub U hU).isTree.existsUnique_path a b
    have h1 := (P.restrictSub U hU).path_length_eq_dist q hq
    have h2 := P.path_length_eq_dist (q.map emb.toHom) (hq.map emb.injective)
    rw [Walk.length_map] at h2
    change q.length = P.tree.dist a.1 b.1 at h2
    omega
  have hdesc_u := P.isDescendant_topVert root hU u.2
  have hdesc_p := P.isDescendant_parent_of_ne root hdesc_u hne1
  have hdp := P.dist_parent_add_one root hu_ne_root
  have hisP : (P.restrictSub U hU).IsParent t ⟨P.parent root u.1, hpar_mem⟩ u := by
    refine ⟨hpar_adj, ?_⟩
    rw [hdist_eq t u, hdist_eq t ⟨P.parent root u.1, hpar_mem⟩]
    unfold ConnectedPiece.IsDescendant at hdesc_u hdesc_p
    change P.tree.dist root t.1 + P.tree.dist t.1 u.1 = P.tree.dist root u.1 at hdesc_u
    change P.tree.dist root t.1 + P.tree.dist t.1 (P.parent root u.1) = P.tree.dist root (P.parent root u.1) at hdesc_p
    dsimp only
    omega
  exact (congrArg Subtype.val ((P.restrictSub U hU).eq_parent_of_isParent hisP)).symm

/-- If `root ∉ U`, then the parent of `topVert root U` lies in `P.boundaryExt U`. -/
lemma ConnectedPiece.parent_topVert_mem_boundaryExt (P : ConnectedPiece I) {root : I}
    {U : Finset I} (hU : P.IsConnectedSub U) (hroot : root ∉ U) :
    P.parent root (P.topVert root hU).1 ∈ P.boundaryExt U := by
  let t := P.topVert root hU
  have ht_ne : t.1 ≠ root := fun h => hroot (h ▸ t.2)
  have hadj : P.tree.Adj (P.parent root t.1) t.1 := P.parent_adj root ht_ne
  have hdist := P.dist_parent_add_one root ht_ne
  have hnotU : P.parent root t.1 ∉ U := by
    intro hmem
    have hle := P.depth_topVert_le root hU hmem
    change P.tree.dist root t.1 ≤ P.tree.dist root (P.parent root t.1) at hle
    omega
  exact P.mem_boundaryExt_iff.mpr ⟨hnotU, t.1, t.2, P.tree.symm.symm _ _ hadj⟩

/-- Every exterior boundary vertex `y ∈ P.boundaryExt U` OTHER than `parent root (topVert root U)`
is a child of its unique neighbour `boundaryNbr hU y ∈ U` in the traversal from `root`. -/
lemma ConnectedPiece.isParent_boundaryNbr_of_ne_topParent (P : ConnectedPiece I) {root : I}
    {U : Finset I} (hU : P.IsConnectedSub U) (_hroot : root ∉ U)
    {y : P.boundaryExt U} (hne : y.1 ≠ P.parent root (P.topVert root hU).1) :
    P.IsParent root (P.boundaryNbr hU y).1 y.1 := by
  let u := P.boundaryNbr hU y
  have hadj : P.tree.Adj u.1 y.1 := P.boundaryNbr_adj hU y
  rcases P.isTree.dist_eq_dist_add_one_of_adj root hadj with hup | hdn
  · exfalso
    have hy_par : y.1 = P.parent root u.1 := P.eq_parent_of_isParent ⟨P.tree.symm.symm _ _ hadj, hup⟩
    by_cases hut : u.1 = (P.topVert root hU).1
    · exact hne (hy_par.trans (congrArg (P.parent root) hut))
    · have hyU : y.1 ∈ U := hy_par ▸ P.parent_mem_of_ne_topVert root hU u.2 hut
      exact (P.mem_boundaryExt_iff.mp y.2).1 hyU
  · exact ⟨hadj, hdn⟩

/-- For any connected subset `U` and any `u₀ ∈ U`, `U ∪ P.boundaryExt U` is ancestor-closed from `u₀`,
and every `y ∈ P.boundaryExt U` has `P.parent u₀ y = (P.boundaryNbr hU y).1`. -/
lemma ConnectedPiece.union_boundaryExt_isAncestorClosed (P : ConnectedPiece I)
    {U : Finset I} (hU : P.IsConnectedSub U) {u₀ : I} (hu₀ : u₀ ∈ U) :
    P.IsAncestorClosed u₀ (U ∪ P.boundaryExt U) ∧
      ∀ y : P.boundaryExt U, P.parent u₀ y.1 = (P.boundaryNbr hU y).1 := by
  have htop : (P.topVert u₀ hU).1 = u₀ := P.topVert_eq_of_mem hU hu₀
  have hpar_y : ∀ y : P.boundaryExt U, P.parent u₀ y.1 = (P.boundaryNbr hU y).1 := by
    intro y
    let u := P.boundaryNbr hU y
    have hadj : P.tree.Adj u.1 y.1 := P.boundaryNbr_adj hU y
    rcases P.isTree.dist_eq_dist_add_one_of_adj u₀ hadj with hup | hdn
    · exfalso
      by_cases hu0 : u.1 = u₀
      · rw [hu0, SimpleGraph.dist_self] at hup; omega
      · have hy_par : y.1 = P.parent u₀ u.1 := P.eq_parent_of_isParent ⟨P.tree.symm.symm _ _ hadj, hup⟩
        have hyU : y.1 ∈ U := hy_par ▸ P.parent_mem_of_ne_topVert u₀ hU u.2 (htop.symm ▸ hu0)
        exact (P.mem_boundaryExt_iff.mp y.2).1 hyU
    · exact (P.eq_parent_of_isParent ⟨hadj, hdn⟩).symm
  refine ⟨⟨Finset.mem_union_left _ hu₀, fun z hz hne => ?_⟩, hpar_y⟩
  rcases Finset.mem_union.mp hz with hzU | hzB
  · exact Finset.mem_union_left _ (P.parent_mem_of_ne_topVert u₀ hU hzU (htop.symm ▸ hne))
  · rw [hpar_y ⟨z, hzB⟩]
    exact Finset.mem_union_left _ (P.boundaryNbr hU ⟨z, hzB⟩).2

/-- **Distinct pending-child selection (`powers.tex`, lines 1726–1730):**
Given `root ∈ D` and that every old component `U ∈ P.compsOf (I \ D)` has `P.HasTwoExtNbrs U`,
each old component `U` admits a pending child `selY U ∈ P.boundaryExt U` (with `parent root (selY U) ∈ U`),
and the chosen vertices `(selY U).1 ∈ D` are pairwise distinct across distinct old components `U`. -/
theorem ConnectedPiece.exists_distinct_child_selection (P : ConnectedPiece I) {D : Finset I}
    {root : I} (hroot : root ∈ D)
    (htwo : ∀ U ∈ P.compsOf (Finset.univ \ D), P.HasTwoExtNbrs U) :
    ∃ selY : ∀ U : P.compsOf (Finset.univ \ D), P.boundaryExt U.1,
      Function.Injective (fun U : P.compsOf (Finset.univ \ D) => (selY U).1) ∧
      ∀ U : P.compsOf (Finset.univ \ D),
        P.IsParent root (P.boundaryNbr (P.compsOf_isConnectedSub U.2) (selY U)).1 (selY U).1 := by
  classical
  have hex : ∀ U : P.compsOf (Finset.univ \ D), ∃ y : P.boundaryExt U.1,
      P.IsParent root (P.boundaryNbr (P.compsOf_isConnectedSub U.2) y).1 y.1 := by
    intro U
    have hU := P.compsOf_isConnectedSub U.2
    have hroot_notU : root ∉ U.1 :=
      fun h => (Finset.mem_sdiff.mp (P.subset_of_mem_compsOf U.2 h)).2 hroot
    rcases htwo U.1 U.2 with ⟨x, hxU, hcard⟩
    obtain ⟨y₁, hy₁_f, y₂, hy₂_f, hne12⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le (by omega) hcard)
    have hy₁ : y₁ ∈ P.boundaryExt U.1 := P.mem_boundaryExt_iff.mpr
      ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hy₁_f).1).2, x, hxU, (Finset.mem_filter.mp hy₁_f).2⟩
    have hy₂ : y₂ ∈ P.boundaryExt U.1 := P.mem_boundaryExt_iff.mpr
      ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hy₂_f).1).2, x, hxU, (Finset.mem_filter.mp hy₂_f).2⟩
    let p_top := P.parent root (P.topVert root hU).1
    by_cases h1 : y₁ = p_top
    · refine ⟨⟨y₂, hy₂⟩, P.isParent_boundaryNbr_of_ne_topParent hU hroot_notU ?_⟩
      exact fun h2 => hne12 (h1.trans h2.symm)
    · exact ⟨⟨y₁, hy₁⟩, P.isParent_boundaryNbr_of_ne_topParent hU hroot_notU h1⟩
  choose selY hselY using hex
  refine ⟨selY, fun U₁ U₂ heq => ?_, hselY⟩
  dsimp only at heq
  have hp1 : (P.boundaryNbr (P.compsOf_isConnectedSub U₁.2) (selY U₁)).1 = P.parent root (selY U₁).1 :=
    P.eq_parent_of_isParent (hselY U₁)
  have hp2 : (P.boundaryNbr (P.compsOf_isConnectedSub U₂.2) (selY U₂)).1 = P.parent root (selY U₂).1 :=
    P.eq_parent_of_isParent (hselY U₂)
  have hmem1 : P.parent root (selY U₁).1 ∈ U₁.1 :=
    hp1 ▸ (P.boundaryNbr (P.compsOf_isConnectedSub U₁.2) (selY U₁)).2
  have hmem2 : P.parent root (selY U₁).1 ∈ U₂.1 := by
    rw [heq, ← hp2]
    exact (P.boundaryNbr (P.compsOf_isConnectedSub U₂.2) (selY U₂)).2
  by_contra hneU
  exact Finset.disjoint_left.mp (P.compsOf_disjoint U₁.2 U₂.2 (fun h => hneU (Subtype.ext h))) hmem1 hmem2

end TreeComponents

/-! ## §A.2 Unrestricted Local-Label Base Law, `regLaw` Marginal, and `eq:forest` -/

section ForestFactorization

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Helper: every vertex `u ∈ U ∈ P.compsOf (Finset.univ \ D)` satisfies `u ∉ D`. -/
lemma ConnectedPiece.notMem_of_mem_oldComp (P : ConnectedPiece I) {D U : Finset I}
    (hU : U ∈ P.compsOf (Finset.univ \ D)) {u : I} (hu : u ∈ U) : u ∉ D :=
  (Finset.mem_sdiff.mp (P.subset_of_mem_compsOf hU hu)).2

/-- Unrestricted base law at stage `D` (`powers.tex`, lines 1704–1709):
draw the stationary tree walk `X ~ walkLaw`, and conditionally on `X` draw labels
`f_U ~ K U (X|_U)` independently across old components `U ∈ P.compsOf (I \ D)`. -/
noncomputable def lowBaseLaw {n : ℕ} (H : PrunedHost n) (P : ConnectedPiece I) (origin : I)
    (flip : Bool) (D : Finset I)
    (K : ∀ U : P.compsOf (Finset.univ \ D), (U.1 → Fin n) → (U.1 → Fin n) → ℝ) :
    ((I → Fin n) × ({u : I // u ∉ D} → Fin n)) → ℝ :=
  fun ω => H.walkLaw P origin flip ω.1 *
    ∏ U : P.compsOf (Finset.univ \ D),
      K U (fun z => ω.1 z.1) (fun z => ω.2 ⟨z.1, P.notMem_of_mem_oldComp U.2 z.2⟩)

/-- Canonical decomposition of `{u : I // u ∉ D} → Fin n` into per-old-component blocks. -/
noncomputable def oldBlockEquiv (P : ConnectedPiece I) (D : Finset I) (n : ℕ) :
    ({u : I // u ∉ D} → Fin n) ≃ ∀ U : P.compsOf (Finset.univ \ D), (U.1 → Fin n) where
  toFun := fun f U z => f ⟨z.1, P.notMem_of_mem_oldComp U.2 z.2⟩
  invFun := fun g u =>
    let huS : u.1 ∈ Finset.univ \ D := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, u.2⟩
    g ⟨P.compOf (Finset.univ \ D) u.1, P.compOf_mem_compsOf huS⟩ ⟨u.1, P.mem_compOf_self huS⟩
  left_inv := fun f => by
    funext ⟨u, hu⟩
    rfl
  right_inv := fun g => by
    funext U ⟨z, hz⟩
    have hzS : z ∈ Finset.univ \ D := P.subset_of_mem_compsOf U.2 hz
    have hUeq : (⟨P.compOf (Finset.univ \ D) z, P.compOf_mem_compsOf hzS⟩ :
        P.compsOf (Finset.univ \ D)) = U := Subtype.ext (P.compOf_eq_of_mem_compsOf U.2 hz)
    cases hUeq
    rfl

/-- Canonical decomposition of `I → Fin n` into pending vertices `D → Fin n` and per-old-component
interior assignments `∀ U : oldComps, U → Fin n`. -/
noncomputable def walkSplitEquiv (P : ConnectedPiece I) (D : Finset I) (n : ℕ) :
    (I → Fin n) ≃ (D → Fin n) × (∀ U : P.compsOf (Finset.univ \ D), (U.1 → Fin n)) where
  toFun := fun x => (fun z => x z.1, fun U z => x z.1)
  invFun := fun q z =>
    if hz : z ∈ D then q.1 ⟨z, hz⟩
    else
      let hzS : z ∈ Finset.univ \ D := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz⟩
      q.2 ⟨P.compOf (Finset.univ \ D) z, P.compOf_mem_compsOf hzS⟩ ⟨z, P.mem_compOf_self hzS⟩
  left_inv := fun x => by
    funext z
    by_cases hz : z ∈ D <;> simp [hz]
  right_inv := fun ⟨xD, xOld⟩ => by
    refine Prod.ext (funext fun ⟨z, hz⟩ => by simp [hz]) (funext fun U => funext fun ⟨z, hz⟩ => ?_)
    have hz_notD : z ∉ D := P.notMem_of_mem_oldComp U.2 hz
    have hzS : z ∈ Finset.univ \ D := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz_notD⟩
    simp only [hz_notD, ↓reduceDIte]
    have hUeq : (⟨P.compOf (Finset.univ \ D) z, P.compOf_mem_compsOf hzS⟩ :
        P.compsOf (Finset.univ \ D)) = U := Subtype.ext (P.compOf_eq_of_mem_compsOf U.2 hz)
    cases hUeq
    rfl

lemma lowBaseLaw_isProb {n : ℕ} (H : PrunedHost n) (P : ConnectedPiece I) (origin : I)
    (flip : Bool) (D : Finset I)
    (K : ∀ U : P.compsOf (Finset.univ \ D), (U.1 → Fin n) → (U.1 → Fin n) → ℝ)
    (hK : ∀ U x_U, IsProb (K U x_U)) :
    IsProb (lowBaseLaw H P origin flip D K) := by
  classical
  refine ⟨fun ω => mul_nonneg (H.walkLaw_nonneg P origin flip ω.1)
    (Finset.prod_nonneg fun U _ => (hK U _).1 _), ?_⟩
  unfold lowBaseLaw
  rw [Fintype.sum_prod_type]
  have hinner : ∀ x : I → Fin n,
      (∑ f : {u : I // u ∉ D} → Fin n,
        H.walkLaw P origin flip x *
          ∏ U : P.compsOf (Finset.univ \ D),
            K U (fun z => x z.1) (fun z => f ⟨z.1, P.notMem_of_mem_oldComp U.2 z.2⟩)) =
      H.walkLaw P origin flip x := by
    intro x
    rw [← Finset.mul_sum]
    have hsum1 : (∑ f : {u : I // u ∉ D} → Fin n,
        ∏ U : P.compsOf (Finset.univ \ D),
          K U (fun z => x z.1) (fun z => f ⟨z.1, P.notMem_of_mem_oldComp U.2 z.2⟩)) = 1 := by
      rw [Fintype.sum_equiv (oldBlockEquiv P D n)
        (fun f => ∏ U : P.compsOf (Finset.univ \ D),
          K U (fun z => x z.1) (fun z => f ⟨z.1, P.notMem_of_mem_oldComp U.2 z.2⟩))
        (fun g => ∏ U : P.compsOf (Finset.univ \ D), K U (fun z => x z.1) (g U)) (fun _ => rfl)]
      rw [← Fintype.prod_sum (fun (U : P.compsOf (Finset.univ \ D)) (gU : U.1 → Fin n) =>
        K U (fun z => x z.1) gU)]
      exact Finset.prod_eq_one fun U _ => (hK U _).2
    rw [hsum1, mul_one]
  simp_rw [hinner]
  exact (H.walkLaw_isProb P origin flip).2

/-- Marginalizing `lowBaseLaw` onto `(X, f_U)` for a single old component `U` integrates out all
other old components `U' ≠ U` cleanly. -/
lemma marginal_lowBaseLaw_walk_and_comp {n : ℕ} (H : PrunedHost n) (P : ConnectedPiece I)
    (origin : I) (flip : Bool) (D : Finset I)
    (K : ∀ U : P.compsOf (Finset.univ \ D), (U.1 → Fin n) → (U.1 → Fin n) → ℝ)
    (hK : ∀ U x_U, IsProb (K U x_U))
    (U : P.compsOf (Finset.univ \ D)) (x : I → Fin n) (fU : U.1 → Fin n) :
    marginal (lowBaseLaw H P origin flip D K)
      (fun ω => (ω.1, fun z : U.1 => ω.2 ⟨z.1, P.notMem_of_mem_oldComp U.2 z.2⟩)) (x, fU) =
      H.walkLaw P origin flip x * K U (fun z => x z.1) fU := by
  classical
  unfold marginal lowBaseLaw
  rw [Fintype.sum_prod_type]
  trans (∑ f : {u : I // u ∉ D} → Fin n,
      if (fun z : U.1 => f ⟨z.1, P.notMem_of_mem_oldComp U.2 z.2⟩) = fU then
        H.walkLaw P origin flip x *
          ∏ U' : P.compsOf (Finset.univ \ D),
            K U' (fun z => x z.1) (fun z => f ⟨z.1, P.notMem_of_mem_oldComp U'.2 z.2⟩)
      else 0)
  · trans (∑ x' : I → Fin n, if x' = x then
        ∑ f : {u : I // u ∉ D} → Fin n,
          if (fun z : U.1 => f ⟨z.1, P.notMem_of_mem_oldComp U.2 z.2⟩) = fU then
            H.walkLaw P origin flip x' *
              ∏ U' : P.compsOf (Finset.univ \ D),
                K U' (fun z => x' z.1) (fun z => f ⟨z.1, P.notMem_of_mem_oldComp U'.2 z.2⟩)
          else 0
      else 0)
    · refine Finset.sum_congr rfl fun x' _ => ?_
      by_cases hx : x' = x
      · subst hx
        simp only [↓reduceIte]
        refine Finset.sum_congr rfl fun f _ => ?_
        by_cases hf : (fun z : U.1 => f ⟨z.1, P.notMem_of_mem_oldComp U.2 z.2⟩) = fU <;> simp [hf]
      · simp only [hx, ↓reduceIte]
        refine Finset.sum_eq_zero fun f _ => ?_
        have hne : (x', fun z : U.1 => f ⟨z.1, P.notMem_of_mem_oldComp U.2 z.2⟩) ≠ (x, fU) :=
          fun h => hx (congrArg Prod.fst h)
        simp [hne]
    · simp
  · let eU : ({u : I // u ∉ D} → Fin n) ≃
        (U.1 → Fin n) × (∀ U' : {W : P.compsOf (Finset.univ \ D) // W ≠ U}, (U'.1.1 → Fin n)) :=
      (oldBlockEquiv P D n).trans {
        toFun := fun g => (g U, fun U' => g U'.1)
        invFun := fun p U' => if h : U' = U then h ▸ p.1 else p.2 ⟨U', h⟩
        left_inv := fun g => by
          funext U'
          by_cases h : U' = U
          · subst h; simp
          · simp [h]
        right_inv := fun ⟨gU, gRest⟩ => by
          refine Prod.ext (by simp) (funext fun ⟨U', hne⟩ => by simp [hne])
      }
    rw [← Fintype.sum_equiv eU.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
    trans (∑ gU : U.1 → Fin n, if gU = fU then H.walkLaw P origin flip x * K U (fun z => x z.1) gU else 0)
    · refine Finset.sum_congr rfl fun gU _ => ?_
      have hcoord : ∀ gRest,
          (fun z : U.1 => (eU.symm (gU, gRest)) ⟨z.1, P.notMem_of_mem_oldComp U.2 z.2⟩) = gU := by
        intro gRest
        have h := congrArg Prod.fst (eU.apply_symm_apply (gU, gRest))
        simpa [eU, oldBlockEquiv] using h
      by_cases hg : gU = fU
      · subst hg
        simp only [hcoord, ↓reduceIte]
        have hfac : ∀ gRest : ∀ U' : {W : P.compsOf (Finset.univ \ D) // W ≠ U}, (U'.1.1 → Fin n),
            H.walkLaw P origin flip x *
              ∏ U' : P.compsOf (Finset.univ \ D),
                K U' (fun z => x z.1)
                  (fun z => (eU.symm (gU, gRest)) ⟨z.1, P.notMem_of_mem_oldComp U'.2 z.2⟩) =
            (H.walkLaw P origin flip x * K U (fun z => x z.1) gU) *
              ∏ U' : {W : P.compsOf (Finset.univ \ D) // W ≠ U},
                K U'.1 (fun z => x z.1) (gRest U') := by
          intro gRest
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ U), hcoord gRest, ← mul_assoc]
          congr 1
          refine Finset.prod_bij
            (fun U' hU' => (⟨U', (Finset.mem_erase.mp hU').1⟩ : {W : P.compsOf (Finset.univ \ D) // W ≠ U}))
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun U' _ => ⟨U'.1, Finset.mem_erase.mpr ⟨U'.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
            (fun U' hU' => ?_)
          have hne := (Finset.mem_erase.mp hU').1
          have h2 := congrFun (congrArg Prod.snd (eU.apply_symm_apply (gU, gRest))) ⟨U', hne⟩
          simpa [eU, oldBlockEquiv] using congrArg (K U' (fun z => x z.1)) h2
        simp_rw [hfac, ← Finset.mul_sum]
        have hprod1 : ∑ gRest : ∀ U' : {W : P.compsOf (Finset.univ \ D) // W ≠ U}, (U'.1.1 → Fin n),
            ∏ U' : {W : P.compsOf (Finset.univ \ D) // W ≠ U}, K U'.1 (fun z => x z.1) (gRest U') = 1 := by
          rw [← Fintype.prod_sum (fun (U' : {W : P.compsOf (Finset.univ \ D) // W ≠ U})
            (h : U'.1.1 → Fin n) => K U'.1 (fun z => x z.1) h)]
          exact Finset.prod_eq_one fun U' _ => (hK U'.1 _).2
        rw [hprod1, mul_one]
      · simp only [hcoord, hg, ↓reduceIte, Finset.sum_const_zero]
    · simp

/-- Canonical representative vertex of a connected subset `U` (avoiding `Finset.Nonempty.choose`
proof-abstraction mismatch). -/
noncomputable def ConnectedPiece.repVert (P : ConnectedPiece I) {U : Finset I}
    (hU : P.IsConnectedSub U) : U :=
  ⟨Exists.choose (show ∃ x, x ∈ U from hU.1), Exists.choose_spec (show ∃ x, x ∈ U from hU.1)⟩

/-- Inner law on an old component `U` (`(X_U, F_U)` with `r_z = 1` promoted to `Fin (P.r z) → Fin n`),
used to feed `registration_of_diffuse_component` and `ne_univ_of_diffuse_component`. -/
noncomputable def compInnerLaw {n : ℕ} (H : PrunedHost n) (P : ConnectedPiece I) (flip : Bool)
    {D : Finset I} (U : P.compsOf (Finset.univ \ D))
    (K_U : (U.1 → Fin n) → (U.1 → Fin n) → ℝ) :
    ((U.1 → Fin n) × (∀ z : U.1, Fin (P.r z.1) → Fin n)) → ℝ :=
  let hU := P.compsOf_isConnectedSub U.2
  fun p => H.walkLaw (P.restrictSub U.1 hU) (P.repVert hU) flip p.1 *
    K_U p.1 (fun z => p.2 z ⟨0, P.r_pos z.1⟩)

lemma compInnerLaw_isProb {n : ℕ} (H : PrunedHost n) (P : ConnectedPiece I) (flip : Bool)
    (hr1 : ∀ z : I, P.r z = 1)
    {D : Finset I} (U : P.compsOf (Finset.univ \ D))
    {K_U : (U.1 → Fin n) → (U.1 → Fin n) → ℝ} (hKU : ∀ x_U, IsProb (K_U x_U)) :
    IsProb (compInnerLaw H P flip U K_U) := by
  classical
  let hU := P.compsOf_isConnectedSub U.2
  let u₀ : U.1 := P.repVert hU
  let eF : (∀ z : U.1, Fin (P.r z.1) → Fin n) ≃ (U.1 → Fin n) := {
    toFun := fun f z => f z ⟨0, P.r_pos z.1⟩
    invFun := fun g z _ => g z
    left_inv := fun f => by
      funext z i
      have hi : i = ⟨0, P.r_pos z.1⟩ := by
        apply Fin.ext; have h1 := hr1 z.1; have h2 := i.2; omega
      rw [hi]
    right_inv := fun _ => rfl
  }
  refine ⟨fun p => mul_nonneg (H.walkLaw_nonneg _ _ _ _) ((hKU _).1 _), ?_⟩
  unfold compInnerLaw
  rw [Fintype.sum_prod_type]
  have hinner : ∀ x_U : U.1 → Fin n,
      (∑ f : ∀ z : U.1, Fin (P.r z.1) → Fin n,
        H.walkLaw (P.restrictSub U.1 hU) u₀ flip x_U * K_U x_U (eF f)) =
      H.walkLaw (P.restrictSub U.1 hU) u₀ flip x_U := by
    intro x_U
    rw [← Finset.mul_sum, Fintype.sum_equiv eF _ (fun g => K_U x_U g) (fun _ => rfl),
      (hKU x_U).2, mul_one]
  trans (∑ x_U : U.1 → Fin n, H.walkLaw (P.restrictSub U.1 hU) u₀ flip x_U)
  · exact Finset.sum_congr rfl fun x_U _ => hinner x_U
  · exact (H.walkLaw_isProb (P.restrictSub U.1 hU) u₀ flip).2

lemma compInnerLaw_marginal {n : ℕ} (H : PrunedHost n) (P : ConnectedPiece I) (flip : Bool)
    (hr1 : ∀ z : I, P.r z = 1)
    {D : Finset I} (U : P.compsOf (Finset.univ \ D))
    {K_U : (U.1 → Fin n) → (U.1 → Fin n) → ℝ} (hKU : ∀ x_U, IsProb (K_U x_U))
    (u : U.1) (a : Fin n) :
    marginal (compInnerLaw H P flip U K_U) (fun p => p.1 u) a =
      H.nuClass (xor (P.isA u.1) flip) a := by
  classical
  let hU := P.compsOf_isConnectedSub U.2
  let u₀ : U.1 := P.repVert hU
  let eF : (∀ z : U.1, Fin (P.r z.1) → Fin n) ≃ (U.1 → Fin n) := {
    toFun := fun f z => f z ⟨0, P.r_pos z.1⟩
    invFun := fun g z _ => g z
    left_inv := fun f => by
      funext z i
      have hi : i = ⟨0, P.r_pos z.1⟩ := by
        apply Fin.ext; have h1 := hr1 z.1; have h2 := i.2; omega
      rw [hi]
    right_inv := fun _ => rfl
  }
  unfold marginal compInnerLaw
  rw [Fintype.sum_prod_type]
  trans (∑ x_U : U.1 → Fin n, if x_U u = a then H.walkLaw (P.restrictSub U.1 hU) u₀ flip x_U else 0)
  · refine Finset.sum_congr rfl fun x_U _ => ?_
    by_cases hx : x_U u = a
    · simp only [hx, ↓reduceIte, ← Finset.mul_sum]
      change H.walkLaw (P.restrictSub U.1 hU) u₀ flip x_U *
          (∑ f : ∀ z : U.1, Fin (P.r z.1) → Fin n, K_U x_U (eF f)) = _
      rw [Fintype.sum_equiv eF _ (fun g => K_U x_U g) (fun _ => rfl), (hKU x_U).2, mul_one]
    · simp [hx]
  · have hmarg := congrFun (H.walkLaw_marginal (P.restrictSub U.1 hU) u₀ u flip) a
    unfold marginal at hmarg
    change _ = H.nuClass (P.isA u.1 ^^ flip) a at hmarg
    rw [← hmarg]
    refine Finset.sum_congr rfl fun x_U _ => by by_cases h : x_U u = a <;> simp [h]

/-- Exact `regLaw` marginal of `lowBaseLaw` on `(X_U, F_U, X_{∂U})` for any old component `U`. -/
theorem marginal_lowBaseLaw_eq_regLaw {n : ℕ} (H : PrunedHost n) (P : ConnectedPiece I)
    (origin : I) (flip : Bool) (hr1 : ∀ z : I, P.r z = 1) (D : Finset I)
    (K : ∀ U : P.compsOf (Finset.univ \ D), (U.1 → Fin n) → (U.1 → Fin n) → ℝ)
    (hK : ∀ U x_U, IsProb (K U x_U))
    (U : P.compsOf (Finset.univ \ D)) :
    marginal (lowBaseLaw H P origin flip D K)
      (fun ω =>
        (fun z : U.1 => ω.1 z.1,
         fun (z : U.1) (_ : Fin (P.r z.1)) => ω.2 ⟨z.1, P.notMem_of_mem_oldComp U.2 z.2⟩,
         fun y : P.boundaryExt U.1 => ω.1 y.1)) =
      H.regLaw P U.1 (P.compsOf_isConnectedSub U.2) (compInnerLaw H P flip U (K U)) := by
  classical
  let hU := P.compsOf_isConnectedSub U.2
  let u₀ : U.1 := P.repVert hU
  funext ⟨xU, fU, tU⟩
  let fU_single : U.1 → Fin n := fun z => fU z ⟨0, P.r_pos z.1⟩
  have hf_iff : ∀ f : {u : I // u ∉ D} → Fin n,
      (fun (z : U.1) (_ : Fin (P.r z.1)) => f ⟨z.1, P.notMem_of_mem_oldComp U.2 z.2⟩) = fU ↔
        (fun z : U.1 => f ⟨z.1, P.notMem_of_mem_oldComp U.2 z.2⟩) = fU_single := by
    intro f
    constructor
    · intro h; funext z; exact congrFun (congrFun h z) ⟨0, P.r_pos z.1⟩
    · intro h; funext z i
      have hi : i = ⟨0, P.r_pos z.1⟩ := by apply Fin.ext; have h1 := hr1 z.1; have h2 := i.2; omega
      rw [hi]; exact congrFun h z
  -- First marginalize out all other old components `U' ≠ U` using `marginal_lowBaseLaw_walk_and_comp`!
  have hstep1 : marginal (lowBaseLaw H P origin flip D K)
        (fun ω =>
          (fun z : U.1 => ω.1 z.1,
           fun (z : U.1) (_ : Fin (P.r z.1)) => ω.2 ⟨z.1, P.notMem_of_mem_oldComp U.2 z.2⟩,
           fun y : P.boundaryExt U.1 => ω.1 y.1)) (xU, fU, tU) =
      (∑ x : I → Fin n, if (fun z : U.1 => x z.1) = xU ∧ (fun y : P.boundaryExt U.1 => x y.1) = tU then
        H.walkLaw P u₀.1 flip x else 0) * K U xU fU_single := by
    rw [Finset.sum_mul]
    unfold marginal
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hxt : (fun z : U.1 => x z.1) = xU ∧ (fun y : P.boundaryExt U.1 => x y.1) = tU
    · simp only [hxt]
      have hm := marginal_lowBaseLaw_walk_and_comp H P u₀.1 flip D K hK U x fU_single
      rw [← hxt.1]
      trans (marginal (lowBaseLaw H P u₀.1 flip D K)
        (fun ω => (ω.1, fun z : U.1 => ω.2 ⟨z.1, P.notMem_of_mem_oldComp U.2 z.2⟩)) (x, fU_single))
      · unfold marginal lowBaseLaw
        rw [Fintype.sum_prod_type]
        symm
        trans (∑ f : {u : I // u ∉ D} → Fin n,
            if (x, fun z : U.1 => f ⟨z.1, P.notMem_of_mem_oldComp U.2 z.2⟩) = (x, fU_single) then
              H.walkLaw P u₀.1 flip x *
                ∏ U' : P.compsOf (Finset.univ \ D),
                  K U' (fun z => x z.1) (fun z => f ⟨z.1, P.notMem_of_mem_oldComp U'.2 z.2⟩)
            else 0)
        · rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ x)]
          · refine Finset.sum_congr rfl fun f _ => by
              by_cases h : (x, fun z : U.1 => f ⟨z.1, P.notMem_of_mem_oldComp U.2 z.2⟩) = (x, fU_single) <;> simp [h]
          · intro x' _ hne
            refine Finset.sum_eq_zero fun f _ => ?_
            have hpne : (x', fun z : U.1 => f ⟨z.1, P.notMem_of_mem_oldComp U.2 z.2⟩) ≠ (x, fU_single) :=
              fun h => hne (congrArg Prod.fst h)
            simp [hpne]
        · refine Finset.sum_congr rfl fun f _ => ?_
          have hrr : H.walkLaw P u₀.1 flip x = H.walkLaw P origin flip x :=
            H.walkLaw_reroot P u₀.1 origin flip x
          rw [hrr]
          by_cases hf : (fun z : U.1 => f ⟨z.1, P.notMem_of_mem_oldComp U.2 z.2⟩) = fU_single
          · have hf' := (hf_iff f).mpr hf
            simp [hf, hf', hxt.1]
          · have hf' : (fun (z : U.1) (_ : Fin (P.r z.1)) => f ⟨z.1, P.notMem_of_mem_oldComp U.2 z.2⟩) ≠ fU :=
              mt (hf_iff f).mp hf
            simp [hf, hf']
      · exact hm
    · simp only [hxt, ↓reduceIte, zero_mul]
      refine Finset.sum_eq_zero fun f _ => ?_
      have hne : (fun z : U.1 => x z.1,
          fun (z : U.1) (_ : Fin (P.r z.1)) => f ⟨z.1, P.notMem_of_mem_oldComp U.2 z.2⟩,
          fun y : P.boundaryExt U.1 => x y.1) ≠ (xU, fU, tU) := by
        intro h
        exact hxt ⟨congrArg Prod.fst h, congrArg (fun q => q.2.2) h⟩
      simp [hne]
  rw [hstep1]
  -- Now evaluate the `x`-sum via `H.marginal_walkLaw_ancestorClosed P u₀.1 flip` on `S := U.1 ∪ P.boundaryExt U.1`!
  let S : Finset I := U.1 ∪ P.boundaryExt U.1
  have ⟨hS_anc, hpar_y⟩ := P.union_boundaryExt_isAncestorClosed hU u₀.2
  let xS : S → Fin n := fun z =>
    if hzU : z.1 ∈ U.1 then xU ⟨z.1, hzU⟩
    else tU ⟨z.1, (Finset.mem_union.mp z.2).resolve_left hzU⟩
  have hS_match : (∑ x : I → Fin n,
      if (fun z : U.1 => x z.1) = xU ∧ (fun y : P.boundaryExt U.1 => x y.1) = tU then
        H.walkLaw P u₀.1 flip x else 0) =
      marginal (H.walkLaw P u₀.1 flip) (fun x : I → Fin n => fun z : S => x z.1) xS := by
    unfold marginal
    refine Finset.sum_congr rfl fun x _ => ?_
    have hiff : ((fun z : U.1 => x z.1) = xU ∧ (fun y : P.boundaryExt U.1 => x y.1) = tU) ↔
        (fun z : S => x z.1) = xS := by
      constructor
      · rintro ⟨hx1, hx2⟩
        funext ⟨z, hz⟩
        by_cases hzU : z ∈ U.1
        · simp only [xS, hzU, ↓reduceDIte]; exact congrFun hx1 ⟨z, hzU⟩
        · simp only [xS, hzU, ↓reduceDIte]; exact congrFun hx2 ⟨z, (Finset.mem_union.mp hz).resolve_left hzU⟩
      · intro hxS
        refine ⟨funext fun ⟨z, hzU⟩ => ?_, funext fun ⟨y, hyB⟩ => ?_⟩
        · have h := congrFun hxS ⟨z, Finset.mem_union_left _ hzU⟩
          simpa [xS, hzU] using h
        · have hy_notU : y ∉ U.1 := (P.mem_boundaryExt_iff.mp hyB).1
          have h := congrFun hxS ⟨y, Finset.mem_union_right _ hyB⟩
          simpa [xS, hy_notU] using h
    by_cases h1 : (fun z : U.1 => x z.1) = xU ∧ (fun y : P.boundaryExt U.1 => x y.1) = tU
    · simp [h1, hiff.mp h1]
    · simp [h1, mt hiff.mpr h1]
  rw [hS_match, H.marginal_walkLaw_ancestorClosed P u₀.1 flip hS_anc xS]
  unfold PrunedHost.partialWalkWeight PrunedHost.regLaw compInnerLaw PrunedHost.walkLaw
  dsimp only
  let extX : I → Fin n := fun z => if hz : z ∈ S then xS ⟨z, hz⟩ else ⟨0, H.n_pos⟩
  have hextU : ∀ z : U.1, extX z.1 = xU z := fun z => by
    have hzS : z.1 ∈ S := Finset.mem_union_left _ z.2
    simp [extX, xS, hzS, z.2]
  have hextB : ∀ y : P.boundaryExt U.1, extX y.1 = tU y := fun y => by
    have hyS : y.1 ∈ S := Finset.mem_union_right _ y.2
    have hy_notU : y.1 ∉ U.1 := (P.mem_boundaryExt_iff.mp y.2).1
    simp [extX, xS, hyS, hy_notU]
  have hS_er : S.erase u₀.1 = U.1.erase u₀.1 ∪ P.boundaryExt U.1 := by
    ext z
    simp only [S, Finset.mem_erase, Finset.mem_union]
    constructor
    · rintro ⟨hne, hU' | hB'⟩
      · exact Or.inl ⟨hne, hU'⟩
      · exact Or.inr hB'
    · rintro (⟨hne, hU'⟩ | hB')
      · exact ⟨hne, Or.inl hU'⟩
      · exact ⟨fun h => (P.mem_boundaryExt_iff.mp hB').1 (h ▸ u₀.2), Or.inr hB'⟩
  have hdisj_UB : Disjoint (U.1.erase u₀.1) (P.boundaryExt U.1) := by
    rw [Finset.disjoint_left]
    intro z hzU hzB
    exact (P.mem_boundaryExt_iff.mp hzB).1 (Finset.mem_erase.mp hzU).2
  have hprod_split :
      ∏ z ∈ S.erase u₀.1, H.transP (extX (P.parent u₀.1 z)) (extX z) =
        (∏ z ∈ Finset.univ.erase u₀, H.transP (xU ((P.restrictSub U.1 hU).parent u₀ z)) (xU z)) *
        ∏ y : P.boundaryExt U.1, H.transP (xU (P.boundaryNbr hU y)) (tU y) := by
    rw [hS_er, Finset.prod_union hdisj_UB]
    congr 1
    · refine Finset.prod_bij (fun z hz => (⟨z, (Finset.mem_erase.mp hz).2⟩ : U.1))
        (fun z hz => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hz).1 (congrArg Subtype.val h),
          Finset.mem_univ _⟩)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun z hz => ⟨z.1, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hz).1 (Subtype.ext h), z.2⟩,
          Subtype.ext rfl⟩)
        (fun z hz => ?_)
      have htop : P.topVert u₀.1 hU = u₀ := Subtype.ext (P.topVert_eq_of_mem hU u₀.2)
      have hz_ne : (⟨z, (Finset.mem_erase.mp hz).2⟩ : U.1) ≠ P.topVert u₀.1 hU := by
        rw [htop]; intro h; exact (Finset.mem_erase.mp hz).1 (congrArg Subtype.val h)
      have hpar := P.restrictSub_parent_eq u₀.1 hU hz_ne
      rw [htop] at hpar
      rw [hextU ⟨z, (Finset.mem_erase.mp hz).2⟩, ← hpar, hextU]
    · refine Finset.prod_bij (fun y hy => (⟨y, hy⟩ : P.boundaryExt U.1))
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun y _ => ⟨y.1, y.2, Subtype.ext rfl⟩) (fun y hy => ?_)
      rw [hpar_y ⟨y, hy⟩, hextU, hextB ⟨y, hy⟩]
  rw [show H.nuClass (xor (P.isA u₀.1) flip) (extX u₀.1) = H.nuClass (xor (P.isA u₀.1) flip) (xU u₀) by
    rw [hextU u₀], hprod_split]
  change (H.nuClass (xor (P.isA u₀.1) flip) (xU u₀) *
        ((∏ z ∈ Finset.univ.erase u₀, H.transP (xU ((P.restrictSub U.1 hU).parent u₀ z)) (xU z)) *
         ∏ y : P.boundaryExt U.1, H.transP (xU (P.boundaryNbr hU y)) (tU y))) *
      K U xU fU_single =
    ((H.nuClass (xor (P.isA u₀.1) flip) (xU u₀) *
        ∏ z ∈ Finset.univ.erase u₀, H.transP (xU ((P.restrictSub U.1 hU).parent u₀ z)) (xU z)) *
      K U xU fU_single) *
      ∏ y : P.boundaryExt U.1, H.transP (xU (P.boundaryNbr hU y)) (tU y)
  ring

/-- **Exact tree-walk factorization across cut edges (`powers.tex`, eq. (27) / `eq:forest`):**
For any `root ∈ D` and assignment `x : I → Fin n` whose `D`-values have positive `H`-weight
and prescribed sides, `H.walkLaw P root flip x` factors into the pending component walks `F_C`
times the old component boundary-augmented walks divided by `∏_{y ∈ ∂U} ν(x_y)`. -/
theorem walkLaw_forest_factor {n : ℕ} (H : PrunedHost n) (P : ConnectedPiece I)
    {D : Finset I} {root : I} (hroot : root ∈ D) (flip : Bool) {x : I → Fin n}
    (hxD : ∀ z ∈ D, 0 < H.nu (x z) ∧ H.hostG.side (x z) = xor (P.isA z) flip) :
    H.walkLaw P root flip x =
      (∏ C : P.compsOf D,
        H.walkLaw (P.restrictSub C.1 (P.compsOf_isConnectedSub C.2))
          (P.topVert root (P.compsOf_isConnectedSub C.2)) flip (fun z => x z.1)) *
      ∏ U : P.compsOf (Finset.univ \ D),
        (H.walkLaw (P.restrictSub U.1 (P.compsOf_isConnectedSub U.2))
            (P.topVert root (P.compsOf_isConnectedSub U.2)) flip (fun z => x z.1) *
          ∏ y : P.boundaryExt U.1,
            H.transP (x (P.boundaryNbr (P.compsOf_isConnectedSub U.2) y).1) (x y.1)) /
        (∏ y : P.boundaryExt U.1, H.nu (x y.1)) := by
  classical
  -- Step 1: For each `U : oldComps`, define its top boundary vertex `pTop U ∈ ∂U` and simplify `U`'s factor!
  let pTop : ∀ U : P.compsOf (Finset.univ \ D), P.boundaryExt U.1 := fun U =>
    let hU := P.compsOf_isConnectedSub U.2
    ⟨P.parent root (P.topVert root hU).1,
      P.parent_topVert_mem_boundaryExt hU (fun h => P.notMem_of_mem_oldComp U.2 h hroot)⟩
  have hpTop_nbr : ∀ U : P.compsOf (Finset.univ \ D),
      P.boundaryNbr (P.compsOf_isConnectedSub U.2) (pTop U) =
        P.topVert root (P.compsOf_isConnectedSub U.2) := by
    intro U
    let hU := P.compsOf_isConnectedSub U.2
    let u_top := P.topVert root hU
    have hu_ne : u_top.1 ≠ root := fun h => P.notMem_of_mem_oldComp U.2 u_top.2 (h.symm ▸ hroot)
    have hadj : P.tree.Adj u_top.1 (pTop U).1 := P.tree.symm.symm _ _ (P.parent_adj root hu_ne)
    exact Subtype.ext ((P.existsUnique_boundaryNbr hU (pTop U).2).unique
      ⟨(P.boundaryNbr hU (pTop U)).2, P.boundaryNbr_adj hU (pTop U)⟩ ⟨u_top.2, hadj⟩)
  -- Helper rewriting any `walkLaw` on a restricted connected subset `S` via ambient `P.parent root`.
  have hrestrict_walk : ∀ (S : Finset I) (hS : P.IsConnectedSub S),
      H.walkLaw (P.restrictSub S hS) (P.topVert root hS) flip (fun z => x z.1) =
        H.nuClass (xor (P.isA (P.topVert root hS).1) flip) (x (P.topVert root hS).1) *
          ∏ z ∈ S.erase (P.topVert root hS).1, H.transP (x (P.parent root z)) (x z) := by
    intro S hS
    unfold PrunedHost.walkLaw
    congr 1
    refine Finset.prod_bij (fun z _ => z.1)
      (fun z hz => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hz).1 (Subtype.ext h), z.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun z hz => ⟨⟨z, (Finset.mem_erase.mp hz).2⟩,
        Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hz).1 (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩)
      (fun z hz => ?_)
    have hne : z ≠ P.topVert root hS := (Finset.mem_erase.mp hz).1
    dsimp only
    rw [P.restrictSub_parent_eq root hS hne]
  have hU_factor : ∀ U : P.compsOf (Finset.univ \ D),
      (H.walkLaw (P.restrictSub U.1 (P.compsOf_isConnectedSub U.2))
          (P.topVert root (P.compsOf_isConnectedSub U.2)) flip (fun z => x z.1) *
        ∏ y : P.boundaryExt U.1,
          H.transP (x (P.boundaryNbr (P.compsOf_isConnectedSub U.2) y).1) (x y.1)) /
      (∏ y : P.boundaryExt U.1, H.nu (x y.1)) =
      ((∏ z ∈ U.1, H.transP (x (P.parent root z)) (x z)) *
        ∏ y ∈ (Finset.univ : Finset (P.boundaryExt U.1)).erase (pTop U),
          H.transP (x (P.parent root y.1)) (x y.1)) /
      (∏ y ∈ (Finset.univ : Finset (P.boundaryExt U.1)).erase (pTop U), H.nu (x y.1)) := by
    intro U
    let hU := P.compsOf_isConnectedSub U.2
    let u_top := P.topVert root hU
    rw [hrestrict_walk U.1 hU,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ (pTop U)),
      ← Finset.mul_prod_erase (s := Finset.univ) (f := fun y : P.boundaryExt U.1 => H.nu (x y.1))
        (Finset.mem_univ (pTop U)),
      hpTop_nbr U]
    have hptD : (pTop U).1 ∈ D := P.boundaryExt_subset_of_oldComp U.2 (pTop U).2
    have hnu_pos : 0 < H.nu (x (pTop U).1) := (hxD _ hptD).1
    have hside_pt : H.hostG.side (x (pTop U).1) = xor (P.isA (pTop U).1) flip := (hxD _ hptD).2
    have hrev_top : H.nuClass (xor (P.isA u_top.1) flip) (x u_top.1) * H.transP (x u_top.1) (x (pTop U).1) =
        H.nu (x (pTop U).1) * H.transP (x (pTop U).1) (x u_top.1) := by
      rw [H.nuClass_mul_transP_symm]
      have hu_ne : u_top.1 ≠ root := fun h => P.notMem_of_mem_oldComp U.2 u_top.2 (h.symm ▸ hroot)
      have hne_side := P.proper (P.parent_adj root hu_ne)
      have hcol : (!(xor (P.isA u_top.1) flip)) = xor (P.isA (pTop U).1) flip := by
        have h1 : P.isA (pTop U).1 = !P.isA u_top.1 := Bool.eq_not_of_ne hne_side
        rw [h1]; cases P.isA u_top.1 <;> cases flip <;> rfl
      rw [hcol]
      unfold PrunedHost.nuClass
      simp [hside_pt]
    have hprod_U : H.transP (x (pTop U).1) (x u_top.1) *
        ∏ z ∈ U.1.erase u_top.1, H.transP (x (P.parent root z)) (x z) =
        ∏ z ∈ U.1, H.transP (x (P.parent root z)) (x z) := by
      exact Finset.mul_prod_erase U.1 (fun z => H.transP (x (P.parent root z)) (x z)) u_top.2
    have hprod_rest : ∏ y ∈ (Finset.univ : Finset (P.boundaryExt U.1)).erase (pTop U),
          H.transP (x (P.boundaryNbr hU y).1) (x y.1) =
        ∏ y ∈ (Finset.univ : Finset (P.boundaryExt U.1)).erase (pTop U),
          H.transP (x (P.parent root y.1)) (x y.1) := by
      refine Finset.prod_congr rfl fun y hy => ?_
      have hne : y.1 ≠ (pTop U).1 := fun h => (Finset.mem_erase.mp hy).1 (Subtype.ext h)
      have hpar := P.eq_parent_of_isParent
        (P.isParent_boundaryNbr_of_ne_topParent hU (fun h => P.notMem_of_mem_oldComp U.2 h hroot) hne)
      rw [hpar]
    rw [hprod_rest]
    have hden_ne : H.nu (x (pTop U).1) ≠ 0 := ne_of_gt hnu_pos
    calc
      (H.nuClass (xor (P.isA u_top.1) flip) (x u_top.1) *
          (∏ z ∈ U.1.erase u_top.1, H.transP (x (P.parent root z)) (x z)) *
          (H.transP (x u_top.1) (x (pTop U).1) *
            ∏ y ∈ (Finset.univ : Finset (P.boundaryExt U.1)).erase (pTop U),
              H.transP (x (P.parent root y.1)) (x y.1))) /
        (H.nu (x (pTop U).1) *
          ∏ y ∈ (Finset.univ : Finset (P.boundaryExt U.1)).erase (pTop U), H.nu (x y.1))
          = ((H.nuClass (xor (P.isA u_top.1) flip) (x u_top.1) * H.transP (x u_top.1) (x (pTop U).1)) *
              (∏ z ∈ U.1.erase u_top.1, H.transP (x (P.parent root z)) (x z)) *
              ∏ y ∈ (Finset.univ : Finset (P.boundaryExt U.1)).erase (pTop U),
                H.transP (x (P.parent root y.1)) (x y.1)) /
            (H.nu (x (pTop U).1) *
              ∏ y ∈ (Finset.univ : Finset (P.boundaryExt U.1)).erase (pTop U), H.nu (x y.1)) := by ring
      _ = (H.nu (x (pTop U).1) *
            ((H.transP (x (pTop U).1) (x u_top.1) *
                ∏ z ∈ U.1.erase u_top.1, H.transP (x (P.parent root z)) (x z)) *
              ∏ y ∈ (Finset.univ : Finset (P.boundaryExt U.1)).erase (pTop U),
                H.transP (x (P.parent root y.1)) (x y.1))) /
            (H.nu (x (pTop U).1) *
              ∏ y ∈ (Finset.univ : Finset (P.boundaryExt U.1)).erase (pTop U), H.nu (x y.1)) := by
            rw [hrev_top]; ring
      _ = ((∏ z ∈ U.1, H.transP (x (P.parent root z)) (x z)) *
            ∏ y ∈ (Finset.univ : Finset (P.boundaryExt U.1)).erase (pTop U),
              H.transP (x (P.parent root y.1)) (x y.1)) /
          (∏ y ∈ (Finset.univ : Finset (P.boundaryExt U.1)).erase (pTop U), H.nu (x y.1)) := by
            rw [hprod_U, mul_div_mul_left _ _ hden_ne]
  -- Step 2: Bijection between non-root pending components `C ≠ C₀` and downward cut pairs `⟨U, y⟩` (`y ≠ pTop U`)!
  let C₀ : P.compsOf D := ⟨P.compOf D root, P.compOf_mem_compsOf hroot⟩
  let DownCut : Finset (Σ U : P.compsOf (Finset.univ \ D), P.boundaryExt U.1) :=
    Finset.univ.sigma (fun U => (Finset.univ : Finset (P.boundaryExt U.1)).erase (pTop U))
  have hDownCut_bij : ∀ (f : I → ℝ),
      (∏ C ∈ (Finset.univ : Finset (P.compsOf D)).erase C₀,
        f (P.topVert root (P.compsOf_isConnectedSub C.2)).1) =
      ∏ q ∈ DownCut, f q.2.1 := by
    intro f
    symm
    refine Finset.prod_bij
      (fun q _ => (⟨P.compOf D q.2.1, P.compOf_mem_compsOf (P.boundaryExt_subset_of_oldComp q.1.2 q.2.2)⟩ :
        P.compsOf D)) ?_ ?_ ?_ ?_
    · intro ⟨U, y⟩ hq
      have hy_ne_pt : y.1 ≠ (pTop U).1 := fun h =>
        (Finset.mem_erase.mp (Finset.mem_sigma.mp hq).2).1 (Subtype.ext h)
      have hpar_y : P.parent root y.1 = (P.boundaryNbr (P.compsOf_isConnectedSub U.2) y).1 :=
        (P.eq_parent_of_isParent (P.isParent_boundaryNbr_of_ne_topParent (P.compsOf_isConnectedSub U.2)
          (fun h => P.notMem_of_mem_oldComp U.2 h hroot) hy_ne_pt)).symm
      have hy_ne_root : y.1 ≠ root := by
        have hpar_is := P.isParent_boundaryNbr_of_ne_topParent (P.compsOf_isConnectedSub U.2)
          (fun h => P.notMem_of_mem_oldComp U.2 h hroot) hy_ne_pt
        intro h0; have := hpar_is.2; rw [h0, SimpleGraph.dist_self] at this; omega
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro heq
      have hC_eq : P.compOf D y.1 = P.compOf D root := congrArg Subtype.val heq
      have hyC0 : y.1 ∈ P.compOf D root := hC_eq ▸ P.mem_compOf_self (P.boundaryExt_subset_of_oldComp U.2 y.2)
      have htopC0 : (P.topVert root (P.compsOf_isConnectedSub C₀.2)).1 = root :=
        P.topVert_eq_of_mem (P.compsOf_isConnectedSub C₀.2) (P.mem_compOf_self hroot)
      have hpar_in_C0 : P.parent root y.1 ∈ P.compOf D root :=
        P.parent_mem_of_ne_topVert root (P.compsOf_isConnectedSub C₀.2) hyC0 (htopC0.symm ▸ hy_ne_root)
      have hpar_in_D : P.parent root y.1 ∈ D := P.compOf_subset D root hpar_in_C0
      exact P.notMem_of_mem_oldComp U.2 (hpar_y ▸ (P.boundaryNbr (P.compsOf_isConnectedSub U.2) y).2) hpar_in_D
    · intro ⟨U₁, y₁⟩ hq₁ ⟨U₂, y₂⟩ hq₂ heq
      have htop_eq : ∀ (U : P.compsOf (Finset.univ \ D)) (y : P.boundaryExt U.1),
          (⟨U, y⟩ : Σ U : P.compsOf (Finset.univ \ D), P.boundaryExt U.1) ∈ DownCut →
          y.1 = (P.topVert root (P.compOf_isConnectedSub (P.boundaryExt_subset_of_oldComp U.2 y.2))).1 := by
        intro U y hq
        have hy_ne_pt : y.1 ≠ (pTop U).1 := fun h =>
          (Finset.mem_erase.mp (Finset.mem_sigma.mp hq).2).1 (Subtype.ext h)
        have hpar_y : P.parent root y.1 = (P.boundaryNbr (P.compsOf_isConnectedSub U.2) y).1 :=
          (P.eq_parent_of_isParent (P.isParent_boundaryNbr_of_ne_topParent (P.compsOf_isConnectedSub U.2)
            (fun h => P.notMem_of_mem_oldComp U.2 h hroot) hy_ne_pt)).symm
        by_contra hne
        have hmem := P.parent_mem_of_ne_topVert root
          (P.compOf_isConnectedSub (P.boundaryExt_subset_of_oldComp U.2 y.2))
          (P.mem_compOf_self (P.boundaryExt_subset_of_oldComp U.2 y.2)) hne
        exact P.notMem_of_mem_oldComp U.2
          (hpar_y ▸ (P.boundaryNbr (P.compsOf_isConnectedSub U.2) y).2) (P.compOf_subset D y.1 hmem)
      have hCeq : P.compOf D y₁.1 = P.compOf D y₂.1 := congrArg Subtype.val heq
      have ht1 := htop_eq U₁ y₁ hq₁
      have ht2 := htop_eq U₂ y₂ hq₂
      have hy_eq : y₁.1 = y₂.1 := by
        rw [ht1, ht2]
        have htop_congr : ∀ {S₁ S₂ : Finset I} (h1 : P.IsConnectedSub S₁) (h2 : P.IsConnectedSub S₂),
            S₁ = S₂ → (P.topVert root h1).1 = (P.topVert root h2).1 := by
          rintro S _ h1 h2 rfl; rfl
        exact htop_congr _ _ hCeq
      have hpar1 : P.parent root y₁.1 ∈ U₁.1 := by
        have hne : y₁.1 ≠ (pTop U₁).1 := fun h =>
          (Finset.mem_erase.mp (Finset.mem_sigma.mp hq₁).2).1 (Subtype.ext h)
        have hp := P.eq_parent_of_isParent (P.isParent_boundaryNbr_of_ne_topParent
          (P.compsOf_isConnectedSub U₁.2) (fun h => P.notMem_of_mem_oldComp U₁.2 h hroot) hne)
        exact hp ▸ (P.boundaryNbr (P.compsOf_isConnectedSub U₁.2) y₁).2
      have hpar2 : P.parent root y₁.1 ∈ U₂.1 := by
        have hne : y₂.1 ≠ (pTop U₂).1 := fun h =>
          (Finset.mem_erase.mp (Finset.mem_sigma.mp hq₂).2).1 (Subtype.ext h)
        have hp := P.eq_parent_of_isParent (P.isParent_boundaryNbr_of_ne_topParent
          (P.compsOf_isConnectedSub U₂.2) (fun h => P.notMem_of_mem_oldComp U₂.2 h hroot) hne)
        rw [hy_eq, ← hp]
        exact (P.boundaryNbr (P.compsOf_isConnectedSub U₂.2) y₂).2
      have hU_eq : U₁ = U₂ := by
        by_contra hneU
        exact Finset.disjoint_left.mp (P.compsOf_disjoint U₁.2 U₂.2 (fun h => hneU (Subtype.ext h))) hpar1 hpar2
      subst hU_eq
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext hy_eq))
    · intro C hC
      have hC_ne : C ≠ C₀ := (Finset.mem_erase.mp hC).1
      have hroot_notC : root ∉ C.1 := fun h =>
        hC_ne (Subtype.ext ((P.compOf_eq_of_mem_compsOf C.2 h).symm))
      let hCc := P.compsOf_isConnectedSub C.2
      let c_top := P.topVert root hCc
      have hc_ne : c_top.1 ≠ root := fun h => hroot_notC (h ▸ c_top.2)
      let p := P.parent root c_top.1
      have hp_notC : p ∉ C.1 := (P.mem_boundaryExt_iff.mp (P.parent_topVert_mem_boundaryExt hCc hroot_notC)).1
      have hp_notD : p ∉ D := fun hpD =>
        hp_notC (P.mem_comp_of_adj C.2 c_top.2 hpD (P.tree.symm.symm _ _ (P.parent_adj root hc_ne)))
      have hpS : p ∈ Finset.univ \ D := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hp_notD⟩
      let U : P.compsOf (Finset.univ \ D) := ⟨P.compOf (Finset.univ \ D) p, P.compOf_mem_compsOf hpS⟩
      have hc_notU : c_top.1 ∉ U.1 := fun h => P.notMem_of_mem_oldComp U.2 h (P.subset_of_mem_compsOf C.2 c_top.2)
      have hc_B : c_top.1 ∈ P.boundaryExt U.1 :=
        P.mem_boundaryExt_iff.mpr ⟨hc_notU, p, P.mem_compOf_self hpS, P.parent_adj root hc_ne⟩
      have hc_ne_pt : c_top.1 ≠ (pTop U).1 := by
        intro heq
        have hd1 := P.dist_parent_add_one root hc_ne
        have hd2 := P.depth_topVert_le root (P.compsOf_isConnectedSub U.2) (P.mem_compOf_self hpS)
        have hu_ne : (P.topVert root (P.compsOf_isConnectedSub U.2)).1 ≠ root :=
          fun h => P.notMem_of_mem_oldComp U.2 (P.topVert root (P.compsOf_isConnectedSub U.2)).2 (h.symm ▸ hroot)
        have hd3 := P.dist_parent_add_one root hu_ne
        have heq_d : P.tree.dist root c_top.1 = P.tree.dist root (pTop U).1 := congrArg (P.tree.dist root) heq
        change P.tree.dist root c_top.1 = P.tree.dist root (P.parent root (P.topVert root (P.compsOf_isConnectedSub U.2)).1) at heq_d
        change P.tree.dist root c_top.1 = P.tree.dist root p + 1 at hd1
        omega
      refine ⟨⟨U, ⟨c_top.1, hc_B⟩⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_erase.mpr ⟨fun h => hc_ne_pt (congrArg Subtype.val h), Finset.mem_univ _⟩⟩, ?_⟩
      exact Subtype.ext (P.compOf_eq_of_mem_compsOf C.2 c_top.2)
    · intro ⟨U, y⟩ hq
      have hy_ne_pt : y.1 ≠ (pTop U).1 := fun h =>
        (Finset.mem_erase.mp (Finset.mem_sigma.mp hq).2).1 (Subtype.ext h)
      have hpar_y : P.parent root y.1 = (P.boundaryNbr (P.compsOf_isConnectedSub U.2) y).1 :=
        (P.eq_parent_of_isParent (P.isParent_boundaryNbr_of_ne_topParent (P.compsOf_isConnectedSub U.2)
          (fun h => P.notMem_of_mem_oldComp U.2 h hroot) hy_ne_pt)).symm
      have hy_top : y.1 = (P.topVert root (P.compsOf_isConnectedSub
          (P.compOf_mem_compsOf (P.boundaryExt_subset_of_oldComp U.2 y.2)))).1 := by
        by_contra hne
        have hmem := P.parent_mem_of_ne_topVert root
          (P.compsOf_isConnectedSub (P.compOf_mem_compsOf (P.boundaryExt_subset_of_oldComp U.2 y.2)))
          (P.mem_compOf_self (P.boundaryExt_subset_of_oldComp U.2 y.2)) hne
        exact P.notMem_of_mem_oldComp U.2
          (hpar_y ▸ (P.boundaryNbr (P.compsOf_isConnectedSub U.2) y).2) (P.compOf_subset D y.1 hmem)
      exact congrArg f hy_top
  -- Step 3: Put everything together and cancel `∏ q ∈ DownCut, H.nu (x q.2.1)`!
  simp_rw [hU_factor, Finset.prod_div_distrib, Finset.prod_mul_distrib]
  have hprod_C : (∏ C : P.compsOf D,
        H.walkLaw (P.restrictSub C.1 (P.compsOf_isConnectedSub C.2))
          (P.topVert root (P.compsOf_isConnectedSub C.2)) flip (fun z => x z.1)) =
      H.nuClass (xor (P.isA root) flip) (x root) *
      (∏ C ∈ (Finset.univ : Finset (P.compsOf D)).erase C₀,
        H.nu (x (P.topVert root (P.compsOf_isConnectedSub C.2)).1)) *
      (∏ C : P.compsOf D, ∏ z ∈ C.1.erase (P.topVert root (P.compsOf_isConnectedSub C.2)).1,
        H.transP (x (P.parent root z)) (x z)) := by
    simp_rw [hrestrict_walk, Finset.prod_mul_distrib]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ C₀)]
    have htopC0 : (P.topVert root (P.compsOf_isConnectedSub C₀.2)).1 = root :=
      P.topVert_eq_of_mem (P.compsOf_isConnectedSub C₀.2) (P.mem_compOf_self hroot)
    rw [htopC0]
    have hnuC : ∏ C ∈ (Finset.univ : Finset (P.compsOf D)).erase C₀,
          H.nuClass (xor (P.isA (P.topVert root (P.compsOf_isConnectedSub C.2)).1) flip)
            (x (P.topVert root (P.compsOf_isConnectedSub C.2)).1) =
        ∏ C ∈ (Finset.univ : Finset (P.compsOf D)).erase C₀,
          H.nu (x (P.topVert root (P.compsOf_isConnectedSub C.2)).1) := by
      refine Finset.prod_congr rfl fun C _ => ?_
      have hmemD := P.subset_of_mem_compsOf C.2 (P.topVert root (P.compsOf_isConnectedSub C.2)).2
      unfold PrunedHost.nuClass
      simp [(hxD _ hmemD).2]
    rw [hnuC]
  rw [hprod_C]
  have hden_eq : (∏ U : P.compsOf (Finset.univ \ D),
        ∏ y ∈ (Finset.univ : Finset (P.boundaryExt U.1)).erase (pTop U), H.nu (x y.1)) =
      ∏ C ∈ (Finset.univ : Finset (P.compsOf D)).erase C₀,
        H.nu (x (P.topVert root (P.compsOf_isConnectedSub C.2)).1) := by
    rw [hDownCut_bij (fun z => H.nu (x z)), Finset.prod_sigma]
  have hden_ne : (∏ C ∈ (Finset.univ : Finset (P.compsOf D)).erase C₀,
        H.nu (x (P.topVert root (P.compsOf_isConnectedSub C.2)).1)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun C _ => ?_
    exact ne_of_gt (hxD _ (P.subset_of_mem_compsOf C.2 (P.topVert root (P.compsOf_isConnectedSub C.2)).2)).1
  have hnum_cut : (∏ U : P.compsOf (Finset.univ \ D),
        ∏ y ∈ (Finset.univ : Finset (P.boundaryExt U.1)).erase (pTop U),
          H.transP (x (P.parent root y.1)) (x y.1)) =
      ∏ C ∈ (Finset.univ : Finset (P.compsOf D)).erase C₀,
        H.transP (x (P.parent root (P.topVert root (P.compsOf_isConnectedSub C.2)).1))
          (x (P.topVert root (P.compsOf_isConnectedSub C.2)).1) := by
    rw [hDownCut_bij (fun z => H.transP (x (P.parent root z)) (x z)), Finset.prod_sigma]
  rw [hden_eq, hnum_cut]
  -- Combine all `H.transP` factors into `∏ z ∈ Finset.univ.erase root, H.transP (x (P.parent root z)) (x z)`!
  have htrans_D :
      (∏ C : P.compsOf D, ∏ z ∈ C.1.erase (P.topVert root (P.compsOf_isConnectedSub C.2)).1,
          H.transP (x (P.parent root z)) (x z)) *
      (∏ C ∈ (Finset.univ : Finset (P.compsOf D)).erase C₀,
          H.transP (x (P.parent root (P.topVert root (P.compsOf_isConnectedSub C.2)).1))
            (x (P.topVert root (P.compsOf_isConnectedSub C.2)).1)) =
      ∏ z ∈ D.erase root, H.transP (x (P.parent root z)) (x z) := by
    rw [← Finset.mul_prod_erase (s := Finset.univ)
      (f := fun C : P.compsOf D => ∏ z ∈ C.1.erase (P.topVert root (P.compsOf_isConnectedSub C.2)).1,
        H.transP (x (P.parent root z)) (x z)) (Finset.mem_univ C₀)]
    have htopC0 : (P.topVert root (P.compsOf_isConnectedSub C₀.2)).1 = root :=
      P.topVert_eq_of_mem (P.compsOf_isConnectedSub C₀.2) (P.mem_compOf_self hroot)
    rw [htopC0, mul_assoc, ← Finset.prod_mul_distrib]
    have hmerge : ∏ C ∈ (Finset.univ : Finset (P.compsOf D)).erase C₀,
          ((∏ z ∈ C.1.erase (P.topVert root (P.compsOf_isConnectedSub C.2)).1,
              H.transP (x (P.parent root z)) (x z)) *
            H.transP (x (P.parent root (P.topVert root (P.compsOf_isConnectedSub C.2)).1))
              (x (P.topVert root (P.compsOf_isConnectedSub C.2)).1)) =
        ∏ C ∈ (Finset.univ : Finset (P.compsOf D)).erase C₀,
          ∏ z ∈ C.1, H.transP (x (P.parent root z)) (x z) := by
      refine Finset.prod_congr rfl fun C _ => ?_
      rw [mul_comm]
      exact Finset.mul_prod_erase C.1 (fun z => H.transP (x (P.parent root z)) (x z))
        (P.topVert root (P.compsOf_isConnectedSub C.2)).2
    rw [hmerge]
    have hD_part : D.erase root = C₀.1.erase root ∪
        ((Finset.univ : Finset (P.compsOf D)).erase C₀).biUnion (fun C => C.1) := by
      ext z
      simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨hzr, hzD⟩
        by_cases h0 : z ∈ C₀.1
        · exact Or.inl ⟨hzr, h0⟩
        · refine Or.inr ⟨⟨P.compOf D z, P.compOf_mem_compsOf hzD⟩, ?_, P.mem_compOf_self hzD⟩
          intro heq
          exact h0 (congrArg Subtype.val heq ▸ P.mem_compOf_self hzD)
      · rintro (⟨hzr, hz0⟩ | ⟨C, hne, hzC⟩)
        · exact ⟨hzr, P.subset_of_mem_compsOf C₀.2 hz0⟩
        · refine ⟨?_, P.subset_of_mem_compsOf C.2 hzC⟩
          intro hzr; subst hzr
          exact hne (Subtype.ext (P.compOf_eq_of_mem_compsOf C.2 hzC).symm)
    have hdisj1 : Disjoint (C₀.1.erase root)
        (((Finset.univ : Finset (P.compsOf D)).erase C₀).biUnion (fun C => C.1)) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_biUnion.mp hz2 with ⟨C, hC, hzC⟩
      exact Finset.disjoint_left.mp
        (P.compsOf_disjoint C₀.2 C.2 (fun h => (Finset.mem_erase.mp hC).1 (Subtype.ext h.symm)))
        (Finset.mem_erase.mp hz1).2 hzC
    have hdisj2 : Set.PairwiseDisjoint
        (((Finset.univ : Finset (P.compsOf D)).erase C₀) : Set (P.compsOf D)) (fun C => C.1) := by
      intro C₁ _ C₂ _ hne
      exact P.compsOf_disjoint C₁.2 C₂.2 (fun h => hne (Subtype.ext h))
    rw [hD_part, Finset.prod_union hdisj1, Finset.prod_biUnion hdisj2]
  have htrans_old : (∏ U : P.compsOf (Finset.univ \ D), ∏ z ∈ U.1, H.transP (x (P.parent root z)) (x z)) =
      ∏ z ∈ Finset.univ \ D, H.transP (x (P.parent root z)) (x z) := by
    have hbiU : (Finset.univ : Finset (P.compsOf (Finset.univ \ D))).biUnion (fun U => U.1) =
        Finset.univ \ D := by
      ext z
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨U, hzU⟩; exact P.subset_of_mem_compsOf U.2 hzU
      · intro hzS; exact ⟨⟨P.compOf (Finset.univ \ D) z, P.compOf_mem_compsOf hzS⟩, P.mem_compOf_self hzS⟩
    conv_rhs => rw [← hbiU]
    rw [Finset.prod_biUnion (fun U₁ _ U₂ _ hne => P.compsOf_disjoint U₁.2 U₂.2 (fun h => hne (Subtype.ext h)))]
  have htrans_all : (∏ z ∈ D.erase root, H.transP (x (P.parent root z)) (x z)) *
        (∏ z ∈ Finset.univ \ D, H.transP (x (P.parent root z)) (x z)) =
      ∏ z ∈ Finset.univ.erase root, H.transP (x (P.parent root z)) (x z) := by
    have hunion : Finset.univ.erase root = D.erase root ∪ (Finset.univ \ D) := by
      ext z; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
      by_cases hzD : z ∈ D
      · simp [hzD]
      · simp [hzD, show z ≠ root from fun h => hzD (h ▸ hroot)]
    have hdisj : Disjoint (D.erase root) (Finset.univ \ D) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      exact (Finset.mem_sdiff.mp hz2).2 (Finset.mem_erase.mp hz1).2
    rw [hunion, Finset.prod_union hdisj]
  unfold PrunedHost.walkLaw
  calc
    H.nuClass (xor (P.isA root) flip) (x root) *
        ∏ z ∈ Finset.univ.erase root, H.transP (x (P.parent root z)) (x z)
        = H.nuClass (xor (P.isA root) flip) (x root) *
            ((∏ C : P.compsOf D, ∏ z ∈ C.1.erase (P.topVert root (P.compsOf_isConnectedSub C.2)).1,
                H.transP (x (P.parent root z)) (x z)) *
              (∏ C ∈ (Finset.univ : Finset (P.compsOf D)).erase C₀,
                H.transP (x (P.parent root (P.topVert root (P.compsOf_isConnectedSub C.2)).1))
                  (x (P.topVert root (P.compsOf_isConnectedSub C.2)).1)) *
              ∏ U : P.compsOf (Finset.univ \ D), ∏ z ∈ U.1, H.transP (x (P.parent root z)) (x z)) := by
          rw [← htrans_all, ← htrans_D, ← htrans_old]
    _ = H.nuClass (xor (P.isA root) flip) (x root) *
          (∏ C ∈ (Finset.univ : Finset (P.compsOf D)).erase C₀,
            H.nu (x (P.topVert root (P.compsOf_isConnectedSub C.2)).1)) *
          (∏ C : P.compsOf D, ∏ z ∈ C.1.erase (P.topVert root (P.compsOf_isConnectedSub C.2)).1,
            H.transP (x (P.parent root z)) (x z)) *
          (((∏ U : P.compsOf (Finset.univ \ D), ∏ z ∈ U.1, H.transP (x (P.parent root z)) (x z)) *
            (∏ C ∈ (Finset.univ : Finset (P.compsOf D)).erase C₀,
              H.transP (x (P.parent root (P.topVert root (P.compsOf_isConnectedSub C.2)).1))
                (x (P.topVert root (P.compsOf_isConnectedSub C.2)).1))) /
            (∏ C ∈ (Finset.univ : Finset (P.compsOf D)).erase C₀,
              H.nu (x (P.topVert root (P.compsOf_isConnectedSub C.2)).1))) := by
          field_simp [hden_ne]

/-- Exact marginal of `lowBaseLaw` on `L = (X_D, f_{I \ D})` (`eq:forest`, `powers.tex` line 1773),
summing out `X_{I \ D}` independently over each old component `U`. -/
theorem marginal_lowBaseLaw_L_eq_forest {n : ℕ} (H : PrunedHost n) (P : ConnectedPiece I)
    {D : Finset I} {root : I} (hroot : root ∈ D) (flip : Bool)
    (K : ∀ U : P.compsOf (Finset.univ \ D), (U.1 → Fin n) → (U.1 → Fin n) → ℝ)
    {xD : D → Fin n} (hxD : ∀ z : D, 0 < H.nu (xD z) ∧ H.hostG.side (xD z) = xor (P.isA z.1) flip)
    (f : {u : I // u ∉ D} → Fin n) :
    marginal (lowBaseLaw H P root flip D K) (fun ω => (fun z : D => ω.1 z.1, ω.2)) (xD, f) =
      (∏ C : P.compsOf D,
        H.walkLaw (P.restrictSub C.1 (P.compsOf_isConnectedSub C.2))
          (P.topVert root (P.compsOf_isConnectedSub C.2)) flip
          (fun z => xD ⟨z.1, P.subset_of_mem_compsOf C.2 z.2⟩)) *
      ∏ U : P.compsOf (Finset.univ \ D),
        (∑ xU : U.1 → Fin n,
          H.walkLaw (P.restrictSub U.1 (P.compsOf_isConnectedSub U.2))
              (P.topVert root (P.compsOf_isConnectedSub U.2)) flip xU *
            K U xU (fun z => f ⟨z.1, P.notMem_of_mem_oldComp U.2 z.2⟩) *
            ∏ y : P.boundaryExt U.1,
              H.transP (xU (P.boundaryNbr (P.compsOf_isConnectedSub U.2) y))
                (xD ⟨y.1, P.boundaryExt_subset_of_oldComp U.2 y.2⟩)) /
        (∏ y : P.boundaryExt U.1, H.nu (xD ⟨y.1, P.boundaryExt_subset_of_oldComp U.2 y.2⟩)) := by
  classical
  unfold marginal lowBaseLaw
  rw [Fintype.sum_prod_type]
  -- Collapse the `f'` sum to `f' = f` and split `x` via `walkSplitEquiv` into `(xD', xOld)`!
  trans (∑ x : I → Fin n, if (fun z : D => x z.1) = xD then
      H.walkLaw P root flip x *
        ∏ U : P.compsOf (Finset.univ \ D),
          K U (fun z => x z.1) (fun z => f ⟨z.1, P.notMem_of_mem_oldComp U.2 z.2⟩)
    else 0)
  · refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : (fun z : D => x z.1) = xD
    · simp only [hx, ↓reduceIte]
      trans (∑ f' : {u : I // u ∉ D} → Fin n, if f' = f then
          H.walkLaw P root flip x *
            ∏ U : P.compsOf (Finset.univ \ D),
              K U (fun z => x z.1) (fun z => f' ⟨z.1, P.notMem_of_mem_oldComp U.2 z.2⟩)
        else 0)
      · refine Finset.sum_congr rfl fun f' _ => ?_
        by_cases hf : f' = f
        · subst hf; simp
        · simp [hf]
      · simp
    · simp only [hx, ↓reduceIte]
      refine Finset.sum_eq_zero fun f' _ => ?_
      have hne : (fun z : D => x z.1, f') ≠ (xD, f) := fun h => hx (congrArg Prod.fst h)
      simp [hne]
  rw [← Fintype.sum_equiv (walkSplitEquiv P D n).symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
  -- Collapse `xD'` sum to `xD' = xD`!
  trans (∑ xOld : ∀ U : P.compsOf (Finset.univ \ D), (U.1 → Fin n),
      H.walkLaw P root flip ((walkSplitEquiv P D n).symm (xD, xOld)) *
        ∏ U : P.compsOf (Finset.univ \ D),
          K U (xOld U) (fun z => f ⟨z.1, P.notMem_of_mem_oldComp U.2 z.2⟩))
  · trans (∑ xD' : D → Fin n, if xD' = xD then
        ∑ xOld : ∀ U : P.compsOf (Finset.univ \ D), (U.1 → Fin n),
          H.walkLaw P root flip ((walkSplitEquiv P D n).symm (xD', xOld)) *
            ∏ U : P.compsOf (Finset.univ \ D),
              K U (xOld U) (fun z => f ⟨z.1, P.notMem_of_mem_oldComp U.2 z.2⟩)
      else 0)
    · refine Finset.sum_congr rfl fun xD' _ => ?_
      have h1 : ∀ xOld, (fun z : D => ((walkSplitEquiv P D n).symm (xD', xOld)) z.1) = xD' :=
        fun xOld => congrArg Prod.fst ((walkSplitEquiv P D n).apply_symm_apply (xD', xOld))
      have h2 : ∀ xOld (U : P.compsOf (Finset.univ \ D)),
          (fun z : U.1 => ((walkSplitEquiv P D n).symm (xD', xOld)) z.1) = xOld U :=
        fun xOld U => congrFun (congrArg Prod.snd ((walkSplitEquiv P D n).apply_symm_apply (xD', xOld))) U
      by_cases hx : xD' = xD
      · subst hx
        simp only [↓reduceIte]
        refine Finset.sum_congr rfl fun xOld _ => ?_
        simp only [h1 xOld, ↓reduceIte]
        congr 1
        exact Finset.prod_congr rfl fun U _ => by rw [h2 xOld U]
      · simp only [hx, ↓reduceIte]
        exact Finset.sum_eq_zero fun xOld _ => by simp [h1 xOld, hx]
    · simp
  -- Apply `walkLaw_forest_factor` to each `x := (walkSplitEquiv P D n).symm (xD, xOld)` and exchange sum & product!
  have hrew : ∀ xOld : ∀ U : P.compsOf (Finset.univ \ D), (U.1 → Fin n),
      H.walkLaw P root flip ((walkSplitEquiv P D n).symm (xD, xOld)) *
        ∏ U : P.compsOf (Finset.univ \ D),
          K U (xOld U) (fun z => f ⟨z.1, P.notMem_of_mem_oldComp U.2 z.2⟩) =
      (∏ C : P.compsOf D,
        H.walkLaw (P.restrictSub C.1 (P.compsOf_isConnectedSub C.2))
          (P.topVert root (P.compsOf_isConnectedSub C.2)) flip
          (fun z => xD ⟨z.1, P.subset_of_mem_compsOf C.2 z.2⟩)) *
      ∏ U : P.compsOf (Finset.univ \ D),
        (H.walkLaw (P.restrictSub U.1 (P.compsOf_isConnectedSub U.2))
            (P.topVert root (P.compsOf_isConnectedSub U.2)) flip (xOld U) *
          K U (xOld U) (fun z => f ⟨z.1, P.notMem_of_mem_oldComp U.2 z.2⟩) *
          ∏ y : P.boundaryExt U.1,
            H.transP (xOld U (P.boundaryNbr (P.compsOf_isConnectedSub U.2) y))
              (xD ⟨y.1, P.boundaryExt_subset_of_oldComp U.2 y.2⟩)) /
        (∏ y : P.boundaryExt U.1, H.nu (xD ⟨y.1, P.boundaryExt_subset_of_oldComp U.2 y.2⟩)) := by
    intro xOld
    let x := (walkSplitEquiv P D n).symm (xD, xOld)
    have hx_on_D : ∀ (z : I) (hz : z ∈ D), x z = xD ⟨z, hz⟩ := fun z hz => by
      have h := congrFun (congrArg Prod.fst ((walkSplitEquiv P D n).apply_symm_apply (xD, xOld))) ⟨z, hz⟩
      exact h
    have hx_on_U : ∀ (U : P.compsOf (Finset.univ \ D)), (fun z : U.1 => x z.1) = xOld U := fun U =>
      congrFun (congrArg Prod.snd ((walkSplitEquiv P D n).apply_symm_apply (xD, xOld))) U
    have hwf := walkLaw_forest_factor H P hroot flip (x := x) (fun z hz => by rw [hx_on_D z hz]; exact hxD ⟨z, hz⟩)
    rw [show (walkSplitEquiv P D n).symm (xD, xOld) = x from rfl, hwf, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    · refine Finset.prod_congr rfl fun C _ => ?_
      congr 1; funext z; exact hx_on_D z.1 (P.subset_of_mem_compsOf C.2 z.2)
    · refine Finset.prod_congr rfl fun U _ => ?_
      rw [hx_on_U U]
      have hby : ∀ y : P.boundaryExt U.1, x y.1 = xD ⟨y.1, P.boundaryExt_subset_of_oldComp U.2 y.2⟩ :=
        fun y => hx_on_D y.1 (P.boundaryExt_subset_of_oldComp U.2 y.2)
      have hbnbr : ∀ y : P.boundaryExt U.1,
          x (P.boundaryNbr (P.compsOf_isConnectedSub U.2) y).1 =
            xOld U (P.boundaryNbr (P.compsOf_isConnectedSub U.2) y) :=
        fun y => congrFun (hx_on_U U) (P.boundaryNbr (P.compsOf_isConnectedSub U.2) y)
      simp_rw [hby, hbnbr]
      ring
  simp_rw [hrew, ← Finset.mul_sum]
  congr 1
  rw [← Fintype.prod_sum (fun (U : P.compsOf (Finset.univ \ D)) (xU : U.1 → Fin n) =>
    (H.walkLaw (P.restrictSub U.1 (P.compsOf_isConnectedSub U.2))
        (P.topVert root (P.compsOf_isConnectedSub U.2)) flip xU *
      K U xU (fun z => f ⟨z.1, P.notMem_of_mem_oldComp U.2 z.2⟩) *
      ∏ y : P.boundaryExt U.1,
        H.transP (xU (P.boundaryNbr (P.compsOf_isConnectedSub U.2) y))
          (xD ⟨y.1, P.boundaryExt_subset_of_oldComp U.2 y.2⟩)) /
    (∏ y : P.boundaryExt U.1, H.nu (xD ⟨y.1, P.boundaryExt_subset_of_oldComp U.2 y.2⟩)))]
  refine Finset.prod_congr rfl fun U _ => ?_
  rw [Finset.sum_div]

end ForestFactorization

/-! ## §A.3 Successive Resampling Stage (`StageState`, Base Case, Terminal Contradiction, and Step) -/

section StageResampling

/-- Pushforward composition identity `marginal p (g ∘ f) = marginal (marginal p f) g`. -/
private lemma marginal_comp {α β γ : Type*} [Fintype α] [Fintype β]
    (p : α → ℝ) (f : α → β) (g : β → γ) (c : γ) :
    marginal p (fun a => g (f a)) c = marginal (marginal p f) g c := by
  classical
  unfold marginal
  trans (∑ b : β, ∑ a : α, if g b = c ∧ f a = b then p a else 0)
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    trans (∑ b : β, if b = f a then (if g (f a) = c then p a else 0) else 0)
    · simp
    · refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hbf : b = f a
      · subst hbf; by_cases hg : g (f a) = c <;> simp [hg]
      · have hne : f a ≠ b := fun h => hbf h.symm
        simp [hbf, hne]
  · refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hg : g b = c <;> simp [hg]

/-- Joint law `(X_U, f_U)` on an old component `U` with single labels `U → Fin n`. -/
noncomputable def compJointLaw {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (H : PrunedHost n) (P : ConnectedPiece I) (flip : Bool)
    {D : Finset I} (U : P.compsOf (Finset.univ \ D))
    (K_U : (U.1 → Fin n) → (U.1 → Fin n) → ℝ) :
    ((U.1 → Fin n) × (U.1 → Fin n)) → ℝ :=
  let hU := P.compsOf_isConnectedSub U.2
  fun p => H.walkLaw (P.restrictSub U.1 hU) (P.repVert hU) flip p.1 * K_U p.1 p.2

private lemma compJointLaw_isProb {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (H : PrunedHost n) (P : ConnectedPiece I) (flip : Bool)
    {D : Finset I} (U : P.compsOf (Finset.univ \ D))
    {K_U : (U.1 → Fin n) → (U.1 → Fin n) → ℝ} (hKU : ∀ x_U, IsProb (K_U x_U)) :
    IsProb (compJointLaw H P flip U K_U) := by
  let hU := P.compsOf_isConnectedSub U.2
  let u₀ : U.1 := P.repVert hU
  refine ⟨fun p => mul_nonneg (H.walkLaw_nonneg _ _ _ _) ((hKU _).1 _), ?_⟩
  unfold compJointLaw
  rw [Fintype.sum_prod_type]
  have h1 : ∀ x_U : U.1 → Fin n,
      (∑ f_U : U.1 → Fin n, H.walkLaw (P.restrictSub U.1 hU) u₀ flip x_U * K_U x_U f_U) =
        H.walkLaw (P.restrictSub U.1 hU) u₀ flip x_U := fun x_U => by
    rw [← Finset.mul_sum, (hKU x_U).2, mul_one]
  trans (∑ x_U : U.1 → Fin n, H.walkLaw (P.restrictSub U.1 hU) u₀ flip x_U)
  · exact Finset.sum_congr rfl fun x_U _ => h1 x_U
  · exact (H.walkLaw_isProb (P.restrictSub U.1 hU) u₀ flip).2

/-- Fresh boundary step marginal on `(X_u, f_U, X_y)` for `U ∈ compsOf (I \ D)` and `y ∈ ∂U`
(`powers.tex` lines 1743–1746). -/
private lemma marginal_lowBaseLaw_u_fU_y {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (H : PrunedHost n) (P : ConnectedPiece I) (origin : I) (flip : Bool)
    (hr1 : ∀ z : I, P.r z = 1) (D : Finset I)
    (K : ∀ U : P.compsOf (Finset.univ \ D), (U.1 → Fin n) → (U.1 → Fin n) → ℝ)
    (hK : ∀ U x_U, IsProb (K U x_U))
    (U : P.compsOf (Finset.univ \ D)) (y : P.boundaryExt U.1)
    (a : Fin n) (fU : U.1 → Fin n) (b : Fin n) :
    let hU := P.compsOf_isConnectedSub U.2
    let u := P.boundaryNbr hU y
    marginal (lowBaseLaw H P origin flip D K)
      (fun ω => (ω.1 u.1, (fun z : U.1 => ω.2 ⟨z.1, P.notMem_of_mem_oldComp U.2 z.2⟩), ω.1 y.1))
      (a, fU, b) =
    marginal (compJointLaw H P flip U (K U)) (fun p => (p.1 u, p.2)) (a, fU) * H.transP a b := by
  classical
  dsimp only
  let hU := P.compsOf_isConnectedSub U.2
  let u := P.boundaryNbr hU y
  let u₀ : U.1 := P.repVert hU
  let proj : ((I → Fin n) × ({z : I // z ∉ D} → Fin n)) →
      (U.1 → Fin n) × (∀ z : U.1, Fin (P.r z.1) → Fin n) × (P.boundaryExt U.1 → Fin n) :=
    fun ω =>
      (fun z : U.1 => ω.1 z.1,
       fun (z : U.1) (_ : Fin (P.r z.1)) => ω.2 ⟨z.1, P.notMem_of_mem_oldComp U.2 z.2⟩,
       fun y' : P.boundaryExt U.1 => ω.1 y'.1)
  let G : (U.1 → Fin n) × (∀ z : U.1, Fin (P.r z.1) → Fin n) × (P.boundaryExt U.1 → Fin n) →
      Fin n × (U.1 → Fin n) × Fin n :=
    fun q => (q.1 u, fun z => q.2.1 z ⟨0, P.r_pos z.1⟩, q.2.2 y)
  have hcomp : marginal (lowBaseLaw H P origin flip D K) (fun ω => G (proj ω)) (a, fU, b) =
      marginal (H.regLaw P U.1 hU (compInnerLaw H P flip U (K U))) G (a, fU, b) := by
    rw [marginal_comp, marginal_lowBaseLaw_eq_regLaw H P origin flip hr1 D K hK U]
  change marginal (lowBaseLaw H P origin flip D K) (fun ω => G (proj ω)) (a, fU, b) = _
  rw [hcomp]
  let fU_p : ∀ z : U.1, Fin (P.r z.1) → Fin n := fun z _ => fU z
  have hf_iff : ∀ g : ∀ z : U.1, Fin (P.r z.1) → Fin n,
      (fun z : U.1 => g z ⟨0, P.r_pos z.1⟩) = fU ↔ g = fU_p := by
    intro g
    constructor
    · intro h; funext z i
      have hi : i = ⟨0, P.r_pos z.1⟩ := by apply Fin.ext; have h1 := hr1 z.1; have h2 := i.2; omega
      rw [hi]; exact congrFun h z
    · rintro rfl; rfl
  let eB : (P.boundaryExt U.1 → Fin n) ≃ Fin n × ({y' : P.boundaryExt U.1 // y' ≠ y} → Fin n) := {
    toFun := fun t => (t y, fun y' => t y'.1)
    invFun := fun q y' => if hy : y' = y then q.1 else q.2 ⟨y', hy⟩
    left_inv := fun t => by funext y'; by_cases hy : y' = y <;> simp [hy]
    right_inv := fun ⟨v, t'⟩ => Prod.ext (by simp) (funext fun ⟨y', hy'⟩ => by simp [hy'])
  }
  unfold marginal PrunedHost.regLaw compInnerLaw compJointLaw
  dsimp only [G]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun xU _ => ?_
  rw [Fintype.sum_prod_type]
  -- Collapse `g` on LHS to `fU_p`, collapse `f'` on RHS to `fU`, and integrate out `t'` on LHS!
  have hrhs_x : (∑ f' : U.1 → Fin n, if (xU u, f') = (a, fU) then
        H.walkLaw (P.restrictSub U.1 hU) u₀ flip xU * K U xU f' else 0) =
      if xU u = a then H.walkLaw (P.restrictSub U.1 hU) u₀ flip xU * K U xU fU else 0 := by
    by_cases hx : xU u = a
    · simp only [hx, ↓reduceIte]
      trans (∑ f' : U.1 → Fin n, if f' = fU then
          H.walkLaw (P.restrictSub U.1 hU) u₀ flip xU * K U xU f' else 0)
      · refine Finset.sum_congr rfl fun f' _ => by by_cases hf : f' = fU <;> simp [hf]
      · simp
    · simp only [hx, ↓reduceIte]
      refine Finset.sum_eq_zero fun f' _ => ?_
      have hne : (xU u, f') ≠ (a, fU) := fun h => hx (congrArg Prod.fst h)
      simp [hne]
  have hrhs_match : (∑ f' : U.1 → Fin n,
        @ite ℝ ((xU (P.boundaryNbr hU y), f') = (a, fU)) (Classical.propDecidable _)
          (H.walkLaw (P.restrictSub U.1 hU) (P.repVert hU) flip xU * K U xU f') 0) =
      if xU u = a then H.walkLaw (P.restrictSub U.1 hU) u₀ flip xU * K U xU fU else 0 := by
    rw [← hrhs_x]
    refine Finset.sum_congr rfl fun f' _ => ?_
    by_cases h : (xU u, f') = (a, fU) <;> simp [u, u₀, h]
  have hlhs_match : (∑ g : ∀ z : U.1, Fin (P.r z.1) → Fin n, ∑ t : P.boundaryExt U.1 → Fin n,
        @ite ℝ (G (xU, g, t) = (a, fU, b)) (Classical.propDecidable _)
          ((H.walkLaw (P.restrictSub U.1 hU) (P.repVert hU) flip xU * K U xU (fun z => g z ⟨0, P.r_pos z.1⟩)) *
            ∏ y' : P.boundaryExt U.1, H.transP (xU (P.boundaryNbr hU y')) (t y')) 0) =
      (∑ g : ∀ z : U.1, Fin (P.r z.1) → Fin n, ∑ t : P.boundaryExt U.1 → Fin n,
        if (xU u, fun z => g z ⟨0, P.r_pos z.1⟩, t y) = (a, fU, b) then
          (H.walkLaw (P.restrictSub U.1 hU) u₀ flip xU * K U xU (fun z => g z ⟨0, P.r_pos z.1⟩)) *
            ∏ y' : P.boundaryExt U.1, H.transP (xU (P.boundaryNbr hU y')) (t y')
        else 0) :=
    Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun t _ => by
      by_cases h : (xU u, fun z => g z ⟨0, P.r_pos z.1⟩, t y) = (a, fU, b) <;> simp [G, u, u₀, h]
  rw [hlhs_match, hrhs_match]
  by_cases hxa : xU u = a
  · simp only [hxa, ↓reduceIte]
    trans (∑ t : P.boundaryExt U.1 → Fin n,
        if t y = b then
          (H.walkLaw (P.restrictSub U.1 hU) u₀ flip xU * K U xU fU) *
            ∏ y' : P.boundaryExt U.1, H.transP (xU (P.boundaryNbr hU y')) (t y')
        else 0)
    · trans (∑ g : ∀ z : U.1, Fin (P.r z.1) → Fin n,
          if g = fU_p then
            ∑ t : P.boundaryExt U.1 → Fin n,
              if t y = b then
                (H.walkLaw (P.restrictSub U.1 hU) u₀ flip xU * K U xU fU) *
                  ∏ y' : P.boundaryExt U.1, H.transP (xU (P.boundaryNbr hU y')) (t y')
              else 0
          else 0)
      · refine Finset.sum_congr rfl fun g _ => ?_
        by_cases hg : g = fU_p
        · subst hg
          simp only [↓reduceIte]
          refine Finset.sum_congr rfl fun t _ => ?_
          by_cases htb : t y = b <;> simp [htb, fU_p]
        · simp only [hg, ↓reduceIte]
          refine Finset.sum_eq_zero fun t _ => ?_
          have hne : (a, (fun z : U.1 => g z ⟨0, P.r_pos z.1⟩), t y) ≠ (a, fU, b) := fun h =>
            hg ((hf_iff g).mp (congrArg (fun q => q.2.1) h))
          simp [hne]
      · simp
    · by_cases hw0 : H.walkLaw (P.restrictSub U.1 hU) u₀ flip xU = 0
      · simp [hw0]
      · have hw_pos : 0 < H.walkLaw (P.restrictSub U.1 hU) u₀ flip xU :=
          lt_of_le_of_ne (H.walkLaw_nonneg _ _ _ _) (Ne.symm hw0)
        have hdeg_all := (H.walkLaw_pos_properties (P.restrictSub U.1 hU) u₀ flip hw_pos).1
        rw [← Fintype.sum_equiv eB.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
        trans (∑ v : Fin n, if v = b then
            (H.walkLaw (P.restrictSub U.1 hU) u₀ flip xU * K U xU fU) * H.transP a v else 0)
        · refine Finset.sum_congr rfl fun v _ => ?_
          have hev : ∀ t', (eB.symm (v, t')) y = v := fun _ => by simp [eB]
          by_cases hvb : v = b
          · subst hvb
            simp only [↓reduceIte]
            trans (∑ t' : {y' : P.boundaryExt U.1 // y' ≠ y} → Fin n,
                ((H.walkLaw (P.restrictSub U.1 hU) u₀ flip xU * K U xU fU) * H.transP a v) *
                  ∏ y' : {y' : P.boundaryExt U.1 // y' ≠ y},
                    H.transP (xU (P.boundaryNbr hU y'.1)) (t' y'))
            · refine Finset.sum_congr rfl fun t' _ => ?_
              simp only [hev t', ↓reduceIte]
              rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ y), hev t', show P.boundaryNbr hU y = u from rfl,
                hxa, ← mul_assoc]
              congr 1
              refine Finset.prod_bij
                (fun y' hy' => (⟨y', (Finset.mem_erase.mp hy').1⟩ : {y' : P.boundaryExt U.1 // y' ≠ y}))
                (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
                (fun y' _ => ⟨y'.1, Finset.mem_erase.mpr ⟨y'.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
                (fun y' hy' => by
                  have hne := (Finset.mem_erase.mp hy').1
                  simp [eB, hne])
            · rw [← Finset.mul_sum]
              have hprod1 : ∑ t' : {y' : P.boundaryExt U.1 // y' ≠ y} → Fin n,
                  ∏ y' : {y' : P.boundaryExt U.1 // y' ≠ y},
                    H.transP (xU (P.boundaryNbr hU y'.1)) (t' y') = 1 := by
                rw [← Fintype.prod_sum (fun (y' : {y' : P.boundaryExt U.1 // y' ≠ y}) (w : Fin n) =>
                  H.transP (xU (P.boundaryNbr hU y'.1)) w)]
                exact Finset.prod_eq_one fun y' _ =>
                  (H.transP_isProb_of_degH_pos (hdeg_all (P.boundaryNbr hU y'.1)).1).2
              rw [hprod1, mul_one]
          · simp only [hvb, ↓reduceIte]
            exact Finset.sum_eq_zero fun t' _ => by simp [hev t', hvb]
        · simp
  · simp only [hxa, ↓reduceIte, zero_mul]
    refine Finset.sum_eq_zero fun g _ => Finset.sum_eq_zero fun t _ => ?_
    have hne : (xU u, (fun z : U.1 => g z ⟨0, P.r_pos z.1⟩), t y) ≠ (a, fU, b) :=
      fun h => hxa (congrArg Prod.fst h)
    simp [hne]

/-- Marginal of `lowBaseLaw` on `(f_U, X_y)` for `U ∈ compsOf (I \ D)` and `y ∈ ∂U`, matching the
single-boundary factor inside `eq:forest`. -/
private lemma marginal_lowBaseLaw_fU_y {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (H : PrunedHost n) (P : ConnectedPiece I) (origin root : I) (flip : Bool)
    (hr1 : ∀ z : I, P.r z = 1) (D : Finset I)
    (K : ∀ U : P.compsOf (Finset.univ \ D), (U.1 → Fin n) → (U.1 → Fin n) → ℝ)
    (hK : ∀ U x_U, IsProb (K U x_U))
    (U : P.compsOf (Finset.univ \ D)) (y : P.boundaryExt U.1)
    (fU : U.1 → Fin n) (b : Fin n) :
    let hU := P.compsOf_isConnectedSub U.2
    marginal (lowBaseLaw H P origin flip D K)
      (fun ω => ((fun z : U.1 => ω.2 ⟨z.1, P.notMem_of_mem_oldComp U.2 z.2⟩), ω.1 y.1))
      (fU, b) =
    ∑ xU : U.1 → Fin n,
      H.walkLaw (P.restrictSub U.1 hU) (P.topVert root hU) flip xU * K U xU fU *
        H.transP (xU (P.boundaryNbr hU y)) b := by
  classical
  dsimp only
  let hU := P.compsOf_isConnectedSub U.2
  let u := P.boundaryNbr hU y
  let u₀ : U.1 := P.repVert hU
  have hsum_a : marginal (lowBaseLaw H P origin flip D K)
        (fun ω => ((fun z : U.1 => ω.2 ⟨z.1, P.notMem_of_mem_oldComp U.2 z.2⟩), ω.1 y.1)) (fU, b) =
      ∑ a : Fin n, marginal (lowBaseLaw H P origin flip D K)
        (fun ω => (ω.1 u.1, (fun z : U.1 => ω.2 ⟨z.1, P.notMem_of_mem_oldComp U.2 z.2⟩), ω.1 y.1))
        (a, fU, b) := by
    unfold marginal
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    trans (∑ a : Fin n, if a = ω.1 u.1 then
        (if ((fun z : U.1 => ω.2 ⟨z.1, P.notMem_of_mem_oldComp U.2 z.2⟩), ω.1 y.1) = (fU, b)
          then lowBaseLaw H P origin flip D K ω else 0) else 0)
    · simp
    · refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : a = ω.1 u.1
      · subst ha
        by_cases hfb : ((fun z : U.1 => ω.2 ⟨z.1, P.notMem_of_mem_oldComp U.2 z.2⟩), ω.1 y.1) = (fU, b)
        · rcases Prod.mk.inj hfb with ⟨hf, hb⟩; simp [hf, hb]
        · have hne : (ω.1 u.1, (fun z : U.1 => ω.2 ⟨z.1, P.notMem_of_mem_oldComp U.2 z.2⟩), ω.1 y.1) ≠
              (ω.1 u.1, fU, b) := fun h => hfb (Prod.ext (congrArg (fun q => q.2.1) h) (congrArg (fun q => q.2.2) h))
          simp [hfb, hne]
      · have hne : (ω.1 u.1, (fun z : U.1 => ω.2 ⟨z.1, P.notMem_of_mem_oldComp U.2 z.2⟩), ω.1 y.1) ≠
            (a, fU, b) := fun h => ha (congrArg Prod.fst h).symm
        simp [ha, hne]
  rw [hsum_a]
  trans (∑ a : Fin n, marginal (compJointLaw H P flip U (K U)) (fun p => (p.1 u, p.2)) (a, fU) * H.transP a b)
  · exact Finset.sum_congr rfl fun a _ =>
      marginal_lowBaseLaw_u_fU_y H P origin flip hr1 D K hK U y a fU b
  · unfold marginal compJointLaw
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun xU _ => ?_
    trans (∑ f' : U.1 → Fin n, if f' = fU then
        H.walkLaw (P.restrictSub U.1 hU) u₀ flip xU * K U xU f' * H.transP (xU u) b else 0)
    · refine Finset.sum_congr rfl fun f' _ => ?_
      by_cases hf : f' = fU
      · subst hf
        simp only [↓reduceIte]
        trans (∑ a : Fin n, if a = xU u then
            H.walkLaw (P.restrictSub U.1 hU) u₀ flip xU * K U xU f' * H.transP a b else 0)
        · refine Finset.sum_congr rfl fun a _ => ?_
          by_cases ha : a = xU u
          · subst ha; simp [u₀]
          · have hne : (xU u, f') ≠ (a, f') := fun h => ha (congrArg Prod.fst h).symm
            simp [ha, hne]
        · simp
      · simp only [hf, ↓reduceIte]
        refine Finset.sum_eq_zero fun a _ => ?_
        have hne : (xU u, f') ≠ (a, fU) := fun h => hf (congrArg Prod.snd h)
        simp [hne]
    · simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [H.walkLaw_reroot (P.restrictSub U.1 hU) u₀ (P.topVert root hU) flip xU]

/-! ### Auxiliary-Coin Stage Law and Distinctness Predicates -/

/-- Auxiliary-coin extension `stageLaw base acc (p, b) = base p * (if b then acc p else 1 - acc p)`. -/
def stageLaw {α : Type*} (base acc : α → ℝ) : α × Bool → ℝ :=
  fun ω => base ω.1 * (if ω.2 then acc ω.1 else 1 - acc ω.1)

private lemma stageLaw_isProb {α : Type*} [Fintype α] {base acc : α → ℝ}
    (hbase : IsProb base) (hacc : ∀ p, 0 ≤ acc p ∧ acc p ≤ 1) :
    IsProb (stageLaw base acc) := by
  refine ⟨fun ⟨p, b⟩ => mul_nonneg (hbase.1 p) (by
    cases b
    · simp; linarith [(hacc p).2]
    · simp [(hacc p).1]), ?_⟩
  unfold stageLaw
  rw [Fintype.sum_prod_type]
  have h1 : ∀ p : α, (∑ b : Bool, base p * (if b then acc p else 1 - acc p)) = base p := fun p => by
    rw [Fintype.sum_bool]; simp; ring
  simp_rw [h1]
  exact hbase.2

private lemma marginal_stageLaw_fst {α : Type*} [Fintype α] (base acc : α → ℝ) :
    marginal (stageLaw base acc) Prod.fst = base := by
  classical
  funext p
  unfold marginal stageLaw
  rw [Fintype.sum_prod_type]
  trans (∑ q : α, if q = p then base q else 0)
  · refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : q = p
    · subst hq; rw [Fintype.sum_bool]; simp; ring
    · simp [hq]
  · simp

private lemma marginal_stageLaw_comp_fst {α β : Type*} [Fintype α] (base acc : α → ℝ) (φ : α → β) :
    marginal (stageLaw base acc) (fun ω : α × Bool => φ ω.1) = marginal base φ := by
  funext b
  rw [marginal_comp (stageLaw base acc) Prod.fst φ b, marginal_stageLaw_fst]

private lemma prob_stageLaw_true_and {α : Type*} [Fintype α] (base acc : α → ℝ) (P : α → Prop)
    [DecidablePred P] :
    prob (stageLaw base acc) (fun ω : α × Bool => ω.2 = true ∧ P ω.1) =
      ∑ p : α, if P p then base p * acc p else 0 := by
  classical
  unfold prob stageLaw
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_bool]
  by_cases hP : P p <;> simp [hP]

private lemma prob_stageLaw_true {α : Type*} [Fintype α] (base acc : α → ℝ) :
    prob (stageLaw base acc) (fun ω : α × Bool => ω.2 = true) = ∑ p : α, base p * acc p := by
  have h := prob_stageLaw_true_and base acc (fun _ => True)
  simpa using h

/-- Distinctness of walk images `x` and old labels `f_{I \ D}` at stage `D`. -/
def AllDistinctOld {I : Type*} {n : ℕ} (D : Finset I) (x : I → Fin n)
    (f : {u : I // u ∉ D} → Fin n) : Prop :=
  Function.Injective x ∧ Function.Injective f ∧ ∀ (z : I) (u : {u : I // u ∉ D}), x z ≠ f u

/-- Distinctness of walk images `x` and complete label record `w : I → Fin n`. -/
def AllDistinctFull {I : Type*} {n : ℕ} (x w : I → Fin n) : Prop :=
  Function.Injective x ∧ Function.Injective w ∧ ∀ z₁ z₂ : I, x z₁ ≠ w z₂

/-- Probability sequence for an auxiliary-coin stage state (`powers.tex`, lines 1702–1716). -/
noncomputable abbrev stageProbSeq {lam : ℝ} {mc : MinimalCounterexample lam}
    {D : Finset (Fin mc.m)} (seq : CounterexampleSeq mc) (origin : Fin mc.m)
    (K_comp : ∀ j (U : mc.piece.compsOf (Finset.univ \ D)),
      (U.1 → Fin (seq.n j)) → (U.1 → Fin (seq.n j)) → ℝ)
    (hK_prob : ∀ j U xU, IsProb (K_comp j U xU))
    (accept : ∀ j, ((Fin mc.m → Fin (seq.n j)) × ({u : Fin mc.m // u ∉ D} → Fin (seq.n j))) → ℝ)
    (hacc_01 : ∀ j p, 0 ≤ accept j p ∧ accept j p ≤ 1) : ProbSeq where
  Ω := fun j => ((Fin mc.m → Fin (seq.n j)) × ({u : Fin mc.m // u ∉ D} → Fin (seq.n j))) × Bool
  law := fun j => stageLaw (lowBaseLaw (seq.H j) mc.piece origin mc.flip D (K_comp j)) (accept j)
  isProb := fun j => stageLaw_isProb (lowBaseLaw_isProb _ _ _ _ _ _ (hK_prob j)) (hacc_01 j)

/-- Inductive stage invariant at pending set `D ⊆ Fin mc.m` (`powers.tex`, lines 1702–1716). -/
structure StageState (lam : ℝ) (mc : MinimalCounterexample lam) (D : Finset (Fin mc.m)) where
  seq : CounterexampleSeq mc
  origin : Fin mc.m
  K_comp : ∀ j (U : mc.piece.compsOf (Finset.univ \ D)),
    (U.1 → Fin (seq.n j)) → (U.1 → Fin (seq.n j)) → ℝ
  hK_prob : ∀ j U xU, IsProb (K_comp j U xU)
  hK_supp : ∀ j U xU fU, (∀ z : U.1, 0 < (seq.H j).degH (xU z)) →
    0 < K_comp j U xU fU → ∀ z : U.1, (seq.H j).hostG.graph.Adj (xU z) (fU z)
  accept : ∀ j, ((Fin mc.m → Fin (seq.n j)) × ({u : Fin mc.m // u ∉ D} → Fin (seq.n j))) → ℝ
  hacc_01 : ∀ j p, 0 ≤ accept j p ∧ accept j p ≤ 1
  pos_mass : ∃ ε : ℝ, 0 < ε ∧ ∀ j,
    ε ≤ ∑ p, lowBaseLaw (seq.H j) mc.piece origin mc.flip D (K_comp j) p * accept j p
  good_on_event : ∀ j p,
    0 < lowBaseLaw (seq.H j) mc.piece origin mc.flip D (K_comp j) p * accept j p →
      AllDistinctOld D p.1 p.2
  old_diffuse : ∀ u : Fin mc.m, u ∉ D →
    IsDiffuse (stageProbSeq seq origin K_comp hK_prob accept hacc_01)
      (fun _ ω => ω.2 = true)
      (fun _ ω => ω.1.1 u)
      (fun _ ω => (fun z : D => ω.1.1 z.1, ω.1.2))

/-- Probability sequence associated with a `StageState`. -/
noncomputable abbrev StageState.probSeq {lam : ℝ} {mc : MinimalCounterexample lam}
    {D : Finset (Fin mc.m)} (st : StageState lam mc D) : ProbSeq :=
  stageProbSeq st.seq st.origin st.K_comp st.hK_prob st.accept st.hacc_01

/-- The positive event `E` on `st.probSeq` (coin flip = `true`). -/
def StageState.event {lam : ℝ} {mc : MinimalCounterexample lam}
    {D : Finset (Fin mc.m)} (st : StageState lam mc D) : ∀ j, st.probSeq.Ω j → Prop :=
  fun _ ω => ω.2 = true

/-- The pending-and-old record `L = (X_D, f_{I \ D})` on `st.probSeq`. -/
def StageState.L_map {lam : ℝ} {mc : MinimalCounterexample lam}
    {D : Finset (Fin mc.m)} (st : StageState lam mc D) :
    ∀ j, st.probSeq.Ω j → (D → Fin (st.seq.n j)) × ({u : Fin mc.m // u ∉ D} → Fin (st.seq.n j)) :=
  fun _ ω => (fun z : D => ω.1.1 z.1, ω.1.2)

private lemma StageState.marginal_law_fst {lam : ℝ} {mc : MinimalCounterexample lam}
    {D : Finset (Fin mc.m)} (st : StageState lam mc D) (j : ℕ) :
    marginal (st.probSeq.law j) Prod.fst =
      lowBaseLaw (st.seq.H j) mc.piece st.origin mc.flip D (st.K_comp j) :=
  marginal_stageLaw_fst _ _

private lemma StageState.marginal_law_comp_fst {lam : ℝ} {mc : MinimalCounterexample lam}
    {D : Finset (Fin mc.m)} (st : StageState lam mc D) (j : ℕ) {β : Type*}
    (φ : ((Fin mc.m → Fin (st.seq.n j)) × ({u : Fin mc.m // u ∉ D} → Fin (st.seq.n j))) → β) :
    marginal (st.probSeq.law j) (fun ω => φ ω.1) =
      marginal (lowBaseLaw (st.seq.H j) mc.piece st.origin mc.flip D (st.K_comp j)) φ :=
  marginal_stageLaw_comp_fst _ _ φ

private lemma StageState.event_pos {lam : ℝ} {mc : MinimalCounterexample lam}
    {D : Finset (Fin mc.m)} (st : StageState lam mc D) :
    PositiveEvent st.probSeq st.event := by
  rcases st.pos_mass with ⟨ε, hε, hge⟩
  refine ⟨ε, hε, fun j => ?_⟩
  change ε ≤ prob (stageLaw _ _) (fun ω => ω.2 = true)
  rw [prob_stageLaw_true]
  exact hge j

/-- Every vertex of a `MinimalCounterexample lam` with `lam < 2` has `r z = 1`
(`powers.tex`, line 1690). -/
private lemma minimalCounterexample_r_eq_one {lam : ℝ} (hlam_lt : lam < 2)
    (mc : MinimalCounterexample lam) (z : Fin mc.m) : mc.piece.r z = 1 :=
  low_density_root_eq_one hlam_lt (mc.piece.r_pos z) (by
    have h := mc.bal {z} (mc.piece.singleton_isConnectedSub z)
    simpa [ConnectedPiece.wSet, treeWeight] using h)

/-- Helper: on a `StageState`, positive weight on `st.event` gives walk properties, `K_comp`
support, and `AllDistinctOld`. -/
private lemma StageState.support_properties {lam : ℝ} {mc : MinimalCounterexample lam}
    {D : Finset (Fin mc.m)} (st : StageState lam mc D) {j : ℕ} {ω : st.probSeq.Ω j}
    (hE : st.event j ω) (hpos : 0 < st.probSeq.law j ω) :
    ((∀ z : Fin mc.m, 0 < (st.seq.H j).degH (ω.1.1 z) ∧
        (st.seq.H j).hostG.side (ω.1.1 z) = xor (mc.piece.isA z) mc.flip) ∧
     (∀ u v : Fin mc.m, mc.piece.tree.Adj u v → (st.seq.H j).subH.Adj (ω.1.1 u) (ω.1.1 v))) ∧
    (∀ U : mc.piece.compsOf (Finset.univ \ D), ∀ z : U.1,
      (st.seq.H j).hostG.graph.Adj (ω.1.1 z.1) (ω.1.2 ⟨z.1, mc.piece.notMem_of_mem_oldComp U.2 z.2⟩)) ∧
    AllDistinctOld D ω.1.1 ω.1.2 := by
  have hb_eq : ω.2 = true := hE
  have hprod_pos : 0 < lowBaseLaw (st.seq.H j) mc.piece st.origin mc.flip D (st.K_comp j) ω.1 *
      st.accept j ω.1 := by
    change 0 < stageLaw _ _ ω at hpos
    unfold stageLaw at hpos
    simpa [hb_eq] using hpos
  have hdist := st.good_on_event j ω.1 hprod_pos
  have hbase_pos : 0 < lowBaseLaw (st.seq.H j) mc.piece st.origin mc.flip D (st.K_comp j) ω.1 := by
    by_contra h0
    have h0' : lowBaseLaw (st.seq.H j) mc.piece st.origin mc.flip D (st.K_comp j) ω.1 = 0 :=
      le_antisymm (not_lt.mp h0) ((lowBaseLaw_isProb _ _ _ _ _ _ (st.hK_prob j)).1 ω.1)
    rw [h0', zero_mul] at hprod_pos
    exact lt_irrefl 0 hprod_pos
  unfold lowBaseLaw at hbase_pos
  have hw_pos : 0 < (st.seq.H j).walkLaw mc.piece st.origin mc.flip ω.1.1 := by
    by_contra h0
    have h0' : (st.seq.H j).walkLaw mc.piece st.origin mc.flip ω.1.1 = 0 :=
      le_antisymm (not_lt.mp h0) ((st.seq.H j).walkLaw_nonneg _ _ _ _)
    rw [h0', zero_mul] at hbase_pos
    exact lt_irrefl 0 hbase_pos
  have hwalk := (st.seq.H j).walkLaw_pos_properties mc.piece st.origin mc.flip hw_pos
  have hK_adj : ∀ U : mc.piece.compsOf (Finset.univ \ D), ∀ z : U.1,
      (st.seq.H j).hostG.graph.Adj (ω.1.1 z.1) (ω.1.2 ⟨z.1, mc.piece.notMem_of_mem_oldComp U.2 z.2⟩) := by
    intro U z
    have hKU_pos : 0 < st.K_comp j U (fun w => ω.1.1 w.1)
        (fun w => ω.1.2 ⟨w.1, mc.piece.notMem_of_mem_oldComp U.2 w.2⟩) := by
      by_contra h0
      have h0' : st.K_comp j U (fun w => ω.1.1 w.1)
          (fun w => ω.1.2 ⟨w.1, mc.piece.notMem_of_mem_oldComp U.2 w.2⟩) = 0 :=
        le_antisymm (not_lt.mp h0) ((st.hK_prob j U _).1 _)
      have hp0 : (∏ U' : mc.piece.compsOf (Finset.univ \ D),
          st.K_comp j U' (fun w => ω.1.1 w.1)
            (fun w => ω.1.2 ⟨w.1, mc.piece.notMem_of_mem_oldComp U'.2 w.2⟩)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ U) h0'
      rw [hp0, mul_zero] at hbase_pos
      exact lt_irrefl 0 hbase_pos
    exact st.hK_supp j U _ _ (fun w => (hwalk.1 w.1).1) hKU_pos z
  exact ⟨hwalk, hK_adj, hdist⟩

/-- **Base Case (`D = Finset.univ`, `powers.tex` line 1715):**
Initially all positions are pending (`D = I`), there are no old components, and `E` is
injectivity of the stationary tree walk (positive mass `≥ 1/2` once `d_j` is large). -/
private theorem stageState_univ {lam : ℝ} (mc : MinimalCounterexample lam) :
    Nonempty (StageState lam mc Finset.univ) := by
  classical
  obtain ⟨seq0, _, _⟩ := prune_counterexample_seq mc
  let origin : Fin mc.m := ⟨0, by have := mc.m_ge_two; omega⟩
  have hd_tend := seq0.d_tendsto
  rw [Filter.tendsto_atTop] at hd_tend
  obtain ⟨j₀, hj₀⟩ := Filter.eventually_atTop.mp
    (hd_tend (2 * ((mc.m : ℝ) ^ 2) / seq0.c_lo_lb + 1))
  let φ : ℕ → ℕ := fun j => j + j₀
  have hφ_mono : StrictMono φ := fun a b h => Nat.add_lt_add_right h j₀
  let seq := seq0.subseq hφ_mono
  have hcomps_emp : mc.piece.compsOf (Finset.univ \ (Finset.univ : Finset (Fin mc.m))) = ∅ := by
    simp [ConnectedPiece.compsOf]
  have hno_old : ∀ U : mc.piece.compsOf (Finset.univ \ (Finset.univ : Finset (Fin mc.m))), False := by
    intro U; exact Finset.notMem_empty U.1 (hcomps_emp ▸ U.2)
  let K_comp : ∀ j (U : mc.piece.compsOf (Finset.univ \ (Finset.univ : Finset (Fin mc.m)))),
      (U.1 → Fin (seq.n j)) → (U.1 → Fin (seq.n j)) → ℝ := fun _ U => False.elim (hno_old U)
  let accept : ∀ j, ((Fin mc.m → Fin (seq.n j)) × ({u : Fin mc.m // u ∉ (Finset.univ : Finset (Fin mc.m))} → Fin (seq.n j))) → ℝ :=
    fun _ p => if Function.Injective p.1 then 1 else 0
  refine ⟨{
    seq := seq
    origin := origin
    K_comp := K_comp
    hK_prob := fun _ U => False.elim (hno_old U)
    hK_supp := fun _ U => False.elim (hno_old U)
    accept := accept
    hacc_01 := fun _ p => by dsimp only [accept]; split_ifs <;> norm_num
    pos_mass := ?_
    good_on_event := ?_
    old_diffuse := fun u hu => False.elim (hu (Finset.mem_univ u))
  }⟩
  · refine ⟨1 / 2, by norm_num, fun j => ?_⟩
    -- Notice `{u // u ∉ univ} → Fin n` has cardinality 1 (unique empty function `f₀`).
    let f₀ : {u : Fin mc.m // u ∉ (Finset.univ : Finset (Fin mc.m))} → Fin (seq.n j) :=
      fun u => False.elim (u.2 (Finset.mem_univ u.1))
    have huniq_f : ∀ f : {u : Fin mc.m // u ∉ (Finset.univ : Finset (Fin mc.m))} → Fin (seq.n j),
        f = f₀ := fun f => funext fun u => False.elim (u.2 (Finset.mem_univ u.1))
    have hsum_eq : (∑ p : (Fin mc.m → Fin (seq.n j)) ×
          ({u : Fin mc.m // u ∉ (Finset.univ : Finset (Fin mc.m))} → Fin (seq.n j)),
          lowBaseLaw (seq.H j) mc.piece origin mc.flip Finset.univ (K_comp j) p * accept j p) =
        prob ((seq.H j).walkLaw mc.piece origin mc.flip) Function.Injective := by
      rw [Fintype.sum_prod_type]
      unfold prob lowBaseLaw accept
      refine Finset.sum_congr rfl fun x _ => ?_
      have huniv_f : (Finset.univ : Finset ({u : Fin mc.m // u ∉ (Finset.univ : Finset (Fin mc.m))} → Fin (seq.n j))) = {f₀} := by
        ext f; simp [huniq_f f]
      rw [huniv_f, Finset.sum_singleton]
      have hprod1 : (∏ U : mc.piece.compsOf (Finset.univ \ (Finset.univ : Finset (Fin mc.m))),
          K_comp j U (fun z => x z.1) (fun z => f₀ ⟨z.1, mc.piece.notMem_of_mem_oldComp U.2 z.2⟩)) = 1 :=
        Finset.prod_eq_one fun U _ => False.elim (hno_old U)
      rw [hprod1, mul_one]
      by_cases hi : Function.Injective x <;> simp [hi]
    rw [hsum_eq]
    have hnot_inj : prob ((seq.H j).walkLaw mc.piece origin mc.flip) (fun x => ¬Function.Injective x) ≤ 1 / 2 := by
      have hcov : prob ((seq.H j).walkLaw mc.piece origin mc.flip) (fun x => ¬Function.Injective x) ≤
          ∑ q : Fin mc.m × Fin mc.m,
            prob ((seq.H j).walkLaw mc.piece origin mc.flip) (fun x => q.1 ≠ q.2 ∧ x q.1 = x q.2) := by
        refine le_trans (prob_mono ((seq.H j).walkLaw_isProb mc.piece origin mc.flip).1 fun x hni => ?_)
          (prob_exists_finset_le ((seq.H j).walkLaw_isProb mc.piece origin mc.flip).1 Finset.univ _)
        unfold Function.Injective at hni
        push Not at hni
        rcases hni with ⟨z₁, z₂, heq, hne⟩
        exact ⟨(z₁, z₂), Finset.mem_univ _, hne, heq⟩
      have hper : ∀ q : Fin mc.m × Fin mc.m,
          prob ((seq.H j).walkLaw mc.piece origin mc.flip) (fun x => q.1 ≠ q.2 ∧ x q.1 = x q.2) ≤
            1 / (seq0.c_lo_lb * (seq.H j).d) := by
        rintro ⟨z₁, z₂⟩
        by_cases hne : z₁ = z₂
        · subst hne
          have h0 : prob ((seq.H j).walkLaw mc.piece origin mc.flip) (fun x => z₁ ≠ z₁ ∧ x z₁ = x z₁) = 0 := by
            rw [prob_congr (F := fun _ => False) (fun _ => rfl) (fun _ => by simp), prob_false]
          rw [h0]
          have := seq0.c_lo_lb_pos; have := (seq.H j).d_pos; positivity
        · have hrew : prob ((seq.H j).walkLaw mc.piece origin mc.flip) (fun x => z₁ ≠ z₂ ∧ x z₁ = x z₂) =
              prob ((seq.H j).walkLaw mc.piece origin mc.flip) (fun x => x z₁ = id (x z₂)) :=
            prob_congr (fun _ => rfl) (fun _ => by simp [hne])
          rw [hrew]
          refine le_trans ((seq.H j).prob_walkLaw_hit_target_le mc.piece origin mc.flip (Ne.symm hne) id) ?_
          exact one_div_le_one_div_of_le (mul_pos seq0.c_lo_lb_pos (seq.H j).d_pos)
            (mul_le_mul_of_nonneg_right (seq0.c_lo_ge (φ j)) (le_of_lt (seq.H j).d_pos))
      have hsum_le : (∑ q : Fin mc.m × Fin mc.m,
            prob ((seq.H j).walkLaw mc.piece origin mc.flip) (fun x => q.1 ≠ q.2 ∧ x q.1 = x q.2)) ≤
          ((mc.m : ℝ) ^ 2) / (seq0.c_lo_lb * (seq.H j).d) := by
        calc
          ∑ q : Fin mc.m × Fin mc.m,
              prob ((seq.H j).walkLaw mc.piece origin mc.flip) (fun x => q.1 ≠ q.2 ∧ x q.1 = x q.2)
              ≤ ∑ _q : Fin mc.m × Fin mc.m, (1 / (seq0.c_lo_lb * (seq.H j).d)) :=
                Finset.sum_le_sum fun q _ => hper q
          _ = ((Fintype.card (Fin mc.m × Fin mc.m) : ℕ) : ℝ) * (1 / (seq0.c_lo_lb * (seq.H j).d)) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ = ((mc.m : ℝ) ^ 2) / (seq0.c_lo_lb * (seq.H j).d) := by
                rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, sq, mul_one_div]
      have hd_big : 2 * ((mc.m : ℝ) ^ 2) / seq0.c_lo_lb < (seq.H j).d := by
        have := hj₀ (φ j) (Nat.le_add_left j₀ j)
        change 2 * ((mc.m : ℝ) ^ 2) / seq0.c_lo_lb + 1 ≤ (seq.H j).d at this
        linarith
      have hhalf : ((mc.m : ℝ) ^ 2) / (seq0.c_lo_lb * (seq.H j).d) ≤ 1 / 2 := by
        rw [div_le_iff₀ (mul_pos seq0.c_lo_lb_pos (seq.H j).d_pos)]
        have hmul := mul_le_mul_of_nonneg_left (le_of_lt hd_big)
          (show 0 ≤ (1 / 2 : ℝ) * seq0.c_lo_lb by have := seq0.c_lo_lb_pos; positivity)
        have heq : (1 / 2 : ℝ) * seq0.c_lo_lb * (2 * ((mc.m : ℝ) ^ 2) / seq0.c_lo_lb) = (mc.m : ℝ) ^ 2 := by
          field_simp [ne_of_gt seq0.c_lo_lb_pos]
        linarith
      exact le_trans (le_trans hcov hsum_le) hhalf
    have hadd := prob_add_prob_and_not ((seq.H j).walkLaw mc.piece origin mc.flip) (fun _ => True) Function.Injective
    rw [prob_true, ((seq.H j).walkLaw_isProb mc.piece origin mc.flip).2] at hadd
    have h1 : prob ((seq.H j).walkLaw mc.piece origin mc.flip) (fun x => True ∧ Function.Injective x) =
        prob ((seq.H j).walkLaw mc.piece origin mc.flip) Function.Injective :=
      prob_congr (fun _ => rfl) (fun _ => by simp)
    have h2 : prob ((seq.H j).walkLaw mc.piece origin mc.flip) (fun x => True ∧ ¬Function.Injective x) =
        prob ((seq.H j).walkLaw mc.piece origin mc.flip) (fun x => ¬Function.Injective x) :=
      prob_congr (fun _ => rfl) (fun _ => by simp)
    linarith
  · intro j p hpos
    refine ⟨?_, fun u => False.elim (u.2 (Finset.mem_univ u.1)),
      fun _ u => False.elim (u.2 (Finset.mem_univ u.1))⟩
    by_contra hni
    have h0 : accept j p = 0 := by simp [accept, hni]
    rw [h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos

/-- Helper applying §2.4 (`registration_of_diffuse_component`) to any old component
`U ∈ mc.piece.compsOf (Finset.univ \ D)` of a `StageState` (`powers.tex` lines 1717–1721). -/
private theorem oldComp_hasTwoExtNbrs {lam : ℝ} (hlam_lt : lam < 2)
    {mc : MinimalCounterexample lam} {D : Finset (Fin mc.m)}
    (st : StageState lam mc D) (U : mc.piece.compsOf (Finset.univ \ D)) :
    mc.piece.HasTwoExtNbrs U.1 := by
  classical
  have hr1 : ∀ z : Fin mc.m, mc.piece.r z = 1 := minimalCounterexample_r_eq_one hlam_lt mc
  let hU := mc.piece.compsOf_isConnectedSub U.2
  let X_U : ∀ j, st.probSeq.Ω j → (U.1 → Fin (st.seq.n j)) := fun _ ω z => ω.1.1 z.1
  let F_U : ∀ j, st.probSeq.Ω j → (∀ z : U.1, Fin (mc.piece.r z.1) → Fin (st.seq.n j)) :=
    fun _ ω z _ => ω.1.2 ⟨z.1, mc.piece.notMem_of_mem_oldComp U.2 z.2⟩
  let T_U : ∀ j, st.probSeq.Ω j → (mc.piece.boundaryExt U.1 → Fin (st.seq.n j)) :=
    fun _ ω y => ω.1.1 y.1
  let μ_in : ∀ j, ((U.1 → Fin (st.seq.n j)) × (∀ z : U.1, Fin (mc.piece.r z.1) → Fin (st.seq.n j))) → ℝ :=
    fun j => compInnerLaw (st.seq.H j) mc.piece mc.flip U (st.K_comp j U)
  have hμ_prob : ∀ j, IsProb (μ_in j) := fun j =>
    compInnerLaw_isProb (st.seq.H j) mc.piece mc.flip hr1 U (st.hK_prob j U)
  have hμ_marg : ∀ j (u : U.1) (a : Fin (st.seq.n j)),
      marginal (μ_in j) (fun p => p.1 u) a ≤ 1 * (st.seq.H j).nuClass (xor (mc.piece.isA u.1) mc.flip) a := by
    intro j u a
    rw [one_mul]
    exact le_of_eq (compInnerLaw_marginal (st.seq.H j) mc.piece mc.flip hr1 U (st.hK_prob j U) u a)
  have hmarg : ∀ j, marginal (st.probSeq.law j) (fun ω => (X_U j ω, F_U j ω, T_U j ω)) =
      (st.seq.H j).regLaw mc.piece U.1 hU (μ_in j) := fun j => by
    rw [st.marginal_law_comp_fst j (fun p =>
      (fun z : U.1 => p.1 z.1,
       fun (z : U.1) (_ : Fin (mc.piece.r z.1)) => p.2 ⟨z.1, mc.piece.notMem_of_mem_oldComp U.2 z.2⟩,
       fun y : mc.piece.boundaryExt U.1 => p.1 y.1))]
    exact marginal_lowBaseLaw_eq_regLaw (st.seq.H j) mc.piece st.origin mc.flip hr1 D (st.K_comp j) (st.hK_prob j) U
  -- Restrict `st.event` to positive-weight atoms (unchanged probability!).
  let E_pos : ∀ j, st.probSeq.Ω j → Prop := fun j ω => st.event j ω ∧ 0 < st.probSeq.law j ω
  have hE_pos : PositiveEvent st.probSeq E_pos := by
    rcases st.event_pos with ⟨ε, hε, hge⟩
    refine ⟨ε, hε, fun j => le_trans (hge j) (le_of_eq ?_)⟩
    unfold prob
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h0 : st.probSeq.law j ω = 0
    · dsimp only [E_pos, StageState.probSeq, stageProbSeq] at h0 ⊢; split_ifs <;> simp [h0]
    · have hp : 0 < st.probSeq.law j ω := lt_of_le_of_ne ((st.probSeq.isProb j).1 ω) (Ne.symm h0)
      by_cases he : st.event j ω <;> simp [E_pos, he, hp]
  have hE_dist : ∀ j ω, E_pos j ω → DistinctInnerAndExt mc.piece U.1 (X_U j ω) (F_U j ω) (T_U j ω) := by
    intro j ω ⟨hE, hpos⟩
    have ⟨_, _, hdist⟩ := st.support_properties hE hpos
    refine ⟨fun a b hab => Subtype.ext (hdist.1 hab), ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro z i₁ i₂ _
      apply Fin.ext; have h1 := hr1 z.1; have hi1 := i₁.2; have hi2 := i₂.2; omega
    · intro z₁ z₂ i₁ i₂ hne heq
      have hsub := hdist.2.1 heq
      exact hne (Subtype.ext (congrArg (Subtype.val : {u : Fin mc.m // u ∉ D} → Fin mc.m) hsub))
    · intro y₁ y₂ heq
      exact Subtype.ext (hdist.1 heq)
    · intro z i y
      exact (hdist.2.2 y.1 ⟨z.1, mc.piece.notMem_of_mem_oldComp U.2 z.2⟩).symm
    · intro u z i
      exact hdist.2.2 u.1 ⟨z.1, mc.piece.notMem_of_mem_oldComp U.2 z.2⟩
    · intro u y heq
      have hu_eq := hdist.1 heq
      exact (mc.piece.mem_boundaryExt_iff.mp y.2).1 (hu_eq ▸ u.2)
  have hE_real : ∀ j ω, E_pos j ω →
      IsRealisation (st.seq.H j).hostG mc.piece U.1 hU mc.flip (F_U j ω) (T_U j ω) (X_U j ω) := by
    intro j ω hω
    have ⟨hwalk, hK_adj, _⟩ := st.support_properties hω.1 hω.2
    refine isRealisation_of_distinct_adj (st.seq.H j).hostG mc.piece U.1 hU mc.flip
      (hE_dist j ω hω) (fun z => (hwalk.1 z.1).2)
      (fun z₁ z₂ hadj => (st.seq.H j).subH_le (hwalk.2 z₁.1 z₂.1 hadj))
      (fun z _ => hK_adj U z)
      (fun y => (st.seq.H j).subH_le (hwalk.2 (mc.piece.boundaryNbr hU y).1 y.1 (mc.piece.boundaryNbr_adj hU y)))
  have hE_diff : ∀ z : U.1, IsDiffuse st.probSeq E_pos (fun j ω => X_U j ω z) (fun j ω => (F_U j ω, T_U j ω)) := by
    intro z
    have hdiff := (st.old_diffuse z.1 (mc.piece.notMem_of_mem_oldComp U.2 z.2)).mono_event (E' := E_pos) (fun _ _ h => h.1)
    refine hdiff.of_factor (fun j => ⟨fun l =>
      (fun (w : U.1) (_ : Fin (mc.piece.r w.1)) => l.2 ⟨w.1, mc.piece.notMem_of_mem_oldComp U.2 w.2⟩,
       fun y : mc.piece.boundaryExt U.1 => l.1 ⟨y.1, mc.piece.boundaryExt_subset_of_oldComp U.2 y.2⟩),
      fun _ _ => rfl⟩)
  exact registration_of_diffuse_component st.seq hU st.probSeq X_U F_U T_U μ_in hμ_prob
    zero_lt_one hμ_marg hmarg hE_pos hE_dist hE_real hE_diff

/-- **Terminal Contradiction (`D = ∅`, `powers.tex` lines 1717–1718):**
An empty pending set gives a single old component `U = I` with no boundary edges, contradicting
`oldComp_hasTwoExtNbrs`. -/
private theorem stageState_empty_false {lam : ℝ} (hlam_lt : lam < 2)
    {mc : MinimalCounterexample lam} (st : StageState lam mc ∅) : False := by
  have huniv_mem : (Finset.univ : Finset (Fin mc.m)) ∈ mc.piece.compsOf (Finset.univ \ ∅) := by
    have h0 : Finset.univ \ (∅ : Finset (Fin mc.m)) = Finset.univ := by simp
    rw [h0]
    have hcomp_eq : mc.piece.compOf Finset.univ ⟨0, by have := mc.m_ge_two; omega⟩ = Finset.univ := by
      ext w
      simp only [mc.piece.mem_compOf_iff, Finset.mem_univ, exists_true_left, iff_true]
      obtain ⟨p⟩ := mc.piece.isTree.connected ⟨0, by have := mc.m_ge_two; omega⟩ w
      have hlift : ∀ {a b : Fin mc.m} (q : mc.piece.tree.Walk a b),
          (mc.piece.tree.induce ((Finset.univ : Finset (Fin mc.m)) : Set (Fin mc.m))).Reachable
            ⟨a, Finset.mem_univ _⟩ ⟨b, Finset.mem_univ _⟩ := fun q => by
        induction q with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons a b c hab _ ih =>
          have hadj : (mc.piece.tree.induce ((Finset.univ : Finset (Fin mc.m)) : Set (Fin mc.m))).Adj
              ⟨a, Finset.mem_univ _⟩ ⟨b, Finset.mem_univ _⟩ := hab
          exact (SimpleGraph.Adj.reachable hadj).trans ih
      exact hlift p
    have hmem := mc.piece.compOf_mem_compsOf (S := Finset.univ)
      (Finset.mem_univ (⟨0, by have := mc.m_ge_two; omega⟩ : Fin mc.m))
    rwa [hcomp_eq] at hmem
  exact mc.piece.ne_univ_of_hasTwoExtNbrs (oldComp_hasTwoExtNbrs hlam_lt st ⟨Finset.univ, huniv_mem⟩) rfl

/-! ### Extended Trial Space for One Resampling Step (`powers.tex` lines 1732–1845) -/

/-- Ordinary single-label distribution at vertex `b` (`H.transP b` when `degH b > 0`, dummy point
mass off-support so `IsProb` holds unconditionally). -/
noncomputable def ordLabel {n : ℕ} (H : PrunedHost n) (b a : Fin n) : ℝ := by
  classical exact if 0 < H.degH b then H.transP b a else if a = ⟨0, H.n_pos⟩ then 1 else 0

private lemma ordLabel_isProb {n : ℕ} (H : PrunedHost n) (b : Fin n) : IsProb (ordLabel H b) := by
  classical
  unfold ordLabel
  by_cases hb : 0 < H.degH b
  · simp only [hb, ↓reduceIte]
    exact H.transP_isProb_of_degH_pos hb
  · simp only [hb, ↓reduceIte]
    refine ⟨fun a => by dsimp only; split_ifs <;> norm_num, by simp⟩

private lemma ordLabel_eq_transP {n : ℕ} (H : PrunedHost n) {b : Fin n} (hb : 0 < H.degH b) :
    ordLabel H b = H.transP b := by
  classical funext a; unfold ordLabel; simp [hb]

private lemma ordLabel_adj {n : ℕ} (H : PrunedHost n) {b a : Fin n}
    (hb : 0 < H.degH b) (hpos : 0 < ordLabel H b a) : H.hostG.graph.Adj b a := by
  rw [ordLabel_eq_transP H hb] at hpos
  exact H.subH_le (H.adj_of_transP_pos hpos)

/-- Supplying old component of a pending vertex `y ∈ D` under an injective child selection `selY`. -/
noncomputable def supplyComp {I : Type*} [Fintype I] [DecidableEq I]
    {P : ConnectedPiece I} {D : Finset I}
    (selY : ∀ U : P.compsOf (Finset.univ \ D), P.boundaryExt U.1) (y : D) :
    Option (P.compsOf (Finset.univ \ D)) := by
  classical
  exact if h : ∃ U : P.compsOf (Finset.univ \ D), (selY U).1 = y.1 then some h.choose else none

private lemma supplyComp_selY {I : Type*} [Fintype I] [DecidableEq I]
    {P : ConnectedPiece I} {D : Finset I}
    {selY : ∀ U : P.compsOf (Finset.univ \ D), P.boundaryExt U.1}
    (hselY_inj : ∀ U₁ U₂, (selY U₁).1 = (selY U₂).1 → U₁ = U₂)
    (U : P.compsOf (Finset.univ \ D)) :
    supplyComp selY ⟨(selY U).1, P.boundaryExt_subset_of_oldComp U.2 (selY U).2⟩ = some U := by
  classical
  unfold supplyComp
  have hex : ∃ U' : P.compsOf (Finset.univ \ D), (selY U').1 = (selY U).1 := ⟨U, rfl⟩
  simp only [hex, ↓reduceDIte, Option.some.injEq]
  exact hselY_inj hex.choose U hex.choose_spec

private lemma selY_eq_of_supplyComp_some {I : Type*} [Fintype I] [DecidableEq I]
    {P : ConnectedPiece I} {D : Finset I}
    {selY : ∀ U : P.compsOf (Finset.univ \ D), P.boundaryExt U.1}
    {y : D} {U : P.compsOf (Finset.univ \ D)}
    (h : supplyComp selY y = some U) : (selY U).1 = y.1 := by
  classical
  unfold supplyComp at h
  split_ifs at h with hex
  have heq : hex.choose = U := Option.some.inj h
  rw [← heq]
  exact hex.choose_spec

/-- Conditional subprobability trial atom `Q_U(a | f_U, b) = Pr(E, X_u = a | f_U, X_y = b)`
(`powers.tex`, line 1736). -/
noncomputable def Q_trial {lam : ℝ} {mc : MinimalCounterexample lam} {D : Finset (Fin mc.m)}
    (st : StageState lam mc D)
    (selY : ∀ U : mc.piece.compsOf (Finset.univ \ D), mc.piece.boundaryExt U.1)
    (j : ℕ) (U : mc.piece.compsOf (Finset.univ \ D))
    (fU : U.1 → Fin (st.seq.n j)) (b a : Fin (st.seq.n j)) : ℝ :=
  let hU := mc.piece.compsOf_isConnectedSub U.2
  let u := mc.piece.boundaryNbr hU (selY U)
  condAtom (st.probSeq.law j) (st.event j)
    (fun ω => ω.1.1 u.1)
    (fun ω => (fun z : U.1 => ω.1.2 ⟨z.1, mc.piece.notMem_of_mem_oldComp U.2 z.2⟩, ω.1.1 (selY U).1))
    (fU, b) a

/-- Individual trial success probability `Pr(E | f_U, X_y = b)` (`powers.tex`, line 1752). -/
noncomputable def p_succ {lam : ℝ} {mc : MinimalCounterexample lam} {D : Finset (Fin mc.m)}
    (st : StageState lam mc D)
    (selY : ∀ U : mc.piece.compsOf (Finset.univ \ D), mc.piece.boundaryExt U.1)
    (j : ℕ) (U : mc.piece.compsOf (Finset.univ \ D))
    (fU : U.1 → Fin (st.seq.n j)) (b : Fin (st.seq.n j)) : ℝ :=
  condProb (st.probSeq.law j) (st.event j)
    (fun ω => (fun z : U.1 => ω.1.2 ⟨z.1, mc.piece.notMem_of_mem_oldComp U.2 z.2⟩, ω.1.1 (selY U).1))
    (fU, b)

/-- Complete trial kernel at `selY U`: draw `(a, true)` with weight `Q_U(a | f_U, b)` and
`(a, false)` with weight `(1 - p_succ) * ordLabel b a` (`powers.tex`, lines 1735–1740). -/
noncomputable def trialKernel {lam : ℝ} {mc : MinimalCounterexample lam} {D : Finset (Fin mc.m)}
    (st : StageState lam mc D)
    (selY : ∀ U : mc.piece.compsOf (Finset.univ \ D), mc.piece.boundaryExt U.1)
    (j : ℕ) (U : mc.piece.compsOf (Finset.univ \ D))
    (fU : U.1 → Fin (st.seq.n j)) (b : Fin (st.seq.n j)) (af : Fin (st.seq.n j) × Bool) : ℝ :=
  if af.2 then Q_trial st selY j U fU b af.1
  else (1 - p_succ st selY j U fU b) * ordLabel (st.seq.H j) b af.1

private lemma trialKernel_isProb {lam : ℝ} {mc : MinimalCounterexample lam} {D : Finset (Fin mc.m)}
    (st : StageState lam mc D)
    (selY : ∀ U : mc.piece.compsOf (Finset.univ \ D), mc.piece.boundaryExt U.1)
    (j : ℕ) (U : mc.piece.compsOf (Finset.univ \ D))
    (fU : U.1 → Fin (st.seq.n j)) (b : Fin (st.seq.n j)) :
    IsProb (trialKernel st selY j U fU b) := by
  refine ⟨fun ⟨a, flag⟩ => ?_, ?_⟩
  · unfold trialKernel
    cases flag
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact mul_nonneg (sub_nonneg.mpr (condProb_le_one (st.probSeq.isProb j).1 _ _ _))
        ((ordLabel_isProb (st.seq.H j) b).1 a)
    · simp only [↓reduceIte]
      exact condProb_nonneg (st.probSeq.isProb j).1 _ _ _
  · unfold trialKernel
    rw [Fintype.sum_prod_type_right, Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, ← Finset.mul_sum, (ordLabel_isProb (st.seq.H j) b).2, mul_one]
    have hsum : ∑ a : Fin (st.seq.n j), Q_trial st selY j U fU b a = p_succ st selY j U fU b :=
      sum_condAtom_eq_condProb (st.probSeq.law j) (st.event j) _ _ _
    rw [hsum]
    ring

/-- **Key Trial Cancellation Inequality (`eq:trial`, `powers.tex` line 1745):**
`Pr(f_U, X_y = b) * Q_U(a | f_U, b) ≤ Pr(X_u = a, f_U) * P(a, b)`. -/
private lemma eq_trial_bound {lam : ℝ} (hlam_lt : lam < 2)
    {mc : MinimalCounterexample lam} {D : Finset (Fin mc.m)}
    (st : StageState lam mc D)
    (selY : ∀ U : mc.piece.compsOf (Finset.univ \ D), mc.piece.boundaryExt U.1)
    (j : ℕ) (U : mc.piece.compsOf (Finset.univ \ D))
    (fU : U.1 → Fin (st.seq.n j)) (b a : Fin (st.seq.n j)) :
    let hU := mc.piece.compsOf_isConnectedSub U.2
    let u := mc.piece.boundaryNbr hU (selY U)
    marginal (lowBaseLaw (st.seq.H j) mc.piece st.origin mc.flip D (st.K_comp j))
      (fun ω => (fun z : U.1 => ω.2 ⟨z.1, mc.piece.notMem_of_mem_oldComp U.2 z.2⟩, ω.1 (selY U).1))
      (fU, b) * Q_trial st selY j U fU b a ≤
    marginal (compJointLaw (st.seq.H j) mc.piece mc.flip U (st.K_comp j U))
      (fun p => (p.1 u, p.2)) (a, fU) * (st.seq.H j).transP a b := by
  dsimp only
  let hU := mc.piece.compsOf_isConnectedSub U.2
  let u := mc.piece.boundaryNbr hU (selY U)
  have hmarg_eq : marginal (lowBaseLaw (st.seq.H j) mc.piece st.origin mc.flip D (st.K_comp j))
        (fun ω => (fun z : U.1 => ω.2 ⟨z.1, mc.piece.notMem_of_mem_oldComp U.2 z.2⟩, ω.1 (selY U).1)) (fU, b) =
      marginal (st.probSeq.law j)
        (fun ω => (fun z : U.1 => ω.1.2 ⟨z.1, mc.piece.notMem_of_mem_oldComp U.2 z.2⟩, ω.1.1 (selY U).1)) (fU, b) :=
    (congrFun (st.marginal_law_comp_fst j
      (fun p => (fun z : U.1 => p.2 ⟨z.1, mc.piece.notMem_of_mem_oldComp U.2 z.2⟩, p.1 (selY U).1))) (fU, b)).symm
  rw [hmarg_eq]
  unfold Q_trial condAtom
  rw [marginal_mul_condProb (st.probSeq.isProb j).1]
  calc
    prob (st.probSeq.law j) (fun ω =>
          (st.event j ω ∧ ω.1.1 u.1 = a) ∧
          (fun z : U.1 => ω.1.2 ⟨z.1, mc.piece.notMem_of_mem_oldComp U.2 z.2⟩, ω.1.1 (selY U).1) = (fU, b))
        ≤ prob (st.probSeq.law j) (fun ω =>
            (ω.1.1 u.1, (fun z : U.1 => ω.1.2 ⟨z.1, mc.piece.notMem_of_mem_oldComp U.2 z.2⟩), ω.1.1 (selY U).1) =
              (a, fU, b)) := by
          refine prob_mono (st.probSeq.isProb j).1 fun ω h => ?_
          rcases h with ⟨⟨_, ha⟩, hfb⟩
          rcases Prod.mk.inj hfb with ⟨hf, hb⟩
          exact Prod.ext ha (Prod.ext hf hb)
    _ = marginal (st.probSeq.law j)
          (fun ω => (ω.1.1 u.1, (fun z : U.1 => ω.1.2 ⟨z.1, mc.piece.notMem_of_mem_oldComp U.2 z.2⟩), ω.1.1 (selY U).1))
          (a, fU, b) := (marginal_eq_prob _ _ _).symm
    _ = marginal (lowBaseLaw (st.seq.H j) mc.piece st.origin mc.flip D (st.K_comp j))
          (fun ω => (ω.1 u.1, (fun z : U.1 => ω.2 ⟨z.1, mc.piece.notMem_of_mem_oldComp U.2 z.2⟩), ω.1 (selY U).1))
          (a, fU, b) :=
          congrFun (st.marginal_law_comp_fst j
            (fun p => (p.1 u.1, (fun z : U.1 => p.2 ⟨z.1, mc.piece.notMem_of_mem_oldComp U.2 z.2⟩), p.1 (selY U).1))) (a, fU, b)
    _ = marginal (compJointLaw (st.seq.H j) mc.piece mc.flip U (st.K_comp j U))
          (fun p => (p.1 u, p.2)) (a, fU) * (st.seq.H j).transP a b :=
          marginal_lowBaseLaw_u_fU_y (st.seq.H j) mc.piece st.origin mc.flip
            (minimalCounterexample_r_eq_one hlam_lt mc) D (st.K_comp j) (st.hK_prob j) U (selY U) a fU b

private lemma trialKernel_adj {lam : ℝ} (hlam_lt : lam < 2)
    {mc : MinimalCounterexample lam} {D : Finset (Fin mc.m)}
    (st : StageState lam mc D)
    (selY : ∀ U : mc.piece.compsOf (Finset.univ \ D), mc.piece.boundaryExt U.1)
    (j : ℕ) (U : mc.piece.compsOf (Finset.univ \ D))
    (fU : U.1 → Fin (st.seq.n j)) {b a : Fin (st.seq.n j)} {flag : Bool}
    (hb : 0 < (st.seq.H j).degH b)
    (hpos : 0 < trialKernel st selY j U fU b (a, flag)) :
    (st.seq.H j).hostG.graph.Adj b a := by
  unfold trialKernel at hpos
  cases flag
  · simp only [Bool.false_eq_true, ↓reduceIte] at hpos
    have hord_pos : 0 < ordLabel (st.seq.H j) b a := by
      by_contra h0
      have h0' : ordLabel (st.seq.H j) b a = 0 := le_antisymm (not_lt.mp h0) ((ordLabel_isProb _ b).1 a)
      rw [h0', mul_zero] at hpos; exact lt_irrefl 0 hpos
    exact ordLabel_adj (st.seq.H j) hb hord_pos
  · simp only [↓reduceIte] at hpos
    have hmarg_pos : 0 < marginal (lowBaseLaw (st.seq.H j) mc.piece st.origin mc.flip D (st.K_comp j))
        (fun ω => (fun z : U.1 => ω.2 ⟨z.1, mc.piece.notMem_of_mem_oldComp U.2 z.2⟩, ω.1 (selY U).1)) (fU, b) := by
      have hm_eq : marginal (lowBaseLaw (st.seq.H j) mc.piece st.origin mc.flip D (st.K_comp j))
            (fun ω => (fun z : U.1 => ω.2 ⟨z.1, mc.piece.notMem_of_mem_oldComp U.2 z.2⟩, ω.1 (selY U).1)) (fU, b) =
          marginal (st.probSeq.law j)
            (fun ω => (fun z : U.1 => ω.1.2 ⟨z.1, mc.piece.notMem_of_mem_oldComp U.2 z.2⟩, ω.1.1 (selY U).1)) (fU, b) :=
        (congrFun (st.marginal_law_comp_fst j
          (fun p => (fun z : U.1 => p.2 ⟨z.1, mc.piece.notMem_of_mem_oldComp U.2 z.2⟩, p.1 (selY U).1))) (fU, b)).symm
      rw [hm_eq]
      by_contra h0
      have h0' : marginal (st.probSeq.law j)
          (fun ω => (fun z : U.1 => ω.1.2 ⟨z.1, mc.piece.notMem_of_mem_oldComp U.2 z.2⟩, ω.1.1 (selY U).1)) (fU, b) = 0 :=
        le_antisymm (not_lt.mp h0) (marginal_nonneg (st.probSeq.isProb j).1 _ _)
      unfold Q_trial condAtom condProb at hpos
      rw [h0', div_zero] at hpos
      exact lt_irrefl 0 hpos
    have hle := eq_trial_bound hlam_lt st selY j U fU b a
    have hprod_pos : 0 < marginal (compJointLaw (st.seq.H j) mc.piece mc.flip U (st.K_comp j U))
        (fun p => (p.1 (mc.piece.boundaryNbr (mc.piece.compsOf_isConnectedSub U.2) (selY U)), p.2)) (a, fU) *
        (st.seq.H j).transP a b := lt_of_lt_of_le (mul_pos hmarg_pos hpos) hle
    have hP_pos : 0 < (st.seq.H j).transP a b := by
      by_contra h0
      have h0' : (st.seq.H j).transP a b = 0 := le_antisymm (not_lt.mp h0) ((st.seq.H j).transP_nonneg _ _)
      rw [h0', mul_zero] at hprod_pos
      exact lt_irrefl 0 hprod_pos
    exact (st.seq.H j).hostG.graph.symm.symm _ _ ((st.seq.H j).subH_le ((st.seq.H j).adj_of_transP_pos hP_pos))

/-- Pending label kernel at `y ∈ D` given `L = (xD, fOld)`: `trialKernel` if `y` is supplied by
an old component `U`, otherwise an ordinary label marked `flag = true` with probability `1`. -/
noncomputable def pendKernel {lam : ℝ} {mc : MinimalCounterexample lam} {D : Finset (Fin mc.m)}
    (st : StageState lam mc D)
    (selY : ∀ U : mc.piece.compsOf (Finset.univ \ D), mc.piece.boundaryExt U.1)
    (j : ℕ) (y : D) (xD : D → Fin (st.seq.n j))
    (fOld : {u : Fin mc.m // u ∉ D} → Fin (st.seq.n j)) (af : Fin (st.seq.n j) × Bool) : ℝ :=
  match supplyComp selY y with
  | some U => trialKernel st selY j U (fun z => fOld ⟨z.1, mc.piece.notMem_of_mem_oldComp U.2 z.2⟩) (xD y) af
  | none => if af.2 then ordLabel (st.seq.H j) (xD y) af.1 else 0

private lemma pendKernel_isProb {lam : ℝ} {mc : MinimalCounterexample lam} {D : Finset (Fin mc.m)}
    (st : StageState lam mc D)
    (selY : ∀ U : mc.piece.compsOf (Finset.univ \ D), mc.piece.boundaryExt U.1)
    (j : ℕ) (y : D) (xD : D → Fin (st.seq.n j))
    (fOld : {u : Fin mc.m // u ∉ D} → Fin (st.seq.n j)) :
    IsProb (pendKernel st selY j y xD fOld) := by
  unfold pendKernel
  cases supplyComp selY y with
  | some U => exact trialKernel_isProb st selY j U _ (xD y)
  | none =>
    refine ⟨fun ⟨a, flag⟩ => by cases flag <;> simp [(ordLabel_isProb _ _).1 a], ?_⟩
    rw [Fintype.sum_prod_type_right, Fintype.sum_bool]
    simp [(ordLabel_isProb (st.seq.H j) (xD y)).2]

/-- Extended probability space for one resampling step: `st.probSeq` followed by independent
pending-label draws `D → Fin n × Bool` depending only on `L = (X_D, fOld)`. -/
noncomputable def extLaw {lam : ℝ} {mc : MinimalCounterexample lam} {D : Finset (Fin mc.m)}
    (st : StageState lam mc D)
    (selY : ∀ U : mc.piece.compsOf (Finset.univ \ D), mc.piece.boundaryExt U.1)
    (j : ℕ) :
    (st.probSeq.Ω j × (D → Fin (st.seq.n j) × Bool)) → ℝ :=
  fun p => st.probSeq.law j p.1 *
    ∏ y : D, pendKernel st selY j y (fun z => p.1.1.1 z.1) p.1.1.2 (p.2 y)

private lemma extLaw_isProb {lam : ℝ} {mc : MinimalCounterexample lam} {D : Finset (Fin mc.m)}
    (st : StageState lam mc D)
    (selY : ∀ U : mc.piece.compsOf (Finset.univ \ D), mc.piece.boundaryExt U.1)
    (j : ℕ) :
    IsProb (extLaw st selY j) := by
  refine ⟨fun p => mul_nonneg ((st.probSeq.isProb j).1 p.1)
    (Finset.prod_nonneg fun y _ => (pendKernel_isProb st selY j y _ _).1 _), ?_⟩
  unfold extLaw
  rw [Fintype.sum_prod_type]
  have hinner : ∀ ω : st.probSeq.Ω j,
      (∑ draw : D → Fin (st.seq.n j) × Bool,
        st.probSeq.law j ω * ∏ y : D, pendKernel st selY j y (fun z => ω.1.1 z.1) ω.1.2 (draw y)) =
      st.probSeq.law j ω := fun ω => by
    rw [← Finset.mul_sum, ← Fintype.prod_sum (fun (y : D) (af : Fin (st.seq.n j) × Bool) =>
      pendKernel st selY j y (fun z => ω.1.1 z.1) ω.1.2 af),
      Finset.prod_eq_one fun y _ => (pendKernel_isProb st selY j y _ _).2, mul_one]
  simp_rw [hinner]
  exact (st.probSeq.isProb j).2

/-- Extended `ProbSeq` for one resampling step. -/
noncomputable abbrev extProbSeq {lam : ℝ} {mc : MinimalCounterexample lam} {D : Finset (Fin mc.m)}
    (st : StageState lam mc D)
    (selY : ∀ U : mc.piece.compsOf (Finset.univ \ D), mc.piece.boundaryExt U.1) : ProbSeq where
  Ω := fun j => st.probSeq.Ω j × (D → Fin (st.seq.n j) × Bool)
  law := extLaw st selY
  isProb := extLaw_isProb st selY

/-- Complete label record `W : Fin mc.m → Fin n` on the extended space. -/
noncomputable def W_ext {lam : ℝ} {mc : MinimalCounterexample lam} {D : Finset (Fin mc.m)}
    {st : StageState lam mc D} {j : ℕ}
    (p : st.probSeq.Ω j × (D → Fin (st.seq.n j) × Bool)) : Fin mc.m → Fin (st.seq.n j) := by
  classical exact fun z => if hz : z ∈ D then (p.2 ⟨z, hz⟩).1 else p.1.1.2 ⟨z, hz⟩

/-- Positive-support event `A` of all successes and all walk + label images distinct
(`powers.tex`, line 1759). -/
def A_ext {lam : ℝ} {mc : MinimalCounterexample lam} {D : Finset (Fin mc.m)}
    (st : StageState lam mc D)
    (selY : ∀ U : mc.piece.compsOf (Finset.univ \ D), mc.piece.boundaryExt U.1)
    (j : ℕ) (p : (extProbSeq st selY).Ω j) : Prop :=
  st.event j p.1 ∧ 0 < extLaw st selY j p ∧ (∀ y : D, (p.2 y).2 = true) ∧
    AllDistinctFull p.1.1.1 (W_ext p)

/-- Helper: under `extLaw`, the probability that a successful pending draw at `y ∈ D` hits any
target determined by `ω` and all other pending draws `y' ≠ y` tends to `0` (`powers.tex` lines
1754–1758). -/
private lemma prob_extLaw_draw_hit_le {lam : ℝ} {mc : MinimalCounterexample lam}
    {D : Finset (Fin mc.m)} (st : StageState lam mc D)
    (selY : ∀ U : mc.piece.compsOf (Finset.univ \ D), mc.piece.boundaryExt U.1)
    (j : ℕ) (y : D)
    (target : st.probSeq.Ω j → ({y' : D // y' ≠ y} → Fin (st.seq.n j) × Bool) → Fin (st.seq.n j)) :
    prob (extLaw st selY j) (fun p =>
      st.event j p.1 ∧ (p.2 y).2 = true ∧ (p.2 y).1 = target p.1 (fun y' => p.2 y'.1)) ≤
    match supplyComp selY y with
    | some U =>
        let u := mc.piece.boundaryNbr (mc.piece.compsOf_isConnectedSub U.2) (selY U)
        bestPredSuccess (st.probSeq.law j) (st.event j) (fun ω => ω.1.1 u.1) (st.L_map j)
    | none => 1 / (st.seq.c_lo_lb * (st.seq.H j).d) := by
  classical
  let eD : (D → Fin (st.seq.n j) × Bool) ≃
      (Fin (st.seq.n j) × Bool) × ({y' : D // y' ≠ y} → Fin (st.seq.n j) × Bool) := {
    toFun := fun draw => (draw y, fun y' => draw y'.1)
    invFun := fun q y' => if hy : y' = y then q.1 else q.2 ⟨y', hy⟩
    left_inv := fun draw => by funext y'; by_cases hy : y' = y <;> simp [hy]
    right_inv := fun ⟨af, rest⟩ => Prod.ext (by simp) (funext fun ⟨y', hy'⟩ => by simp [hy'])
  }
  -- First express LHS as `∑ ω, if E ω then st.law ω * ∑ rest, (∏_{y' ≠ y} pendKernel y') * pendKernel y (target ω rest, true) else 0`!
  have hlhs : prob (extLaw st selY j) (fun p =>
        st.event j p.1 ∧ (p.2 y).2 = true ∧ (p.2 y).1 = target p.1 (fun y' => p.2 y'.1)) =
      ∑ ω : st.probSeq.Ω j,
        if st.event j ω then
          st.probSeq.law j ω *
            ∑ rest : {y' : D // y' ≠ y} → Fin (st.seq.n j) × Bool,
              (∏ y' : {y' : D // y' ≠ y},
                pendKernel st selY j y'.1 (fun z => ω.1.1 z.1) ω.1.2 (rest y')) *
              pendKernel st selY j y (fun z => ω.1.1 z.1) ω.1.2 (target ω rest, true)
        else 0 := by
    unfold prob extLaw
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hE : st.event j ω
    · simp only [hE, true_and, ↓reduceIte]
      rw [← Fintype.sum_equiv eD.symm _ _ (fun _ => rfl), Fintype.sum_prod_type_right, Finset.mul_sum]
      refine Finset.sum_congr rfl fun rest _ => ?_
      have h1 : ∀ af : Fin (st.seq.n j) × Bool, (eD.symm (af, rest)) y = af := fun _ => by simp [eD]
      have h2 : ∀ af : Fin (st.seq.n j) × Bool,
          (fun y' : {y' : D // y' ≠ y} => (eD.symm (af, rest)) y'.1) = rest := fun _ => by
        funext ⟨y', hy'⟩; simp [eD, hy']
      trans (∑ af : Fin (st.seq.n j) × Bool, if af = (target ω rest, true) then
          st.probSeq.law j ω *
            ((∏ y' : {y' : D // y' ≠ y},
                pendKernel st selY j y'.1 (fun z => ω.1.1 z.1) ω.1.2 (rest y')) *
              pendKernel st selY j y (fun z => ω.1.1 z.1) ω.1.2 af)
        else 0)
      · refine Finset.sum_congr rfl fun af _ => ?_
        have hcond : (af.2 = true ∧ af.1 = target ω rest) ↔ af = (target ω rest, true) := by
          rcases af with ⟨a, fl⟩; constructor
          · rintro ⟨rfl, rfl⟩; rfl
          · intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
        by_cases hEq : af = (target ω rest, true)
        · subst hEq
          simp only [h1, h2, and_self, ↓reduceIte]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ y), h1]
          have hprod : ∏ y' ∈ (Finset.univ : Finset D).erase y,
                pendKernel st selY j y' (fun z => ω.1.1 z.1) ω.1.2 ((eD.symm ((target ω rest, true), rest)) y') =
              ∏ y' : {y' : D // y' ≠ y},
                pendKernel st selY j y'.1 (fun z => ω.1.1 z.1) ω.1.2 (rest y') := by
            refine Finset.prod_bij
              (fun y' hy' => (⟨y', (Finset.mem_erase.mp hy').1⟩ : {y' : D // y' ≠ y}))
              (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun y' _ => ⟨y'.1, Finset.mem_erase.mpr ⟨y'.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
              (fun y' hy' => by have hne := (Finset.mem_erase.mp hy').1; simp [eD, hne])
          rw [hprod]; ring
        · have hnc : ¬(af.2 = true ∧ af.1 = target ω rest) := mt hcond.mp hEq
          simp [h1 af, h2 af, hEq, hnc]
      · simp
    · simp only [hE, false_and, ↓reduceIte, Finset.sum_const_zero]
  rw [hlhs]
  have hsum_rest : ∀ ω : st.probSeq.Ω j,
      (∑ rest : {y' : D // y' ≠ y} → Fin (st.seq.n j) × Bool,
        ∏ y' : {y' : D // y' ≠ y},
          pendKernel st selY j y'.1 (fun z => ω.1.1 z.1) ω.1.2 (rest y')) = 1 := fun ω => by
    rw [← Fintype.prod_sum (fun (y' : {y' : D // y' ≠ y}) (af : Fin (st.seq.n j) × Bool) =>
      pendKernel st selY j y'.1 (fun z => ω.1.1 z.1) ω.1.2 af)]
    exact Finset.prod_eq_one fun y' _ => (pendKernel_isProb st selY j y'.1 _ _).2
  cases hsup : supplyComp selY y with
  | some U =>
    dsimp only
    let hU := mc.piece.compsOf_isConnectedSub U.2
    let u := mc.piece.boundaryNbr hU (selY U)
    have hsel_eq : (selY U).1 = y.1 := selY_eq_of_supplyComp_some hsup
    let W_loc : st.probSeq.Ω j → (U.1 → Fin (st.seq.n j)) × Fin (st.seq.n j) :=
      fun ω => (fun z : U.1 => ω.1.2 ⟨z.1, mc.piece.notMem_of_mem_oldComp U.2 z.2⟩, ω.1.1 (selY U).1)
    have hle_loc : (∑ ω : st.probSeq.Ω j,
          if st.event j ω then
            st.probSeq.law j ω *
              ∑ rest : {y' : D // y' ≠ y} → Fin (st.seq.n j) × Bool,
                (∏ y' : {y' : D // y' ≠ y},
                  pendKernel st selY j y'.1 (fun z => ω.1.1 z.1) ω.1.2 (rest y')) *
                pendKernel st selY j y (fun z => ω.1.1 z.1) ω.1.2 (target ω rest, true)
          else 0) ≤
        bestPredSuccess (st.probSeq.law j) (st.event j) (fun ω => ω.1.1 u.1) W_loc := by
      have hterm : ∀ ω : st.probSeq.Ω j,
          (if st.event j ω then
            st.probSeq.law j ω *
              ∑ rest : {y' : D // y' ≠ y} → Fin (st.seq.n j) × Bool,
                (∏ y' : {y' : D // y' ≠ y},
                  pendKernel st selY j y'.1 (fun z => ω.1.1 z.1) ω.1.2 (rest y')) *
                pendKernel st selY j y (fun z => ω.1.1 z.1) ω.1.2 (target ω rest, true)
          else 0) ≤
          st.probSeq.law j ω * maxCondAtom (st.probSeq.law j) (st.event j)
            (fun ω' => ω'.1.1 u.1) W_loc (W_loc ω) := by
        intro ω
        by_cases hE : st.event j ω
        · simp only [hE, ↓reduceIte]
          refine mul_le_mul_of_nonneg_left ?_ ((st.probSeq.isProb j).1 ω)
          calc
            ∑ rest : {y' : D // y' ≠ y} → Fin (st.seq.n j) × Bool,
                  (∏ y' : {y' : D // y' ≠ y},
                    pendKernel st selY j y'.1 (fun z => ω.1.1 z.1) ω.1.2 (rest y')) *
                  pendKernel st selY j y (fun z => ω.1.1 z.1) ω.1.2 (target ω rest, true)
                ≤ ∑ rest : {y' : D // y' ≠ y} → Fin (st.seq.n j) × Bool,
                    (∏ y' : {y' : D // y' ≠ y},
                      pendKernel st selY j y'.1 (fun z => ω.1.1 z.1) ω.1.2 (rest y')) *
                    maxCondAtom (st.probSeq.law j) (st.event j) (fun ω' => ω'.1.1 u.1) W_loc (W_loc ω) := by
                  refine Finset.sum_le_sum fun rest _ => mul_le_mul_of_nonneg_left ?_
                    (Finset.prod_nonneg fun y' _ => (pendKernel_isProb st selY j y'.1 _ _).1 _)
                  unfold pendKernel
                  rw [hsup]
                  unfold trialKernel
                  simp only [↓reduceIte, ← hsel_eq]
                  exact condAtom_le_maxCondAtom (st.probSeq.law j) (st.event j)
                    (fun ω' => ω'.1.1 u.1) W_loc (W_loc ω) (target ω rest)
            _ = (∑ rest : {y' : D // y' ≠ y} → Fin (st.seq.n j) × Bool,
                  ∏ y' : {y' : D // y' ≠ y},
                    pendKernel st selY j y'.1 (fun z => ω.1.1 z.1) ω.1.2 (rest y')) *
                maxCondAtom (st.probSeq.law j) (st.event j) (fun ω' => ω'.1.1 u.1) W_loc (W_loc ω) :=
                  (Finset.sum_mul _ _ _).symm
            _ = maxCondAtom (st.probSeq.law j) (st.event j) (fun ω' => ω'.1.1 u.1) W_loc (W_loc ω) := by
                  rw [hsum_rest ω, one_mul]
        · simp only [hE, ↓reduceIte]
          exact mul_nonneg ((st.probSeq.isProb j).1 ω)
            (maxCondAtom_nonneg (st.probSeq.isProb j).1 _ _ _ _)
      calc
        _ ≤ expect (st.probSeq.law j) (fun ω => maxCondAtom (st.probSeq.law j) (st.event j)
              (fun ω' => ω'.1.1 u.1) W_loc (W_loc ω)) := Finset.sum_le_sum fun ω _ => hterm ω
        _ = bestPredSuccess (st.probSeq.law j) (st.event j) (fun ω' => ω'.1.1 u.1) W_loc :=
              expect_comp_eq_expect_marginal _ _ _
    refine le_trans hle_loc (bestPredSuccess_le_of_factor (st.probSeq.isProb j).1 (st.event j)
      (fun ω => ω.1.1 u.1) (st.L_map j) W_loc
      (fun l => (fun z : U.1 => l.2 ⟨z.1, mc.piece.notMem_of_mem_oldComp U.2 z.2⟩,
        l.1 ⟨(selY U).1, mc.piece.boundaryExt_subset_of_oldComp U.2 (selY U).2⟩))
      (fun _ _ => rfl))
  | none =>
    dsimp only
    calc
      ∑ ω : st.probSeq.Ω j,
            (if st.event j ω then
              st.probSeq.law j ω *
                ∑ rest : {y' : D // y' ≠ y} → Fin (st.seq.n j) × Bool,
                  (∏ y' : {y' : D // y' ≠ y},
                    pendKernel st selY j y'.1 (fun z => ω.1.1 z.1) ω.1.2 (rest y')) *
                  pendKernel st selY j y (fun z => ω.1.1 z.1) ω.1.2 (target ω rest, true)
            else 0)
          ≤ ∑ ω : st.probSeq.Ω j, st.probSeq.law j ω * (1 / (st.seq.c_lo_lb * (st.seq.H j).d)) := by
            refine Finset.sum_le_sum fun ω _ => ?_
            by_cases hE : st.event j ω
            · simp only [hE, ↓reduceIte]
              by_cases h0 : st.probSeq.law j ω = 0
              · dsimp only [StageState.probSeq, stageProbSeq] at h0 ⊢; rw [h0]; simp
              · have hpos : 0 < st.probSeq.law j ω := lt_of_le_of_ne ((st.probSeq.isProb j).1 ω) (Ne.symm h0)
                have hdeg := ((st.support_properties hE hpos).1.1 y.1).1
                refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hpos)
                calc
                  ∑ rest : {y' : D // y' ≠ y} → Fin (st.seq.n j) × Bool,
                        (∏ y' : {y' : D // y' ≠ y},
                          pendKernel st selY j y'.1 (fun z => ω.1.1 z.1) ω.1.2 (rest y')) *
                        pendKernel st selY j y (fun z => ω.1.1 z.1) ω.1.2 (target ω rest, true)
                      ≤ ∑ rest : {y' : D // y' ≠ y} → Fin (st.seq.n j) × Bool,
                          (∏ y' : {y' : D // y' ≠ y},
                            pendKernel st selY j y'.1 (fun z => ω.1.1 z.1) ω.1.2 (rest y')) *
                          (1 / (st.seq.c_lo_lb * (st.seq.H j).d)) := by
                        refine Finset.sum_le_sum fun rest _ => mul_le_mul_of_nonneg_left ?_
                          (Finset.prod_nonneg fun y' _ => (pendKernel_isProb st selY j y'.1 _ _).1 _)
                        unfold pendKernel
                        rw [hsup]
                        simp only [↓reduceIte, ordLabel_eq_transP (st.seq.H j) hdeg]
                        exact le_trans ((st.seq.H j).transP_le_inv_deg _ _)
                          (one_div_le_one_div_of_le (mul_pos st.seq.c_lo_lb_pos (st.seq.H j).d_pos)
                            (mul_le_mul_of_nonneg_right (st.seq.c_lo_ge j) (le_of_lt (st.seq.H j).d_pos)))
                  _ = 1 / (st.seq.c_lo_lb * (st.seq.H j).d) := by
                        rw [← Finset.sum_mul, hsum_rest ω, one_mul]
            · simp only [hE, ↓reduceIte]
              have := (st.probSeq.isProb j).1 ω; have := st.seq.c_lo_lb_pos; have := (st.seq.H j).d_pos
              positivity
      _ = 1 / (st.seq.c_lo_lb * (st.seq.H j).d) := by
            rw [← Finset.sum_mul, (st.probSeq.isProb j).2, one_mul]

/-- **Helper 1 (`powers.tex`, lines 1751–1760):**
There exists a threshold `j₀` after which `A_ext` (all trials succeed and all walk + label images
are distinct) is a `PositiveEvent` on `(extProbSeq st selY).subseq (· + j₀)`. -/
private theorem extProbSeq_A_pos_eventually {lam : ℝ} {mc : MinimalCounterexample lam}
    {D : Finset (Fin mc.m)} (st : StageState lam mc D)
    (selY : ∀ U : mc.piece.compsOf (Finset.univ \ D), mc.piece.boundaryExt U.1) :
    ∃ (c₀ : ℝ) (j₀ : ℕ), 0 < c₀ ∧ ∀ j ≥ j₀, c₀ ≤ prob (extLaw st selY j) (A_ext st selY j) := by
  classical
  rcases st.event_pos with ⟨ε, hε, hE_ge⟩
  let s : ℕ := (mc.piece.compsOf (Finset.univ \ D)).card
  let η : ℝ := ε / (2 * ((s : ℝ) + 1))
  have hη_pos : 0 < η := by positivity
  have hη_le1 : η ≤ 1 := by
    have hε_le1 : ε ≤ 1 := le_trans (hE_ge 0) (prob_le_one (st.probSeq.isProb 0).isSubProb _)
    have hs1 : (1 : ℝ) ≤ (s : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) s]
    dsimp only [η]
    rw [div_le_iff₀ (by positivity)]
    linarith
  let c_succ : ℝ := (ε / 2) * η ^ D.card
  have hc_succ_pos : 0 < c_succ := by positivity
  -- Step 1: For EVERY `j`, `c_succ ≤ prob (extLaw j) (E ∧ ∀ y, flag y = true)`!
  have hsucc_ge : ∀ j, c_succ ≤ prob (extLaw st selY j) (fun p => st.event j p.1 ∧ ∀ y : D, (p.2 y).2 = true) := by
    intro j
    let E_good : st.probSeq.Ω j → Prop := fun ω =>
      st.event j ω ∧ ∀ U : mc.piece.compsOf (Finset.univ \ D),
        η ≤ p_succ st selY j U (fun z => ω.1.2 ⟨z.1, mc.piece.notMem_of_mem_oldComp U.2 z.2⟩) (ω.1.1 (selY U).1)
    have hEgood_ge : ε / 2 ≤ prob (st.probSeq.law j) E_good := by
      have hbad_le : prob (st.probSeq.law j) (fun ω => st.event j ω ∧
            ∃ U : mc.piece.compsOf (Finset.univ \ D),
              p_succ st selY j U (fun z => ω.1.2 ⟨z.1, mc.piece.notMem_of_mem_oldComp U.2 z.2⟩)
                (ω.1.1 (selY U).1) < η) ≤ (s : ℝ) * η := by
        calc
          prob (st.probSeq.law j) (fun ω => st.event j ω ∧
                ∃ U : mc.piece.compsOf (Finset.univ \ D),
                  p_succ st selY j U (fun z => ω.1.2 ⟨z.1, mc.piece.notMem_of_mem_oldComp U.2 z.2⟩)
                    (ω.1.1 (selY U).1) < η)
              ≤ ∑ U : mc.piece.compsOf (Finset.univ \ D),
                  prob (st.probSeq.law j) (fun ω => st.event j ω ∧
                    p_succ st selY j U (fun z => ω.1.2 ⟨z.1, mc.piece.notMem_of_mem_oldComp U.2 z.2⟩)
                      (ω.1.1 (selY U).1) < η) :=
                le_trans (prob_mono (st.probSeq.isProb j).1 fun ω h => by
                    rcases h with ⟨hE, U, hU⟩; exact ⟨U, Finset.mem_univ _, hE, hU⟩)
                  (prob_exists_finset_le (st.probSeq.isProb j).1 Finset.univ _)
          _ ≤ ∑ _U : mc.piece.compsOf (Finset.univ \ D), η := by
                refine Finset.sum_le_sum fun U _ => ?_
                have hloss := prune_low_cond_mass_loss (st.probSeq.isProb j).1 (st.event j)
                  (fun ω => (fun z : U.1 => ω.1.2 ⟨z.1, mc.piece.notMem_of_mem_oldComp U.2 z.2⟩, ω.1.1 (selY U).1))
                  (le_of_lt hη_pos)
                rw [(st.probSeq.isProb j).2, mul_one] at hloss
                exact hloss
          _ = (s : ℝ) * η := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      have hsη : (s : ℝ) * η ≤ ε / 2 := by
        dsimp only [η]
        have hs_pos : (0 : ℝ) < (s : ℝ) + 1 := by positivity
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        have : (s : ℝ) ≤ (s : ℝ) + 1 := by linarith
        nlinarith
      have hcov : prob (st.probSeq.law j) (st.event j) ≤ prob (st.probSeq.law j) E_good +
          prob (st.probSeq.law j) (fun ω => st.event j ω ∧
            ∃ U : mc.piece.compsOf (Finset.univ \ D),
              p_succ st selY j U (fun z => ω.1.2 ⟨z.1, mc.piece.notMem_of_mem_oldComp U.2 z.2⟩)
                (ω.1.1 (selY U).1) < η) := by
        have h1 := prob_mono (st.probSeq.isProb j).1 (E := st.event j)
          (F := fun ω => E_good ω ∨ (st.event j ω ∧
            ∃ U : mc.piece.compsOf (Finset.univ \ D),
              p_succ st selY j U (fun z => ω.1.2 ⟨z.1, mc.piece.notMem_of_mem_oldComp U.2 z.2⟩)
                (ω.1.1 (selY U).1) < η))
          (fun ω hE => by
            by_cases hall : ∀ U : mc.piece.compsOf (Finset.univ \ D),
                η ≤ p_succ st selY j U (fun z => ω.1.2 ⟨z.1, mc.piece.notMem_of_mem_oldComp U.2 z.2⟩)
                  (ω.1.1 (selY U).1)
            · exact Or.inl ⟨hE, hall⟩
            · push Not at hall; exact Or.inr ⟨hE, hall⟩)
        exact le_trans h1 (prob_or_le (st.probSeq.isProb j).1 _ _)
      linarith [hE_ge j]
    -- Given `ω ∈ E_good`, the independent success product is `≥ η ^ D.card`!
    have hdraw_ge : ∀ ω : st.probSeq.Ω j, E_good ω →
        η ^ D.card ≤ ∑ draw : D → Fin (st.seq.n j) × Bool,
          if ∀ y : D, (draw y).2 = true then
            ∏ y : D, pendKernel st selY j y (fun z => ω.1.1 z.1) ω.1.2 (draw y)
          else 0 := by
      intro ω hω
      let eTrue : (D → Fin (st.seq.n j)) ↪ (D → Fin (st.seq.n j) × Bool) :=
        ⟨fun a y => (a y, true), fun a₁ a₂ h => funext fun y => congrArg Prod.fst (congrFun h y)⟩
      have hsum_eq : (∑ draw : D → Fin (st.seq.n j) × Bool,
            if ∀ y : D, (draw y).2 = true then
              ∏ y : D, pendKernel st selY j y (fun z => ω.1.1 z.1) ω.1.2 (draw y)
            else 0) =
          ∏ y : D, ∑ a : Fin (st.seq.n j),
            pendKernel st selY j y (fun z => ω.1.1 z.1) ω.1.2 (a, true) := by
        rw [Fintype.prod_sum]
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun draw hdraw => fun y => (draw y).1)
          (fun _ _ => Finset.mem_univ _)
          (fun draw₁ h1 draw₂ h2 h => by
            funext y
            have ht1 := (Finset.mem_filter.mp h1).2 y
            have ht2 := (Finset.mem_filter.mp h2).2 y
            exact Prod.ext (congrFun h y) (ht1.trans ht2.symm))
          (fun a _ => ⟨fun y => (a y, true), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩, rfl⟩)
          (fun draw hdraw => Finset.prod_congr rfl fun y _ => by
            have ht := (Finset.mem_filter.mp hdraw).2 y
            exact congrArg (pendKernel st selY j y _ _) (Prod.ext rfl ht))
      rw [hsum_eq]
      have hper : ∀ y : D, η ≤ ∑ a : Fin (st.seq.n j),
          pendKernel st selY j y (fun z => ω.1.1 z.1) ω.1.2 (a, true) := by
        intro y
        unfold pendKernel
        cases hsup : supplyComp selY y with
        | some U =>
          have hsel := selY_eq_of_supplyComp_some hsup
          have hsum : (∑ a : Fin (st.seq.n j),
              trialKernel st selY j U (fun z => ω.1.2 ⟨z.1, mc.piece.notMem_of_mem_oldComp U.2 z.2⟩)
                (ω.1.1 y.1) (a, true)) =
              p_succ st selY j U (fun z => ω.1.2 ⟨z.1, mc.piece.notMem_of_mem_oldComp U.2 z.2⟩) (ω.1.1 (selY U).1) := by
            rw [hsel]
            exact sum_condAtom_eq_condProb (st.probSeq.law j) (st.event j) _ _ _
          rw [hsum]
          exact hω.2 U
        | none =>
          simp only [↓reduceIte, (ordLabel_isProb (st.seq.H j) (ω.1.1 y.1)).2]
          exact hη_le1
      have hpow : ∀ S : Finset D,
          η ^ S.card ≤ ∏ y ∈ S, ∑ a : Fin (st.seq.n j),
            pendKernel st selY j y (fun z => ω.1.1 z.1) ω.1.2 (a, true) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a S ha ih =>
          have hcard : (insert a S).card = S.card + 1 := by simp [ha]
          rw [Finset.prod_insert ha, hcard, pow_succ']
          exact mul_le_mul (hper a) ih (by positivity)
            (Finset.sum_nonneg fun _ _ => (pendKernel_isProb st selY j a _ _).1 _)
      simpa only [Finset.card_univ, Fintype.card_coe] using hpow Finset.univ
    calc
      c_succ = (ε / 2) * η ^ D.card := rfl
      _ ≤ prob (st.probSeq.law j) E_good * η ^ D.card := mul_le_mul_of_nonneg_right hEgood_ge (by positivity)
      _ = ∑ ω : st.probSeq.Ω j, if E_good ω then st.probSeq.law j ω * η ^ D.card else 0 := by
            unfold prob; rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun ω _ => by by_cases h : E_good ω <;> simp [h]
      _ ≤ ∑ ω : st.probSeq.Ω j, if st.event j ω then
            st.probSeq.law j ω *
              ∑ draw : D → Fin (st.seq.n j) × Bool,
                if ∀ y : D, (draw y).2 = true then
                  ∏ y : D, pendKernel st selY j y (fun z => ω.1.1 z.1) ω.1.2 (draw y)
                else 0
          else 0 := by
            refine Finset.sum_le_sum fun ω _ => ?_
            by_cases hg : E_good ω
            · simp only [hg, hg.1, ↓reduceIte]
              exact mul_le_mul_of_nonneg_left (hdraw_ge ω hg) ((st.probSeq.isProb j).1 ω)
            · simp only [hg, ↓reduceIte]
              split_ifs
              · exact mul_nonneg ((st.probSeq.isProb j).1 ω)
                  (Finset.sum_nonneg fun draw _ => by
                    split_ifs
                    · exact Finset.prod_nonneg fun y _ => (pendKernel_isProb st selY j y _ _).1 _
                    · exact le_rfl)
              · exact le_rfl
      _ = prob (extLaw st selY j) (fun p => st.event j p.1 ∧ ∀ y : D, (p.2 y).2 = true) := by
            unfold prob extLaw
            conv_rhs => rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun ω _ => ?_
            by_cases hE : st.event j ω
            · simp only [hE, true_and, ↓reduceIte, Finset.mul_sum]
              refine Finset.sum_congr rfl fun draw _ => by
                by_cases hf : ∀ y : D, (draw y).2 = true <;> simp [hf]
            · simp only [hE, false_and, ↓reduceIte, Finset.sum_const_zero]
  -- Step 2: Show collision mass on `E ∧ 0 < extLaw ∧ (∀ y, flag y = true)` tends to `0`!
  let errTerm : ℕ → ℝ := fun j =>
    ∑ y : D, match supplyComp selY y with
      | some U =>
          let u := mc.piece.boundaryNbr (mc.piece.compsOf_isConnectedSub U.2) (selY U)
          bestPredSuccess (st.probSeq.law j) (st.event j) (fun ω => ω.1.1 u.1) (st.L_map j)
      | none => 1 / (st.seq.c_lo_lb * (st.seq.H j).d)
  have herr_tend : Tendsto errTerm atTop (nhds 0) := by
    have hper_tend : ∀ y : D, Tendsto (fun j =>
        match supplyComp selY y with
        | some U =>
            let u := mc.piece.boundaryNbr (mc.piece.compsOf_isConnectedSub U.2) (selY U)
            bestPredSuccess (st.probSeq.law j) (st.event j) (fun ω => ω.1.1 u.1) (st.L_map j)
        | none => 1 / (st.seq.c_lo_lb * (st.seq.H j).d)) atTop (nhds 0) := by
      intro y
      cases supplyComp selY y with
      | some U =>
        exact st.old_diffuse _ (mc.piece.notMem_of_mem_oldComp U.2
          (mc.piece.boundaryNbr (mc.piece.compsOf_isConnectedSub U.2) (selY U)).2)
      | none =>
        have hmul : Tendsto (fun j => st.seq.c_lo_lb * (st.seq.H j).d) atTop atTop :=
          Filter.Tendsto.const_mul_atTop st.seq.c_lo_lb_pos st.seq.d_tendsto
        have heq : (fun j => 1 / (st.seq.c_lo_lb * (st.seq.H j).d)) =
            (fun r : ℝ => r⁻¹) ∘ (fun j => st.seq.c_lo_lb * (st.seq.H j).d) := by
          funext j; simp [one_div]
        rw [heq]
        exact tendsto_inv_atTop_zero.comp hmul
    simpa [errTerm] using tendsto_finsetSum Finset.univ fun y _ => hper_tend y
  have hcoll_le : ∀ j, prob (extLaw st selY j) (fun p =>
        st.event j p.1 ∧ 0 < extLaw st selY j p ∧ (∀ y : D, (p.2 y).2 = true) ∧
          ¬AllDistinctFull p.1.1.1 (W_ext p)) ≤
      (2 * (mc.m : ℝ)) * errTerm j := by
    intro j
    -- Any failure of `AllDistinctFull X W` on positive support of `E` gives some `y ∈ D` whose draw
    -- collides with `X z` (`z : Fin mc.m`), `fOld u` (`u ∉ D`), or `draw y'` (`y' ∈ D, y' ≠ y`).
    have hcov : ∀ p : (extProbSeq st selY).Ω j,
        (st.event j p.1 ∧ 0 < extLaw st selY j p ∧ (∀ y : D, (p.2 y).2 = true) ∧
          ¬AllDistinctFull p.1.1.1 (W_ext p)) →
        (∃ q : D × Fin mc.m, st.event j p.1 ∧ (p.2 q.1).2 = true ∧ (p.2 q.1).1 = p.1.1.1 q.2) ∨
        (∃ q : D × {u : Fin mc.m // u ∉ D}, st.event j p.1 ∧ (p.2 q.1).2 = true ∧ (p.2 q.1).1 = p.1.1.2 q.2) ∨
        (∃ q : D × D, q.1 ≠ q.2 ∧ st.event j p.1 ∧ (p.2 q.1).2 = true ∧ (p.2 q.1).1 = (p.2 q.2).1) := by
      intro p ⟨hE, hpos, hflags, hnd⟩
      have hst_pos : 0 < st.probSeq.law j p.1 := by
        by_contra h0
        have h0' : st.probSeq.law j p.1 = 0 := le_antisymm (not_lt.mp h0) ((st.probSeq.isProb j).1 p.1)
        unfold extLaw at hpos; rw [h0', zero_mul] at hpos; exact lt_irrefl 0 hpos
      have ⟨_, _, hdist_old⟩ := st.support_properties hE hst_pos
      unfold AllDistinctFull at hnd
      by_cases hwinj : Function.Injective (W_ext p)
      · have hxw : ¬∀ z₁ z₂ : Fin mc.m, p.1.1.1 z₁ ≠ W_ext p z₂ :=
          fun h => hnd ⟨hdist_old.1, hwinj, h⟩
        push Not at hxw
        rcases hxw with ⟨z₁, z₂, heq⟩
        by_cases hz₂ : z₂ ∈ D
        · left
          refine ⟨(⟨z₂, hz₂⟩, z₁), hE, hflags _, ?_⟩
          have hw : W_ext p z₂ = (p.2 ⟨z₂, hz₂⟩).1 := by simp [W_ext, hz₂]
          exact hw.symm.trans heq.symm
        · exfalso
          have hw : W_ext p z₂ = p.1.1.2 ⟨z₂, hz₂⟩ := by simp [W_ext, hz₂]
          exact hdist_old.2.2 z₁ ⟨z₂, hz₂⟩ (heq.trans hw)
      · unfold Function.Injective at hwinj
        push Not at hwinj
        rcases hwinj with ⟨z₁, z₂, heq, hne⟩
        by_cases hz₁ : z₁ ∈ D
        · by_cases hz₂ : z₂ ∈ D
          · right; right
            refine ⟨(⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩), fun h => hne (congrArg Subtype.val h), hE, hflags _, ?_⟩
            have hw1 : W_ext p z₁ = (p.2 ⟨z₁, hz₁⟩).1 := by simp [W_ext, hz₁]
            have hw2 : W_ext p z₂ = (p.2 ⟨z₂, hz₂⟩).1 := by simp [W_ext, hz₂]
            exact hw1.symm.trans (heq.trans hw2)
          · right; left
            refine ⟨(⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩), hE, hflags _, ?_⟩
            have hw1 : W_ext p z₁ = (p.2 ⟨z₁, hz₁⟩).1 := by simp [W_ext, hz₁]
            have hw2 : W_ext p z₂ = p.1.1.2 ⟨z₂, hz₂⟩ := by simp [W_ext, hz₂]
            exact hw1.symm.trans (heq.trans hw2)
        · by_cases hz₂ : z₂ ∈ D
          · right; left
            refine ⟨(⟨z₂, hz₂⟩, ⟨z₁, hz₁⟩), hE, hflags _, ?_⟩
            have hw1 : W_ext p z₁ = p.1.1.2 ⟨z₁, hz₁⟩ := by simp [W_ext, hz₁]
            have hw2 : W_ext p z₂ = (p.2 ⟨z₂, hz₂⟩).1 := by simp [W_ext, hz₂]
            exact hw2.symm.trans (heq.symm.trans hw1)
          · exfalso
            have hw1 : W_ext p z₁ = p.1.1.2 ⟨z₁, hz₁⟩ := by simp [W_ext, hz₁]
            have hw2 : W_ext p z₂ = p.1.1.2 ⟨z₂, hz₂⟩ := by simp [W_ext, hz₂]
            exact hne (congrArg Subtype.val (hdist_old.2.1 (hw1.symm.trans (heq.trans hw2))))
    let perY : D → ℝ := fun y =>
      match supplyComp selY y with
      | some U =>
          let u := mc.piece.boundaryNbr (mc.piece.compsOf_isConnectedSub U.2) (selY U)
          bestPredSuccess (st.probSeq.law j) (st.event j) (fun ω => ω.1.1 u.1) (st.L_map j)
      | none => 1 / (st.seq.c_lo_lb * (st.seq.H j).d)
    have hperY_nn : ∀ y : D, 0 ≤ perY y := fun y => by
      dsimp only [perY]
      cases supplyComp selY y with
      | some U => exact bestPredSuccess_nonneg (st.probSeq.isProb j).1 _ _ _
      | none => have := st.seq.c_lo_lb_pos; have := (st.seq.H j).d_pos; positivity
    have hB1 : prob (extLaw st selY j) (fun p =>
          ∃ q : D × Fin mc.m, st.event j p.1 ∧ (p.2 q.1).2 = true ∧ (p.2 q.1).1 = p.1.1.1 q.2) ≤
        (mc.m : ℝ) * errTerm j := by
      calc
        _ ≤ ∑ q : D × Fin mc.m, prob (extLaw st selY j)
              (fun p => st.event j p.1 ∧ (p.2 q.1).2 = true ∧ (p.2 q.1).1 = p.1.1.1 q.2) :=
            le_trans (prob_mono (extLaw_isProb st selY j).1 fun p h => by
                rcases h with ⟨q, hq⟩; exact ⟨q, Finset.mem_univ _, hq⟩)
              (prob_exists_finset_le (extLaw_isProb st selY j).1 Finset.univ _)
        _ ≤ ∑ q : D × Fin mc.m, perY q.1 :=
            Finset.sum_le_sum fun ⟨y, z⟩ _ => prob_extLaw_draw_hit_le st selY j y (fun ω _ => ω.1.1 z)
        _ = (mc.m : ℝ) * errTerm j := by
            rw [Fintype.sum_prod_type]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
            rfl
    have hB2 : prob (extLaw st selY j) (fun p =>
          ∃ q : D × {u : Fin mc.m // u ∉ D}, st.event j p.1 ∧ (p.2 q.1).2 = true ∧ (p.2 q.1).1 = p.1.1.2 q.2) ≤
        ((Fintype.card {u : Fin mc.m // u ∉ D} : ℕ) : ℝ) * errTerm j := by
      calc
        _ ≤ ∑ q : D × {u : Fin mc.m // u ∉ D}, prob (extLaw st selY j)
              (fun p => st.event j p.1 ∧ (p.2 q.1).2 = true ∧ (p.2 q.1).1 = p.1.1.2 q.2) :=
            le_trans (prob_mono (extLaw_isProb st selY j).1 fun p h => by
                rcases h with ⟨q, hq⟩; exact ⟨q, Finset.mem_univ _, hq⟩)
              (prob_exists_finset_le (extLaw_isProb st selY j).1 Finset.univ _)
        _ ≤ ∑ q : D × {u : Fin mc.m // u ∉ D}, perY q.1 :=
            Finset.sum_le_sum fun ⟨y, u⟩ _ => prob_extLaw_draw_hit_le st selY j y (fun ω _ => ω.1.2 u)
        _ = ((Fintype.card {u : Fin mc.m // u ∉ D} : ℕ) : ℝ) * errTerm j := by
            rw [Fintype.sum_prod_type]
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
            rfl
    have hB3 : prob (extLaw st selY j) (fun p =>
          ∃ q : D × D, q.1 ≠ q.2 ∧ st.event j p.1 ∧ (p.2 q.1).2 = true ∧ (p.2 q.1).1 = (p.2 q.2).1) ≤
        (D.card : ℝ) * errTerm j := by
      calc
        _ ≤ ∑ q : D × D, prob (extLaw st selY j)
              (fun p => q.1 ≠ q.2 ∧ st.event j p.1 ∧ (p.2 q.1).2 = true ∧ (p.2 q.1).1 = (p.2 q.2).1) :=
            le_trans (prob_mono (extLaw_isProb st selY j).1 fun p h => by
                rcases h with ⟨q, hq⟩; exact ⟨q, Finset.mem_univ _, hq⟩)
              (prob_exists_finset_le (extLaw_isProb st selY j).1 Finset.univ _)
        _ ≤ ∑ q : D × D, perY q.1 := by
            refine Finset.sum_le_sum fun ⟨y₁, y₂⟩ _ => ?_
            by_cases hne : y₁ = y₂
            · subst hne
              rw [prob_congr (F := fun _ => False) (fun _ => rfl) (fun _ => by simp), prob_false]
              exact hperY_nn y₁
            · have hrew : prob (extLaw st selY j)
                  (fun p => y₁ ≠ y₂ ∧ st.event j p.1 ∧ (p.2 y₁).2 = true ∧ (p.2 y₁).1 = (p.2 y₂).1) =
                prob (extLaw st selY j)
                  (fun p => st.event j p.1 ∧ (p.2 y₁).2 = true ∧ (p.2 y₁).1 = (p.2 y₂).1) :=
                prob_congr (fun _ => rfl) (fun _ => by simp [hne])
              rw [hrew]
              exact prob_extLaw_draw_hit_le st selY j y₁ (fun _ rest => (rest ⟨y₂, Ne.symm hne⟩).1)
        _ = (D.card : ℝ) * errTerm j := by
            rw [Fintype.sum_prod_type]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, ← Finset.mul_sum]
            rfl
    have hcard_sum : ((Fintype.card {u : Fin mc.m // u ∉ D} : ℕ) : ℝ) + (D.card : ℝ) = (mc.m : ℝ) := by
      have hnat : Fintype.card {u : Fin mc.m // u ∉ D} + D.card = mc.m := by
        have h1 : Fintype.card {u : Fin mc.m // u ∉ D} = (Finset.univ \ D).card := by
          rw [Fintype.card_subtype]
          congr 1; ext x; simp
        rw [h1, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ D), Finset.card_univ, Fintype.card_fin]
      exact_mod_cast hnat
    have hm1 := prob_mono (extLaw_isProb st selY j).1 hcov
    have ho1 := prob_or_le (extLaw_isProb st selY j).1
      (fun p => ∃ q : D × Fin mc.m, st.event j p.1 ∧ (p.2 q.1).2 = true ∧ (p.2 q.1).1 = p.1.1.1 q.2)
      (fun p => (∃ q : D × {u : Fin mc.m // u ∉ D}, st.event j p.1 ∧ (p.2 q.1).2 = true ∧ (p.2 q.1).1 = p.1.1.2 q.2) ∨
        (∃ q : D × D, q.1 ≠ q.2 ∧ st.event j p.1 ∧ (p.2 q.1).2 = true ∧ (p.2 q.1).1 = (p.2 q.2).1))
    have ho2 := prob_or_le (extLaw_isProb st selY j).1
      (fun p => ∃ q : D × {u : Fin mc.m // u ∉ D}, st.event j p.1 ∧ (p.2 q.1).2 = true ∧ (p.2 q.1).1 = p.1.1.2 q.2)
      (fun p => ∃ q : D × D, q.1 ≠ q.2 ∧ st.event j p.1 ∧ (p.2 q.1).2 = true ∧ (p.2 q.1).1 = (p.2 q.2).1)
    have herr_nn : 0 ≤ errTerm j := Finset.sum_nonneg fun y _ => hperY_nn y
    nlinarith
  -- Step 3: Pick `j₀` where `(2 * mc.m) * errTerm j ≤ c_succ / 2`!
  have hprod_tend : Tendsto (fun j => (2 * (mc.m : ℝ)) * errTerm j) atTop (nhds 0) := by
    simpa [mul_zero] using herr_tend.const_mul (2 * (mc.m : ℝ))
  obtain ⟨j₀, hj₀⟩ := Metric.tendsto_atTop.mp hprod_tend (c_succ / 2) (by positivity)
  refine ⟨c_succ / 2, j₀, by positivity, fun j hj => ?_⟩
  have hcoll_j : prob (extLaw st selY j) (fun p =>
        st.event j p.1 ∧ 0 < extLaw st selY j p ∧ (∀ y : D, (p.2 y).2 = true) ∧
          ¬AllDistinctFull p.1.1.1 (W_ext p)) ≤ c_succ / 2 := by
    have hd := hj₀ j hj
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun y _ => by
        cases supplyComp selY y with
        | some U => exact bestPredSuccess_nonneg (st.probSeq.isProb j).1 _ _ _
        | none => have := st.seq.c_lo_lb_pos; have := (st.seq.H j).d_pos; positivity))] at hd
    exact le_trans (hcoll_le j) (le_of_lt hd)
  have hpos_eq : prob (extLaw st selY j) (fun p => st.event j p.1 ∧ ∀ y : D, (p.2 y).2 = true) =
      prob (extLaw st selY j) (fun p => st.event j p.1 ∧ 0 < extLaw st selY j p ∧ ∀ y : D, (p.2 y).2 = true) := by
    unfold prob
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h0 : extLaw st selY j p = 0
    · simp [h0]
    · have hp : 0 < extLaw st selY j p := lt_of_le_of_ne ((extLaw_isProb st selY j).1 p) (Ne.symm h0)
      by_cases h1 : st.event j p.1 ∧ ∀ y : D, (p.2 y).2 = true <;> simp [hp, h1]
  have hsplit := prob_add_prob_and_not (extLaw st selY j)
    (fun p => st.event j p.1 ∧ 0 < extLaw st selY j p ∧ ∀ y : D, (p.2 y).2 = true)
    (fun p => AllDistinctFull p.1.1.1 (W_ext p))
  have h1 : prob (extLaw st selY j) (fun p =>
        (st.event j p.1 ∧ 0 < extLaw st selY j p ∧ ∀ y : D, (p.2 y).2 = true) ∧
          AllDistinctFull p.1.1.1 (W_ext p)) = prob (extLaw st selY j) (A_ext st selY j) :=
    prob_congr (fun _ => rfl) (fun _ => by unfold A_ext; tauto)
  have h2 : prob (extLaw st selY j) (fun p =>
        (st.event j p.1 ∧ 0 < extLaw st selY j p ∧ ∀ y : D, (p.2 y).2 = true) ∧
          ¬AllDistinctFull p.1.1.1 (W_ext p)) =
      prob (extLaw st selY j) (fun p =>
        st.event j p.1 ∧ 0 < extLaw st selY j p ∧ (∀ y : D, (p.2 y).2 = true) ∧
          ¬AllDistinctFull p.1.1.1 (W_ext p)) :=
    prob_congr (fun _ => rfl) (fun _ => by tauto)
  linarith [hsucc_ge j]

/-- **Helper 2 (`powers.tex`, lines 1814–1818):**
Every old coordinate `u ∉ D` remains diffuse given the complete label record `W_ext` on `A_ext`. -/
private theorem extProbSeq_old_diffuse {lam : ℝ} {mc : MinimalCounterexample lam}
    {D : Finset (Fin mc.m)} (st : StageState lam mc D)
    (selY : ∀ U : mc.piece.compsOf (Finset.univ \ D), mc.piece.boundaryExt U.1)
    {u : Fin mc.m} (hu : u ∉ D) :
    IsDiffuse (extProbSeq st selY) (A_ext st selY) (fun _ p => p.1.1.1 u) (fun _ p => W_ext p) := by
  classical
  have hdiff := st.old_diffuse u hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff
    (fun j => bestPredSuccess_nonneg (extLaw_isProb st selY j).1 _ _ _) fun j => ?_
  have : Nonempty (Fin (st.seq.n j)) := ⟨⟨0, (st.seq.H j).n_pos⟩⟩
  obtain ⟨g, hg⟩ := exists_predictor_eq_bestPredSuccess (extLaw_isProb st selY j).1
    (A_ext st selY j) (fun p => p.1.1.1 u) (fun p => W_ext p)
  rw [← hg]
  have hleE : prob (extLaw st selY j) (fun p => A_ext st selY j p ∧ p.1.1.1 u = g (W_ext p)) ≤
      prob (extLaw st selY j) (fun p => st.event j p.1 ∧ p.1.1.1 u = g (W_ext p)) :=
    prob_mono (extLaw_isProb st selY j).1 fun _ h => ⟨h.1.1, h.2⟩
  refine le_trans hleE ?_
  -- Group by `l = L_map ω` and `draw`: `pendKernel` depends only on `(l, draw)`!
  let combine : ((D → Fin (st.seq.n j)) × ({z : Fin mc.m // z ∉ D} → Fin (st.seq.n j))) →
      (D → Fin (st.seq.n j) × Bool) → (Fin mc.m → Fin (st.seq.n j)) :=
    fun l draw z => if hz : z ∈ D then (draw ⟨z, hz⟩).1 else l.2 ⟨z, hz⟩
  have hW_eq : ∀ (ω : st.probSeq.Ω j) (draw : D → Fin (st.seq.n j) × Bool),
      W_ext (ω, draw) = combine (st.L_map j ω) draw := fun ω draw => by
    funext z; by_cases hz : z ∈ D <;> simp [W_ext, combine, StageState.L_map, hz]
  rw [← sum_prob_and_eq (extLaw st selY j) _ (fun p => (st.L_map j p.1, p.2)), Fintype.sum_prod_type]
  unfold bestPredSuccess
  refine Finset.sum_le_sum fun l _ => ?_
  have hper_draw : ∀ draw : D → Fin (st.seq.n j) × Bool,
      prob (extLaw st selY j) (fun p =>
          (st.event j p.1 ∧ p.1.1.1 u = g (W_ext p)) ∧ (st.L_map j p.1, p.2) = (l, draw)) =
      (∏ y : D, pendKernel st selY j y l.1 l.2 (draw y)) *
        prob (st.probSeq.law j) (fun ω =>
          (st.event j ω ∧ ω.1.1 u = g (combine l draw)) ∧ st.L_map j ω = l) := by
    intro draw
    unfold prob extLaw
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    trans (∑ draw' : D → Fin (st.seq.n j) × Bool,
        if draw' = draw then
          (if (st.event j ω ∧ ω.1.1 u = g (combine l draw)) ∧ st.L_map j ω = l then
            (∏ y : D, pendKernel st selY j y l.1 l.2 (draw y)) * st.probSeq.law j ω
          else 0)
        else 0)
    · refine Finset.sum_congr rfl fun draw' _ => ?_
      by_cases hd : draw' = draw
      · subst hd
        by_cases hl : st.L_map j ω = l
        · have hl1 : (fun z : D => ω.1.1 z.1) = l.1 := congrArg Prod.fst hl
          have hl2 : ω.1.2 = l.2 := congrArg Prod.snd hl
          simp only [hW_eq ω draw', hl, hl1, hl2, and_true, ↓reduceIte]
          by_cases hEg : st.event j ω ∧ ω.1.1 u = g (combine l draw')
          · simp only [hEg.1, hEg.2, and_self, ↓reduceIte]; ring
          · simp [hEg]
        · have hne : (st.L_map j ω, draw') ≠ (l, draw') := fun h => hl (congrArg Prod.fst h)
          simp [hl, hne]
      · have hne : (st.L_map j ω, draw') ≠ (l, draw) := fun h => hd (congrArg Prod.snd h)
        simp [hd, hne]
    · simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      by_cases h : (st.event j ω ∧ ω.1.1 u = g (combine l draw)) ∧ st.L_map j ω = l <;> simp [h]
  simp_rw [hper_draw]
  calc
    ∑ draw : D → Fin (st.seq.n j) × Bool,
          (∏ y : D, pendKernel st selY j y l.1 l.2 (draw y)) *
            prob (st.probSeq.law j) (fun ω =>
              (st.event j ω ∧ ω.1.1 u = g (combine l draw)) ∧ st.L_map j ω = l)
        ≤ ∑ draw : D → Fin (st.seq.n j) × Bool,
            (∏ y : D, pendKernel st selY j y l.1 l.2 (draw y)) *
              (marginal (st.probSeq.law j) (st.L_map j) l *
                maxCondAtom (st.probSeq.law j) (st.event j) (fun ω => ω.1.1 u) (st.L_map j) l) := by
          refine Finset.sum_le_sum fun draw _ => mul_le_mul_of_nonneg_left ?_
            (Finset.prod_nonneg fun y _ => (pendKernel_isProb st selY j y l.1 l.2).1 _)
          rw [← marginal_mul_condProb (st.probSeq.isProb j).1]
          exact mul_le_mul_of_nonneg_left
            (condAtom_le_maxCondAtom (st.probSeq.law j) (st.event j)
              (fun ω => ω.1.1 u) (st.L_map j) l (g (combine l draw)))
            (marginal_nonneg (st.probSeq.isProb j).1 _ _)
    _ = (∑ draw : D → Fin (st.seq.n j) × Bool, ∏ y : D, pendKernel st selY j y l.1 l.2 (draw y)) *
          (marginal (st.probSeq.law j) (st.L_map j) l *
            maxCondAtom (st.probSeq.law j) (st.event j) (fun ω => ω.1.1 u) (st.L_map j) l) :=
          (Finset.sum_mul _ _ _).symm
    _ = marginal (st.probSeq.law j) (st.L_map j) l *
          maxCondAtom (st.probSeq.law j) (st.event j) (fun ω => ω.1.1 u) (st.L_map j) l := by
          rw [← Fintype.prod_sum (fun (y : D) (af : Fin (st.seq.n j) × Bool) =>
              pendKernel st selY j y l.1 l.2 af),
            Finset.prod_eq_one fun y _ => (pendKernel_isProb st selY j y l.1 l.2).2, one_mul]

/-! ### Helper 3: Joint Non-Predictability of `X_D` from `W` (`eq:pending`, `powers.tex` lines 1762–1812) -/

private lemma nu_ge_of_degH_pos {n : ℕ} (H : PrunedHost n) {v : Fin n} (hv : 0 < H.degH v) :
    (H.c_lo / H.c_hi) / (n : ℝ) ≤ H.nu v := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr H.n_pos
  have hd_pos : 0 < H.d := H.d_pos
  have hcl : 0 < H.c_lo := H.c_lo_pos
  have hch : 0 < H.c_hi := H.c_hi_pos
  have he_pos : (0 : ℝ) < (H.edgeCountH : ℝ) := Nat.cast_pos.mpr H.edgeCountH_pos
  have hdeg_lo : H.c_lo * H.d ≤ (H.degH v : ℝ) := (H.degH_bounds v hv).1
  have he_hi : (H.edgeCountH : ℝ) ≤ (n : ℝ) * (H.c_hi * H.d) := H.edgeCountH_le_n_mul_c_hi_mul_d
  unfold PrunedHost.nu
  rw [div_div, div_le_div_iff₀ (mul_pos hch hn_pos) he_pos]
  calc
    H.c_lo * (H.edgeCountH : ℝ)
        ≤ H.c_lo * ((n : ℝ) * (H.c_hi * H.d)) := mul_le_mul_of_nonneg_left he_hi (le_of_lt hcl)
    _ = (H.c_hi * (n : ℝ)) * (H.c_lo * H.d) := by ring
    _ ≤ (H.c_hi * (n : ℝ)) * (H.degH v : ℝ) := mul_le_mul_of_nonneg_left hdeg_lo (by positivity)
    _ = (H.degH v : ℝ) * (H.c_hi * (n : ℝ)) := by ring

private lemma nuClass_le_inv_n {n : ℕ} (H : PrunedHost n) (b : Bool) (v : Fin n) :
    H.nuClass b v ≤ (H.c_hi / H.c_edge) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr H.n_pos
  have hd_pos : 0 < H.d := H.d_pos
  have hch : 0 < H.c_hi := H.c_hi_pos
  have hce : 0 < H.c_edge := H.c_edge_pos
  have he_pos : (0 : ℝ) < (H.edgeCountH : ℝ) := Nat.cast_pos.mpr H.edgeCountH_pos
  unfold PrunedHost.nuClass PrunedHost.nu
  split_ifs
  · by_cases hv : 0 < H.degH v
    · have hdeg_hi : (H.degH v : ℝ) ≤ H.c_hi * H.d := (H.degH_bounds v hv).2
      have he_lo : H.c_edge * (n : ℝ) * H.d ≤ (H.edgeCountH : ℝ) := H.edgeCountH_ge
      rw [div_div, div_le_div_iff₀ he_pos (mul_pos hce hn_pos)]
      calc
        (H.degH v : ℝ) * (H.c_edge * (n : ℝ))
            ≤ (H.c_hi * H.d) * (H.c_edge * (n : ℝ)) := mul_le_mul_of_nonneg_right hdeg_hi (by positivity)
        _ = H.c_hi * (H.c_edge * (n : ℝ) * H.d) := by ring
        _ ≤ H.c_hi * (H.edgeCountH : ℝ) := mul_le_mul_of_nonneg_left he_lo (le_of_lt hch)
    · have h0 : H.degH v = 0 := by omega
      rw [h0, Nat.cast_zero, zero_div]
      positivity
  · positivity

private lemma transP_le_inv_p_mul_nuClass {n : ℕ} (H : PrunedHost n) {b : Bool} {x : Fin n}
    (hx : H.hostG.side x = b) (w : Fin n) :
    H.transP x w ≤ (H.c_hi / H.c_lo ^ 2) * H.p⁻¹ * H.nuClass (!b) w := by
  classical
  by_cases hadj : H.subH.Adj x w
  · have hne : H.hostG.side x ≠ H.hostG.side w := H.hostG.proper (H.subH_le hadj)
    rw [hx] at hne
    have hsw : H.hostG.side w = !b := Bool.eq_not_of_ne hne.symm
    have hnu : H.nuClass (!b) w = H.nu w := by unfold PrunedHost.nuClass; simp [hsw]
    rw [hnu]
    exact H.transP_le_inv_p_mul_nu x w
  · have h0 : H.transP x w = 0 := by simp [PrunedHost.transP, hadj]
    rw [h0]
    have := H.c_hi_pos; have := H.c_lo_pos; have := H.p_pos; have := H.nuClass_nonneg (!b) w
    positivity

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
      (le_trans (hf0 a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

private lemma prod_le_pow_card_const {ι : Type*} (s : Finset ι) {f : ι → ℝ} {c : ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfc : ∀ i ∈ s, f i ≤ c) (hc0 : 0 ≤ c) :
    (∏ i ∈ s, f i) ≤ c ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hcard : (insert a s).card = s.card + 1 := by simp [ha]
    rw [Finset.prod_insert ha, hcard, pow_succ']
    exact mul_le_mul (hfc a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi)) (fun i hi => hfc i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf0 i (Finset.mem_insert_of_mem hi)) hc0

private lemma pow_card_const_le_prod {ι : Type*} (s : Finset ι) {f : ι → ℝ} {c : ℝ}
    (hc0 : 0 ≤ c) (hcf : ∀ i ∈ s, c ≤ f i) :
    c ^ s.card ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hcard : (insert a s).card = s.card + 1 := by simp [ha]
    rw [Finset.prod_insert ha, hcard, pow_succ']
    exact mul_le_mul (hcf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hcf i (Finset.mem_insert_of_mem hi)))
      (pow_nonneg hc0 _) (le_trans hc0 (hcf a (Finset.mem_insert_self a s)))

/-- **Helper 3 (`eq:pending`, `powers.tex` lines 1762–1812):**
Pointwise bound `Pr(A, X_D = x_D, W = w) ≤ C_pend * M^(-|D|) * Q(w)` with `IsProb Q`, implying
that `X_D` cannot be jointly predicted from `W` on positive `A`-mass along any subsequence. -/
private theorem extProbSeq_not_jointly_predicted_D {lam : ℝ} (hlam_lt : lam < 2)
    {mc : MinimalCounterexample lam} {D : Finset (Fin mc.m)} {root : Fin mc.m} (hroot : root ∈ D)
    (st : StageState lam mc D)
    (selY : ∀ U : mc.piece.compsOf (Finset.univ \ D), mc.piece.boundaryExt U.1)
    (hselY_inj : ∀ U₁ U₂, (selY U₁).1 = (selY U₂).1 → U₁ = U₂) :
    ∀ (φ : ℕ → ℕ), StrictMono φ →
      ∀ (g : ∀ j, (Fin mc.m → Fin (st.seq.n (φ j))) → (D → Fin (st.seq.n (φ j)))),
      Tendsto (fun j => prob (extLaw st selY (φ j))
        (fun p => A_ext st selY (φ j) p ∧ (fun z : D => p.1.1.1 z.1) = g j (W_ext p)))
        atTop (nhds 0) := by
  classical
  have hr1 : ∀ z : Fin mc.m, mc.piece.r z = 1 := minimalCounterexample_r_eq_one hlam_lt mc
  let c : ℕ := (mc.piece.compsOf D).card
  let s : ℕ := (mc.piece.compsOf (Finset.univ \ D)).card
  let selY_D : mc.piece.compsOf (Finset.univ \ D) → D :=
    fun U => ⟨(selY U).1, mc.piece.boundaryExt_subset_of_oldComp U.2 (selY U).2⟩
  have hselY_D_inj : Function.Injective selY_D := fun U₁ U₂ h => hselY_inj U₁ U₂ (congrArg Subtype.val h)
  let Y_sel : Finset D := Finset.univ.image selY_D
  let D_ord : Finset D := Finset.univ \ Y_sel
  have hYsel_card : Y_sel.card = s := by
    rw [Finset.card_image_of_injective _ hselY_D_inj, Finset.card_univ, Fintype.card_coe]
  have hs_le_D : s ≤ D.card := by
    rw [← hYsel_card]
    simpa only [Finset.card_univ, Fintype.card_coe] using Finset.card_le_univ Y_sel
  have hDord_card : D_ord.card = D.card - s := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_coe, hYsel_card]
  have hc_pos : 1 ≤ c := Finset.card_pos.mpr ⟨mc.piece.compOf D root, mc.piece.compOf_mem_compsOf hroot⟩
  have hsum_C_card : (∑ C : mc.piece.compsOf D, C.1.card) = D.card := by
    rw [Finset.sum_coe_sort (mc.piece.compsOf D) Finset.card, mc.piece.sum_card_compsOf D]
  have hc_le_D : c ≤ D.card := by
    rw [← hsum_C_card]
    calc
      c = ∑ _C : mc.piece.compsOf D, 1 := by simp [c]
      _ ≤ ∑ C : mc.piece.compsOf D, C.1.card := Finset.sum_le_sum fun C _ =>
            (mc.piece.compsOf_isConnectedSub C.2).1.card_pos
  have hsum_C_sub1 : (∑ C : mc.piece.compsOf D, (C.1.card - 1)) = D.card - c := by
    have hadd : (∑ C : mc.piece.compsOf D, (C.1.card - 1)) + c = D.card := by
      calc
        (∑ C : mc.piece.compsOf D, (C.1.card - 1)) + c
            = (∑ C : mc.piece.compsOf D, (C.1.card - 1)) + ∑ _C : mc.piece.compsOf D, 1 := by simp [c]
        _ = ∑ C : mc.piece.compsOf D, ((C.1.card - 1) + 1) := (Finset.sum_add_distrib).symm
        _ = ∑ C : mc.piece.compsOf D, C.1.card := Finset.sum_congr rfl fun C _ =>
              Nat.sub_add_cancel (mc.piece.compsOf_isConnectedSub C.2).1.card_pos
        _ = D.card := hsum_C_card
    omega
  have hsum_bdry : (∑ U : mc.piece.compsOf (Finset.univ \ D), (mc.piece.boundaryExt U.1).card) = c + s - 1 := by
    have h1 := mc.piece.sum_boundaryExt_card_add_one D
    have h2 : (∑ U : mc.piece.compsOf (Finset.univ \ D), (mc.piece.boundaryExt U.1).card) =
        ∑ U ∈ mc.piece.compsOf (Finset.univ \ D), (mc.piece.boundaryExt U).card :=
      Finset.sum_coe_sort (mc.piece.compsOf (Finset.univ \ D)) (fun U => (mc.piece.boundaryExt U).card)
    rw [h2]; dsimp only [c, s]; omega
  -- Low-density subset inequality `2|D| - 1 ≤ lam * |D|` from `Numerical.low_density_subset_ineq`!
  have hbal_univ : (2 - lam) * (mc.m : ℝ) ≤ 1 := by
    have huniv_conn : mc.piece.IsConnectedSub (Finset.univ : Finset (Fin mc.m)) := by
      refine ⟨⟨root, Finset.mem_univ _⟩, ?_⟩
      have : Nonempty (Finset.univ : Finset (Fin mc.m)) := ⟨⟨root, Finset.mem_univ _⟩⟩
      refine ⟨fun a b => ?_⟩
      obtain ⟨p⟩ := mc.piece.isTree.connected a.1 b.1
      have hlift : ∀ {x y : Fin mc.m} (q : mc.piece.tree.Walk x y),
          (mc.piece.tree.induce ((Finset.univ : Finset (Fin mc.m)) : Set (Fin mc.m))).Reachable
            ⟨x, Finset.mem_univ _⟩ ⟨y, Finset.mem_univ _⟩ := fun q => by
        induction q with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons x y z hxy _ ih =>
          have hadj : (mc.piece.tree.induce ((Finset.univ : Finset (Fin mc.m)) : Set (Fin mc.m))).Adj
              ⟨x, Finset.mem_univ _⟩ ⟨y, Finset.mem_univ _⟩ := hxy
          exact (SimpleGraph.Adj.reachable hadj).trans ih
      exact hlift p
    have h1 := mc.bal Finset.univ huniv_conn
    unfold ConnectedPiece.wSet treeWeight at h1
    have hrw : (∑ z ∈ (Finset.univ : Finset (Fin mc.m)), (1 + (mc.piece.r z : ℝ) - lam)) =
        (2 - lam) * (mc.m : ℝ) := by
      trans (∑ _z ∈ (Finset.univ : Finset (Fin mc.m)), (2 - lam))
      · refine Finset.sum_congr rfl fun z _ => by rw [hr1 z]; norm_num
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    rwa [hrw] at h1
  have hsubset_ineq : 2 * (D.card : ℝ) - 1 ≤ lam * (D.card : ℝ) :=
    low_density_subset_ineq hlam_lt hbal_univ (by simpa only [Fintype.card_fin] using Finset.card_le_univ D)
  -- Uniform constant `C_pend` independent of `j`!
  let K₁ : ℝ := (st.seq.c_hi_ub / st.seq.c_edge_lb) ^ c * (1 / st.seq.c_lo_lb) ^ (D.card - c)
  let K₂ : ℝ := (st.seq.c_hi_ub / st.seq.c_lo_lb ^ 2) ^ (c + s - 1)
  let K₃ : ℝ := (st.seq.c_hi_ub / st.seq.c_lo_lb ^ 2) ^ (D.card - s)
  let C_pend : ℝ := K₁ * K₂ * K₃
  have hC_pos : 0 < C_pend := by
    have := st.seq.c_hi_ub_pos; have := st.seq.c_edge_lb_pos; have := st.seq.c_lo_lb_pos
    dsimp only [C_pend, K₁, K₂, K₃]; positivity
  -- Key pointwise bound for any `j` with `(st.seq.H j).p ≤ 1`!
  have hpointwise : ∀ j : ℕ, (st.seq.H j).p ≤ 1 →
      ∃ Q : (Fin mc.m → Fin (st.seq.n j)) → ℝ, IsProb Q ∧
        ∀ (xD : D → Fin (st.seq.n j)) (w : Fin mc.m → Fin (st.seq.n j)),
          prob (extLaw st selY j) (fun p =>
            A_ext st selY j p ∧ (fun z : D => p.1.1.1 z.1) = xD ∧ W_ext p = w) ≤
          C_pend * ((st.seq.H j).M lam ^ D.card)⁻¹ * Q w := by
    intro j hp_le1
    let H := st.seq.H j
    let n := st.seq.n j
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr H.n_pos
    have hd_pos : 0 < H.d := H.d_pos
    have hp_pos : 0 < H.p := H.p_pos
    have hcl_pos : 0 < st.seq.c_lo_lb := st.seq.c_lo_lb_pos
    have hch_pos : 0 < st.seq.c_hi_ub := st.seq.c_hi_ub_pos
    have hce_pos : 0 < st.seq.c_edge_lb := st.seq.c_edge_lb_pos
    -- Define the `IsProb` comparison law `Q` on `Fin mc.m → Fin n`!
    let Q_U : ∀ U : mc.piece.compsOf (Finset.univ \ D), ((U.1 → Fin n) × Fin n) → ℝ := fun U =>
      marginal (compJointLaw H mc.piece mc.flip U (st.K_comp j U))
        (fun p => (p.2, p.1 (mc.piece.boundaryNbr (mc.piece.compsOf_isConnectedSub U.2) (selY U))))
    have hQU_prob : ∀ U, IsProb (Q_U U) := fun U =>
      (compJointLaw_isProb H mc.piece mc.flip U (st.hK_prob j U)).marginal _
    let Q : (Fin mc.m → Fin n) → ℝ := fun w =>
      (∏ U : mc.piece.compsOf (Finset.univ \ D), Q_U U (fun z => w z.1, w (selY U).1)) *
      ∏ y : D_ord, H.nuClass (!(xor (mc.piece.isA y.1.1) mc.flip)) (w y.1.1)
    have hQ_prob : IsProb Q := by
      let eW : (Fin mc.m → Fin n) ≃
          (∀ U : mc.piece.compsOf (Finset.univ \ D), (U.1 → Fin n) × Fin n) × (D_ord → Fin n) := {
        toFun := fun w => (fun U => (fun z => w z.1, w (selY U).1), fun y => w y.1.1)
        invFun := fun q z =>
          if hz : z ∈ D then
            match hsup : supplyComp selY ⟨z, hz⟩ with
            | some U => (q.1 U).2
            | none => q.2 ⟨⟨z, hz⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => by
                rcases Finset.mem_image.mp hmem with ⟨U, _, hU⟩
                have hsome := supplyComp_selY hselY_inj U
                have heq : (⟨(selY U).1, mc.piece.boundaryExt_subset_of_oldComp U.2 (selY U).2⟩ : D) = ⟨z, hz⟩ := hU
                rw [heq] at hsome; rw [hsup] at hsome; cases hsome⟩⟩
          else
            let hzS : z ∈ Finset.univ \ D := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz⟩
            (q.1 ⟨mc.piece.compOf (Finset.univ \ D) z, mc.piece.compOf_mem_compsOf hzS⟩).1
              ⟨z, mc.piece.mem_compOf_self hzS⟩
        left_inv := fun w => by
          funext z
          by_cases hz : z ∈ D
          · simp only [hz, ↓reduceDIte]
            split
            · next U hsup => rw [selY_eq_of_supplyComp_some hsup]
            · rfl
          · simp only [hz, ↓reduceDIte]
        right_inv := fun ⟨q1, q2⟩ => by
          refine Prod.ext (funext fun U => Prod.ext (funext fun ⟨z, hz⟩ => ?_) ?_) (funext fun ⟨y, hy⟩ => ?_)
          · have hz_notD : z ∉ D := mc.piece.notMem_of_mem_oldComp U.2 hz
            have hzS : z ∈ Finset.univ \ D := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz_notD⟩
            simp only [hz_notD, ↓reduceDIte]
            have hUeq : (⟨mc.piece.compOf (Finset.univ \ D) z, mc.piece.compOf_mem_compsOf hzS⟩ :
                mc.piece.compsOf (Finset.univ \ D)) = U := Subtype.ext (mc.piece.compOf_eq_of_mem_compsOf U.2 hz)
            cases hUeq; rfl
          · have hyD : (selY U).1 ∈ D := mc.piece.boundaryExt_subset_of_oldComp U.2 (selY U).2
            simp only [hyD, ↓reduceDIte]
            have hsup := supplyComp_selY hselY_inj U
            split
            · next U' hsup' =>
              have hUU' : U' = U := Option.some.inj (hsup'.symm.trans hsup)
              subst hUU'; rfl
            · next hnone => rw [hnone] at hsup; cases hsup
          · simp only [y.2, ↓reduceDIte]
            have hy_notY : y ∉ Y_sel := (Finset.mem_sdiff.mp hy).2
            split
            · next U hsup =>
              exfalso
              apply hy_notY
              exact Finset.mem_image.mpr ⟨U, Finset.mem_univ _, Subtype.ext (selY_eq_of_supplyComp_some hsup)⟩
            · rfl
      }
      refine ⟨fun w => mul_nonneg (Finset.prod_nonneg fun U _ => (hQU_prob U).1 _)
        (Finset.prod_nonneg fun y _ => H.nuClass_nonneg _ _), ?_⟩
      rw [← Fintype.sum_equiv eW.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
      have hrew : ∀ (q1 : ∀ U : mc.piece.compsOf (Finset.univ \ D), (U.1 → Fin n) × Fin n)
          (q2 : D_ord → Fin n),
          Q (eW.symm (q1, q2)) =
            (∏ U : mc.piece.compsOf (Finset.univ \ D), Q_U U (q1 U)) *
            ∏ y : D_ord, H.nuClass (!(xor (mc.piece.isA y.1.1) mc.flip)) (q2 y) := by
        intro q1 q2
        have hap := eW.apply_symm_apply (q1, q2)
        have h1 := congrArg Prod.fst hap
        have h2 := congrArg Prod.snd hap
        dsimp only [Q]
        congr 1
        · exact Finset.prod_congr rfl fun U _ => congrArg (Q_U U) (congrFun h1 U)
        · exact Finset.prod_congr rfl fun y _ =>
            congrArg (H.nuClass (!(xor (mc.piece.isA y.1.1) mc.flip))) (congrFun h2 y)
      simp_rw [hrew, ← Finset.mul_sum]
      have hsum2 : (∑ q2 : D_ord → Fin n,
          ∏ y : D_ord, H.nuClass (!(xor (mc.piece.isA y.1.1) mc.flip)) (q2 y)) = 1 := by
        rw [← Fintype.prod_sum (fun (y : D_ord) (v : Fin n) =>
          H.nuClass (!(xor (mc.piece.isA y.1.1) mc.flip)) v)]
        exact Finset.prod_eq_one fun y _ => (H.nuClass_isProb _).2
      have hsum1 : (∑ q1 : ∀ U : mc.piece.compsOf (Finset.univ \ D), (U.1 → Fin n) × Fin n,
          ∏ U : mc.piece.compsOf (Finset.univ \ D), Q_U U (q1 U)) = 1 := by
        rw [← Fintype.prod_sum (fun (U : mc.piece.compsOf (Finset.univ \ D)) (q : (U.1 → Fin n) × Fin n) =>
          Q_U U q)]
        exact Finset.prod_eq_one fun U _ => (hQU_prob U).2
      simp_rw [hsum2, mul_one]
      exact hsum1
    refine ⟨Q, hQ_prob, fun xD w => ?_⟩
    by_cases hex_pos : ∃ p : (extProbSeq st selY).Ω j,
        A_ext st selY j p ∧ (fun z : D => p.1.1.1 z.1) = xD ∧ W_ext p = w
    · rcases hex_pos with ⟨p₀, hp₀A, hp₀xD, _⟩
      have hst_pos₀ : 0 < st.probSeq.law j p₀.1 := by
        by_contra h0
        have h0' : st.probSeq.law j p₀.1 = 0 := le_antisymm (not_lt.mp h0) ((st.probSeq.isProb j).1 p₀.1)
        have h2 := hp₀A.2.1; unfold extLaw at h2; rw [h0', zero_mul] at h2; exact lt_irrefl 0 h2
      have hwalk₀ := (st.support_properties hp₀A.1 hst_pos₀).1.1
      have hxD_props : ∀ z : D, 0 < H.degH (xD z) ∧ 0 < H.nu (xD z) ∧
          H.hostG.side (xD z) = xor (mc.piece.isA z.1) mc.flip := by
        intro z
        have hz_eq : p₀.1.1.1 z.1 = xD z := congrFun hp₀xD z
        have hdeg : 0 < H.degH (xD z) := hz_eq ▸ (hwalk₀ z.1).1
        have hside : H.hostG.side (xD z) = xor (mc.piece.isA z.1) mc.flip := hz_eq ▸ (hwalk₀ z.1).2
        have hnu : 0 < H.nu (xD z) := div_pos (Nat.cast_pos.mpr hdeg) (Nat.cast_pos.mpr H.edgeCountH_pos)
        exact ⟨hdeg, hnu, hside⟩
      let fOld : {u : Fin mc.m // u ∉ D} → Fin n := fun u => w u.1
      -- Step A: Upper-bound LHS by `marginal (lowBaseLaw ...) L (xD, fOld) * (∏ U, Q_trial) * (∏ D_ord, transP)`.
      have hstepA : prob (extLaw st selY j) (fun p =>
            A_ext st selY j p ∧ (fun z : D => p.1.1.1 z.1) = xD ∧ W_ext p = w) ≤
          marginal (lowBaseLaw H mc.piece root mc.flip D (st.K_comp j))
              (fun ω => (fun z : D => ω.1 z.1, ω.2)) (xD, fOld) *
            (∏ U : mc.piece.compsOf (Finset.univ \ D),
              Q_trial st selY j U (fun z => w z.1) (xD (selY_D U)) (w (selY U).1)) *
            (∏ y : D_ord, H.transP (xD y.1) (w y.1.1)) := by
        have hmono : prob (extLaw st selY j) (fun p =>
              A_ext st selY j p ∧ (fun z : D => p.1.1.1 z.1) = xD ∧ W_ext p = w) ≤
            prob (extLaw st selY j) (fun p =>
              (fun z : D => p.1.1.1 z.1) = xD ∧ p.1.1.2 = fOld ∧
              p.2 = (fun y : D => (w y.1, true))) := by
          refine prob_mono (extLaw_isProb st selY j).1 fun p ⟨hA, hx, hw⟩ => ?_
          refine ⟨hx, funext fun u => ?_, funext fun y => Prod.ext ?_ (hA.2.2.1 y)⟩
          · have h1 := congrFun hw u.1; simpa [W_ext, fOld, u.2] using h1
          · have h1 := congrFun hw y.1; simpa [W_ext, y.2] using h1
        have heval : prob (extLaw st selY j) (fun p =>
              (fun z : D => p.1.1.1 z.1) = xD ∧ p.1.1.2 = fOld ∧
              p.2 = (fun y : D => (w y.1, true))) =
            marginal (lowBaseLaw H mc.piece root mc.flip D (st.K_comp j))
                (fun ω => (fun z : D => ω.1 z.1, ω.2)) (xD, fOld) *
              ∏ y : D, pendKernel st selY j y xD fOld (w y.1, true) := by
          unfold prob extLaw
          rw [Fintype.sum_prod_type]
          trans (∑ ω : st.probSeq.Ω j,
              if st.L_map j ω = (xD, fOld) then
                st.probSeq.law j ω * ∏ y : D, pendKernel st selY j y xD fOld (w y.1, true)
              else 0)
          · refine Finset.sum_congr rfl fun ω _ => ?_
            by_cases hL : st.L_map j ω = (xD, fOld)
            · have hL1 : (fun z : D => ω.1.1 z.1) = xD := congrArg Prod.fst hL
              have hL2 : ω.1.2 = fOld := congrArg Prod.snd hL
              simp only [hL, hL1, hL2, true_and, ↓reduceIte]
              trans (∑ draw : D → Fin n × Bool,
                  if draw = (fun y : D => (w y.1, true)) then
                    st.probSeq.law j ω * ∏ y : D, pendKernel st selY j y xD fOld (draw y)
                  else 0)
              · refine Finset.sum_congr rfl fun draw _ => by
                  by_cases hd : draw = (fun y : D => (w y.1, true)) <;> simp [hd]
              · simp
            · simp only [hL, ↓reduceIte]
              refine Finset.sum_eq_zero fun draw _ => ?_
              have hnot : ¬((fun z : D => ω.1.1 z.1) = xD ∧ ω.1.2 = fOld ∧
                  draw = (fun y : D => (w y.1, true))) := fun ⟨h1, h2, _⟩ => hL (Prod.ext h1 h2)
              simp [hnot]
          · trans (∑ ω : st.probSeq.Ω j,
                (if st.L_map j ω = (xD, fOld) then st.probSeq.law j ω else 0) *
                  ∏ y : D, pendKernel st selY j y xD fOld (w y.1, true))
            · exact Finset.sum_congr rfl fun ω _ => by split_ifs <;> simp
            · rw [← Finset.sum_mul]
              congr 1
              have hm1 : (∑ ω : st.probSeq.Ω j, if st.L_map j ω = (xD, fOld) then st.probSeq.law j ω else 0) =
                  marginal (lowBaseLaw H mc.piece st.origin mc.flip D (st.K_comp j))
                    (fun ω => (fun z : D => ω.1 z.1, ω.2)) (xD, fOld) := by
                rw [← congrFun (st.marginal_law_comp_fst j (fun p => (fun z : D => p.1 z.1, p.2))) (xD, fOld)]
                unfold marginal StageState.L_map
                refine Finset.sum_congr rfl fun ω _ => by
                  by_cases h : (fun z : D => ω.1.1 z.1, ω.1.2) = (xD, fOld) <;> simp [h]
              rw [hm1]
              have hrr : lowBaseLaw H mc.piece st.origin mc.flip D (st.K_comp j) =
                  lowBaseLaw H mc.piece root mc.flip D (st.K_comp j) := by
                funext ω; unfold lowBaseLaw; rw [H.walkLaw_reroot mc.piece st.origin root mc.flip ω.1]
              rw [hrr]
        have hprod_split : (∏ y : D, pendKernel st selY j y xD fOld (w y.1, true)) =
            (∏ U : mc.piece.compsOf (Finset.univ \ D),
              Q_trial st selY j U (fun z => w z.1) (xD (selY_D U)) (w (selY U).1)) *
            (∏ y : D_ord, H.transP (xD y.1) (w y.1.1)) := by
          have hunion : (Finset.univ : Finset D) = Y_sel ∪ D_ord := by
            ext y; simp [D_ord]
          have hdisj : Disjoint Y_sel D_ord := Finset.disjoint_sdiff
          rw [hunion, Finset.prod_union hdisj]
          congr 1
          · rw [Finset.prod_image (fun U₁ _ U₂ _ h => hselY_D_inj h)]
            refine Finset.prod_congr rfl fun U _ => ?_
            unfold pendKernel
            rw [show selY_D U = ⟨(selY U).1, mc.piece.boundaryExt_subset_of_oldComp U.2 (selY U).2⟩ from rfl,
              supplyComp_selY hselY_inj U]
            rfl
          · rw [← Finset.prod_coe_sort D_ord]
            refine Finset.prod_congr rfl fun y _ => ?_
            have hy_notY : y.1 ∉ Y_sel := (Finset.mem_sdiff.mp y.2).2
            have hnone : supplyComp selY y.1 = none := by
              cases hsup : supplyComp selY y.1 with
              | none => rfl
              | some U =>
                exfalso
                exact hy_notY (Finset.mem_image.mpr ⟨U, Finset.mem_univ _, Subtype.ext (selY_eq_of_supplyComp_some hsup)⟩)
            unfold pendKernel
            rw [hnone]
            simp only [↓reduceIte]
            exact congrFun (ordLabel_eq_transP H (hxD_props y.1).1) (w y.1.1)
        rw [heval, hprod_split, ← mul_assoc] at hmono
        exact hmono
      -- Step B: Expand `marginal (lowBaseLaw ...) L (xD, fOld)` via `marginal_lowBaseLaw_L_eq_forest`!
      rw [marginal_lowBaseLaw_L_eq_forest H mc.piece hroot mc.flip (st.K_comp j)
        (fun z => ⟨(hxD_props z).2.1, (hxD_props z).2.2⟩) fOld] at hstepA
      -- Piece 1: Bound `∏ C, F_C(xD|_C)`!
      have hPiece1 : (∏ C : mc.piece.compsOf D,
            H.walkLaw (mc.piece.restrictSub C.1 (mc.piece.compsOf_isConnectedSub C.2))
              (mc.piece.topVert root (mc.piece.compsOf_isConnectedSub C.2)) mc.flip
              (fun z => xD ⟨z.1, mc.piece.subset_of_mem_compsOf C.2 z.2⟩)) ≤
          K₁ * ((n : ℝ) ^ D.card * H.p ^ (D.card - c))⁻¹ := by
        have hperC : ∀ C : mc.piece.compsOf D,
            H.walkLaw (mc.piece.restrictSub C.1 (mc.piece.compsOf_isConnectedSub C.2))
              (mc.piece.topVert root (mc.piece.compsOf_isConnectedSub C.2)) mc.flip
              (fun z => xD ⟨z.1, mc.piece.subset_of_mem_compsOf C.2 z.2⟩) ≤
            (st.seq.c_hi_ub / st.seq.c_edge_lb) * (1 / st.seq.c_lo_lb) ^ (C.1.card - 1) *
              ((n : ℝ) ^ C.1.card * H.p ^ (C.1.card - 1))⁻¹ := by
          intro C
          let hC := mc.piece.compsOf_isConnectedSub C.2
          let topC := mc.piece.topVert root hC
          unfold PrunedHost.walkLaw
          have hnu_le : H.nuClass (xor (mc.piece.isA topC.1) mc.flip)
                (xD ⟨topC.1, mc.piece.subset_of_mem_compsOf C.2 topC.2⟩) ≤
              (st.seq.c_hi_ub / st.seq.c_edge_lb) / (n : ℝ) := by
            refine le_trans (nuClass_le_inv_n H _ _) ?_
            refine div_le_div_of_nonneg_right ?_ (le_of_lt hn_pos)
            exact div_le_div₀ (le_of_lt hch_pos) (st.seq.c_hi_le j) hce_pos (st.seq.c_edge_ge j)
          have her_card : (Finset.univ.erase topC : Finset C.1).card = C.1.card - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_coe]
          have hprod_le : (∏ z ∈ Finset.univ.erase topC,
                H.transP (xD ⟨((mc.piece.restrictSub C.1 hC).parent topC z).1,
                    mc.piece.subset_of_mem_compsOf C.2 ((mc.piece.restrictSub C.1 hC).parent topC z).2⟩)
                  (xD ⟨z.1, mc.piece.subset_of_mem_compsOf C.2 z.2⟩)) ≤
              (1 / (st.seq.c_lo_lb * H.d)) ^ (C.1.card - 1) := by
            rw [← her_card]
            refine prod_le_pow_card_const _ (fun _ _ => H.transP_nonneg _ _) (fun _ _ => ?_) (by positivity)
            exact le_trans (H.transP_le_inv_deg _ _)
              (one_div_le_one_div_of_le (mul_pos hcl_pos hd_pos)
                (mul_le_mul_of_nonneg_right (st.seq.c_lo_ge j) (le_of_lt hd_pos)))
          have hC_pos : 1 ≤ C.1.card := hC.1.card_pos
          have hd_eq : H.d = (n : ℝ) * H.p := by
            unfold PrunedHost.p
            have hn_ne : ((st.seq.n j : ℝ)) ≠ 0 := ne_of_gt hn_pos
            dsimp only [H, n]
            field_simp [hn_ne]
          have hpow_n : (n : ℝ) ^ C.1.card = (n : ℝ) * (n : ℝ) ^ (C.1.card - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hC_pos]
            rw [pow_succ']
          calc
            _ ≤ ((st.seq.c_hi_ub / st.seq.c_edge_lb) / (n : ℝ)) * (1 / (st.seq.c_lo_lb * H.d)) ^ (C.1.card - 1) :=
                  mul_le_mul hnu_le hprod_le (Finset.prod_nonneg fun _ _ => H.transP_nonneg _ _) (by positivity)
            _ = (st.seq.c_hi_ub / st.seq.c_edge_lb) * (1 / st.seq.c_lo_lb) ^ (C.1.card - 1) *
                  ((n : ℝ) ^ C.1.card * H.p ^ (C.1.card - 1))⁻¹ := by
                  rw [hd_eq, hpow_n]
                  simp only [one_div, mul_inv, mul_pow, inv_pow]
                  ring
        have hprod_le : (∏ C : mc.piece.compsOf D,
              H.walkLaw (mc.piece.restrictSub C.1 (mc.piece.compsOf_isConnectedSub C.2))
                (mc.piece.topVert root (mc.piece.compsOf_isConnectedSub C.2)) mc.flip
                (fun z => xD ⟨z.1, mc.piece.subset_of_mem_compsOf C.2 z.2⟩)) ≤
            ∏ C : mc.piece.compsOf D,
              ((st.seq.c_hi_ub / st.seq.c_edge_lb) * (1 / st.seq.c_lo_lb) ^ (C.1.card - 1) *
                ((n : ℝ) ^ C.1.card * H.p ^ (C.1.card - 1))⁻¹) :=
          prod_le_prod_nonneg Finset.univ (fun C _ => H.walkLaw_nonneg _ _ _ _) (fun C _ => hperC C)
        refine le_trans hprod_le (le_of_eq ?_)
        simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
          Finset.prod_pow_eq_pow_sum, Finset.prod_inv_distrib, hsum_C_card, hsum_C_sub1, K₁, c]
      -- Piece 2: Bound `∏ U, (num_U / den_U) * Q_trial U`!
      have hPiece2 : (∏ U : mc.piece.compsOf (Finset.univ \ D),
            ((∑ xU : U.1 → Fin n,
                H.walkLaw (mc.piece.restrictSub U.1 (mc.piece.compsOf_isConnectedSub U.2))
                    (mc.piece.topVert root (mc.piece.compsOf_isConnectedSub U.2)) mc.flip xU *
                  st.K_comp j U xU (fun z => fOld ⟨z.1, mc.piece.notMem_of_mem_oldComp U.2 z.2⟩) *
                  ∏ y : mc.piece.boundaryExt U.1,
                    H.transP (xU (mc.piece.boundaryNbr (mc.piece.compsOf_isConnectedSub U.2) y))
                      (xD ⟨y.1, mc.piece.boundaryExt_subset_of_oldComp U.2 y.2⟩)) /
              (∏ y : mc.piece.boundaryExt U.1,
                H.nu (xD ⟨y.1, mc.piece.boundaryExt_subset_of_oldComp U.2 y.2⟩))) *
            Q_trial st selY j U (fun z => w z.1) (xD (selY_D U)) (w (selY U).1)) ≤
          K₂ * (H.p ^ (c + s - 1))⁻¹ *
            ∏ U : mc.piece.compsOf (Finset.univ \ D), Q_U U (fun z => w z.1, w (selY U).1) := by
        have hperU : ∀ U : mc.piece.compsOf (Finset.univ \ D),
            ((∑ xU : U.1 → Fin n,
                H.walkLaw (mc.piece.restrictSub U.1 (mc.piece.compsOf_isConnectedSub U.2))
                    (mc.piece.topVert root (mc.piece.compsOf_isConnectedSub U.2)) mc.flip xU *
                  st.K_comp j U xU (fun z => fOld ⟨z.1, mc.piece.notMem_of_mem_oldComp U.2 z.2⟩) *
                  ∏ y : mc.piece.boundaryExt U.1,
                    H.transP (xU (mc.piece.boundaryNbr (mc.piece.compsOf_isConnectedSub U.2) y))
                      (xD ⟨y.1, mc.piece.boundaryExt_subset_of_oldComp U.2 y.2⟩)) /
              (∏ y : mc.piece.boundaryExt U.1,
                H.nu (xD ⟨y.1, mc.piece.boundaryExt_subset_of_oldComp U.2 y.2⟩))) *
              Q_trial st selY j U (fun z => w z.1) (xD (selY_D U)) (w (selY U).1) ≤
            ((st.seq.c_hi_ub / st.seq.c_lo_lb ^ 2) * H.p⁻¹) ^ (mc.piece.boundaryExt U.1).card *
              Q_U U (fun z => w z.1, w (selY U).1) := by
          intro U
          let hU := mc.piece.compsOf_isConnectedSub U.2
          let bCard := (mc.piece.boundaryExt U.1).card
          have hbCard_pos : 1 ≤ bCard := Finset.card_pos.mpr ⟨(selY U).1, (selY U).2⟩
          have hnum_le : (∑ xU : U.1 → Fin n,
                H.walkLaw (mc.piece.restrictSub U.1 hU) (mc.piece.topVert root hU) mc.flip xU *
                  st.K_comp j U xU (fun z => fOld ⟨z.1, mc.piece.notMem_of_mem_oldComp U.2 z.2⟩) *
                  ∏ y : mc.piece.boundaryExt U.1,
                    H.transP (xU (mc.piece.boundaryNbr hU y))
                      (xD ⟨y.1, mc.piece.boundaryExt_subset_of_oldComp U.2 y.2⟩)) ≤
              (1 / (st.seq.c_lo_lb * H.d)) ^ (bCard - 1) *
                marginal (lowBaseLaw H mc.piece st.origin mc.flip D (st.K_comp j))
                  (fun ω => (fun z : U.1 => ω.2 ⟨z.1, mc.piece.notMem_of_mem_oldComp U.2 z.2⟩, ω.1 (selY U).1))
                  (fun z => w z.1, xD (selY_D U)) := by
            rw [marginal_lowBaseLaw_fU_y H mc.piece st.origin root mc.flip hr1 D (st.K_comp j) (st.hK_prob j)
              U (selY U) (fun z => w z.1) (xD (selY_D U)), Finset.mul_sum]
            refine Finset.sum_le_sum fun xU _ => ?_
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (selY U))]
            have her_card : ((Finset.univ : Finset (mc.piece.boundaryExt U.1)).erase (selY U)).card = bCard - 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_coe]
            have hrest_le : (∏ y ∈ (Finset.univ : Finset (mc.piece.boundaryExt U.1)).erase (selY U),
                  H.transP (xU (mc.piece.boundaryNbr hU y))
                    (xD ⟨y.1, mc.piece.boundaryExt_subset_of_oldComp U.2 y.2⟩)) ≤
                (1 / (st.seq.c_lo_lb * H.d)) ^ (bCard - 1) := by
              rw [← her_card]
              refine prod_le_pow_card_const _ (fun _ _ => H.transP_nonneg _ _) (fun _ _ => ?_) (by positivity)
              exact le_trans (H.transP_le_inv_deg _ _)
                (one_div_le_one_div_of_le (mul_pos hcl_pos hd_pos)
                  (mul_le_mul_of_nonneg_right (st.seq.c_lo_ge j) (le_of_lt hd_pos)))
            have hbase_nn : 0 ≤ H.walkLaw (mc.piece.restrictSub U.1 hU) (mc.piece.topVert root hU) mc.flip xU *
                st.K_comp j U xU (fun z => w z.1) *
                H.transP (xU (mc.piece.boundaryNbr hU (selY U))) (xD (selY_D U)) :=
              mul_nonneg (mul_nonneg (H.walkLaw_nonneg _ _ _ _) ((st.hK_prob j U _).1 _)) (H.transP_nonneg _ _)
            have hmul := mul_le_mul_of_nonneg_left hrest_le hbase_nn
            calc
              H.walkLaw (mc.piece.restrictSub U.1 hU) (mc.piece.topVert root hU) mc.flip xU *
                  st.K_comp j U xU (fun z => fOld ⟨z.1, mc.piece.notMem_of_mem_oldComp U.2 z.2⟩) *
                  (H.transP (xU (mc.piece.boundaryNbr hU (selY U))) (xD (selY_D U)) *
                    ∏ y ∈ (Finset.univ : Finset (mc.piece.boundaryExt U.1)).erase (selY U),
                      H.transP (xU (mc.piece.boundaryNbr hU y))
                        (xD ⟨y.1, mc.piece.boundaryExt_subset_of_oldComp U.2 y.2⟩))
                  = (H.walkLaw (mc.piece.restrictSub U.1 hU) (mc.piece.topVert root hU) mc.flip xU *
                      st.K_comp j U xU (fun z => w z.1) *
                      H.transP (xU (mc.piece.boundaryNbr hU (selY U))) (xD (selY_D U))) *
                    ∏ y ∈ (Finset.univ : Finset (mc.piece.boundaryExt U.1)).erase (selY U),
                      H.transP (xU (mc.piece.boundaryNbr hU y))
                        (xD ⟨y.1, mc.piece.boundaryExt_subset_of_oldComp U.2 y.2⟩) := by ring
              _ ≤ (H.walkLaw (mc.piece.restrictSub U.1 hU) (mc.piece.topVert root hU) mc.flip xU *
                    st.K_comp j U xU (fun z => w z.1) *
                    H.transP (xU (mc.piece.boundaryNbr hU (selY U))) (xD (selY_D U))) *
                  (1 / (st.seq.c_lo_lb * H.d)) ^ (bCard - 1) := hmul
              _ = (1 / (st.seq.c_lo_lb * H.d)) ^ (bCard - 1) *
                    (H.walkLaw (mc.piece.restrictSub U.1 hU) (mc.piece.topVert root hU) mc.flip xU *
                      st.K_comp j U xU (fun z => w z.1) *
                      H.transP (xU (mc.piece.boundaryNbr hU (selY U))) (xD (selY_D U))) := by ring
          have hden_ge : ((st.seq.c_lo_lb / st.seq.c_hi_ub) / (n : ℝ)) ^ bCard ≤
              ∏ y : mc.piece.boundaryExt U.1,
                H.nu (xD ⟨y.1, mc.piece.boundaryExt_subset_of_oldComp U.2 y.2⟩) := by
            have hcard_u : (Finset.univ : Finset (mc.piece.boundaryExt U.1)).card = bCard := by
              rw [Finset.card_univ, Fintype.card_coe]
            rw [← hcard_u]
            refine pow_card_const_le_prod _ (by positivity) fun y _ => ?_
            refine le_trans ?_ (nu_ge_of_degH_pos H (hxD_props ⟨y.1, mc.piece.boundaryExt_subset_of_oldComp U.2 y.2⟩).1)
            refine div_le_div_of_nonneg_right ?_ (le_of_lt hn_pos)
            exact div_le_div₀ (le_of_lt H.c_lo_pos) (st.seq.c_lo_ge j) H.c_hi_pos (st.seq.c_hi_le j)
          have hden_pos : 0 < ∏ y : mc.piece.boundaryExt U.1,
              H.nu (xD ⟨y.1, mc.piece.boundaryExt_subset_of_oldComp U.2 y.2⟩) :=
            Finset.prod_pos fun y _ => (hxD_props ⟨y.1, mc.piece.boundaryExt_subset_of_oldComp U.2 y.2⟩).2.1
          have hQtr_nn : 0 ≤ Q_trial st selY j U (fun z => w z.1) (xD (selY_D U)) (w (selY U).1) :=
            condProb_nonneg (st.probSeq.isProb j).1 _ _ _
          have hnumQ_le : (∑ xU : U.1 → Fin n,
                H.walkLaw (mc.piece.restrictSub U.1 hU) (mc.piece.topVert root hU) mc.flip xU *
                  st.K_comp j U xU (fun z => fOld ⟨z.1, mc.piece.notMem_of_mem_oldComp U.2 z.2⟩) *
                  ∏ y : mc.piece.boundaryExt U.1,
                    H.transP (xU (mc.piece.boundaryNbr hU y))
                      (xD ⟨y.1, mc.piece.boundaryExt_subset_of_oldComp U.2 y.2⟩)) *
                Q_trial st selY j U (fun z => w z.1) (xD (selY_D U)) (w (selY U).1) ≤
              (1 / (st.seq.c_lo_lb * H.d)) ^ bCard * Q_U U (fun z => w z.1, w (selY U).1) := by
            have htrial := eq_trial_bound hlam_lt st selY j U (fun z => w z.1) (xD (selY_D U)) (w (selY U).1)
            dsimp only at htrial
            have hswap : marginal (compJointLaw H mc.piece mc.flip U (st.K_comp j U))
                  (fun p => (p.1 (mc.piece.boundaryNbr hU (selY U)), p.2)) (w (selY U).1, fun z => w z.1) =
                Q_U U (fun z => w z.1, w (selY U).1) := by
              unfold Q_U marginal
              refine Finset.sum_congr rfl fun p _ => ?_
              have hiff : (p.1 (mc.piece.boundaryNbr hU (selY U)), p.2) = (w (selY U).1, fun z => w z.1) ↔
                  (p.2, p.1 (mc.piece.boundaryNbr hU (selY U))) = (fun z => w z.1, w (selY U).1) := by
                constructor <;> (intro h; rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Prod.ext h2 h1)
              by_cases h1 : (p.1 (mc.piece.boundaryNbr hU (selY U)), p.2) = (w (selY U).1, fun z => w z.1)
              · simp [h1, hiff.mp h1]
              · simp [h1, mt hiff.mpr h1]
            dsimp only [H, hU] at hswap
            rw [hswap] at htrial
            have hP_le : H.transP (w (selY U).1) (xD (selY_D U)) ≤ 1 / (st.seq.c_lo_lb * H.d) :=
              le_trans (H.transP_le_inv_deg _ _)
                (one_div_le_one_div_of_le (mul_pos hcl_pos hd_pos)
                  (mul_le_mul_of_nonneg_right (st.seq.c_lo_ge j) (le_of_lt hd_pos)))
            calc
              _ ≤ ((1 / (st.seq.c_lo_lb * H.d)) ^ (bCard - 1) *
                    marginal (lowBaseLaw H mc.piece st.origin mc.flip D (st.K_comp j))
                      (fun ω => (fun z : U.1 => ω.2 ⟨z.1, mc.piece.notMem_of_mem_oldComp U.2 z.2⟩, ω.1 (selY U).1))
                      (fun z => w z.1, xD (selY_D U))) *
                  Q_trial st selY j U (fun z => w z.1) (xD (selY_D U)) (w (selY U).1) :=
                    mul_le_mul_of_nonneg_right hnum_le hQtr_nn
              _ = (1 / (st.seq.c_lo_lb * H.d)) ^ (bCard - 1) *
                    (marginal (lowBaseLaw H mc.piece st.origin mc.flip D (st.K_comp j))
                      (fun ω => (fun z : U.1 => ω.2 ⟨z.1, mc.piece.notMem_of_mem_oldComp U.2 z.2⟩, ω.1 (selY U).1))
                      (fun z => w z.1, xD (selY_D U)) *
                    Q_trial st selY j U (fun z => w z.1) (xD (selY_D U)) (w (selY U).1)) := by ring
              _ ≤ (1 / (st.seq.c_lo_lb * H.d)) ^ (bCard - 1) *
                    (Q_U U (fun z => w z.1, w (selY U).1) * H.transP (w (selY U).1) (xD (selY_D U))) :=
                    mul_le_mul_of_nonneg_left htrial (by positivity)
              _ ≤ (1 / (st.seq.c_lo_lb * H.d)) ^ (bCard - 1) *
                    (Q_U U (fun z => w z.1, w (selY U).1) * (1 / (st.seq.c_lo_lb * H.d))) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP_le ((hQU_prob U).1 _)) (by positivity)
              _ = (1 / (st.seq.c_lo_lb * H.d)) ^ bCard * Q_U U (fun z => w z.1, w (selY U).1) := by
                    have hpow_b : (1 / (st.seq.c_lo_lb * H.d)) ^ bCard =
                        (1 / (st.seq.c_lo_lb * H.d)) ^ (bCard - 1) * (1 / (st.seq.c_lo_lb * H.d)) := by
                      conv_lhs => rw [← Nat.sub_add_cancel hbCard_pos]
                      rw [pow_succ]
                    rw [hpow_b]; ring
          have hratio : (1 / (st.seq.c_lo_lb * H.d)) ^ bCard / ((st.seq.c_lo_lb / st.seq.c_hi_ub) / (n : ℝ)) ^ bCard =
              ((st.seq.c_hi_ub / st.seq.c_lo_lb ^ 2) * H.p⁻¹) ^ bCard := by
            rw [← div_pow]
            congr 1
            unfold PrunedHost.p
            dsimp only [H, n]
            field_simp [ne_of_gt hcl_pos, ne_of_gt hch_pos, ne_of_gt hd_pos, ne_of_gt hn_pos]
          rw [div_mul_eq_mul_div]
          calc
            _ ≤ ((1 / (st.seq.c_lo_lb * H.d)) ^ bCard * Q_U U (fun z => w z.1, w (selY U).1)) /
                  ((st.seq.c_lo_lb / st.seq.c_hi_ub) / (n : ℝ)) ^ bCard :=
                  div_le_div₀ (by have := (hQU_prob U).1 (fun z => w z.1, w (selY U).1); positivity)
                    hnumQ_le (by positivity) hden_ge
            _ = ((1 / (st.seq.c_lo_lb * H.d)) ^ bCard / ((st.seq.c_lo_lb / st.seq.c_hi_ub) / (n : ℝ)) ^ bCard) *
                  Q_U U (fun z => w z.1, w (selY U).1) := by ring
            _ = ((st.seq.c_hi_ub / st.seq.c_lo_lb ^ 2) * H.p⁻¹) ^ bCard *
                  Q_U U (fun z => w z.1, w (selY U).1) := by rw [hratio]
        have hprod_le : (∏ U : mc.piece.compsOf (Finset.univ \ D),
              ((∑ xU : U.1 → Fin n,
                  H.walkLaw (mc.piece.restrictSub U.1 (mc.piece.compsOf_isConnectedSub U.2))
                      (mc.piece.topVert root (mc.piece.compsOf_isConnectedSub U.2)) mc.flip xU *
                    st.K_comp j U xU (fun z => fOld ⟨z.1, mc.piece.notMem_of_mem_oldComp U.2 z.2⟩) *
                    ∏ y : mc.piece.boundaryExt U.1,
                      H.transP (xU (mc.piece.boundaryNbr (mc.piece.compsOf_isConnectedSub U.2) y))
                        (xD ⟨y.1, mc.piece.boundaryExt_subset_of_oldComp U.2 y.2⟩)) /
                (∏ y : mc.piece.boundaryExt U.1,
                  H.nu (xD ⟨y.1, mc.piece.boundaryExt_subset_of_oldComp U.2 y.2⟩))) *
              Q_trial st selY j U (fun z => w z.1) (xD (selY_D U)) (w (selY U).1)) ≤
            ∏ U : mc.piece.compsOf (Finset.univ \ D),
              (((st.seq.c_hi_ub / st.seq.c_lo_lb ^ 2) * H.p⁻¹) ^ (mc.piece.boundaryExt U.1).card *
                Q_U U (fun z => w z.1, w (selY U).1)) :=
          prod_le_prod_nonneg Finset.univ (fun U _ => mul_nonneg (div_nonneg
            (Finset.sum_nonneg fun xU _ => mul_nonneg
              (mul_nonneg (H.walkLaw_nonneg _ _ _ _) ((st.hK_prob j U _).1 _))
              (Finset.prod_nonneg fun _ _ => H.transP_nonneg _ _))
            (Finset.prod_nonneg fun _ _ => H.nu_nonneg _))
            (condProb_nonneg (st.probSeq.isProb j).1 _ _ _)) (fun U _ => hperU U)
        refine le_trans hprod_le (le_of_eq ?_)
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum_bdry, mul_pow, inv_pow]
      -- Piece 3: Bound `∏ y : D_ord, H.transP (xD y.1) (w y.1.1)`!
      have hPiece3 : (∏ y : D_ord, H.transP (xD y.1) (w y.1.1)) ≤
          K₃ * (H.p ^ (D.card - s))⁻¹ *
            ∏ y : D_ord, H.nuClass (!(xor (mc.piece.isA y.1.1) mc.flip)) (w y.1.1) := by
        have hperY : ∀ y : D_ord,
            H.transP (xD y.1) (w y.1.1) ≤
              ((st.seq.c_hi_ub / st.seq.c_lo_lb ^ 2) * H.p⁻¹) *
                H.nuClass (!(xor (mc.piece.isA y.1.1) mc.flip)) (w y.1.1) := by
          intro y
          refine le_trans (transP_le_inv_p_mul_nuClass H (hxD_props y.1).2.2 (w y.1.1)) ?_
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (le_of_lt hp_pos)))
            (H.nuClass_nonneg _ _)
          exact div_le_div₀ (le_of_lt hch_pos) (st.seq.c_hi_le j) (sq_pos_of_pos hcl_pos)
            (pow_le_pow_left₀ (le_of_lt hcl_pos) (st.seq.c_lo_ge j) 2)
        have hprod_le : (∏ y : D_ord, H.transP (xD y.1) (w y.1.1)) ≤
            ∏ y : D_ord, (((st.seq.c_hi_ub / st.seq.c_lo_lb ^ 2) * H.p⁻¹) *
              H.nuClass (!(xor (mc.piece.isA y.1.1) mc.flip)) (w y.1.1)) :=
          prod_le_prod_nonneg Finset.univ (fun _ _ => H.transP_nonneg _ _) (fun y _ => hperY y)
        refine le_trans hprod_le (le_of_eq ?_)
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe, hDord_card,
          mul_pow, inv_pow]
      -- Combine Pieces 1, 2, 3 and apply `low_density_subset_ineq`!
      have hcomb : prob (extLaw st selY j) (fun p =>
            A_ext st selY j p ∧ (fun z : D => p.1.1.1 z.1) = xD ∧ W_ext p = w) ≤
          C_pend * ((n : ℝ) ^ D.card * H.p ^ (2 * D.card - 1))⁻¹ * Q w := by
        have h12_nn : 0 ≤ (∏ C : mc.piece.compsOf D,
              H.walkLaw (mc.piece.restrictSub C.1 (mc.piece.compsOf_isConnectedSub C.2))
                (mc.piece.topVert root (mc.piece.compsOf_isConnectedSub C.2)) mc.flip
                (fun z => xD ⟨z.1, mc.piece.subset_of_mem_compsOf C.2 z.2⟩)) *
            (∏ U : mc.piece.compsOf (Finset.univ \ D),
              ((∑ xU : U.1 → Fin n,
                  H.walkLaw (mc.piece.restrictSub U.1 (mc.piece.compsOf_isConnectedSub U.2))
                      (mc.piece.topVert root (mc.piece.compsOf_isConnectedSub U.2)) mc.flip xU *
                    st.K_comp j U xU (fun z => fOld ⟨z.1, mc.piece.notMem_of_mem_oldComp U.2 z.2⟩) *
                    ∏ y : mc.piece.boundaryExt U.1,
                      H.transP (xU (mc.piece.boundaryNbr (mc.piece.compsOf_isConnectedSub U.2) y))
                        (xD ⟨y.1, mc.piece.boundaryExt_subset_of_oldComp U.2 y.2⟩)) /
                (∏ y : mc.piece.boundaryExt U.1,
                  H.nu (xD ⟨y.1, mc.piece.boundaryExt_subset_of_oldComp U.2 y.2⟩))) *
              Q_trial st selY j U (fun z => w z.1) (xD (selY_D U)) (w (selY U).1)) :=
          mul_nonneg (Finset.prod_nonneg fun _ _ => H.walkLaw_nonneg _ _ _ _)
            (Finset.prod_nonneg fun U _ => mul_nonneg (div_nonneg
              (Finset.sum_nonneg fun xU _ => mul_nonneg
                (mul_nonneg (H.walkLaw_nonneg _ _ _ _) ((st.hK_prob j U _).1 _))
                (Finset.prod_nonneg fun _ _ => H.transP_nonneg _ _))
              (Finset.prod_nonneg fun _ _ => H.nu_nonneg _))
              (condProb_nonneg (st.probSeq.isProb j).1 _ _ _))
        have hstepA' : prob (extLaw st selY j) (fun p =>
              A_ext st selY j p ∧ (fun z : D => p.1.1.1 z.1) = xD ∧ W_ext p = w) ≤
            (∏ C : mc.piece.compsOf D,
              H.walkLaw (mc.piece.restrictSub C.1 (mc.piece.compsOf_isConnectedSub C.2))
                (mc.piece.topVert root (mc.piece.compsOf_isConnectedSub C.2)) mc.flip
                (fun z => xD ⟨z.1, mc.piece.subset_of_mem_compsOf C.2 z.2⟩)) *
            (∏ U : mc.piece.compsOf (Finset.univ \ D),
              ((∑ xU : U.1 → Fin n,
                  H.walkLaw (mc.piece.restrictSub U.1 (mc.piece.compsOf_isConnectedSub U.2))
                      (mc.piece.topVert root (mc.piece.compsOf_isConnectedSub U.2)) mc.flip xU *
                    st.K_comp j U xU (fun z => fOld ⟨z.1, mc.piece.notMem_of_mem_oldComp U.2 z.2⟩) *
                    ∏ y : mc.piece.boundaryExt U.1,
                      H.transP (xU (mc.piece.boundaryNbr (mc.piece.compsOf_isConnectedSub U.2) y))
                        (xD ⟨y.1, mc.piece.boundaryExt_subset_of_oldComp U.2 y.2⟩)) /
                (∏ y : mc.piece.boundaryExt U.1,
                  H.nu (xD ⟨y.1, mc.piece.boundaryExt_subset_of_oldComp U.2 y.2⟩))) *
              Q_trial st selY j U (fun z => w z.1) (xD (selY_D U)) (w (selY U).1)) *
            (∏ y : D_ord, H.transP (xD y.1) (w y.1.1)) := by
          refine le_trans hstepA (le_of_eq ?_)
          rw [Finset.prod_mul_distrib]
          ring
        have hexp_eq : (D.card - c) + (c + s - 1) + (D.card - s) = 2 * D.card - 1 := by omega
        have hp_prod : H.p ^ (D.card - c) * H.p ^ (c + s - 1) * H.p ^ (D.card - s) = H.p ^ (2 * D.card - 1) := by
          rw [← pow_add, ← pow_add, hexp_eq]
        refine le_trans hstepA' ?_
        have hmul12 := mul_le_mul hPiece1 hPiece2
          (Finset.prod_nonneg fun U _ => mul_nonneg (div_nonneg
            (Finset.sum_nonneg fun xU _ => mul_nonneg
              (mul_nonneg (H.walkLaw_nonneg _ _ _ _) ((st.hK_prob j U _).1 _))
              (Finset.prod_nonneg fun _ _ => H.transP_nonneg _ _))
            (Finset.prod_nonneg fun _ _ => H.nu_nonneg _))
            (condProb_nonneg (st.probSeq.isProb j).1 _ _ _))
          (by dsimp only [K₁]; positivity)
        have hmul123 := mul_le_mul hmul12 hPiece3 (Finset.prod_nonneg fun _ _ => H.transP_nonneg _ _)
          (by
            have hqU : 0 ≤ ∏ U : mc.piece.compsOf (Finset.univ \ D), Q_U U (fun z => w z.1, w (selY U).1) :=
              Finset.prod_nonneg fun U _ => (hQU_prob U).1 _
            dsimp only [K₁, K₂]; positivity)
        refine le_trans hmul123 (le_of_eq ?_)
        have hinv_eq : ((n : ℝ) ^ D.card * H.p ^ (D.card - c))⁻¹ * (H.p ^ (c + s - 1))⁻¹ * (H.p ^ (D.card - s))⁻¹ =
            ((n : ℝ) ^ D.card * H.p ^ (2 * D.card - 1))⁻¹ := by
          rw [← hp_prod]
          simp only [mul_inv]
          ring
        dsimp only [C_pend, Q]
        calc
          K₁ * ((n : ℝ) ^ D.card * H.p ^ (D.card - c))⁻¹ *
              (K₂ * (H.p ^ (c + s - 1))⁻¹ * ∏ U, Q_U U (fun z => w z.1, w (selY U).1)) *
              (K₃ * (H.p ^ (D.card - s))⁻¹ * ∏ y : D_ord, H.nuClass (!(xor (mc.piece.isA y.1.1) mc.flip)) (w y.1.1))
              = (K₁ * K₂ * K₃) *
                (((n : ℝ) ^ D.card * H.p ^ (D.card - c))⁻¹ * (H.p ^ (c + s - 1))⁻¹ * (H.p ^ (D.card - s))⁻¹) *
                ((∏ U, Q_U U (fun z => w z.1, w (selY U).1)) *
                  ∏ y : D_ord, H.nuClass (!(xor (mc.piece.isA y.1.1) mc.flip)) (w y.1.1)) := by ring
          _ = (K₁ * K₂ * K₃) * ((n : ℝ) ^ D.card * H.p ^ (2 * D.card - 1))⁻¹ *
                ((∏ U, Q_U U (fun z => w z.1, w (selY U).1)) *
                  ∏ y : D_ord, H.nuClass (!(xor (mc.piece.isA y.1.1) mc.flip)) (w y.1.1)) := by rw [hinv_eq]
      -- Finally compare `n^|D| * p^(2|D| - 1) ≥ (H.M lam)^|D|` using `low_density_subset_ineq` and `H.p ≤ 1`!
      have hM_le : H.M lam ^ D.card ≤ (n : ℝ) ^ D.card * H.p ^ (2 * D.card - 1) := by
        unfold PrunedHost.M
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (le_of_lt hn_pos) _)
        have hD_pos : 1 ≤ D.card := Finset.card_pos.mpr ⟨root, hroot⟩
        have hcast : ((2 * D.card - 1 : ℕ) : ℝ) = 2 * (D.card : ℝ) - 1 := by
          have : 1 ≤ 2 * D.card := by omega
          rw [Nat.cast_sub this]; push_cast; ring
        calc
          (H.p ^ lam) ^ D.card = H.p ^ (lam * (D.card : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hp_pos)]
          _ ≤ H.p ^ ((2 * D.card - 1 : ℕ) : ℝ) :=
                Real.rpow_le_rpow_of_exponent_ge hp_pos hp_le1 (hcast ▸ hsubset_ineq)
          _ = H.p ^ (2 * D.card - 1) := Real.rpow_natCast _ _
      have hinv_le : ((n : ℝ) ^ D.card * H.p ^ (2 * D.card - 1))⁻¹ ≤ (H.M lam ^ D.card)⁻¹ :=
        inv_anti₀ (pow_pos (H.M_pos lam) _) hM_le
      exact le_trans hcomb (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hinv_le (le_of_lt hC_pos)) (hQ_prob.1 w))
    · have h0 : prob (extLaw st selY j) (fun p =>
            A_ext st selY j p ∧ (fun z : D => p.1.1.1 z.1) = xD ∧ W_ext p = w) = 0 := by
        unfold prob
        refine Finset.sum_eq_zero fun p _ => ?_
        have hnot : ¬(A_ext st selY j p ∧ (fun z : D => p.1.1.1 z.1) = xD ∧ W_ext p = w) :=
          fun h => hex_pos ⟨p, h⟩
        simp [hnot]
      rw [h0]
      have := H.M_pos lam; have := hQ_prob.1 w; positivity
  -- Conclude `prob (extLaw (φ j)) (A_ext ∧ X_D = g j W_ext) → 0`!
  intro φ hφ g
  have hM_tend : Tendsto (fun j => C_pend * ((st.seq.H (φ j)).M lam ^ D.card)⁻¹) atTop (nhds 0) := by
    have h1 : Tendsto (fun j => (st.seq.H (φ j)).M lam) atTop atTop :=
      st.seq.M_tendsto.comp hφ.tendsto_atTop
    have hD_pos : 0 < D.card := Finset.card_pos.mpr ⟨root, hroot⟩
    have hpow : Tendsto (fun j => (st.seq.H (φ j)).M lam ^ D.card) atTop atTop :=
      (Filter.tendsto_pow_atTop (Nat.ne_of_gt hD_pos)).comp h1
    simpa [mul_zero] using (tendsto_inv_atTop_zero.comp hpow).const_mul C_pend
  have hp_tend : Tendsto (fun j => (st.seq.H (φ j)).p) atTop (nhds 0) :=
    st.seq.p_tendsto.comp hφ.tendsto_atTop
  obtain ⟨j_p, hj_p⟩ := Metric.tendsto_atTop.mp hp_tend 1 zero_lt_one
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hM_tend
    (Filter.Eventually.of_forall fun j => prob_nonneg (extLaw_isProb st selY (φ j)).1 _)
    (Filter.eventually_atTop.mpr ⟨j_p, fun j hj => ?_⟩)
  have hp1 : (st.seq.H (φ j)).p ≤ 1 := by
    have h1 := hj_p j hj
    rw [Real.dist_eq, sub_zero, abs_of_pos (st.seq.H (φ j)).p_pos] at h1
    exact le_of_lt h1
  obtain ⟨Q, hQ_prob, hQ_bound⟩ := hpointwise (φ j) hp1
  rw [← sum_prob_and_eq (extLaw st selY (φ j)) _ (fun p => W_ext p)]
  calc
    ∑ w : Fin mc.m → Fin (st.seq.n (φ j)),
          prob (extLaw st selY (φ j)) (fun p =>
            (A_ext st selY (φ j) p ∧ (fun z : D => p.1.1.1 z.1) = g j (W_ext p)) ∧ W_ext p = w)
        = ∑ w : Fin mc.m → Fin (st.seq.n (φ j)),
            prob (extLaw st selY (φ j)) (fun p =>
              A_ext st selY (φ j) p ∧ (fun z : D => p.1.1.1 z.1) = g j w ∧ W_ext p = w) := by
          refine Finset.sum_congr rfl fun w _ => prob_congr (fun _ => rfl) fun p => ?_
          constructor
          · rintro ⟨⟨hA, hx⟩, hw⟩; exact ⟨hA, by rwa [← hw], hw⟩
          · rintro ⟨hA, hx, hw⟩; exact ⟨⟨hA, by rwa [hw]⟩, hw⟩
    _ ≤ ∑ w : Fin mc.m → Fin (st.seq.n (φ j)),
          C_pend * ((st.seq.H (φ j)).M lam ^ D.card)⁻¹ * Q w :=
          Finset.sum_le_sum fun w _ => hQ_bound (g j w) w
    _ = C_pend * ((st.seq.H (φ j)).M lam ^ D.card)⁻¹ := by
          rw [← Finset.mul_sum, hQ_prob.2, mul_one]

/-! ### Helper 4: Maximal Predicted Subset Extraction (`powers.tex` lines 1820–1829) -/

/-- **Helper 4 (`powers.tex`, lines 1820–1829):**
Extract a strict subset `D' ⊂ D`, a strictly increasing subsequence `φ`, and a positive subevent
`E' ⊆ A_ext ∘ φ` on which every coordinate `z ∉ D'` is diffuse given `L' = (X_{D'}, W_{I \ D'})`. -/
private theorem extract_maximal_predicted_subseq {lam : ℝ} (hlam_lt : lam < 2)
    {mc : MinimalCounterexample lam} {D : Finset (Fin mc.m)} {root : Fin mc.m} (hroot : root ∈ D)
    (st : StageState lam mc D)
    (selY : ∀ U : mc.piece.compsOf (Finset.univ \ D), mc.piece.boundaryExt U.1)
    (hselY_inj : ∀ U₁ U₂, (selY U₁).1 = (selY U₂).1 → U₁ = U₂) :
    ∃ (D' : Finset (Fin mc.m)) (φ : ℕ → ℕ) (E' : ∀ j, (extProbSeq st selY).Ω (φ j) → Prop),
      D' ⊂ D ∧ StrictMono φ ∧
      PositiveEvent ((extProbSeq st selY).subseq φ) E' ∧
      (∀ j p, E' j p → A_ext st selY (φ j) p) ∧
      ∀ z : Fin mc.m, z ∉ D' →
        IsDiffuse ((extProbSeq st selY).subseq φ) E'
          (fun _ p => p.1.1.1 z)
          (fun _ p => (fun w : D' => p.1.1.1 w.1, fun u : {u : Fin mc.m // u ∉ D'} => W_ext p u.1)) := by
  classical
  obtain ⟨c₀, j₀, hc₀, hA_ge⟩ := extProbSeq_A_pos_eventually st selY
  let shift : ℕ → ℕ := fun j => j + j₀
  have hshift : StrictMono shift := fun a b h => Nat.add_lt_add_right h j₀
  let P_pred : Finset (Fin mc.m) → (ℕ → ℕ) → Prop := fun S ψ =>
    ∃ (ε : ℝ) (g : ∀ j, (Fin mc.m → Fin (st.seq.n (shift (ψ j)))) → (S → Fin (st.seq.n (shift (ψ j))))),
      0 < ε ∧ ∀ j, ε ≤ prob (extLaw st selY (shift (ψ j)))
        (fun p => A_ext st selY (shift (ψ j)) p ∧ (fun z : S => p.1.1.1 z.1) = g j (W_ext p))
  have hbase : P_pred ∅ id := by
    refine ⟨c₀, fun j _ z => False.elim (Finset.notMem_empty z.1 z.2), hc₀, fun j => ?_⟩
    have hrew : prob (extLaw st selY (shift j))
          (fun p => A_ext st selY (shift j) p ∧
            (fun z : (∅ : Finset (Fin mc.m)) => p.1.1.1 z.1) =
              fun z => False.elim (Finset.notMem_empty z.1 z.2)) =
        prob (extLaw st selY (shift j)) (A_ext st selY (shift j)) :=
      prob_congr (fun _ => rfl) fun p => by
        simp only [and_iff_left_iff_imp]
        intro _; funext z; exact False.elim (Finset.notMem_empty z.1 z.2)
    dsimp only [id]
    rw [hrew]
    exact hA_ge (shift j) (Nat.le_add_left j₀ j)
  obtain ⟨D', ψ, hψ_mono, ⟨ε', g', hε', hge'⟩, hmax⟩ := exists_maximal_along_subseq P_pred hbase
  let φ : ℕ → ℕ := shift ∘ ψ
  have hφ_mono : StrictMono φ := hshift.comp hψ_mono
  let E' : ∀ j, (extProbSeq st selY).Ω (φ j) → Prop := fun j p =>
    A_ext st selY (φ j) p ∧ (fun z : D' => p.1.1.1 z.1) = g' j (W_ext p)
  -- Step 1: Every `z ∉ D'` is diffuse given `W_ext` on `E'`, by maximality of `D'`!
  have hdiff_W : ∀ z : Fin mc.m, z ∉ D' →
      IsDiffuse ((extProbSeq st selY).subseq φ) E' (fun _ p => p.1.1.1 z) (fun _ p => W_ext p) := by
    intro z hz
    by_contra hnd
    have : ∀ j, Nonempty (Fin (st.seq.n (φ j))) := fun j => ⟨⟨0, (st.seq.H (φ j)).n_pos⟩⟩
    obtain ⟨ρ, ε₂, gz, hρ_mono, hε₂, hge₂⟩ := not_isDiffuse_iff_exists_predictor_subseq.mp hnd
    apply hmax (insert z D') (Finset.ssubset_insert hz) ρ hρ_mono
    refine ⟨ε₂, fun j w x =>
        if hx : x.1 = z then gz j w
        else g' (ρ j) w ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩,
      hε₂, fun j => ?_⟩
    refine le_trans (hge₂ j) (prob_mono (extLaw_isProb st selY (φ (ρ j))).1 fun p ⟨⟨hA, hgD⟩, hgz⟩ => ?_)
    refine ⟨hA, funext fun x => ?_⟩
    by_cases hx : x.1 = z
    · simp only [hx, ↓reduceDIte]; exact hgz
    · simp only [hx, ↓reduceDIte]
      exact congrFun hgD ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩
  -- Step 2: `D' ⊆ D` (no old coordinate `u ∉ D` can lie in `D'`, by Helper 2)!
  have hD'_sub : D' ⊆ D := by
    intro u huD'
    by_contra hu_notD
    have hd_u : IsDiffuse ((extProbSeq st selY).subseq φ) (fun j => A_ext st selY (φ j))
        (fun _ p => p.1.1.1 u) (fun _ p => W_ext p) :=
      (extProbSeq_old_diffuse st selY hu_notD).subseq hφ_mono
    have : ∀ j, Nonempty (Fin (st.seq.n (φ j))) := fun j => ⟨⟨0, (st.seq.H (φ j)).n_pos⟩⟩
    have hnot_d : ¬IsDiffuse ((extProbSeq st selY).subseq φ) (fun j => A_ext st selY (φ j))
        (fun _ p => p.1.1.1 u) (fun _ p => W_ext p) := by
      refine not_isDiffuse_iff_exists_predictor_subseq.mpr ?_
      refine ⟨id, ε', fun j w => g' j w ⟨u, huD'⟩, strictMono_id, hε', fun j => ?_⟩
      refine le_trans (hge' j) (prob_mono (extLaw_isProb st selY (φ j)).1 fun p ⟨hA, hg⟩ => ?_)
      exact ⟨hA, congrFun hg ⟨u, huD'⟩⟩
    exact hnot_d hd_u
  -- Step 3: `D' ≠ D` (by Helper 3, `X_D` cannot be jointly predicted from `W_ext` on `A_ext`)!
  have hD'_ne : D' ≠ D := by
    intro heq
    subst heq
    have htend := extProbSeq_not_jointly_predicted_D hlam_lt hroot st selY hselY_inj φ hφ_mono g'
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend ε' hε'
    have hdist := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (prob_nonneg (extLaw_isProb st selY (φ N)).1 _)] at hdist
    have hN' : ε' ≤ prob (extLaw st selY (φ N))
        (fun p => A_ext st selY (φ N) p ∧ (fun z : D' => p.1.1.1 z.1) = g' N (W_ext p)) := hge' N
    linarith
  have hD'_ssub : D' ⊂ D := Finset.ssubset_iff_subset_ne.mpr ⟨hD'_sub, hD'_ne⟩
  -- Step 4: On `E'`, `L' = (X_{D'}, W_{I \ D'})` is a function of `W_ext`, so diffuseness transfers!
  refine ⟨D', φ, E', hD'_ssub, hφ_mono, ⟨ε', hε', hge'⟩, fun _ _ h => h.1, fun z hz => ?_⟩
  refine (hdiff_W z hz).of_factor (fun j => ⟨fun w => (g' j w, fun u => w u.1), fun p hp => ?_⟩)
  exact Prod.ext hp.2 rfl

/-! ### Helper 5: Marginalization onto New Components & Coin Transfer (`powers.tex` lines 1831–1845) -/

/-- **Helper 5 (`powers.tex`, lines 1831–1845):**
Given `D' ⊂ D` and `E' ⊆ A_ext ∘ φ` from Helper 4, marginalize out `W_{D'}` and all flags onto
new components of `I \ D'` and transfer `E'` via an auxiliary coin to construct `StageState lam mc D'`. -/
private theorem marginalize_and_coin_transfer {lam : ℝ} (hlam_lt : lam < 2)
    {mc : MinimalCounterexample lam} {D D' : Finset (Fin mc.m)} (hD'_sub : D' ⊆ D)
    (st : StageState lam mc D)
    (selY : ∀ U : mc.piece.compsOf (Finset.univ \ D), mc.piece.boundaryExt U.1)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {E' : ∀ j, (extProbSeq st selY).Ω (φ j) → Prop}
    (hE'_pos : PositiveEvent ((extProbSeq st selY).subseq φ) E')
    (hE'_sub : ∀ j p, E' j p → A_ext st selY (φ j) p)
    (hE'_diff : ∀ z : Fin mc.m, z ∉ D' →
      IsDiffuse ((extProbSeq st selY).subseq φ) E'
        (fun _ p => p.1.1.1 z)
        (fun _ p => (fun w : D' => p.1.1.1 w.1, fun u : {u : Fin mc.m // u ∉ D'} => W_ext p u.1))) :
    Nonempty (StageState lam mc D') := by
  classical
  have hS_sub : Finset.univ \ D ⊆ Finset.univ \ D' := by
    intro z hz
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hz ⊢
    exact fun h => hz (hD'_sub h)
  -- For every new component `V ∈ compsOf (I \ D')`, define its contained old components and pending vertices.
  let oldIn : mc.piece.compsOf (Finset.univ \ D') → Finset (mc.piece.compsOf (Finset.univ \ D)) :=
    fun V => Finset.univ.filter (fun U => U.1 ⊆ V.1)
  let pendIn : mc.piece.compsOf (Finset.univ \ D') → Finset D :=
    fun V => Finset.univ.filter (fun y => y.1 ∈ V.1)
  -- Key locality fact (`powers.tex` lines 1834–1836): if `y ∈ pendIn V` is supplied by `U`, then `U ∈ oldIn V`!
  have hsupply_in : ∀ (V : mc.piece.compsOf (Finset.univ \ D')) (y : D),
      y.1 ∈ V.1 → ∀ U : mc.piece.compsOf (Finset.univ \ D),
      supplyComp selY y = some U → U.1 ⊆ V.1 := by
    intro V y hyV U hsup
    have hy_eq : (selY U).1 = y.1 := selY_eq_of_supplyComp_some hsup
    let hU := mc.piece.compsOf_isConnectedSub U.2
    let u := mc.piece.boundaryNbr hU (selY U)
    have hu_adj : mc.piece.tree.Adj u.1 y.1 := hy_eq ▸ mc.piece.boundaryNbr_adj hU (selY U)
    have hu_in_new : u.1 ∈ Finset.univ \ D' := hS_sub (mc.piece.subset_of_mem_compsOf U.2 u.2)
    have hy_in_new : y.1 ∈ Finset.univ \ D' := mc.piece.subset_of_mem_compsOf V.2 hyV
    have hadj_new : (mc.piece.tree.induce ((Finset.univ \ D' : Finset (Fin mc.m)) : Set (Fin mc.m))).Adj
        ⟨y.1, hy_in_new⟩ ⟨u.1, hu_in_new⟩ := mc.piece.tree.symm.symm _ _ hu_adj
    have hreach : (mc.piece.tree.induce ((Finset.univ \ D' : Finset (Fin mc.m)) : Set (Fin mc.m))).Reachable
        ⟨y.1, hy_in_new⟩ ⟨u.1, hu_in_new⟩ :=
      SimpleGraph.Adj.reachable hadj_new
    have hu_in_V : u.1 ∈ V.1 := by
      rw [← mc.piece.compOf_eq_of_mem_compsOf V.2 hyV]
      exact (mc.piece.mem_compOf_iff _).mpr ⟨hy_in_new, hu_in_new, hreach⟩
    have hU_sub_comp : U.1 ⊆ mc.piece.compOf (Finset.univ \ D') u.1 :=
      mc.piece.oldComp_subset_newComp hD'_sub U.2 u.2
    rwa [mc.piece.compOf_eq_of_mem_compsOf V.2 hu_in_V] at hU_sub_comp
  -- Define the flag-marginalized single-label trial kernel `trialMarg`!
  let trialMarg : ∀ j (U : mc.piece.compsOf (Finset.univ \ D)),
      (U.1 → Fin (st.seq.n (φ j))) → Fin (st.seq.n (φ j)) → Fin (st.seq.n (φ j)) → ℝ :=
    fun j U fU b a => ∑ flag : Bool, trialKernel st selY (φ j) U fU b (a, flag)
  have htrialMarg_prob : ∀ j U fU b, IsProb (trialMarg j U fU b) := fun j U fU b => by
    refine ⟨fun a => Finset.sum_nonneg fun flag _ => (trialKernel_isProb st selY (φ j) U fU b).1 _, ?_⟩
    dsimp only [trialMarg]
    rw [← Fintype.sum_prod_type]
    exact (trialKernel_isProb st selY (φ j) U fU b).2
  -- Define per-new-component kernel `K'_comp j V xV wV`!
  let K'_comp : ∀ j (V : mc.piece.compsOf (Finset.univ \ D')),
      (V.1 → Fin (st.seq.n (φ j))) → (V.1 → Fin (st.seq.n (φ j))) → ℝ :=
    fun j V xV wV =>
      (∏ U ∈ (oldIn V).attach,
        st.K_comp (φ j) U.1
          (fun z => xV ⟨z.1, (Finset.mem_filter.mp U.2).2 z.2⟩)
          (fun z => wV ⟨z.1, (Finset.mem_filter.mp U.2).2 z.2⟩)) *
      ∏ y ∈ (pendIn V).attach,
        match hsup : supplyComp selY y.1 with
        | some U =>
            trialMarg j U
              (fun z => wV ⟨z.1, hsupply_in V y.1 (Finset.mem_filter.mp y.2).2 U hsup z.2⟩)
              (xV ⟨y.1.1, (Finset.mem_filter.mp y.2).2⟩)
              (wV ⟨y.1.1, (Finset.mem_filter.mp y.2).2⟩)
        | none =>
            ordLabel (st.seq.H (φ j))
              (xV ⟨y.1.1, (Finset.mem_filter.mp y.2).2⟩)
              (wV ⟨y.1.1, (Finset.mem_filter.mp y.2).2⟩)
  -- Prove `IsProb (K'_comp j V xV)` by splitting `wV` into `(oldIn V)` blocks and `(pendIn V)` vertices!
  have hK'_prob : ∀ j V xV, IsProb (K'_comp j V xV) := by
    intro j V xV
    let eV : (V.1 → Fin (st.seq.n (φ j))) ≃
        (∀ U : {U : mc.piece.compsOf (Finset.univ \ D) // U ∈ oldIn V}, (U.1.1 → Fin (st.seq.n (φ j)))) ×
        ({y : D // y ∈ pendIn V} → Fin (st.seq.n (φ j))) := {
      toFun := fun wV =>
        (fun U z => wV ⟨z.1, (Finset.mem_filter.mp U.2).2 z.2⟩,
         fun y => wV ⟨y.1.1, (Finset.mem_filter.mp y.2).2⟩)
      invFun := fun q z =>
        if hz : z.1 ∈ D then
          q.2 ⟨⟨z.1, hz⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩⟩
        else
          let hzS : z.1 ∈ Finset.univ \ D := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz⟩
          let U : mc.piece.compsOf (Finset.univ \ D) :=
            ⟨mc.piece.compOf (Finset.univ \ D) z.1, mc.piece.compOf_mem_compsOf hzS⟩
          have hUV : U ∈ oldIn V := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hsub := mc.piece.oldComp_subset_newComp hD'_sub U.2 (mc.piece.mem_compOf_self hzS)
            rwa [mc.piece.compOf_eq_of_mem_compsOf V.2 z.2] at hsub
          q.1 ⟨U, hUV⟩ ⟨z.1, mc.piece.mem_compOf_self hzS⟩
      left_inv := fun wV => by
        funext z
        by_cases hz : z.1 ∈ D <;> simp [hz]
      right_inv := fun ⟨q1, q2⟩ => by
        refine Prod.ext (funext fun U => funext fun ⟨z, hz⟩ => ?_) (funext fun y => ?_)
        · have hz_notD : z ∉ D := mc.piece.notMem_of_mem_oldComp U.1.2 hz
          have hzS : z ∈ Finset.univ \ D := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz_notD⟩
          simp only [hz_notD, ↓reduceDIte]
          have hUeq : (⟨mc.piece.compOf (Finset.univ \ D) z, mc.piece.compOf_mem_compsOf hzS⟩ :
              mc.piece.compsOf (Finset.univ \ D)) = U.1 :=
            Subtype.ext (mc.piece.compOf_eq_of_mem_compsOf U.1.2 hz)
          have hUmem : (⟨mc.piece.compOf (Finset.univ \ D) z, mc.piece.compOf_mem_compsOf hzS⟩ :
              mc.piece.compsOf (Finset.univ \ D)) ∈ oldIn V := hUeq.symm ▸ U.2
          have hUeq' : (⟨⟨mc.piece.compOf (Finset.univ \ D) z, mc.piece.compOf_mem_compsOf hzS⟩, hUmem⟩ :
              {U : mc.piece.compsOf (Finset.univ \ D) // U ∈ oldIn V}) = U := Subtype.ext hUeq
          cases hUeq'; rfl
        · simp [y.1.2]
    }
    refine ⟨fun wV => mul_nonneg (Finset.prod_nonneg fun U _ => (st.hK_prob (φ j) U.1 _).1 _)
      (Finset.prod_nonneg fun y _ => by
        split
        · exact (htrialMarg_prob j _ _ _).1 _
        · exact (ordLabel_isProb _ _).1 _), ?_⟩
    rw [← Fintype.sum_equiv eV.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have hrew : ∀ (q1 : ∀ U : {U : mc.piece.compsOf (Finset.univ \ D) // U ∈ oldIn V},
          (U.1.1 → Fin (st.seq.n (φ j))))
        (q2 : {y : D // y ∈ pendIn V} → Fin (st.seq.n (φ j))),
        K'_comp j V xV (eV.symm (q1, q2)) =
          (∏ U : {U : mc.piece.compsOf (Finset.univ \ D) // U ∈ oldIn V},
            st.K_comp (φ j) U.1 (fun z => xV ⟨z.1, (Finset.mem_filter.mp U.2).2 z.2⟩) (q1 U)) *
          ∏ y : {y : D // y ∈ pendIn V},
            match hsup : supplyComp selY y.1 with
            | some U =>
                trialMarg j U
                  (q1 ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsupply_in V y.1 (Finset.mem_filter.mp y.2).2 U hsup⟩⟩)
                  (xV ⟨y.1.1, (Finset.mem_filter.mp y.2).2⟩) (q2 y)
            | none =>
                ordLabel (st.seq.H (φ j)) (xV ⟨y.1.1, (Finset.mem_filter.mp y.2).2⟩) (q2 y) := by
      intro q1 q2
      have hap := eV.apply_symm_apply (q1, q2)
      have h1 := congrArg Prod.fst hap
      have h2 := congrArg Prod.snd hap
      dsimp only [K'_comp]
      congr 1
      · refine Finset.prod_bij (fun U _ => U) (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => h)
          (fun U _ => ⟨U, Finset.mem_attach _ U, rfl⟩) (fun U _ => ?_)
        exact congrArg (st.K_comp (φ j) U.1 _) (congrFun h1 U)
      · refine Finset.prod_bij (fun y _ => y) (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => h)
          (fun y _ => ⟨y, Finset.mem_attach _ y, rfl⟩) (fun y _ => ?_)
        have hy2 : eV.symm (q1, q2) ⟨y.1.1, (Finset.mem_filter.mp y.2).2⟩ = q2 y := congrFun h2 y
        split
        · next U hsup =>
          have hUin : U ∈ oldIn V := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsupply_in V y.1 (Finset.mem_filter.mp y.2).2 U hsup⟩
          have hU1 : (fun z : U.1 => eV.symm (q1, q2) ⟨z.1, (Finset.mem_filter.mp hUin).2 z.2⟩) = q1 ⟨U, hUin⟩ :=
            congrFun h1 ⟨U, hUin⟩
          rw [hy2, hU1]
        · rw [hy2]
    simp_rw [hrew, ← Finset.mul_sum]
    have hsum2 : ∀ (q1 : ∀ U : {U : mc.piece.compsOf (Finset.univ \ D) // U ∈ oldIn V},
          (U.1.1 → Fin (st.seq.n (φ j)))),
        (∑ q2 : {y : D // y ∈ pendIn V} → Fin (st.seq.n (φ j)),
        ∏ y : {y : D // y ∈ pendIn V},
          match hsup : supplyComp selY y.1 with
          | some U =>
              trialMarg j U
                (q1 ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsupply_in V y.1 (Finset.mem_filter.mp y.2).2 U hsup⟩⟩)
                (xV ⟨y.1.1, (Finset.mem_filter.mp y.2).2⟩) (q2 y)
          | none =>
              ordLabel (st.seq.H (φ j)) (xV ⟨y.1.1, (Finset.mem_filter.mp y.2).2⟩) (q2 y)) = 1 := by
      intro q1
      let F : {y : D // y ∈ pendIn V} → Fin (st.seq.n (φ j)) → ℝ := fun y a =>
        match hsup : supplyComp selY y.1 with
        | some U =>
            trialMarg j U
              (q1 ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsupply_in V y.1 (Finset.mem_filter.mp y.2).2 U hsup⟩⟩)
              (xV ⟨y.1.1, (Finset.mem_filter.mp y.2).2⟩) a
        | none =>
            ordLabel (st.seq.H (φ j)) (xV ⟨y.1.1, (Finset.mem_filter.mp y.2).2⟩) a
      change (∑ q2 : {y : D // y ∈ pendIn V} → Fin (st.seq.n (φ j)), ∏ y, F y (q2 y)) = 1
      rw [← Fintype.prod_sum F]
      refine Finset.prod_eq_one fun y _ => ?_
      dsimp only [F]
      split
      · exact (htrialMarg_prob j _ _ _).2
      · exact (ordLabel_isProb _ _).2
    simp_rw [hsum2, mul_one]
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun U _ => (st.hK_prob (φ j) U.1 _).2
  -- Prove `G`-adjacency support of `K'_comp`!
  have hK'_supp : ∀ j V xV wV, (∀ z : V.1, 0 < (st.seq.H (φ j)).degH (xV z)) →
      0 < K'_comp j V xV wV → ∀ z : V.1, (st.seq.H (φ j)).hostG.graph.Adj (xV z) (wV z) := by
    intro j V xV wV hdeg hpos z
    let kterm : {U : mc.piece.compsOf (Finset.univ \ D) // U ∈ oldIn V} → ℝ := fun U =>
      st.K_comp (φ j) U.1
        (fun w => xV ⟨w.1, (Finset.mem_filter.mp U.2).2 w.2⟩)
        (fun w => wV ⟨w.1, (Finset.mem_filter.mp U.2).2 w.2⟩)
    let pterm : {y : D // y ∈ pendIn V} → ℝ := fun y =>
      match hsup : supplyComp selY y.1 with
      | some U =>
          trialMarg j U
            (fun w => wV ⟨w.1, hsupply_in V y.1 (Finset.mem_filter.mp y.2).2 U hsup w.2⟩)
            (xV ⟨y.1.1, (Finset.mem_filter.mp y.2).2⟩)
            (wV ⟨y.1.1, (Finset.mem_filter.mp y.2).2⟩)
      | none =>
          ordLabel (st.seq.H (φ j))
            (xV ⟨y.1.1, (Finset.mem_filter.mp y.2).2⟩)
            (wV ⟨y.1.1, (Finset.mem_filter.mp y.2).2⟩)
    have hkterm_nn : ∀ U, 0 ≤ kterm U := fun U => (st.hK_prob (φ j) U.1 _).1 _
    have hpterm_nn : ∀ y, 0 ≤ pterm y := fun y => by
      dsimp only [pterm]
      split
      · exact (htrialMarg_prob j _ _ _).1 _
      · exact (ordLabel_isProb _ _).1 _
    have hpos' : 0 < (∏ U ∈ (oldIn V).attach, kterm U) * ∏ y ∈ (pendIn V).attach, pterm y := hpos
    have hprod1_pos : 0 < ∏ U ∈ (oldIn V).attach, kterm U := by
      by_contra h0
      have h0' : (∏ U ∈ (oldIn V).attach, kterm U) = 0 :=
        le_antisymm (not_lt.mp h0) (Finset.prod_nonneg fun U _ => hkterm_nn U)
      rw [h0', zero_mul] at hpos'; exact lt_irrefl 0 hpos'
    have hprod2_pos : 0 < ∏ y ∈ (pendIn V).attach, pterm y := by
      by_contra h0
      have h0' : (∏ y ∈ (pendIn V).attach, pterm y) = 0 :=
        le_antisymm (not_lt.mp h0) (Finset.prod_nonneg fun y _ => hpterm_nn y)
      rw [h0', mul_zero] at hpos'; exact lt_irrefl 0 hpos'
    by_cases hzD : z.1 ∈ D
    · let y : {y : D // y ∈ pendIn V} := ⟨⟨z.1, hzD⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩⟩
      have hy_pos : 0 < pterm y := by
        by_contra h0
        have h0' : pterm y = 0 := le_antisymm (not_lt.mp h0) (hpterm_nn y)
        have hp0 := Finset.prod_eq_zero (Finset.mem_attach (pendIn V) y) h0'
        linarith
      dsimp only [pterm] at hy_pos
      split at hy_pos
      · next U hsup =>
        dsimp only [trialMarg] at hy_pos
        have hex_fl : ∃ flag : Bool,
            0 < trialKernel st selY (φ j) U
              (fun w => wV ⟨w.1, hsupply_in V y.1 (Finset.mem_filter.mp y.2).2 U hsup w.2⟩)
              (xV z) (wV z, flag) := by
          by_contra hall
          push Not at hall
          have hsum0 : ∑ flag : Bool, trialKernel st selY (φ j) U
              (fun w => wV ⟨w.1, hsupply_in V y.1 (Finset.mem_filter.mp y.2).2 U hsup w.2⟩)
              (xV z) (wV z, flag) = 0 :=
            Finset.sum_eq_zero fun fl _ =>
              le_antisymm (hall fl) ((trialKernel_isProb st selY (φ j) U _ _).1 _)
          linarith
        rcases hex_fl with ⟨fl, hfl⟩
        exact trialKernel_adj hlam_lt st selY (φ j) U _ (hdeg z) hfl
      · exact ordLabel_adj (st.seq.H (φ j)) (hdeg z) hy_pos
    · have hzS : z.1 ∈ Finset.univ \ D := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzD⟩
      let U : mc.piece.compsOf (Finset.univ \ D) :=
        ⟨mc.piece.compOf (Finset.univ \ D) z.1, mc.piece.compOf_mem_compsOf hzS⟩
      have hUin : U ∈ oldIn V := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hsub := mc.piece.oldComp_subset_newComp hD'_sub U.2 (mc.piece.mem_compOf_self hzS)
        rwa [mc.piece.compOf_eq_of_mem_compsOf V.2 z.2] at hsub
      have hKU_pos : 0 < kterm ⟨U, hUin⟩ := by
        by_contra h0
        have h0' : kterm ⟨U, hUin⟩ = 0 := le_antisymm (not_lt.mp h0) (hkterm_nn ⟨U, hUin⟩)
        have hp0 := Finset.prod_eq_zero (Finset.mem_attach (oldIn V) ⟨U, hUin⟩) h0'
        linarith
      exact st.hK_supp (φ j) U _ _ (fun w => hdeg ⟨w.1, (Finset.mem_filter.mp hUin).2 w.2⟩)
        hKU_pos ⟨z.1, mc.piece.mem_compOf_self hzS⟩
  -- Define projection `proj_new j : Ω_ext (φ j) → (X, W_{I \ D'})` and prove its marginal is `lowBaseLaw D' K'`!
  let proj_new : ∀ j, (extProbSeq st selY).Ω (φ j) →
      (Fin mc.m → Fin (st.seq.n (φ j))) × ({u : Fin mc.m // u ∉ D'} → Fin (st.seq.n (φ j))) :=
    fun _ p => (p.1.1.1, fun u => W_ext p u.1)
  have hmarg_new : ∀ j, marginal (extLaw st selY (φ j)) (proj_new j) =
      lowBaseLaw (st.seq.H (φ j)) mc.piece st.origin mc.flip D' (K'_comp j) := by
    intro j
    funext ⟨x, wNew⟩
    let fOld_of : {u : Fin mc.m // u ∉ D} → Fin (st.seq.n (φ j)) :=
      fun u => wNew ⟨u.1, fun h => u.2 (hD'_sub h)⟩
    let D_keep : Finset D := Finset.univ.filter (fun y => y.1 ∉ D')
    let D_drop : Finset D := Finset.univ.filter (fun y => y.1 ∈ D')
    -- Step 1: Sum out `b_E` of `st.probSeq`, collapsing `x'` to `x` and `f'` to `fOld_of`!
    unfold marginal extLaw
    rw [Fintype.sum_prod_type]
    trans (lowBaseLaw (st.seq.H (φ j)) mc.piece st.origin mc.flip D (st.K_comp (φ j)) (x, fOld_of) *
        ∑ draw : D → Fin (st.seq.n (φ j)) × Bool,
          if ∀ y : D_keep, (draw y.1).1 = wNew ⟨y.1.1, (Finset.mem_filter.mp y.2).2⟩ then
            ∏ y : D, pendKernel st selY (φ j) y (fun z => x z.1) fOld_of (draw y)
          else 0)
    · trans (∑ ω : st.probSeq.Ω (φ j),
          if ω.1 = (x, fOld_of) then
            st.probSeq.law (φ j) ω *
              ∑ draw : D → Fin (st.seq.n (φ j)) × Bool,
                if ∀ y : D_keep, (draw y.1).1 = wNew ⟨y.1.1, (Finset.mem_filter.mp y.2).2⟩ then
                  ∏ y : D, pendKernel st selY (φ j) y (fun z => x z.1) fOld_of (draw y)
                else 0
          else 0)
      · refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases hω1 : ω.1 = (x, fOld_of)
        · have hx : ω.1.1 = x := congrArg Prod.fst hω1
          have hf : ω.1.2 = fOld_of := congrArg Prod.snd hω1
          simp only [hω1, ↓reduceIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun draw _ => ?_
          have hiff : proj_new j (ω, draw) = (x, wNew) ↔
              ∀ y : D_keep, (draw y.1).1 = wNew ⟨y.1.1, (Finset.mem_filter.mp y.2).2⟩ := by
            constructor
            · intro h y
              have h2 := congrFun (congrArg Prod.snd h) ⟨y.1.1, (Finset.mem_filter.mp y.2).2⟩
              simpa [proj_new, W_ext, y.1.2] using h2
            · intro h
              refine Prod.ext hx (funext fun u => ?_)
              by_cases huD : u.1 ∈ D
              · have hmem : (⟨u.1, huD⟩ : D) ∈ D_keep := Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩
                have h1 := h ⟨⟨u.1, huD⟩, hmem⟩
                simpa [proj_new, W_ext, huD] using h1
              · have h1 := congrFun hf ⟨u.1, huD⟩
                simpa [proj_new, W_ext, huD, fOld_of] using h1
          split_ifs with hL hR hR2
          · rfl
          · exact False.elim (hR (hiff.mp hL))
          · exact False.elim (hL (hiff.mpr hR2))
          · simp
        · simp only [hω1, ↓reduceIte]
          refine Finset.sum_eq_zero fun draw _ => ?_
          have hne : proj_new j (ω, draw) ≠ (x, wNew) := by
            intro h
            apply hω1
            have hx_eq : ω.1.1 = x := congrArg Prod.fst h
            refine Prod.ext hx_eq (funext fun u => ?_)
            have h2 := congrFun (congrArg Prod.snd h) ⟨u.1, fun hD' => u.2 (hD'_sub hD')⟩
            simpa [proj_new, W_ext, u.2, fOld_of] using h2
          simp [hne]
      · trans (∑ ω : st.probSeq.Ω (φ j),
            (if ω.1 = (x, fOld_of) then st.probSeq.law (φ j) ω else 0) *
              ∑ draw : D → Fin (st.seq.n (φ j)) × Bool,
                if ∀ y : D_keep, (draw y.1).1 = wNew ⟨y.1.1, (Finset.mem_filter.mp y.2).2⟩ then
                  ∏ y : D, pendKernel st selY (φ j) y (fun z => x z.1) fOld_of (draw y)
                else 0)
        · exact Finset.sum_congr rfl fun ω _ => by split_ifs <;> simp
        · rw [← Finset.sum_mul]
          congr 1
          rw [← congrFun (st.marginal_law_fst (φ j)) (x, fOld_of)]
          unfold marginal
          refine Finset.sum_congr rfl fun ω _ => by by_cases h : ω.1 = (x, fOld_of) <;> simp [h]
    · -- Step 2: Sum out `draw` on `D_drop` (→ `1`) and flags on `D_keep`!
      let eSplit : (D → Fin (st.seq.n (φ j)) × Bool) ≃
          (D_keep → Fin (st.seq.n (φ j)) × Bool) × (D_drop → Fin (st.seq.n (φ j)) × Bool) := {
        toFun := fun draw => (fun y => draw y.1, fun y => draw y.1)
        invFun := fun q y =>
          if hy : y.1 ∈ D' then q.2 ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
          else q.1 ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
        left_inv := fun draw => by funext y; by_cases hy : y.1 ∈ D' <;> simp [hy]
        right_inv := fun ⟨q1, q2⟩ => Prod.ext
          (funext fun y => by simp [(Finset.mem_filter.mp y.2).2])
          (funext fun y => by simp [(Finset.mem_filter.mp y.2).2])
      }
      have hdraw_sum : (∑ draw : D → Fin (st.seq.n (φ j)) × Bool,
            if ∀ y : D_keep, (draw y.1).1 = wNew ⟨y.1.1, (Finset.mem_filter.mp y.2).2⟩ then
              ∏ y : D, pendKernel st selY (φ j) y (fun z => x z.1) fOld_of (draw y)
            else 0) =
          ∏ y : D_keep, ∑ flag : Bool,
            pendKernel st selY (φ j) y.1 (fun z => x z.1) fOld_of
              (wNew ⟨y.1.1, (Finset.mem_filter.mp y.2).2⟩, flag) := by
        rw [← Fintype.sum_equiv eSplit.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
        have hfac : ∀ (q1 : D_keep → Fin (st.seq.n (φ j)) × Bool)
            (q2 : D_drop → Fin (st.seq.n (φ j)) × Bool),
            (∏ y : D, pendKernel st selY (φ j) y (fun z => x z.1) fOld_of (eSplit.symm (q1, q2) y)) =
            (∏ y : D_keep, pendKernel st selY (φ j) y.1 (fun z => x z.1) fOld_of (q1 y)) *
            (∏ y : D_drop, pendKernel st selY (φ j) y.1 (fun z => x z.1) fOld_of (q2 y)) := by
          intro q1 q2
          have hunion : (Finset.univ : Finset D) = D_keep ∪ D_drop := by
            ext y; simp only [D_keep, D_drop, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
            exact (em (y.1 ∈ D')).symm
          have hdisj : Disjoint D_keep D_drop := by
            rw [Finset.disjoint_left]; intro y h1 h2
            exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
          rw [hunion, Finset.prod_union hdisj, ← Finset.prod_coe_sort D_keep, ← Finset.prod_coe_sort D_drop]
          congr 1
          · refine Finset.prod_congr rfl fun y _ => by simp [eSplit, (Finset.mem_filter.mp y.2).2]
          · refine Finset.prod_congr rfl fun y _ => by simp [eSplit, (Finset.mem_filter.mp y.2).2]
        have hcond : ∀ (q1 : D_keep → Fin (st.seq.n (φ j)) × Bool)
            (q2 : D_drop → Fin (st.seq.n (φ j)) × Bool),
            (∀ y : D_keep, (eSplit.symm (q1, q2) y.1).1 = wNew ⟨y.1.1, (Finset.mem_filter.mp y.2).2⟩) ↔
              ∀ y : D_keep, (q1 y).1 = wNew ⟨y.1.1, (Finset.mem_filter.mp y.2).2⟩ := by
          intro q1 q2
          exact forall_congr' fun y => by simp [eSplit, (Finset.mem_filter.mp y.2).2]
        trans (∑ q1 : D_keep → Fin (st.seq.n (φ j)) × Bool,
            if ∀ y : D_keep, (q1 y).1 = wNew ⟨y.1.1, (Finset.mem_filter.mp y.2).2⟩ then
              ∏ y : D_keep, pendKernel st selY (φ j) y.1 (fun z => x z.1) fOld_of (q1 y)
            else 0)
        · refine Finset.sum_congr rfl fun q1 _ => ?_
          split_ifs with h1
          · trans (∑ q2 : D_drop → Fin (st.seq.n (φ j)) × Bool,
                (∏ y : D_keep, pendKernel st selY (φ j) y.1 (fun z => x z.1) fOld_of (q1 y)) *
                (∏ y : D_drop, pendKernel st selY (φ j) y.1 (fun z => x z.1) fOld_of (q2 y)))
            · refine Finset.sum_congr rfl fun q2 _ => ?_
              split_ifs with h2
              · exact hfac q1 q2
              · exact False.elim (h2 ((hcond q1 q2).mpr h1))
            · have hdrop : (∑ q2 : D_drop → Fin (st.seq.n (φ j)) × Bool,
                  ∏ y : D_drop, pendKernel st selY (φ j) y.1 (fun z => x z.1) fOld_of (q2 y)) = 1 := by
                rw [← Fintype.prod_sum (fun (y : D_drop) (af : Fin (st.seq.n (φ j)) × Bool) =>
                  pendKernel st selY (φ j) y.1 (fun z => x z.1) fOld_of af)]
                exact Finset.prod_eq_one fun y _ => (pendKernel_isProb st selY (φ j) y.1 _ _).2
              rw [← Finset.mul_sum, hdrop, mul_one]
          · refine Finset.sum_eq_zero fun q2 _ => ?_
            split_ifs with h2
            · exact False.elim (h1 ((hcond q1 q2).mp h2))
            · rfl
        · rw [Fintype.prod_sum, ← Finset.sum_filter]
          refine Finset.sum_bij (fun q1 _ y => (q1 y).2)
            (fun _ _ => Finset.mem_univ _)
            (fun q1 h1 q2 h2 h => funext fun y =>
              Prod.ext (((Finset.mem_filter.mp h1).2 y).trans ((Finset.mem_filter.mp h2).2 y).symm)
                (congrFun h y))
            (fun fl _ => ⟨fun y => (wNew ⟨y.1.1, (Finset.mem_filter.mp y.2).2⟩, fl y),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩, rfl⟩)
            (fun q1 h1 => Finset.prod_congr rfl fun y _ =>
              congrArg (pendKernel st selY (φ j) y.1 _ _)
                (Prod.ext ((Finset.mem_filter.mp h1).2 y) rfl))
      rw [hdraw_sum]
      -- Step 3: Partition `compsOf (I \ D)` and `D_keep` across new components `V ∈ compsOf (I \ D')`!
      unfold lowBaseLaw
      rw [mul_assoc, Finset.prod_mul_distrib]
      congr 1
      -- Part 3a: `∏ U : compsOf (I \ D), K_comp U = ∏ V, ∏ U ∈ oldIn V, K_comp U`!
      have hpart_old : (∏ U : mc.piece.compsOf (Finset.univ \ D),
            st.K_comp (φ j) U (fun z => x z.1) (fun z => fOld_of ⟨z.1, mc.piece.notMem_of_mem_oldComp U.2 z.2⟩)) =
          ∏ V : mc.piece.compsOf (Finset.univ \ D'),
            ∏ U ∈ (oldIn V).attach,
              st.K_comp (φ j) U.1 (fun z => x z.1)
                (fun z => wNew ⟨z.1, mc.piece.notMem_of_mem_oldComp V.2 ((Finset.mem_filter.mp U.2).2 z.2)⟩) := by
        let mapV : mc.piece.compsOf (Finset.univ \ D) → mc.piece.compsOf (Finset.univ \ D') := fun U =>
          let u₀ := (mc.piece.compsOf_isConnectedSub U.2).1.choose
          let hu₀ : u₀ ∈ U.1 := (mc.piece.compsOf_isConnectedSub U.2).1.choose_spec
          ⟨mc.piece.compOf (Finset.univ \ D') u₀,
            mc.piece.compOf_mem_compsOf (hS_sub (mc.piece.subset_of_mem_compsOf U.2 hu₀))⟩
        have hfib : ∀ V : mc.piece.compsOf (Finset.univ \ D'),
            Finset.univ.filter (fun U => mapV U = V) = oldIn V := by
          intro V
          ext U
          simp only [oldIn, Finset.mem_filter, Finset.mem_univ, true_and]
          let u₀ := (mc.piece.compsOf_isConnectedSub U.2).1.choose
          let hu₀ : u₀ ∈ U.1 := (mc.piece.compsOf_isConnectedSub U.2).1.choose_spec
          have hU_sub_map : U.1 ⊆ (mapV U).1 :=
            mc.piece.oldComp_subset_newComp hD'_sub U.2 hu₀
          constructor
          · rintro rfl; exact hU_sub_map
          · intro hsub
            exact Subtype.ext (mc.piece.compOf_eq_of_mem_compsOf V.2 (hsub hu₀))
        rw [← Finset.prod_fiberwise_of_maps_to (g := mapV) (fun _ _ => Finset.mem_univ _)]
        refine Finset.prod_congr rfl fun V _ => ?_
        rw [hfib V, ← Finset.prod_attach (oldIn V)]
      -- Part 3b: `∏ y : D_keep, ∑ flag, pendKernel = ∏ V, ∏ y ∈ pendIn V, ...`!
      have hpart_pend : (∏ y : D_keep, ∑ flag : Bool,
            pendKernel st selY (φ j) y.1 (fun z => x z.1) fOld_of
              (wNew ⟨y.1.1, (Finset.mem_filter.mp y.2).2⟩, flag)) =
          ∏ V : mc.piece.compsOf (Finset.univ \ D'),
            ∏ y ∈ (pendIn V).attach,
              match hsup : supplyComp selY y.1 with
              | some U =>
                  trialMarg j U
                    (fun z => wNew ⟨z.1, mc.piece.notMem_of_mem_oldComp V.2
                      (hsupply_in V y.1 (Finset.mem_filter.mp y.2).2 U hsup z.2)⟩)
                    (x y.1.1) (wNew ⟨y.1.1, mc.piece.notMem_of_mem_oldComp V.2 (Finset.mem_filter.mp y.2).2⟩)
              | none =>
                  ordLabel (st.seq.H (φ j)) (x y.1.1)
                    (wNew ⟨y.1.1, mc.piece.notMem_of_mem_oldComp V.2 (Finset.mem_filter.mp y.2).2⟩) := by
        let mapV : D_keep → mc.piece.compsOf (Finset.univ \ D') := fun y =>
          let hyS : y.1.1 ∈ Finset.univ \ D' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp y.2).2⟩
          ⟨mc.piece.compOf (Finset.univ \ D') y.1.1, mc.piece.compOf_mem_compsOf hyS⟩
        rw [← Finset.prod_fiberwise_of_maps_to (g := mapV) (fun _ _ => Finset.mem_univ _)]
        refine Finset.prod_congr rfl fun V _ => ?_
        refine Finset.prod_bij
          (fun y hy => ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hV : mapV y = V := (Finset.mem_filter.mp hy).2
            rw [← hV]
            exact mc.piece.mem_compOf_self (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp y.2).2⟩)⟩⟩)
          (fun _ _ => Finset.mem_attach _ _)
          (fun _ _ _ _ h => Subtype.ext (congrArg (Subtype.val : {y : D // y ∈ pendIn V} → D) h))
          (fun y _ =>
            have hy_notD' : y.1.1 ∉ D' := mc.piece.notMem_of_mem_oldComp V.2 (Finset.mem_filter.mp y.2).2
            ⟨⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_notD'⟩⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext (mc.piece.compOf_eq_of_mem_compsOf V.2 (Finset.mem_filter.mp y.2).2)⟩,
              Subtype.ext rfl⟩)
          (fun y _ => by
            dsimp only [pendKernel]
            split <;> split
            · next U₁ h1 U₂ h2 =>
              have hU : U₁ = U₂ := Option.some.inj (h1.symm.trans h2)
              subst hU; rfl
            · next _ h1 h2 => exact False.elim (by rw [h1] at h2; cases h2)
            · next h1 _ h2 => exact False.elim (by rw [h1] at h2; cases h2)
            · rw [Fintype.sum_bool]; simp)
      rw [hpart_old, hpart_pend]
  -- Define the auxiliary-coin acceptance probability `accept' j p' := condProb extLaw E' proj_new p'`!
  let accept' : ∀ j, ((Fin mc.m → Fin (st.seq.n (φ j))) ×
      ({u : Fin mc.m // u ∉ D'} → Fin (st.seq.n (φ j)))) → ℝ :=
    fun j p' => condProb (extLaw st selY (φ j)) (E' j) (proj_new j) p'
  let hacc'_01 : ∀ j p', 0 ≤ accept' j p' ∧ accept' j p' ≤ 1 := fun j p' =>
    ⟨condProb_nonneg (extLaw_isProb st selY (φ j)).1 _ _ _,
     condProb_le_one (extLaw_isProb st selY (φ j)).1 _ _ _⟩
  let seq' : CounterexampleSeq mc := {
    n := fun j => st.seq.n (φ j)
    H := fun j => st.seq.H (φ j)
    no_copy := fun j => st.seq.no_copy (φ j)
    c_lo_lb := st.seq.c_lo_lb
    c_hi_ub := st.seq.c_hi_ub
    c_edge_lb := st.seq.c_edge_lb
    c_G_ub := st.seq.c_G_ub
    c_lo_lb_pos := st.seq.c_lo_lb_pos
    c_hi_ub_pos := st.seq.c_hi_ub_pos
    c_edge_lb_pos := st.seq.c_edge_lb_pos
    c_G_ub_pos := st.seq.c_G_ub_pos
    c_lo_ge := fun j => st.seq.c_lo_ge (φ j)
    c_hi_le := fun j => st.seq.c_hi_le (φ j)
    c_edge_ge := fun j => st.seq.c_edge_ge (φ j)
    c_G_le := fun j => st.seq.c_G_le (φ j)
    C_sub := st.seq.C_sub
    C_sub_pos := st.seq.C_sub_pos
    ratio_sub := fun j => st.seq.ratio_sub (φ j)
    d_tendsto := st.seq.d_tendsto.comp hφ.tendsto_atTop
    p_tendsto := st.seq.p_tendsto.comp hφ.tendsto_atTop
    M_tendsto := st.seq.M_tendsto.comp hφ.tendsto_atTop
  }
  refine ⟨{
    seq := seq'
    origin := st.origin
    K_comp := K'_comp
    hK_prob := hK'_prob
    hK_supp := hK'_supp
    accept := accept'
    hacc_01 := hacc'_01
    pos_mass := ?_
    good_on_event := ?_
    old_diffuse := ?_
  }⟩
  · rcases hE'_pos with ⟨ε', hε', hge'⟩
    refine ⟨ε', hε', fun j => ?_⟩
    have hsum_eq : (∑ p', lowBaseLaw (st.seq.H (φ j)) mc.piece st.origin mc.flip D' (K'_comp j) p' * accept' j p') =
        prob (extLaw st selY (φ j)) (E' j) := by
      rw [← hmarg_new j]
      exact sum_marginal_mul_condProb (extLaw_isProb st selY (φ j)).1 (E' j) (proj_new j)
    rw [hsum_eq]
    exact hge' j
  · intro j p' hpos
    rw [← hmarg_new j] at hpos
    rw [marginal_mul_condProb (extLaw_isProb st selY (φ j)).1 (E' j) (proj_new j) p'] at hpos
    have hex : ∃ q : (extProbSeq st selY).Ω (φ j), E' j q ∧ proj_new j q = p' := by
      by_contra hnone
      push Not at hnone
      have h0 : prob (extLaw st selY (φ j)) (fun q => E' j q ∧ proj_new j q = p') = 0 := by
        unfold prob
        refine Finset.sum_eq_zero fun q _ => ?_
        have hnot : ¬(E' j q ∧ proj_new j q = p') := fun h => hnone q h.1 h.2
        simp [hnot]
      linarith
    rcases hex with ⟨q, hqE, rfl⟩
    have hdist := (hE'_sub j q hqE).2.2.2
    exact ⟨hdist.1, fun u₁ u₂ heq => Subtype.ext (hdist.2.1 heq), fun z u => hdist.2.2 z u.1⟩
  · intro u hu
    have hdiff := hE'_diff u hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff
      (fun j => bestPredSuccess_nonneg
        ((stageProbSeq seq' st.origin K'_comp hK'_prob accept' hacc'_01).isProb j).1 _ _ _) fun j => ?_
    have : Nonempty (Fin (st.seq.n (φ j))) := ⟨⟨0, (st.seq.H (φ j)).n_pos⟩⟩
    have hprob_new := (stageProbSeq seq' st.origin K'_comp hK'_prob accept' hacc'_01).isProb j
    obtain ⟨g, hg⟩ := exists_predictor_eq_bestPredSuccess hprob_new.1
      (fun ω => ω.2 = true) (fun ω => ω.1.1 u) (fun ω => (fun w : D' => ω.1.1 w.1, ω.1.2))
    rw [← hg]
    change prob (stageLaw (lowBaseLaw (st.seq.H (φ j)) mc.piece st.origin mc.flip D' (K'_comp j)) (accept' j))
        (fun ω => ω.2 = true ∧ ω.1.1 u = g (fun w : D' => ω.1.1 w.1, ω.1.2)) ≤
      bestPredSuccess (extLaw st selY (φ j)) (E' j)
        (fun q => q.1.1.1 u) (fun q => (fun w : D' => q.1.1.1 w.1, fun v : {v : Fin mc.m // v ∉ D'} => W_ext q v.1))
    rw [prob_stageLaw_true_and _ _
      (fun (p' : (Fin mc.m → Fin (st.seq.n (φ j))) × ({v : Fin mc.m // v ∉ D'} → Fin (st.seq.n (φ j)))) =>
        p'.1 u = g (fun w : D' => p'.1 w.1, p'.2))]
    have heq_ext : (∑ p' : (Fin mc.m → Fin (st.seq.n (φ j))) × ({v : Fin mc.m // v ∉ D'} → Fin (st.seq.n (φ j))),
          if p'.1 u = g (fun w : D' => p'.1 w.1, p'.2) then
            lowBaseLaw (st.seq.H (φ j)) mc.piece st.origin mc.flip D' (K'_comp j) p' * accept' j p'
          else 0) =
        prob (extLaw st selY (φ j)) (fun q =>
          E' j q ∧ q.1.1.1 u = g (fun w : D' => q.1.1.1 w.1, fun v : {v : Fin mc.m // v ∉ D'} => W_ext q v.1)) := by
      rw [← sum_prob_and_eq (extLaw st selY (φ j)) _ (proj_new j)]
      refine Finset.sum_congr rfl fun p' _ => ?_
      rw [← hmarg_new j, marginal_mul_condProb (extLaw_isProb st selY (φ j)).1 (E' j) (proj_new j) p']
      by_cases hpred : p'.1 u = g (fun w : D' => p'.1 w.1, p'.2)
      · simp only [hpred, ↓reduceIte]
        refine prob_congr (fun _ => rfl) fun q => ?_
        constructor
        · rintro ⟨hE, hp⟩; exact ⟨⟨hE, by rw [← hp] at hpred; exact hpred⟩, hp⟩
        · rintro ⟨⟨hE, _⟩, hp⟩; exact ⟨hE, hp⟩
      · simp only [hpred, ↓reduceIte]
        symm
        unfold prob
        refine Finset.sum_eq_zero fun q _ => ?_
        have hnot : ¬((E' j q ∧ q.1.1.1 u =
            g (fun w : D' => q.1.1.1 w.1, fun v : {v : Fin mc.m // v ∉ D'} => W_ext q v.1)) ∧
            proj_new j q = p') := by
          rintro ⟨⟨_, hq⟩, hp⟩; rw [← hp] at hpred; exact hpred hq
        simp [hnot]
    rw [heq_ext]
    exact prob_predict_le_bestPredSuccess (extLaw_isProb st selY (φ j)).1 (E' j)
      (fun q => q.1.1.1 u) (fun q => (fun w : D' => q.1.1.1 w.1, fun v : {v : Fin mc.m // v ∉ D'} => W_ext q v.1)) g

/-- **Inductive Resampling Step (`powers.tex`, Appendix A):**
From any nonempty pending set `D` with a `StageState lam mc D`, produce a strictly smaller
pending set `D' ⊂ D` with a `StageState lam mc D'`. -/
private theorem stageState_step {lam : ℝ} (hlam_lt : lam < 2)
    {mc : MinimalCounterexample lam} {D : Finset (Fin mc.m)} (hD : D.Nonempty)
    (st : StageState lam mc D) :
    ∃ D' : Finset (Fin mc.m), D' ⊂ D ∧ Nonempty (StageState lam mc D') := by
  let root : Fin mc.m := hD.choose
  have hroot : root ∈ D := hD.choose_spec
  have htwo : ∀ U ∈ mc.piece.compsOf (Finset.univ \ D), mc.piece.HasTwoExtNbrs U :=
    fun U hU => oldComp_hasTwoExtNbrs hlam_lt st ⟨U, hU⟩
  obtain ⟨selY, hselY_inj, _⟩ := mc.piece.exists_distinct_child_selection hroot htwo
  obtain ⟨D', φ, E', hD'_ssub, hφ, hE'_pos, hE'_sub, hE'_diff⟩ :=
    extract_maximal_predicted_subseq hlam_lt hroot st selY hselY_inj
  exact ⟨D', hD'_ssub, marginalize_and_coin_transfer hlam_lt hD'_ssub.subset st selY
    hφ hE'_pos hE'_sub hE'_diff⟩

end StageResampling

/-! ## §A.4 Main Low-Density Theorems (`1 < λ < 2` and `1 ≤ λ_* < 2`) -/

section LowDensityMain

/-- **Appendix A Main Theorem (`powers.tex`, lines 1688–1850):**
There is NO `MinimalCounterexample lam` for any density `1 < lam < 2`. -/
theorem no_minimal_counterexample_low_density (lam : ℝ) (_hlam_gt : 1 < lam) (hlam_lt : lam < 2) :
    IsEmpty (MinimalCounterexample lam) := by
  refine ⟨fun mc => ?_⟩
  have hind : ∀ k : ℕ, ∀ D : Finset (Fin mc.m), D.card ≤ k → StageState lam mc D → False := by
    intro k
    induction k with
    | zero =>
      intro D hcard st
      have hD : D = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      subst hD
      exact stageState_empty_false hlam_lt st
    | succ k ih =>
      intro D hcard st
      by_cases hD : D.Nonempty
      · obtain ⟨D', hssub, ⟨st'⟩⟩ := stageState_step hlam_lt hD st
        have hlt : D'.card < D.card := Finset.card_lt_card hssub
        exact ih D' (by omega) st'
      · rw [Finset.not_nonempty_iff_eq_empty] at hD
        subst hD
        exact stageState_empty_false hlam_lt st
  obtain ⟨st₀⟩ := stageState_univ mc
  exact hind (Finset.univ : Finset (Fin mc.m)).card Finset.univ le_rfl st₀

/-- **Theorem 2 / Extremal Bound for Low-Density Balanced Trees (`1 ≤ λ_* < 2`):**
Every rooted tree `T` with `T.maxDensity < 2` and `EveryNonRootHasRootNeighbour` satisfies both
the `O(n^{2-1/λ_*})` general extremal bound and the prescribed bipartite extremal bound for all `k ≥ 1`. -/
theorem theoremTwoStmt_low_density {V : Type} [Fintype V] [DecidableEq V]
    (T : RootedTree V) (k : ℕ) (hk : 1 ≤ k)
    (hnbr : T.EveryNonRootHasRootNeighbour) (hmax_lt : T.maxDensity < 2) :
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (ex n (T.treePower k).graph : ℝ) ≤ C * (n : ℝ) ^ (2 - 1 / T.maxDensity)) ∧
    (∀ flip : Bool, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (exBipartite n (T.treePower k) flip : ℝ) ≤ C * (n : ℝ) ^ (2 - 1 / T.maxDensity)) :=
  rootedTree_bound_of_no_minimalCounterexample T.one_le_maxDensity
    (fun hgt => no_minimal_counterexample_low_density T.maxDensity hgt hmax_lt) T le_rfl hnbr k hk

end LowDensityMain

end BalancedTreePowers
