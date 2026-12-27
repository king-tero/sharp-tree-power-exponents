import BalancedTreePowers.Defs
import BalancedTreePowers.Prob
import BalancedTreePowers.Numerical
import BalancedTreePowers.Walk
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Option

/-!
# Likelihood Induction and Completion for `q ≥ 3`

Formalization of Sections 6, 7, and 8 of *One root neighbour suffices for powers of balanced trees*
(`powers.tex`):
- Lemma 8 (`lemma_likelihood_bound`): passing the likelihood bound `R_F(c) ≲ M⁻¹ p^{-w(F)} τ^{-β(F)}`
  from descendant subtrees to the parent via strong induction on `|F|`.
- Section 6: probability conventions, paying for a specified first image (`eq:first`), diffusing the
  first image, component of the first position (`eq:fork`), omitted branch Markov reinsertion
  (`eq:price`, `eq:reinsert`), and recovering selected images (`eq:recover`, `eq:total`, `eq:H`).
- Section 7: high-density closure (`q ≥ 4`, including the integer endpoint `q = 4, ε = 1`).
- Section 8: densities `3 ≤ λ < 4` (`q = 3`), including the two-child bound (§8.2), changing a pair
  of labels on the coupled probability space (§8.3), and the remaining one-child bound (§8.4).
- Terminal step at `F = I` (`no_minimal_counterexample_q_ge_3`).

The file depends only on `Defs`, `Prob`, `Numerical`, and `Walk`, bundling the earlier lemmas
(Registration, Pendant test, Posterior bound, Rank/Sorting event, Paired Comparison, and
Distinctness) cleanly in `InductionInputs` for instantiation in `Main.lean`.
-/

namespace BalancedTreePowers

open Finset Filter SimpleGraph

/-! ## Section 1: Tree Combinatorics on `ConnectedPiece` -/

namespace ConnectedPiece

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Prescribed host side of interior position `z` under class orientation `flip`. -/
def hostSide (P : ConnectedPiece I) (flip : Bool) (z : I) : Bool :=
  xor (P.isA z) flip

lemma hostSide_adj (P : ConnectedPiece I) (flip : Bool) {u v : I} (h : P.tree.Adj u v) :
    P.hostSide flip u = !(P.hostSide flip v) := by
  have hne := P.proper h
  unfold hostSide
  cases hu : P.isA u <;> cases hv : P.isA v <;> cases flip <;> simp_all

/-- Neighbour finset of `x` in `P.tree`, realized via `P.children x x` so no extra decidability
instance on `P.tree.Adj` is needed in signatures. -/
noncomputable def nbrs (P : ConnectedPiece I) (x : I) : Finset I :=
  P.children x x

lemma mem_nbrs_iff (P : ConnectedPiece I) (x v : I) :
    v ∈ P.nbrs x ↔ P.tree.Adj x v := by
  unfold nbrs
  rw [P.mem_children_iff]
  unfold IsParent
  rw [SimpleGraph.dist_self, zero_add]
  exact ⟨fun h => h.1, fun h => ⟨h, P.dist_adj h⟩⟩

lemma nbrs_eq_neighborFinset (P : ConnectedPiece I) (x : I) [Fintype (P.tree.neighborSet x)] :
    P.nbrs x = P.tree.neighborFinset x := by
  ext v
  rw [P.mem_nbrs_iff, SimpleGraph.mem_neighborFinset]

lemma card_nbrs_eq_degree (P : ConnectedPiece I) (x : I) [Fintype (P.tree.neighborSet x)] :
    (P.nbrs x).card = P.tree.degree x := by
  rw [P.nbrs_eq_neighborFinset, SimpleGraph.card_neighborFinset_eq_degree]

/-- For `x ≠ origin`, `nbrs x = insert (parent origin x) (children origin x)`. -/
lemma nbrs_eq_insert_parent_children (P : ConnectedPiece I) {origin x : I} (hx : x ≠ origin) :
    P.nbrs x = insert (P.parent origin x) (P.children origin x) := by
  ext v
  simp only [P.mem_nbrs_iff, Finset.mem_insert, P.mem_children_iff, IsParent]
  constructor
  · intro hadj
    rcases P.isTree.dist_eq_dist_add_one_of_adj origin hadj with h1 | h2
    · left
      exact P.eq_parent_of_isParent ⟨P.tree.symm.symm _ _ hadj, h1⟩
    · right
      exact ⟨hadj, h2⟩
  · rintro (rfl | ⟨hadj, _⟩)
    · exact P.tree.symm.symm _ _ (P.parent_adj origin hx)
    · exact hadj

lemma parent_notMem_children (P : ConnectedPiece I) {origin x : I} (hx : x ≠ origin) :
    P.parent origin x ∉ P.children origin x := by
  rw [P.mem_children_iff]
  intro h
  have h1 := P.dist_parent_add_one origin hx
  have h2 := h.2
  omega

lemma children_subset_nbrs (P : ConnectedPiece I) (origin x : I) :
    P.children origin x ⊆ P.nbrs x := fun c hc =>
  (P.mem_nbrs_iff x c).mpr ((P.mem_children_iff origin x c).mp hc).1

lemma walk_take_drop_length_sum {a b c : I} (P : ConnectedPiece I)
    (w : P.tree.Walk a b) (hc : c ∈ w.support) :
    (w.takeUntil c hc).length + (w.dropUntil c hc).length = w.length := by
  have hspec := w.take_spec hc
  have hlen := congrArg Walk.length hspec
  rwa [Walk.length_append] at hlen

lemma parent_mem_downSubtree_of_mem_erase (P : ConnectedPiece I) (origin u : I) {z : I}
    (hz : z ∈ (P.downSubtree origin u).erase u) :
    P.parent origin z ∈ P.downSubtree origin u := by
  rcases Finset.mem_erase.mp hz with ⟨hzu, hz_mem⟩
  have hzo : z ≠ origin := by
    intro h0
    subst h0
    rw [P.mem_downSubtree_iff] at hz_mem
    unfold IsDescendant at hz_mem
    rw [SimpleGraph.dist_self] at hz_mem
    exact hzu ((P.dist_eq_zero_iff z u).mp (by omega))
  rw [P.mem_downSubtree_iff] at hz_mem ⊢
  unfold IsDescendant at hz_mem ⊢
  have hpar := P.isParent_parent origin hzo
  obtain ⟨q0, hq0, _⟩ := P.isTree.existsUnique_path origin u
  obtain ⟨q, hq, _⟩ := P.isTree.existsUnique_path u z
  obtain ⟨qp, hqp, _⟩ := P.isTree.existsUnique_path origin (P.parent origin z)
  have hq0len := P.path_length_eq_dist q0 hq0
  have hqlen := P.path_length_eq_dist q hq
  have hqplen := P.path_length_eq_dist qp hqp
  have hz_not_qp : z ∉ qp.support := by
    intro hmem
    have htake := Walk.length_takeUntil_le_length qp hmem
    have hd := SimpleGraph.dist_le (qp.takeUntil z hmem)
    rw [hqplen] at htake
    have h2 := hpar.2
    omega
  have hqp_concat : (qp.concat hpar.1).IsPath := Walk.IsPath.concat hqp hz_not_qp hpar.1
  have hbp_eq : (q0.append q).bypass = qp.concat hpar.1 :=
    (P.isTree.existsUnique_path origin z).unique (q0.append q).bypass_isPath hqp_concat
  have hp_in_concat : P.parent origin z ∈ (qp.concat hpar.1).support := by
    rw [Walk.support_concat]
    exact List.mem_append_left _ (Walk.end_mem_support qp)
  have hp_in_app : P.parent origin z ∈ (q0.append q).support :=
    Walk.support_bypass_subset_support (q0.append q) (hbp_eq ▸ hp_in_concat)
  have hp_in_or : P.parent origin z ∈ q0.support ∨ P.parent origin z ∈ q.support := by
    rw [Walk.support_append] at hp_in_app
    rcases List.mem_append.mp hp_in_app with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (List.mem_of_mem_tail h2)
  have hduz_pos : 1 ≤ P.tree.dist u z := by
    have hne : P.tree.dist u z ≠ 0 := by rw [ne_eq, P.dist_eq_zero_iff]; exact Ne.symm hzu
    omega
  have hpar2 := hpar.2
  rcases hp_in_or with hp0 | hpq
  · have hsum := P.walk_take_drop_length_sum q0 hp0
    have hd1 := SimpleGraph.dist_le (q0.takeUntil (P.parent origin z) hp0)
    have hd2 := SimpleGraph.dist_le (q0.dropUntil (P.parent origin z) hp0)
    rw [hq0len] at hsum
    have hdp_eq : P.tree.dist (P.parent origin z) u = 0 := by omega
    have hpu : P.parent origin z = u := (P.dist_eq_zero_iff _ _).mp hdp_eq
    rw [hpu, SimpleGraph.dist_self, add_zero]
  · have hsum := P.walk_take_drop_length_sum q hpq
    have hd1 := SimpleGraph.dist_le (q.takeUntil (P.parent origin z) hpq)
    have hd2 := SimpleGraph.dist_le (q.dropUntil (P.parent origin z) hpq)
    rw [hqlen] at hsum
    have htri := P.dist_triangle origin u (P.parent origin z)
    have hdzp : P.tree.dist (P.parent origin z) z = 1 := P.dist_adj hpar.1
    have hd2_ge : 1 ≤ P.tree.dist (P.parent origin z) z := by omega
    omega

/-- Every downward subtree `P.downSubtree origin u` is connected in `P.tree`. -/
lemma downSubtree_isConnectedSub_ind (P : ConnectedPiece I) (origin u : I) :
    P.IsConnectedSub (P.downSubtree origin u) := by
  refine ⟨P.downSubtree_nonempty origin u, ?_⟩
  have : Nonempty (P.downSubtree origin u) := ⟨⟨u, P.self_mem_downSubtree origin u⟩⟩
  refine ⟨fun a b => ?_⟩
  suffices hreach : ∀ v : P.downSubtree origin u,
      (P.tree.induce (P.downSubtree origin u : Set I)).Reachable
        ⟨u, P.self_mem_downSubtree origin u⟩ v by
    exact (hreach a).symm.trans (hreach b)
  intro ⟨v, hv⟩
  suffices h : ∀ k : ℕ, ∀ v : I, (hv : v ∈ P.downSubtree origin u) →
      P.tree.dist u v = k →
      (P.tree.induce (P.downSubtree origin u : Set I)).Reachable
        ⟨u, P.self_mem_downSubtree origin u⟩ ⟨v, hv⟩ by
    exact h (P.tree.dist u v) v hv rfl
  intro k
  induction k with
  | zero =>
    intro v hv hd
    have hvu : u = v := (P.dist_eq_zero_iff u v).mp hd
    subst hvu
    exact SimpleGraph.Reachable.refl _
  | succ k ih =>
    intro v hv hd
    have hvu : v ≠ u := by
      intro h0; subst h0; rw [SimpleGraph.dist_self] at hd; omega
    have hve : v ∈ (P.downSubtree origin u).erase u := Finset.mem_erase.mpr ⟨hvu, hv⟩
    have hp_mem : P.parent origin v ∈ P.downSubtree origin u :=
      P.parent_mem_downSubtree_of_mem_erase origin u hve
    have hvo : v ≠ origin := by
      intro h0; subst h0
      rw [P.mem_downSubtree_iff] at hv
      unfold IsDescendant at hv
      rw [SimpleGraph.dist_self] at hv
      exact hvu ((P.dist_eq_zero_iff v u).mp (by omega))
    have hpar := P.isParent_parent origin hvo
    have hp_dist : P.tree.dist u (P.parent origin v) = k := by
      have hv_d := (P.mem_downSubtree_iff origin u v).mp hv
      have hp_d := (P.mem_downSubtree_iff origin u (P.parent origin v)).mp hp_mem
      unfold IsDescendant at hv_d hp_d
      have h2 := hpar.2
      omega
    have hadj : (P.tree.induce (P.downSubtree origin u : Set I)).Adj
        ⟨P.parent origin v, hp_mem⟩ ⟨v, hv⟩ := hpar.1
    exact (ih (P.parent origin v) hp_mem hp_dist).trans hadj.reachable

lemma self_notMem_biUnion_children_downSubtree (P : ConnectedPiece I) (origin u : I) :
    u ∉ (P.children origin u).biUnion (fun c => P.downSubtree origin c) := by
  simp only [Finset.mem_biUnion, not_exists, not_and]
  intro c hc hu
  rw [P.mem_children_iff] at hc
  rw [P.mem_downSubtree_iff] at hu
  have heq := P.isDescendant_antisymm (P.isDescendant_of_isParent hc) hu
  exact P.tree.ne_of_adj hc.1 heq

lemma downSubtree_sum_eq {M : Type*} [AddCommMonoid M] (P : ConnectedPiece I) (origin u : I)
    (f : I → M) :
    ∑ z ∈ P.downSubtree origin u, f z =
      f u + ∑ c ∈ P.children origin u, ∑ z ∈ P.downSubtree origin c, f z := by
  rw [P.downSubtree_eq_insert_biUnion_children origin u,
    Finset.sum_insert (P.self_notMem_biUnion_children_downSubtree origin u),
    Finset.sum_biUnion]
  intro c₁ hc₁ c₂ hc₂ hne
  exact P.downSubtree_disjoint_children hc₁ hc₂ hne

lemma downSubtree_card_eq (P : ConnectedPiece I) (origin u : I) :
    (P.downSubtree origin u).card =
      1 + ∑ c ∈ P.children origin u, (P.downSubtree origin c).card := by
  simpa using P.downSubtree_sum_eq origin u (fun _ => (1 : ℕ))

lemma wSet_downSubtree_eq (P : ConnectedPiece I) (origin u : I) (lam : ℝ) :
    P.wSet lam (P.downSubtree origin u) =
      P.wVert lam u + ∑ c ∈ P.children origin u, P.wSet lam (P.downSubtree origin c) :=
  P.downSubtree_sum_eq origin u (fun z => P.wVert lam z)

lemma bSet_downSubtree_eq (P : ConnectedPiece I) (origin u : I) (q : ℕ) :
    P.bSet q (P.downSubtree origin u) =
      P.bVert q u + ∑ c ∈ P.children origin u, P.bSet q (P.downSubtree origin c) :=
  P.downSubtree_sum_eq origin u (fun z => P.bVert q z)

/-- Every downward subtree contains a pendant with `q` roots, hence `b(L) ≥ 1` and `β(L) ≥ 1`. -/
lemma one_le_bSet_downSubtree (P : ConnectedPiece I) {q : ℕ} (hq : 3 ≤ q)
    (hpendant : ∀ z : I, P.IsPendant z → P.r z = q) (origin u : I) :
    1 ≤ P.bSet q (P.downSubtree origin u) := by
  obtain ⟨z, hz, hpend⟩ := P.exists_pendant_in_downSubtree origin u
  have hrz : P.r z = q := hpendant z hpend
  have hbz : 1 ≤ P.bVert q z := by
    unfold bVert bVertex
    rw [hrz]
    cases P.isA z
    · simp; omega
    · simp
  have hle : P.bVert q z ≤ P.bSet q (P.downSubtree origin u) :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hz
  omega

lemma one_le_betaSet_downSubtree (P : ConnectedPiece I) {q : ℕ} {h lam : ℝ} (hq : 3 ≤ q)
    (hpendant : ∀ z : I, P.IsPendant z → P.r z = q)
    (hlam : q = 3 → 3 ≤ lam) (origin u : I) :
    1 ≤ P.betaSet q h lam (P.downSubtree origin u) := by
  have hb1 : (1 : ℝ) ≤ (P.bSet q (P.downSubtree origin u) : ℝ) := by
    exact_mod_cast P.one_le_bSet_downSubtree hq hpendant origin u
  unfold betaSet betaVal
  split_ifs with hcond
  · rcases hcond with ⟨hq3, hh_pos⟩
    unfold betaThree
    have hz : 0 ≤ (lam - 3) / h := div_nonneg (by linarith [hlam hq3]) (le_of_lt hh_pos)
    exact le_min hb1 (threeK_ge_one hz)
  · exact hb1

/-- Rerooting across a child edge preserves the downward subtree of that child. -/
lemma downSubtree_reroot_child (P : ConnectedPiece I) {origin x v : I}
    (hv : v ∈ P.children origin x) :
    P.downSubtree x v = P.downSubtree origin v := by
  rw [P.mem_children_iff] at hv
  ext z
  simp only [P.mem_downSubtree_iff]
  unfold IsDescendant
  rw [P.dist_adj hv.1]
  constructor
  · intro hxv
    obtain ⟨q1, hq1, _⟩ := P.isTree.existsUnique_path origin x
    obtain ⟨q2, hq2, _⟩ := P.isTree.existsUnique_path v z
    have hq1len := P.path_length_eq_dist q1 hq1
    have hq2len := P.path_length_eq_dist q2 hq2
    have hq1_cons : (q1.concat hv.1).IsPath := by
      refine Walk.IsPath.concat hq1 ?_ hv.1
      intro hmem
      have htake := Walk.length_takeUntil_le_length q1 hmem
      have hd := SimpleGraph.dist_le (q1.takeUntil v hmem)
      rw [hq1len] at htake
      have := hv.2
      omega
    have hdisj : ∀ w ∈ (q1.concat hv.1).support, w ∈ q2.support → w = v := by
      intro w hw1 hw2
      by_contra hwv
      have hw_q1 : w ∈ q1.support := by
        rw [Walk.support_concat] at hw1
        rcases List.mem_append.mp hw1 with h1 | h2
        · exact h1
        · exact False.elim (hwv (List.mem_singleton.mp h2))
      have hsum1 := P.walk_take_drop_length_sum q1 hw_q1
      have hsum2 := P.walk_take_drop_length_sum q2 hw2
      have d_ow := SimpleGraph.dist_le (q1.takeUntil w hw_q1)
      have d_wx := SimpleGraph.dist_le (q1.dropUntil w hw_q1)
      have d_vw := SimpleGraph.dist_le (q2.takeUntil w hw2)
      have d_wz := SimpleGraph.dist_le (q2.dropUntil w hw2)
      have htri_xw := P.dist_triangle x w z
      rw [P.tree.dist_comm (u := x) (v := w)] at htri_xw
      have htri_ov := P.dist_triangle origin w v
      rw [P.tree.dist_comm (u := w) (v := v)] at htri_ov
      rw [hq1len] at hsum1
      rw [hq2len] at hsum2
      have hv2 := hv.2
      omega
    have happ_path : ((q1.concat hv.1).append q2).IsPath := by
      rw [Walk.isPath_def]
      have hnd1 := hq1_cons.support_nodup
      have hnd2 := hq2.support_nodup
      rw [Walk.support_append, List.nodup_append]
      refine ⟨hnd1, hnd2.sublist (List.tail_sublist _), ?_⟩
      intro w hw1 w' hw2' heq
      subst heq
      have hw2_mem : w ∈ q2.support := List.mem_of_mem_tail hw2'
      have hwv := hdisj w hw1 hw2_mem
      subst hwv
      cases hq2s : q2.support with
      | nil => rw [hq2s] at hw2'; simp at hw2'
      | cons a l =>
        have ha : a = w := by
          have hh := Walk.head_support q2
          have h1 : (a :: l).head (by simp) = w := by
            have := congrArg List.head? hq2s
            rw [List.head?_eq_some_head (Walk.support_ne_nil q2), hh] at this
            simpa using this.symm
          simpa using h1
        rw [hq2s, List.tail_cons] at hw2'
        rw [hq2s, ha, List.nodup_cons] at hnd2
        exact hnd2.1 hw2'
    have hlen := P.path_length_eq_dist _ happ_path
    rw [Walk.length_append, Walk.length_concat, hq1len, hq2len] at hlen
    have hv2 := hv.2
    omega
  · intro hov
    have htri := P.dist_triangle origin x z
    have htri2 := P.dist_triangle x v z
    rw [P.dist_adj hv.1] at htri2
    have hv2 := hv.2
    omega

lemma parent_reroot_child (P : ConnectedPiece I) {origin x v z : I}
    (hv : v ∈ P.children origin x) (hz : z ∈ (P.downSubtree origin v).erase v) :
    P.parent x z = P.parent origin z := by
  rcases Finset.mem_erase.mp hz with ⟨hzv, hz_mem⟩
  have hzo : z ≠ origin := by
    intro h0; subst h0
    rw [P.mem_downSubtree_iff] at hz_mem
    unfold IsDescendant at hz_mem
    rw [SimpleGraph.dist_self] at hz_mem
    exact hzv ((P.dist_eq_zero_iff z v).mp (by omega))
  have hpar := P.isParent_parent origin hzo
  have hp_mem : P.parent origin z ∈ P.downSubtree origin v :=
    P.parent_mem_downSubtree_of_mem_erase origin v (Finset.mem_erase.mpr ⟨hzv, hz_mem⟩)
  have hdz_x := (P.mem_downSubtree_iff x v z).mp ((P.downSubtree_reroot_child hv).symm ▸ hz_mem)
  have hdp_x := (P.mem_downSubtree_iff x v (P.parent origin z)).mp
    ((P.downSubtree_reroot_child hv).symm ▸ hp_mem)
  have hdz_o := (P.mem_downSubtree_iff origin v z).mp hz_mem
  have hdp_o := (P.mem_downSubtree_iff origin v (P.parent origin z)).mp hp_mem
  unfold IsDescendant at hdz_x hdp_x hdz_o hdp_o
  symm
  apply P.eq_parent_of_isParent
  refine ⟨hpar.1, ?_⟩
  have h2 := hpar.2
  omega

/-- Rerooting at `x ≠ origin`, the downward subtree of `parent origin x` is exactly the complement
of `downSubtree origin x`. -/
lemma downSubtree_reroot_parent (P : ConnectedPiece I) {origin x : I} (hx : x ≠ origin) :
    P.downSubtree x (P.parent origin x) = Finset.univ \ P.downSubtree origin x := by
  have hpar := P.isParent_parent origin hx
  have hpx_adj : P.tree.Adj x (P.parent origin x) := P.tree.symm.symm _ _ hpar.1
  ext z
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, P.mem_downSubtree_iff]
  unfold IsDescendant
  rw [P.dist_adj hpx_adj]
  constructor
  · intro h1 h2
    have htri := P.dist_triangle origin (P.parent origin x) z
    have hpar2 := hpar.2
    omega
  · intro hnot
    rcases P.isTree.dist_eq_dist_add_one_of_adj z hpx_adj with h1 | h2
    · rw [P.tree.dist_comm (u := z) (v := x), P.tree.dist_comm (u := z) (v := P.parent origin x)] at h1
      omega
    · exfalso
      rw [P.tree.dist_comm (u := z) (v := x), P.tree.dist_comm (u := z) (v := P.parent origin x)] at h2
      apply hnot
      have hx_child : x ∈ P.children origin (P.parent origin x) :=
        (P.mem_children_iff origin (P.parent origin x) x).mpr hpar
      have hz_in : z ∈ P.downSubtree (P.parent origin x) x := by
        rw [P.mem_downSubtree_iff]
        unfold IsDescendant
        rw [P.dist_adj hpar.1]
        omega
      rw [P.downSubtree_reroot_child hx_child, P.mem_downSubtree_iff] at hz_in
      exact hz_in

/-- Connected component of `u₀` inside `U ⊆ I` in `P.tree`. -/
noncomputable def connComp (P : ConnectedPiece I) (U : Finset I) (u₀ : I) : Finset I := by
  classical
  exact Finset.univ.filter (fun v => ∃ hv : v ∈ U, ∃ hu₀ : u₀ ∈ U,
    (P.tree.induce (U : Set I)).Reachable ⟨u₀, hu₀⟩ ⟨v, hv⟩)

lemma mem_connComp_iff (P : ConnectedPiece I) {U : Finset I} {u₀ : I} (hu₀ : u₀ ∈ U) (v : I) :
    v ∈ P.connComp U u₀ ↔
      ∃ hv : v ∈ U, (P.tree.induce (U : Set I)).Reachable ⟨u₀, hu₀⟩ ⟨v, hv⟩ := by
  classical
  simp only [connComp, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨hv, _, hr⟩ => ⟨hv, hr⟩, fun ⟨hv, hr⟩ => ⟨hv, hu₀, hr⟩⟩

lemma self_mem_connComp (P : ConnectedPiece I) {U : Finset I} {u₀ : I} (hu₀ : u₀ ∈ U) :
    u₀ ∈ P.connComp U u₀ :=
  (P.mem_connComp_iff hu₀ u₀).mpr ⟨hu₀, SimpleGraph.Reachable.refl _⟩

lemma connComp_subset (P : ConnectedPiece I) {U : Finset I} {u₀ : I} (hu₀ : u₀ ∈ U) :
    P.connComp U u₀ ⊆ U := fun v hv => ((P.mem_connComp_iff hu₀ v).mp hv).1

lemma connComp_isConnectedSub (P : ConnectedPiece I) {U : Finset I} {u₀ : I} (hu₀ : u₀ ∈ U) :
    P.IsConnectedSub (P.connComp U u₀) := by
  refine ⟨⟨u₀, P.self_mem_connComp hu₀⟩, ?_⟩
  have : Nonempty (P.connComp U u₀) := ⟨⟨u₀, P.self_mem_connComp hu₀⟩⟩
  refine ⟨fun a b => ?_⟩
  suffices h : ∀ v : P.connComp U u₀,
      (P.tree.induce (P.connComp U u₀ : Set I)).Reachable ⟨u₀, P.self_mem_connComp hu₀⟩ v by
    exact (h a).symm.trans (h b)
  intro ⟨v, hv⟩
  obtain ⟨hvU, ⟨w⟩⟩ := (P.mem_connComp_iff hu₀ v).mp hv
  have hlift : ∀ (a b : U) (p : (P.tree.induce (U : Set I)).Walk a b),
      (ha : a.1 ∈ P.connComp U u₀) →
      ∃ hb : b.1 ∈ P.connComp U u₀,
        (P.tree.induce (P.connComp U u₀ : Set I)).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
    intro a b p
    induction p with
    | nil => intro ha; exact ⟨ha, SimpleGraph.Reachable.refl _⟩
    | @cons a₁ a₂ b₁ h12 p' ih' =>
      intro ha₁
      have ha₁_r := ((P.mem_connComp_iff hu₀ a₁.1).mp ha₁).2
      have ha₂ : a₂.1 ∈ P.connComp U u₀ :=
        (P.mem_connComp_iff hu₀ a₂.1).mpr ⟨a₂.2, ha₁_r.trans h12.reachable⟩
      obtain ⟨hb₁, hr'⟩ := ih' ha₂
      have hadj : (P.tree.induce (P.connComp U u₀ : Set I)).Adj ⟨a₁.1, ha₁⟩ ⟨a₂.1, ha₂⟩ := h12
      exact ⟨hb₁, hadj.reachable.trans hr'⟩
  obtain ⟨_, hr⟩ := hlift ⟨u₀, hu₀⟩ ⟨v, hvU⟩ w (P.self_mem_connComp hu₀)
  exact hr

lemma adj_mem_connComp_of_mem_U (P : ConnectedPiece I) {U : Finset I} {u₀ : I} (hu₀ : u₀ ∈ U)
    {x w : I} (hx : x ∈ P.connComp U u₀) (hadj : P.tree.Adj x w) (hwU : w ∈ U) :
    w ∈ P.connComp U u₀ := by
  obtain ⟨hxU, hreach⟩ := (P.mem_connComp_iff hu₀ x).mp hx
  have hadjU : (P.tree.induce (U : Set I)).Adj ⟨x, hxU⟩ ⟨w, hwU⟩ := hadj
  exact (P.mem_connComp_iff hu₀ w).mpr ⟨hwU, hreach.trans hadjU.reachable⟩

/-- If `V = P.connComp (F \ S) u_F` inside `F = P.downSubtree origin u_F`, then for every
`x ∈ V` with `x ≠ u_F`, its parent `P.parent origin x` ALSO lies in `V` (`powers.tex`, §6.3). -/
lemma parent_mem_connComp_of_ne (P : ConnectedPiece I) (origin u_F : I) {S : Finset I}
    (huF : u_F ∈ P.downSubtree origin u_F \ S) {x : I}
    (hxV : x ∈ P.connComp (P.downSubtree origin u_F \ S) u_F) (hne : x ≠ u_F) :
    P.parent origin x ∈ P.connComp (P.downSubtree origin u_F \ S) u_F := by
  set U := P.downSubtree origin u_F \ S
  set V := P.connComp U u_F
  have hVconn := P.connComp_isConnectedSub huF
  have hxF : x ∈ P.downSubtree origin u_F := (Finset.mem_sdiff.mp (P.connComp_subset huF hxV)).1
  have hxo : x ≠ origin := by
    intro h0; subst h0
    rw [P.mem_downSubtree_iff] at hxF
    unfold IsDescendant at hxF
    rw [SimpleGraph.dist_self] at hxF
    exact hne ((P.dist_eq_zero_iff x u_F).mp (by omega))
  have hpar := P.isParent_parent origin hxo
  have hpF : P.parent origin x ∈ P.downSubtree origin u_F :=
    P.parent_mem_downSubtree_of_mem_erase origin u_F (Finset.mem_erase.mpr ⟨hne, hxF⟩)
  obtain ⟨w_ind⟩ := hVconn.2 ⟨u_F, P.self_mem_connComp huF⟩ ⟨x, hxV⟩
  let w_tree : P.tree.Walk u_F x := w_ind.map (SimpleGraph.Embedding.induce (V : Set I)).toHom
  let p_tree := w_tree.bypass
  have hp_path : p_tree.IsPath := w_tree.bypass_isPath
  have hp_supp : ∀ z ∈ p_tree.support, z ∈ V := by
    intro z hz
    have hz' : z ∈ w_tree.support := Walk.support_bypass_subset_support w_tree hz
    have hmap : w_tree.support = w_ind.support.map (SimpleGraph.Embedding.induce (V : Set I)).toHom :=
      Walk.support_map _ _
    rw [hmap] at hz'
    rcases List.mem_map.mp hz' with ⟨⟨v, hv⟩, _, rfl⟩
    exact hv
  obtain ⟨q_up, hq_up, _⟩ := P.isTree.existsUnique_path u_F (P.parent origin x)
  have hqup_len := P.path_length_eq_dist q_up hq_up
  have hx_not_qup : x ∉ q_up.support := by
    intro hmem
    have htake := Walk.length_takeUntil_le_length q_up hmem
    have hd := SimpleGraph.dist_le (q_up.takeUntil x hmem)
    rw [hqup_len] at htake
    have hx_d := (P.mem_downSubtree_iff origin u_F x).mp hxF
    have hp_d := (P.mem_downSubtree_iff origin u_F (P.parent origin x)).mp hpF
    unfold IsDescendant at hx_d hp_d
    have h2 := hpar.2
    omega
  have hq_concat : (q_up.concat hpar.1).IsPath := Walk.IsPath.concat hq_up hx_not_qup hpar.1
  have heq_path := (P.isTree.existsUnique_path u_F x).unique hp_path hq_concat
  apply hp_supp
  rw [heq_path, Walk.support_concat]
  exact List.mem_append_left _ (Walk.end_mem_support q_up)

/-- Section 7.1 structural counting lemma on any downward subtree `L` starting in `B`
(`powers.tex`, lines 1452–1455): every `A`-position with `< q` roots has a distinct child in `B`
inside `L \ {y}`, giving `#(A-low) + 1 ≤ #(B)`. -/
lemma downSubtree_structural_count (P : ConnectedPiece I) {q : ℕ}
    (hpendant : ∀ z : I, P.IsPendant z → P.r z = q)
    (origin y : I) (hyB : P.isA y = false) :
    ((P.downSubtree origin y).filter (fun z => P.isA z = true ∧ P.r z ≠ q)).card + 1 ≤
      ((P.downSubtree origin y).filter (fun z => P.isA z = false)).card := by
  classical
  set L := P.downSubtree origin y
  set Alow := L.filter (fun z => P.isA z = true ∧ P.r z ≠ q)
  set Bset := L.filter (fun z => P.isA z = false)
  have hy_mem : y ∈ Bset := Finset.mem_filter.mpr ⟨P.self_mem_downSubtree origin y, hyB⟩
  have hchild : ∀ z : I, z ∈ Alow → ∃ c ∈ P.children origin z, c ∈ Bset.erase y := by
    intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hzL, hzA, hrz⟩
    have hnot_pend : ¬P.IsPendant z := fun hp => hrz (hpendant z hp)
    unfold IsPendant at hnot_pend
    have hdeg2 : 2 ≤ P.tree.degree z := by omega
    rw [← P.card_nbrs_eq_degree] at hdeg2
    have hzy : z ≠ y := by intro h; subst h; rw [hyB] at hzA; cases hzA
    have hzo : z ≠ origin := by
      intro h; subst h
      rw [P.mem_downSubtree_iff] at hzL
      unfold IsDescendant at hzL
      rw [SimpleGraph.dist_self] at hzL
      exact hzy ((P.dist_eq_zero_iff z y).mp (by omega))
    have hnb_eq := P.nbrs_eq_insert_parent_children hzo
    have hcard_c : 1 ≤ (P.children origin z).card := by
      rw [hnb_eq, Finset.card_insert_of_notMem (P.parent_notMem_children hzo)] at hdeg2
      omega
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < (P.children origin z).card)
    have hc_par := (P.mem_children_iff origin z c).mp hc
    refine ⟨c, hc, Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩⟩
    · intro hcy
      subst hcy
      rw [P.mem_downSubtree_iff] at hzL
      unfold IsDescendant at hzL
      have h2 := hc_par.2
      omega
    · rw [P.mem_downSubtree_iff] at hzL ⊢
      exact P.isDescendant_trans hzL (P.isDescendant_of_isParent hc_par)
    · have hne := P.proper hc_par.1
      rw [hzA] at hne
      cases hcA : P.isA c <;> simp_all
  let f : I → I := fun z => if hz : z ∈ Alow then (hchild z hz).choose else y
  have hf : ∀ z ∈ Alow, f z ∈ P.children origin z ∧ f z ∈ Bset.erase y := fun z hz => by
    dsimp only [f]; simp only [hz, ↓reduceDIte]; exact (hchild z hz).choose_spec
  have hinj : Set.InjOn f (Alow : Set I) := by
    intro z₁ hz₁ z₂ hz₂ heq
    have h1 := (P.mem_children_iff origin z₁ (f z₁)).mp (hf z₁ hz₁).1
    have h2 := (P.mem_children_iff origin z₂ (f z₂)).mp (hf z₂ hz₂).1
    rw [P.eq_parent_of_isParent h1, heq, ← P.eq_parent_of_isParent h2]
  have hmaps : Set.MapsTo f (Alow : Set I) ((Bset.erase y : Finset I) : Set I) :=
    fun z hz => (hf z hz).2
  have hle : Alow.card ≤ (Bset.erase y).card := Finset.card_le_card_of_injOn f hmaps hinj
  have hcard_er : (Bset.erase y).card + 1 = Bset.card := Finset.card_erase_add_one hy_mem
  omega

/-- Section 8.3 tree geometry: if `x' ∈ downSubtree origin x` with `x' ≠ x`, and `y ∈ children origin x`,
then `y` cannot lie in the downward subtree of any child of `x'`. -/
lemma child_notMem_descendant_of_ne (P : ConnectedPiece I) {origin x x' y c : I}
    (hx' : x' ∈ P.downSubtree origin x) (hne : x' ≠ x)
    (hy : y ∈ P.children origin x) (hc : c ∈ P.children origin x') :
    y ∉ P.downSubtree origin c := by
  intro hyc
  rw [P.mem_downSubtree_iff] at hx' hyc
  rw [P.mem_children_iff] at hy hc
  unfold IsDescendant at hx' hyc
  have h1 := hy.2
  have h2 := hc.2
  have hdx : 1 ≤ P.tree.dist x x' := by
    have h0 : P.tree.dist x x' ≠ 0 := by rw [ne_eq, P.dist_eq_zero_iff]; exact Ne.symm hne
    omega
  omega

/-- Section 8.3 tree geometry: if `x' ∈ downSubtree origin x`, `x' ≠ x`, `y ∈ children origin x`,
and `x' ∉ downSubtree origin y`, then `y ∉ downSubtree origin x'` and `parent origin x' ≠ y`. -/
lemma notMem_downSubtree_and_parent_ne (P : ConnectedPiece I) {origin x x' y : I}
    (hx' : x' ∈ P.downSubtree origin x) (hne : x' ≠ x)
    (hy : y ∈ P.children origin x) (hx'notJ : x' ∉ P.downSubtree origin y) :
    y ∉ P.downSubtree origin x' ∧ P.parent origin x' ≠ y := by
  constructor
  · intro hyx'
    by_cases heq : y = x'
    · subst heq; exact hx'notJ (P.self_mem_downSubtree origin y)
    · obtain ⟨c, hc, hyc⟩ := P.exists_child_of_mem_downSubtree_ne hyx' heq
      exact P.child_notMem_descendant_of_ne hx' hne hy hc hyc
  · intro hpar
    have hx'o : x' ≠ origin := by
      intro h0; subst h0
      rw [P.mem_downSubtree_iff] at hx'
      unfold IsDescendant at hx'
      rw [SimpleGraph.dist_self] at hx'
      exact hne ((P.dist_eq_zero_iff x' x).mp (by omega))
    have hisp := P.isParent_parent origin hx'o
    rw [hpar] at hisp
    exact hx'notJ ((P.mem_downSubtree_iff origin y x').mpr (P.isDescendant_of_isParent hisp))

end ConnectedPiece

/-! ## Section 2: Probability, Subsequence, and Asymptotic Helpers -/

section ProbHelpers

/-- Partitioning a `PositiveEvent` by a finite-valued function preserves positivity on some fiber
along a strictly increasing subsequence. -/
theorem exists_positive_subevent_of_finite_partition
    {S : ProbSeq} {E : ∀ j, S.Ω j → Prop} (hE : PositiveEvent S E)
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ∀ j, S.Ω j → ι) :
    ∃ (i₀ : ι) (φ : ℕ → ℕ), StrictMono φ ∧
      PositiveEvent (S.subseq φ) (fun j ω => E (φ j) ω ∧ f (φ j) ω = i₀) := by
  rcases hE with ⟨ε, hε, hbound⟩
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hex : ∀ j, ∃ i : ι, ε / (Fintype.card ι : ℝ) ≤ prob (S.law j) (fun ω => E j ω ∧ f j ω = i) := by
    intro j
    by_contra hnot
    push Not at hnot
    have hsum_lt : ∑ i : ι, prob (S.law j) (fun ω => E j ω ∧ f j ω = i) <
        ∑ _i : ι, ε / (Fintype.card ι : ℝ) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hnot i)
    rw [sum_prob_and_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_div_cancel₀ _ (ne_of_gt hcard_pos)] at hsum_lt
    linarith [hbound j]
  choose c hc using hex
  obtain ⟨i₀, φ, hφ, hci⟩ := subseq_of_finite_choice c
  refine ⟨i₀, φ, hφ, ε / (Fintype.card ι : ℝ), div_pos hε hcard_pos, fun j => ?_⟩
  dsimp only [ProbSeq.subseq]
  rw [← hci j]
  exact hc (φ j)

/-- Removing an `o(1)` bad event from a `PositiveEvent` leaves a `PositiveEvent` along a tail
subsequence `j ↦ j + j₀`. -/
lemma PositiveEvent.inter_compl_tendsto_zero {S : ProbSeq} {E B : ∀ j, S.Ω j → Prop}
    (hE : PositiveEvent S E)
    (hB : Tendsto (fun j => prob (S.law j) (B j)) atTop (nhds 0)) :
    ∃ j₀ : ℕ, PositiveEvent (S.subseq (fun j => j + j₀))
      (fun j ω => E (j + j₀) ω ∧ ¬B (j + j₀) ω) := by
  rcases hE with ⟨ε, hε, hbound⟩
  rw [Metric.tendsto_atTop] at hB
  obtain ⟨j₀, hj₀⟩ := hB (ε / 2) (by linarith)
  refine ⟨j₀, ε / 2, by linarith, fun j => ?_⟩
  change ε / 2 ≤ prob (S.law (j + j₀)) (fun ω => E (j + j₀) ω ∧ ¬B (j + j₀) ω)
  have h1 := hj₀ (j + j₀) (Nat.le_add_left j₀ j)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (prob_nonneg (S.isProb _).1 _)] at h1
  rw [← prob_le_prob_and_add_prob_and_not (S.law (j + j₀)) (E (j + j₀)) (fun ω => ¬B (j + j₀) ω)]
  have hnot : prob (S.law (j + j₀)) (fun ω => E (j + j₀) ω ∧ ¬¬B (j + j₀) ω) ≤
      prob (S.law (j + j₀)) (B (j + j₀)) :=
    prob_mono (S.isProb _).1 (fun _ h => not_not.mp h.2)
  linarith [hbound (j + j₀)]

/-- Removing a single `HoldsOutsideSmallLoss` exception from a `PositiveEvent` leaves a
`PositiveEvent` along a tail shift `j ↦ j + j₀`. -/
lemma PositiveEvent.inter_holdsOutsideSmallLoss {S : ProbSeq} {E : ∀ j, S.Ω j → Prop}
    {P : ℝ → ∀ j, S.Ω j → Prop}
    (hE : PositiveEvent S E) (hP : HoldsOutsideSmallLoss S E P) :
    ∃ (C : ℝ) (j₀ : ℕ), 0 < C ∧
      PositiveEvent (S.subseq (fun j => j + j₀))
        (fun j ω => E (j + j₀) ω ∧ P C (j + j₀) ω) := by
  rcases hE with ⟨ε, hε, hbound⟩
  obtain ⟨C, hC, j₀, hj₀⟩ := hP (ε / 2) (by linarith)
  refine ⟨C, j₀, hC, ε / 2, by linarith, fun j => ?_⟩
  change ε / 2 ≤ prob (S.law (j + j₀)) (fun ω => E (j + j₀) ω ∧ P C (j + j₀) ω)
  have h1 := hj₀ (j + j₀) (Nat.le_add_left j₀ j)
  rw [← prob_le_prob_and_add_prob_and_not (S.law (j + j₀)) (E (j + j₀)) (P C (j + j₀))]
  linarith [hbound (j + j₀)]

/-- Imposing a finite family of `HoldsOutsideSmallLoss` properties simultaneously on a
`PositiveEvent` preserves positivity with uniform constants along a tail shift. -/
lemma PositiveEvent.inter_finset_holdsOutsideSmallLoss {ι : Type*} (s : Finset ι)
    {S : ProbSeq} {E : ∀ j, S.Ω j → Prop}
    {P : ι → ℝ → ∀ j, S.Ω j → Prop}
    (hE : PositiveEvent S E) (hP : ∀ i ∈ s, HoldsOutsideSmallLoss S E (P i)) :
    ∃ (C : ι → ℝ) (j₀ : ℕ), (∀ i ∈ s, 0 < C i) ∧
      PositiveEvent (S.subseq (fun j => j + j₀))
        (fun j ω => E (j + j₀) ω ∧ ∀ i ∈ s, P i (C i) (j + j₀) ω) := by
  classical
  rcases hE with ⟨ε, hε, hbound⟩
  by_cases hs : s.Nonempty
  · have hscard : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
    have hη : 0 < ε / (2 * (s.card : ℝ)) := div_pos hε (by positivity)
    have hchoose : ∀ i : ι, ∃ (c : ℝ) (j₀ : ℕ),
        (i ∈ s → 0 < c ∧ ∀ j ≥ j₀, prob (S.law j) (fun ω => E j ω ∧ ¬P i c j ω) ≤ ε / (2 * (s.card : ℝ))) := by
      intro i
      by_cases hi : i ∈ s
      · obtain ⟨c, hc, j₀, hj₀⟩ := hP i hi (ε / (2 * (s.card : ℝ))) hη
        exact ⟨c, j₀, fun _ => ⟨hc, hj₀⟩⟩
      · exact ⟨1, 0, fun h => False.elim (hi h)⟩
    choose C J hCJ using hchoose
    let j₀ := s.sup' hs J
    refine ⟨C, j₀, fun i hi => (hCJ i hi).1, ε / 2, by linarith, fun j => ?_⟩
    change ε / 2 ≤ prob (S.law (j + j₀)) (fun ω => E (j + j₀) ω ∧ ∀ i ∈ s, P i (C i) (j + j₀) ω)
    have hbad : prob (S.law (j + j₀))
        (fun ω => E (j + j₀) ω ∧ ¬∀ i ∈ s, P i (C i) (j + j₀) ω) ≤ ε / 2 := by
      calc
        prob (S.law (j + j₀)) (fun ω => E (j + j₀) ω ∧ ¬∀ i ∈ s, P i (C i) (j + j₀) ω)
            = prob (S.law (j + j₀)) (fun ω => ∃ i ∈ s, E (j + j₀) ω ∧ ¬P i (C i) (j + j₀) ω) := by
                refine prob_congr (fun _ => rfl) fun ω => ?_
                simp only [not_forall]
                constructor
                · rintro ⟨h1, i, hi, h2⟩; exact ⟨i, hi, h1, h2⟩
                · rintro ⟨i, hi, h1, h2⟩; exact ⟨h1, i, hi, h2⟩
        _ ≤ ∑ i ∈ s, prob (S.law (j + j₀)) (fun ω => E (j + j₀) ω ∧ ¬P i (C i) (j + j₀) ω) :=
              prob_exists_finset_le (S.isProb _).1 s _
        _ ≤ ∑ _i ∈ s, ε / (2 * (s.card : ℝ)) := by
              refine Finset.sum_le_sum fun i hi => (hCJ i hi).2 (j + j₀) ?_
              have hle : J i ≤ j₀ := Finset.le_sup' J hi
              omega
        _ = (s.card : ℝ) * (ε / (2 * (s.card : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ε / 2 := by field_simp [ne_of_gt hscard]
    rw [← prob_le_prob_and_add_prob_and_not (S.law (j + j₀)) (E (j + j₀))
      (fun ω => ∀ i ∈ s, P i (C i) (j + j₀) ω)]
    linarith [hbound (j + j₀)]
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    subst hs
    refine ⟨fun _ => 1, 0, fun _ h => False.elim (Finset.notMem_empty _ h), ε, hε, fun j => ?_⟩
    change ε ≤ prob (S.law (j + 0)) (fun ω => E (j + 0) ω ∧ ∀ i ∈ (∅ : Finset ι), P i 1 (j + 0) ω)
    exact le_trans (hbound j) (le_of_eq (prob_congr (fun _ => rfl) fun _ => by simp))

/-- If on a `PositiveEvent` `E`, `X` always lies in a `W`-determined finite set `T(W)` of size
at most `C₀`, then `X` CANNOT be diffuse given `W` on `E` (used with `eq:pendant` in §6.3, §8.3). -/
lemma not_isDiffuse_of_mem_bounded_finset {S : ProbSeq} {β γ : ℕ → Type*}
    [∀ j, Fintype (β j)] [∀ j, Fintype (γ j)] [∀ j, DecidableEq (γ j)]
    {E : ∀ j, S.Ω j → Prop} {X : ∀ j, S.Ω j → γ j} {W : ∀ j, S.Ω j → β j}
    (hE : PositiveEvent S E) (C₀ : ℕ)
    (T : ∀ j, β j → Finset (γ j))
    (hcard : ∀ j w, (T j w).card ≤ C₀)
    (hmem : ∀ j ω, E j ω → X j ω ∈ T j (W j ω)) :
    ¬IsDiffuse S E X W := by
  intro hdiff
  rcases hE with ⟨ε, hε, hbound⟩
  have hCpos : (0 : ℝ) < (C₀ : ℝ) + 1 := by positivity
  have hle : ∀ j, prob (S.law j) (E j) ≤ ((C₀ : ℝ) + 1) * bestPredSuccess (S.law j) (E j) (X j) (W j) := by
    intro j
    rw [← sum_marginal_mul_condProb (S.isProb j).1 (E j) (W j)]
    unfold bestPredSuccess
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    have hcond_le : condProb (S.law j) (E j) (W j) w ≤
        ((C₀ : ℝ) + 1) * maxCondAtom (S.law j) (E j) (X j) (W j) w := by
      rw [← sum_condAtom_eq_condProb (S.law j) (E j) (X j) (W j) w]
      have hsum_eq : ∑ x : γ j, condAtom (S.law j) (E j) (X j) (W j) w x =
          ∑ x ∈ T j w, condAtom (S.law j) (E j) (X j) (W j) w x := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun x _ hxnot => ?_
        unfold condAtom condProb
        have h0 : prob (S.law j) (fun a => (E j a ∧ X j a = x) ∧ W j a = w) = 0 := by
          classical
          rw [prob_eq_sum_filter]
          refine Finset.sum_eq_zero fun a ha => ?_
          exfalso
          rcases (Finset.mem_filter.mp ha).2 with ⟨⟨hEa, hXa⟩, hWa⟩
          have hm := hmem j a hEa
          rw [hXa, hWa] at hm
          exact hxnot hm
        rw [h0, zero_div]
      rw [hsum_eq]
      calc
        ∑ x ∈ T j w, condAtom (S.law j) (E j) (X j) (W j) w x
            ≤ ∑ _x ∈ T j w, maxCondAtom (S.law j) (E j) (X j) (W j) w :=
              Finset.sum_le_sum fun x _ => condAtom_le_maxCondAtom _ _ _ _ _ _
        _ = ((T j w).card : ℝ) * maxCondAtom (S.law j) (E j) (X j) (W j) w := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((C₀ : ℝ) + 1) * maxCondAtom (S.law j) (E j) (X j) (W j) w := by
              have hc : ((T j w).card : ℝ) ≤ (C₀ : ℝ) + 1 := by
                have : ((T j w).card : ℝ) ≤ (C₀ : ℝ) := by exact_mod_cast hcard j w
                linarith
              exact mul_le_mul_of_nonneg_right hc (maxCondAtom_nonneg (S.isProb j).1 _ _ _ _)
    calc
      marginal (S.law j) (W j) w * condProb (S.law j) (E j) (W j) w
          ≤ marginal (S.law j) (W j) w *
              (((C₀ : ℝ) + 1) * maxCondAtom (S.law j) (E j) (X j) (W j) w) :=
            mul_le_mul_of_nonneg_left hcond_le (marginal_nonneg (S.isProb j).1 _ _)
      _ = ((C₀ : ℝ) + 1) * (marginal (S.law j) (W j) w *
            maxCondAtom (S.law j) (E j) (X j) (W j) w) := by ring
  rw [IsDiffuse, Metric.tendsto_atTop] at hdiff
  obtain ⟨N, hN⟩ := hdiff (ε / (2 * ((C₀ : ℝ) + 1))) (div_pos hε (by positivity))
  have h1 := hN N le_rfl
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (bestPredSuccess_nonneg (S.isProb N).1 _ _ _)] at h1
  have h2 := hle N
  have h3 := hbound N
  have h4 : ((C₀ : ℝ) + 1) * bestPredSuccess (S.law N) (E N) (X N) (W N) <
      ((C₀ : ℝ) + 1) * (ε / (2 * ((C₀ : ℝ) + 1))) :=
    mul_lt_mul_of_pos_left h1 hCpos
  have h5 : ((C₀ : ℝ) + 1) * (ε / (2 * ((C₀ : ℝ) + 1))) = ε / 2 := by
    field_simp [ne_of_gt hCpos]
  linarith

/-- Extracting a maximal jointly predicted subset `S_pred ⊆ F` along a subsequence
(`powers.tex`, §§3.2, 6.3, 8.3): on the resulting positive subevent `E'`, every `z ∈ S_pred`
is predicted deterministically from `W`, and every `z ∈ F \ S_pred` is `IsDiffuse` given `W`. -/
theorem exists_maximal_predicted_set_ind {I : Type} [Fintype I] [DecidableEq I]
    {S : ProbSeq} {β : ℕ → Type*} {γ : ℕ → Type*}
    [∀ j, Fintype (β j)] [∀ j, Fintype (γ j)] [∀ j, Nonempty (γ j)]
    (F : Finset I)
    (E : ∀ j, S.Ω j → Prop) (hE : PositiveEvent S E)
    (X : ∀ j, S.Ω j → I → γ j) (W : ∀ j, S.Ω j → β j) :
    ∃ (S_pred : Finset I) (φ : ℕ → ℕ) (g : ∀ j, S_pred → β (φ j) → γ (φ j)),
      S_pred ⊆ F ∧ StrictMono φ ∧
      PositiveEvent (S.subseq φ)
        (fun j ω => E (φ j) ω ∧ ∀ z : S_pred, X (φ j) ω z.1 = g j z (W (φ j) ω)) ∧
      ∀ z ∈ F \ S_pred,
        IsDiffuse (S.subseq φ)
          (fun j ω => E (φ j) ω ∧ ∀ z' : S_pred, X (φ j) ω z'.1 = g j z' (W (φ j) ω))
          (fun j ω => X (φ j) ω z) (fun j ω => W (φ j) ω) := by
  let PropPred : Finset I → (ℕ → ℕ) → Prop := fun T φ =>
    T ⊆ F ∧ ∃ g : ∀ j, T → β (φ j) → γ (φ j),
      PositiveEvent (S.subseq φ)
        (fun j ω => E (φ j) ω ∧ ∀ z : T, X (φ j) ω z.1 = g j z (W (φ j) ω))
  have hbase : PropPred ∅ id := by
    refine ⟨Finset.empty_subset F, fun _ z => False.elim (Finset.notMem_empty z.1 z.2), ?_⟩
    rcases hE with ⟨ε, hε, hb⟩
    refine ⟨ε, hε, fun j => ?_⟩
    dsimp only [ProbSeq.subseq, id]
    exact le_trans (hb j) (le_of_eq (prob_congr (fun _ => rfl) fun _ => by simp))
  obtain ⟨S_pred, φ, hφ, ⟨hSF, g, hpos⟩, hmax⟩ := exists_maximal_along_subseq PropPred hbase
  refine ⟨S_pred, φ, g, hSF, hφ, hpos, ?_⟩
  intro z hz
  rcases Finset.mem_sdiff.mp hz with ⟨hzF, hznot⟩
  by_contra hnotdiff
  obtain ⟨ψ, ε', g_z, hψ, hε', hbound⟩ := not_isDiffuse_iff_exists_predictor_subseq.mp hnotdiff
  let T := insert z S_pred
  have hST : S_pred ⊂ T := Finset.ssubset_insert hznot
  apply hmax T hST ψ hψ
  refine ⟨Finset.insert_subset hzF hSF, ?_⟩
  let g' : ∀ j, T → β (φ (ψ j)) → γ (φ (ψ j)) := fun j w b =>
    if hw : w.1 = z then g_z j b
    else g (ψ j) ⟨w.1, (Finset.mem_insert.mp w.2).resolve_left hw⟩ b
  refine ⟨g', ε', hε', fun j => ?_⟩
  refine le_trans (hbound j) (le_of_eq (prob_congr (fun _ => rfl) fun ω => ?_))
  constructor
  · rintro ⟨⟨hEω, hSω⟩, hXz⟩
    refine ⟨hEω, fun ⟨w, hw⟩ => ?_⟩
    by_cases hwz : w = z
    · subst hwz; simpa [g'] using hXz
    · have hwS : w ∈ S_pred := (Finset.mem_insert.mp hw).resolve_left hwz
      simpa [g', hwz] using hSω ⟨w, hwS⟩
  · rintro ⟨hEω, hTω⟩
    refine ⟨⟨hEω, fun ⟨w, hwS⟩ => ?_⟩, ?_⟩
    · have hwz : w ≠ z := fun h => hznot (h ▸ hwS)
      simpa [g', hwz] using hTω ⟨w, Finset.mem_insert_of_mem hwS⟩
    · simpa [g'] using hTω ⟨z, Finset.mem_insert_self z S_pred⟩

/-- Exact power conversion `τ^{x / h} = p^{-x}` when `0 < p < 1`, `1 < τ`, and `h = slopeH p τ`. -/
lemma rpow_div_slopeH {p tau x : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ht1 : 1 < tau) :
    tau ^ (x / slopeH p tau) = p ^ (-x) := by
  have ht0 : 0 < tau := lt_trans zero_lt_one ht1
  have h1p : 1 < 1 / p := (one_lt_div hp0).mpr hp1
  have hlogp : 0 < Real.log (1 / p) := Real.log_pos h1p
  have hlogt : 0 < Real.log tau := Real.log_pos ht1
  rw [Real.rpow_def_of_pos ht0, Real.rpow_def_of_pos hp0]
  congr 1
  unfold slopeH
  have hlog1p : Real.log (1 / p) = -Real.log p := by
    rw [one_div, Real.log_inv]
  rw [hlog1p]
  have hneg : -Real.log p ≠ 0 := by rw [← hlog1p]; exact ne_of_gt hlogp
  field_simp [ne_of_gt hlogt, hneg]

lemma rpow_neg_div_slopeH {p tau x : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ht1 : 1 < tau) :
    tau ^ (-(x / slopeH p tau)) = p ^ x := by
  have h := rpow_div_slopeH hp0 hp1 ht1 (x := -x)
  rw [neg_div, neg_neg] at h
  exact h

/-- `slopeH p tau = 0` iff `tau = 1` when `0 < p < 1` and `1 ≤ tau`. -/
lemma slopeH_eq_zero_iff {p tau : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ht1 : 1 ≤ tau) :
    slopeH p tau = 0 ↔ tau = 1 := by
  have hlogp : 0 < Real.log (1 / p) := Real.log_pos ((one_lt_div hp0).mpr hp1)
  unfold slopeH
  rw [div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact (Real.log_eq_zero.mp h).resolve_left (by linarith) |>.resolve_right (by linarith)
    · exact False.elim (ne_of_gt hlogp h)
  · rintro rfl
    exact Or.inl Real.log_one

lemma slopeH_pos_iff {p tau : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ht1 : 1 ≤ tau) :
    0 < slopeH p tau ↔ 1 < tau := by
  have hlogp : 0 < Real.log (1 / p) := Real.log_pos ((one_lt_div hp0).mpr hp1)
  unfold slopeH
  rw [div_pos_iff_of_pos_right hlogp]
  exact Real.log_pos_iff (by linarith)

/-- Contradiction when a `PositiveEvent` has probability `O(M_j^{-m})` with `m ≥ 1` and `M_j → ∞`. -/
lemma false_of_positiveEvent_le_const_inv_pow {S : ProbSeq} {E : ∀ j, S.Ω j → Prop}
    {M : ℕ → ℝ} {C : ℝ} {m : ℕ}
    (hE : PositiveEvent S E) (hM : Tendsto M atTop atTop) (hm : 1 ≤ m)
    (hbound : ∃ j₀, ∀ j ≥ j₀, prob (S.law j) (E j) ≤ C * (M j)⁻¹ ^ m) :
    False := by
  rcases hE with ⟨ε, hε, hpos⟩
  rcases hbound with ⟨j₀, hj₀⟩
  have hinv : Tendsto (fun j => (M j)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hM
  have hpow : Tendsto (fun j => C * (M j)⁻¹ ^ m) atTop (nhds 0) := by
    have h1 : Tendsto (fun j => (M j)⁻¹ ^ m) atTop (nhds ((0 : ℝ) ^ m)) :=
      hinv.pow m
    rw [zero_pow (by omega)] at h1
    simpa using h1.const_mul C
  rw [Metric.tendsto_atTop] at hpow
  obtain ⟨j₁, hj₁⟩ := hpow (ε / 2) (by linarith)
  let j := max j₀ j₁
  have h1 := hpos j
  have h2 := hj₀ j (le_max_left _ _)
  have h3 := hj₁ j (le_max_right _ _)
  rw [Real.dist_eq, sub_zero] at h3
  have h4 := (abs_lt.mp h3).2
  linarith

end ProbHelpers

/-! ## Section 3: Independent-Label Tree Walk Experiments & Tree-Independence Factorizations -/

section TreeExperiment

variable {I : Type} [Fintype I] [DecidableEq I]

/-- All physical root labels on `I`. -/
abbrev AllLabels (P : ConnectedPiece I) (n : ℕ) :=
  ∀ z : I, Fin (P.r z) → Fin n

/-- Physical root labels restricted to a subset `U ⊆ I`. -/
abbrev SubLabels (P : ConnectedPiece I) (n : ℕ) (U : Finset I) :=
  ∀ z : U, Fin (P.r z.1) → Fin n

/-- Restrict full labels `f` to `U ⊆ I`. -/
def restrictLabels {P : ConnectedPiece I} {n : ℕ} (U : Finset I) (f : AllLabels P n) :
    SubLabels P n U :=
  fun z => f z.1

/-- Restrict labels on `U₂` to a subset `U₁ ⊆ U₂`. -/
def restrictSubLabels {P : ConnectedPiece I} {n : ℕ} {U₁ U₂ : Finset I} (hsub : U₁ ⊆ U₂)
    (f : SubLabels P n U₂) : SubLabels P n U₁ :=
  fun z => f ⟨z.1, hsub z.2⟩

/-- Family of per-position label kernels `K z v : (Fin (P.r z) → Fin n) → ℝ`. -/
abbrev LabelKernels (P : ConnectedPiece I) (n : ℕ) :=
  ∀ z : I, Fin n → (Fin (P.r z) → Fin n) → ℝ

/-- Validity predicate for position-local label kernels: probability distributions supported on
`G`-neighbours whenever `v` has positive `H`-degree on the prescribed host side of `z`. -/
def IsValidKernels {n : ℕ} (H : PrunedHost n) (P : ConnectedPiece I) (flip : Bool)
    (K : LabelKernels P n) : Prop :=
  (∀ z v g, 0 ≤ K z v g) ∧
  (∀ z v, 0 < H.degH v → H.hostG.side v = P.hostSide flip z →
    IsProb (K z v) ∧ ∀ g, 0 < K z v g → ∀ i : Fin (P.r z), H.hostG.graph.Adj v (g i))

/-- All walk images and all root labels are pairwise distinct (`powers.tex`, §§2.2, 3.2, 6.3, 8.3). -/
def AllDistinct {P : ConnectedPiece I} {n : ℕ} (x : I → Fin n) (f : AllLabels P n) : Prop :=
  Function.Injective x ∧
  (∀ z₁ z₂ i₁ i₂, f z₁ i₁ = f z₂ i₂ → z₁ = z₂ ∧ HEq i₁ i₂) ∧
  (∀ z₁ z₂ i, x z₁ ≠ f z₂ i)

/-- Exterior boundary vertices of a subset `V ⊆ I` in `P.tree`. -/
noncomputable def extBoundary (P : ConnectedPiece I) (V : Finset I) : Finset I := by
  classical exact Finset.univ.filter (fun w => w ∉ V ∧ ∃ u ∈ V, P.tree.Adj u w)

/-- Exterior walk image values on `extBoundary P V`. -/
noncomputable def extBoundaryVals (P : ConnectedPiece I) (V : Finset I) {n : ℕ}
    (x : I → Fin n) : extBoundary P V → Fin n :=
  fun w => x w.1

/-- Joint tree walk + independent per-position label experiment law. -/
noncomputable def jointExpLaw {n : ℕ} (H : PrunedHost n) (P : ConnectedPiece I) (origin : I)
    (flip : Bool) (K : LabelKernels P n) : (I → Fin n) × AllLabels P n → ℝ :=
  kernelBind (H.walkLaw P origin flip) (indepLabelLaw K)

lemma jointExpLaw_reroot {n : ℕ} (H : PrunedHost n) (P : ConnectedPiece I) (o₁ o₂ : I)
    (flip : Bool) (K : LabelKernels P n) (ω : (I → Fin n) × AllLabels P n) :
    jointExpLaw H P o₁ flip K ω = jointExpLaw H P o₂ flip K ω := by
  unfold jointExpLaw kernelBind
  rw [H.walkLaw_reroot P o₁ o₂ flip ω.1]

lemma jointExpLaw_isProb {n : ℕ} (H : PrunedHost n) (P : ConnectedPiece I) (origin : I)
    (flip : Bool) {K : LabelKernels P n} (hK : IsValidKernels H P flip K) :
    IsProb (jointExpLaw H P origin flip K) := by
  refine ⟨fun ω => mul_nonneg (H.walkLaw_nonneg P origin flip ω.1) (indepLabelLaw_nonneg hK.1 ω.1 ω.2), ?_⟩
  unfold jointExpLaw kernelBind
  rw [Fintype.sum_prod_type]
  have hinner : ∀ x : I → Fin n,
      ∑ f : AllLabels P n, H.walkLaw P origin flip x * indepLabelLaw K x f =
        H.walkLaw P origin flip x := by
    intro x
    rw [← Finset.mul_sum]
    by_cases hpos : 0 < H.walkLaw P origin flip x
    · have hprop := (H.walkLaw_pos_properties P origin flip hpos).1
      have hprob : IsProb (indepLabelLaw K x) :=
        indepLabelLaw_isProb (fun z => (hK.2 z (x z) (hprop z).1 (hprop z).2).1)
      rw [hprob.2, mul_one]
    · have h0 : H.walkLaw P origin flip x = 0 :=
        le_antisymm (not_lt.mp hpos) (H.walkLaw_nonneg P origin flip x)
      rw [h0, zero_mul]
  simp_rw [hinner]
  exact (H.walkLaw_isProb P origin flip).2

/-- Subtree conditional label law `L_J(w_J | Y)` for `J = P.downSubtree origin y` given `X_y = Y`. -/
noncomputable def subtreeL {n : ℕ} (H : PrunedHost n) (P : ConnectedPiece I) (origin : I)
    (K : LabelKernels P n) (y : I) (Y : Fin n)
    (wJ : SubLabels P n (P.downSubtree origin y)) : ℝ := by
  classical
  exact ∑ xJ : P.downSubtree origin y → Fin n,
    if xJ ⟨y, P.self_mem_downSubtree origin y⟩ = Y then
      (∏ z : { z : I // z ∈ (P.downSubtree origin y).erase y },
        H.transP (xJ ⟨P.parent origin z.1, P.parent_mem_downSubtree_of_mem_erase origin y z.2⟩)
                 (xJ ⟨z.1, Finset.mem_of_mem_erase z.2⟩)) *
      (∏ z : P.downSubtree origin y, K z.1 (xJ z) (wJ z))
    else 0

/-- Subtree conditional label law `K_J(w_J | c)` given parent anchor image `c` (`powers.tex`, §6). -/
noncomputable def subtreeK {n : ℕ} (H : PrunedHost n) (P : ConnectedPiece I) (origin : I)
    (K : LabelKernels P n) (y : I) (c : Fin n)
    (wJ : SubLabels P n (P.downSubtree origin y)) : ℝ :=
  ∑ Y : Fin n, H.transP c Y * subtreeL H P origin K y Y wJ

lemma subtreeL_nonneg {n : ℕ} (H : PrunedHost n) (P : ConnectedPiece I) (origin : I)
    {K : LabelKernels P n} (hK : ∀ z v g, 0 ≤ K z v g) (y : I) (Y : Fin n)
    (wJ : SubLabels P n (P.downSubtree origin y)) :
    0 ≤ subtreeL H P origin K y Y wJ := by
  classical
  unfold subtreeL
  refine Finset.sum_nonneg fun xJ _ => ?_
  split_ifs
  · exact mul_nonneg (Finset.prod_nonneg fun _ _ => H.transP_nonneg _ _)
      (Finset.prod_nonneg fun _ _ => hK _ _ _)
  · exact le_rfl

lemma subtreeK_nonneg {n : ℕ} (H : PrunedHost n) (P : ConnectedPiece I) (origin : I)
    {K : LabelKernels P n} (hK : ∀ z v g, 0 ≤ K z v g) (y : I) (c : Fin n)
    (wJ : SubLabels P n (P.downSubtree origin y)) :
    0 ≤ subtreeK H P origin K y c wJ :=
  Finset.sum_nonneg fun Y _ => mul_nonneg (H.transP_nonneg c Y) (subtreeL_nonneg H P origin hK y Y wJ)

lemma subtreeL_congr_K {n : ℕ} (H : PrunedHost n) (P : ConnectedPiece I) (origin : I)
    {K₁ K₂ : LabelKernels P n} (y : I)
    (hK : ∀ z ∈ P.downSubtree origin y, K₁ z = K₂ z) (Y : Fin n)
    (wJ : SubLabels P n (P.downSubtree origin y)) :
    subtreeL H P origin K₁ y Y wJ = subtreeL H P origin K₂ y Y wJ := by
  classical
  unfold subtreeL
  refine Finset.sum_congr rfl fun xJ _ => ?_
  split_ifs
  · congr 1
    refine Finset.prod_congr rfl fun z _ => ?_
    rw [hK z.1 z.2]
  · rfl

lemma subtreeK_congr_K {n : ℕ} (H : PrunedHost n) (P : ConnectedPiece I) (origin : I)
    {K₁ K₂ : LabelKernels P n} (y : I)
    (hK : ∀ z ∈ P.downSubtree origin y, K₁ z = K₂ z) (c : Fin n)
    (wJ : SubLabels P n (P.downSubtree origin y)) :
    subtreeK H P origin K₁ y c wJ = subtreeK H P origin K₂ y c wJ := by
  unfold subtreeK
  refine Finset.sum_congr rfl fun Y _ => ?_
  rw [subtreeL_congr_K H P origin y hK Y wJ]

/-- Full walk+label weight on a subtree `P.downSubtree x v` rooted at `v` given `X_v = v_img`. -/
noncomputable def compFullLaw {n : ℕ} (H : PrunedHost n) (P : ConnectedPiece I) (x v : I)
    (K : LabelKernels P n) (v_img : Fin n)
    (ω_sub : (P.downSubtree x v → Fin n) × SubLabels P n (P.downSubtree x v)) : ℝ := by
  classical
  exact if ω_sub.1 ⟨v, P.self_mem_downSubtree x v⟩ = v_img then
    (∏ z : { z : I // z ∈ (P.downSubtree x v).erase v },
      H.transP (ω_sub.1 ⟨P.parent x z.1, P.parent_mem_downSubtree_of_mem_erase x v z.2⟩)
               (ω_sub.1 ⟨z.1, Finset.mem_of_mem_erase z.2⟩)) *
    (∏ z : P.downSubtree x v, K z.1 (ω_sub.1 z) (ω_sub.2 z))
  else 0

lemma compFullLaw_nonneg {n : ℕ} (H : PrunedHost n) (P : ConnectedPiece I) (x v : I)
    {K : LabelKernels P n} (hK : ∀ z u g, 0 ≤ K z u g) (v_img : Fin n) (ω_sub) :
    0 ≤ compFullLaw H P x v K v_img ω_sub := by
  classical
  unfold compFullLaw
  split_ifs
  · exact mul_nonneg (Finset.prod_nonneg fun _ _ => H.transP_nonneg _ _)
      (Finset.prod_nonneg fun _ _ => hK _ _ _)
  · exact le_rfl

/-- Canonical bijection splitting a function on `downSubtree origin u` into its value at `u`
and its restrictions to the disjoint child subtrees `downSubtree origin c` (`c ∈ children u`). -/
noncomputable def downSubtreePiEquiv {α : I → Type} (P : ConnectedPiece I) (origin u : I) :
    (∀ z : P.downSubtree origin u, α z.1) ≃
      α u × (∀ c : P.children origin u, ∀ z : P.downSubtree origin c.1, α z.1) where
  toFun f :=
    (f ⟨u, P.self_mem_downSubtree origin u⟩,
     fun c z => f ⟨z.1, (P.downSubtree_child_ssubset c.2).subset z.2⟩)
  invFun p z :=
    if hzu : z.1 = u then cast (congrArg α hzu.symm) p.1
    else
      let hex := P.exists_child_of_mem_downSubtree_ne z.2 hzu
      p.2 ⟨hex.choose, hex.choose_spec.1⟩ ⟨z.1, hex.choose_spec.2⟩
  left_inv f := by
    funext ⟨z, hz⟩
    dsimp only
    by_cases hzu : z = u
    · subst hzu; simp
    · simp only [hzu, ↓reduceDIte]
  right_inv p := by
    rcases p with ⟨a, g⟩
    refine Prod.ext (by simp) ?_
    funext c z
    dsimp only
    have hzu : z.1 ≠ u := by
      intro h0
      have hz2 := z.2
      rw [h0] at hz2
      exact P.self_notMem_biUnion_children_downSubtree origin u
        (Finset.mem_biUnion.mpr ⟨c.1, c.2, hz2⟩)
    simp only [hzu, ↓reduceDIte]
    have hex := P.exists_child_of_mem_downSubtree_ne ((P.downSubtree_child_ssubset c.2).subset z.2) hzu
    have hc_eq : hex.choose = c.1 := by
      by_contra hne
      exact Finset.disjoint_left.mp (P.downSubtree_disjoint_children hex.choose_spec.1 c.2 hne)
        hex.choose_spec.2 z.2
    have hsub_eq : (⟨hex.choose, hex.choose_spec.1⟩ : P.children origin u) = c := Subtype.ext hc_eq
    -- Transport dependent application along `hsub_eq` cleanly via `heq`.
    have hdep : ∀ (c₁ c₂ : P.children origin u) (h : c₁ = c₂) (hz₁ : z.1 ∈ P.downSubtree origin c₁.1)
        (hz₂ : z.1 ∈ P.downSubtree origin c₂.1), g c₁ ⟨z.1, hz₁⟩ = g c₂ ⟨z.1, hz₂⟩ := by
      rintro c₁ _ rfl _ _; rfl
    exact hdep ⟨hex.choose, hex.choose_spec.1⟩ c hsub_eq hex.choose_spec.2 z.2

/-- Canonical bijection splitting a walk+label pair on `downSubtree origin u` into the root
`(X_u, f_u)` and the child-subtree pairs. -/
noncomputable def downSubtreePairEquiv (P : ConnectedPiece I) (origin u : I) (n : ℕ) :
    ((P.downSubtree origin u → Fin n) × SubLabels P n (P.downSubtree origin u)) ≃
      (Fin n × (Fin (P.r u) → Fin n)) ×
      (∀ c : P.children origin u,
        (P.downSubtree origin c.1 → Fin n) × SubLabels P n (P.downSubtree origin c.1)) where
  toFun ω :=
    ((ω.1 ⟨u, P.self_mem_downSubtree origin u⟩, ω.2 ⟨u, P.self_mem_downSubtree origin u⟩),
     fun c =>
      (fun z => ω.1 ⟨z.1, (P.downSubtree_child_ssubset c.2).subset z.2⟩,
       fun z => ω.2 ⟨z.1, (P.downSubtree_child_ssubset c.2).subset z.2⟩))
  invFun p :=
    ((downSubtreePiEquiv (α := fun _ => Fin n) P origin u).symm (p.1.1, fun c => (p.2 c).1),
     (downSubtreePiEquiv (α := fun z => Fin (P.r z) → Fin n) P origin u).symm (p.1.2, fun c => (p.2 c).2))
  left_inv ω := by
    refine Prod.ext ?_ ?_
    · exact (downSubtreePiEquiv (α := fun _ => Fin n) P origin u).left_inv ω.1
    · exact (downSubtreePiEquiv (α := fun z => Fin (P.r z) → Fin n) P origin u).left_inv ω.2
  right_inv p := by
    have h1 := (downSubtreePiEquiv (α := fun _ => Fin n) P origin u).right_inv (p.1.1, fun c => (p.2 c).1)
    have h2 := (downSubtreePiEquiv (α := fun z => Fin (P.r z) → Fin n) P origin u).right_inv
      (p.1.2, fun c => (p.2 c).2)
    have h1a : ((downSubtreePiEquiv (α := fun _ => Fin n) P origin u).symm (p.1.1, fun c => (p.2 c).1))
        ⟨u, P.self_mem_downSubtree origin u⟩ = p.1.1 := congrArg Prod.fst h1
    have h2a : ((downSubtreePiEquiv (α := fun z => Fin (P.r z) → Fin n) P origin u).symm (p.1.2, fun c => (p.2 c).2))
        ⟨u, P.self_mem_downSubtree origin u⟩ = p.1.2 := congrArg Prod.fst h2
    have h1b := congrArg Prod.snd h1
    have h2b := congrArg Prod.snd h2
    refine Prod.ext (Prod.ext h1a h2a) ?_
    funext c
    exact Prod.ext (congrFun h1b c) (congrFun h2b c)

/-- Product factorization of `compFullLaw` at root `u` over its children `c ∈ P.children origin u`. -/
lemma compFullLaw_eq_prod_children {n : ℕ} (H : PrunedHost n) (P : ConnectedPiece I)
    (origin u : I) (K : LabelKernels P n) (u_img : Fin n)
    (ω : (P.downSubtree origin u → Fin n) × SubLabels P n (P.downSubtree origin u)) :
    compFullLaw H P origin u K u_img ω =
      (if ω.1 ⟨u, P.self_mem_downSubtree origin u⟩ = u_img then
        K u u_img (ω.2 ⟨u, P.self_mem_downSubtree origin u⟩) *
        ∏ c : P.children origin u,
          H.transP u_img (ω.1 ⟨c.1, (P.downSubtree_child_ssubset c.2).subset (P.self_mem_downSubtree origin c.1)⟩) *
          compFullLaw H P origin c.1 K
            (ω.1 ⟨c.1, (P.downSubtree_child_ssubset c.2).subset (P.self_mem_downSubtree origin c.1)⟩)
            (fun z => ω.1 ⟨z.1, (P.downSubtree_child_ssubset c.2).subset z.2⟩,
             fun z => ω.2 ⟨z.1, (P.downSubtree_child_ssubset c.2).subset z.2⟩)
       else 0) := by
  classical
  unfold compFullLaw
  by_cases hu : ω.1 ⟨u, P.self_mem_downSubtree origin u⟩ = u_img
  · simp only [hu, ↓reduceIte]
    have hlab_prod :
        ∏ z : P.downSubtree origin u, K z.1 (ω.1 z) (ω.2 z) =
          K u u_img (ω.2 ⟨u, P.self_mem_downSubtree origin u⟩) *
          ∏ c : P.children origin u, ∏ z : P.downSubtree origin c.1,
            K z.1 (ω.1 ⟨z.1, (P.downSubtree_child_ssubset c.2).subset z.2⟩)
                  (ω.2 ⟨z.1, (P.downSubtree_child_ssubset c.2).subset z.2⟩) := by
      let g : I → ℝ := fun z =>
        if hz : z ∈ P.downSubtree origin u then K z (ω.1 ⟨z, hz⟩) (ω.2 ⟨z, hz⟩) else 1
      have h1 : ∏ z : P.downSubtree origin u, K z.1 (ω.1 z) (ω.2 z) =
          ∏ z ∈ P.downSubtree origin u, g z := by
        rw [← Finset.prod_coe_sort (P.downSubtree origin u) g]
        refine Finset.prod_congr rfl fun z _ => by simp [g, z.2]
      have h2 : ∏ z ∈ P.downSubtree origin u, g z =
          g u * ∏ c ∈ P.children origin u, ∏ z ∈ P.downSubtree origin c, g z := by
        rw [P.downSubtree_eq_insert_biUnion_children origin u,
          Finset.prod_insert (P.self_notMem_biUnion_children_downSubtree origin u),
          Finset.prod_biUnion (fun c₁ hc₁ c₂ hc₂ hne => P.downSubtree_disjoint_children hc₁ hc₂ hne)]
      rw [h1, h2]
      have hgu : g u = K u u_img (ω.2 ⟨u, P.self_mem_downSubtree origin u⟩) := by
        simp [g, P.self_mem_downSubtree origin u, hu]
      rw [hgu]
      congr 1
      rw [← Finset.prod_coe_sort (P.children origin u)]
      refine Finset.prod_congr rfl fun c _ => ?_
      rw [← Finset.prod_coe_sort (P.downSubtree origin c.1) g]
      refine Finset.prod_congr rfl fun z _ => ?_
      simp [g, (P.downSubtree_child_ssubset c.2).subset z.2]
    have htrans_prod :
        ∏ z : { z : I // z ∈ (P.downSubtree origin u).erase u },
          H.transP (ω.1 ⟨P.parent origin z.1, P.parent_mem_downSubtree_of_mem_erase origin u z.2⟩)
                   (ω.1 ⟨z.1, Finset.mem_of_mem_erase z.2⟩) =
        ∏ c : P.children origin u,
          (H.transP u_img (ω.1 ⟨c.1, (P.downSubtree_child_ssubset c.2).subset (P.self_mem_downSubtree origin c.1)⟩) *
           ∏ z : { z : I // z ∈ (P.downSubtree origin c.1).erase c.1 },
             H.transP (ω.1 ⟨P.parent origin z.1, (P.downSubtree_child_ssubset c.2).subset
                 (P.parent_mem_downSubtree_of_mem_erase origin c.1 z.2)⟩)
               (ω.1 ⟨z.1, (P.downSubtree_child_ssubset c.2).subset (Finset.mem_of_mem_erase z.2)⟩)) := by
      let t : I → ℝ := fun z =>
        if hz : z ∈ (P.downSubtree origin u).erase u then
          H.transP (ω.1 ⟨P.parent origin z, P.parent_mem_downSubtree_of_mem_erase origin u hz⟩)
                   (ω.1 ⟨z, Finset.mem_of_mem_erase hz⟩)
        else 1
      have her_eq : (P.downSubtree origin u).erase u =
          (P.children origin u).biUnion (fun c => P.downSubtree origin c) := by
        rw [P.downSubtree_eq_insert_biUnion_children origin u,
          Finset.erase_insert (P.self_notMem_biUnion_children_downSubtree origin u)]
      have h1 : (∏ z : { z : I // z ∈ (P.downSubtree origin u).erase u },
          H.transP (ω.1 ⟨P.parent origin z.1, P.parent_mem_downSubtree_of_mem_erase origin u z.2⟩)
                   (ω.1 ⟨z.1, Finset.mem_of_mem_erase z.2⟩)) =
          ∏ z ∈ (P.downSubtree origin u).erase u, t z := by
        rw [← Finset.prod_coe_sort ((P.downSubtree origin u).erase u) t]
        refine Finset.prod_congr rfl fun z _ => ?_
        dsimp only [t]
        rw [dite_eq_left_of_eq_true (eq_true z.2)]
      have h2 : ∏ z ∈ (P.downSubtree origin u).erase u, t z =
          ∏ c ∈ P.children origin u, ∏ z ∈ P.downSubtree origin c, t z := by
        rw [her_eq, Finset.prod_biUnion (fun c₁ hc₁ c₂ hc₂ hne => P.downSubtree_disjoint_children hc₁ hc₂ hne)]
      rw [h1, h2, ← Finset.prod_coe_sort (P.children origin u)]
      refine Finset.prod_congr rfl fun c _ => ?_
      rw [← Finset.mul_prod_erase (P.downSubtree origin c.1) t (P.self_mem_downSubtree origin c.1)]
      have htc : t c.1 = H.transP u_img
          (ω.1 ⟨c.1, (P.downSubtree_child_ssubset c.2).subset (P.self_mem_downSubtree origin c.1)⟩) := by
        have hc_in : c.1 ∈ (P.downSubtree origin u).erase u := by
          rw [her_eq]; exact Finset.mem_biUnion.mpr ⟨c.1, c.2, P.self_mem_downSubtree origin c.1⟩
        have hpc : P.parent origin c.1 = u :=
          (P.eq_parent_of_isParent ((P.mem_children_iff origin u c.1).mp c.2)).symm
        dsimp only [t]
        rw [dite_eq_left_of_eq_true (eq_true hc_in)]
        congr 1
        have hsub : (⟨P.parent origin c.1, P.parent_mem_downSubtree_of_mem_erase origin u hc_in⟩ :
            P.downSubtree origin u) = ⟨u, P.self_mem_downSubtree origin u⟩ := Subtype.ext hpc
        rw [hsub, hu]
      rw [htc]
      congr 1
      rw [← Finset.prod_coe_sort ((P.downSubtree origin c.1).erase c.1) t]
      refine Finset.prod_congr rfl fun z _ => ?_
      have hz_in : z.1 ∈ (P.downSubtree origin u).erase u := by
        rw [her_eq]; exact Finset.mem_biUnion.mpr ⟨c.1, c.2, Finset.mem_of_mem_erase z.2⟩
      dsimp only [t]
      rw [dite_eq_left_of_eq_true (eq_true hz_in)]
    rw [hlab_prod, htrans_prod]
    simp only [Finset.prod_mul_distrib]
    ring
  · simp [hu]

/-- `compFullLaw` is a probability distribution whenever `0 < degH u_img` and `side u_img = hostSide u`. -/
theorem compFullLaw_isProb {n : ℕ} (H : PrunedHost n) (P : ConnectedPiece I) (origin : I)
    (flip : Bool) {K : LabelKernels P n} (hK : IsValidKernels H P flip K) :
    ∀ (u : I) (u_img : Fin n),
      0 < H.degH u_img → H.hostG.side u_img = P.hostSide flip u →
      IsProb (compFullLaw H P origin u K u_img) := by
  suffices h : ∀ k : ℕ, ∀ (u : I), (P.downSubtree origin u).card ≤ k →
      ∀ (u_img : Fin n), 0 < H.degH u_img → H.hostG.side u_img = P.hostSide flip u →
      IsProb (compFullLaw H P origin u K u_img) by
    intro u u_img hd hs
    exact h (P.downSubtree origin u).card u le_rfl u_img hd hs
  intro k
  induction k with
  | zero =>
    intro u hcard
    exfalso
    have hpos := Finset.card_pos.mpr (P.downSubtree_nonempty origin u)
    omega
  | succ k ih =>
    intro u hcard u_img hd hs
    refine ⟨compFullLaw_nonneg H P origin u hK.1 u_img, ?_⟩
    have heq : ∑ ω, compFullLaw H P origin u K u_img ω =
        ∑ p : (Fin n × (Fin (P.r u) → Fin n)) ×
          (∀ c : P.children origin u,
            (P.downSubtree origin c.1 → Fin n) × SubLabels P n (P.downSubtree origin c.1)),
          if p.1.1 = u_img then
            K u u_img p.1.2 *
            ∏ c : P.children origin u,
              H.transP u_img ((p.2 c).1 ⟨c.1, P.self_mem_downSubtree origin c.1⟩) *
              compFullLaw H P origin c.1 K
                ((p.2 c).1 ⟨c.1, P.self_mem_downSubtree origin c.1⟩) (p.2 c)
          else 0 := by
      refine Fintype.sum_equiv (downSubtreePairEquiv P origin u n) _ _ fun ω => ?_
      rw [compFullLaw_eq_prod_children H P origin u K u_img ω]
      rfl
    rw [heq, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hstep1 : ∀ a : Fin n,
        ∑ f_u : Fin (P.r u) → Fin n,
          ∑ rest : (∀ c : P.children origin u,
            (P.downSubtree origin c.1 → Fin n) × SubLabels P n (P.downSubtree origin c.1)),
          (if a = u_img then
            K u u_img f_u *
            ∏ c : P.children origin u,
              H.transP u_img ((rest c).1 ⟨c.1, P.self_mem_downSubtree origin c.1⟩) *
              compFullLaw H P origin c.1 K
                ((rest c).1 ⟨c.1, P.self_mem_downSubtree origin c.1⟩) (rest c)
           else 0) =
        if a = u_img then 1 else 0 := by
      intro a
      by_cases ha : a = u_img
      · simp only [ha, ↓reduceIte]
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, (hK.2 u u_img hd hs).1.2, one_mul]
        rw [← Fintype.prod_sum (fun (c : P.children origin u)
          (ω_c : (P.downSubtree origin c.1 → Fin n) × SubLabels P n (P.downSubtree origin c.1)) =>
            H.transP u_img (ω_c.1 ⟨c.1, P.self_mem_downSubtree origin c.1⟩) *
            compFullLaw H P origin c.1 K (ω_c.1 ⟨c.1, P.self_mem_downSubtree origin c.1⟩) ω_c)]
        refine Finset.prod_eq_one fun c _ => ?_
        have hgroup : ∑ ω_c : (P.downSubtree origin c.1 → Fin n) × SubLabels P n (P.downSubtree origin c.1),
            H.transP u_img (ω_c.1 ⟨c.1, P.self_mem_downSubtree origin c.1⟩) *
              compFullLaw H P origin c.1 K (ω_c.1 ⟨c.1, P.self_mem_downSubtree origin c.1⟩) ω_c =
            ∑ v_img : Fin n, H.transP u_img v_img *
              ∑ ω_c, compFullLaw H P origin c.1 K v_img ω_c := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ω_c _ => ?_
          symm
          trans (∑ v_img : Fin n, if v_img = ω_c.1 ⟨c.1, P.self_mem_downSubtree origin c.1⟩ then
              H.transP u_img (ω_c.1 ⟨c.1, P.self_mem_downSubtree origin c.1⟩) *
              compFullLaw H P origin c.1 K (ω_c.1 ⟨c.1, P.self_mem_downSubtree origin c.1⟩) ω_c else 0)
          · refine Finset.sum_congr rfl fun v_img _ => ?_
            by_cases hv : v_img = ω_c.1 ⟨c.1, P.self_mem_downSubtree origin c.1⟩
            · subst hv; simp only [↓reduceIte]
            · have h0 : compFullLaw H P origin c.1 K v_img ω_c = 0 := by
                classical unfold compFullLaw; simp only [Ne.symm hv, ↓reduceIte]
              rw [h0, mul_zero, ite_eq_right_iff.mpr (fun h => False.elim (hv h))]
          · rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun h => False.elim (h (Finset.mem_univ _)))]
        rw [hgroup]
        have hchild_card : (P.downSubtree origin c.1).card ≤ k := by
          have := P.card_downSubtree_child_lt c.2; omega
        have hinner : ∀ v_img : Fin n,
            H.transP u_img v_img * ∑ ω_c, compFullLaw H P origin c.1 K v_img ω_c =
              H.transP u_img v_img := by
          intro v_img
          by_cases ht : 0 < H.transP u_img v_img
          · have hadjH := H.adj_of_transP_pos ht
            have hvd : 0 < H.degH v_img := H.degH_pos_of_adj (H.subH.symm.symm _ _ hadjH)
            have hvs : H.hostG.side v_img = P.hostSide flip c.1 := by
              have hneH := H.hostG.proper (H.subH_le hadjH)
              have hpar := (P.mem_children_iff origin u c.1).mp c.2
              have hside_adj := P.hostSide_adj flip hpar.1
              rw [hs, hside_adj] at hneH
              cases hs1 : P.hostSide flip c.1 <;> cases hs2 : H.hostG.side v_img
              · rfl
              · rw [hs1, hs2] at hneH; exact False.elim (hneH rfl)
              · rw [hs1, hs2] at hneH; exact False.elim (hneH rfl)
              · rfl
            rw [(ih c.1 hchild_card v_img hvd hvs).2, mul_one]
          · have ht0 : H.transP u_img v_img = 0 :=
              le_antisymm (not_lt.mp ht) (H.transP_nonneg u_img v_img)
            rw [ht0, zero_mul]
        simp_rw [hinner]
        exact (H.transP_isProb_of_degH_pos hd).2
      · simp [ha]
    simp_rw [hstep1]
    simp

/-- Marginal of `compFullLaw` on the labels `SubLabels` is `subtreeL`. -/
lemma marginal_compFullLaw_labels {n : ℕ} (H : PrunedHost n) (P : ConnectedPiece I)
    (origin u : I) (K : LabelKernels P n) (u_img : Fin n)
    (wJ : SubLabels P n (P.downSubtree origin u)) :
    marginal (compFullLaw H P origin u K u_img) Prod.snd wJ =
      subtreeL H P origin K u u_img wJ := by
  classical
  unfold marginal compFullLaw subtreeL
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun xJ _ => ?_
  trans (∑ fJ : SubLabels P n (P.downSubtree origin u),
    if fJ = wJ then
      (if xJ ⟨u, P.self_mem_downSubtree origin u⟩ = u_img then
        (∏ z : { z : I // z ∈ (P.downSubtree origin u).erase u },
          H.transP (xJ ⟨P.parent origin z.1, P.parent_mem_downSubtree_of_mem_erase origin u z.2⟩)
                   (xJ ⟨z.1, Finset.mem_of_mem_erase z.2⟩)) *
        (∏ z : P.downSubtree origin u, K z.1 (xJ z) (wJ z))
       else 0)
    else 0)
  · refine Finset.sum_congr rfl fun fJ _ => ?_
    by_cases hf : fJ = wJ
    · subst hf; simp
    · simp [hf]
  · simp

/-- `subtreeL` is a probability distribution on `SubLabels` for valid `Y`. -/
lemma subtreeL_isProb {n : ℕ} (H : PrunedHost n) (P : ConnectedPiece I) (origin : I)
    (flip : Bool) {K : LabelKernels P n} (hK : IsValidKernels H P flip K)
    (y : I) (Y : Fin n) (hd : 0 < H.degH Y) (hs : H.hostG.side Y = P.hostSide flip y) :
    IsProb (subtreeL H P origin K y Y) := by
  have heq : subtreeL H P origin K y Y = marginal (compFullLaw H P origin y K Y) Prod.snd := by
    funext wJ; exact (marginal_compFullLaw_labels H P origin y K Y wJ).symm
  rw [heq]
  exact (compFullLaw_isProb H P origin flip hK y Y hd hs).marginal Prod.snd

/-- `subtreeK` is a probability distribution on `SubLabels` for valid anchor `c` at `parent y`. -/
lemma subtreeK_isProb {n : ℕ} (H : PrunedHost n) (P : ConnectedPiece I) (origin : I)
    (flip : Bool) {K : LabelKernels P n} (hK : IsValidKernels H P flip K)
    {y : I} (hy : y ≠ origin) (c : Fin n)
    (hd : 0 < H.degH c) (hs : H.hostG.side c = P.hostSide flip (P.parent origin y)) :
    IsProb (subtreeK H P origin K y c) := by
  refine ⟨subtreeK_nonneg H P origin hK.1 y c, ?_⟩
  unfold subtreeK
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have hinner : ∀ Y : Fin n, H.transP c Y * ∑ wJ, subtreeL H P origin K y Y wJ = H.transP c Y := by
    intro Y
    by_cases ht : 0 < H.transP c Y
    · have hadjH := H.adj_of_transP_pos ht
      have hYd : 0 < H.degH Y := H.degH_pos_of_adj (H.subH.symm.symm _ _ hadjH)
      have hYs : H.hostG.side Y = P.hostSide flip y := by
        have hneH := H.hostG.proper (H.subH_le hadjH)
        have hside_adj := P.hostSide_adj flip (P.parent_adj origin hy)
        rw [hs] at hneH
        cases hs1 : P.hostSide flip y <;> cases hs2 : H.hostG.side Y <;> simp_all
      rw [(subtreeL_isProb H P origin flip hK y Y hYd hYs).2, mul_one]
    · have ht0 : H.transP c Y = 0 := le_antisymm (not_lt.mp ht) (H.transP_nonneg c Y)
      rw [ht0, zero_mul]
  simp_rw [hinner]
  exact (H.transP_isProb_of_degH_pos hd).2

/-- Exact factorization of `subtreeL` into `K y Y (wJ y)` times `∏_{c ∈ children y} subtreeK c Y`
(`powers.tex`, §6.2). -/
theorem subtreeL_eq_mul_prod_children {n : ℕ} (H : PrunedHost n) (P : ConnectedPiece I)
    (origin : I) (K : LabelKernels P n) (y : I) (Y : Fin n)
    (wJ : SubLabels P n (P.downSubtree origin y)) :
    subtreeL H P origin K y Y wJ =
      K y Y (wJ ⟨y, P.self_mem_downSubtree origin y⟩) *
      ∏ c : P.children origin y,
        subtreeK H P origin K c.1 Y
          (restrictSubLabels (P.downSubtree_child_ssubset c.2).subset wJ) := by
  classical
  rw [← marginal_compFullLaw_labels H P origin y K Y wJ]
  unfold marginal
  trans (∑ xJ : P.downSubtree origin y → Fin n, compFullLaw H P origin y K Y (xJ, wJ))
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun xJ _ => ?_
    rw [Finset.sum_eq_single wJ (fun f _ hf => by simp [hf]) (fun h => (h (Finset.mem_univ _)).elim)]
    simp
  have h2 : ∑ xJ : P.downSubtree origin y → Fin n, compFullLaw H P origin y K Y (xJ, wJ) =
      ∑ p : Fin n × (∀ c : P.children origin y, P.downSubtree origin c.1 → Fin n),
        if p.1 = Y then
          K y Y (wJ ⟨y, P.self_mem_downSubtree origin y⟩) *
          ∏ c : P.children origin y,
            H.transP Y (p.2 c ⟨c.1, P.self_mem_downSubtree origin c.1⟩) *
            compFullLaw H P origin c.1 K (p.2 c ⟨c.1, P.self_mem_downSubtree origin c.1⟩)
              (p.2 c, restrictSubLabels (P.downSubtree_child_ssubset c.2).subset wJ)
        else 0 := by
    refine Fintype.sum_equiv (downSubtreePiEquiv (α := fun _ => Fin n) P origin y) _ _ fun xJ => ?_
    rw [compFullLaw_eq_prod_children H P origin y K Y (xJ, wJ)]
    rfl
  rw [h2, Fintype.sum_prod_type]
  have h3 : ∀ a : Fin n,
      ∑ rest : (∀ c : P.children origin y, P.downSubtree origin c.1 → Fin n),
        (if a = Y then
          K y Y (wJ ⟨y, P.self_mem_downSubtree origin y⟩) *
          ∏ c : P.children origin y,
            H.transP Y (rest c ⟨c.1, P.self_mem_downSubtree origin c.1⟩) *
            compFullLaw H P origin c.1 K (rest c ⟨c.1, P.self_mem_downSubtree origin c.1⟩)
              (rest c, restrictSubLabels (P.downSubtree_child_ssubset c.2).subset wJ)
         else 0) =
      if a = Y then
        K y Y (wJ ⟨y, P.self_mem_downSubtree origin y⟩) *
        ∏ c : P.children origin y,
          subtreeK H P origin K c.1 Y
            (restrictSubLabels (P.downSubtree_child_ssubset c.2).subset wJ)
      else 0 := by
    intro a
    by_cases ha : a = Y
    · simp only [ha, ↓reduceIte]
      rw [← Finset.mul_sum, ← Fintype.prod_sum (fun (c : P.children origin y)
        (xC : P.downSubtree origin c.1 → Fin n) =>
          H.transP Y (xC ⟨c.1, P.self_mem_downSubtree origin c.1⟩) *
          compFullLaw H P origin c.1 K (xC ⟨c.1, P.self_mem_downSubtree origin c.1⟩)
            (xC, restrictSubLabels (P.downSubtree_child_ssubset c.2).subset wJ))]
      congr 1
      refine Finset.prod_congr rfl fun c _ => ?_
      unfold subtreeK subtreeL compFullLaw
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun xC _ => ?_
      symm
      trans (∑ v : Fin n, if v = xC ⟨c.1, P.self_mem_downSubtree origin c.1⟩ then
          H.transP Y (xC ⟨c.1, P.self_mem_downSubtree origin c.1⟩) *
          ((∏ z : { z : I // z ∈ (P.downSubtree origin c.1).erase c.1 },
            H.transP (xC ⟨P.parent origin z.1, P.parent_mem_downSubtree_of_mem_erase origin c.1 z.2⟩)
                     (xC ⟨z.1, Finset.mem_of_mem_erase z.2⟩)) *
           (∏ z : P.downSubtree origin c.1, K z.1 (xC z)
             (restrictSubLabels (P.downSubtree_child_ssubset c.2).subset wJ z)))
          else 0)
      · refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hv : v = xC ⟨c.1, P.self_mem_downSubtree origin c.1⟩
        · subst hv; simp
        · simp [hv, Ne.symm hv]
      · simp
    · simp [ha]
  simp_rw [h3]
  simp

/-- Master rerooting decomposition of `jointExpLaw` at ANY vertex `x : I` into `(X_x, f_x)` and
the mutually independent neighbour-component pairs `(X_{comp(v)}, f_{comp(v)})` for
`v ∈ P.nbrs x`. -/
noncomputable def rerootPairEquiv (P : ConnectedPiece I) (x : I) (n : ℕ) :
    ((I → Fin n) × AllLabels P n) ≃
      (Fin n × (Fin (P.r x) → Fin n)) ×
      (∀ v : P.nbrs x,
        (P.downSubtree x v.1 → Fin n) × SubLabels P n (P.downSubtree x v.1)) where
  toFun ω :=
    ((ω.1 x, ω.2 x), fun v => (fun z => ω.1 z.1, fun z => ω.2 z.1))
  invFun p :=
    let ω' := (downSubtreePairEquiv P x x n).symm p
    (fun z => ω'.1 ⟨z, by rw [P.downSubtree_origin]; exact Finset.mem_univ z⟩,
     fun z => ω'.2 ⟨z, by rw [P.downSubtree_origin]; exact Finset.mem_univ z⟩)
  left_inv ω := by
    let ω₀ : (P.downSubtree x x → Fin n) × SubLabels P n (P.downSubtree x x) :=
      (fun z => ω.1 z.1, fun z => ω.2 z.1)
    have hinv := (downSubtreePairEquiv P x x n).left_inv ω₀
    have h1 := congrArg Prod.fst hinv
    have h2 := congrArg Prod.snd hinv
    refine Prod.ext ?_ ?_
    · funext z
      exact congrFun h1 ⟨z, by rw [P.downSubtree_origin]; exact Finset.mem_univ z⟩
    · funext z
      exact congrFun h2 ⟨z, by rw [P.downSubtree_origin]; exact Finset.mem_univ z⟩
  right_inv p := (downSubtreePairEquiv P x x n).right_inv p

/-- Exact value of `jointExpLaw` under `rerootPairEquiv` at any vertex `x : I`:
`ν(X_x) * K_x(X_x, f_x) * ∏_{v ∈ nbrs x} P(X_x, X_v) * compFullLaw_v(X_v; x_v, f_v)`. -/
theorem jointExpLaw_reroot_decomp {n : ℕ} (H : PrunedHost n) (P : ConnectedPiece I)
    (origin x : I) (flip : Bool) (K : LabelKernels P n)
    (ω : (I → Fin n) × AllLabels P n) :
    jointExpLaw H P origin flip K ω =
      H.nuClass (P.hostSide flip x) (ω.1 x) *
      K x (ω.1 x) (ω.2 x) *
      ∏ v : P.nbrs x,
        H.transP (ω.1 x) (ω.1 v.1) *
        compFullLaw H P x v.1 K (ω.1 v.1)
          (fun z => ω.1 z.1, fun z => ω.2 z.1) := by
  classical
  rw [jointExpLaw_reroot H P origin x flip K ω]
  unfold jointExpLaw kernelBind PrunedHost.walkLaw indepLabelLaw ConnectedPiece.hostSide
  have hcomp := compFullLaw_eq_prod_children H P x x K (ω.1 x)
    (fun z => ω.1 z.1, fun z => ω.2 z.1)
  have hcomp_lhs : compFullLaw H P x x K (ω.1 x) (fun z => ω.1 z.1, fun z => ω.2 z.1) =
      (∏ z ∈ Finset.univ.erase x, H.transP (ω.1 (P.parent x z)) (ω.1 z)) *
      (∏ z : I, K z (ω.1 z) (ω.2 z)) := by
    unfold compFullLaw
    simp only [↓reduceIte]
    congr 1
    · have her : (P.downSubtree x x).erase x = Finset.univ.erase x := by rw [P.downSubtree_origin]
      rw [← Finset.prod_coe_sort (Finset.univ.erase x)]
      let e : { z : I // z ∈ (P.downSubtree x x).erase x } ≃ { z : I // z ∈ Finset.univ.erase x } :=
        Equiv.subtypeEquivRight (fun z => by rw [her])
      exact Fintype.prod_equiv e _ _ (fun _ => rfl)
    · let e : P.downSubtree x x ≃ I :=
        Equiv.subtypeUnivEquiv (fun z => by rw [P.downSubtree_origin]; exact Finset.mem_univ z)
      exact Fintype.prod_equiv e _ _ (fun _ => rfl)
  rw [show H.nuClass (xor (P.isA x) flip) (ω.1 x) *
        (∏ z ∈ Finset.univ.erase x, H.transP (ω.1 (P.parent x z)) (ω.1 z)) *
        (∏ z : I, K z (ω.1 z) (ω.2 z)) =
      H.nuClass (xor (P.isA x) flip) (ω.1 x) *
        ((∏ z ∈ Finset.univ.erase x, H.transP (ω.1 (P.parent x z)) (ω.1 z)) *
         (∏ z : I, K z (ω.1 z) (ω.2 z))) by ring]
  rw [← hcomp_lhs, hcomp]
  simp only [↓reduceIte]
  rw [← mul_assoc]
  rfl

/-- Helper: summing `H.transP u v_img * compFullLaw H P x v K v_img ω_v` over all `ω_v` equals `1`
whenever `0 < H.degH u` and `side u = hostSide x`. -/
lemma sum_transP_mul_compFullLaw {n : ℕ} (H : PrunedHost n) (P : ConnectedPiece I)
    (x : I) (flip : Bool) {K : LabelKernels P n} (hK : IsValidKernels H P flip K)
    (v : P.nbrs x) {u : Fin n}
    (hd : 0 < H.degH u) (hs : H.hostG.side u = P.hostSide flip x) :
    ∑ ω_v : (P.downSubtree x v.1 → Fin n) × SubLabels P n (P.downSubtree x v.1),
      H.transP u (ω_v.1 ⟨v.1, P.self_mem_downSubtree x v.1⟩) *
      compFullLaw H P x v.1 K (ω_v.1 ⟨v.1, P.self_mem_downSubtree x v.1⟩) ω_v = 1 := by
  have hgroup : ∑ ω_v : (P.downSubtree x v.1 → Fin n) × SubLabels P n (P.downSubtree x v.1),
      H.transP u (ω_v.1 ⟨v.1, P.self_mem_downSubtree x v.1⟩) *
      compFullLaw H P x v.1 K (ω_v.1 ⟨v.1, P.self_mem_downSubtree x v.1⟩) ω_v =
      ∑ v_img : Fin n, H.transP u v_img * ∑ ω_v, compFullLaw H P x v.1 K v_img ω_v := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω_v _ => ?_
    symm
    trans (∑ v_img : Fin n, if v_img = ω_v.1 ⟨v.1, P.self_mem_downSubtree x v.1⟩ then
        H.transP u (ω_v.1 ⟨v.1, P.self_mem_downSubtree x v.1⟩) *
        compFullLaw H P x v.1 K (ω_v.1 ⟨v.1, P.self_mem_downSubtree x v.1⟩) ω_v else 0)
    · refine Finset.sum_congr rfl fun v_img _ => ?_
      by_cases hv : v_img = ω_v.1 ⟨v.1, P.self_mem_downSubtree x v.1⟩
      · subst hv; simp
      · have h0 : compFullLaw H P x v.1 K v_img ω_v = 0 := by
          classical unfold compFullLaw; simp [Ne.symm hv]
        simp [hv, h0]
    · simp
  rw [hgroup]
  have hinner : ∀ v_img : Fin n,
      H.transP u v_img * ∑ ω_v, compFullLaw H P x v.1 K v_img ω_v = H.transP u v_img := by
    intro v_img
    by_cases ht : 0 < H.transP u v_img
    · have hadjH := H.adj_of_transP_pos ht
      have hvd : 0 < H.degH v_img := H.degH_pos_of_adj (H.subH.symm.symm _ _ hadjH)
      have hvs : H.hostG.side v_img = P.hostSide flip v.1 := by
        have hneH := H.hostG.proper (H.subH_le hadjH)
        have hside_adj := P.hostSide_adj flip ((P.mem_nbrs_iff x v.1).mp v.2)
        rw [hs] at hneH
        cases hs1 : P.hostSide flip v.1 <;> cases hs2 : H.hostG.side v_img <;> simp_all
      rw [(compFullLaw_isProb H P x flip hK v.1 v_img hvd hvs).2, mul_one]
    · have ht0 : H.transP u v_img = 0 := le_antisymm (not_lt.mp ht) (H.transP_nonneg u v_img)
      rw [ht0, zero_mul]
  simp_rw [hinner]
  exact (H.transP_isProb_of_degH_pos hd).2

/-- General marginal factorization at any vertex `x`: given ANY observables `obs_f` of `f_x` and
`obs_v` of each neighbour component `v ∈ P.nbrs x` (independently), the joint marginal of
`(X_x, obs_f(f_x), (obs_v(comp_v))_{v ∈ nbrs x})` under `jointExpLaw` equals
`ν(X_x) * marginal(K x X_x, obs_f) * ∏_{v ∈ nbrs x} marginal(transP X_x * compFullLaw_v, obs_v)`. -/
theorem marginal_jointExpLaw_reroot {n : ℕ} (H : PrunedHost n) (P : ConnectedPiece I)
    (origin x : I) (flip : Bool) (K : LabelKernels P n)
    {β_f : Type} {β_v : P.nbrs x → Type}
    (obs_f : (Fin (P.r x) → Fin n) → β_f)
    (obs_v : ∀ v : P.nbrs x,
      ((P.downSubtree x v.1 → Fin n) × SubLabels P n (P.downSubtree x v.1)) → β_v v)
    (u : Fin n) (bf : β_f) (bv : ∀ v : P.nbrs x, β_v v) :
    marginal (jointExpLaw H P origin flip K)
      (fun ω => (ω.1 x, obs_f (ω.2 x),
        fun v : P.nbrs x => obs_v v (fun z => ω.1 z.1, fun z => ω.2 z.1)))
      (u, bf, bv) =
    H.nuClass (P.hostSide flip x) u *
    marginal (K x u) obs_f bf *
    ∏ v : P.nbrs x,
      marginal (fun ω_v =>
        H.transP u (ω_v.1 ⟨v.1, P.self_mem_downSubtree x v.1⟩) *
        compFullLaw H P x v.1 K (ω_v.1 ⟨v.1, P.self_mem_downSubtree x v.1⟩) ω_v)
        (obs_v v) (bv v) := by
  classical
  unfold marginal
  dsimp only
  trans (∑ p : (Fin n × (Fin (P.r x) → Fin n)) ×
        (∀ v : P.nbrs x,
          (P.downSubtree x v.1 → Fin n) × SubLabels P n (P.downSubtree x v.1)),
        if (p.1.1, obs_f p.1.2, fun v => obs_v v (p.2 v)) = (u, bf, bv) then
          H.nuClass (P.hostSide flip x) p.1.1 * K x p.1.1 p.1.2 *
          ∏ v : P.nbrs x,
            H.transP p.1.1 ((p.2 v).1 ⟨v.1, P.self_mem_downSubtree x v.1⟩) *
            compFullLaw H P x v.1 K ((p.2 v).1 ⟨v.1, P.self_mem_downSubtree x v.1⟩) (p.2 v)
        else 0)
  · refine Fintype.sum_equiv (rerootPairEquiv P x n) _ _ fun ω => ?_
    rw [jointExpLaw_reroot_decomp H P origin x flip K ω]
    congr 1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have houter : ∀ a : Fin n,
      (∑ fx : Fin (P.r x) → Fin n,
        ∑ rest : (∀ v : P.nbrs x,
          (P.downSubtree x v.1 → Fin n) × SubLabels P n (P.downSubtree x v.1)),
          if (a, obs_f fx, fun v => obs_v v (rest v)) = (u, bf, bv) then
            H.nuClass (P.hostSide flip x) a * K x a fx *
            ∏ v : P.nbrs x,
              H.transP a ((rest v).1 ⟨v.1, P.self_mem_downSubtree x v.1⟩) *
              compFullLaw H P x v.1 K ((rest v).1 ⟨v.1, P.self_mem_downSubtree x v.1⟩) (rest v)
          else 0) =
      if a = u then
        H.nuClass (P.hostSide flip x) u *
        (∑ fx : Fin (P.r x) → Fin n, if obs_f fx = bf then K x u fx else 0) *
        ∏ v : P.nbrs x,
          ∑ ω_v : (P.downSubtree x v.1 → Fin n) × SubLabels P n (P.downSubtree x v.1),
            if obs_v v ω_v = bv v then
              H.transP u (ω_v.1 ⟨v.1, P.self_mem_downSubtree x v.1⟩) *
              compFullLaw H P x v.1 K (ω_v.1 ⟨v.1, P.self_mem_downSubtree x v.1⟩) ω_v
            else 0
      else 0 := by
    intro a
    by_cases ha : a = u
    · subst ha
      simp only [↓reduceIte]
      have hfactor : ∀ fx : Fin (P.r x) → Fin n,
          (∑ rest : (∀ v : P.nbrs x,
            (P.downSubtree x v.1 → Fin n) × SubLabels P n (P.downSubtree x v.1)),
            if (a, obs_f fx, fun v => obs_v v (rest v)) = (a, bf, bv) then
              H.nuClass (P.hostSide flip x) a * K x a fx *
              ∏ v : P.nbrs x,
                H.transP a ((rest v).1 ⟨v.1, P.self_mem_downSubtree x v.1⟩) *
                compFullLaw H P x v.1 K ((rest v).1 ⟨v.1, P.self_mem_downSubtree x v.1⟩) (rest v)
            else 0) =
          (H.nuClass (P.hostSide flip x) a * (if obs_f fx = bf then K x a fx else 0)) *
          ∏ v : P.nbrs x,
            ∑ ω_v : (P.downSubtree x v.1 → Fin n) × SubLabels P n (P.downSubtree x v.1),
              if obs_v v ω_v = bv v then
                H.transP a (ω_v.1 ⟨v.1, P.self_mem_downSubtree x v.1⟩) *
                compFullLaw H P x v.1 K (ω_v.1 ⟨v.1, P.self_mem_downSubtree x v.1⟩) ω_v
              else 0 := by
        intro fx
        by_cases hbf : obs_f fx = bf
        · simp only [hbf, ↓reduceIte]
          rw [Fintype.prod_sum (fun (v : P.nbrs x)
            (ω_v : (P.downSubtree x v.1 → Fin n) × SubLabels P n (P.downSubtree x v.1)) =>
              if obs_v v ω_v = bv v then
                H.transP a (ω_v.1 ⟨v.1, P.self_mem_downSubtree x v.1⟩) *
                compFullLaw H P x v.1 K (ω_v.1 ⟨v.1, P.self_mem_downSubtree x v.1⟩) ω_v
              else 0)]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun rest _ => ?_
          by_cases hbv : (fun v => obs_v v (rest v)) = bv
          · have hbv' : ∀ v, obs_v v (rest v) = bv v := fun v => congrFun hbv v
            simp only [hbv, ↓reduceIte]
            congr 1
            refine Finset.prod_congr rfl fun v _ => by simp [hbv' v]
          · have hex : ∃ v, obs_v v (rest v) ≠ bv v := by
              by_contra hall; push Not at hall; exact hbv (funext hall)
            rcases hex with ⟨v0, hv0⟩
            have hp0 : ∏ v : P.nbrs x,
                (if obs_v v (rest v) = bv v then
                  H.transP a ((rest v).1 ⟨v.1, P.self_mem_downSubtree x v.1⟩) *
                  compFullLaw H P x v.1 K ((rest v).1 ⟨v.1, P.self_mem_downSubtree x v.1⟩) (rest v)
                else 0) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ v0) (by simp [hv0])
            rw [ite_eq_right_iff.mpr (fun h => False.elim (hbv (Prod.mk.inj (Prod.mk.inj h).2).2)),
              hp0, mul_zero]
        · simp only [hbf, ↓reduceIte, mul_zero, zero_mul, Prod.mk.injEq, false_and, and_false]
          simp
      simp_rw [hfactor, ← Finset.sum_mul, ← Finset.mul_sum]
    · simp only [ha, ↓reduceIte, Prod.mk.injEq, false_and]
      simp
  simp_rw [houter]
  simp

/-- Helper: marginal of `transP u * compFullLaw H P x v` on the labels `ω_v.2` (when
`v ∈ P.children origin x`) equals `subtreeK H P origin K v u` (transported along
`P.downSubtree_reroot_child`). -/
lemma marginal_compFullLaw_child_labels {n : ℕ} (H : PrunedHost n) (P : ConnectedPiece I)
    {origin x v : I} (hv : v ∈ P.children origin x) (K : LabelKernels P n) (u : Fin n)
    (wV : SubLabels P n (P.downSubtree origin v)) :
    marginal (fun ω_v : (P.downSubtree x v → Fin n) × SubLabels P n (P.downSubtree x v) =>
      H.transP u (ω_v.1 ⟨v, P.self_mem_downSubtree x v⟩) *
      compFullLaw H P x v K (ω_v.1 ⟨v, P.self_mem_downSubtree x v⟩) ω_v)
      (fun ω_v => (fun z : P.downSubtree origin v =>
        ω_v.2 ⟨z.1, (P.downSubtree_reroot_child hv).symm ▸ z.2⟩)) wV =
    subtreeK H P origin K v u wV := by
  classical
  have hsub_eq := P.downSubtree_reroot_child hv
  let eX : (P.downSubtree x v → Fin n) ≃ (P.downSubtree origin v → Fin n) :=
    Equiv.piCongrLeft' (fun _ => Fin n) (Equiv.subtypeEquivRight (fun z => by rw [hsub_eq]))
  unfold marginal subtreeK subtreeL
  rw [Fintype.sum_prod_type]
  have hinner : ∀ x_sub : P.downSubtree x v → Fin n,
      (∑ f_sub : SubLabels P n (P.downSubtree x v),
        if (fun z : P.downSubtree origin v => f_sub ⟨z.1, hsub_eq.symm ▸ z.2⟩) = wV then
          H.transP u (x_sub ⟨v, P.self_mem_downSubtree x v⟩) *
          compFullLaw H P x v K (x_sub ⟨v, P.self_mem_downSubtree x v⟩) (x_sub, f_sub)
        else 0) =
      H.transP u (x_sub ⟨v, P.self_mem_downSubtree x v⟩) *
      compFullLaw H P x v K (x_sub ⟨v, P.self_mem_downSubtree x v⟩)
        (x_sub, fun z : P.downSubtree x v => wV ⟨z.1, hsub_eq ▸ z.2⟩) := by
    intro x_sub
    trans (∑ f_sub : SubLabels P n (P.downSubtree x v),
      if f_sub = (fun z : P.downSubtree x v => wV ⟨z.1, hsub_eq ▸ z.2⟩) then
        H.transP u (x_sub ⟨v, P.self_mem_downSubtree x v⟩) *
        compFullLaw H P x v K (x_sub ⟨v, P.self_mem_downSubtree x v⟩) (x_sub, f_sub)
      else 0)
    · refine Finset.sum_congr rfl fun f_sub _ => ?_
      have hiff : (fun z : P.downSubtree origin v => f_sub ⟨z.1, hsub_eq.symm ▸ z.2⟩) = wV ↔
          f_sub = (fun z : P.downSubtree x v => wV ⟨z.1, hsub_eq ▸ z.2⟩) := by
        constructor
        · intro h; funext ⟨z, hz⟩; exact congrFun h ⟨z, hsub_eq ▸ hz⟩
        · intro h; funext ⟨z, hz⟩; rw [h]
      by_cases hf : f_sub = (fun z : P.downSubtree x v => wV ⟨z.1, hsub_eq ▸ z.2⟩)
      · simp [hf]
      · simp [hf, mt hiff.mp hf]
    · simp
  simp_rw [hinner]
  rw [Fintype.sum_equiv eX _ (fun x' : P.downSubtree origin v → Fin n =>
    H.transP u (x' ⟨v, P.self_mem_downSubtree origin v⟩) *
    ((∏ z : { z : I // z ∈ (P.downSubtree origin v).erase v },
      H.transP (x' ⟨P.parent origin z.1, P.parent_mem_downSubtree_of_mem_erase origin v z.2⟩)
               (x' ⟨z.1, Finset.mem_of_mem_erase z.2⟩)) *
     (∏ z : P.downSubtree origin v, K z.1 (x' z) (wV z)))) ?_]
  · simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x' _ => ?_
    symm
    trans (∑ v_img : Fin n, if v_img = x' ⟨v, P.self_mem_downSubtree origin v⟩ then
        H.transP u (x' ⟨v, P.self_mem_downSubtree origin v⟩) *
        ((∏ z : { z : I // z ∈ (P.downSubtree origin v).erase v },
          H.transP (x' ⟨P.parent origin z.1, P.parent_mem_downSubtree_of_mem_erase origin v z.2⟩)
                   (x' ⟨z.1, Finset.mem_of_mem_erase z.2⟩)) *
         (∏ z : P.downSubtree origin v, K z.1 (x' z) (wV z)))
        else 0)
    · refine Finset.sum_congr rfl fun v_img _ => ?_
      by_cases hvi : v_img = x' ⟨v, P.self_mem_downSubtree origin v⟩
      · subst hvi; simp
      · simp [hvi, Ne.symm hvi]
    · simp
  · intro x_sub
    unfold compFullLaw
    simp only [↓reduceIte]
    refine congrArg₂ (· * ·) rfl (congrArg₂ (· * ·) ?_ ?_)
    · refine Fintype.prod_equiv
        (Equiv.subtypeEquivRight (fun z => by rw [hsub_eq])) _ _ fun z => ?_
      have hzer : z.1 ∈ (P.downSubtree origin v).erase v := by rw [← hsub_eq]; exact z.2
      have hpar_eq := P.parent_reroot_child hv hzer
      dsimp only [eX, Equiv.piCongrLeft', Equiv.subtypeEquivRight]
      congr 1
      congr 1
      exact Subtype.ext hpar_eq
    · refine Fintype.prod_equiv
        (Equiv.subtypeEquivRight (fun z => by rw [hsub_eq])) _ _ fun z => ?_
      rfl

/-- Corollary 1 of master rerooting: exact marginal of `(X_y, W_J)` is `ν(Y) * subtreeL y Y wJ`. -/
theorem marginal_jointExpLaw_firstImg_subLabels {n : ℕ} (H : PrunedHost n) (P : ConnectedPiece I)
    (origin : I) (flip : Bool) {K : LabelKernels P n} (hK : IsValidKernels H P flip K)
    (y : I) (Y : Fin n) (wJ : SubLabels P n (P.downSubtree origin y)) :
    marginal (jointExpLaw H P origin flip K)
      (fun ω => (ω.1 y, restrictLabels (P.downSubtree origin y) ω.2)) (Y, wJ) =
      H.nuClass (P.hostSide flip y) Y * subtreeL H P origin K y Y wJ := by
  classical
  let β_v : P.nbrs y → Type := fun v =>
    if v.1 ∈ P.children origin y then SubLabels P n (P.downSubtree origin v.1) else Unit
  let obs_v : ∀ v : P.nbrs y,
      ((P.downSubtree y v.1 → Fin n) × SubLabels P n (P.downSubtree y v.1)) → β_v v :=
    fun v ω_v =>
      if hv : v.1 ∈ P.children origin y then
        cast (by simp [β_v, hv])
          (fun z : P.downSubtree origin v.1 =>
            ω_v.2 ⟨z.1, (P.downSubtree_reroot_child hv).symm ▸ z.2⟩)
      else cast (by simp [β_v, hv]) ()
  let bv : ∀ v : P.nbrs y, β_v v := fun v =>
    if hv : v.1 ∈ P.children origin y then
      cast (by simp [β_v, hv]) (restrictSubLabels (P.downSubtree_child_ssubset hv).subset wJ)
    else cast (by simp [β_v, hv]) ()
  have heq_obs : ∀ ω : (I → Fin n) × AllLabels P n,
      (ω.1 y, restrictLabels (P.downSubtree origin y) ω.2) = (Y, wJ) ↔
      (ω.1 y, ω.2 y, fun v : P.nbrs y => obs_v v (fun z => ω.1 z.1, fun z => ω.2 z.1)) =
        (Y, wJ ⟨y, P.self_mem_downSubtree origin y⟩, bv) := by
    intro ω
    constructor
    · intro h
      rcases Prod.mk.inj h with ⟨hY, hw⟩
      refine Prod.ext hY (Prod.ext ?_ ?_)
      · exact congrFun hw ⟨y, P.self_mem_downSubtree origin y⟩
      · funext v
        dsimp only [obs_v, bv]
        split_ifs with hv
        · congr 1
          funext z
          exact congrFun hw ⟨z.1, (P.downSubtree_child_ssubset hv).subset z.2⟩
        · rfl
    · intro h
      rcases Prod.mk.inj h with ⟨hY, h2⟩
      rcases Prod.mk.inj h2 with ⟨hfy, hrest⟩
      refine Prod.ext hY ?_
      funext ⟨z, hz⟩
      by_cases hzy : z = y
      · subst hzy; exact hfy
      · obtain ⟨c, hc, hzc⟩ := P.exists_child_of_mem_downSubtree_ne hz hzy
        have hc_nb : c ∈ P.nbrs y := P.children_subset_nbrs origin y hc
        have hvc := congrFun hrest ⟨c, hc_nb⟩
        dsimp only [obs_v, bv] at hvc
        simp only [hc, ↓reduceDIte] at hvc
        have hvc' := (cast_inj _).mp hvc
        exact congrFun hvc' ⟨z, hzc⟩
  have hmarg_eq : marginal (jointExpLaw H P origin flip K)
      (fun ω => (ω.1 y, restrictLabels (P.downSubtree origin y) ω.2)) (Y, wJ) =
      marginal (jointExpLaw H P origin flip K)
      (fun ω => (ω.1 y, ω.2 y,
        fun v : P.nbrs y => obs_v v (fun z => ω.1 z.1, fun z => ω.2 z.1)))
      (Y, wJ ⟨y, P.self_mem_downSubtree origin y⟩, bv) := by
    unfold marginal
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h : (ω.1 y, restrictLabels (P.downSubtree origin y) ω.2) = (Y, wJ)
    · simp [h, (heq_obs ω).mp h]
    · simp [h, mt (heq_obs ω).mpr h]
  rw [hmarg_eq]
  have hrer := marginal_jointExpLaw_reroot H P origin y flip K (fun f => f) obs_v Y
    (wJ ⟨y, P.self_mem_downSubtree origin y⟩) bv
  rw [hrer]
  have hK_id : marginal (K y Y) (fun f => f) (wJ ⟨y, P.self_mem_downSubtree origin y⟩) =
      K y Y (wJ ⟨y, P.self_mem_downSubtree origin y⟩) := by
    unfold marginal
    rw [Finset.sum_eq_single (wJ ⟨y, P.self_mem_downSubtree origin y⟩)
      (fun f _ hf => by simp [hf]) (fun h => (h (Finset.mem_univ _)).elim)]
    simp
  rw [hK_id, subtreeL_eq_mul_prod_children H P origin K y Y wJ, mul_assoc]
  by_cases hnu : 0 < H.nuClass (P.hostSide flip y) Y
  · obtain ⟨hYd, hYs⟩ := H.degH_pos_of_nuClass_pos hnu
    congr 2
    have hfactor : ∀ v : P.nbrs y,
        marginal (fun ω_v => H.transP Y (ω_v.1 ⟨v.1, P.self_mem_downSubtree y v.1⟩) *
          compFullLaw H P y v.1 K (ω_v.1 ⟨v.1, P.self_mem_downSubtree y v.1⟩) ω_v) (obs_v v) (bv v) =
        if hv : v.1 ∈ P.children origin y then
          subtreeK H P origin K v.1 Y (restrictSubLabels (P.downSubtree_child_ssubset hv).subset wJ)
        else 1 := by
      intro v
      by_cases hv : v.1 ∈ P.children origin y
      · simp only [hv, ↓reduceDIte]
        rw [← marginal_compFullLaw_child_labels H P hv K Y
          (restrictSubLabels (P.downSubtree_child_ssubset hv).subset wJ)]
        unfold marginal
        refine Finset.sum_congr rfl fun ω_v _ => ?_
        have hiff : obs_v v ω_v = bv v ↔
            (fun z : P.downSubtree origin v.1 =>
              ω_v.2 ⟨z.1, (P.downSubtree_reroot_child hv).symm ▸ z.2⟩) =
            restrictSubLabels (P.downSubtree_child_ssubset hv).subset wJ := by
          dsimp only [obs_v, bv]; simp only [hv, ↓reduceDIte]; exact cast_inj _
        by_cases he : obs_v v ω_v = bv v
        · simp [he, hiff.mp he]
        · simp [he, mt hiff.mpr he]
      · simp only [hv, ↓reduceDIte]
        have htriv : ∀ ω_v, obs_v v ω_v = bv v := fun ω_v => by
          dsimp only [obs_v, bv]; simp [hv]
        unfold marginal
        simp only [htriv, ↓reduceIte]
        exact sum_transP_mul_compFullLaw H P y flip hK v hYd hYs
    simp_rw [hfactor]
    rw [Finset.prod_coe_sort (P.nbrs y)
        (fun v => if hv : v ∈ P.children origin y then
          subtreeK H P origin K v Y (restrictSubLabels (P.downSubtree_child_ssubset hv).subset wJ)
          else 1)]
    rw [← Finset.prod_subset (P.children_subset_nbrs origin y) (fun v _ hv => by simp [hv])]
    rw [← Finset.prod_coe_sort (P.children origin y)]
    refine Finset.prod_congr rfl fun c _ => by simp [c.2]
  · have hnu0 : H.nuClass (P.hostSide flip y) Y = 0 :=
      le_antisymm (not_lt.mp hnu) (H.nuClass_nonneg _ _)
    rw [hnu0, zero_mul, zero_mul]

/-- Corollary 2 of master rerooting: exact marginal of `(X_{parent y}, W_J)` for `y ≠ origin`
is `ν(c) * subtreeK y c wJ`. -/
theorem marginal_jointExpLaw_anchor_subLabels {n : ℕ} (H : PrunedHost n) (P : ConnectedPiece I)
    (origin : I) (flip : Bool) {K : LabelKernels P n} (hK : IsValidKernels H P flip K)
    {y : I} (hy : y ≠ origin) (c : Fin n) (wJ : SubLabels P n (P.downSubtree origin y)) :
    marginal (jointExpLaw H P origin flip K)
      (fun ω => (ω.1 (P.parent origin y), restrictLabels (P.downSubtree origin y) ω.2)) (c, wJ) =
      H.nuClass (P.hostSide flip (P.parent origin y)) c * subtreeK H P origin K y c wJ := by
  classical
  set p := P.parent origin y
  have hy_child : y ∈ P.children origin p :=
    (P.mem_children_iff origin p y).mpr (P.isParent_parent origin hy)
  have hy_nb : y ∈ P.nbrs p := P.children_subset_nbrs origin p hy_child
  let β_v : P.nbrs p → Type := fun v =>
    if v.1 = y then SubLabels P n (P.downSubtree origin y) else Unit
  let obs_v : ∀ v : P.nbrs p,
      ((P.downSubtree p v.1 → Fin n) × SubLabels P n (P.downSubtree p v.1)) → β_v v :=
    fun v ω_v =>
      if hv : v.1 = y then
        cast (by simp [β_v, hv])
          (fun z : P.downSubtree origin y =>
            ω_v.2 ⟨z.1, by rw [hv, P.downSubtree_reroot_child hy_child]; exact z.2⟩)
      else cast (by simp [β_v, hv]) ()
  let bv : ∀ v : P.nbrs p, β_v v := fun v =>
    if hv : v.1 = y then cast (by simp [β_v, hv]) wJ else cast (by simp [β_v, hv]) ()
  have heq_obs : ∀ ω : (I → Fin n) × AllLabels P n,
      (ω.1 p, restrictLabels (P.downSubtree origin y) ω.2) = (c, wJ) ↔
      (ω.1 p, (), fun v : P.nbrs p => obs_v v (fun z => ω.1 z.1, fun z => ω.2 z.1)) =
        (c, (), bv) := by
    intro ω
    constructor
    · intro h
      rcases Prod.mk.inj h with ⟨hc, hw⟩
      refine Prod.ext hc (Prod.ext rfl ?_)
      funext v
      dsimp only [obs_v, bv]
      split_ifs with hv
      · congr 1
      · rfl
    · intro h
      rcases Prod.mk.inj h with ⟨hc, h2⟩
      have hrest := (Prod.mk.inj h2).2
      refine Prod.ext hc ?_
      have hvy := congrFun hrest ⟨y, hy_nb⟩
      dsimp only [obs_v, bv] at hvy
      simp only [↓reduceDIte] at hvy
      exact (cast_inj _).mp hvy
  have hmarg_eq : marginal (jointExpLaw H P origin flip K)
      (fun ω => (ω.1 p, restrictLabels (P.downSubtree origin y) ω.2)) (c, wJ) =
      marginal (jointExpLaw H P origin flip K)
      (fun ω => (ω.1 p, (),
        fun v : P.nbrs p => obs_v v (fun z => ω.1 z.1, fun z => ω.2 z.1)))
      (c, (), bv) := by
    unfold marginal
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h : (ω.1 p, restrictLabels (P.downSubtree origin y) ω.2) = (c, wJ)
    · simp [h, (heq_obs ω).mp h]
    · simp [h, mt (heq_obs ω).mpr h]
  rw [hmarg_eq, marginal_jointExpLaw_reroot H P origin p flip K (fun _ => ()) obs_v c () bv]
  by_cases hnu : 0 < H.nuClass (P.hostSide flip p) c
  · obtain ⟨hcd, hcs⟩ := H.degH_pos_of_nuClass_pos hnu
    have hK_unit : marginal (K p c) (fun _ => ()) () = 1 := by
      unfold marginal; simp [(hK.2 p c hcd hcs).1.2]
    rw [hK_unit, mul_one]
    congr 1
    have hfactor : ∀ v : P.nbrs p,
        marginal (fun ω_v => H.transP c (ω_v.1 ⟨v.1, P.self_mem_downSubtree p v.1⟩) *
          compFullLaw H P p v.1 K (ω_v.1 ⟨v.1, P.self_mem_downSubtree p v.1⟩) ω_v) (obs_v v) (bv v) =
        if v = ⟨y, hy_nb⟩ then subtreeK H P origin K y c wJ else 1 := by
      intro v
      by_cases hv : v = ⟨y, hy_nb⟩
      · subst hv
        simp only [↓reduceIte]
        rw [← marginal_compFullLaw_child_labels H P hy_child K c wJ]
        unfold marginal
        refine Finset.sum_congr rfl fun ω_v _ => ?_
        have hiff : obs_v ⟨y, hy_nb⟩ ω_v = bv ⟨y, hy_nb⟩ ↔
            (fun z : P.downSubtree origin y =>
              ω_v.2 ⟨z.1, (P.downSubtree_reroot_child hy_child).symm ▸ z.2⟩) = wJ := by
          dsimp only [obs_v, bv]; simp only [↓reduceDIte]; exact cast_inj _
        by_cases he : obs_v ⟨y, hy_nb⟩ ω_v = bv ⟨y, hy_nb⟩
        · simp [he, hiff.mp he]
        · simp [he, mt hiff.mpr he]
      · have hv1 : v.1 ≠ y := fun h => hv (Subtype.ext h)
        simp only [hv, ↓reduceIte]
        have htriv : ∀ ω_v, obs_v v ω_v = bv v := fun ω_v => by
          dsimp only [obs_v, bv]; simp [hv1]
        unfold marginal
        simp only [htriv, ↓reduceIte]
        exact sum_transP_mul_compFullLaw H P p flip hK v hcd hcs
    simp_rw [hfactor]
    simp
  · have hnu0 : H.nuClass (P.hostSide flip p) c = 0 :=
      le_antisymm (not_lt.mp hnu) (H.nuClass_nonneg _ _)
    rw [hnu0, zero_mul, zero_mul, zero_mul]

/-- Exact stationary marginal of `W_J` under `jointExpLaw`: `σ_J(wJ) = ∑ Y, ν(Y) * L_J(wJ | Y)`. -/
lemma marginal_jointExpLaw_subLabels {n : ℕ} (H : PrunedHost n) (P : ConnectedPiece I)
    (origin : I) (flip : Bool) {K : LabelKernels P n} (hK : IsValidKernels H P flip K)
    (y : I) (wJ : SubLabels P n (P.downSubtree origin y)) :
    marginal (jointExpLaw H P origin flip K)
      (fun ω => restrictLabels (P.downSubtree origin y) ω.2) wJ =
      ∑ Y : Fin n, H.nuClass (P.hostSide flip y) Y * subtreeL H P origin K y Y wJ := by
  simp_rw [← marginal_jointExpLaw_firstImg_subLabels H P origin flip hK y _ wJ]
  unfold marginal
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hw : restrictLabels (P.downSubtree origin y) ω.2 = wJ
  · simp only [hw, ↓reduceIte, Prod.mk.injEq, and_true]
    simp
  · simp [hw]

/-- Exact formula for `likelihoodRatio` of proper downward subtree `F = P.downSubtree origin u`:
when `0 < ν(c)`, `R_F(c, w_F) = K_F(w_F | c) / σ_F(w_F)`. -/
lemma likelihoodRatio_eq_subtreeK_div_sigma {n : ℕ} (H : PrunedHost n) (P : ConnectedPiece I)
    (origin : I) (flip : Bool) {K : LabelKernels P n} (hK : IsValidKernels H P flip K)
    {u : I} (hu : u ≠ origin) {c : Fin n} (hc : 0 < H.nuClass (P.hostSide flip (P.parent origin u)) c)
    (wF : SubLabels P n (P.downSubtree origin u)) :
    likelihoodRatio (jointExpLaw H P origin flip K)
      (fun ω => ω.1 (P.parent origin u))
      (fun ω => restrictLabels (P.downSubtree origin u) ω.2) c wF =
    subtreeK H P origin K u c wF /
      marginal (jointExpLaw H P origin flip K)
        (fun ω => restrictLabels (P.downSubtree origin u) ω.2) wF := by
  unfold likelihoodRatio
  rw [marginal_jointExpLaw_anchor_subLabels H P origin flip hK hu c wF]
  have hmargC : marginal (jointExpLaw H P origin flip K)
      (fun ω => ω.1 (P.parent origin u)) c =
      H.nuClass (P.hostSide flip (P.parent origin u)) c := by
    have h1 : marginal (jointExpLaw H P origin flip K) (fun ω => ω.1 (P.parent origin u)) c =
        marginal (H.walkLaw P origin flip) (fun x => x (P.parent origin u)) c := by
      classical
      unfold marginal jointExpLaw kernelBind
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x (P.parent origin u) = c
      · simp only [hx, ↓reduceIte, ← Finset.mul_sum]
        by_cases hpos : 0 < H.walkLaw P origin flip x
        · have hprop := (H.walkLaw_pos_properties P origin flip hpos).1
          rw [(indepLabelLaw_isProb (fun z => (hK.2 z (x z) (hprop z).1 (hprop z).2).1)).2, mul_one]
        · have h0 : H.walkLaw P origin flip x = 0 :=
            le_antisymm (not_lt.mp hpos) (H.walkLaw_nonneg P origin flip x)
          rw [h0, zero_mul]
      · simp [hx]
    rw [h1, H.walkLaw_marginal P origin (P.parent origin u) flip]
    rfl
  rw [hmargC, mul_div_cancel_left₀ _ (ne_of_gt hc)]

end TreeExperiment

/-! ## Section 4: Standard §4 Label Kernels, §8.3 Conditioned-Pair Kernel, and `InductionInputs` -/

section LabelKernelsAndInputs

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Tail labels `i ↦ f (i + 1)` at position `z` (for `z ∈ B`, removing the first ordinary label). -/
def tailLabel (P : ConnectedPiece I) (z : I) {n : ℕ} (f : Fin (P.r z) → Fin n) :
    Fin (P.r z - 1) → Fin n :=
  fun i => f ⟨i.1 + 1, by have := P.r_pos z; omega⟩

/-- First label `f 0` at position `z` (well-defined since `1 ≤ P.r z`). -/
def firstLabel (P : ConnectedPiece I) (z : I) {n : ℕ} (f : Fin (P.r z) → Fin n) : Fin n :=
  f ⟨0, P.r_pos z⟩

/-- Canonical bijection splitting `Fin (P.r z) → Fin n` into `(firstLabel, tailLabel)`. -/
def splitFirstLabelEquiv (P : ConnectedPiece I) (z : I) (n : ℕ) :
    (Fin (P.r z) → Fin n) ≃ Fin n × (Fin (P.r z - 1) → Fin n) where
  toFun f := (firstLabel P z f, tailLabel P z f)
  invFun p i := if hi : i.1 = 0 then p.1 else p.2 ⟨i.1 - 1, by have := P.r_pos z; omega⟩
  left_inv f := by
    funext i
    dsimp only [firstLabel, tailLabel]
    by_cases hi : i.1 = 0
    · simp only [hi, ↓reduceDIte]; congr 1; exact Fin.ext hi.symm
    · simp only [hi, ↓reduceDIte]
      have hidx : (⟨i.1 - 1 + 1, by have := P.r_pos z; omega⟩ : Fin (P.r z)) = i :=
        Fin.ext (by dsimp only; omega)
      rw [hidx]
  right_inv p := by
    rcases p with ⟨a, t⟩
    refine Prod.ext (by simp [firstLabel]) ?_
    funext i
    simp [tailLabel]

/-- Tail kernel at a `B`-position `z`: ordinary if `r_z ≤ 2`, conditioned `(r_z - 1)`-list if `r_z ≥ 3`. -/
noncomputable def stdTailKernel {n q : ℕ} (H : PrunedHost n) (S : ScoreSystem H q)
    (P : ConnectedPiece I) (z : I) (x : Fin n) (t : Fin (P.r z - 1) → Fin n) : ℝ :=
  if P.r z ≤ 2 then ∏ i : Fin (P.r z - 1), H.transP x (t i)
  else S.conditionedListKernel (P.r z - 1) x t

/-- Standard Section 4 label kernel at position `z` (`powers.tex`, §4 lines 645–650):
- `z ∈ A, r_z = q`: conditioned `q`-list;
- `z ∈ A, r_z < q`: `r_z` independent ordinary `H`-steps;
- `z ∈ B`: first ordinary `H`-step independently of `stdTailKernel`. -/
noncomputable def stdLabelKernel {n q : ℕ} (H : PrunedHost n) (S : ScoreSystem H q)
    (P : ConnectedPiece I) (z : I) (x : Fin n) (f : Fin (P.r z) → Fin n) : ℝ :=
  if P.isA z then
    if hq : P.r z = q then
      S.conditionedListKernel q x (f ∘ finCongr hq.symm)
    else
      ∏ i : Fin (P.r z), H.transP x (f i)
  else
    H.transP x (firstLabel P z f) * stdTailKernel H S P z x (tailLabel P z f)

/-- Comparison probability `ρ_z` for the standard Section 4 label law at `z`. -/
noncomputable def stdLabelComp {n q : ℕ} (H : PrunedHost n) (S : ScoreSystem H q)
    (P : ConnectedPiece I) (flip : Bool) (z : I) (f : Fin (P.r z) → Fin n) : ℝ :=
  if P.isA z then
    if hq : P.r z = q then
      S.mu (P.hostSide flip z) q (f ∘ finCongr hq.symm)
    else
      ∏ i : Fin (P.r z), H.nuClass (!(P.hostSide flip z)) (f i)
  else
    H.nuClass (!(P.hostSide flip z)) (firstLabel P z f) *
      if P.r z ≤ 2 then
        ∏ i : Fin (P.r z - 1), H.nuClass (!(P.hostSide flip z)) (tailLabel P z f i)
      else
        S.mu (P.hostSide flip z) (P.r z - 1) (tailLabel P z f)

/-- Denominator `B_z(x)` for the standard Section 4 label law at `z`. -/
noncomputable def stdLabelDenom {n q : ℕ} {H : PrunedHost n} (S : ScoreSystem H q)
    (P : ConnectedPiece I) (z : I) (x : Fin n) : ℝ :=
  if P.isA z then
    if P.r z = q then S.DeltaScore x else 1
  else
    if P.r z ≤ 2 then 1 else S.DScore (P.r z - 1) x

/-- Conditioned-pair kernel at a position `y` with `P.r y = 2` (used in §8.3). -/
noncomputable def condPairKernel {n q : ℕ} (H : PrunedHost n) (S : ScoreSystem H q)
    (P : ConnectedPiece I) (y : I) (hy : P.r y = 2) (x : Fin n) (f : Fin (P.r y) → Fin n) : ℝ :=
  S.conditionedListKernel 2 x (f ∘ finCongr hy.symm)

/-- Comparison probability for the conditioned-pair kernel at `y` (`P.r y = 2`). -/
noncomputable def condPairComp {n q : ℕ} (H : PrunedHost n) (S : ScoreSystem H q)
    (P : ConnectedPiece I) (flip : Bool) (y : I) (hy : P.r y = 2) (f : Fin (P.r y) → Fin n) : ℝ :=
  S.mu (P.hostSide flip y) 2 (f ∘ finCongr hy.symm)

/-- Modified Section 8.3 label kernels replacing `stdLabelKernel` at `y` with `condPairKernel`. -/
noncomputable def modLabelKernels {n q : ℕ} (H : PrunedHost n) (S : ScoreSystem H q)
    (P : ConnectedPiece I) (y : I) (hy : P.r y = 2) : LabelKernels P n :=
  Function.update (stdLabelKernel H S P) y (condPairKernel H S P y hy)

lemma stdTailKernel_isProb {n q : ℕ} (H : PrunedHost n) (S : ScoreSystem H q)
    (P : ConnectedPiece I) (hr : ∀ z, P.r z ≤ q) (z : I) {x : Fin n} (hd : 0 < H.degH x) :
    IsProb (stdTailKernel H S P z x) := by
  unfold stdTailKernel
  split_ifs with h2
  · refine ⟨fun t => Finset.prod_nonneg fun _ _ => H.transP_nonneg _ _, ?_⟩
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun _ _ => (H.transP_isProb_of_degH_pos hd).2
  · have hge2 : 2 ≤ P.r z - 1 := by omega
    have hle : P.r z - 1 ≤ q := by have := hr z; omega
    exact S.conditionedListKernel_isProb hge2 hle x

lemma stdLabelKernel_isValid {n q : ℕ} (H : PrunedHost n) (S : ScoreSystem H q)
    (P : ConnectedPiece I) (flip : Bool) (hr : ∀ z, P.r z ≤ q) :
    IsValidKernels H P flip (stdLabelKernel H S P) := by
  have hnonneg : ∀ z v g, 0 ≤ stdLabelKernel H S P z v g := by
    intro z v g
    unfold stdLabelKernel
    split_ifs with hA hq
    · exact (S.conditionedListKernel_isProb S.q_ge_two le_rfl v).1 _
    · exact Finset.prod_nonneg fun _ _ => H.transP_nonneg _ _
    · refine mul_nonneg (H.transP_nonneg _ _) ?_
      unfold stdTailKernel
      split_ifs with h2
      · exact Finset.prod_nonneg fun _ _ => H.transP_nonneg _ _
      · exact (S.conditionedListKernel_isProb (by omega) (by have := hr z; omega) v).1 _
  refine ⟨hnonneg, fun z v hd _ => ⟨⟨hnonneg z v, ?_⟩, ?_⟩⟩
  · unfold stdLabelKernel
    split_ifs with hA hq
    · have heq := Fintype.sum_equiv (Equiv.arrowCongr (finCongr hq) (Equiv.refl (Fin n)))
        (fun f : Fin (P.r z) → Fin n => S.conditionedListKernel q v (f ∘ finCongr hq.symm))
        (S.conditionedListKernel q v) (fun _ => rfl)
      rw [heq]
      exact (S.conditionedListKernel_isProb S.q_ge_two le_rfl v).2
    · rw [← Fintype.prod_sum]
      exact Finset.prod_eq_one fun _ _ => (H.transP_isProb_of_degH_pos hd).2
    · have heq := Fintype.sum_equiv (splitFirstLabelEquiv P z n)
        (fun f => H.transP v (firstLabel P z f) * stdTailKernel H S P z v (tailLabel P z f))
        (fun p => H.transP v p.1 * stdTailKernel H S P z v p.2) (fun _ => rfl)
      rw [heq, Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, (stdTailKernel_isProb H S P hr z hd).2, mul_one]
      exact (H.transP_isProb_of_degH_pos hd).2
  · intro g hg i
    unfold stdLabelKernel at hg
    split_ifs at hg with hA hq
    · have hsupp := S.conditionedListKernel_support S.q_ge_two le_rfl v hg
      have := hsupp.2 (finCongr hq i)
      simpa using this
    · have hi_pos : 0 < H.transP v (g i) := by
        by_contra h0
        have heq0 : H.transP v (g i) = 0 := le_antisymm (not_lt.mp h0) (H.transP_nonneg _ _)
        have hp0 : ∏ j : Fin (P.r z), H.transP v (g j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) heq0
        linarith
      exact H.subH_le (H.adj_of_transP_pos hi_pos)
    · have h1_pos : 0 < H.transP v (firstLabel P z g) := by
        by_contra h0
        have heq0 : H.transP v (firstLabel P z g) = 0 := le_antisymm (not_lt.mp h0) (H.transP_nonneg _ _)
        rw [heq0, zero_mul] at hg; exact lt_irrefl 0 hg
      have h2_pos : 0 < stdTailKernel H S P z v (tailLabel P z g) := by
        by_contra h0
        have heq0 : stdTailKernel H S P z v (tailLabel P z g) = 0 :=
          le_antisymm (not_lt.mp h0) ((stdTailKernel_isProb H S P hr z hd).1 _)
        rw [heq0, mul_zero] at hg; exact lt_irrefl 0 hg
      by_cases hi0 : i.1 = 0
      · have : i = ⟨0, P.r_pos z⟩ := Fin.ext hi0
        rw [this]; exact H.subH_le (H.adj_of_transP_pos h1_pos)
      · unfold stdTailKernel at h2_pos
        let j : Fin (P.r z - 1) := ⟨i.1 - 1, by omega⟩
        have hgj : tailLabel P z g j = g i := by
          unfold tailLabel; congr 1; exact Fin.ext (by dsimp [j]; omega)
        rw [← hgj]
        split_ifs at h2_pos with h2
        · have hj_pos : 0 < H.transP v (tailLabel P z g j) := by
            by_contra h0
            have heq0 : H.transP v (tailLabel P z g j) = 0 := le_antisymm (not_lt.mp h0) (H.transP_nonneg _ _)
            have hp0 : ∏ k : Fin (P.r z - 1), H.transP v (tailLabel P z g k) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ j) heq0
            linarith
          exact H.subH_le (H.adj_of_transP_pos hj_pos)
        · exact (S.conditionedListKernel_support (by omega) (by have := hr z; omega) v h2_pos).2 j

lemma stdLabelComp_isProb {n q : ℕ} (H : PrunedHost n) (S : ScoreSystem H q)
    (P : ConnectedPiece I) (flip : Bool) (hr : ∀ z, P.r z ≤ q) (z : I) :
    IsProb (stdLabelComp H S P flip z) := by
  have hnonneg : ∀ f, 0 ≤ stdLabelComp H S P flip z f := by
    intro f
    unfold stdLabelComp
    cases hA : P.isA z
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine mul_nonneg (H.nuClass_nonneg _ _) ?_
      split_ifs with h2
      · exact Finset.prod_nonneg fun _ _ => H.nuClass_nonneg _ _
      · exact (S.mu_isProb _ (P.r z - 1) (by omega) (by have := hr z; omega)).1 _
    · simp only [↓reduceIte]
      split_ifs with hq
      · exact (S.mu_isProb _ q S.q_ge_two le_rfl).1 _
      · exact Finset.prod_nonneg fun _ _ => H.nuClass_nonneg _ _
  refine ⟨hnonneg, ?_⟩
  unfold stdLabelComp
  cases hA : P.isA z
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have heq := Fintype.sum_equiv (splitFirstLabelEquiv P z n)
      (fun f => H.nuClass (!(P.hostSide flip z)) (firstLabel P z f) *
        if P.r z ≤ 2 then ∏ i : Fin (P.r z - 1), H.nuClass (!(P.hostSide flip z)) (tailLabel P z f i)
        else S.mu (P.hostSide flip z) (P.r z - 1) (tailLabel P z f))
      (fun p => H.nuClass (!(P.hostSide flip z)) p.1 *
        if P.r z ≤ 2 then ∏ i : Fin (P.r z - 1), H.nuClass (!(P.hostSide flip z)) (p.2 i)
        else S.mu (P.hostSide flip z) (P.r z - 1) p.2) (fun _ => rfl)
    rw [heq, Fintype.sum_prod_type]
    have htail : ∑ t : Fin (P.r z - 1) → Fin n,
        (if P.r z ≤ 2 then ∏ i : Fin (P.r z - 1), H.nuClass (!(P.hostSide flip z)) (t i)
         else S.mu (P.hostSide flip z) (P.r z - 1) t) = 1 := by
      split_ifs with h2
      · rw [← Fintype.prod_sum]
        exact Finset.prod_eq_one fun _ _ => (H.nuClass_isProb _).2
      · exact (S.mu_isProb _ (P.r z - 1) (by omega) (by have := hr z; omega)).2
    simp_rw [← Finset.mul_sum, htail, mul_one]
    exact (H.nuClass_isProb _).2
  · simp only [↓reduceIte]
    split_ifs with hq
    · have heq := Fintype.sum_equiv (Equiv.arrowCongr (finCongr hq) (Equiv.refl (Fin n)))
        (fun f : Fin (P.r z) → Fin n => S.mu (P.hostSide flip z) q (f ∘ finCongr hq.symm))
        (S.mu (P.hostSide flip z) q) (fun _ => rfl)
      rw [heq]
      exact (S.mu_isProb _ q S.q_ge_two le_rfl).2
    · rw [← Fintype.prod_sum]
      exact Finset.prod_eq_one fun _ _ => (H.nuClass_isProb _).2

lemma condPairKernel_isProb {n q : ℕ} (H : PrunedHost n) (S : ScoreSystem H q)
    (P : ConnectedPiece I) (y : I) (hy : P.r y = 2) (x : Fin n) :
    IsProb (condPairKernel H S P y hy x) := by
  refine ⟨fun f => (S.conditionedListKernel_isProb le_rfl S.q_ge_two x).1 _, ?_⟩
  have heq := Fintype.sum_equiv (Equiv.arrowCongr (finCongr hy) (Equiv.refl (Fin n)))
    (condPairKernel H S P y hy x) (S.conditionedListKernel 2 x) (fun _ => rfl)
  rw [heq]
  exact (S.conditionedListKernel_isProb le_rfl S.q_ge_two x).2

lemma condPairComp_isProb {n q : ℕ} (H : PrunedHost n) (S : ScoreSystem H q)
    (P : ConnectedPiece I) (flip : Bool) (y : I) (hy : P.r y = 2) :
    IsProb (condPairComp H S P flip y hy) := by
  refine ⟨fun f => (S.mu_isProb _ 2 le_rfl S.q_ge_two).1 _, ?_⟩
  have heq := Fintype.sum_equiv (Equiv.arrowCongr (finCongr hy) (Equiv.refl (Fin n)))
    (condPairComp H S P flip y hy) (S.mu (P.hostSide flip y) 2) (fun _ => rfl)
  rw [heq]
  exact (S.mu_isProb _ 2 le_rfl S.q_ge_two).2

lemma modLabelKernels_isValid {n q : ℕ} (H : PrunedHost n) (S : ScoreSystem H q)
    (P : ConnectedPiece I) (flip : Bool) (hr : ∀ z, P.r z ≤ q) (y : I) (hy : P.r y = 2) :
    IsValidKernels H P flip (modLabelKernels H S P y hy) := by
  have hstd := stdLabelKernel_isValid H S P flip hr
  refine ⟨fun z v g => ?_, fun z v hd hs => ?_⟩
  · unfold modLabelKernels
    by_cases hzy : z = y
    · subst hzy; simp only [Function.update_self]; exact (condPairKernel_isProb H S P z hy v).1 g
    · simp only [Function.update_of_ne hzy]; exact hstd.1 z v g
  · unfold modLabelKernels
    by_cases hzy : z = y
    · subst hzy
      simp only [Function.update_self]
      refine ⟨condPairKernel_isProb H S P z hy v, fun g hg i => ?_⟩
      have hsupp := S.conditionedListKernel_support le_rfl S.q_ge_two v hg
      simpa using hsupp.2 (finCongr hy i)
    · simp only [Function.update_of_ne hzy]
      exact hstd.2 z v hd hs

/-- Uniform `eq:label` bound for `stdLabelKernel` (`powers.tex`, eq. (7)):
`K_z(x, f) ≤ C_lab * (p^{r_z})⁻¹ * ρ_z(f) / B_z(x)`. -/
theorem stdLabelKernel_bound {n q : ℕ} (H : PrunedHost n) (S : ScoreSystem H q)
    (P : ConnectedPiece I) (flip : Bool) (hr : ∀ z, P.r z ≤ q) (z : I)
    {x : Fin n} (hx : H.hostG.side x = P.hostSide flip z) (f : Fin (P.r z) → Fin n) :
    stdLabelKernel H S P z x f ≤
      (max 1 (H.c_hi / H.c_lo ^ 2) ^ q * max 1 S.c_unif⁻¹) *
        (H.p ^ P.r z)⁻¹ * stdLabelComp H S P flip z f / stdLabelDenom S P z x := by
  set C₁ := max 1 (H.c_hi / H.c_lo ^ 2)
  set C₂ := max 1 S.c_unif⁻¹
  have hC₁ : 1 ≤ C₁ := le_max_left 1 _
  have hC₂ : 1 ≤ C₂ := le_max_left 1 _
  have hC₁_trans : H.c_hi / H.c_lo ^ 2 ≤ C₁ := le_max_right 1 _
  have hstep : ∀ v : Fin n, H.transP x v ≤ C₁ * H.p⁻¹ * H.nuClass (!(P.hostSide flip z)) v := by
    intro v
    have hord := ordinaryLabelKernel_bound H (P.hostSide flip z) hx (fun _ => v)
    rw [pow_one, div_one] at hord
    unfold ordinaryLabelKernel ordinaryLabelComp at hord
    refine le_trans hord ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC₁_trans (inv_nonneg.mpr (le_of_lt H.p_pos)))
      (H.nuClass_nonneg _ _)
  have hprod_le : ∀ {ι : Type} (s : Finset ι) {a b : ι → ℝ},
      (∀ i ∈ s, 0 ≤ a i) → (∀ i ∈ s, a i ≤ b i) → ∏ i ∈ s, a i ≤ ∏ i ∈ s, b i := by
    classical
    intro ι s a b ha hab
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      exact mul_le_mul (hab i (Finset.mem_insert_self i s))
        (ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
            (fun j hj => hab j (Finset.mem_insert_of_mem hj)))
        (Finset.prod_nonneg fun j hj => ha j (Finset.mem_insert_of_mem hj))
        (le_trans (ha i (Finset.mem_insert_self i s)) (hab i (Finset.mem_insert_self i s)))
  have hprod_step : ∀ {k : ℕ} (_hk : k ≤ q) (g : Fin k → Fin n),
      ∏ i : Fin k, H.transP x (g i) ≤
        C₁ ^ k * (H.p ^ k)⁻¹ * ∏ i : Fin k, H.nuClass (!(P.hostSide flip z)) (g i) := by
    intro k _ g
    calc
      ∏ i : Fin k, H.transP x (g i)
          ≤ ∏ i : Fin k, (C₁ * H.p⁻¹ * H.nuClass (!(P.hostSide flip z)) (g i)) :=
            hprod_le Finset.univ (fun _ _ => H.transP_nonneg _ _) (fun i _ => hstep (g i))
      _ = (∏ _i : Fin k, (C₁ * H.p⁻¹)) * ∏ i : Fin k, H.nuClass (!(P.hostSide flip z)) (g i) :=
            Finset.prod_mul_distrib
      _ = C₁ ^ k * (H.p ^ k)⁻¹ * ∏ i : Fin k, H.nuClass (!(P.hostSide flip z)) (g i) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, inv_pow]
  have hC₁_pow_le : ∀ {k : ℕ}, k ≤ q → C₁ ^ k ≤ C₁ ^ q :=
    fun hk => pow_le_pow_right₀ hC₁ hk
  unfold stdLabelKernel stdLabelComp stdLabelDenom
  cases hA : P.isA z
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs with h2
    · rw [div_one]
      unfold stdTailKernel
      simp only [h2, ↓reduceIte]
      have h1 := hstep (firstLabel P z f)
      have h2' := hprod_step (by have := hr z; omega) (tailLabel P z f)
      have hmul := mul_le_mul h1 h2'
        (Finset.prod_nonneg fun _ _ => H.transP_nonneg _ _)
        (mul_nonneg (mul_nonneg (by linarith) (inv_nonneg.mpr (le_of_lt H.p_pos))) (H.nuClass_nonneg _ _))
      have hpow_p : H.p⁻¹ * (H.p ^ (P.r z - 1))⁻¹ = (H.p ^ P.r z)⁻¹ := by
        rw [← mul_inv, ← pow_succ', Nat.sub_add_cancel (P.r_pos z)]
      have hpow_C : C₁ * C₁ ^ (P.r z - 1) = C₁ ^ P.r z := by
        rw [← pow_succ', Nat.sub_add_cancel (P.r_pos z)]
      have hC_le : C₁ ^ P.r z ≤ C₁ ^ q * C₂ := by
        have := hC₁_pow_le (hr z); have : 0 ≤ C₁ ^ q := pow_nonneg (by linarith) _; nlinarith
      calc
        H.transP x (firstLabel P z f) * ∏ i : Fin (P.r z - 1), H.transP x (tailLabel P z f i)
            ≤ (C₁ * H.p⁻¹ * H.nuClass (!(P.hostSide flip z)) (firstLabel P z f)) *
              (C₁ ^ (P.r z - 1) * (H.p ^ (P.r z - 1))⁻¹ *
                ∏ i : Fin (P.r z - 1), H.nuClass (!(P.hostSide flip z)) (tailLabel P z f i)) := hmul
        _ = (C₁ * C₁ ^ (P.r z - 1)) * (H.p⁻¹ * (H.p ^ (P.r z - 1))⁻¹) *
            (H.nuClass (!(P.hostSide flip z)) (firstLabel P z f) *
              ∏ i : Fin (P.r z - 1), H.nuClass (!(P.hostSide flip z)) (tailLabel P z f i)) := by ring
        _ = C₁ ^ P.r z * (H.p ^ P.r z)⁻¹ *
            (H.nuClass (!(P.hostSide flip z)) (firstLabel P z f) *
              ∏ i : Fin (P.r z - 1), H.nuClass (!(P.hostSide flip z)) (tailLabel P z f i)) := by
            rw [hpow_C, hpow_p]
        _ ≤ (C₁ ^ q * C₂) * (H.p ^ P.r z)⁻¹ *
            (H.nuClass (!(P.hostSide flip z)) (firstLabel P z f) *
              ∏ i : Fin (P.r z - 1), H.nuClass (!(P.hostSide flip z)) (tailLabel P z f i)) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hC_le (inv_nonneg.mpr (pow_nonneg (le_of_lt H.p_pos) _)))
              (mul_nonneg (H.nuClass_nonneg _ _) (Finset.prod_nonneg fun _ _ => H.nuClass_nonneg _ _))
    · unfold stdTailKernel
      simp only [h2, ↓reduceIte]
      have h1 := hstep (firstLabel P z f)
      have hge2 : 2 ≤ P.r z - 1 := by omega
      have hleq : P.r z - 1 ≤ q := by have := hr z; omega
      have h2' := S.conditionedListKernel_bound hge2 hleq x (tailLabel P z f)
      rw [hx] at h2'
      have hmul := mul_le_mul h1 h2'
        ((S.conditionedListKernel_isProb hge2 hleq x).1 _)
        (mul_nonneg (mul_nonneg (by linarith) (inv_nonneg.mpr (le_of_lt H.p_pos))) (H.nuClass_nonneg _ _))
      have hpow_p : H.p⁻¹ * (H.p ^ (P.r z - 1))⁻¹ = (H.p ^ P.r z)⁻¹ := by
        rw [← mul_inv, ← pow_succ', Nat.sub_add_cancel (P.r_pos z)]
      have hC_le : C₁ * C₂ ≤ C₁ ^ q * C₂ := by
        have hq1 : 1 ≤ q := by have := S.q_ge_two; omega
        have : C₁ ≤ C₁ ^ q := by simpa using pow_le_pow_right₀ hC₁ hq1
        exact mul_le_mul_of_nonneg_right this (by linarith)
      have hfac : 0 ≤ (H.p ^ P.r z)⁻¹ *
          (H.nuClass (!(P.hostSide flip z)) (firstLabel P z f) *
            S.mu (P.hostSide flip z) (P.r z - 1) (tailLabel P z f)) /
          S.DScore (P.r z - 1) x :=
        div_nonneg (mul_nonneg (inv_nonneg.mpr (pow_nonneg (le_of_lt H.p_pos) _))
          (mul_nonneg (H.nuClass_nonneg _ _) ((S.mu_isProb _ _ hge2 hleq).1 _)))
          (le_of_lt (S.DScore_pos _ _))
      calc
        H.transP x (firstLabel P z f) * S.conditionedListKernel (P.r z - 1) x (tailLabel P z f)
            ≤ (C₁ * H.p⁻¹ * H.nuClass (!(P.hostSide flip z)) (firstLabel P z f)) *
              (C₂ * (H.p ^ (P.r z - 1))⁻¹ * S.mu (P.hostSide flip z) (P.r z - 1) (tailLabel P z f) /
                S.DScore (P.r z - 1) x) := hmul
        _ = (C₁ * C₂) * ((H.p⁻¹ * (H.p ^ (P.r z - 1))⁻¹) *
            (H.nuClass (!(P.hostSide flip z)) (firstLabel P z f) *
              S.mu (P.hostSide flip z) (P.r z - 1) (tailLabel P z f)) / S.DScore (P.r z - 1) x) := by ring
        _ = (C₁ * C₂) * ((H.p ^ P.r z)⁻¹ *
            (H.nuClass (!(P.hostSide flip z)) (firstLabel P z f) *
              S.mu (P.hostSide flip z) (P.r z - 1) (tailLabel P z f)) / S.DScore (P.r z - 1) x) := by
            rw [hpow_p]
        _ ≤ (C₁ ^ q * C₂) * ((H.p ^ P.r z)⁻¹ *
            (H.nuClass (!(P.hostSide flip z)) (firstLabel P z f) *
              S.mu (P.hostSide flip z) (P.r z - 1) (tailLabel P z f)) / S.DScore (P.r z - 1) x) :=
            mul_le_mul_of_nonneg_right hC_le hfac
        _ = C₁ ^ q * C₂ * (H.p ^ P.r z)⁻¹ *
            (H.nuClass (!(P.hostSide flip z)) (firstLabel P z f) *
              S.mu (P.hostSide flip z) (P.r z - 1) (tailLabel P z f)) / S.DScore (P.r z - 1) x := by ring
  · simp only [↓reduceIte]
    split_ifs with hq
    · subst hq
      have hb := S.conditionedListKernel_bound S.q_ge_two le_rfl x (f ∘ finCongr rfl)
      rw [hx] at hb
      refine le_trans hb ?_
      have h1 : C₂ ≤ C₁ ^ P.r z * C₂ := by
        have : 1 ≤ C₁ ^ P.r z := one_le_pow₀ hC₁
        nlinarith
      have hfac : 0 ≤ (H.p ^ P.r z)⁻¹ * S.mu (P.hostSide flip z) (P.r z) (f ∘ finCongr rfl) /
          S.DeltaScore x :=
        div_nonneg (mul_nonneg (inv_nonneg.mpr (pow_nonneg (le_of_lt H.p_pos) _))
          ((S.mu_isProb _ _ S.q_ge_two le_rfl).1 _)) (le_of_lt (S.DeltaScore_pos x))
      calc
        C₂ * (H.p ^ P.r z)⁻¹ * S.mu (P.hostSide flip z) (P.r z) (f ∘ finCongr rfl) / S.DeltaScore x
            = C₂ * ((H.p ^ P.r z)⁻¹ * S.mu (P.hostSide flip z) (P.r z) (f ∘ finCongr rfl) / S.DeltaScore x) := by ring
        _ ≤ (C₁ ^ P.r z * C₂) * ((H.p ^ P.r z)⁻¹ * S.mu (P.hostSide flip z) (P.r z) (f ∘ finCongr rfl) / S.DeltaScore x) :=
              mul_le_mul_of_nonneg_right h1 hfac
        _ = C₁ ^ P.r z * C₂ * (H.p ^ P.r z)⁻¹ * S.mu (P.hostSide flip z) (P.r z) (f ∘ finCongr rfl) / S.DeltaScore x := by ring
    · rw [div_one]
      refine le_trans (hprod_step (hr z) f) ?_
      have h1 : C₁ ^ P.r z ≤ C₁ ^ q * C₂ := by
        have := hC₁_pow_le (hr z)
        have : 0 ≤ C₁ ^ q := pow_nonneg (by linarith) _
        nlinarith
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (pow_nonneg (le_of_lt H.p_pos) _)))
        (Finset.prod_nonneg fun _ _ => H.nuClass_nonneg _ _)

/-- Exact `eq:label` bound for the Section 8.3 conditioned-pair kernel at `y` (`P.r y = 2`). -/
theorem condPairKernel_bound {n q : ℕ} (H : PrunedHost n) (S : ScoreSystem H q)
    (P : ConnectedPiece I) (flip : Bool) (y : I) (hy : P.r y = 2)
    {x : Fin n} (hx : H.hostG.side x = P.hostSide flip y) (f : Fin (P.r y) → Fin n) :
    condPairKernel H S P y hy x f ≤
      max 1 S.c_unif⁻¹ * (H.p ^ P.r y)⁻¹ * condPairComp H S P flip y hy f / S.DScore 2 x := by
  have hb := S.conditionedListKernel_bound le_rfl S.q_ge_two x (f ∘ finCongr hy.symm)
  rw [hx] at hb
  have hpow : H.p ^ P.r y = H.p ^ 2 := by rw [hy]
  unfold condPairKernel condPairComp
  rwa [hpow]

/-- Downward branch remainder type `o` at a `B`-position `z` (all labels in `downSubtree origin z`
except the first ordinary label `f_z 0`). -/
abbrev DownRem (P : ConnectedPiece I) (origin z : I) (n : ℕ) :=
  (Fin (P.r z - 1) → Fin n) × SubLabels P n ((P.downSubtree origin z).erase z)

/-- Extract the downward branch remainder `o` at `z` from full labels `f`. -/
noncomputable def downBranchRem (P : ConnectedPiece I) (origin z : I) {n : ℕ} (f : AllLabels P n) :
    DownRem P origin z n :=
  (tailLabel P z (f z), restrictLabels ((P.downSubtree origin z).erase z) f)

/-- Extract `DownRem` from `SubLabels P n (P.downSubtree origin z)`. -/
noncomputable def downBranchRemSub (P : ConnectedPiece I) (origin z : I) {n : ℕ}
    (wJ : SubLabels P n (P.downSubtree origin z)) : DownRem P origin z n :=
  (tailLabel P z (wJ ⟨z, P.self_mem_downSubtree origin z⟩),
   restrictSubLabels (Finset.erase_subset z _) wJ)

/-- Unrestricted conditional law `L_v(o)` of the downward branch remainder `o` at `z ∈ B` given
`X_z = v` (`powers.tex`, §4.1). -/
noncomputable def downBranchRemLaw {n q : ℕ} (H : PrunedHost n) (S : ScoreSystem H q)
    (P : ConnectedPiece I) (origin z : I) (v : Fin n) (o : DownRem P origin z n) : ℝ :=
  stdTailKernel H S P z v o.1 *
    ∏ c : P.children origin z,
      subtreeK H P origin (stdLabelKernel H S P) c.1 v
        (fun w => o.2 ⟨w.1, Finset.mem_erase.mpr ⟨by
          intro h0
          have hw2 := w.2
          rw [h0] at hw2
          exact P.self_notMem_biUnion_children_downSubtree origin z
            (Finset.mem_biUnion.mpr ⟨c.1, c.2, hw2⟩),
          (P.downSubtree_child_ssubset c.2).subset w.2⟩⟩)

lemma downBranchRemLaw_isProb {n q : ℕ} (H : PrunedHost n) (S : ScoreSystem H q)
    (P : ConnectedPiece I) (origin : I) (flip : Bool) (hr : ∀ z, P.r z ≤ q)
    (z : I) {v : Fin n} (hd : 0 < H.degH v) (hs : H.hostG.side v = P.hostSide flip z) :
    IsProb (downBranchRemLaw H S P origin z v) := by
  have hvalid := stdLabelKernel_isValid H S P flip hr
  refine ⟨fun o => mul_nonneg ((stdTailKernel_isProb H S P hr z hd).1 o.1)
      (Finset.prod_nonneg fun c _ => subtreeK_nonneg H P origin hvalid.1 c.1 v _), ?_⟩
  let eErase : SubLabels P n ((P.downSubtree origin z).erase z) ≃
      ∀ c : P.children origin z, SubLabels P n (P.downSubtree origin c.1) :=
    { toFun := fun f c w => f ⟨w.1, Finset.mem_erase.mpr ⟨by
        intro h0
        have hw2 := w.2
        rw [h0] at hw2
        exact P.self_notMem_biUnion_children_downSubtree origin z
          (Finset.mem_biUnion.mpr ⟨c.1, c.2, hw2⟩),
        (P.downSubtree_child_ssubset c.2).subset w.2⟩⟩
      invFun := fun g w =>
        let hex := P.exists_child_of_mem_downSubtree_ne (Finset.mem_of_mem_erase w.2)
          (Finset.mem_erase.mp w.2).1
        g ⟨hex.choose, hex.choose_spec.1⟩ ⟨w.1, hex.choose_spec.2⟩
      left_inv := fun f => by funext ⟨w, hw⟩; rfl
      right_inv := fun g => by
        funext c w
        dsimp only
        have hwne : w.1 ≠ z := by
          intro h0
          have hw2 := w.2
          rw [h0] at hw2
          exact P.self_notMem_biUnion_children_downSubtree origin z
            (Finset.mem_biUnion.mpr ⟨c.1, c.2, hw2⟩)
        have hex := P.exists_child_of_mem_downSubtree_ne
          ((P.downSubtree_child_ssubset c.2).subset w.2) hwne
        have hc_eq : hex.choose = c.1 := by
          by_contra hne
          exact Finset.disjoint_left.mp (P.downSubtree_disjoint_children hex.choose_spec.1 c.2 hne)
            hex.choose_spec.2 w.2
        have hsub : (⟨hex.choose, hex.choose_spec.1⟩ : P.children origin z) = c := Subtype.ext hc_eq
        have hdep : ∀ (c₁ c₂ : P.children origin z) (h : c₁ = c₂)
            (hw₁ : w.1 ∈ P.downSubtree origin c₁.1) (hw₂ : w.1 ∈ P.downSubtree origin c₂.1),
            g c₁ ⟨w.1, hw₁⟩ = g c₂ ⟨w.1, hw₂⟩ := by
          rintro c₁ _ rfl _ _; rfl
        exact hdep ⟨hex.choose, hex.choose_spec.1⟩ c hsub hex.choose_spec.2 w.2 }
  unfold downBranchRemLaw
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  have h2 : ∑ rest : SubLabels P n ((P.downSubtree origin z).erase z),
      ∏ c : P.children origin z, subtreeK H P origin (stdLabelKernel H S P) c.1 v (eErase rest c) = 1 := by
    rw [Fintype.sum_equiv eErase _ (fun g => ∏ c : P.children origin z,
        subtreeK H P origin (stdLabelKernel H S P) c.1 v (g c)) (fun _ => rfl),
      ← Fintype.prod_sum (fun (c : P.children origin z)
        (wc : SubLabels P n (P.downSubtree origin c.1)) =>
          subtreeK H P origin (stdLabelKernel H S P) c.1 v wc)]
    refine Finset.prod_eq_one fun c _ => ?_
    have hco : c.1 ≠ origin := by
      intro h0
      have hp := (P.mem_children_iff origin z c.1).mp c.2
      have h2 := hp.2
      rw [h0, SimpleGraph.dist_self] at h2; omega
    have hpar_eq : P.parent origin c.1 = z :=
      (P.eq_parent_of_isParent ((P.mem_children_iff origin z c.1).mp c.2)).symm
    exact (subtreeK_isProb H P origin flip hvalid hco v hd (by rwa [hpar_eq])).2
  have h2' : ∑ rest : SubLabels P n ((P.downSubtree origin z).erase z),
      ∏ c : P.children origin z,
        subtreeK H P origin (stdLabelKernel H S P) c.1 v
          (fun w => rest ⟨w.1, Finset.mem_erase.mpr ⟨by
            intro h0
            have hw2 := w.2
            rw [h0] at hw2
            exact P.self_notMem_biUnion_children_downSubtree origin z
              (Finset.mem_biUnion.mpr ⟨c.1, c.2, hw2⟩),
            (P.downSubtree_child_ssubset c.2).subset w.2⟩⟩) = 1 := h2
  simp_rw [h2', mul_one]
  exact (stdTailKernel_isProb H S P hr z hd).2

/-- Frozen ambient context for Sections 6–8 (`q ≥ 3`): a balanced connected piece `P` on `I`
with density `lam ≥ 3` (`q = ⌊lam⌋ ≥ 3`), a sequence of pruned hosts `H j` with score systems
`S j`, uniform structural constants, `p_j → 0`, `M_j → ∞`, and pendant properties from §§2.5, 3.3. -/
structure InductionContext where
  I : Type
  [fintypeI : Fintype I]
  [decEqI : DecidableEq I]
  P : ConnectedPiece I
  origin : I
  flip : Bool
  lam : ℝ
  q_ge_three : 3 ≤ Nat.floor lam
  hbal : P.SatisfiesBal lam
  pendant_roots : ∀ z : I, P.IsPendant z → P.r z = Nat.floor lam
  exists_pendant_A : ∃ z : I, P.IsPendant z ∧ P.isA z = true
  n : ℕ → ℕ
  H : ∀ j, PrunedHost (n j)
  S : ∀ j, ScoreSystem (H j) (Nat.floor lam)
  c_lo_min : ℝ
  c_hi_max : ℝ
  c_edge_min : ℝ
  c_G_max : ℝ
  c_unif_min : ℝ
  c_lo_min_pos : 0 < c_lo_min
  c_hi_max_pos : 0 < c_hi_max
  c_edge_min_pos : 0 < c_edge_min
  c_G_max_pos : 0 < c_G_max
  c_unif_min_pos : 0 < c_unif_min
  c_lo_le : ∀ j, c_lo_min ≤ (H j).c_lo
  c_hi_le : ∀ j, (H j).c_hi ≤ c_hi_max
  c_edge_le : ∀ j, c_edge_min ≤ (H j).c_edge
  c_G_le : ∀ j, (H j).c_G ≤ c_G_max
  c_unif_le : ∀ j, c_unif_min ≤ (S j).c_unif
  p_tendsto_zero : Tendsto (fun j => (H j).p) atTop (nhds 0)
  M_tendsto_atTop : Tendsto (fun j => (H j).M lam) atTop atTop

attribute [instance] InductionContext.fintypeI InductionContext.decEqI

namespace InductionContext

variable (ctx : InductionContext)

/-- Integer floor `q = ⌊λ⌋ ≥ 3`. -/
noncomputable def q : ℕ := Nat.floor ctx.lam

lemma three_le_q : 3 ≤ ctx.q := ctx.q_ge_three

lemma two_le_q : 2 ≤ ctx.q := by unfold q; have := ctx.q_ge_three; omega

lemma lam_nonneg : 0 ≤ ctx.lam := by
  have h1 : (3 : ℕ) ≤ Nat.floor ctx.lam := ctx.q_ge_three
  by_contra hlt
  push Not at hlt
  have h0 : Nat.floor ctx.lam = 0 := Nat.floor_eq_zero.mpr (by linarith)
  omega

lemma q_le_lam : (ctx.q : ℝ) ≤ ctx.lam := Nat.floor_le ctx.lam_nonneg

lemma lam_lt_q_add_one : ctx.lam < (ctx.q : ℝ) + 1 := Nat.lt_floor_add_one ctx.lam

lemma three_le_lam : 3 ≤ ctx.lam := by
  have h1 : (3 : ℝ) ≤ (ctx.q : ℝ) := by exact_mod_cast ctx.q_ge_three
  linarith [ctx.q_le_lam]

lemma r_le_q (z : ctx.I) : ctx.P.r z ≤ ctx.q := ctx.P.r_le_floor_of_bal ctx.hbal z

/-- Standard Section 4 joint experiment law at index `j`. -/
noncomputable def stdExpLaw (j : ℕ) : (ctx.I → Fin (ctx.n j)) × AllLabels ctx.P (ctx.n j) → ℝ :=
  jointExpLaw (ctx.H j) ctx.P ctx.origin ctx.flip (stdLabelKernel (ctx.H j) (ctx.S j) ctx.P)

/-- Standard Section 4 probability sequence. -/
noncomputable def stdExpSeq : ProbSeq where
  Ω j := (ctx.I → Fin (ctx.n j)) × AllLabels ctx.P (ctx.n j)
  law := ctx.stdExpLaw
  isProb j := jointExpLaw_isProb (ctx.H j) ctx.P ctx.origin ctx.flip
    (stdLabelKernel_isValid (ctx.H j) (ctx.S j) ctx.P ctx.flip ctx.r_le_q)

/-- Modified Section 8.3 joint experiment law replacing `f_y` with a conditioned pair (`P.r y = 2`). -/
noncomputable def modExpLaw (j : ℕ) (y : ctx.I) (hy : ctx.P.r y = 2) :
    (ctx.I → Fin (ctx.n j)) × AllLabels ctx.P (ctx.n j) → ℝ :=
  jointExpLaw (ctx.H j) ctx.P ctx.origin ctx.flip (modLabelKernels (ctx.H j) (ctx.S j) ctx.P y hy)

/-- Uniform upper bound constant `C_trans` for `P(x, v) ≤ C_trans * p⁻¹ * ν(v)`. -/
noncomputable def cTrans : ℝ := ctx.c_hi_max / ctx.c_lo_min ^ 2

lemma cTrans_pos : 0 < ctx.cTrans := div_pos ctx.c_hi_max_pos (sq_pos_of_pos ctx.c_lo_min_pos)

lemma transP_le_cTrans (j : ℕ) (x v : Fin (ctx.n j)) :
    (ctx.H j).transP x v ≤ ctx.cTrans * (ctx.H j).p⁻¹ * (ctx.H j).nu v := by
  refine le_trans ((ctx.H j).transP_le_inv_p_mul_nu x v) ?_
  have h1 : (ctx.H j).c_hi / (ctx.H j).c_lo ^ 2 ≤ ctx.cTrans := by
    unfold cTrans
    have hsq : ctx.c_lo_min ^ 2 ≤ (ctx.H j).c_lo ^ 2 :=
      sq_le_sq' (by linarith [ctx.c_lo_min_pos, ctx.c_lo_le j]) (ctx.c_lo_le j)
    exact div_le_div₀ (le_of_lt ctx.c_hi_max_pos) (ctx.c_hi_le j) (sq_pos_of_pos ctx.c_lo_min_pos) hsq
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (le_of_lt (ctx.H j).p_pos)))
    ((ctx.H j).nu_nonneg v)

/-- Uniform upper bound constant `C_lab` for `stdLabelKernel_bound` (`eq:label`). -/
noncomputable def cLab : ℝ := max 1 ctx.cTrans ^ ctx.q * max 1 ctx.c_unif_min⁻¹

lemma cLab_pos : 0 < ctx.cLab := by
  unfold cLab
  have h1 : (1 : ℝ) ≤ max 1 ctx.cTrans := le_max_left 1 _
  have h2 : (1 : ℝ) ≤ max 1 ctx.c_unif_min⁻¹ := le_max_left 1 _
  positivity

lemma stdLabelKernel_uniform_bound (j : ℕ) (z : ctx.I) {x : Fin (ctx.n j)}
    (hx : (ctx.H j).hostG.side x = ctx.P.hostSide ctx.flip z) (f : Fin (ctx.P.r z) → Fin (ctx.n j)) :
    stdLabelKernel (ctx.H j) (ctx.S j) ctx.P z x f ≤
      ctx.cLab * ((ctx.H j).p ^ ctx.P.r z)⁻¹ *
        stdLabelComp (ctx.H j) (ctx.S j) ctx.P ctx.flip z f /
        stdLabelDenom (ctx.S j) ctx.P z x := by
  refine le_trans (stdLabelKernel_bound (ctx.H j) (ctx.S j) ctx.P ctx.flip ctx.r_le_q z hx f) ?_
  have hC1 : max 1 ((ctx.H j).c_hi / (ctx.H j).c_lo ^ 2) ≤ max 1 ctx.cTrans := by
    apply max_le_max_left 1
    unfold cTrans
    have hsq : ctx.c_lo_min ^ 2 ≤ (ctx.H j).c_lo ^ 2 :=
      sq_le_sq' (by linarith [ctx.c_lo_min_pos, ctx.c_lo_le j]) (ctx.c_lo_le j)
    exact div_le_div₀ (le_of_lt ctx.c_hi_max_pos) (ctx.c_hi_le j) (sq_pos_of_pos ctx.c_lo_min_pos) hsq
  have hC2 : max 1 (ctx.S j).c_unif⁻¹ ≤ max 1 ctx.c_unif_min⁻¹ :=
    max_le_max_left 1 (inv_anti₀ ctx.c_unif_min_pos (ctx.c_unif_le j))
  have hCmul : max 1 ((ctx.H j).c_hi / (ctx.H j).c_lo ^ 2) ^ ctx.q * max 1 (ctx.S j).c_unif⁻¹ ≤
      ctx.cLab := by
    unfold cLab
    exact mul_le_mul (pow_le_pow_left₀ (by linarith [le_max_left (1 : ℝ) ((ctx.H j).c_hi / (ctx.H j).c_lo ^ 2)]) hC1 _)
      hC2 (by linarith [le_max_left (1 : ℝ) (ctx.S j).c_unif⁻¹])
      (pow_nonneg (by linarith [le_max_left (1 : ℝ) ctx.cTrans]) _)
  have hDpos : 0 < stdLabelDenom (ctx.S j) ctx.P z x := by
    unfold stdLabelDenom
    split_ifs
    · exact (ctx.S j).DeltaScore_pos x
    · exact zero_lt_one
    · exact zero_lt_one
    · exact (ctx.S j).DScore_pos _ x
  refine div_le_div_of_nonneg_right ?_ (le_of_lt hDpos)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hCmul (inv_nonneg.mpr (pow_nonneg (le_of_lt (ctx.H j).p_pos) _)))
    ((stdLabelComp_isProb (ctx.H j) (ctx.S j) ctx.P ctx.flip ctx.r_le_q z).1 f)

/-- Uniform upper bound `nuClass b v ≤ cNuHi / n`. -/
noncomputable def cNuHi : ℝ := ctx.c_hi_max / ctx.c_edge_min

lemma cNuHi_pos : 0 < ctx.cNuHi := div_pos ctx.c_hi_max_pos ctx.c_edge_min_pos

lemma nu_le_cNuHi_div_n (j : ℕ) (v : Fin (ctx.n j)) :
    (ctx.H j).nu v ≤ ctx.cNuHi / (ctx.n j : ℝ) := by
  unfold PrunedHost.nu cNuHi
  have hn_pos : (0 : ℝ) < (ctx.n j : ℝ) := Nat.cast_pos.mpr (ctx.H j).n_pos
  have hed_pos : (0 : ℝ) < ((ctx.H j).edgeCountH : ℝ) := Nat.cast_pos.mpr (ctx.H j).edgeCountH_pos
  by_cases hd : 0 < (ctx.H j).degH v
  · have hdeg_le : ((ctx.H j).degH v : ℝ) ≤ ctx.c_hi_max * (ctx.H j).d :=
      le_trans ((ctx.H j).degH_bounds v hd).2
        (mul_le_mul_of_nonneg_right (ctx.c_hi_le j) (le_of_lt (ctx.H j).d_pos))
    have hedge_ge : ctx.c_edge_min * (ctx.n j : ℝ) * (ctx.H j).d ≤ ((ctx.H j).edgeCountH : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (ctx.c_edge_le j) (le_of_lt hn_pos))
        (le_of_lt (ctx.H j).d_pos)) (ctx.H j).edgeCountH_ge
    rw [div_div, div_le_div_iff₀ hed_pos (mul_pos ctx.c_edge_min_pos hn_pos)]
    have hd_pos : 0 < (ctx.H j).d := (ctx.H j).d_pos
    have hmul : ((ctx.H j).degH v : ℝ) * (ctx.c_edge_min * (ctx.n j : ℝ) * (ctx.H j).d) ≤
        (ctx.c_hi_max * (ctx.H j).d) * ((ctx.H j).edgeCountH : ℝ) :=
      mul_le_mul hdeg_le hedge_ge
        (mul_nonneg (mul_nonneg (le_of_lt ctx.c_edge_min_pos) (le_of_lt hn_pos)) (le_of_lt hd_pos))
        (mul_nonneg (le_of_lt ctx.c_hi_max_pos) (le_of_lt hd_pos))
    have hmul' : ((ctx.H j).degH v : ℝ) * (ctx.c_edge_min * (ctx.n j : ℝ)) * (ctx.H j).d ≤
        ctx.c_hi_max * ((ctx.H j).edgeCountH : ℝ) * (ctx.H j).d := by linarith
    exact le_of_mul_le_mul_right hmul' hd_pos
  · have h0 : (ctx.H j).degH v = 0 := by omega
    rw [h0, Nat.cast_zero, zero_div]
    exact div_nonneg (div_nonneg (le_of_lt ctx.c_hi_max_pos) (le_of_lt ctx.c_edge_min_pos))
      (le_of_lt hn_pos)

lemma nuClass_le_cNuHi_div_n (j : ℕ) (b : Bool) (v : Fin (ctx.n j)) :
    (ctx.H j).nuClass b v ≤ ctx.cNuHi / (ctx.n j : ℝ) := by
  unfold PrunedHost.nuClass
  split_ifs
  · exact ctx.nu_le_cNuHi_div_n j v
  · exact div_nonneg (le_of_lt ctx.cNuHi_pos) (Nat.cast_nonneg _)

/-- Exact identity `1 / n = M⁻¹ * p^λ`. -/
lemma inv_n_eq_inv_M_mul_p_rpow (j : ℕ) :
    ((ctx.n j : ℝ))⁻¹ = ((ctx.H j).M ctx.lam)⁻¹ * (ctx.H j).p ^ ctx.lam := by
  unfold PrunedHost.M
  have hn : (0 : ℝ) < (ctx.n j : ℝ) := Nat.cast_pos.mpr (ctx.H j).n_pos
  have hp : 0 < (ctx.H j).p ^ ctx.lam := Real.rpow_pos_of_pos (ctx.H j).p_pos ctx.lam
  field_simp [ne_of_gt hn, ne_of_gt hp]

/-- Stationary marginal `σ_J` of labels on `J = P.downSubtree origin u` under `stdExpLaw`. -/
noncomputable def stdSigma (j : ℕ) (u : ctx.I)
    (wJ : SubLabels ctx.P (ctx.n j) (ctx.P.downSubtree ctx.origin u)) : ℝ :=
  marginal (ctx.stdExpLaw j) (fun ω => restrictLabels (ctx.P.downSubtree ctx.origin u) ω.2) wJ

/-- Likelihood ratio `R_F(c, W_F)` of proper downward subtree `F = P.downSubtree origin u`
under `stdExpLaw` (`powers.tex`, §6). -/
noncomputable def stdLikRatio (j : ℕ) (u : ctx.I)
    (ω : (ctx.I → Fin (ctx.n j)) × AllLabels ctx.P (ctx.n j)) : ℝ :=
  likelihoodRatio (ctx.stdExpLaw j)
    (fun ω' => ω'.1 (ctx.P.parent ctx.origin u))
    (fun ω' => restrictLabels (ctx.P.downSubtree ctx.origin u) ω'.2)
    (ω.1 (ctx.P.parent ctx.origin u))
    (restrictLabels (ctx.P.downSubtree ctx.origin u) ω.2)

/-- Independent comparison probability `Q_J^* = ρ_y ⊗ ⨂_{J'} σ_{J'}` on `SubLabels` of
`J = P.downSubtree origin y` (`powers.tex`, §6.2 eq. (14)), parameterized by a first-position
comparison probability `ρ_y` (standard in §6.2–§6.5, conditioned-pair in §8.3). -/
noncomputable def qStarLaw (j : ℕ) (y : ctx.I)
    (ρ_y : (Fin (ctx.P.r y) → Fin (ctx.n j)) → ℝ)
    (wJ : SubLabels ctx.P (ctx.n j) (ctx.P.downSubtree ctx.origin y)) : ℝ :=
  ρ_y (wJ ⟨y, ctx.P.self_mem_downSubtree ctx.origin y⟩) *
    ∏ c : ctx.P.children ctx.origin y,
      ctx.stdSigma j c.1 (restrictSubLabels (ctx.P.downSubtree_child_ssubset c.2).subset wJ)

lemma qStarLaw_isProb (j : ℕ) (y : ctx.I)
    {ρ_y : (Fin (ctx.P.r y) → Fin (ctx.n j)) → ℝ} (hρ : IsProb ρ_y) :
    IsProb (ctx.qStarLaw j y ρ_y) := by
  have hsig : ∀ c : ctx.P.children ctx.origin y, IsProb (ctx.stdSigma j c.1) :=
    fun c => (ctx.stdExpSeq.isProb j).marginal _
  refine ⟨fun wJ => mul_nonneg (hρ.1 _) (Finset.prod_nonneg fun c _ => (hsig c).1 _), ?_⟩
  unfold qStarLaw
  trans (∑ p : (Fin (ctx.P.r y) → Fin (ctx.n j)) ×
      (∀ c : ctx.P.children ctx.origin y, SubLabels ctx.P (ctx.n j) (ctx.P.downSubtree ctx.origin c.1)),
      ρ_y p.1 * ∏ c : ctx.P.children ctx.origin y, ctx.stdSigma j c.1 (p.2 c))
  · exact Fintype.sum_equiv (downSubtreePiEquiv (α := fun z => Fin (ctx.P.r z) → Fin (ctx.n j))
        ctx.P ctx.origin y) _ _ (fun _ => rfl)
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Fintype.prod_sum (fun (c : ctx.P.children ctx.origin y)
    (wc : SubLabels ctx.P (ctx.n j) (ctx.P.downSubtree ctx.origin c.1)) => ctx.stdSigma j c.1 wc)]
  have hprod : ∏ c : ctx.P.children ctx.origin y, ∑ w_c, ctx.stdSigma j c.1 w_c = 1 :=
    Finset.prod_eq_one fun c _ => (hsig c).2
  simp_rw [hprod, mul_one]
  exact hρ.2

/-- Predictor input record `W` for downward subtree `F = P.downSubtree origin u_F`:
optional anchor (`none` when `u_F = origin`, `some c` when `u_F ≠ origin`) plus labels `W_F`. -/
abbrev SubtreeRecord (u_F : ctx.I) (j : ℕ) :=
  Option (Fin (ctx.n j)) × SubLabels ctx.P (ctx.n j) (ctx.P.downSubtree ctx.origin u_F)

/-- Extract the predictor input `W = (anchor, W_F)` from a full outcome `(x, f)`. -/
noncomputable def subtreeRecordOf (u_F : ctx.I) (j : ℕ)
    (ω : (ctx.I → Fin (ctx.n j)) × AllLabels ctx.P (ctx.n j)) : ctx.SubtreeRecord u_F j :=
  (if u_F = ctx.origin then none else some (ω.1 (ctx.P.parent ctx.origin u_F)),
   restrictLabels (ctx.P.downSubtree ctx.origin u_F) ω.2)

/-- Host side of class `A` (`isA = true`). -/
def hostA : Bool := !ctx.flip

/-- Marginal law of a conditioned `q`-list + one independent ordinary `H`-step from a stationary
class-`A` vertex (`powers.tex`, §2.5 `eq:pendant`). -/
noncomputable def pendantCondStarLaw (j : ℕ) :
    (Fin (ctx.n j) × (Fin ctx.q → Fin (ctx.n j)) × Fin (ctx.n j)) → ℝ :=
  fun t => (ctx.H j).nuClass ctx.hostA t.1 *
    (ctx.S j).conditionedListKernel ctx.q t.1 t.2.1 * (ctx.H j).transP t.1 t.2.2

/-- Marginal law of `q + 1` independent ordinary `H`-steps from a stationary class-`A` vertex
(`powers.tex`, §2.5 `eq:pendant`). -/
noncomputable def pendantOrdStarLaw (j : ℕ) :
    (Fin (ctx.n j) × (Fin (ctx.q + 1) → Fin (ctx.n j))) → ℝ :=
  fun t => (ctx.H j).nuClass ctx.hostA t.1 * ∏ i : Fin (ctx.q + 1), (ctx.H j).transP t.1 (t.2 i)

end InductionContext

/-- Bundled external theorems from Sections 2–5 (`Setup.lean`, `Scores.lean`, `Comparison.lean`)
needed for Sections 6–8 (`Induction.lean`), parameterized over an `InductionContext` for clean
parallel compilation and direct instantiation in `Main.lean`. -/
structure InductionInputs (ctx : InductionContext) where
  /-- Distinctness (`powers.tex`, §§2.2, 3.2, 6.3, 8.3): collisions among walk images and labels
  have `o(1)` probability under both standard and conditioned-pair-modified laws. -/
  distinct_std :
    Tendsto (fun j => prob (ctx.stdExpLaw j) (fun ω => ¬AllDistinct ω.1 ω.2)) atTop (nhds 0)
  distinct_mod :
    ∀ (y : ctx.I) (hy : ctx.P.r y = 2),
      Tendsto (fun j => prob (ctx.modExpLaw j y hy) (fun ω => ¬AllDistinct ω.1 ω.2)) atTop (nhds 0)

  /-- Registration on diffuse components (Lemma 4 / §2.3–§2.4): on any probability space `Ω` whose
  projection `π` has marginal `jointExpLaw K` (with valid neighbour-supported kernels `K`), if every
  position of connected `V` is diffuse given `(f_V, t_V)` on a positive distinct event, then some
  `x ∈ V` has at least two neighbours outside `V`. -/
  registration_diffuse :
    ∀ (φ : ℕ → ℕ), StrictMono φ →
    ∀ (K : ∀ j, LabelKernels ctx.P (ctx.n (φ j))),
      (∀ j, IsValidKernels (ctx.H (φ j)) ctx.P ctx.flip (K j)) →
    ∀ (Ω : ProbSeq.{0})
      (π : ∀ j, Ω.Ω j → (ctx.I → Fin (ctx.n (φ j))) × AllLabels ctx.P (ctx.n (φ j))),
      (∀ j, marginal (Ω.law j) (π j) =
        jointExpLaw (ctx.H (φ j)) ctx.P ctx.origin ctx.flip (K j)) →
    ∀ (V : Finset ctx.I), ctx.P.IsConnectedSub V →
    ∀ (E : ∀ j, Ω.Ω j → Prop),
      PositiveEvent Ω E →
      (∀ j ω, E j ω → AllDistinct (π j ω).1 (π j ω).2) →
      (∀ z ∈ V, IsDiffuse Ω E (fun j ω => (π j ω).1 z)
        (fun j ω => (restrictLabels V (π j ω).2, extBoundaryVals ctx.P V (π j ω).1))) →
      ∃ x ∈ V, 2 ≤ (ctx.P.nbrs x \ V).card

  /-- Pendant bounded common neighbours (`eq:pendant` / §2.5) in class `A`, for both a conditioned
  `q`-list plus one ordinary step and an ordinary star of `q + 1` steps. -/
  pendant_cond_q_step :
    ∀ η : ℝ, 0 < η → ∃ (C₀ j₀ : ℕ), ∀ j ≥ j₀,
      prob (ctx.pendantCondStarLaw j)
        (fun t => C₀ < (commonNbrs (ctx.H j).hostG.graph (Fin.snoc t.2.1 t.2.2)).card) ≤ η
  pendant_ord_star :
    ∀ η : ℝ, 0 < η → ∃ (C₀ j₀ : ℕ), ∀ j ≥ j₀,
      prob (ctx.pendantOrdStarLaw j)
        (fun t => C₀ < (commonNbrs (ctx.H j).hostG.graph t.2).card) ≤ η

  /-- Posterior bound (Lemma 5 / `eq:posterior` / §3.1): if given `(X, Z)`, `Y` is an ordinary
  `transP`-step from `X` and `X` is diffuse given `(Z, Y)` on `E`, then `n * Pr(Y | Z) ≲ S(Y)`
  outside arbitrarily small fixed loss on `E`. -/
  lemma_posterior :
    ∀ (φ : ℕ → ℕ), StrictMono φ →
    ∀ (Ω : ProbSeq.{0}) (β : ℕ → Type) [∀ j, Fintype (β j)]
      (X Y : ∀ j, Ω.Ω j → Fin (ctx.n (φ j))) (Z : ∀ j, Ω.Ω j → β j)
      (E : ∀ j, Ω.Ω j → Prop),
      (∀ j x z y,
        marginal (Ω.law j) (fun ω => (X j ω, Z j ω, Y j ω)) (x, z, y) =
          marginal (Ω.law j) (fun ω => (X j ω, Z j ω)) (x, z) * (ctx.H (φ j)).transP x y) →
      IsDiffuse Ω E X (fun j ω => (Z j ω, Y j ω)) →
      ArbitrarilySmallLoss Ω E
        (fun j ω => (ctx.n (φ j) : ℝ) *
          condProb (Ω.law j) (fun ω' => Y j ω' = Y j ω) (Z j) (Z j ω))
        (fun j ω => (ctx.S (φ j)).SScore (Y j ω))

  /-- Common rank threshold `τ = τ(X_I)` and sorted-first-label positive event (Lemma 6 & §4.1
  `eq:sort`). -/
  tau : ∀ j, (ctx.I → Fin (ctx.n j)) → ℝ
  rankSortEvent : ∀ j, ((ctx.I → Fin (ctx.n j)) × AllLabels ctx.P (ctx.n j)) → Prop
  rankSort_positive : PositiveEvent ctx.stdExpSeq rankSortEvent
  tau_bounds : ∀ j ω, rankSortEvent j ω →
    1 ≤ tau j ω.1 ∧ tau j ω.1 ≤ (ctx.H j).p⁻¹
  rank_A_high : ∀ j ω, rankSortEvent j ω →
    ∀ z : ctx.I, ctx.P.isA z = true → ctx.P.r z = ctx.q →
      tau j ω.1 ≤ (ctx.S j).DeltaScore (ω.1 z)
  rank_A_low : ∀ j ω, rankSortEvent j ω →
    ∀ z : ctx.I, ctx.P.isA z = true → ctx.P.r z < ctx.q →
      (ctx.S j).DeltaScore (ω.1 z) ≤ tau j ω.1
  rank_B_S : ∀ j ω, rankSortEvent j ω →
    ∀ z : ctx.I, ctx.P.isA z = false →
      tau j ω.1 ≤ (ctx.S j).SScore (ω.1 z)
  sort_first_label_tau : ∀ j ω, rankSortEvent j ω →
    ∀ z : ctx.I, ctx.P.isA z = false →
      (ctx.S j).DeltaScore (firstLabel ctx.P z (ω.2 z)) ≤ tau j ω.1
  sort_downward_branch : ∀ j ω, rankSortEvent j ω →
    ∀ z : ctx.I, ctx.P.isA z = false → z ≠ ctx.origin →
      ctx.P.r (ctx.P.parent ctx.origin z) < ctx.q →
      (ctx.S j).DeltaScore (firstLabel ctx.P z (ω.2 z)) ≤
        (ctx.S j).DeltaScore (ω.1 (ctx.P.parent ctx.origin z)) ∧
      branchLogSlope (ctx.H j) (ctx.S j) (ctx.P.hostSide ctx.flip z)
          (downBranchRemLaw (ctx.H j) (ctx.S j) ctx.P ctx.origin z)
          (downBranchRem ctx.P ctx.origin z ω.2) (ω.1 (ctx.P.parent ctx.origin z)) -
        rankXi ctx.lam ≤
      branchLogSlope (ctx.H j) (ctx.S j) (ctx.P.hostSide ctx.flip z)
          (downBranchRemLaw (ctx.H j) (ctx.S j) ctx.P ctx.origin z)
          (downBranchRem ctx.P ctx.origin z ω.2) (firstLabel ctx.P z (ω.2 z))

  /-- Paired Comparison (Lemma 7 / `eq:comparison` / §5): abstract marginal form supporting both
  the standard space (§6.4) and the coupled space (§8.3). -/
  lemma_comparison :
    ∀ (φ : ℕ → ℕ), StrictMono φ →
    ∀ (Ω : ProbSeq.{0}) (r0 m k_d k_u : ℕ) (bX : Bool),
      1 ≤ m → r0 + m ≤ ctx.q → k_u ≤ 1 →
    ∀ (RemD : Fin k_d → ℕ → Type) [∀ i j, Fintype (RemD i j)]
      (RemU : Fin k_u → ℕ → Type) [∀ i j, Fintype (RemU i j)]
      (X : ∀ j, Ω.Ω j → Fin (ctx.n (φ j)))
      (D_dir : ∀ j, Ω.Ω j → Fin r0 → Fin (ctx.n (φ j)))
      (Y_sel : ∀ j, Ω.Ω j → Fin m → Fin (ctx.n (φ j)))
      (v_d g_d : Fin k_d → ∀ j, Ω.Ω j → Fin (ctx.n (φ j)))
      (o_d : ∀ i j, Ω.Ω j → RemD i j)
      (L_d : ∀ i j, Fin (ctx.n (φ j)) → RemD i j → ℝ)
      (v_u g_u : Fin k_u → ∀ j, Ω.Ω j → Fin (ctx.n (φ j)))
      (o_u : ∀ i j, Ω.Ω j → RemU i j)
      (L_u : ∀ i j, Fin (ctx.n (φ j)) → RemU i j → ℝ)
      (tau_val : ∀ j, Ω.Ω j → ℝ)
      (E : ∀ j, Ω.Ω j → Prop),
      (∀ i j v, 0 < (ctx.H (φ j)).degH v → (ctx.H (φ j)).hostG.side v = !bX → IsProb (L_d i j v)) →
      (∀ i j v, 0 < (ctx.H (φ j)).degH v → (ctx.H (φ j)).hostG.side v = !bX → IsProb (L_u i j v)) →
      (∀ (j : ℕ) (x : Fin (ctx.n (φ j))) (d : Fin r0 → Fin (ctx.n (φ j)))
        (y : Fin m → Fin (ctx.n (φ j))) (vd gd : Fin k_d → Fin (ctx.n (φ j)))
        (od : ∀ i : Fin k_d, RemD i j) (vu gu : Fin k_u → Fin (ctx.n (φ j)))
        (ou : ∀ i : Fin k_u, RemU i j),
        marginal (Ω.law j)
          (fun ω => (X j ω, D_dir j ω, Y_sel j ω,
            (fun i => (v_d i j ω, g_d i j ω, o_d i j ω)),
            (fun i => (v_u i j ω, g_u i j ω, o_u i j ω))))
          (x, d, y, (fun i => (vd i, gd i, od i)), (fun i => (vu i, gu i, ou i))) =
        (ctx.H (φ j)).nuClass bX x *
          (∏ a : Fin r0, (ctx.H (φ j)).transP x (d a)) *
          (∏ a : Fin m, (ctx.H (φ j)).transP x (y a)) *
          (∏ i : Fin k_d, (ctx.H (φ j)).transP x (vd i) *
            (ctx.H (φ j)).transP (vd i) (gd i) * L_d i j (vd i) (od i)) *
          (∏ i : Fin k_u, (ctx.H (φ j)).transP x (vu i) *
            (ctx.H (φ j)).transP (vu i) (gu i) * L_u i j (vu i) (ou i))) →
      PositiveEvent Ω E →
      (∀ j ω, E j ω →
        1 ≤ tau_val j ω ∧
        Function.Injective (Sum.elim (D_dir j ω) (Y_sel j ω)) ∧
        (ctx.S (φ j)).DeltaScore (X j ω) ≤ tau_val j ω ∧
        (∀ i : Fin k_d,
          (ctx.S (φ j)).DeltaScore (g_d i j ω) ≤ tau_val j ω ∧
          (ctx.S (φ j)).DeltaScore (g_d i j ω) ≤ (ctx.S (φ j)).DeltaScore (X j ω) ∧
          branchLogSlope (ctx.H (φ j)) (ctx.S (φ j)) (!bX) (L_d i j) (o_d i j ω) (X j ω) -
            rankXi ctx.lam ≤
          branchLogSlope (ctx.H (φ j)) (ctx.S (φ j)) (!bX) (L_d i j) (o_d i j ω) (g_d i j ω)) ∧
        (∀ i : Fin k_u, (ctx.S (φ j)).DeltaScore (g_u i j ω) ≤ tau_val j ω)) →
      (∀ i : Fin k_d, IsDiffuse Ω E (v_d i)
        (fun j ω => ((D_dir j ω, (fun l => (g_d l j ω, o_d l j ω)),
          (fun l => (g_u l j ω, o_u l j ω))), Y_sel j ω))) →
      (∀ i : Fin k_u, IsDiffuse Ω E (v_u i)
        (fun j ω => ((D_dir j ω, (fun l => (g_d l j ω, o_d l j ω)),
          (fun l => (g_u l j ω, o_u l j ω))), Y_sel j ω))) →
      ∃ μ : ∀ j,
        ((Fin r0 → Fin (ctx.n (φ j))) ×
          (∀ i : Fin k_d, Fin (ctx.n (φ j)) × RemD i j) ×
          (∀ i : Fin k_u, Fin (ctx.n (φ j)) × RemU i j)) → ℝ,
        (∀ j, IsProb (μ j)) ∧
        (m = ctx.q - r0 →
          ∃ (μ_d : ∀ i j, Fin (ctx.n (φ j)) × RemD i j → ℝ)
            (μ_u : ∀ i j, Fin (ctx.n (φ j)) × RemU i j → ℝ),
            (∀ i j, IsProb (μ_d i j)) ∧ (∀ i j, IsProb (μ_u i j)) ∧
            ∀ j ω_obs, μ j ω_obs =
              (∏ a : Fin r0, (ctx.H (φ j)).nuClass (!bX) (ω_obs.1 a)) *
              (∏ i : Fin k_d, μ_d i j (ω_obs.2.1 i)) *
              (∏ i : Fin k_u, μ_u i j (ω_obs.2.2 i))) ∧
        ArbitrarilySmallLoss Ω E
          (fun j ω => marginal (Ω.law j)
            (fun ω' => ((D_dir j ω', (fun l => (g_d l j ω', o_d l j ω')),
              (fun l => (g_u l j ω', o_u l j ω'))), Y_sel j ω'))
            ((D_dir j ω, (fun l => (g_d l j ω, o_d l j ω)),
              (fun l => (g_u l j ω, o_u l j ω))), Y_sel j ω))
          (fun j ω =>
            (tau_val j ω) ^ (((m : ℝ) / ((ctx.q - r0 : ℕ) : ℝ)) *
                (1 + rankAlpha ctx.lam * (k_d : ℝ) + 2 * gamma ctx.q * (k_u : ℝ))) *
              μ j (D_dir j ω, (fun l => (g_d l j ω, o_d l j ω)),
                (fun l => (g_u l j ω, o_u l j ω))) *
              ∏ i : Fin m, (ctx.H (φ j)).nuClass (!bX) (Y_sel j ω i))

end LabelKernelsAndInputs

/-! ## Section 5: Sections 6.1–6.2 — Elementary Comparisons, `eq:first`, and Diffusing the First Image -/

section Sec6_1_6_2

/-- Monotonicity of finite products of nonnegative reals (explicit type avoids 4.34 unification issues). -/
lemma finset_prod_le_prod {ι : Type*} (s : Finset ι) {a b : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hab : ∀ i ∈ s, a i ≤ b i) :
    ∏ i ∈ s, a i ≤ ∏ i ∈ s, b i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact mul_le_mul (hab i (Finset.mem_insert_self i s))
      (ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
          (fun j hj => hab j (Finset.mem_insert_of_mem hj)))
      (Finset.prod_nonneg fun j hj => ha j (Finset.mem_insert_of_mem hj))
      (le_trans (ha i (Finset.mem_insert_self i s)) (hab i (Finset.mem_insert_self i s)))

/-- Product of `x ^ f i` over a finset equals `x ^ ∑ f i` for `x > 0`. -/
lemma finset_prod_rpow_eq {ι : Type*} (s : Finset ι) {x : ℝ} (hx : 0 < x) (f : ι → ℝ) :
    ∏ i ∈ s, x ^ f i = x ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Real.rpow_add hx, ih]

/-- Product of reals in `[0, 1]` is at most `1`. -/
lemma finset_prod_le_one {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    ∏ i ∈ s, a i ≤ 1 := by
  calc
    ∏ i ∈ s, a i ≤ ∏ _i ∈ s, (1 : ℝ) := finset_prod_le_prod s ha0 ha1
    _ = 1 := Finset.prod_const_one

/-- Product of reals `≥ 1` is at least `1`. -/
lemma one_le_finset_prod {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha1 : ∀ i ∈ s, 1 ≤ a i) :
    1 ≤ ∏ i ∈ s, a i := by
  calc
    (1 : ℝ) = ∏ _i ∈ s, (1 : ℝ) := Finset.prod_const_one.symm
    _ ≤ ∏ i ∈ s, a i := finset_prod_le_prod s (fun _ _ => zero_le_one) ha1

/-- Transport of `ArbitrarilySmallLoss` along a measure-preserving map `π`. -/
lemma ArbitrarilySmallLoss.comp_marginal {Ω₁ Ω₂ : ProbSeq.{0}}
    (π : ∀ j, Ω₁.Ω j → Ω₂.Ω j)
    (hmarg : ∀ j, marginal (Ω₁.law j) (π j) = Ω₂.law j)
    {E : ∀ j, Ω₂.Ω j → Prop} {f g : ∀ j, Ω₂.Ω j → ℝ}
    (h : ArbitrarilySmallLoss Ω₂ E f g) :
    ArbitrarilySmallLoss Ω₁ (fun j a => E j (π j a))
      (fun j a => f j (π j a)) (fun j a => g j (π j a)) := by
  intro η hη
  obtain ⟨C, hC, j₀, hj₀⟩ := h η hη
  refine ⟨C, hC, j₀, fun j hj => ?_⟩
  have heq : prob (Ω₁.law j) (fun a => E j (π j a) ∧ ¬(f j (π j a) ≤ C * g j (π j a))) =
      prob (Ω₂.law j) (fun b => E j b ∧ ¬(f j b ≤ C * g j b)) := by
    rw [← hmarg j]
    exact prob_comp_eq_prob_marginal (Ω₁.law j) (π j) (fun b => E j b ∧ ¬(f j b ≤ C * g j b))
  rw [heq]
  exact hj₀ j hj

/-- Restricting an event to positive-weight outcomes preserves its probability. -/
lemma prob_and_law_pos {α : Type*} [Fintype α] {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) (E : α → Prop) :
    prob p (fun a => E a ∧ 0 < p a) = prob p E := by
  classical
  unfold prob
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hE : E a
  · by_cases hpos : 0 < p a
    · simp [hE, hpos]
    · have h0 : p a = 0 := le_antisymm (not_lt.mp hpos) (hp a)
      simp [hE, h0]
  · simp [hE]

lemma PositiveEvent.inter_law_pos {S : ProbSeq.{0}} {E : ∀ j, S.Ω j → Prop}
    (hE : PositiveEvent S E) :
    PositiveEvent S (fun j a => E j a ∧ 0 < S.law j a) := by
  rcases hE with ⟨ε, hε, hbound⟩
  refine ⟨ε, hε, fun j => ?_⟩
  rw [prob_and_law_pos (S.isProb j).1]
  exact hbound j

/-- Induction hypothesis predicate (`powers.tex`, Lemma 8 / `eq:likelihood`) for a proper downward
subtree `F = P.downSubtree origin u`. -/
def LikBoundHolds (ctx : InductionContext) (inp : InductionInputs ctx) (u : ctx.I) : Prop :=
  ArbitrarilySmallLoss ctx.stdExpSeq inp.rankSortEvent
    (fun j ω => ctx.stdLikRatio j u ω)
    (fun j ω =>
      ((ctx.H j).M ctx.lam)⁻¹ *
      (ctx.H j).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin u)) *
      (inp.tau j ω.1) ^ (-ctx.P.betaSet ctx.q (slopeH (ctx.H j).p (inp.tau j ω.1)) ctx.lam
        (ctx.P.downSubtree ctx.origin u)))

lemma eventually_p_lt_one_and_M_ge_one (ctx : InductionContext) :
    ∃ j₀ : ℕ, ∀ j ≥ j₀, (ctx.H j).p < 1 ∧ 1 ≤ (ctx.H j).M ctx.lam := by
  have hp := (Metric.tendsto_atTop.mp ctx.p_tendsto_zero) 1 zero_lt_one
  obtain ⟨j₁, hj₁⟩ := hp
  have hM := Filter.eventually_atTop.mp ((Filter.tendsto_atTop.mp ctx.M_tendsto_atTop) 1)
  obtain ⟨j₂, hj₂⟩ := hM
  refine ⟨max j₁ j₂, fun j hj => ⟨?_, hj₂ j (le_trans (le_max_right _ _) hj)⟩⟩
  have hdist := hj₁ j (le_trans (le_max_left _ _) hj)
  rw [Real.dist_eq, sub_zero, abs_of_pos (ctx.H j).p_pos] at hdist
  exact hdist

lemma stdLabelDenom_pos (ctx : InductionContext) (j : ℕ) (z : ctx.I) (v : Fin (ctx.n j)) :
    0 < stdLabelDenom (ctx.S j) ctx.P z v := by
  unfold stdLabelDenom
  split_ifs
  · exact (ctx.S j).DeltaScore_pos v
  · exact zero_lt_one
  · exact zero_lt_one
  · exact (ctx.S j).DScore_pos _ v

/-- On `rankSortEvent`, `τ^{b_z} ≤ B_z(X_z)` for every position `z ∈ I` (`powers.tex`, §6.2). -/
lemma stdLabelDenom_ge_tau_pow_bVert (ctx : InductionContext) (inp : InductionInputs ctx)
    {j : ℕ} {ω : (ctx.I → Fin (ctx.n j)) × AllLabels ctx.P (ctx.n j)}
    (hrank : inp.rankSortEvent j ω) (z : ctx.I) :
    (inp.tau j ω.1) ^ (ctx.P.bVert ctx.q z : ℝ) ≤ stdLabelDenom (ctx.S j) ctx.P z (ω.1 z) := by
  have htau1 : 1 ≤ inp.tau j ω.1 := (inp.tau_bounds j ω hrank).1
  have htau0 : 0 ≤ inp.tau j ω.1 := le_trans zero_le_one htau1
  unfold ConnectedPiece.bVert bVertex stdLabelDenom InductionContext.q
  cases hA : ctx.P.isA z
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs with h2
    · have hb0 : ctx.P.r z - 2 = 0 := by omega
      simp [hb0]
    · have hge2 : 2 ≤ ctx.P.r z - 1 := by omega
      have hleq : ctx.P.r z - 1 ≤ Nat.floor ctx.lam := by have := ctx.r_le_q z; unfold InductionContext.q at this; omega
      have hS_ge : inp.tau j ω.1 ≤ (ctx.S j).SScore (ω.1 z) := inp.rank_B_S j ω hrank z hA
      have hD := (ctx.S j).SScore_rpow_le_DScore hge2 hleq (ω.1 z)
      have hexp : ((ctx.P.r z - 1 : ℕ) : ℝ) - 1 = ((ctx.P.r z - 2 : ℕ) : ℝ) := by
        have h2' : 1 ≤ ctx.P.r z - 1 := by omega
        have hnat : (ctx.P.r z - 1) - 1 = ctx.P.r z - 2 := by omega
        rw [← hnat, Nat.cast_sub h2', Nat.cast_one]
      rw [hexp] at hD
      exact le_trans (Real.rpow_le_rpow htau0 hS_ge (Nat.cast_nonneg _)) hD
  · simp only [↓reduceIte]
    split_ifs with hq
    · rw [Nat.cast_one, Real.rpow_one]
      exact inp.rank_A_high j ω hrank z hA hq
    · simp

/-- Exact factorization `K_u(w | c) = σ_u(w) * R_u(c, w)` whenever `0 < ν(c)` (even if `σ_u(w) = 0`). -/
lemma subtreeK_eq_sigma_mul_likRatio (ctx : InductionContext) (j : ℕ) {u : ctx.I}
    (hu : u ≠ ctx.origin) {c : Fin (ctx.n j)}
    (hc : 0 < (ctx.H j).nuClass (ctx.P.hostSide ctx.flip (ctx.P.parent ctx.origin u)) c)
    (wJ : SubLabels ctx.P (ctx.n j) (ctx.P.downSubtree ctx.origin u)) :
    subtreeK (ctx.H j) ctx.P ctx.origin (stdLabelKernel (ctx.H j) (ctx.S j) ctx.P) u c wJ =
      ctx.stdSigma j u wJ *
        likelihoodRatio (ctx.stdExpLaw j)
          (fun ω => ω.1 (ctx.P.parent ctx.origin u))
          (fun ω => restrictLabels (ctx.P.downSubtree ctx.origin u) ω.2) c wJ := by
  have hvalid := stdLabelKernel_isValid (ctx.H j) (ctx.S j) ctx.P ctx.flip ctx.r_le_q
  change subtreeK (ctx.H j) ctx.P ctx.origin (stdLabelKernel (ctx.H j) (ctx.S j) ctx.P) u c wJ =
    ctx.stdSigma j u wJ *
      likelihoodRatio (jointExpLaw (ctx.H j) ctx.P ctx.origin ctx.flip
          (stdLabelKernel (ctx.H j) (ctx.S j) ctx.P))
        (fun ω => ω.1 (ctx.P.parent ctx.origin u))
        (fun ω => restrictLabels (ctx.P.downSubtree ctx.origin u) ω.2) c wJ
  rw [likelihoodRatio_eq_subtreeK_div_sigma (ctx.H j) ctx.P ctx.origin ctx.flip hvalid hu hc wJ]
  change subtreeK (ctx.H j) ctx.P ctx.origin (stdLabelKernel (ctx.H j) (ctx.S j) ctx.P) u c wJ =
    ctx.stdSigma j u wJ *
      (subtreeK (ctx.H j) ctx.P ctx.origin (stdLabelKernel (ctx.H j) (ctx.S j) ctx.P) u c wJ /
        ctx.stdSigma j u wJ)
  by_cases hσ : ctx.stdSigma j u wJ = 0
  · rw [hσ, zero_mul]
    have hpair : (ctx.H j).nuClass (ctx.P.hostSide ctx.flip (ctx.P.parent ctx.origin u)) c *
        subtreeK (ctx.H j) ctx.P ctx.origin (stdLabelKernel (ctx.H j) (ctx.S j) ctx.P) u c wJ ≤
        ctx.stdSigma j u wJ := by
      rw [← marginal_jointExpLaw_anchor_subLabels (ctx.H j) ctx.P ctx.origin ctx.flip hvalid hu c wJ]
      exact marginal_pair_le_right (ctx.stdExpSeq.isProb j).1 _ _ c wJ
    rw [hσ] at hpair
    have hnn := subtreeK_nonneg (ctx.H j) ctx.P ctx.origin hvalid.1 u c wJ
    nlinarith
  · rw [mul_div_cancel₀ _ hσ]

/-- Pointwise lower bound `p a₀ ≤ marginal p f (f a₀)` for any nonnegative weight function `p`. -/
lemma marginal_ge_law {α β : Type*} [Fintype α] {p : α → ℝ} (hp : ∀ a, 0 ≤ p a)
    (f : α → β) (a₀ : α) :
    p a₀ ≤ marginal p f (f a₀) := by
  classical
  rw [marginal_eq_prob]
  have hsingle : p a₀ = prob p (fun a => a = a₀) := by
    unfold prob
    rw [Finset.sum_eq_single a₀ (fun a _ ha => by simp [ha]) (fun h => (h (Finset.mem_univ _)).elim)]
    simp
  rw [hsingle]
  exact prob_mono hp fun a ha => by rw [ha]

/-- Positivity of `stdLikRatio` on positive-weight outcomes. -/
lemma stdLikRatio_pos_of_law_pos (ctx : InductionContext) (j : ℕ) (u : ctx.I)
    {ω : (ctx.I → Fin (ctx.n j)) × AllLabels ctx.P (ctx.n j)}
    (hpos : 0 < ctx.stdExpLaw j ω) :
    0 < ctx.stdLikRatio j u ω := by
  have hp := (ctx.stdExpSeq.isProb j).1
  unfold InductionContext.stdLikRatio likelihoodRatio
  have h1 : 0 < marginal (ctx.stdExpLaw j)
      (fun ω' => (ω'.1 (ctx.P.parent ctx.origin u),
        restrictLabels (ctx.P.downSubtree ctx.origin u) ω'.2))
      (ω.1 (ctx.P.parent ctx.origin u),
        restrictLabels (ctx.P.downSubtree ctx.origin u) ω.2) :=
    lt_of_lt_of_le hpos (marginal_ge_law hp _ ω)
  have h2 : 0 < marginal (ctx.stdExpLaw j) (fun ω' => ω'.1 (ctx.P.parent ctx.origin u))
      (ω.1 (ctx.P.parent ctx.origin u)) :=
    lt_of_lt_of_le h1 (marginal_pair_le_left hp _ _ _ _)
  have h3 : 0 < marginal (ctx.stdExpLaw j)
      (fun ω' => restrictLabels (ctx.P.downSubtree ctx.origin u) ω'.2)
      (restrictLabels (ctx.P.downSubtree ctx.origin u) ω.2) :=
    lt_of_lt_of_le h1 (marginal_pair_le_right hp _ _ _ _)
  exact div_pos (div_pos h1 h2) h3

/-- Positivity of `nuClass` and host side at every position `z` on a positive-weight outcome of
`jointExpLaw`. -/
lemma jointExpLaw_pos_vertex_props {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
    {H : PrunedHost n} {P : ConnectedPiece I} {origin : I} {flip : Bool} {K : LabelKernels P n}
    (_hK : ∀ z v g, 0 ≤ K z v g) {ω : (I → Fin n) × AllLabels P n}
    (hpos : 0 < jointExpLaw H P origin flip K ω) (z : I) :
    0 < H.degH (ω.1 z) ∧ H.hostG.side (ω.1 z) = P.hostSide flip z ∧
    0 < H.nuClass (P.hostSide flip z) (ω.1 z) := by
  have hw : 0 < H.walkLaw P origin flip ω.1 := by
    by_contra h0
    have hw0 : H.walkLaw P origin flip ω.1 = 0 :=
      le_antisymm (not_lt.mp h0) (H.walkLaw_nonneg P origin flip ω.1)
    unfold jointExpLaw kernelBind at hpos
    rw [hw0, zero_mul] at hpos
    exact lt_irrefl 0 hpos
  have hprop := (H.walkLaw_pos_properties P origin flip hw).1 z
  refine ⟨hprop.1, hprop.2, ?_⟩
  unfold PrunedHost.nuClass PrunedHost.nu ConnectedPiece.hostSide
  simp only [hprop.2, ↓reduceIte]
  exact div_pos ((Nat.cast_pos (α := ℝ)).mpr hprop.1) ((Nat.cast_pos (α := ℝ)).mpr H.edgeCountH_pos)

/-- Section 6.1, Item 1 (core vanishing-mass bound): if `LikBoundHolds` holds on a proper downward
subtree `L = P.downSubtree origin u`, then `Pr(rankSort ∧ p^{-w(L)} τ^{-β(L)} ≤ 1) → 0`. -/
theorem item1_p_tau_gt_one_tendsto (ctx : InductionContext) (inp : InductionInputs ctx)
    {u : ctx.I} (hL : LikBoundHolds ctx inp u) :
    Tendsto (fun j => prob (ctx.stdExpLaw j) (fun ω =>
      inp.rankSortEvent j ω ∧
      (ctx.H j).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin u)) *
        (inp.tau j ω.1) ^ (-ctx.P.betaSet ctx.q (slopeH (ctx.H j).p (inp.tau j ω.1)) ctx.lam
          (ctx.P.downSubtree ctx.origin u)) ≤ 1)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  have hη3 : 0 < η / 3 := by linarith
  obtain ⟨C, hC, j₀, hj₀⟩ := hL (η / 3) hη3
  have hM := Filter.eventually_atTop.mp ((Filter.tendsto_atTop.mp ctx.M_tendsto_atTop) (3 * C / η + 1))
  obtain ⟨j₁, hj₁⟩ := hM
  refine ⟨max j₀ j₁, fun j hj => ?_⟩
  have hj_ge0 : j₀ ≤ j := le_trans (le_max_left _ _) hj
  have hj_ge1 : j₁ ≤ j := le_trans (le_max_right _ _) hj
  have hMj : 3 * C / η + 1 ≤ (ctx.H j).M ctx.lam := hj₁ j hj_ge1
  have hMj_pos : 0 < (ctx.H j).M ctx.lam := by
    have : 0 < 3 * C / η := by positivity
    linarith
  have hprob_nn : 0 ≤ prob (ctx.stdExpLaw j) (fun ω =>
      inp.rankSortEvent j ω ∧
      (ctx.H j).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin u)) *
        (inp.tau j ω.1) ^ (-ctx.P.betaSet ctx.q (slopeH (ctx.H j).p (inp.tau j ω.1)) ctx.lam
          (ctx.P.downSubtree ctx.origin u)) ≤ 1) := prob_nonneg (ctx.stdExpSeq.isProb j).1 _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hprob_nn]
  have hpos_eq : prob (ctx.stdExpLaw j) (fun ω =>
      (inp.rankSortEvent j ω ∧
        (ctx.H j).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin u)) *
          (inp.tau j ω.1) ^ (-ctx.P.betaSet ctx.q (slopeH (ctx.H j).p (inp.tau j ω.1)) ctx.lam
            (ctx.P.downSubtree ctx.origin u)) ≤ 1) ∧ 0 < ctx.stdExpLaw j ω) =
      prob (ctx.stdExpLaw j) (fun ω =>
        inp.rankSortEvent j ω ∧
        (ctx.H j).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin u)) *
          (inp.tau j ω.1) ^ (-ctx.P.betaSet ctx.q (slopeH (ctx.H j).p (inp.tau j ω.1)) ctx.lam
            (ctx.P.downSubtree ctx.origin u)) ≤ 1) :=
    prob_and_law_pos (p := ctx.stdExpLaw j) (ctx.stdExpSeq.isProb j).1 _
  rw [← hpos_eq]
  have hsub : prob (ctx.stdExpLaw j) (fun ω =>
      (inp.rankSortEvent j ω ∧
        (ctx.H j).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin u)) *
          (inp.tau j ω.1) ^ (-ctx.P.betaSet ctx.q (slopeH (ctx.H j).p (inp.tau j ω.1)) ctx.lam
            (ctx.P.downSubtree ctx.origin u)) ≤ 1) ∧ 0 < ctx.stdExpLaw j ω) ≤
      prob (ctx.stdExpLaw j) (fun ω =>
        (inp.rankSortEvent j ω ∧
          ¬(ctx.stdLikRatio j u ω ≤
            C * (((ctx.H j).M ctx.lam)⁻¹ *
              (ctx.H j).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin u)) *
              (inp.tau j ω.1) ^ (-ctx.P.betaSet ctx.q (slopeH (ctx.H j).p (inp.tau j ω.1)) ctx.lam
                (ctx.P.downSubtree ctx.origin u))))) ∨
        (3 / η ≤ (ctx.stdLikRatio j u ω)⁻¹)) := by
    refine prob_mono (ctx.stdExpSeq.isProb j).1 fun ω h => ?_
    rcases h with ⟨⟨hrank, hle1⟩, hpos⟩
    by_cases hlik : ctx.stdLikRatio j u ω ≤
        C * (((ctx.H j).M ctx.lam)⁻¹ *
          (ctx.H j).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin u)) *
          (inp.tau j ω.1) ^ (-ctx.P.betaSet ctx.q (slopeH (ctx.H j).p (inp.tau j ω.1)) ctx.lam
            (ctx.P.downSubtree ctx.origin u)))
    · right
      have hRpos := stdLikRatio_pos_of_law_pos ctx j u hpos
      have hRle : ctx.stdLikRatio j u ω ≤ C * ((ctx.H j).M ctx.lam)⁻¹ := by
        calc
          ctx.stdLikRatio j u ω
              ≤ (C * ((ctx.H j).M ctx.lam)⁻¹) *
                ((ctx.H j).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin u)) *
                  (inp.tau j ω.1) ^ (-ctx.P.betaSet ctx.q (slopeH (ctx.H j).p (inp.tau j ω.1)) ctx.lam
                    (ctx.P.downSubtree ctx.origin u))) := by linarith
          _ ≤ (C * ((ctx.H j).M ctx.lam)⁻¹) * 1 :=
                mul_le_mul_of_nonneg_left hle1 (mul_nonneg (le_of_lt hC) (inv_nonneg.mpr (le_of_lt hMj_pos)))
          _ = C * ((ctx.H j).M ctx.lam)⁻¹ := mul_one _
      have hCM : C * ((ctx.H j).M ctx.lam)⁻¹ ≤ η / 3 := by
        rw [← div_eq_mul_inv, div_le_iff₀ hMj_pos]
        have h1 : 3 * C / η ≤ (ctx.H j).M ctx.lam := by linarith
        have h2 : 3 * C ≤ η * (ctx.H j).M ctx.lam := by
          have := (div_le_iff₀ hη).mp h1
          linarith
        linarith
      have hR_le_eta : ctx.stdLikRatio j u ω ≤ η / 3 := le_trans hRle hCM
      have hinv := inv_anti₀ hRpos hR_le_eta
      have h3 : (η / 3)⁻¹ = 3 / η := by field_simp [ne_of_gt hη]
      rwa [h3] at hinv
    · exact Or.inl ⟨hrank, hlik⟩
  have h1 : prob (ctx.stdExpLaw j) (fun ω =>
      inp.rankSortEvent j ω ∧
        ¬(ctx.stdLikRatio j u ω ≤
          C * (((ctx.H j).M ctx.lam)⁻¹ *
            (ctx.H j).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin u)) *
            (inp.tau j ω.1) ^ (-ctx.P.betaSet ctx.q (slopeH (ctx.H j).p (inp.tau j ω.1)) ctx.lam
              (ctx.P.downSubtree ctx.origin u))))) ≤ η / 3 := hj₀ j hj_ge0
  have h2 : prob (ctx.stdExpLaw j) (fun ω => 3 / η ≤ (ctx.stdLikRatio j u ω)⁻¹) ≤ η / 3 := by
    have hnn : ∀ ω, 0 ≤ (ctx.stdLikRatio j u ω)⁻¹ := fun ω => by
      unfold InductionContext.stdLikRatio likelihoodRatio
      exact inv_nonneg.mpr (div_nonneg (div_nonneg (marginal_nonneg (ctx.stdExpSeq.isProb j).1 _ _)
        (marginal_nonneg (ctx.stdExpSeq.isProb j).1 _ _)) (marginal_nonneg (ctx.stdExpSeq.isProb j).1 _ _))
    have hm := markov_subprob_div (ctx.stdExpSeq.isProb j).1 hnn (show 0 < 3 / η by positivity)
    have hexp : expect (ctx.stdExpLaw j) (fun ω => (ctx.stdLikRatio j u ω)⁻¹) ≤ 1 :=
      expect_inv_likelihoodRatio_le_one (ctx.stdExpSeq.isProb j)
        (fun ω => ω.1 (ctx.P.parent ctx.origin u))
        (fun ω => restrictLabels (ctx.P.downSubtree ctx.origin u) ω.2)
    have hdiv : 1 / (3 / η) = η / 3 := by field_simp [ne_of_gt hη]
    calc
      prob (ctx.stdExpLaw j) (fun ω => 3 / η ≤ (ctx.stdLikRatio j u ω)⁻¹)
          ≤ expect (ctx.stdExpLaw j) (fun ω => (ctx.stdLikRatio j u ω)⁻¹) / (3 / η) := hm
      _ ≤ 1 / (3 / η) := div_le_div_of_nonneg_right hexp (by positivity)
      _ = η / 3 := hdiv
  have hunion := prob_or_le (ctx.stdExpSeq.isProb j).1
    (fun ω => inp.rankSortEvent j ω ∧
      ¬(ctx.stdLikRatio j u ω ≤
        C * (((ctx.H j).M ctx.lam)⁻¹ *
          (ctx.H j).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin u)) *
          (inp.tau j ω.1) ^ (-ctx.P.betaSet ctx.q (slopeH (ctx.H j).p (inp.tau j ω.1)) ctx.lam
            (ctx.P.downSubtree ctx.origin u)))))
    (fun ω => 3 / η ≤ (ctx.stdLikRatio j u ω)⁻¹)
  exact lt_of_le_of_lt (le_trans hsub (le_trans hunion (add_le_add h1 h2))) (by linarith)

/-- Section 6.1, Item 1 (consequences): `LikBoundHolds` on `L = P.downSubtree origin u` implies
(a) `0 < w(L)`, and
(b) when `h > 0`, `β(L) ≤ w(L) / h` holds outside `o(1)` failure probability on `rankSortEvent`. -/
theorem item1_of_likelihood_bound (ctx : InductionContext) (inp : InductionInputs ctx)
    {u : ctx.I} (hL : LikBoundHolds ctx inp u) :
    0 < ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin u) ∧
    Tendsto (fun j => prob (ctx.stdExpLaw j) (fun ω =>
      inp.rankSortEvent j ω ∧
      0 < slopeH (ctx.H j).p (inp.tau j ω.1) ∧
      ¬(ctx.P.betaSet ctx.q (slopeH (ctx.H j).p (inp.tau j ω.1)) ctx.lam
          (ctx.P.downSubtree ctx.origin u) ≤
        ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin u) /
          slopeH (ctx.H j).p (inp.tau j ω.1)))) atTop (nhds 0) := by
  have htend := item1_p_tau_gt_one_tendsto ctx inp hL
  obtain ⟨j₀, hj₀⟩ := eventually_p_lt_one_and_M_ge_one ctx
  constructor
  · by_contra hle
    push Not at hle
    rcases inp.rankSort_positive with ⟨ε, hε, hpos⟩
    obtain ⟨j₁, hj₁⟩ := (Metric.tendsto_atTop.mp htend) (ε / 2) (by linarith)
    let j := max j₀ j₁
    have hp1 : (ctx.H j).p < 1 := (hj₀ j (le_max_left _ _)).1
    have hp0 : 0 < (ctx.H j).p := (ctx.H j).p_pos
    have hsub : prob (ctx.stdExpLaw j) (inp.rankSortEvent j) ≤
        prob (ctx.stdExpLaw j) (fun ω =>
          inp.rankSortEvent j ω ∧
          (ctx.H j).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin u)) *
            (inp.tau j ω.1) ^ (-ctx.P.betaSet ctx.q (slopeH (ctx.H j).p (inp.tau j ω.1)) ctx.lam
              (ctx.P.downSubtree ctx.origin u)) ≤ 1) := by
      refine prob_mono (ctx.stdExpSeq.isProb j).1 fun ω hrank => ⟨hrank, ?_⟩
      have htau1 : 1 ≤ inp.tau j ω.1 := (inp.tau_bounds j ω hrank).1
      have hp_le1 : (ctx.H j).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin u)) ≤ 1 :=
        Real.rpow_le_one (le_of_lt hp0) (le_of_lt hp1) (by linarith)
      have hbeta1 : 1 ≤ ctx.P.betaSet ctx.q (slopeH (ctx.H j).p (inp.tau j ω.1)) ctx.lam
          (ctx.P.downSubtree ctx.origin u) :=
        ctx.P.one_le_betaSet_downSubtree ctx.three_le_q ctx.pendant_roots
          (fun _ => ctx.three_le_lam) ctx.origin u
      have htau_le1 : (inp.tau j ω.1) ^ (-ctx.P.betaSet ctx.q (slopeH (ctx.H j).p (inp.tau j ω.1)) ctx.lam
          (ctx.P.downSubtree ctx.origin u)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos htau1 (by linarith)
      have hmul := mul_le_mul hp_le1 htau_le1
        (Real.rpow_nonneg (le_trans zero_le_one htau1) _) zero_le_one
      simpa using hmul
    have hdist := hj₁ j (le_max_right _ _)
    have hnn1 : 0 ≤ prob (ctx.stdExpLaw j) (fun ω =>
        inp.rankSortEvent j ω ∧
        (ctx.H j).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin u)) *
          (inp.tau j ω.1) ^ (-ctx.P.betaSet ctx.q (slopeH (ctx.H j).p (inp.tau j ω.1)) ctx.lam
            (ctx.P.downSubtree ctx.origin u)) ≤ 1) := prob_nonneg (ctx.stdExpSeq.isProb j).1 _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn1] at hdist
    have hge := hpos j
    change ε ≤ prob (ctx.stdExpLaw j) (inp.rankSortEvent j) at hge
    linarith
  · rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨j₁, hj₁⟩ := (Metric.tendsto_atTop.mp htend) η hη
    refine ⟨max j₀ j₁, fun j hj => ?_⟩
    have hp1 : (ctx.H j).p < 1 := (hj₀ j (le_trans (le_max_left _ _) hj)).1
    have hp0 : 0 < (ctx.H j).p := (ctx.H j).p_pos
    have hsub : prob (ctx.stdExpLaw j) (fun ω =>
        inp.rankSortEvent j ω ∧
        0 < slopeH (ctx.H j).p (inp.tau j ω.1) ∧
        ¬(ctx.P.betaSet ctx.q (slopeH (ctx.H j).p (inp.tau j ω.1)) ctx.lam
            (ctx.P.downSubtree ctx.origin u) ≤
          ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin u) /
            slopeH (ctx.H j).p (inp.tau j ω.1))) ≤
        prob (ctx.stdExpLaw j) (fun ω =>
          inp.rankSortEvent j ω ∧
          (ctx.H j).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin u)) *
            (inp.tau j ω.1) ^ (-ctx.P.betaSet ctx.q (slopeH (ctx.H j).p (inp.tau j ω.1)) ctx.lam
              (ctx.P.downSubtree ctx.origin u)) ≤ 1) := by
      refine prob_mono (ctx.stdExpSeq.isProb j).1 fun ω ⟨hrank, hh, hnot⟩ => ⟨hrank, ?_⟩
      push Not at hnot
      have htau1 : 1 ≤ inp.tau j ω.1 := (inp.tau_bounds j ω hrank).1
      have htau_gt1 : 1 < inp.tau j ω.1 := (slopeH_pos_iff hp0 hp1 htau1).mp hh
      rw [← rpow_div_slopeH hp0 hp1 htau_gt1, ← Real.rpow_add (lt_trans zero_lt_one htau_gt1)]
      exact Real.rpow_le_one_of_one_le_of_nonpos htau1 (by linarith)
    have hdist := hj₁ j (le_trans (le_max_right _ _) hj)
    have hnn1 : 0 ≤ prob (ctx.stdExpLaw j) (fun ω =>
        inp.rankSortEvent j ω ∧
        (ctx.H j).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin u)) *
          (inp.tau j ω.1) ^ (-ctx.P.betaSet ctx.q (slopeH (ctx.H j).p (inp.tau j ω.1)) ctx.lam
            (ctx.P.downSubtree ctx.origin u)) ≤ 1) := prob_nonneg (ctx.stdExpSeq.isProb j).1 _
    have hnn2 : 0 ≤ prob (ctx.stdExpLaw j) (fun ω =>
        inp.rankSortEvent j ω ∧
        0 < slopeH (ctx.H j).p (inp.tau j ω.1) ∧
        ¬(ctx.P.betaSet ctx.q (slopeH (ctx.H j).p (inp.tau j ω.1)) ctx.lam
            (ctx.P.downSubtree ctx.origin u) ≤
          ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin u) /
            slopeH (ctx.H j).p (inp.tau j ω.1))) := prob_nonneg (ctx.stdExpSeq.isProb j).1 _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn1] at hdist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn2]
    exact lt_of_le_of_lt hsub hdist

/-- Master pointwise bound for `n⁻¹ * L_J(w_J | Y)` (`powers.tex`, §§6.2, 6.3, 6.5):
parameterized over an arbitrary first-position kernel `K y` (standard or §8.3 conditioned pair)
satisfying `eq:label` with `(C_y, ρ_y, B_y)`, while all strict descendants of `y` use
`stdLabelKernel` and satisfy the child likelihood bounds. -/
theorem first_image_bound_pointwise (ctx : InductionContext)
    {j : ℕ} (hM1 : 1 ≤ (ctx.H j).M ctx.lam)
    {K : LabelKernels ctx.P (ctx.n j)} (y : ctx.I)
    (hK_desc : ∀ z ∈ (ctx.P.downSubtree ctx.origin y).erase y,
      K z = stdLabelKernel (ctx.H j) (ctx.S j) ctx.P z)
    {ρ_y : (Fin (ctx.P.r y) → Fin (ctx.n j)) → ℝ}
    {Cy By : ℝ} (hCy : 0 ≤ Cy) (hBy : 0 < By) (hρ : ∀ f, 0 ≤ ρ_y f)
    {Y : Fin (ctx.n j)} (hY_nu : 0 < (ctx.H j).nuClass (ctx.P.hostSide ctx.flip y) Y)
    (wJ : SubLabels ctx.P (ctx.n j) (ctx.P.downSubtree ctx.origin y))
    (hKy : K y Y (wJ ⟨y, ctx.P.self_mem_downSubtree ctx.origin y⟩) ≤
      Cy * ((ctx.H j).p ^ ctx.P.r y)⁻¹ * ρ_y (wJ ⟨y, ctx.P.self_mem_downSubtree ctx.origin y⟩) / By)
    {tau h : ℝ} (htau1 : 1 ≤ tau)
    {Cc : ctx.P.children ctx.origin y → ℝ} (hCc : ∀ c, 0 ≤ Cc c)
    (hchild : ∀ c : ctx.P.children ctx.origin y,
      likelihoodRatio (ctx.stdExpLaw j)
        (fun ω => ω.1 (ctx.P.parent ctx.origin c.1))
        (fun ω => restrictLabels (ctx.P.downSubtree ctx.origin c.1) ω.2)
        Y (restrictSubLabels (ctx.P.downSubtree_child_ssubset c.2).subset wJ) ≤
      Cc c * (((ctx.H j).M ctx.lam)⁻¹ *
        (ctx.H j).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin c.1)) *
        tau ^ (-ctx.P.betaSet ctx.q h ctx.lam (ctx.P.downSubtree ctx.origin c.1)))) :
    ((ctx.n j : ℝ))⁻¹ * subtreeL (ctx.H j) ctx.P ctx.origin K y Y wJ ≤
      (Cy * ∏ c : ctx.P.children ctx.origin y, Cc c) *
        ((ctx.H j).M ctx.lam)⁻¹ *
        (ctx.H j).p ^ (1 - ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin y)) *
        (By * ∏ c : ctx.P.children ctx.origin y,
          tau ^ ctx.P.betaSet ctx.q h ctx.lam (ctx.P.downSubtree ctx.origin c.1))⁻¹ *
        ctx.qStarLaw j y ρ_y wJ := by
  have hp_pos : 0 < (ctx.H j).p := (ctx.H j).p_pos
  have hM_pos : 0 < (ctx.H j).M ctx.lam := lt_of_lt_of_le zero_lt_one hM1
  have htau_pos : 0 < tau := lt_of_lt_of_le zero_lt_one htau1
  have hvalid := stdLabelKernel_isValid (ctx.H j) (ctx.S j) ctx.P ctx.flip ctx.r_le_q
  rw [subtreeL_eq_mul_prod_children (ctx.H j) ctx.P ctx.origin K y Y wJ]
  have hchild_le : ∀ c : ctx.P.children ctx.origin y,
      subtreeK (ctx.H j) ctx.P ctx.origin K c.1 Y
        (restrictSubLabels (ctx.P.downSubtree_child_ssubset c.2).subset wJ) ≤
      (Cc c * ((ctx.H j).M ctx.lam)⁻¹ *
        (ctx.H j).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin c.1)) *
        tau ^ (-ctx.P.betaSet ctx.q h ctx.lam (ctx.P.downSubtree ctx.origin c.1))) *
        ctx.stdSigma j c.1 (restrictSubLabels (ctx.P.downSubtree_child_ssubset c.2).subset wJ) := by
    intro c
    have hK_eq : subtreeK (ctx.H j) ctx.P ctx.origin K c.1 Y
        (restrictSubLabels (ctx.P.downSubtree_child_ssubset c.2).subset wJ) =
        subtreeK (ctx.H j) ctx.P ctx.origin (stdLabelKernel (ctx.H j) (ctx.S j) ctx.P) c.1 Y
          (restrictSubLabels (ctx.P.downSubtree_child_ssubset c.2).subset wJ) := by
      refine subtreeK_congr_K _ _ _ c.1 (fun z hz => hK_desc z (Finset.mem_erase.mpr ⟨?_,
        (ctx.P.downSubtree_child_ssubset c.2).subset hz⟩)) _ _
      intro hzy
      rw [hzy] at hz
      exact ctx.P.self_notMem_biUnion_children_downSubtree ctx.origin y
        (Finset.mem_biUnion.mpr ⟨c.1, c.2, hz⟩)
    rw [hK_eq]
    have hc_ne : c.1 ≠ ctx.origin := by
      intro h0
      have hp := (ctx.P.mem_children_iff ctx.origin y c.1).mp c.2
      have h2 := hp.2
      rw [h0, SimpleGraph.dist_self] at h2; omega
    have hpar_eq : ctx.P.parent ctx.origin c.1 = y :=
      (ctx.P.eq_parent_of_isParent ((ctx.P.mem_children_iff ctx.origin y c.1).mp c.2)).symm
    have hY_c : 0 < (ctx.H j).nuClass (ctx.P.hostSide ctx.flip (ctx.P.parent ctx.origin c.1)) Y := by
      rwa [hpar_eq]
    rw [subtreeK_eq_sigma_mul_likRatio ctx j hc_ne hY_c, mul_comm]
    have hσ_nn : 0 ≤ ctx.stdSigma j c.1
        (restrictSubLabels (ctx.P.downSubtree_child_ssubset c.2).subset wJ) :=
      ((ctx.stdExpSeq.isProb j).marginal _).1 _
    have hhc := hchild c
    have hrew : Cc c * (((ctx.H j).M ctx.lam)⁻¹ *
        (ctx.H j).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin c.1)) *
        tau ^ (-ctx.P.betaSet ctx.q h ctx.lam (ctx.P.downSubtree ctx.origin c.1))) =
        Cc c * ((ctx.H j).M ctx.lam)⁻¹ *
        (ctx.H j).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin c.1)) *
        tau ^ (-ctx.P.betaSet ctx.q h ctx.lam (ctx.P.downSubtree ctx.origin c.1)) := by ring
    rw [hrew] at hhc
    exact mul_le_mul_of_nonneg_right hhc hσ_nn
  have hchild_nn : ∀ c : ctx.P.children ctx.origin y,
      0 ≤ subtreeK (ctx.H j) ctx.P ctx.origin K c.1 Y
        (restrictSubLabels (ctx.P.downSubtree_child_ssubset c.2).subset wJ) := by
    intro c
    have hK_eq : subtreeK (ctx.H j) ctx.P ctx.origin K c.1 Y
        (restrictSubLabels (ctx.P.downSubtree_child_ssubset c.2).subset wJ) =
        subtreeK (ctx.H j) ctx.P ctx.origin (stdLabelKernel (ctx.H j) (ctx.S j) ctx.P) c.1 Y
          (restrictSubLabels (ctx.P.downSubtree_child_ssubset c.2).subset wJ) := by
      refine subtreeK_congr_K _ _ _ c.1 (fun z hz => hK_desc z (Finset.mem_erase.mpr ⟨?_,
        (ctx.P.downSubtree_child_ssubset c.2).subset hz⟩)) _ _
      intro hzy
      rw [hzy] at hz
      exact ctx.P.self_notMem_biUnion_children_downSubtree ctx.origin y
        (Finset.mem_biUnion.mpr ⟨c.1, c.2, hz⟩)
    rw [hK_eq]
    exact subtreeK_nonneg _ _ _ hvalid.1 c.1 Y _
  have hprod_bound :
      ∏ c : ctx.P.children ctx.origin y,
        subtreeK (ctx.H j) ctx.P ctx.origin K c.1 Y
          (restrictSubLabels (ctx.P.downSubtree_child_ssubset c.2).subset wJ) ≤
      (∏ c : ctx.P.children ctx.origin y, Cc c) *
      (∏ _c : ctx.P.children ctx.origin y, ((ctx.H j).M ctx.lam)⁻¹) *
      (∏ c : ctx.P.children ctx.origin y,
        (ctx.H j).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin c.1))) *
      (∏ c : ctx.P.children ctx.origin y,
        tau ^ (-ctx.P.betaSet ctx.q h ctx.lam (ctx.P.downSubtree ctx.origin c.1))) *
      (∏ c : ctx.P.children ctx.origin y,
        ctx.stdSigma j c.1 (restrictSubLabels (ctx.P.downSubtree_child_ssubset c.2).subset wJ)) := by
    have hle := finset_prod_le_prod Finset.univ (fun c _ => hchild_nn c) (fun c _ => hchild_le c)
    simpa only [Finset.prod_mul_distrib] using hle
  have hKy_nn : 0 ≤ Cy * ((ctx.H j).p ^ ctx.P.r y)⁻¹ *
      ρ_y (wJ ⟨y, ctx.P.self_mem_downSubtree ctx.origin y⟩) / By :=
    div_nonneg (mul_nonneg (mul_nonneg hCy (inv_nonneg.mpr (pow_nonneg (le_of_lt hp_pos) _)))
      (hρ _)) (le_of_lt hBy)
  have hprod_nn : 0 ≤ ∏ c : ctx.P.children ctx.origin y,
      subtreeK (ctx.H j) ctx.P ctx.origin K c.1 Y
        (restrictSubLabels (ctx.P.downSubtree_child_ssubset c.2).subset wJ) :=
    Finset.prod_nonneg fun c _ => hchild_nn c
  have hstep1 := mul_le_mul hKy hprod_bound hprod_nn hKy_nn
  have hstep2 := mul_le_mul_of_nonneg_left hstep1 (inv_nonneg.mpr (Nat.cast_nonneg (ctx.n j)))
  -- Combine powers of `p`, `M⁻¹`, `τ`, and `qStarLaw`.
  have hM_prod_le1 : ∏ _c : ctx.P.children ctx.origin y, ((ctx.H j).M ctx.lam)⁻¹ ≤ 1 :=
    finset_prod_le_one Finset.univ (fun _ _ => inv_nonneg.mpr (le_of_lt hM_pos))
      (fun _ _ => inv_le_one_of_one_le₀ hM1)
  have hp_comb :
      (ctx.H j).p ^ ctx.lam * ((ctx.H j).p ^ ctx.P.r y)⁻¹ *
        ∏ c : ctx.P.children ctx.origin y,
          (ctx.H j).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin c.1)) =
      (ctx.H j).p ^ (1 - ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin y)) := by
    rw [← Real.rpow_natCast (ctx.H j).p (ctx.P.r y), ← Real.rpow_neg (le_of_lt hp_pos),
      finset_prod_rpow_eq Finset.univ hp_pos, ← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]
    congr 1
    rw [ctx.P.wSet_downSubtree_eq ctx.origin y ctx.lam]
    unfold ConnectedPiece.wVert
    rw [Finset.sum_neg_distrib, Finset.sum_coe_sort (ctx.P.children ctx.origin y)
      (fun c => ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin c))]
    ring
  have htau_comb :
      By⁻¹ * ∏ c : ctx.P.children ctx.origin y,
        tau ^ (-ctx.P.betaSet ctx.q h ctx.lam (ctx.P.downSubtree ctx.origin c.1)) =
      (By * ∏ c : ctx.P.children ctx.origin y,
        tau ^ ctx.P.betaSet ctx.q h ctx.lam (ctx.P.downSubtree ctx.origin c.1))⁻¹ := by
    have h1 : ∀ c : ctx.P.children ctx.origin y,
        tau ^ (-ctx.P.betaSet ctx.q h ctx.lam (ctx.P.downSubtree ctx.origin c.1)) =
        (tau ^ ctx.P.betaSet ctx.q h ctx.lam (ctx.P.downSubtree ctx.origin c.1))⁻¹ :=
      fun c => Real.rpow_neg (le_of_lt htau_pos) _
    simp_rw [h1]
    rw [mul_inv, Finset.prod_inv_distrib]
  refine le_trans hstep2 ?_
  rw [ctx.inv_n_eq_inv_M_mul_p_rpow j]
  have hrhs_eq :
      ((ctx.H j).M ctx.lam)⁻¹ * (ctx.H j).p ^ ctx.lam *
        (Cy * ((ctx.H j).p ^ ctx.P.r y)⁻¹ *
          ρ_y (wJ ⟨y, ctx.P.self_mem_downSubtree ctx.origin y⟩) / By *
        ((∏ c : ctx.P.children ctx.origin y, Cc c) *
         (∏ _c : ctx.P.children ctx.origin y, ((ctx.H j).M ctx.lam)⁻¹) *
         (∏ c : ctx.P.children ctx.origin y,
           (ctx.H j).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin c.1))) *
         (∏ c : ctx.P.children ctx.origin y,
           tau ^ (-ctx.P.betaSet ctx.q h ctx.lam (ctx.P.downSubtree ctx.origin c.1))) *
         (∏ c : ctx.P.children ctx.origin y,
           ctx.stdSigma j c.1 (restrictSubLabels (ctx.P.downSubtree_child_ssubset c.2).subset wJ)))) =
      (∏ _c : ctx.P.children ctx.origin y, ((ctx.H j).M ctx.lam)⁻¹) *
      ((Cy * ∏ c : ctx.P.children ctx.origin y, Cc c) *
        ((ctx.H j).M ctx.lam)⁻¹ *
        ((ctx.H j).p ^ ctx.lam * ((ctx.H j).p ^ ctx.P.r y)⁻¹ *
          ∏ c : ctx.P.children ctx.origin y,
            (ctx.H j).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin c.1))) *
        (By⁻¹ * ∏ c : ctx.P.children ctx.origin y,
          tau ^ (-ctx.P.betaSet ctx.q h ctx.lam (ctx.P.downSubtree ctx.origin c.1))) *
        ctx.qStarLaw j y ρ_y wJ) := by
    unfold InductionContext.qStarLaw
    rw [div_eq_mul_inv]
    ring
  rw [hrhs_eq, hp_comb, htau_comb]
  have hmain_nn : 0 ≤ (Cy * ∏ c : ctx.P.children ctx.origin y, Cc c) *
      ((ctx.H j).M ctx.lam)⁻¹ *
      (ctx.H j).p ^ (1 - ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin y)) *
      (By * ∏ c : ctx.P.children ctx.origin y,
        tau ^ ctx.P.betaSet ctx.q h ctx.lam (ctx.P.downSubtree ctx.origin c.1))⁻¹ *
      ctx.qStarLaw j y ρ_y wJ := by
    have hCnn : 0 ≤ Cy * ∏ c : ctx.P.children ctx.origin y, Cc c :=
      mul_nonneg hCy (Finset.prod_nonneg fun c _ => hCc c)
    have hqnn : 0 ≤ ctx.qStarLaw j y ρ_y wJ := by
      unfold InductionContext.qStarLaw
      exact mul_nonneg (hρ _) (Finset.prod_nonneg fun c _ => ((ctx.stdExpSeq.isProb j).marginal _).1 _)
    have hBnn : 0 ≤ By * ∏ c : ctx.P.children ctx.origin y,
        tau ^ ctx.P.betaSet ctx.q h ctx.lam (ctx.P.downSubtree ctx.origin c.1) :=
      mul_nonneg (le_of_lt hBy) (Finset.prod_nonneg fun c _ => Real.rpow_nonneg (le_of_lt htau_pos) _)
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCnn (inv_nonneg.mpr (le_of_lt hM_pos)))
      (Real.rpow_nonneg (le_of_lt hp_pos) _)) (inv_nonneg.mpr hBnn)) hqnn
  calc
    (∏ _c : ctx.P.children ctx.origin y, ((ctx.H j).M ctx.lam)⁻¹) * _
        ≤ 1 * _ := mul_le_mul_of_nonneg_right hM_prod_le1 hmain_nn
    _ = _ := one_mul _

/-- Standard `eq:first` pointwise specialization (`powers.tex`, eq. (14)):
`ν(Y) * L_J(w_J | Y) ≤ (cNuHi * cLab * ∏ C_c) * M⁻¹ * p^{1 - w(J)} * τ^{-β(J)} * Q_J^*(w_J)`. -/
theorem first_image_bound (ctx : InductionContext) (inp : InductionInputs ctx)
    {j : ℕ} (hM1 : 1 ≤ (ctx.H j).M ctx.lam)
    {ω : (ctx.I → Fin (ctx.n j)) × AllLabels ctx.P (ctx.n j)}
    (hrank : inp.rankSortEvent j ω)
    (y : ctx.I)
    (hY_nu : 0 < (ctx.H j).nuClass (ctx.P.hostSide ctx.flip y) (ω.1 y))
    {Cc : ctx.P.children ctx.origin y → ℝ} (hCc : ∀ c, 0 ≤ Cc c)
    (hchild : ∀ c : ctx.P.children ctx.origin y,
      ctx.stdLikRatio j c.1 ω ≤
      Cc c * (((ctx.H j).M ctx.lam)⁻¹ *
        (ctx.H j).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin c.1)) *
        (inp.tau j ω.1) ^ (-ctx.P.betaSet ctx.q (slopeH (ctx.H j).p (inp.tau j ω.1)) ctx.lam
          (ctx.P.downSubtree ctx.origin c.1)))) :
    (ctx.H j).nuClass (ctx.P.hostSide ctx.flip y) (ω.1 y) *
      subtreeL (ctx.H j) ctx.P ctx.origin (stdLabelKernel (ctx.H j) (ctx.S j) ctx.P) y (ω.1 y)
        (restrictLabels (ctx.P.downSubtree ctx.origin y) ω.2) ≤
      (ctx.cNuHi * ctx.cLab * ∏ c : ctx.P.children ctx.origin y, Cc c) *
        ((ctx.H j).M ctx.lam)⁻¹ *
        (ctx.H j).p ^ (1 - ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin y)) *
        (inp.tau j ω.1) ^ (-ctx.P.betaSet ctx.q (slopeH (ctx.H j).p (inp.tau j ω.1)) ctx.lam
          (ctx.P.downSubtree ctx.origin y)) *
        ctx.qStarLaw j y (stdLabelComp (ctx.H j) (ctx.S j) ctx.P ctx.flip y)
          (restrictLabels (ctx.P.downSubtree ctx.origin y) ω.2) := by
  have htau1 : 1 ≤ inp.tau j ω.1 := (inp.tau_bounds j ω hrank).1
  have htau_pos : 0 < inp.tau j ω.1 := lt_of_lt_of_le zero_lt_one htau1
  have hY_side : (ctx.H j).hostG.side (ω.1 y) = ctx.P.hostSide ctx.flip y :=
    ((ctx.H j).degH_pos_of_nuClass_pos hY_nu).2
  have hKy := ctx.stdLabelKernel_uniform_bound j y hY_side (ω.2 y)
  have hchild' : ∀ c : ctx.P.children ctx.origin y,
      likelihoodRatio (ctx.stdExpLaw j)
        (fun ω' => ω'.1 (ctx.P.parent ctx.origin c.1))
        (fun ω' => restrictLabels (ctx.P.downSubtree ctx.origin c.1) ω'.2)
        (ω.1 y)
        (restrictSubLabels (ctx.P.downSubtree_child_ssubset c.2).subset
          (restrictLabels (ctx.P.downSubtree ctx.origin y) ω.2)) ≤
      Cc c * (((ctx.H j).M ctx.lam)⁻¹ *
        (ctx.H j).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin c.1)) *
        (inp.tau j ω.1) ^ (-ctx.P.betaSet ctx.q (slopeH (ctx.H j).p (inp.tau j ω.1)) ctx.lam
          (ctx.P.downSubtree ctx.origin c.1))) := by
    intro c
    have hpar_eq : ctx.P.parent ctx.origin c.1 = y :=
      (ctx.P.eq_parent_of_isParent ((ctx.P.mem_children_iff ctx.origin y c.1).mp c.2)).symm
    have hsub_eq : restrictSubLabels (ctx.P.downSubtree_child_ssubset c.2).subset
        (restrictLabels (ctx.P.downSubtree ctx.origin y) ω.2) =
        restrictLabels (ctx.P.downSubtree ctx.origin c.1) ω.2 := rfl
    rw [hsub_eq]
    have hc0 := hchild c
    unfold InductionContext.stdLikRatio at hc0
    have hpar_arg : ω.1 (ctx.P.parent ctx.origin c.1) = ω.1 y := congrArg ω.1 hpar_eq
    rwa [hpar_arg] at hc0
  have hpt := first_image_bound_pointwise ctx hM1 y (fun _ _ => rfl)
    (le_of_lt ctx.cLab_pos) (stdLabelDenom_pos ctx j y (ω.1 y))
    (stdLabelComp_isProb (ctx.H j) (ctx.S j) ctx.P ctx.flip ctx.r_le_q y).1
    hY_nu (restrictLabels (ctx.P.downSubtree ctx.origin y) ω.2) hKy htau1 hCc hchild'
  -- Bound `By * ∏ τ^{β(J_c)} ≥ τ^{β(J)}` via `betaVal_superadd`.
  have hdenom_ge : (inp.tau j ω.1) ^
      ctx.P.betaSet ctx.q (slopeH (ctx.H j).p (inp.tau j ω.1)) ctx.lam
        (ctx.P.downSubtree ctx.origin y) ≤
      stdLabelDenom (ctx.S j) ctx.P y (ω.1 y) *
      ∏ c : ctx.P.children ctx.origin y,
        (inp.tau j ω.1) ^ ctx.P.betaSet ctx.q (slopeH (ctx.H j).p (inp.tau j ω.1)) ctx.lam
          (ctx.P.downSubtree ctx.origin c.1) := by
    have hsuper : ctx.P.betaSet ctx.q (slopeH (ctx.H j).p (inp.tau j ω.1)) ctx.lam
          (ctx.P.downSubtree ctx.origin y) ≤
        (ctx.P.bVert ctx.q y : ℝ) +
          ∑ c ∈ ctx.P.children ctx.origin y,
            ctx.P.betaSet ctx.q (slopeH (ctx.H j).p (inp.tau j ω.1)) ctx.lam
              (ctx.P.downSubtree ctx.origin c) :=
      betaVal_superadd ctx.q (slopeH (ctx.H j).p (inp.tau j ω.1)) ctx.lam
        (ctx.P.bVert ctx.q y) (ctx.P.bSet ctx.q (ctx.P.downSubtree ctx.origin y))
        (ctx.P.children ctx.origin y) (fun c => ctx.P.bSet ctx.q (ctx.P.downSubtree ctx.origin c))
        (fun _ => ctx.three_le_lam) (ctx.P.bSet_downSubtree_eq ctx.origin y ctx.q)
    have hBy_ge := stdLabelDenom_ge_tau_pow_bVert ctx inp hrank y
    calc
      (inp.tau j ω.1) ^ ctx.P.betaSet ctx.q (slopeH (ctx.H j).p (inp.tau j ω.1)) ctx.lam
            (ctx.P.downSubtree ctx.origin y)
          ≤ (inp.tau j ω.1) ^ ((ctx.P.bVert ctx.q y : ℝ) +
              ∑ c ∈ ctx.P.children ctx.origin y,
                ctx.P.betaSet ctx.q (slopeH (ctx.H j).p (inp.tau j ω.1)) ctx.lam
                  (ctx.P.downSubtree ctx.origin c)) :=
            Real.rpow_le_rpow_of_exponent_le htau1 hsuper
      _ = (inp.tau j ω.1) ^ (ctx.P.bVert ctx.q y : ℝ) *
          ∏ c ∈ ctx.P.children ctx.origin y,
            (inp.tau j ω.1) ^ ctx.P.betaSet ctx.q (slopeH (ctx.H j).p (inp.tau j ω.1)) ctx.lam
              (ctx.P.downSubtree ctx.origin c) := by
            rw [Real.rpow_add htau_pos, finset_prod_rpow_eq _ htau_pos]
      _ = (inp.tau j ω.1) ^ (ctx.P.bVert ctx.q y : ℝ) *
          ∏ c : ctx.P.children ctx.origin y,
            (inp.tau j ω.1) ^ ctx.P.betaSet ctx.q (slopeH (ctx.H j).p (inp.tau j ω.1)) ctx.lam
              (ctx.P.downSubtree ctx.origin c.1) := by
            rw [← Finset.prod_coe_sort (ctx.P.children ctx.origin y)]
      _ ≤ stdLabelDenom (ctx.S j) ctx.P y (ω.1 y) *
          ∏ c : ctx.P.children ctx.origin y,
            (inp.tau j ω.1) ^ ctx.P.betaSet ctx.q (slopeH (ctx.H j).p (inp.tau j ω.1)) ctx.lam
              (ctx.P.downSubtree ctx.origin c.1) :=
            mul_le_mul_of_nonneg_right hBy_ge
              (Finset.prod_nonneg fun c _ => Real.rpow_nonneg (le_of_lt htau_pos) _)
  have hinv_le :
      (stdLabelDenom (ctx.S j) ctx.P y (ω.1 y) *
        ∏ c : ctx.P.children ctx.origin y,
          (inp.tau j ω.1) ^ ctx.P.betaSet ctx.q (slopeH (ctx.H j).p (inp.tau j ω.1)) ctx.lam
            (ctx.P.downSubtree ctx.origin c.1))⁻¹ ≤
      (inp.tau j ω.1) ^ (-ctx.P.betaSet ctx.q (slopeH (ctx.H j).p (inp.tau j ω.1)) ctx.lam
        (ctx.P.downSubtree ctx.origin y)) := by
    rw [Real.rpow_neg (le_of_lt htau_pos)]
    exact inv_anti₀ (Real.rpow_pos_of_pos htau_pos _) hdenom_ge
  have hnu_le : (ctx.H j).nuClass (ctx.P.hostSide ctx.flip y) (ω.1 y) ≤
      ctx.cNuHi * ((ctx.n j : ℝ))⁻¹ := by
    rw [← div_eq_mul_inv]; exact ctx.nuClass_le_cNuHi_div_n j _ _
  have hL_nn : 0 ≤ subtreeL (ctx.H j) ctx.P ctx.origin (stdLabelKernel (ctx.H j) (ctx.S j) ctx.P) y
      (ω.1 y) (restrictLabels (ctx.P.downSubtree ctx.origin y) ω.2) :=
    subtreeL_nonneg _ _ _ (stdLabelKernel_isValid (ctx.H j) (ctx.S j) ctx.P ctx.flip ctx.r_le_q).1 _ _ _
  have hstep1 :
      (ctx.H j).nuClass (ctx.P.hostSide ctx.flip y) (ω.1 y) *
        subtreeL (ctx.H j) ctx.P ctx.origin (stdLabelKernel (ctx.H j) (ctx.S j) ctx.P) y (ω.1 y)
          (restrictLabels (ctx.P.downSubtree ctx.origin y) ω.2) ≤
      ctx.cNuHi * (((ctx.n j : ℝ))⁻¹ *
        subtreeL (ctx.H j) ctx.P ctx.origin (stdLabelKernel (ctx.H j) (ctx.S j) ctx.P) y (ω.1 y)
          (restrictLabels (ctx.P.downSubtree ctx.origin y) ω.2)) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hnu_le hL_nn
  have hstep2 := mul_le_mul_of_nonneg_left hpt (le_of_lt ctx.cNuHi_pos)
  have hstep3 :
      ctx.cNuHi *
        ((ctx.cLab * ∏ c : ctx.P.children ctx.origin y, Cc c) *
          ((ctx.H j).M ctx.lam)⁻¹ *
          (ctx.H j).p ^ (1 - ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin y)) *
          (stdLabelDenom (ctx.S j) ctx.P y (ω.1 y) *
            ∏ c : ctx.P.children ctx.origin y,
              (inp.tau j ω.1) ^ ctx.P.betaSet ctx.q (slopeH (ctx.H j).p (inp.tau j ω.1)) ctx.lam
                (ctx.P.downSubtree ctx.origin c.1))⁻¹ *
          ctx.qStarLaw j y (stdLabelComp (ctx.H j) (ctx.S j) ctx.P ctx.flip y)
            (restrictLabels (ctx.P.downSubtree ctx.origin y) ω.2)) ≤
      (ctx.cNuHi * ctx.cLab * ∏ c : ctx.P.children ctx.origin y, Cc c) *
        ((ctx.H j).M ctx.lam)⁻¹ *
        (ctx.H j).p ^ (1 - ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin y)) *
        (inp.tau j ω.1) ^ (-ctx.P.betaSet ctx.q (slopeH (ctx.H j).p (inp.tau j ω.1)) ctx.lam
          (ctx.P.downSubtree ctx.origin y)) *
        ctx.qStarLaw j y (stdLabelComp (ctx.H j) (ctx.S j) ctx.P ctx.flip y)
          (restrictLabels (ctx.P.downSubtree ctx.origin y) ω.2) := by
    have hfront_nn : 0 ≤ (ctx.cNuHi * ctx.cLab * ∏ c : ctx.P.children ctx.origin y, Cc c) *
        ((ctx.H j).M ctx.lam)⁻¹ *
        (ctx.H j).p ^ (1 - ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin y)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt ctx.cNuHi_pos) (le_of_lt ctx.cLab_pos))
        (Finset.prod_nonneg fun c _ => hCc c)) (inv_nonneg.mpr (le_trans zero_le_one hM1)))
        (Real.rpow_nonneg (le_of_lt (ctx.H j).p_pos) _)
    have hq_nn : 0 ≤ ctx.qStarLaw j y (stdLabelComp (ctx.H j) (ctx.S j) ctx.P ctx.flip y)
        (restrictLabels (ctx.P.downSubtree ctx.origin y) ω.2) :=
      (ctx.qStarLaw_isProb j y (stdLabelComp_isProb (ctx.H j) (ctx.S j) ctx.P ctx.flip ctx.r_le_q y)).1 _
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_le hfront_nn) hq_nn
    linarith
  exact le_trans (le_trans hstep1 hstep2) hstep3

/-- 3-way marginal corollary of `marginal_jointExpLaw_reroot`: for `u ≠ origin`, the exact
joint marginal of `(X_{parent u}, X_u, W_F)` is `ν(c) * P(c, Y) * L_F(w_F | Y)`. -/
theorem marginal_jointExpLaw_anchor_firstImg_subLabels {I : Type} [Fintype I] [DecidableEq I]
    {n : ℕ} (H : PrunedHost n) (P : ConnectedPiece I) (origin : I) (flip : Bool)
    {K : LabelKernels P n} (hK : IsValidKernels H P flip K)
    {u : I} (hu : u ≠ origin) (c Y : Fin n)
    (wF : SubLabels P n (P.downSubtree origin u)) :
    marginal (jointExpLaw H P origin flip K)
      (fun ω => (ω.1 (P.parent origin u), ω.1 u, restrictLabels (P.downSubtree origin u) ω.2))
      (c, Y, wF) =
      H.nuClass (P.hostSide flip (P.parent origin u)) c * H.transP c Y *
        subtreeL H P origin K u Y wF := by
  classical
  set p := P.parent origin u
  have hp_not_ch : p ∉ P.children origin u := P.parent_notMem_children hu
  have hnbrs : P.nbrs u = insert p (P.children origin u) := P.nbrs_eq_insert_parent_children hu
  have hp_nb : p ∈ P.nbrs u := by rw [hnbrs]; exact Finset.mem_insert_self p _
  let β_v : P.nbrs u → Type := fun v =>
    if v.1 = p then Fin n
    else if v.1 ∈ P.children origin u then SubLabels P n (P.downSubtree origin v.1)
    else Unit
  let obs_v : ∀ v : P.nbrs u,
      ((P.downSubtree u v.1 → Fin n) × SubLabels P n (P.downSubtree u v.1)) → β_v v :=
    fun v ω_v =>
      if hvp : v.1 = p then cast (by simp [β_v, hvp]) (ω_v.1 ⟨v.1, P.self_mem_downSubtree u v.1⟩)
      else if hvc : v.1 ∈ P.children origin u then
        cast (by simp [β_v, hvp, hvc])
          (fun z : P.downSubtree origin v.1 =>
            ω_v.2 ⟨z.1, (P.downSubtree_reroot_child hvc).symm ▸ z.2⟩)
      else cast (by simp [β_v, hvp, hvc]) ()
  let bv : ∀ v : P.nbrs u, β_v v := fun v =>
    if hvp : v.1 = p then cast (by simp [β_v, hvp]) c
    else if hvc : v.1 ∈ P.children origin u then
      cast (by simp [β_v, hvp, hvc]) (restrictSubLabels (P.downSubtree_child_ssubset hvc).subset wF)
    else cast (by simp [β_v, hvp, hvc]) ()
  have heq_obs : ∀ ω : (I → Fin n) × AllLabels P n,
      (ω.1 p, ω.1 u, restrictLabels (P.downSubtree origin u) ω.2) = (c, Y, wF) ↔
      (ω.1 u, ω.2 u, fun v : P.nbrs u => obs_v v (fun z => ω.1 z.1, fun z => ω.2 z.1)) =
        (Y, wF ⟨u, P.self_mem_downSubtree origin u⟩, bv) := by
    intro ω
    constructor
    · intro h
      rcases Prod.mk.inj h with ⟨hc, h2⟩
      rcases Prod.mk.inj h2 with ⟨hY, hw⟩
      refine Prod.ext hY (Prod.ext (congrFun hw ⟨u, P.self_mem_downSubtree origin u⟩) ?_)
      funext v
      dsimp only [obs_v, bv]
      by_cases hvp : v.1 = p
      · simp only [hvp, ↓reduceDIte]
        congr 1
      · by_cases hvc : v.1 ∈ P.children origin u
        · simp only [hvp, hvc, ↓reduceDIte]
          congr 1
          funext z
          exact congrFun hw ⟨z.1, (P.downSubtree_child_ssubset hvc).subset z.2⟩
        · simp only [hvp, hvc, ↓reduceDIte]
    · intro h
      rcases Prod.mk.inj h with ⟨hY, h2⟩
      rcases Prod.mk.inj h2 with ⟨hfu, hrest⟩
      have hvp := congrFun hrest ⟨p, hp_nb⟩
      dsimp only [obs_v, bv] at hvp
      simp only [↓reduceDIte] at hvp
      have hc : ω.1 p = c := (cast_inj _).mp hvp
      refine Prod.ext hc (Prod.ext hY ?_)
      funext ⟨z, hz⟩
      by_cases hzu : z = u
      · subst hzu; exact hfu
      · obtain ⟨ch, hch, hzch⟩ := P.exists_child_of_mem_downSubtree_ne hz hzu
        have hch_ne_p : ch ≠ p := fun h0 => hp_not_ch (h0 ▸ hch)
        have hch_nb : ch ∈ P.nbrs u := P.children_subset_nbrs origin u hch
        have hvch := congrFun hrest ⟨ch, hch_nb⟩
        dsimp only [obs_v, bv] at hvch
        simp only [hch_ne_p, hch, ↓reduceDIte] at hvch
        exact congrFun ((cast_inj _).mp hvch) ⟨z, hzch⟩
  have hmarg_eq : marginal (jointExpLaw H P origin flip K)
      (fun ω => (ω.1 p, ω.1 u, restrictLabels (P.downSubtree origin u) ω.2)) (c, Y, wF) =
      marginal (jointExpLaw H P origin flip K)
      (fun ω => (ω.1 u, ω.2 u,
        fun v : P.nbrs u => obs_v v (fun z => ω.1 z.1, fun z => ω.2 z.1)))
      (Y, wF ⟨u, P.self_mem_downSubtree origin u⟩, bv) := by
    unfold marginal
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h : (ω.1 p, ω.1 u, restrictLabels (P.downSubtree origin u) ω.2) = (c, Y, wF)
    · simp [h, (heq_obs ω).mp h]
    · simp [h, mt (heq_obs ω).mpr h]
  rw [hmarg_eq, marginal_jointExpLaw_reroot H P origin u flip K (fun f => f) obs_v Y
    (wF ⟨u, P.self_mem_downSubtree origin u⟩) bv]
  have hK_id : marginal (K u Y) (fun f => f) (wF ⟨u, P.self_mem_downSubtree origin u⟩) =
      K u Y (wF ⟨u, P.self_mem_downSubtree origin u⟩) := by
    unfold marginal
    rw [Finset.sum_eq_single (wF ⟨u, P.self_mem_downSubtree origin u⟩)
      (fun f _ hf => by simp [hf]) (fun h => (h (Finset.mem_univ _)).elim)]
    simp
  rw [hK_id, subtreeL_eq_mul_prod_children H P origin K u Y wF]
  have hrev : H.nuClass (P.hostSide flip p) c * H.transP c Y =
      H.nuClass (P.hostSide flip u) Y * H.transP Y c := by
    have hside : P.hostSide flip p = !(P.hostSide flip u) := by
      have hadj : P.tree.Adj p u := (P.isParent_parent origin hu).1
      have hne := P.hostSide_adj flip hadj
      cases h1 : P.hostSide flip p <;> cases h2 : P.hostSide flip u <;> simp_all
    rw [hside, H.nuClass_mul_transP_symm]
    simp
  rw [hrev]
  by_cases hnu : 0 < H.nuClass (P.hostSide flip u) Y
  · obtain ⟨hYd, hYs⟩ := H.degH_pos_of_nuClass_pos hnu
    have hfactor_p :
        marginal (fun ω_v : (P.downSubtree u p → Fin n) × SubLabels P n (P.downSubtree u p) =>
          H.transP Y (ω_v.1 ⟨p, P.self_mem_downSubtree u p⟩) *
          compFullLaw H P u p K (ω_v.1 ⟨p, P.self_mem_downSubtree u p⟩) ω_v)
          (obs_v ⟨p, hp_nb⟩) (bv ⟨p, hp_nb⟩) = H.transP Y c := by
      unfold marginal
      have h1 : ∀ ω_v : (P.downSubtree u p → Fin n) × SubLabels P n (P.downSubtree u p),
          (if obs_v ⟨p, hp_nb⟩ ω_v = bv ⟨p, hp_nb⟩ then
            H.transP Y (ω_v.1 ⟨p, P.self_mem_downSubtree u p⟩) *
            compFullLaw H P u p K (ω_v.1 ⟨p, P.self_mem_downSubtree u p⟩) ω_v
           else 0) =
          H.transP Y c * compFullLaw H P u p K c ω_v := by
        intro ω_v
        have hiff : obs_v ⟨p, hp_nb⟩ ω_v = bv ⟨p, hp_nb⟩ ↔
            ω_v.1 ⟨p, P.self_mem_downSubtree u p⟩ = c := by
          dsimp only [obs_v, bv]; simp only [↓reduceDIte]; exact cast_inj _
        by_cases he : ω_v.1 ⟨p, P.self_mem_downSubtree u p⟩ = c
        · simp [hiff.mpr he, he]
        · have hcomp0 : compFullLaw H P u p K c ω_v = 0 := by unfold compFullLaw; simp [he]
          simp [mt hiff.mp he, hcomp0]
      simp_rw [h1, ← Finset.mul_sum]
      by_cases ht : 0 < H.transP Y c
      · have hadjH := H.adj_of_transP_pos ht
        have hcd : 0 < H.degH c := H.degH_pos_of_adj (H.subH.symm.symm _ _ hadjH)
        have hcs : H.hostG.side c = P.hostSide flip p := by
          have hneH := H.hostG.proper (H.subH_le hadjH)
          have hadjP : P.tree.Adj p u := (P.isParent_parent origin hu).1
          have hneP := P.hostSide_adj flip hadjP
          rw [hYs] at hneH
          cases h1' : P.hostSide flip p <;> cases h2' : H.hostG.side c <;> simp_all
        rw [(compFullLaw_isProb H P u flip hK p c hcd hcs).2, mul_one]
      · have ht0 : H.transP Y c = 0 := le_antisymm (not_lt.mp ht) (H.transP_nonneg Y c)
        rw [ht0, zero_mul]
    have hfactor_ch : ∀ v : P.nbrs u, v.1 ≠ p →
        marginal (fun ω_v => H.transP Y (ω_v.1 ⟨v.1, P.self_mem_downSubtree u v.1⟩) *
          compFullLaw H P u v.1 K (ω_v.1 ⟨v.1, P.self_mem_downSubtree u v.1⟩) ω_v) (obs_v v) (bv v) =
        if hvc : v.1 ∈ P.children origin u then
          subtreeK H P origin K v.1 Y (restrictSubLabels (P.downSubtree_child_ssubset hvc).subset wF)
        else 1 := by
      intro v hvp
      by_cases hvc : v.1 ∈ P.children origin u
      · simp only [hvc, ↓reduceDIte]
        rw [← marginal_compFullLaw_child_labels H P hvc K Y
          (restrictSubLabels (P.downSubtree_child_ssubset hvc).subset wF)]
        unfold marginal
        refine Finset.sum_congr rfl fun ω_v _ => ?_
        have hiff : obs_v v ω_v = bv v ↔
            (fun z : P.downSubtree origin v.1 =>
              ω_v.2 ⟨z.1, (P.downSubtree_reroot_child hvc).symm ▸ z.2⟩) =
            restrictSubLabels (P.downSubtree_child_ssubset hvc).subset wF := by
          dsimp only [obs_v, bv]; simp only [hvp, hvc, ↓reduceDIte]; exact cast_inj _
        by_cases he : obs_v v ω_v = bv v
        · simp [he, hiff.mp he]
        · simp [he, mt hiff.mpr he]
      · simp only [hvc, ↓reduceDIte]
        have htriv : ∀ ω_v, obs_v v ω_v = bv v := fun ω_v => by
          dsimp only [obs_v, bv]; simp [hvp, hvc]
        unfold marginal
        simp only [htriv, ↓reduceIte]
        exact sum_transP_mul_compFullLaw H P u flip hK v hYd hYs
    have hprod_split :
        ∏ v : P.nbrs u,
          marginal (fun ω_v => H.transP Y (ω_v.1 ⟨v.1, P.self_mem_downSubtree u v.1⟩) *
            compFullLaw H P u v.1 K (ω_v.1 ⟨v.1, P.self_mem_downSubtree u v.1⟩) ω_v)
            (obs_v v) (bv v) =
        H.transP Y c *
          ∏ ch : P.children origin u,
            subtreeK H P origin K ch.1 Y
              (restrictSubLabels (P.downSubtree_child_ssubset ch.2).subset wF) := by
      let g : I → ℝ := fun v =>
        if hv : v ∈ P.nbrs u then
          marginal (fun ω_v => H.transP Y (ω_v.1 ⟨v, P.self_mem_downSubtree u v⟩) *
            compFullLaw H P u v K (ω_v.1 ⟨v, P.self_mem_downSubtree u v⟩) ω_v)
            (obs_v ⟨v, hv⟩) (bv ⟨v, hv⟩)
        else 1
      have h1 : ∏ v : P.nbrs u,
          marginal (fun ω_v => H.transP Y (ω_v.1 ⟨v.1, P.self_mem_downSubtree u v.1⟩) *
            compFullLaw H P u v.1 K (ω_v.1 ⟨v.1, P.self_mem_downSubtree u v.1⟩) ω_v)
            (obs_v v) (bv v) = ∏ v ∈ P.nbrs u, g v := by
        rw [← Finset.prod_coe_sort (P.nbrs u) g]
        refine Finset.prod_congr rfl fun v _ => by simp [g, v.2]
      rw [h1, hnbrs, Finset.prod_insert hp_not_ch]
      have hgp : g p = H.transP Y c := by simp [g, hp_nb, hfactor_p]
      rw [hgp]
      congr 1
      rw [← Finset.prod_coe_sort (P.children origin u)]
      refine Finset.prod_congr rfl fun ch _ => ?_
      have hch_nb : ch.1 ∈ P.nbrs u := P.children_subset_nbrs origin u ch.2
      have hch_ne : ch.1 ≠ p := fun h0 => hp_not_ch (h0 ▸ ch.2)
      simp only [g, hch_nb, ↓reduceDIte]
      rw [hfactor_ch ⟨ch.1, hch_nb⟩ hch_ne]
      simp [ch.2]
    rw [hprod_split]
    ring
  · have hnu0 : H.nuClass (P.hostSide flip u) Y = 0 :=
      le_antisymm (not_lt.mp hnu) (H.nuClass_nonneg _ _)
    rw [hnu0, zero_mul, zero_mul, zero_mul, zero_mul]

/-- Section 6.2 (`first_image_must_be_diffuse`): on any positive rank/sorting subevent (which for
proper `u_F ≠ origin` lies inside the counterexample set `R_F > (j+1) M⁻¹ p^{-w(F)} τ^{-β(F)}`),
given the IH on all strict children of `u_F`, the first image `X_{u_F}` MUST be diffuse given the
subtree record `W = (anchor, W_F)`. -/
theorem first_image_must_be_diffuse (ctx : InductionContext) (inp : InductionInputs ctx)
    (u_F : ctx.I) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (E : ∀ j, ((ctx.I → Fin (ctx.n (φ j))) × AllLabels ctx.P (ctx.n (φ j))) → Prop)
    (hE_rank : ∀ j ω, E j ω → inp.rankSortEvent (φ j) ω)
    (hIH_children : ∀ c ∈ ctx.P.children ctx.origin u_F, LikBoundHolds ctx inp c)
    (hE_bad : u_F ≠ ctx.origin → ∀ j ω, E j ω →
      ((j : ℝ) + 1) *
        (((ctx.H (φ j)).M ctx.lam)⁻¹ *
          (ctx.H (φ j)).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin u_F)) *
          (inp.tau (φ j) ω.1) ^ (-ctx.P.betaSet ctx.q
            (slopeH (ctx.H (φ j)).p (inp.tau (φ j) ω.1)) ctx.lam
            (ctx.P.downSubtree ctx.origin u_F))) <
        ctx.stdLikRatio (φ j) u_F ω) :
    IsDiffuse (ctx.stdExpSeq.subseq φ) E (fun _ ω => ω.1 u_F)
      (fun j ω => ctx.subtreeRecordOf u_F (φ j) ω) := by
  classical
  have : ∀ j, Nonempty (Fin (ctx.n (φ j))) := fun j => ⟨⟨0, (ctx.H (φ j)).n_pos⟩⟩
  by_contra hnotdiff
  obtain ⟨ψ, ε, g, hψ, hε, hsucc⟩ := not_isDiffuse_iff_exists_predictor_subseq.mp hnotdiff
  let χ : ℕ → ℕ := φ ∘ ψ
  have hχ : StrictMono χ := hφ.comp hψ
  let E_succ : ∀ j, (ctx.stdExpSeq.subseq χ).Ω j → Prop := fun j ω =>
    E (ψ j) ω ∧ ω.1 u_F = g j (ctx.subtreeRecordOf u_F (χ j) ω) ∧ 0 < ctx.stdExpLaw (χ j) ω
  have hE_succ_pos : PositiveEvent (ctx.stdExpSeq.subseq χ) E_succ := by
    refine ⟨ε, hε, fun j => ?_⟩
    have h1 := hsucc j
    change ε ≤ prob (ctx.stdExpLaw (χ j))
      (fun ω => E (ψ j) ω ∧ ω.1 u_F = g j (ctx.subtreeRecordOf u_F (χ j) ω)) at h1
    change ε ≤ prob (ctx.stdExpLaw (χ j)) (E_succ j)
    have hpos_eq : prob (ctx.stdExpLaw (χ j))
        (fun ω => (E (ψ j) ω ∧ ω.1 u_F = g j (ctx.subtreeRecordOf u_F (χ j) ω)) ∧
          0 < ctx.stdExpLaw (χ j) ω) =
        prob (ctx.stdExpLaw (χ j))
          (fun ω => E (ψ j) ω ∧ ω.1 u_F = g j (ctx.subtreeRecordOf u_F (χ j) ω)) :=
      prob_and_law_pos (ctx.stdExpSeq.isProb (χ j)).1 _
    refine le_trans (le_trans h1 (le_of_eq hpos_eq.symm))
      (le_of_eq (prob_congr (fun _ => rfl) fun ω => ?_))
    simp [E_succ, and_assoc]
  -- Impose the child IH bounds on all children of `u_F`.
  let P_ch : ctx.I → ℝ → ∀ j, (ctx.stdExpSeq.subseq χ).Ω j → Prop := fun c C j ω =>
    ctx.stdLikRatio (χ j) c ω ≤
      C * (((ctx.H (χ j)).M ctx.lam)⁻¹ *
        (ctx.H (χ j)).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin c)) *
        (inp.tau (χ j) ω.1) ^ (-ctx.P.betaSet ctx.q (slopeH (ctx.H (χ j)).p (inp.tau (χ j) ω.1)) ctx.lam
          (ctx.P.downSubtree ctx.origin c)))
  have hch_loss : ∀ c ∈ ctx.P.children ctx.origin u_F,
      HoldsOutsideSmallLoss (ctx.stdExpSeq.subseq χ) E_succ (P_ch c) := by
    intro c hc
    exact ((hIH_children c hc).subseq hχ).mono_event (fun j ω h => hE_rank (ψ j) ω h.1)
  obtain ⟨Cc, j₁, hCc_pos, hE₁_pos⟩ :=
    PositiveEvent.inter_finset_holdsOutsideSmallLoss (ctx.P.children ctx.origin u_F) hE_succ_pos hch_loss
  let E₁ : ∀ j, ((ctx.stdExpSeq.subseq χ).subseq (fun j => j + j₁)).Ω j → Prop :=
    fun j ω => E_succ (j + j₁) ω ∧ ∀ c ∈ ctx.P.children ctx.origin u_F, P_ch c (Cc c) (j + j₁) ω
  have hE₁_sub : ∀ j ω, E₁ j ω →
      E_succ (j + j₁) ω ∧ ∀ c ∈ ctx.P.children ctx.origin u_F, P_ch c (Cc c) (j + j₁) ω :=
    fun _ _ h => h
  obtain ⟨j₀, hj₀⟩ := eventually_p_lt_one_and_M_ge_one ctx
  -- Note `j₁` is already absorbed into `ctx.stdExpSeq.subseq χ` shifted by `j₁`.
  let χ₁ : ℕ → ℕ := fun j => χ (j + j₁)
  have hχ₁ : StrictMono χ₁ := hχ.comp (fun _ _ h => Nat.add_lt_add_right h j₁)
  have hCc_sub : ∀ c : ctx.P.children ctx.origin u_F, 0 ≤ Cc c.1 := fun c => le_of_lt (hCc_pos c.1 c.2)
  set C_first : ℝ := ctx.cNuHi * ctx.cLab * ∏ c : ctx.P.children ctx.origin u_F, Cc c.1
  have hC_first_pos : 0 < C_first := by
    refine mul_pos (mul_pos ctx.cNuHi_pos ctx.cLab_pos) ?_
    exact Finset.prod_pos fun c _ => hCc_pos c.1 c.2
  by_cases hu : u_F = ctx.origin
  · -- Terminal case `u_F = origin`: `Pr(E₁) ≤ C_first * M⁻¹ → 0`.
    have hM_tend : Tendsto (fun j => (ctx.H (χ₁ j)).M ctx.lam) atTop atTop :=
      ctx.M_tendsto_atTop.comp hχ₁.tendsto_atTop
    refine false_of_positiveEvent_le_const_inv_pow (C := C_first) hE₁_pos hM_tend le_rfl ⟨j₀, fun j hj => ?_⟩
    have hχ₁_ge : j₀ ≤ χ₁ j := le_trans hj (hχ₁.id_le j)
    have hp1 : (ctx.H (χ₁ j)).p < 1 := (hj₀ (χ₁ j) hχ₁_ge).1
    have hM1 : 1 ≤ (ctx.H (χ₁ j)).M ctx.lam := (hj₀ (χ₁ j) hχ₁_ge).2
    have hvalid := stdLabelKernel_isValid (ctx.H (χ₁ j)) (ctx.S (χ₁ j)) ctx.P ctx.flip ctx.r_le_q
    change prob (ctx.stdExpLaw (χ₁ j)) (E₁ j) ≤ C_first * ((ctx.H (χ₁ j)).M ctx.lam)⁻¹ ^ 1
    rw [pow_one, ← sum_prob_and_eq (ctx.stdExpLaw (χ₁ j)) (E₁ j)
      (fun ω => restrictLabels (ctx.P.downSubtree ctx.origin u_F) ω.2)]
    have hterm : ∀ wF : SubLabels ctx.P (ctx.n (χ₁ j)) (ctx.P.downSubtree ctx.origin u_F),
        prob (ctx.stdExpLaw (χ₁ j))
          (fun ω => E₁ j ω ∧ restrictLabels (ctx.P.downSubtree ctx.origin u_F) ω.2 = wF) ≤
        C_first * ((ctx.H (χ₁ j)).M ctx.lam)⁻¹ *
          ctx.qStarLaw (χ₁ j) u_F (stdLabelComp (ctx.H (χ₁ j)) (ctx.S (χ₁ j)) ctx.P ctx.flip u_F) wF := by
      intro wF
      by_cases hex : ∃ ω, E₁ j ω ∧ restrictLabels (ctx.P.downSubtree ctx.origin u_F) ω.2 = wF
      · rcases hex with ⟨ω₀, hE₁₀, hw₀⟩
        obtain ⟨⟨hE₀, hpred₀, hpos₀⟩, hch₀⟩ := hE₁_sub j ω₀ hE₁₀
        have hrank₀ := hE_rank (ψ (j + j₁)) ω₀ hE₀
        have hY_nu := (jointExpLaw_pos_vertex_props hvalid.1 hpos₀ u_F).2.2
        have hpred_eq : ∀ ω, E₁ j ω ∧ restrictLabels (ctx.P.downSubtree ctx.origin u_F) ω.2 = wF →
            ω.1 u_F = ω₀.1 u_F := by
          intro ω ⟨hE₁ω, hwω⟩
          have hpredω := (hE₁_sub j ω hE₁ω).1.2.1
          have hrec_eq : ctx.subtreeRecordOf u_F (χ₁ j) ω = ctx.subtreeRecordOf u_F (χ₁ j) ω₀ := by
            unfold InductionContext.subtreeRecordOf
            simp only [hu, ↓reduceIte, hwω, hw₀]
          rw [hpredω, hrec_eq, ← hpred₀]
        have hprob_le : prob (ctx.stdExpLaw (χ₁ j))
            (fun ω => E₁ j ω ∧ restrictLabels (ctx.P.downSubtree ctx.origin u_F) ω.2 = wF) ≤
            marginal (ctx.stdExpLaw (χ₁ j))
              (fun ω => (ω.1 u_F, restrictLabels (ctx.P.downSubtree ctx.origin u_F) ω.2))
              (ω₀.1 u_F, wF) := by
          rw [marginal_eq_prob]
          exact prob_mono (ctx.stdExpSeq.isProb (χ₁ j)).1 fun ω h => Prod.ext (hpred_eq ω h) h.2
        change prob (ctx.stdExpLaw (χ₁ j)) _ ≤
          marginal (jointExpLaw (ctx.H (χ₁ j)) ctx.P ctx.origin ctx.flip
            (stdLabelKernel (ctx.H (χ₁ j)) (ctx.S (χ₁ j)) ctx.P))
            (fun ω => (ω.1 u_F, restrictLabels (ctx.P.downSubtree ctx.origin u_F) ω.2))
            (ω₀.1 u_F, wF) at hprob_le
        rw [marginal_jointExpLaw_firstImg_subLabels (ctx.H (χ₁ j)) ctx.P ctx.origin ctx.flip hvalid
          u_F (ω₀.1 u_F) wF, ← hw₀] at hprob_le
        have hfb := first_image_bound ctx inp hM1 hrank₀ u_F hY_nu hCc_sub
          (fun c => hch₀ c.1 c.2)
        have hbal : ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin u_F) ≤ 1 :=
          ctx.hbal _ (ctx.P.downSubtree_isConnectedSub_ind ctx.origin u_F)
        have hp_le1 : (ctx.H (χ₁ j)).p ^ (1 - ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin u_F)) ≤ 1 :=
          Real.rpow_le_one (le_of_lt (ctx.H (χ₁ j)).p_pos) (le_of_lt hp1) (by linarith)
        have htau1 : 1 ≤ inp.tau (χ₁ j) ω₀.1 := (inp.tau_bounds (χ₁ j) ω₀ hrank₀).1
        have hbeta1 : 1 ≤ ctx.P.betaSet ctx.q (slopeH (ctx.H (χ₁ j)).p (inp.tau (χ₁ j) ω₀.1)) ctx.lam
            (ctx.P.downSubtree ctx.origin u_F) :=
          ctx.P.one_le_betaSet_downSubtree ctx.three_le_q ctx.pendant_roots
            (fun _ => ctx.three_le_lam) ctx.origin u_F
        have htau_le1 : (inp.tau (χ₁ j) ω₀.1) ^
            (-ctx.P.betaSet ctx.q (slopeH (ctx.H (χ₁ j)).p (inp.tau (χ₁ j) ω₀.1)) ctx.lam
              (ctx.P.downSubtree ctx.origin u_F)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos htau1 (by linarith)
        have hq_nn := (ctx.qStarLaw_isProb (χ₁ j) u_F
          (stdLabelComp_isProb (ctx.H (χ₁ j)) (ctx.S (χ₁ j)) ctx.P ctx.flip ctx.r_le_q u_F)).1
          (restrictLabels (ctx.P.downSubtree ctx.origin u_F) ω₀.2)
        have hCM_nn : 0 ≤ C_first * ((ctx.H (χ₁ j)).M ctx.lam)⁻¹ :=
          mul_nonneg (le_of_lt hC_first_pos) (inv_nonneg.mpr (le_trans zero_le_one hM1))
        have hdrop : C_first * ((ctx.H (χ₁ j)).M ctx.lam)⁻¹ *
            (ctx.H (χ₁ j)).p ^ (1 - ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin u_F)) *
            (inp.tau (χ₁ j) ω₀.1) ^
              (-ctx.P.betaSet ctx.q (slopeH (ctx.H (χ₁ j)).p (inp.tau (χ₁ j) ω₀.1)) ctx.lam
                (ctx.P.downSubtree ctx.origin u_F)) ≤
            C_first * ((ctx.H (χ₁ j)).M ctx.lam)⁻¹ := by
          have hmul1 : (ctx.H (χ₁ j)).p ^ (1 - ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin u_F)) *
              (inp.tau (χ₁ j) ω₀.1) ^
                (-ctx.P.betaSet ctx.q (slopeH (ctx.H (χ₁ j)).p (inp.tau (χ₁ j) ω₀.1)) ctx.lam
                  (ctx.P.downSubtree ctx.origin u_F)) ≤ 1 := by
            have := mul_le_mul hp_le1 htau_le1
              (Real.rpow_nonneg (le_trans zero_le_one htau1) _) zero_le_one
            simpa using this
          have := mul_le_mul_of_nonneg_left hmul1 hCM_nn
          linarith
        rw [← hw₀]
        exact le_trans (le_trans hprob_le hfb) (mul_le_mul_of_nonneg_right hdrop hq_nn)
      · have h0 : prob (ctx.stdExpLaw (χ₁ j))
            (fun ω => E₁ j ω ∧ restrictLabels (ctx.P.downSubtree ctx.origin u_F) ω.2 = wF) = 0 := by
          unfold prob
          refine Finset.sum_eq_zero fun ω _ => ?_
          have hn : ¬(E₁ j ω ∧ restrictLabels (ctx.P.downSubtree ctx.origin u_F) ω.2 = wF) :=
            fun h => hex ⟨ω, h⟩
          simp [hn]
        rw [h0]
        exact mul_nonneg (mul_nonneg (le_of_lt hC_first_pos) (inv_nonneg.mpr (le_trans zero_le_one hM1)))
          ((ctx.qStarLaw_isProb (χ₁ j) u_F
            (stdLabelComp_isProb (ctx.H (χ₁ j)) (ctx.S (χ₁ j)) ctx.P ctx.flip ctx.r_le_q u_F)).1 wF)
    calc
      ∑ wF, prob (ctx.stdExpLaw (χ₁ j))
          (fun ω => E₁ j ω ∧ restrictLabels (ctx.P.downSubtree ctx.origin u_F) ω.2 = wF)
          ≤ ∑ wF, C_first * ((ctx.H (χ₁ j)).M ctx.lam)⁻¹ *
              ctx.qStarLaw (χ₁ j) u_F
                (stdLabelComp (ctx.H (χ₁ j)) (ctx.S (χ₁ j)) ctx.P ctx.flip u_F) wF :=
            Finset.sum_le_sum fun wF _ => hterm wF
      _ = C_first * ((ctx.H (χ₁ j)).M ctx.lam)⁻¹ *
            ∑ wF, ctx.qStarLaw (χ₁ j) u_F
              (stdLabelComp (ctx.H (χ₁ j)) (ctx.S (χ₁ j)) ctx.P ctx.flip u_F) wF := by
            rw [← Finset.mul_sum]
      _ = C_first * ((ctx.H (χ₁ j)).M ctx.lam)⁻¹ := by
            rw [(ctx.qStarLaw_isProb (χ₁ j) u_F
              (stdLabelComp_isProb (ctx.H (χ₁ j)) (ctx.S (χ₁ j)) ctx.P ctx.flip ctx.r_le_q u_F)).2,
              mul_one]
  · -- Proper case `u_F ≠ origin`: apply Items 2 & 3 to contradict `hE_bad`.
    rcases hE₁_pos with ⟨ε₁, hε₁, hE₁_mass⟩
    set η : ℝ := ε₁ / 4
    have hη : 0 < η := by positivity
    set C_Q : ℝ := 4 / ε₁
    have hC_Q : 0 < C_Q := by positivity
    set C_tot : ℝ := η⁻¹ * ctx.cTrans * C_first * C_Q
    obtain ⟨N, hN⟩ := exists_nat_gt C_tot
    let j := max j₀ N
    have hχ₁_ge : j₀ ≤ χ₁ j := le_trans (le_max_left _ _) (hχ₁.id_le j)
    have hM1 : 1 ≤ (ctx.H (χ₁ j)).M ctx.lam := (hj₀ (χ₁ j) hχ₁_ge).2
    have hvalid := stdLabelKernel_isValid (ctx.H (χ₁ j)) (ctx.S (χ₁ j)) ctx.P ctx.flip ctx.r_le_q
    let W_rec : ((ctx.I → Fin (ctx.n (χ₁ j))) × AllLabels ctx.P (ctx.n (χ₁ j))) →
        Fin (ctx.n (χ₁ j)) × SubLabels ctx.P (ctx.n (χ₁ j)) (ctx.P.downSubtree ctx.origin u_F) :=
      fun ω => (ω.1 (ctx.P.parent ctx.origin u_F),
        restrictLabels (ctx.P.downSubtree ctx.origin u_F) ω.2)
    let Q_star := ctx.qStarLaw (χ₁ j) u_F
      (stdLabelComp (ctx.H (χ₁ j)) (ctx.S (χ₁ j)) ctx.P ctx.flip u_F)
    have hQ_prob : IsProb Q_star := ctx.qStarLaw_isProb (χ₁ j) u_F
      (stdLabelComp_isProb (ctx.H (χ₁ j)) (ctx.S (χ₁ j)) ctx.P ctx.flip ctx.r_le_q u_F)
    -- Item 3 loss ≤ η = ε₁ / 4.
    have hloss3 : prob (ctx.stdExpLaw (χ₁ j))
        (fun ω => E₁ j ω ∧ condProb (ctx.stdExpLaw (χ₁ j)) (E₁ j) W_rec (W_rec ω) < η) ≤ η := by
      have h := prune_low_cond_mass_loss (ctx.stdExpSeq.isProb (χ₁ j)).1 (E₁ j) W_rec (le_of_lt hη)
      rwa [(ctx.stdExpSeq.isProb (χ₁ j)).2, mul_one] at h
    -- Item 2 loss ≤ 1 / C_Q = ε₁ / 4.
    have hloss2 : prob (ctx.stdExpLaw (χ₁ j))
        (fun ω => C_Q ≤ Q_star (restrictLabels (ctx.P.downSubtree ctx.origin u_F) ω.2) /
          ctx.stdSigma (χ₁ j) u_F (restrictLabels (ctx.P.downSubtree ctx.origin u_F) ω.2)) ≤ η := by
      have hnn : ∀ ω : (ctx.I → Fin (ctx.n (χ₁ j))) × AllLabels ctx.P (ctx.n (χ₁ j)),
          0 ≤ Q_star (restrictLabels (ctx.P.downSubtree ctx.origin u_F) ω.2) /
            ctx.stdSigma (χ₁ j) u_F (restrictLabels (ctx.P.downSubtree ctx.origin u_F) ω.2) :=
        fun ω => div_nonneg (hQ_prob.1 _) (((ctx.stdExpSeq.isProb (χ₁ j)).marginal _).1 _)
      have hm := markov_subprob_div (ctx.stdExpSeq.isProb (χ₁ j)).1 hnn hC_Q
      have hexp : expect (ctx.stdExpLaw (χ₁ j))
          (fun ω => Q_star (restrictLabels (ctx.P.downSubtree ctx.origin u_F) ω.2) /
            ctx.stdSigma (χ₁ j) u_F (restrictLabels (ctx.P.downSubtree ctx.origin u_F) ω.2)) ≤ 1 :=
        expect_comparison_ratio_le_one (p := ctx.stdExpLaw (χ₁ j))
          (fun ω => restrictLabels (ctx.P.downSubtree ctx.origin u_F) ω.2)
          ⟨hQ_prob.1, le_of_eq hQ_prob.2⟩
      have hdiv : 1 / C_Q = η := by dsimp only [C_Q, η]; field_simp [ne_of_gt hε₁]
      exact le_trans hm (le_trans (div_le_div_of_nonneg_right hexp (le_of_lt hC_Q)) (le_of_eq hdiv))
    -- Retained event has mass ≥ ε₁ / 2 > 0, hence is nonempty!
    let E₃ : ((ctx.I → Fin (ctx.n (χ₁ j))) × AllLabels ctx.P (ctx.n (χ₁ j))) → Prop := fun ω =>
      E₁ j ω ∧
      η ≤ condProb (ctx.stdExpLaw (χ₁ j)) (E₁ j) W_rec (W_rec ω) ∧
      Q_star (restrictLabels (ctx.P.downSubtree ctx.origin u_F) ω.2) /
        ctx.stdSigma (χ₁ j) u_F (restrictLabels (ctx.P.downSubtree ctx.origin u_F) ω.2) ≤ C_Q
    have hE₃_pos : 0 < prob (ctx.stdExpLaw (χ₁ j)) E₃ := by
      have hcover : prob (ctx.stdExpLaw (χ₁ j)) (E₁ j) ≤
          prob (ctx.stdExpLaw (χ₁ j)) E₃ +
          prob (ctx.stdExpLaw (χ₁ j))
            (fun ω => E₁ j ω ∧ condProb (ctx.stdExpLaw (χ₁ j)) (E₁ j) W_rec (W_rec ω) < η) +
          prob (ctx.stdExpLaw (χ₁ j))
            (fun ω => C_Q ≤ Q_star (restrictLabels (ctx.P.downSubtree ctx.origin u_F) ω.2) /
              ctx.stdSigma (χ₁ j) u_F (restrictLabels (ctx.P.downSubtree ctx.origin u_F) ω.2)) := by
        have h1 : prob (ctx.stdExpLaw (χ₁ j)) (E₁ j) ≤
            prob (ctx.stdExpLaw (χ₁ j))
              (fun ω => E₃ ω ∨
                ((E₁ j ω ∧ condProb (ctx.stdExpLaw (χ₁ j)) (E₁ j) W_rec (W_rec ω) < η) ∨
                 (C_Q ≤ Q_star (restrictLabels (ctx.P.downSubtree ctx.origin u_F) ω.2) /
                   ctx.stdSigma (χ₁ j) u_F (restrictLabels (ctx.P.downSubtree ctx.origin u_F) ω.2)))) := by
          refine prob_mono (ctx.stdExpSeq.isProb (χ₁ j)).1 fun ω hE₁ω => ?_
          by_cases hcond : η ≤ condProb (ctx.stdExpLaw (χ₁ j)) (E₁ j) W_rec (W_rec ω)
          · by_cases hQ : Q_star (restrictLabels (ctx.P.downSubtree ctx.origin u_F) ω.2) /
                ctx.stdSigma (χ₁ j) u_F (restrictLabels (ctx.P.downSubtree ctx.origin u_F) ω.2) ≤ C_Q
            · exact Or.inl ⟨hE₁ω, hcond, hQ⟩
            · exact Or.inr (Or.inr (le_of_not_ge hQ))
          · exact Or.inr (Or.inl ⟨hE₁ω, lt_of_not_ge hcond⟩)
        have h2 := prob_or_le (p := ctx.stdExpLaw (χ₁ j)) (ctx.stdExpSeq.isProb (χ₁ j)).1 E₃
          (fun ω => (E₁ j ω ∧ condProb (ctx.stdExpLaw (χ₁ j)) (E₁ j) W_rec (W_rec ω) < η) ∨
            (C_Q ≤ Q_star (restrictLabels (ctx.P.downSubtree ctx.origin u_F) ω.2) /
              ctx.stdSigma (χ₁ j) u_F (restrictLabels (ctx.P.downSubtree ctx.origin u_F) ω.2)))
        have h3 := prob_or_le (p := ctx.stdExpLaw (χ₁ j)) (ctx.stdExpSeq.isProb (χ₁ j)).1
          (fun ω => E₁ j ω ∧ condProb (ctx.stdExpLaw (χ₁ j)) (E₁ j) W_rec (W_rec ω) < η)
          (fun ω => C_Q ≤ Q_star (restrictLabels (ctx.P.downSubtree ctx.origin u_F) ω.2) /
            ctx.stdSigma (χ₁ j) u_F (restrictLabels (ctx.P.downSubtree ctx.origin u_F) ω.2))
        have h23 : prob (ctx.stdExpLaw (χ₁ j)) E₃ +
            prob (ctx.stdExpLaw (χ₁ j))
              (fun ω => (E₁ j ω ∧ condProb (ctx.stdExpLaw (χ₁ j)) (E₁ j) W_rec (W_rec ω) < η) ∨
                (C_Q ≤ Q_star (restrictLabels (ctx.P.downSubtree ctx.origin u_F) ω.2) /
                  ctx.stdSigma (χ₁ j) u_F (restrictLabels (ctx.P.downSubtree ctx.origin u_F) ω.2))) ≤
            prob (ctx.stdExpLaw (χ₁ j)) E₃ +
            prob (ctx.stdExpLaw (χ₁ j))
              (fun ω => E₁ j ω ∧ condProb (ctx.stdExpLaw (χ₁ j)) (E₁ j) W_rec (W_rec ω) < η) +
            prob (ctx.stdExpLaw (χ₁ j))
              (fun ω => C_Q ≤ Q_star (restrictLabels (ctx.P.downSubtree ctx.origin u_F) ω.2) /
                ctx.stdSigma (χ₁ j) u_F (restrictLabels (ctx.P.downSubtree ctx.origin u_F) ω.2)) := by
          linarith
        exact le_trans h1 (le_trans h2 h23)
      have hmass := hE₁_mass j
      change ε₁ ≤ prob (ctx.stdExpLaw (χ₁ j)) (E₁ j) at hmass
      have hη_eq : η = ε₁ / 4 := rfl
      linarith
    have hex₃ : ∃ ω, E₃ ω := by
      by_contra hno
      push Not at hno
      have h0 : prob (ctx.stdExpLaw (χ₁ j)) E₃ = 0 := by
        unfold prob; exact Finset.sum_eq_zero fun ω _ => by simp [hno ω]
      linarith
    rcases hex₃ with ⟨ω₀, hE₁₀, hcond₀, hQ₀⟩
    obtain ⟨⟨hE₀, hpred₀, hpos₀⟩, hch₀⟩ := hE₁_sub j ω₀ hE₁₀
    have hrank₀ := hE_rank (ψ (j + j₁)) ω₀ hE₀
    set c := ω₀.1 (ctx.P.parent ctx.origin u_F)
    set Y := ω₀.1 u_F
    set wF := restrictLabels (ctx.P.downSubtree ctx.origin u_F) ω₀.2
    have hnu_c := (jointExpLaw_pos_vertex_props hvalid.1 hpos₀ (ctx.P.parent ctx.origin u_F)).2.2
    have hnu_Y := (jointExpLaw_pos_vertex_props hvalid.1 hpos₀ u_F).2.2
    have hY_side : (ctx.H (χ₁ j)).hostG.side Y = ctx.P.hostSide ctx.flip u_F :=
      (jointExpLaw_pos_vertex_props hvalid.1 hpos₀ u_F).2.1
    have hσ_pos : 0 < ctx.stdSigma (χ₁ j) u_F wF :=
      lt_of_lt_of_le hpos₀ (marginal_ge_law (ctx.stdExpSeq.isProb (χ₁ j)).1
        (fun ω => restrictLabels (ctx.P.downSubtree ctx.origin u_F) ω.2) ω₀)
    -- Apply Item 3 at `W_rec ω₀ = (c, wF)`.
    have hitem3 := marginal_le_inv_mul_prob_of_condProb_ge
      (ctx.stdExpSeq.isProb (χ₁ j)).1 (E₁ j) W_rec hη hcond₀
    have hpred_eq : ∀ ω, E₁ j ω ∧ W_rec ω = (c, wF) → ω.1 u_F = Y := by
      intro ω ⟨hE₁ω, hWω⟩
      have hpredω := (hE₁_sub j ω hE₁ω).1.2.1
      have hrec_eq : ctx.subtreeRecordOf u_F (χ₁ j) ω = ctx.subtreeRecordOf u_F (χ₁ j) ω₀ := by
        unfold InductionContext.subtreeRecordOf
        simp only [hu, ↓reduceIte]
        exact Prod.ext (congrArg some (Prod.mk.inj hWω).1) (Prod.mk.inj hWω).2
      rw [hpredω, hrec_eq, ← hpred₀]
    have hprob_le : prob (ctx.stdExpLaw (χ₁ j)) (fun ω => E₁ j ω ∧ W_rec ω = (c, wF)) ≤
        (ctx.H (χ₁ j)).nuClass (ctx.P.hostSide ctx.flip (ctx.P.parent ctx.origin u_F)) c *
        (ctx.H (χ₁ j)).transP c Y *
        subtreeL (ctx.H (χ₁ j)) ctx.P ctx.origin (stdLabelKernel (ctx.H (χ₁ j)) (ctx.S (χ₁ j)) ctx.P)
          u_F Y wF := by
      rw [← marginal_jointExpLaw_anchor_firstImg_subLabels (ctx.H (χ₁ j)) ctx.P ctx.origin ctx.flip
        hvalid hu c Y wF, marginal_eq_prob]
      exact prob_mono (ctx.stdExpSeq.isProb (χ₁ j)).1 fun ω h =>
        Prod.ext (Prod.mk.inj h.2).1 (Prod.ext (hpred_eq ω h) (Prod.mk.inj h.2).2)
    have hmarg_eq : marginal (ctx.stdExpLaw (χ₁ j)) W_rec (c, wF) =
        (ctx.H (χ₁ j)).nuClass (ctx.P.hostSide ctx.flip (ctx.P.parent ctx.origin u_F)) c *
        subtreeK (ctx.H (χ₁ j)) ctx.P ctx.origin (stdLabelKernel (ctx.H (χ₁ j)) (ctx.S (χ₁ j)) ctx.P)
          u_F c wF :=
      marginal_jointExpLaw_anchor_subLabels (ctx.H (χ₁ j)) ctx.P ctx.origin ctx.flip hvalid hu c wF
    have htrans_le : (ctx.H (χ₁ j)).transP c Y ≤
        ctx.cTrans * (ctx.H (χ₁ j)).p⁻¹ * (ctx.H (χ₁ j)).nuClass (ctx.P.hostSide ctx.flip u_F) Y := by
      have ht := ctx.transP_le_cTrans (χ₁ j) c Y
      unfold PrunedHost.nuClass
      simp only [hY_side, ↓reduceIte]
      exact ht
    have hfb := first_image_bound ctx inp hM1 hrank₀ u_F hnu_Y hCc_sub (fun ch => hch₀ ch.1 ch.2)
    have hK_bound :
        subtreeK (ctx.H (χ₁ j)) ctx.P ctx.origin (stdLabelKernel (ctx.H (χ₁ j)) (ctx.S (χ₁ j)) ctx.P)
          u_F c wF ≤
        η⁻¹ * ctx.cTrans * C_first *
          ((ctx.H (χ₁ j)).M ctx.lam)⁻¹ *
          (ctx.H (χ₁ j)).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin u_F)) *
          (inp.tau (χ₁ j) ω₀.1) ^ (-ctx.P.betaSet ctx.q
            (slopeH (ctx.H (χ₁ j)).p (inp.tau (χ₁ j) ω₀.1)) ctx.lam
            (ctx.P.downSubtree ctx.origin u_F)) *
          Q_star wF := by
      have h1 : (ctx.H (χ₁ j)).nuClass (ctx.P.hostSide ctx.flip (ctx.P.parent ctx.origin u_F)) c *
          subtreeK (ctx.H (χ₁ j)) ctx.P ctx.origin (stdLabelKernel (ctx.H (χ₁ j)) (ctx.S (χ₁ j)) ctx.P)
            u_F c wF ≤
          (ctx.H (χ₁ j)).nuClass (ctx.P.hostSide ctx.flip (ctx.P.parent ctx.origin u_F)) c *
          (η⁻¹ * ((ctx.H (χ₁ j)).transP c Y *
            subtreeL (ctx.H (χ₁ j)) ctx.P ctx.origin (stdLabelKernel (ctx.H (χ₁ j)) (ctx.S (χ₁ j)) ctx.P)
              u_F Y wF)) := by
        have hstep := le_trans hitem3 (mul_le_mul_of_nonneg_left hprob_le (inv_nonneg.mpr (le_of_lt hη)))
        change marginal (ctx.stdExpLaw (χ₁ j)) W_rec (c, wF) ≤ _ at hstep
        rw [hmarg_eq] at hstep
        linarith
      have h2 := le_of_mul_le_mul_left h1 hnu_c
      have hL_nn := subtreeL_nonneg (ctx.H (χ₁ j)) ctx.P ctx.origin hvalid.1 u_F Y wF
      have h3 : (ctx.H (χ₁ j)).transP c Y *
          subtreeL (ctx.H (χ₁ j)) ctx.P ctx.origin (stdLabelKernel (ctx.H (χ₁ j)) (ctx.S (χ₁ j)) ctx.P)
            u_F Y wF ≤
          ctx.cTrans * (ctx.H (χ₁ j)).p⁻¹ *
            ((ctx.H (χ₁ j)).nuClass (ctx.P.hostSide ctx.flip u_F) Y *
              subtreeL (ctx.H (χ₁ j)) ctx.P ctx.origin (stdLabelKernel (ctx.H (χ₁ j)) (ctx.S (χ₁ j)) ctx.P)
                u_F Y wF) := by
        have := mul_le_mul_of_nonneg_right htrans_le hL_nn
        linarith
      have h4 := mul_le_mul_of_nonneg_left hfb
        (mul_nonneg (le_of_lt ctx.cTrans_pos) (inv_nonneg.mpr (le_of_lt (ctx.H (χ₁ j)).p_pos)))
      have hp_comb : (ctx.H (χ₁ j)).p⁻¹ *
          (ctx.H (χ₁ j)).p ^ (1 - ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin u_F)) =
          (ctx.H (χ₁ j)).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin u_F)) := by
        rw [← Real.rpow_neg_one (ctx.H (χ₁ j)).p, ← Real.rpow_add (ctx.H (χ₁ j)).p_pos]
        congr 1; ring
      have h5 := le_trans h2 (mul_le_mul_of_nonneg_left (le_trans h3 h4) (inv_nonneg.mpr (le_of_lt hη)))
      have h5' : η⁻¹ * (ctx.cTrans * (ctx.H (χ₁ j)).p⁻¹ *
          (C_first * ((ctx.H (χ₁ j)).M ctx.lam)⁻¹ *
            (ctx.H (χ₁ j)).p ^ (1 - ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin u_F)) *
            (inp.tau (χ₁ j) ω₀.1) ^ (-ctx.P.betaSet ctx.q
              (slopeH (ctx.H (χ₁ j)).p (inp.tau (χ₁ j) ω₀.1)) ctx.lam
              (ctx.P.downSubtree ctx.origin u_F)) * Q_star wF)) =
          η⁻¹ * ctx.cTrans * C_first * ((ctx.H (χ₁ j)).M ctx.lam)⁻¹ *
          ((ctx.H (χ₁ j)).p⁻¹ *
            (ctx.H (χ₁ j)).p ^ (1 - ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin u_F))) *
          (inp.tau (χ₁ j) ω₀.1) ^ (-ctx.P.betaSet ctx.q
            (slopeH (ctx.H (χ₁ j)).p (inp.tau (χ₁ j) ω₀.1)) ctx.lam
            (ctx.P.downSubtree ctx.origin u_F)) * Q_star wF := by ring
      rw [h5', hp_comb] at h5
      exact h5
    -- Divide by `σ_F(wF) > 0` and apply `Q_star wF / σ_F(wF) ≤ C_Q`.
    have hR_le : ctx.stdLikRatio (χ₁ j) u_F ω₀ ≤
        C_tot * (((ctx.H (χ₁ j)).M ctx.lam)⁻¹ *
          (ctx.H (χ₁ j)).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin u_F)) *
          (inp.tau (χ₁ j) ω₀.1) ^ (-ctx.P.betaSet ctx.q
            (slopeH (ctx.H (χ₁ j)).p (inp.tau (χ₁ j) ω₀.1)) ctx.lam
            (ctx.P.downSubtree ctx.origin u_F))) := by
      change likelihoodRatio (jointExpLaw (ctx.H (χ₁ j)) ctx.P ctx.origin ctx.flip
          (stdLabelKernel (ctx.H (χ₁ j)) (ctx.S (χ₁ j)) ctx.P))
        (fun ω => ω.1 (ctx.P.parent ctx.origin u_F))
        (fun ω => restrictLabels (ctx.P.downSubtree ctx.origin u_F) ω.2) c wF ≤ _
      rw [likelihoodRatio_eq_subtreeK_div_sigma (ctx.H (χ₁ j)) ctx.P ctx.origin ctx.flip hvalid hu hnu_c wF]
      change subtreeK (ctx.H (χ₁ j)) ctx.P ctx.origin (stdLabelKernel (ctx.H (χ₁ j)) (ctx.S (χ₁ j)) ctx.P)
          u_F c wF / ctx.stdSigma (χ₁ j) u_F wF ≤ _
      have hdiv := div_le_div_of_nonneg_right hK_bound (le_of_lt hσ_pos)
      have hrhs_nn : 0 ≤ η⁻¹ * ctx.cTrans * C_first *
          (((ctx.H (χ₁ j)).M ctx.lam)⁻¹ *
            (ctx.H (χ₁ j)).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin u_F)) *
            (inp.tau (χ₁ j) ω₀.1) ^ (-ctx.P.betaSet ctx.q
              (slopeH (ctx.H (χ₁ j)).p (inp.tau (χ₁ j) ω₀.1)) ctx.lam
              (ctx.P.downSubtree ctx.origin u_F))) := by
        have htau_pos : 0 < inp.tau (χ₁ j) ω₀.1 := lt_of_lt_of_le zero_lt_one (inp.tau_bounds (χ₁ j) ω₀ hrank₀).1
        exact mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr (le_of_lt hη)) (le_of_lt ctx.cTrans_pos))
          (le_of_lt hC_first_pos))
          (mul_nonneg (mul_nonneg (inv_nonneg.mpr (le_trans zero_le_one hM1))
            (Real.rpow_nonneg (le_of_lt (ctx.H (χ₁ j)).p_pos) _))
            (Real.rpow_nonneg (le_of_lt htau_pos) _))
      have hmul := mul_le_mul_of_nonneg_left hQ₀ hrhs_nn
      calc
        subtreeK (ctx.H (χ₁ j)) ctx.P ctx.origin (stdLabelKernel (ctx.H (χ₁ j)) (ctx.S (χ₁ j)) ctx.P)
            u_F c wF / ctx.stdSigma (χ₁ j) u_F wF
            ≤ (η⁻¹ * ctx.cTrans * C_first *
                ((ctx.H (χ₁ j)).M ctx.lam)⁻¹ *
                (ctx.H (χ₁ j)).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin u_F)) *
                (inp.tau (χ₁ j) ω₀.1) ^ (-ctx.P.betaSet ctx.q
                  (slopeH (ctx.H (χ₁ j)).p (inp.tau (χ₁ j) ω₀.1)) ctx.lam
                  (ctx.P.downSubtree ctx.origin u_F)) *
                Q_star wF) / ctx.stdSigma (χ₁ j) u_F wF := hdiv
        _ = (η⁻¹ * ctx.cTrans * C_first *
              (((ctx.H (χ₁ j)).M ctx.lam)⁻¹ *
                (ctx.H (χ₁ j)).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin u_F)) *
                (inp.tau (χ₁ j) ω₀.1) ^ (-ctx.P.betaSet ctx.q
                  (slopeH (ctx.H (χ₁ j)).p (inp.tau (χ₁ j) ω₀.1)) ctx.lam
                  (ctx.P.downSubtree ctx.origin u_F)))) *
            (Q_star wF / ctx.stdSigma (χ₁ j) u_F wF) := by ring
        _ ≤ (η⁻¹ * ctx.cTrans * C_first *
              (((ctx.H (χ₁ j)).M ctx.lam)⁻¹ *
                (ctx.H (χ₁ j)).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin u_F)) *
                (inp.tau (χ₁ j) ω₀.1) ^ (-ctx.P.betaSet ctx.q
                  (slopeH (ctx.H (χ₁ j)).p (inp.tau (χ₁ j) ω₀.1)) ctx.lam
                  (ctx.P.downSubtree ctx.origin u_F)))) * C_Q := hmul
        _ = C_tot * (((ctx.H (χ₁ j)).M ctx.lam)⁻¹ *
              (ctx.H (χ₁ j)).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin u_F)) *
              (inp.tau (χ₁ j) ω₀.1) ^ (-ctx.P.betaSet ctx.q
                (slopeH (ctx.H (χ₁ j)).p (inp.tau (χ₁ j) ω₀.1)) ctx.lam
                (ctx.P.downSubtree ctx.origin u_F))) := by dsimp only [C_tot]; ring
    -- Contradict `hE_bad` at index `ψ (j + j₁) ≥ j ≥ N > C_tot`.
    have hbad := hE_bad hu (ψ (j + j₁)) ω₀ hE₀
    have hfac_pos : 0 < ((ctx.H (χ₁ j)).M ctx.lam)⁻¹ *
        (ctx.H (χ₁ j)).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin u_F)) *
        (inp.tau (χ₁ j) ω₀.1) ^ (-ctx.P.betaSet ctx.q
          (slopeH (ctx.H (χ₁ j)).p (inp.tau (χ₁ j) ω₀.1)) ctx.lam
          (ctx.P.downSubtree ctx.origin u_F)) := by
      have htau_pos : 0 < inp.tau (χ₁ j) ω₀.1 := lt_of_lt_of_le zero_lt_one (inp.tau_bounds (χ₁ j) ω₀ hrank₀).1
      exact mul_pos (mul_pos (inv_pos.mpr (lt_of_lt_of_le zero_lt_one hM1))
        (Real.rpow_pos_of_pos (ctx.H (χ₁ j)).p_pos _)) (Real.rpow_pos_of_pos htau_pos _)
    have hN_le : (N : ℝ) ≤ (ψ (j + j₁) : ℝ) := by
      have h1 : N ≤ j := le_max_right j₀ N
      have h2 : j ≤ j + j₁ := Nat.le_add_right j j₁
      have h3 : j + j₁ ≤ ψ (j + j₁) := hψ.id_le (j + j₁)
      exact_mod_cast le_trans (le_trans h1 h2) h3
    have hC_lt : C_tot < (ψ (j + j₁) : ℝ) + 1 := by linarith
    have hmul_lt := mul_lt_mul_of_pos_right hC_lt hfac_pos
    change ((ψ (j + j₁) : ℝ) + 1) *
        (((ctx.H (χ₁ j)).M ctx.lam)⁻¹ *
          (ctx.H (χ₁ j)).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin u_F)) *
          (inp.tau (χ₁ j) ω₀.1) ^ (-ctx.P.betaSet ctx.q
            (slopeH (ctx.H (χ₁ j)).p (inp.tau (χ₁ j) ω₀.1)) ctx.lam
            (ctx.P.downSubtree ctx.origin u_F))) < ctx.stdLikRatio (χ₁ j) u_F ω₀ at hbad
    linarith

end Sec6_1_6_2

/-! ## Section 6: Section 6.3 — Component of the First Position, Single-Child Comparison, and Pendant Bound -/

section Sec6_3

/-- Marginal of `transP u * compFullLaw x v` onto the root image `X_v` equals `transP u v_img`. -/
lemma marginal_transP_compFullLaw_root {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
    (H : PrunedHost n) (P : ConnectedPiece I) (x : I) (flip : Bool)
    {K : LabelKernels P n} (hK : IsValidKernels H P flip K)
    (v : P.nbrs x) {u : Fin n} (hs : H.hostG.side u = P.hostSide flip x) (v_img : Fin n) :
    marginal (fun ω_v : (P.downSubtree x v.1 → Fin n) × SubLabels P n (P.downSubtree x v.1) =>
      H.transP u (ω_v.1 ⟨v.1, P.self_mem_downSubtree x v.1⟩) *
      compFullLaw H P x v.1 K (ω_v.1 ⟨v.1, P.self_mem_downSubtree x v.1⟩) ω_v)
      (fun ω_v => ω_v.1 ⟨v.1, P.self_mem_downSubtree x v.1⟩) v_img =
      H.transP u v_img := by
  classical
  unfold marginal
  have hterm : ∀ ω_v : (P.downSubtree x v.1 → Fin n) × SubLabels P n (P.downSubtree x v.1),
      (if ω_v.1 ⟨v.1, P.self_mem_downSubtree x v.1⟩ = v_img then
        H.transP u (ω_v.1 ⟨v.1, P.self_mem_downSubtree x v.1⟩) *
        compFullLaw H P x v.1 K (ω_v.1 ⟨v.1, P.self_mem_downSubtree x v.1⟩) ω_v
       else 0) =
      H.transP u v_img * compFullLaw H P x v.1 K v_img ω_v := by
    intro ω_v
    by_cases hv : ω_v.1 ⟨v.1, P.self_mem_downSubtree x v.1⟩ = v_img
    · simp [hv]
    · have h0 : compFullLaw H P x v.1 K v_img ω_v = 0 := by unfold compFullLaw; simp [hv]
      simp [hv, h0]
  simp_rw [hterm, ← Finset.mul_sum]
  by_cases ht : 0 < H.transP u v_img
  · have hadjH := H.adj_of_transP_pos ht
    have hvd : 0 < H.degH v_img := H.degH_pos_of_adj (H.subH.symm.symm _ _ hadjH)
    have hvs : H.hostG.side v_img = P.hostSide flip v.1 := by
      have hneH := H.hostG.proper (H.subH_le hadjH)
      have hneP := P.hostSide_adj flip ((P.mem_nbrs_iff x v.1).mp v.2)
      rw [hs] at hneH
      cases h1 : P.hostSide flip v.1 <;> cases h2 : H.hostG.side v_img <;> simp_all
    rw [(compFullLaw_isProb H P x flip hK v.1 v_img hvd hvs).2, mul_one]
  · have ht0 : H.transP u v_img = 0 := le_antisymm (not_lt.mp ht) (H.transP_nonneg u v_img)
    rw [ht0, zero_mul]

/-- Marginal of `transP u * compFullLaw x y` onto `(X_y, W_J)` for a child `y ∈ children origin x`
equals `transP u Y * subtreeL y Y wJ`. -/
lemma marginal_compFullLaw_child_firstImg_labels {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
    (H : PrunedHost n) (P : ConnectedPiece I) {origin x y : I}
    (hy : y ∈ P.children origin x) (K : LabelKernels P n) (u Y : Fin n)
    (wJ : SubLabels P n (P.downSubtree origin y)) :
    marginal (fun ω_y : (P.downSubtree x y → Fin n) × SubLabels P n (P.downSubtree x y) =>
      H.transP u (ω_y.1 ⟨y, P.self_mem_downSubtree x y⟩) *
      compFullLaw H P x y K (ω_y.1 ⟨y, P.self_mem_downSubtree x y⟩) ω_y)
      (fun ω_y => (ω_y.1 ⟨y, P.self_mem_downSubtree x y⟩,
        (fun z : P.downSubtree origin y =>
          ω_y.2 ⟨z.1, (P.downSubtree_reroot_child hy).symm ▸ z.2⟩)))
      (Y, wJ) =
      H.transP u Y * subtreeL H P origin K y Y wJ := by
  classical
  have hsub_eq := P.downSubtree_reroot_child hy
  let eX : (P.downSubtree x y → Fin n) ≃ (P.downSubtree origin y → Fin n) :=
    Equiv.piCongrLeft' (fun _ => Fin n) (Equiv.subtypeEquivRight (fun z => by rw [hsub_eq]))
  unfold marginal subtreeL
  rw [Fintype.sum_prod_type]
  have hinner : ∀ x_sub : P.downSubtree x y → Fin n,
      (∑ f_sub : SubLabels P n (P.downSubtree x y),
        if (x_sub ⟨y, P.self_mem_downSubtree x y⟩,
            fun z : P.downSubtree origin y => f_sub ⟨z.1, hsub_eq.symm ▸ z.2⟩) = (Y, wJ) then
          H.transP u (x_sub ⟨y, P.self_mem_downSubtree x y⟩) *
          compFullLaw H P x y K (x_sub ⟨y, P.self_mem_downSubtree x y⟩) (x_sub, f_sub)
        else 0) =
      if x_sub ⟨y, P.self_mem_downSubtree x y⟩ = Y then
        H.transP u Y *
        compFullLaw H P x y K Y (x_sub, fun z : P.downSubtree x y => wJ ⟨z.1, hsub_eq ▸ z.2⟩)
      else 0 := by
    intro x_sub
    by_cases hY : x_sub ⟨y, P.self_mem_downSubtree x y⟩ = Y
    · simp only [hY, ↓reduceIte, Prod.mk.injEq, true_and]
      trans (∑ f_sub : SubLabels P n (P.downSubtree x y),
        if f_sub = (fun z : P.downSubtree x y => wJ ⟨z.1, hsub_eq ▸ z.2⟩) then
          H.transP u Y * compFullLaw H P x y K Y (x_sub, f_sub)
        else 0)
      · refine Finset.sum_congr rfl fun f_sub _ => ?_
        have hiff : (fun z : P.downSubtree origin y => f_sub ⟨z.1, hsub_eq.symm ▸ z.2⟩) = wJ ↔
            f_sub = (fun z : P.downSubtree x y => wJ ⟨z.1, hsub_eq ▸ z.2⟩) := by
          constructor
          · intro h; funext ⟨z, hz⟩; exact congrFun h ⟨z, hsub_eq ▸ hz⟩
          · intro h; funext ⟨z, hz⟩; rw [h]
        by_cases hf : f_sub = (fun z : P.downSubtree x y => wJ ⟨z.1, hsub_eq ▸ z.2⟩)
        · simp [hf]
        · simp [hf, mt hiff.mp hf]
      · rw [Finset.sum_eq_single (fun z : P.downSubtree x y => wJ ⟨z.1, hsub_eq ▸ z.2⟩)
          (fun f _ hf => by simp [hf]) (fun h => (h (Finset.mem_univ _)).elim)]
        simp
    · simp only [hY, ↓reduceIte, Prod.mk.injEq, false_and]
      simp
  simp_rw [hinner]
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv eX _ _ fun x_sub => ?_
  have hroot : eX x_sub ⟨y, P.self_mem_downSubtree origin y⟩ =
      x_sub ⟨y, P.self_mem_downSubtree x y⟩ := rfl
  rw [hroot]
  by_cases hY : x_sub ⟨y, P.self_mem_downSubtree x y⟩ = Y
  · simp only [hY, ↓reduceIte]
    unfold compFullLaw
    simp only [hY, ↓reduceIte]
    refine congrArg₂ (· * ·) rfl (congrArg₂ (· * ·) ?_ ?_)
    · refine Fintype.prod_equiv
        (Equiv.subtypeEquivRight (fun z => by rw [hsub_eq])) _ _ fun z => ?_
      have hzer : z.1 ∈ (P.downSubtree origin y).erase y := by rw [← hsub_eq]; exact z.2
      have hpar_eq := P.parent_reroot_child hy hzer
      dsimp only [eX, Equiv.piCongrLeft', Equiv.subtypeEquivRight]
      congr 1; congr 1; exact Subtype.ext hpar_eq
    · refine Fintype.prod_equiv
        (Equiv.subtypeEquivRight (fun z => by rw [hsub_eq])) _ _ fun z => ?_
      rfl
  · simp [hY]

/-- Helper equivalence splitting the neighbour family at `x` into a chosen neighbour `v₀` and the
remaining neighbours `{ v : P.nbrs x // v ≠ v₀ }`. -/
noncomputable def splitNbrAtEquiv {I : Type} [Fintype I] [DecidableEq I]
    {P : ConnectedPiece I} {x : I} (v₀ : P.nbrs x) {α : P.nbrs x → Type} :
    (∀ v : P.nbrs x, α v) ≃ α v₀ × (∀ v : { v : P.nbrs x // v ≠ v₀ }, α v.1) where
  toFun f := (f v₀, fun v => f v.1)
  invFun p v := if hv : v = v₀ then cast (congrArg α hv.symm) p.1 else p.2 ⟨v, hv⟩
  left_inv f := by
    funext v
    by_cases hv : v = v₀
    · subst hv; simp
    · simp [hv]
  right_inv p := by
    rcases p with ⟨a, g⟩
    refine Prod.ext (by simp) ?_
    funext ⟨v, hv⟩
    simp [hv]

/-- Splitting `jointExpLaw` at a child edge `(x, y)` (`y ∈ P.children origin x`): for any
observable `obs_out` depending only on vertices OUTSIDE `P.downSubtree origin y`,
1. `(X_x, obs_out, X_y)` has the exact Markov step `transP X_x X_y` (for Lemma 5 / posterior), and
2. `(obs_out, X_y, W_J)` factors as `marginal(obs_out, X_y) * L_J(W_J | X_y)`. -/
theorem marginal_jointExpLaw_split_child {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
    {β : Type} (H : PrunedHost n) (P : ConnectedPiece I) (origin x : I) (flip : Bool)
    {K : LabelKernels P n} (hK : IsValidKernels H P flip K)
    {y : I} (hy : y ∈ P.children origin x)
    (obs_out : ((I → Fin n) × AllLabels P n) → β)
    (hobs_indep : ∀ ω₁ ω₂,
      (∀ z, z ∉ P.downSubtree origin y → ω₁.1 z = ω₂.1 z ∧ ω₁.2 z = ω₂.2 z) →
      obs_out ω₁ = obs_out ω₂) :
    (∀ u b Y,
      marginal (jointExpLaw H P origin flip K) (fun ω => (ω.1 x, obs_out ω, ω.1 y)) (u, b, Y) =
        marginal (jointExpLaw H P origin flip K) (fun ω => (ω.1 x, obs_out ω)) (u, b) *
          H.transP u Y) ∧
    (∀ b Y wJ,
      marginal (jointExpLaw H P origin flip K)
        (fun ω => (obs_out ω, ω.1 y, restrictLabels (P.downSubtree origin y) ω.2)) (b, Y, wJ) =
        marginal (jointExpLaw H P origin flip K) (fun ω => (obs_out ω, ω.1 y)) (b, Y) *
          subtreeL H P origin K y Y wJ) := by
  classical
  have hy_nb : y ∈ P.nbrs x := P.children_subset_nbrs origin x hy
  let y₀ : P.nbrs x := ⟨y, hy_nb⟩
  have hsub_eq := P.downSubtree_reroot_child hy
  let CompType : P.nbrs x → Type := fun v =>
    (P.downSubtree x v.1 → Fin n) × SubLabels P n (P.downSubtree x v.1)
  let OutType := (Fin n × (Fin (P.r x) → Fin n)) × (∀ v : { v : P.nbrs x // v ≠ y₀ }, CompType v.1)
  let eSplit : ((I → Fin n) × AllLabels P n) ≃ OutType × CompType y₀ :=
    (rerootPairEquiv P x n).trans
      ((Equiv.prodCongr (Equiv.refl _) (splitNbrAtEquiv y₀)).trans
        { toFun := fun p => ((p.1, p.2.2), p.2.1)
          invFun := fun q => (q.1.1, (q.2, q.1.2))
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl })
  -- Weight outside `downSubtree origin y`.
  let wOut : OutType → ℝ := fun o =>
    H.nuClass (P.hostSide flip x) o.1.1 * K x o.1.1 o.1.2 *
      ∏ v : { v : P.nbrs x // v ≠ y₀ },
        H.transP o.1.1 ((o.2 v).1 ⟨v.1.1, P.self_mem_downSubtree x v.1.1⟩) *
        compFullLaw H P x v.1.1 K ((o.2 v).1 ⟨v.1.1, P.self_mem_downSubtree x v.1.1⟩) (o.2 v)
  let wIn : Fin n → CompType y₀ → ℝ := fun u ω_y =>
    H.transP u (ω_y.1 ⟨y, P.self_mem_downSubtree x y⟩) *
    compFullLaw H P x y K (ω_y.1 ⟨y, P.self_mem_downSubtree x y⟩) ω_y
  have hdecomp : ∀ (o : OutType) (ω_y : CompType y₀),
      jointExpLaw H P origin flip K (eSplit.symm (o, ω_y)) = wOut o * wIn o.1.1 ω_y := by
    intro o ω_y
    set ω := eSplit.symm (o, ω_y)
    have hfor : eSplit ω = (o, ω_y) := eSplit.apply_symm_apply (o, ω_y)
    have hx_eq : ω.1 x = o.1.1 := congrArg (fun q => q.1.1.1) hfor
    have hfx_eq : ω.2 x = o.1.2 := congrArg (fun q => q.1.1.2) hfor
    have hcomp_y : (fun z : P.downSubtree x y => ω.1 z.1, fun z : P.downSubtree x y => ω.2 z.1) = ω_y :=
      congrArg Prod.snd hfor
    have hcomp_other : ∀ v : { v : P.nbrs x // v ≠ y₀ },
        (fun z : P.downSubtree x v.1.1 => ω.1 z.1, fun z : P.downSubtree x v.1.1 => ω.2 z.1) = o.2 v :=
      fun v => congrFun (congrArg (fun q => q.1.2) hfor) v
    rw [jointExpLaw_reroot_decomp H P origin x flip K ω, hx_eq, hfx_eq]
    have hprod_split :
        (∏ v : P.nbrs x, H.transP o.1.1 (ω.1 v.1) *
          compFullLaw H P x v.1 K (ω.1 v.1) (fun z => ω.1 z.1, fun z => ω.2 z.1)) =
        (H.transP o.1.1 (ω.1 y) *
          compFullLaw H P x y K (ω.1 y) (fun z => ω.1 z.1, fun z => ω.2 z.1)) *
        ∏ v : { v : P.nbrs x // v ≠ y₀ },
          H.transP o.1.1 (ω.1 v.1.1) *
          compFullLaw H P x v.1.1 K (ω.1 v.1.1) (fun z => ω.1 z.1, fun z => ω.2 z.1) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ y₀)]
      congr 1
      let eEr : { v : P.nbrs x // v ≠ y₀ } ≃ { v : P.nbrs x // v ∈ (Finset.univ : Finset (P.nbrs x)).erase y₀ } :=
        Equiv.subtypeEquivRight (fun v => by simp)
      rw [← Finset.prod_coe_sort ((Finset.univ : Finset (P.nbrs x)).erase y₀)]
      exact (Fintype.prod_equiv eEr _ _ (fun _ => rfl)).symm
    rw [hprod_split]
    have hy_term : H.transP o.1.1 (ω.1 y) *
        compFullLaw H P x y K (ω.1 y) (fun z => ω.1 z.1, fun z => ω.2 z.1) = wIn o.1.1 ω_y := by
      have h1 : ω.1 y = ω_y.1 ⟨y, P.self_mem_downSubtree x y⟩ :=
        congrFun (congrArg Prod.fst hcomp_y) ⟨y, P.self_mem_downSubtree x y⟩
      rw [h1, hcomp_y]
    have hother_term :
        (∏ v : { v : P.nbrs x // v ≠ y₀ },
          H.transP o.1.1 (ω.1 v.1.1) *
          compFullLaw H P x v.1.1 K (ω.1 v.1.1) (fun z => ω.1 z.1, fun z => ω.2 z.1)) =
        ∏ v : { v : P.nbrs x // v ≠ y₀ },
          H.transP o.1.1 ((o.2 v).1 ⟨v.1.1, P.self_mem_downSubtree x v.1.1⟩) *
          compFullLaw H P x v.1.1 K ((o.2 v).1 ⟨v.1.1, P.self_mem_downSubtree x v.1.1⟩) (o.2 v) := by
      refine Finset.prod_congr rfl fun v _ => ?_
      have h1 : ω.1 v.1.1 = (o.2 v).1 ⟨v.1.1, P.self_mem_downSubtree x v.1.1⟩ :=
        congrFun (congrArg Prod.fst (hcomp_other v)) ⟨v.1.1, P.self_mem_downSubtree x v.1.1⟩
      rw [h1, hcomp_other v]
    rw [hy_term, hother_term]
    dsimp only [wOut]
    ring
  -- `obs_out (eSplit.symm (o, ω_y))` is independent of `ω_y`.
  have hobs_const : ∀ (o : OutType) (ω₁ ω₂ : CompType y₀),
      obs_out (eSplit.symm (o, ω₁)) = obs_out (eSplit.symm (o, ω₂)) := by
    intro o ω₁ ω₂
    refine hobs_indep _ _ fun z hz => ?_
    have hz_notx : z ∉ P.downSubtree x y := by rwa [hsub_eq]
    have h1 := eSplit.apply_symm_apply (o, ω₁)
    have h2 := eSplit.apply_symm_apply (o, ω₂)
    by_cases hzx : z = x
    · subst hzx
      exact ⟨(congrArg (fun q => q.1.1.1) h1).trans (congrArg (fun q => q.1.1.1) h2).symm,
        (congrArg (fun q => q.1.1.2) h1).trans (congrArg (fun q => q.1.1.2) h2).symm⟩
    · have hz_univ : z ∈ P.downSubtree x x := by rw [P.downSubtree_origin]; exact Finset.mem_univ z
      obtain ⟨v, hv, hzv⟩ := P.exists_child_of_mem_downSubtree_ne hz_univ hzx
      have hv_ne : (⟨v, hv⟩ : P.nbrs x) ≠ y₀ := fun heq => by
        have hv_eq : v = y := congrArg Subtype.val heq
        subst hv_eq; exact hz_notx hzv
      let v' : { v : P.nbrs x // v ≠ y₀ } := ⟨⟨v, hv⟩, hv_ne⟩
      have hv1 := congrFun (congrArg (fun q => q.1.2) h1) v'
      have hv2 := congrFun (congrArg (fun q => q.1.2) h2) v'
      exact ⟨(congrFun (congrArg Prod.fst hv1) ⟨z, hzv⟩).trans
               (congrFun (congrArg Prod.fst hv2) ⟨z, hzv⟩).symm,
             (congrFun (congrArg Prod.snd hv1) ⟨z, hzv⟩).trans
               (congrFun (congrArg Prod.snd hv2) ⟨z, hzv⟩).symm⟩
  -- Pick a canonical dummy `ω_y0 : CompType y₀` to define `obsOut o`.
  let ω_y0 : CompType y₀ := (fun _ => ⟨0, H.n_pos⟩, fun _ _ => ⟨0, H.n_pos⟩)
  let obsOut : OutType → β := fun o => obs_out (eSplit.symm (o, ω_y0))
  have hobs_eval : ∀ (o : OutType) (ω_y : CompType y₀),
      obs_out (eSplit.symm (o, ω_y)) = obsOut o := fun o ω_y => hobs_const o ω_y ω_y0
  have hXx_eval : ∀ (o : OutType) (ω_y : CompType y₀),
      (eSplit.symm (o, ω_y)).1 x = o.1.1 :=
    fun o ω_y => congrArg (fun q => q.1.1.1) (eSplit.apply_symm_apply (o, ω_y))
  have hXy_eval : ∀ (o : OutType) (ω_y : CompType y₀),
      (eSplit.symm (o, ω_y)).1 y = ω_y.1 ⟨y, P.self_mem_downSubtree x y⟩ :=
    fun o ω_y => congrFun (congrArg (fun q => q.2.1) (eSplit.apply_symm_apply (o, ω_y)))
      ⟨y, P.self_mem_downSubtree x y⟩
  have hWJ_eval : ∀ (o : OutType) (ω_y : CompType y₀),
      restrictLabels (P.downSubtree origin y) (eSplit.symm (o, ω_y)).2 =
        fun z : P.downSubtree origin y => ω_y.2 ⟨z.1, hsub_eq.symm ▸ z.2⟩ := by
    intro o ω_y
    funext z
    exact congrFun (congrArg (fun q => q.2.2) (eSplit.apply_symm_apply (o, ω_y)))
      ⟨z.1, hsub_eq.symm ▸ z.2⟩
  -- Helper: whenever `wOut o ≠ 0`, `0 < degH o.1.1` and `side o.1.1 = hostSide x`.
  have hwOut_props : ∀ o : OutType, wOut o ≠ 0 →
      0 < H.degH o.1.1 ∧ H.hostG.side o.1.1 = P.hostSide flip x := by
    intro o hne
    have hnu_ne : H.nuClass (P.hostSide flip x) o.1.1 ≠ 0 := by
      intro h0; apply hne; dsimp only [wOut]; rw [h0, zero_mul, zero_mul]
    have hnu_pos : 0 < H.nuClass (P.hostSide flip x) o.1.1 :=
      lt_of_le_of_ne (H.nuClass_nonneg _ _) (Ne.symm hnu_ne)
    exact H.degH_pos_of_nuClass_pos hnu_pos
  -- Compute `marginal (X_x, obs_out) (u, b) = ∑_{o : o.1.1 = u ∧ obsOut o = b} wOut o`.
  have hmarg_u_b : ∀ u b,
      marginal (jointExpLaw H P origin flip K) (fun ω => (ω.1 x, obs_out ω)) (u, b) =
        ∑ o : OutType, if o.1.1 = u ∧ obsOut o = b then wOut o else 0 := by
    intro u b
    unfold marginal
    rw [Fintype.sum_equiv eSplit _ (fun q : OutType × CompType y₀ =>
        if (q.1.1.1, obsOut q.1) = (u, b) then wOut q.1 * wIn q.1.1.1 q.2 else 0) (fun ω => by
      have hback : eSplit.symm (eSplit ω) = ω := eSplit.symm_apply_apply ω
      have h1 := hdecomp (eSplit ω).1 (eSplit ω).2
      have h2 := hobs_eval (eSplit ω).1 (eSplit ω).2
      have h3 := hXx_eval (eSplit ω).1 (eSplit ω).2
      rw [hback] at h1 h2 h3
      dsimp only
      simp only [h1, h2, h3])]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun o _ => ?_
    by_cases ho : o.1.1 = u ∧ obsOut o = b
    · simp only [ho, and_self, ↓reduceIte, ← Finset.mul_sum]
      by_cases hw : wOut o = 0
      · rw [hw, zero_mul]
      · obtain ⟨hd, hs⟩ := hwOut_props o hw
        rw [ho.1] at hd hs
        dsimp only [wIn]
        rw [sum_transP_mul_compFullLaw H P x flip hK y₀ hd hs, mul_one]
    · simp [ho]
  -- Compute `marginal (X_x, obs_out, X_y) (u, b, Y)`.
  have hpart1 : ∀ u b Y,
      marginal (jointExpLaw H P origin flip K) (fun ω => (ω.1 x, obs_out ω, ω.1 y)) (u, b, Y) =
        marginal (jointExpLaw H P origin flip K) (fun ω => (ω.1 x, obs_out ω)) (u, b) *
          H.transP u Y := by
    intro u b Y
    rw [hmarg_u_b u b, Finset.sum_mul]
    unfold marginal
    rw [Fintype.sum_equiv eSplit _ (fun q : OutType × CompType y₀ =>
        if (q.1.1.1, obsOut q.1, q.2.1 ⟨y, P.self_mem_downSubtree x y⟩) = (u, b, Y) then
          wOut q.1 * wIn q.1.1.1 q.2 else 0) (fun ω => by
      have hback : eSplit.symm (eSplit ω) = ω := eSplit.symm_apply_apply ω
      have h1 := hdecomp (eSplit ω).1 (eSplit ω).2
      have h2 := hobs_eval (eSplit ω).1 (eSplit ω).2
      have h3 := hXx_eval (eSplit ω).1 (eSplit ω).2
      have h4 := hXy_eval (eSplit ω).1 (eSplit ω).2
      rw [hback] at h1 h2 h3 h4
      dsimp only
      simp only [h1, h2, h3, h4])]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun o _ => ?_
    by_cases ho : o.1.1 = u ∧ obsOut o = b
    · rcases ho with ⟨hou, hob⟩
      simp only [Prod.mk.injEq, hou, hob, true_and, ↓reduceIte]
      have hsum : (∑ ω_y : CompType y₀,
          if ω_y.1 ⟨y, P.self_mem_downSubtree x y⟩ = Y then wOut o * wIn u ω_y else 0) =
          wOut o * marginal (wIn u) (fun ω_y => ω_y.1 ⟨y, P.self_mem_downSubtree x y⟩) Y := by
        unfold marginal
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω_y _ => by split_ifs <;> ring
      rw [hsum]
      by_cases hw : wOut o = 0
      · rw [hw, zero_mul, zero_mul]
      · obtain ⟨_, hs⟩ := hwOut_props o hw
        rw [hou] at hs
        rw [marginal_transP_compFullLaw_root H P x flip hK y₀ hs Y]
    · have hfalse : ¬((o.1.1 = u ∧ obsOut o = b)) := ho
      simp only [hfalse, ↓reduceIte, zero_mul]
      refine Finset.sum_eq_zero fun ω_y _ => ?_
      have hne : ¬(o.1.1 = u ∧ obsOut o = b ∧ ω_y.1 ⟨y, P.self_mem_downSubtree x y⟩ = Y) :=
        fun ⟨h1, h2, _⟩ => ho ⟨h1, h2⟩
      simp [hne]
  -- Compute `marginal (obs_out, X_y, W_J) (b, Y, wJ)`.
  have hpart2 : ∀ b Y wJ,
      marginal (jointExpLaw H P origin flip K)
        (fun ω => (obs_out ω, ω.1 y, restrictLabels (P.downSubtree origin y) ω.2)) (b, Y, wJ) =
        marginal (jointExpLaw H P origin flip K) (fun ω => (obs_out ω, ω.1 y)) (b, Y) *
          subtreeL H P origin K y Y wJ := by
    intro b Y wJ
    have hmarg_bY : marginal (jointExpLaw H P origin flip K) (fun ω => (obs_out ω, ω.1 y)) (b, Y) =
        ∑ o : OutType, if obsOut o = b then wOut o * H.transP o.1.1 Y else 0 := by
      unfold marginal
      rw [Fintype.sum_equiv eSplit _ (fun q : OutType × CompType y₀ =>
          if (obsOut q.1, q.2.1 ⟨y, P.self_mem_downSubtree x y⟩) = (b, Y) then
            wOut q.1 * wIn q.1.1.1 q.2 else 0) (fun ω => by
        have hback : eSplit.symm (eSplit ω) = ω := eSplit.symm_apply_apply ω
        have h1 := hdecomp (eSplit ω).1 (eSplit ω).2
        have h2 := hobs_eval (eSplit ω).1 (eSplit ω).2
        have h4 := hXy_eval (eSplit ω).1 (eSplit ω).2
        rw [hback] at h1 h2 h4
        dsimp only
        simp only [h1, h2, h4])]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun o _ => ?_
      by_cases hob : obsOut o = b
      · simp only [Prod.mk.injEq, hob, true_and, ↓reduceIte]
        have hsum : (∑ ω_y : CompType y₀,
            if ω_y.1 ⟨y, P.self_mem_downSubtree x y⟩ = Y then wOut o * wIn o.1.1 ω_y else 0) =
            wOut o * marginal (wIn o.1.1) (fun ω_y => ω_y.1 ⟨y, P.self_mem_downSubtree x y⟩) Y := by
          unfold marginal; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ω_y _ => by split_ifs <;> ring
        rw [hsum]
        by_cases hw : wOut o = 0
        · rw [hw, zero_mul, zero_mul]
        · obtain ⟨_, hs⟩ := hwOut_props o hw
          rw [marginal_transP_compFullLaw_root H P x flip hK y₀ hs Y]
      · simp [hob]
    rw [hmarg_bY, Finset.sum_mul]
    unfold marginal
    rw [Fintype.sum_equiv eSplit _ (fun q : OutType × CompType y₀ =>
        if (obsOut q.1, q.2.1 ⟨y, P.self_mem_downSubtree x y⟩,
            (fun z : P.downSubtree origin y => q.2.2 ⟨z.1, hsub_eq.symm ▸ z.2⟩)) = (b, Y, wJ) then
          wOut q.1 * wIn q.1.1.1 q.2 else 0) (fun ω => by
      have hback : eSplit.symm (eSplit ω) = ω := eSplit.symm_apply_apply ω
      have h1 := hdecomp (eSplit ω).1 (eSplit ω).2
      have h2 := hobs_eval (eSplit ω).1 (eSplit ω).2
      have h4 := hXy_eval (eSplit ω).1 (eSplit ω).2
      have h5 := hWJ_eval (eSplit ω).1 (eSplit ω).2
      rw [hback] at h1 h2 h4 h5
      dsimp only
      simp only [h1, h2, h4, h5])]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun o _ => ?_
    by_cases hob : obsOut o = b
    · simp only [Prod.mk.injEq, hob, true_and, ↓reduceIte]
      have hsum : (∑ ω_y : CompType y₀,
          if ω_y.1 ⟨y, P.self_mem_downSubtree x y⟩ = Y ∧
             (fun z : P.downSubtree origin y => ω_y.2 ⟨z.1, hsub_eq.symm ▸ z.2⟩) = wJ then
            wOut o * wIn o.1.1 ω_y else 0) =
          wOut o * marginal (wIn o.1.1)
            (fun ω_y => (ω_y.1 ⟨y, P.self_mem_downSubtree x y⟩,
              fun z : P.downSubtree origin y => ω_y.2 ⟨z.1, hsub_eq.symm ▸ z.2⟩)) (Y, wJ) := by
        unfold marginal; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω_y _ => by
          by_cases h : ω_y.1 ⟨y, P.self_mem_downSubtree x y⟩ = Y ∧
              (fun z : P.downSubtree origin y => ω_y.2 ⟨z.1, hsub_eq.symm ▸ z.2⟩) = wJ
          · simp [h]
          · simp [h]
      rw [hsum, marginal_compFullLaw_child_firstImg_labels H P hy K o.1.1 Y wJ]
      dsimp only [wOut]
      ring
    · simp [hob]
  exact ⟨hpart1, hpart2⟩

/-- Record `W'` obtained by omitting labels on `J = P.downSubtree origin y` from the subtree
record `W = (anchor, W_F)`. -/
abbrev OmittedSubtreeRecord {I : Type} [Fintype I] [DecidableEq I]
    (P : ConnectedPiece I) (origin u_F y : I) (n : ℕ) :=
  Option (Fin n) × SubLabels P n (P.downSubtree origin u_F \ P.downSubtree origin y)

/-- Extract `W'` from a full outcome `(x, f)`. -/
noncomputable def omittedSubtreeRecordOf {I : Type} [Fintype I] [DecidableEq I]
    (P : ConnectedPiece I) (origin u_F y : I) {n : ℕ}
    (ω : (I → Fin n) × AllLabels P n) : OmittedSubtreeRecord P origin u_F y n :=
  (if u_F = origin then none else some (ω.1 (P.parent origin u_F)),
   restrictLabels (P.downSubtree origin u_F \ P.downSubtree origin y) ω.2)

lemma downSubtree_subset_of_mem {I : Type} [Fintype I] [DecidableEq I]
    (P : ConnectedPiece I) {origin u_F x : I} (hx : x ∈ P.downSubtree origin u_F) :
    P.downSubtree origin x ⊆ P.downSubtree origin u_F := by
  intro z hz
  rw [P.mem_downSubtree_iff] at hx hz ⊢
  unfold ConnectedPiece.IsDescendant at hx hz ⊢
  have htri := P.dist_triangle u_F x z
  have htri2 := P.dist_triangle origin u_F z
  omega

lemma parent_notMem_downSubtree_self {I : Type} [Fintype I] [DecidableEq I]
    (P : ConnectedPiece I) {origin u_F : I} (hu : u_F ≠ origin) :
    P.parent origin u_F ∉ P.downSubtree origin u_F := by
  intro hmem
  rw [P.mem_downSubtree_iff] at hmem
  unfold ConnectedPiece.IsDescendant at hmem
  have hpar := (P.isParent_parent origin hu).2
  omega

/-- Canonical bijection splitting `SubtreeRecord u_F` into `(OmittedSubtreeRecord u_F y, SubLabels J)`
whenever `J = P.downSubtree origin y ⊆ F = P.downSubtree origin u_F`. -/
noncomputable def splitSubtreeRecordEquiv (ctx : InductionContext) (u_F y : ctx.I) (j : ℕ)
    (hsub : ctx.P.downSubtree ctx.origin y ⊆ ctx.P.downSubtree ctx.origin u_F) :
    ctx.SubtreeRecord u_F j ≃
      OmittedSubtreeRecord ctx.P ctx.origin u_F y (ctx.n j) ×
      SubLabels ctx.P (ctx.n j) (ctx.P.downSubtree ctx.origin y) where
  toFun w := ((w.1, restrictSubLabels Finset.sdiff_subset w.2), restrictSubLabels hsub w.2)
  invFun p := (p.1.1, fun z =>
    if hz : z.1 ∈ ctx.P.downSubtree ctx.origin y then p.2 ⟨z.1, hz⟩
    else p.1.2 ⟨z.1, Finset.mem_sdiff.mpr ⟨z.2, hz⟩⟩)
  left_inv w := by
    refine Prod.ext rfl ?_
    funext ⟨z, hz⟩
    by_cases hzy : z ∈ ctx.P.downSubtree ctx.origin y
    · simp [hzy, restrictSubLabels]
    · simp [hzy, restrictSubLabels]
  right_inv p := by
    refine Prod.ext (Prod.ext rfl ?_) ?_
    · funext ⟨z, hz⟩
      have hnot : z ∉ ctx.P.downSubtree ctx.origin y := (Finset.mem_sdiff.mp hz).2
      simp [restrictSubLabels, hnot]
    · funext ⟨z, hz⟩
      simp [restrictSubLabels, hz]

/-- **Shared Core A (`single_child_comparison`, `powers.tex` §§6.3, 8.3):**
On any probability sequence `Ω` whose projection `π` has marginal `jointExpLaw K` (with `K`
agreeing with `stdLabelKernel` strictly below `y ∈ P.children origin x`), if `X_x` is diffuse
given `W`, `Y = X_y` is predicted deterministically from `W` on `E`, `K y` satisfies `eq:label`
with `(C_y, ρ_y, B_y)`, child IH holds strictly below `y`, and `S(Y) ≤ B_y(Y) * ∏ τ^{β(J_c)}`
everywhere on `E`, then `False`! -/
theorem single_child_comparison (ctx : InductionContext) (inp : InductionInputs ctx)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (K : ∀ j, LabelKernels ctx.P (ctx.n (φ j)))
    (hK_valid : ∀ j, IsValidKernels (ctx.H (φ j)) ctx.P ctx.flip (K j))
    (Ω : ProbSeq.{0})
    (π : ∀ j, Ω.Ω j → (ctx.I → Fin (ctx.n (φ j))) × AllLabels ctx.P (ctx.n (φ j)))
    (hπ_marg : ∀ j, marginal (Ω.law j) (π j) =
      jointExpLaw (ctx.H (φ j)) ctx.P ctx.origin ctx.flip (K j))
    (u_F x y : ctx.I)
    (hxF : x ∈ ctx.P.downSubtree ctx.origin u_F)
    (hy : y ∈ ctx.P.children ctx.origin x)
    (hK_desc : ∀ j, ∀ z ∈ (ctx.P.downSubtree ctx.origin y).erase y,
      K j z = stdLabelKernel (ctx.H (φ j)) (ctx.S (φ j)) ctx.P z)
    (Cy : ℝ) (hCy : 0 < Cy)
    (ρ_y : ∀ j, (Fin (ctx.P.r y) → Fin (ctx.n (φ j))) → ℝ)
    (hρ_prob : ∀ j, IsProb (ρ_y j))
    (By : ∀ j, Fin (ctx.n (φ j)) → ℝ)
    (hBy_pos : ∀ j v, 0 < By j v)
    (hKy_bound : ∀ j v, (ctx.H (φ j)).hostG.side v = ctx.P.hostSide ctx.flip y →
      ∀ f, K j y v f ≤ Cy * ((ctx.H (φ j)).p ^ ctx.P.r y)⁻¹ * ρ_y j f / By j v)
    (tau_val : ∀ j, Ω.Ω j → ℝ)
    (E : ∀ j, Ω.Ω j → Prop)
    (hE_pos : PositiveEvent Ω E)
    (hE_tau : ∀ j ω, E j ω → 1 ≤ tau_val j ω)
    (hE_dom : ∀ j ω, E j ω →
      (ctx.S (φ j)).SScore ((π j ω).1 y) ≤
        By j ((π j ω).1 y) *
          ∏ c : ctx.P.children ctx.origin y,
            (tau_val j ω) ^ ctx.P.betaSet ctx.q (slopeH (ctx.H (φ j)).p (tau_val j ω)) ctx.lam
              (ctx.P.downSubtree ctx.origin c.1))
    (hchild_loss : ∀ c ∈ ctx.P.children ctx.origin y,
      ArbitrarilySmallLoss Ω E
        (fun j ω => ctx.stdLikRatio (φ j) c (π j ω))
        (fun j ω => ((ctx.H (φ j)).M ctx.lam)⁻¹ *
          (ctx.H (φ j)).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin c)) *
          (tau_val j ω) ^ (-ctx.P.betaSet ctx.q (slopeH (ctx.H (φ j)).p (tau_val j ω)) ctx.lam
            (ctx.P.downSubtree ctx.origin c))))
    (hdiff_x : IsDiffuse Ω E (fun j ω => (π j ω).1 x)
      (fun j ω => ctx.subtreeRecordOf u_F (φ j) (π j ω)))
    (g_y : ∀ j, ctx.SubtreeRecord u_F (φ j) → Fin (ctx.n (φ j)))
    (hpred_y : ∀ j ω, E j ω → (π j ω).1 y = g_y j (ctx.subtreeRecordOf u_F (φ j) (π j ω))) :
    False := by
  classical
  have hyF : ctx.P.downSubtree ctx.origin y ⊆ ctx.P.downSubtree ctx.origin u_F :=
    Finset.Subset.trans (ctx.P.downSubtree_child_ssubset hy).subset
      (downSubtree_subset_of_mem ctx.P hxF)
  -- `W'` is independent of vertices in `downSubtree origin y`.
  have hW'_indep : ∀ j (ω₁ ω₂ : (ctx.I → Fin (ctx.n (φ j))) × AllLabels ctx.P (ctx.n (φ j))),
      (∀ z, z ∉ ctx.P.downSubtree ctx.origin y → ω₁.1 z = ω₂.1 z ∧ ω₁.2 z = ω₂.2 z) →
      omittedSubtreeRecordOf ctx.P ctx.origin u_F y ω₁ =
        omittedSubtreeRecordOf ctx.P ctx.origin u_F y ω₂ := by
    intro j ω₁ ω₂ hagree
    refine Prod.ext ?_ ?_
    · by_cases hu : u_F = ctx.origin
      · simp [omittedSubtreeRecordOf, hu]
      · simp only [omittedSubtreeRecordOf, hu, ↓reduceIte]
        have hp_not : ctx.P.parent ctx.origin u_F ∉ ctx.P.downSubtree ctx.origin y :=
          fun hm => parent_notMem_downSubtree_self ctx.P hu (hyF hm)
        exact congrArg some (hagree _ hp_not).1
    · funext ⟨z, hz⟩
      exact (hagree z (Finset.mem_sdiff.mp hz).2).2
  -- Pushforward marginal helper along `π j`.
  have hmarg_comp : ∀ {γ : Type} (j : ℕ)
      (f : ((ctx.I → Fin (ctx.n (φ j))) × AllLabels ctx.P (ctx.n (φ j))) → γ) (v : γ),
      marginal (Ω.law j) (fun ω => f (π j ω)) v =
        marginal (jointExpLaw (ctx.H (φ j)) ctx.P ctx.origin ctx.flip (K j)) f v := by
    intro γ j f v
    rw [marginal_eq_prob, marginal_eq_prob, ← hπ_marg j]
    exact prob_comp_eq_prob_marginal (Ω.law j) (π j) (fun a => f a = v)
  -- Verify Lemma 5 Markov step hypothesis and `(W', Y)` diffuseness of `X_x`.
  have hmarkov : ∀ j u w' Y,
      marginal (Ω.law j)
        (fun ω => ((π j ω).1 x, omittedSubtreeRecordOf ctx.P ctx.origin u_F y (π j ω), (π j ω).1 y))
        (u, w', Y) =
      marginal (Ω.law j)
        (fun ω => ((π j ω).1 x, omittedSubtreeRecordOf ctx.P ctx.origin u_F y (π j ω)))
        (u, w') * (ctx.H (φ j)).transP u Y := by
    intro j u w' Y
    rw [hmarg_comp j (fun a => (a.1 x, omittedSubtreeRecordOf ctx.P ctx.origin u_F y a, a.1 y)),
      hmarg_comp j (fun a => (a.1 x, omittedSubtreeRecordOf ctx.P ctx.origin u_F y a))]
    exact (marginal_jointExpLaw_split_child (ctx.H (φ j)) ctx.P ctx.origin x ctx.flip
      (hK_valid j) hy (omittedSubtreeRecordOf ctx.P ctx.origin u_F y) (hW'_indep j)).1 u w' Y
  have hdiff_W'Y : IsDiffuse Ω E (fun j ω => (π j ω).1 x)
      (fun j ω => (omittedSubtreeRecordOf ctx.P ctx.origin u_F y (π j ω), (π j ω).1 y)) := by
    refine hdiff_x.of_factor fun j => ?_
    refine ⟨fun w => ((splitSubtreeRecordEquiv ctx u_F y (φ j) hyF w).1, g_y j w), fun ω hEω => ?_⟩
    refine Prod.ext ?_ (hpred_y j ω hEω)
    rfl
  have hpost : ArbitrarilySmallLoss Ω E
      (fun j ω => (ctx.n (φ j) : ℝ) *
        condProb (Ω.law j) (fun ω' => (π j ω').1 y = (π j ω).1 y)
          (fun ω' => omittedSubtreeRecordOf ctx.P ctx.origin u_F y (π j ω'))
          (omittedSubtreeRecordOf ctx.P ctx.origin u_F y (π j ω)))
      (fun j ω => (ctx.S (φ j)).SScore ((π j ω).1 y)) :=
    inp.lemma_posterior φ hφ Ω
      (fun j => OmittedSubtreeRecord ctx.P ctx.origin u_F y (ctx.n (φ j)))
      (fun j ω => (π j ω).1 x) (fun j ω => (π j ω).1 y)
      (fun j ω => omittedSubtreeRecordOf ctx.P ctx.origin u_F y (π j ω))
      E hmarkov hdiff_W'Y
  -- Impose posterior bound and all child IH bounds simultaneously on `E`.
  obtain ⟨C_post, j₁, hC_post_pos, hE₁_pos⟩ :=
    hE_pos.inter_holdsOutsideSmallLoss hpost
  let E₁ : ∀ j, (Ω.subseq (fun j => j + j₁)).Ω j → Prop := fun j ω =>
    E (j + j₁) ω ∧
    (ctx.n (φ (j + j₁)) : ℝ) *
      condProb (Ω.law (j + j₁)) (fun ω' => (π (j + j₁) ω').1 y = (π (j + j₁) ω).1 y)
        (fun ω' => omittedSubtreeRecordOf ctx.P ctx.origin u_F y (π (j + j₁) ω'))
        (omittedSubtreeRecordOf ctx.P ctx.origin u_F y (π (j + j₁) ω)) ≤
      C_post * (ctx.S (φ (j + j₁))).SScore ((π (j + j₁) ω).1 y)
  let P_ch : ctx.I → ℝ → ∀ j, (Ω.subseq (fun j => j + j₁)).Ω j → Prop := fun c C j ω =>
    ctx.stdLikRatio (φ (j + j₁)) c (π (j + j₁) ω) ≤
      C * (((ctx.H (φ (j + j₁))).M ctx.lam)⁻¹ *
        (ctx.H (φ (j + j₁))).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin c)) *
        (tau_val (j + j₁) ω) ^ (-ctx.P.betaSet ctx.q
          (slopeH (ctx.H (φ (j + j₁))).p (tau_val (j + j₁) ω)) ctx.lam
          (ctx.P.downSubtree ctx.origin c)))
  have hch_loss' : ∀ c ∈ ctx.P.children ctx.origin y,
      HoldsOutsideSmallLoss (Ω.subseq (fun j => j + j₁)) E₁ (P_ch c) := by
    intro c hc
    exact ((hchild_loss c hc).subseq (fun _ _ h => Nat.add_lt_add_right h j₁)).mono_event
      (fun j ω h => h.1)
  obtain ⟨Cc, j₂, hCc_pos, hE₂_pos⟩ :=
    PositiveEvent.inter_finset_holdsOutsideSmallLoss (ctx.P.children ctx.origin y) hE₁_pos hch_loss'
  let E₂ : ∀ j, ((Ω.subseq (fun j => j + j₁)).subseq (fun j => j + j₂)).Ω j → Prop :=
    fun j ω => (E₁ (j + j₂) ω ∧ ∀ c ∈ ctx.P.children ctx.origin y, P_ch c (Cc c) (j + j₂) ω) ∧
      0 < ((Ω.subseq (fun j => j + j₁)).subseq (fun j => j + j₂)).law j ω
  have hE₂_pos' : PositiveEvent ((Ω.subseq (fun j => j + j₁)).subseq (fun j => j + j₂)) E₂ :=
    hE₂_pos.inter_law_pos
  -- Bound `Pr(E₂ j) ≤ C_tot * M⁻¹` for all large `j`.
  obtain ⟨j₀, hj₀⟩ := eventually_p_lt_one_and_M_ge_one ctx
  let ψ : ℕ → ℕ := fun j => j + j₂ + j₁
  let χ : ℕ → ℕ := fun j => φ (ψ j)
  have hχ : StrictMono χ := hφ.comp (fun _ _ h => by dsimp only [ψ]; omega)
  have hM_tend : Tendsto (fun j => (ctx.H (χ j)).M ctx.lam) atTop atTop :=
    ctx.M_tendsto_atTop.comp hχ.tendsto_atTop
  set C_tot : ℝ := C_post * (Cy * ∏ c : ctx.P.children ctx.origin y, Cc c.1)
  have hC_tot_pos : 0 < C_tot :=
    mul_pos hC_post_pos (mul_pos hCy (Finset.prod_pos fun c _ => hCc_pos c.1 c.2))
  refine false_of_positiveEvent_le_const_inv_pow (C := C_tot) hE₂_pos' hM_tend le_rfl ⟨j₀, fun j hj => ?_⟩
  have hχ_ge : j₀ ≤ χ j := le_trans hj (hχ.id_le j)
  have hp1 : (ctx.H (χ j)).p < 1 := (hj₀ (χ j) hχ_ge).1
  have hM1 : 1 ≤ (ctx.H (χ j)).M ctx.lam := (hj₀ (χ j) hχ_ge).2
  change prob (Ω.law (ψ j)) (E₂ j) ≤ C_tot * ((ctx.H (χ j)).M ctx.lam)⁻¹ ^ 1
  rw [pow_one]
  let obsRec : Ω.Ω (ψ j) →
      OmittedSubtreeRecord ctx.P ctx.origin u_F y (ctx.n (χ j)) ×
      SubLabels ctx.P (ctx.n (χ j)) (ctx.P.downSubtree ctx.origin y) :=
    fun ω => (omittedSubtreeRecordOf ctx.P ctx.origin u_F y (π (ψ j) ω),
      restrictLabels (ctx.P.downSubtree ctx.origin y) (π (ψ j) ω).2)
  rw [← sum_prob_and_eq (Ω.law (ψ j)) (E₂ j) obsRec, Fintype.sum_prod_type]
  have hterm : ∀ (w' : OmittedSubtreeRecord ctx.P ctx.origin u_F y (ctx.n (χ j)))
      (wJ : SubLabels ctx.P (ctx.n (χ j)) (ctx.P.downSubtree ctx.origin y)),
      prob (Ω.law (ψ j)) (fun ω => E₂ j ω ∧ obsRec ω = (w', wJ)) ≤
      C_tot * ((ctx.H (χ j)).M ctx.lam)⁻¹ *
        (marginal (Ω.law (ψ j)) (fun ω => omittedSubtreeRecordOf ctx.P ctx.origin u_F y (π (ψ j) ω)) w' *
          ctx.qStarLaw (χ j) y (ρ_y (ψ j)) wJ) := by
    intro w' wJ
    by_cases hex : ∃ ω, E₂ j ω ∧ obsRec ω = (w', wJ)
    · rcases hex with ⟨ω₀, ⟨⟨⟨hE₀, hpost₀⟩, hch₀⟩, hlaw₀⟩, hobs₀⟩
      set Y₀ := (π (ψ j) ω₀).1 y
      have hpred_eq : ∀ ω, E₂ j ω ∧ obsRec ω = (w', wJ) → (π (ψ j) ω).1 y = Y₀ := by
        intro ω ⟨⟨⟨⟨hEω, _⟩, _⟩, _⟩, hobsω⟩
        have hrec_eq : ctx.subtreeRecordOf u_F (χ j) (π (ψ j) ω) =
            ctx.subtreeRecordOf u_F (χ j) (π (ψ j) ω₀) := by
          apply (splitSubtreeRecordEquiv ctx u_F y (χ j) hyF).injective
          exact hobsω.trans hobs₀.symm
        rw [hpred_y (ψ j) ω hEω, hrec_eq, ← hpred_y (ψ j) ω₀ hE₀]
      have hprob_le : prob (Ω.law (ψ j)) (fun ω => E₂ j ω ∧ obsRec ω = (w', wJ)) ≤
          marginal (Ω.law (ψ j))
            (fun ω => (omittedSubtreeRecordOf ctx.P ctx.origin u_F y (π (ψ j) ω),
              (π (ψ j) ω).1 y, restrictLabels (ctx.P.downSubtree ctx.origin y) (π (ψ j) ω).2))
            (w', Y₀, wJ) := by
        rw [marginal_eq_prob]
        exact prob_mono (Ω.isProb (ψ j)).1 fun ω h =>
          Prod.ext (Prod.mk.inj h.2).1 (Prod.ext (hpred_eq ω h) (Prod.mk.inj h.2).2)
      -- Factor via `marginal_jointExpLaw_split_child`.
      have hfac : marginal (Ω.law (ψ j))
          (fun ω => (omittedSubtreeRecordOf ctx.P ctx.origin u_F y (π (ψ j) ω),
            (π (ψ j) ω).1 y, restrictLabels (ctx.P.downSubtree ctx.origin y) (π (ψ j) ω).2))
          (w', Y₀, wJ) =
          marginal (Ω.law (ψ j))
            (fun ω => omittedSubtreeRecordOf ctx.P ctx.origin u_F y (π (ψ j) ω)) w' *
          condProb (Ω.law (ψ j)) (fun ω => (π (ψ j) ω).1 y = Y₀)
            (fun ω => omittedSubtreeRecordOf ctx.P ctx.origin u_F y (π (ψ j) ω)) w' *
          subtreeL (ctx.H (χ j)) ctx.P ctx.origin (K (ψ j)) y Y₀ wJ := by
        rw [hmarg_comp (ψ j) (fun a => (omittedSubtreeRecordOf ctx.P ctx.origin u_F y a,
          a.1 y, restrictLabels (ctx.P.downSubtree ctx.origin y) a.2)),
          (marginal_jointExpLaw_split_child (ctx.H (χ j)) ctx.P ctx.origin x ctx.flip
            (hK_valid (ψ j)) hy (omittedSubtreeRecordOf ctx.P ctx.origin u_F y) (hW'_indep (ψ j))).2,
          ← hmarg_comp (ψ j) (fun a => (omittedSubtreeRecordOf ctx.P ctx.origin u_F y a, a.1 y))]
        congr 1
        rw [marginal_mul_condProb (Ω.isProb (ψ j)).1]
        rw [marginal_eq_prob]
        exact prob_congr (fun _ => rfl) fun ω => by
          simp only [Prod.mk.injEq, and_comm]
      rw [hfac] at hprob_le
      -- Positivity of `jointExpLaw (K (ψ j)) (π (ψ j) ω₀)` from `0 < Ω.law (ψ j) ω₀`.
      have hjoint_pos : 0 < jointExpLaw (ctx.H (χ j)) ctx.P ctx.origin ctx.flip (K (ψ j)) (π (ψ j) ω₀) := by
        rw [← hπ_marg (ψ j)]
        exact lt_of_lt_of_le hlaw₀ (marginal_ge_law (Ω.isProb (ψ j)).1 (π (ψ j)) ω₀)
      have hY_side := (jointExpLaw_pos_vertex_props (hK_valid (ψ j)).1 hjoint_pos y).2.1
      have hY_nu := (jointExpLaw_pos_vertex_props (hK_valid (ψ j)).1 hjoint_pos y).2.2
      -- Apply `hpost₀` to bound `condProb ≤ C_post * SScore Y₀ * n⁻¹`.
      have hn_pos : (0 : ℝ) < (ctx.n (χ j) : ℝ) := Nat.cast_pos.mpr (ctx.H (χ j)).n_pos
      have hcond_le : condProb (Ω.law (ψ j)) (fun ω => (π (ψ j) ω).1 y = Y₀)
          (fun ω => omittedSubtreeRecordOf ctx.P ctx.origin u_F y (π (ψ j) ω)) w' ≤
          C_post * (ctx.S (χ j)).SScore Y₀ * ((ctx.n (χ j) : ℝ))⁻¹ := by
        have hw'_eq : omittedSubtreeRecordOf ctx.P ctx.origin u_F y (π (ψ j) ω₀) = w' :=
          (Prod.mk.inj hobs₀).1
        rw [← hw'_eq]
        have hmul := mul_le_mul_of_nonneg_right hpost₀ (inv_nonneg.mpr (le_of_lt hn_pos))
        have hcancel : (ctx.n (χ j) : ℝ) *
            condProb (Ω.law (ψ j)) (fun ω' => (π (ψ j) ω').1 y = Y₀)
              (fun ω' => omittedSubtreeRecordOf ctx.P ctx.origin u_F y (π (ψ j) ω'))
              (omittedSubtreeRecordOf ctx.P ctx.origin u_F y (π (ψ j) ω₀)) *
            ((ctx.n (χ j) : ℝ))⁻¹ =
            condProb (Ω.law (ψ j)) (fun ω' => (π (ψ j) ω').1 y = Y₀)
              (fun ω' => omittedSubtreeRecordOf ctx.P ctx.origin u_F y (π (ψ j) ω'))
              (omittedSubtreeRecordOf ctx.P ctx.origin u_F y (π (ψ j) ω₀)) := by
          field_simp [ne_of_gt hn_pos]
        change (ctx.n (χ j) : ℝ) * _ * ((ctx.n (χ j) : ℝ))⁻¹ ≤ _ at hmul
        rwa [hcancel] at hmul
      -- Apply `first_image_bound_pointwise` at `ω₀`.
      have hwJ_eq : restrictLabels (ctx.P.downSubtree ctx.origin y) (π (ψ j) ω₀).2 = wJ :=
        (Prod.mk.inj hobs₀).2
      have hchild' : ∀ c : ctx.P.children ctx.origin y,
          likelihoodRatio (ctx.stdExpLaw (χ j))
            (fun ω => ω.1 (ctx.P.parent ctx.origin c.1))
            (fun ω => restrictLabels (ctx.P.downSubtree ctx.origin c.1) ω.2)
            Y₀ (restrictSubLabels (ctx.P.downSubtree_child_ssubset c.2).subset wJ) ≤
          Cc c.1 * (((ctx.H (χ j)).M ctx.lam)⁻¹ *
            (ctx.H (χ j)).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin c.1)) *
            (tau_val (ψ j) ω₀) ^ (-ctx.P.betaSet ctx.q
              (slopeH (ctx.H (χ j)).p (tau_val (ψ j) ω₀)) ctx.lam
              (ctx.P.downSubtree ctx.origin c.1))) := by
        intro c
        have hpar_eq : ctx.P.parent ctx.origin c.1 = y :=
          (ctx.P.eq_parent_of_isParent ((ctx.P.mem_children_iff ctx.origin y c.1).mp c.2)).symm
        have hsub_eq' : restrictSubLabels (ctx.P.downSubtree_child_ssubset c.2).subset wJ =
            restrictLabels (ctx.P.downSubtree ctx.origin c.1) (π (ψ j) ω₀).2 := by
          rw [← hwJ_eq]; rfl
        rw [hsub_eq']
        have hc0 := hch₀ c.1 c.2
        change ctx.stdLikRatio (χ j) c.1 (π (ψ j) ω₀) ≤ _ at hc0
        unfold InductionContext.stdLikRatio at hc0
        have hpar_arg : (π (ψ j) ω₀).1 (ctx.P.parent ctx.origin c.1) = Y₀ :=
          congrArg (π (ψ j) ω₀).1 hpar_eq
        rwa [hpar_arg] at hc0
      have hpt := first_image_bound_pointwise ctx hM1 y (hK_desc (ψ j))
        (le_of_lt hCy) (hBy_pos (ψ j) Y₀) (hρ_prob (ψ j)).1 hY_nu wJ
        (hKy_bound (ψ j) Y₀ hY_side _) (hE_tau (ψ j) ω₀ hE₀)
        (fun c => le_of_lt (hCc_pos c.1 c.2)) hchild'
      -- Combine `SScore Y₀ * (By Y₀ * ∏ τ^{β(J_c)})⁻¹ ≤ 1` and `p^{1 - w(J)} ≤ 1`.
      have htau_pos : 0 < tau_val (ψ j) ω₀ := lt_of_lt_of_le zero_lt_one (hE_tau (ψ j) ω₀ hE₀)
      have hD_pos : 0 < By (ψ j) Y₀ * ∏ c : ctx.P.children ctx.origin y,
          (tau_val (ψ j) ω₀) ^ ctx.P.betaSet ctx.q (slopeH (ctx.H (χ j)).p (tau_val (ψ j) ω₀)) ctx.lam
            (ctx.P.downSubtree ctx.origin c.1) :=
        mul_pos (hBy_pos (ψ j) Y₀)
          (Finset.prod_pos fun c _ => Real.rpow_pos_of_pos htau_pos _)
      have hS_ratio : (ctx.S (χ j)).SScore Y₀ *
          (By (ψ j) Y₀ * ∏ c : ctx.P.children ctx.origin y,
            (tau_val (ψ j) ω₀) ^ ctx.P.betaSet ctx.q (slopeH (ctx.H (χ j)).p (tau_val (ψ j) ω₀)) ctx.lam
              (ctx.P.downSubtree ctx.origin c.1))⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one hD_pos]
        exact hE_dom (ψ j) ω₀ hE₀
      have hbal : ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin y) ≤ 1 :=
        ctx.hbal _ (ctx.P.downSubtree_isConnectedSub_ind ctx.origin y)
      have hp_le1 : (ctx.H (χ j)).p ^ (1 - ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin y)) ≤ 1 :=
        Real.rpow_le_one (le_of_lt (ctx.H (χ j)).p_pos) (le_of_lt hp1) (by linarith)
      have hm_nn : 0 ≤ marginal (Ω.law (ψ j))
          (fun ω => omittedSubtreeRecordOf ctx.P ctx.origin u_F y (π (ψ j) ω)) w' :=
        marginal_nonneg (Ω.isProb (ψ j)).1 _ _
      have hL_nn : 0 ≤ subtreeL (ctx.H (χ j)) ctx.P ctx.origin (K (ψ j)) y Y₀ wJ :=
        subtreeL_nonneg _ _ _ (hK_valid (ψ j)).1 y Y₀ wJ
      have hq_nn : 0 ≤ ctx.qStarLaw (χ j) y (ρ_y (ψ j)) wJ :=
        (ctx.qStarLaw_isProb (χ j) y (hρ_prob (ψ j))).1 wJ
      have hS_nn : 0 ≤ (ctx.S (χ j)).SScore Y₀ := (ctx.S (χ j)).SScore_nonneg Y₀
      have hstep1 :
          marginal (Ω.law (ψ j)) (fun ω => omittedSubtreeRecordOf ctx.P ctx.origin u_F y (π (ψ j) ω)) w' *
          condProb (Ω.law (ψ j)) (fun ω => (π (ψ j) ω).1 y = Y₀)
            (fun ω => omittedSubtreeRecordOf ctx.P ctx.origin u_F y (π (ψ j) ω)) w' *
          subtreeL (ctx.H (χ j)) ctx.P ctx.origin (K (ψ j)) y Y₀ wJ ≤
          marginal (Ω.law (ψ j)) (fun ω => omittedSubtreeRecordOf ctx.P ctx.origin u_F y (π (ψ j) ω)) w' *
          (C_post * (ctx.S (χ j)).SScore Y₀) *
          (((ctx.n (χ j) : ℝ))⁻¹ * subtreeL (ctx.H (χ j)) ctx.P ctx.origin (K (ψ j)) y Y₀ wJ) := by
        have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcond_le hm_nn) hL_nn
        linarith
      have hstep2 := mul_le_mul_of_nonneg_left hpt
        (mul_nonneg hm_nn (mul_nonneg (le_of_lt hC_post_pos) hS_nn))
      have hstep3 :
          marginal (Ω.law (ψ j)) (fun ω => omittedSubtreeRecordOf ctx.P ctx.origin u_F y (π (ψ j) ω)) w' *
          (C_post * (ctx.S (χ j)).SScore Y₀) *
          ((Cy * ∏ c : ctx.P.children ctx.origin y, Cc c.1) *
            ((ctx.H (χ j)).M ctx.lam)⁻¹ *
            (ctx.H (χ j)).p ^ (1 - ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin y)) *
            (By (ψ j) Y₀ * ∏ c : ctx.P.children ctx.origin y,
              (tau_val (ψ j) ω₀) ^ ctx.P.betaSet ctx.q (slopeH (ctx.H (χ j)).p (tau_val (ψ j) ω₀)) ctx.lam
                (ctx.P.downSubtree ctx.origin c.1))⁻¹ *
            ctx.qStarLaw (χ j) y (ρ_y (ψ j)) wJ) ≤
          C_tot * ((ctx.H (χ j)).M ctx.lam)⁻¹ *
            (marginal (Ω.law (ψ j)) (fun ω => omittedSubtreeRecordOf ctx.P ctx.origin u_F y (π (ψ j) ω)) w' *
              ctx.qStarLaw (χ j) y (ρ_y (ψ j)) wJ) := by
        have hprod1 : (ctx.H (χ j)).p ^ (1 - ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin y)) *
            ((ctx.S (χ j)).SScore Y₀ *
              (By (ψ j) Y₀ * ∏ c : ctx.P.children ctx.origin y,
                (tau_val (ψ j) ω₀) ^ ctx.P.betaSet ctx.q (slopeH (ctx.H (χ j)).p (tau_val (ψ j) ω₀)) ctx.lam
                  (ctx.P.downSubtree ctx.origin c.1))⁻¹) ≤ 1 := by
          have := mul_le_mul hp_le1 hS_ratio (mul_nonneg hS_nn (inv_nonneg.mpr (le_of_lt hD_pos))) zero_le_one
          simpa using this
        have hbase_nn : 0 ≤ C_tot * ((ctx.H (χ j)).M ctx.lam)⁻¹ *
            (marginal (Ω.law (ψ j)) (fun ω => omittedSubtreeRecordOf ctx.P ctx.origin u_F y (π (ψ j) ω)) w' *
              ctx.qStarLaw (χ j) y (ρ_y (ψ j)) wJ) :=
          mul_nonneg (mul_nonneg (le_of_lt hC_tot_pos) (inv_nonneg.mpr (le_trans zero_le_one hM1)))
            (mul_nonneg hm_nn hq_nn)
        have hmul := mul_le_mul_of_nonneg_left hprod1 hbase_nn
        have heq_l :
            marginal (Ω.law (ψ j)) (fun ω => omittedSubtreeRecordOf ctx.P ctx.origin u_F y (π (ψ j) ω)) w' *
            (C_post * (ctx.S (χ j)).SScore Y₀) *
            ((Cy * ∏ c : ctx.P.children ctx.origin y, Cc c.1) *
              ((ctx.H (χ j)).M ctx.lam)⁻¹ *
              (ctx.H (χ j)).p ^ (1 - ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin y)) *
              (By (ψ j) Y₀ * ∏ c : ctx.P.children ctx.origin y,
                (tau_val (ψ j) ω₀) ^ ctx.P.betaSet ctx.q (slopeH (ctx.H (χ j)).p (tau_val (ψ j) ω₀)) ctx.lam
                  (ctx.P.downSubtree ctx.origin c.1))⁻¹ *
              ctx.qStarLaw (χ j) y (ρ_y (ψ j)) wJ) =
            (C_tot * ((ctx.H (χ j)).M ctx.lam)⁻¹ *
              (marginal (Ω.law (ψ j)) (fun ω => omittedSubtreeRecordOf ctx.P ctx.origin u_F y (π (ψ j) ω)) w' *
                ctx.qStarLaw (χ j) y (ρ_y (ψ j)) wJ)) *
            ((ctx.H (χ j)).p ^ (1 - ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin y)) *
              ((ctx.S (χ j)).SScore Y₀ *
                (By (ψ j) Y₀ * ∏ c : ctx.P.children ctx.origin y,
                  (tau_val (ψ j) ω₀) ^ ctx.P.betaSet ctx.q (slopeH (ctx.H (χ j)).p (tau_val (ψ j) ω₀)) ctx.lam
                    (ctx.P.downSubtree ctx.origin c.1))⁻¹)) := by
          dsimp only [C_tot]; ring
        rw [heq_l]
        linarith
      exact le_trans (le_trans hprob_le (le_trans hstep1 hstep2)) hstep3
    · have h0 : prob (Ω.law (ψ j)) (fun ω => E₂ j ω ∧ obsRec ω = (w', wJ)) = 0 := by
        unfold prob
        refine Finset.sum_eq_zero fun ω _ => ?_
        have hn : ¬(E₂ j ω ∧ obsRec ω = (w', wJ)) := fun h => hex ⟨ω, h⟩
        simp [hn]
      rw [h0]
      exact mul_nonneg (mul_nonneg (le_of_lt hC_tot_pos) (inv_nonneg.mpr (le_trans zero_le_one hM1)))
        (mul_nonneg (marginal_nonneg (Ω.isProb (ψ j)).1 _ _)
          ((ctx.qStarLaw_isProb (χ j) y (hρ_prob (ψ j))).1 wJ))
  calc
    ∑ w', ∑ wJ, prob (Ω.law (ψ j)) (fun ω => E₂ j ω ∧ obsRec ω = (w', wJ))
        ≤ ∑ w', ∑ wJ, C_tot * ((ctx.H (χ j)).M ctx.lam)⁻¹ *
            (marginal (Ω.law (ψ j)) (fun ω => omittedSubtreeRecordOf ctx.P ctx.origin u_F y (π (ψ j) ω)) w' *
              ctx.qStarLaw (χ j) y (ρ_y (ψ j)) wJ) :=
          Finset.sum_le_sum fun w' _ => Finset.sum_le_sum fun wJ _ => hterm w' wJ
    _ = C_tot * ((ctx.H (χ j)).M ctx.lam)⁻¹ *
          ((∑ w', marginal (Ω.law (ψ j)) (fun ω => omittedSubtreeRecordOf ctx.P ctx.origin u_F y (π (ψ j) ω)) w') *
           (∑ wJ, ctx.qStarLaw (χ j) y (ρ_y (ψ j)) wJ)) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ = C_tot * ((ctx.H (χ j)).M ctx.lam)⁻¹ := by
          rw [((Ω.isProb (ψ j)).marginal _).2, (ctx.qStarLaw_isProb (χ j) y (hρ_prob (ψ j))).2,
            mul_one, mul_one]

/-- Corollary of Shared Core A: for any standard-kernel predicted child `y ∈ P.children origin x`
(with `K` matching `stdLabelKernel` on `downSubtree origin y`), `y` MUST lie in `B` with `r_y ≤ 2`
(hence its parent `x` MUST lie in `A`) (`powers.tex`, §6.3). -/
theorem fork_child_must_be_B_le_2 (ctx : InductionContext) (inp : InductionInputs ctx)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (K : ∀ j, LabelKernels ctx.P (ctx.n (φ j)))
    (hK_valid : ∀ j, IsValidKernels (ctx.H (φ j)) ctx.P ctx.flip (K j))
    (Ω : ProbSeq.{0})
    (π : ∀ j, Ω.Ω j → (ctx.I → Fin (ctx.n (φ j))) × AllLabels ctx.P (ctx.n (φ j)))
    (hπ_marg : ∀ j, marginal (Ω.law j) (π j) =
      jointExpLaw (ctx.H (φ j)) ctx.P ctx.origin ctx.flip (K j))
    (u_F x y : ctx.I)
    (hxF : x ∈ ctx.P.downSubtree ctx.origin u_F)
    (hy : y ∈ ctx.P.children ctx.origin x)
    (hK_J : ∀ j, ∀ z ∈ ctx.P.downSubtree ctx.origin y,
      K j z = stdLabelKernel (ctx.H (φ j)) (ctx.S (φ j)) ctx.P z)
    (tau_val : ∀ j, Ω.Ω j → ℝ)
    (E : ∀ j, Ω.Ω j → Prop)
    (hE_pos : PositiveEvent Ω E)
    (hE_tau : ∀ j ω, E j ω → 1 ≤ tau_val j ω)
    (hE_A_low : ∀ j ω, E j ω → ctx.P.isA y = true → ctx.P.r y < ctx.q →
      (ctx.S (φ j)).DeltaScore ((π j ω).1 y) ≤ tau_val j ω)
    (hchild_loss : ∀ c ∈ ctx.P.children ctx.origin y,
      ArbitrarilySmallLoss Ω E
        (fun j ω => ctx.stdLikRatio (φ j) c (π j ω))
        (fun j ω => ((ctx.H (φ j)).M ctx.lam)⁻¹ *
          (ctx.H (φ j)).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin c)) *
          (tau_val j ω) ^ (-ctx.P.betaSet ctx.q (slopeH (ctx.H (φ j)).p (tau_val j ω)) ctx.lam
            (ctx.P.downSubtree ctx.origin c))))
    (hdiff_x : IsDiffuse Ω E (fun j ω => (π j ω).1 x)
      (fun j ω => ctx.subtreeRecordOf u_F (φ j) (π j ω)))
    (g_y : ∀ j, ctx.SubtreeRecord u_F (φ j) → Fin (ctx.n (φ j)))
    (hpred_y : ∀ j ω, E j ω → (π j ω).1 y = g_y j (ctx.subtreeRecordOf u_F (φ j) (π j ω))) :
    ctx.P.isA y = false ∧ ctx.P.r y ≤ 2 := by
  -- Pass to a tail `j ≥ j₀` where `(ctx.H (φ j)).p < 1` so `1 ≤ SScore`.
  obtain ⟨j₀, hj₀⟩ := eventually_p_lt_one_and_M_ge_one ctx
  by_contra hnot
  let φ' : ℕ → ℕ := fun j => φ (j + j₀)
  have hφ' : StrictMono φ' := hφ.comp (fun _ _ h => Nat.add_lt_add_right h j₀)
  let Ω' := Ω.subseq (fun j => j + j₀)
  refine single_child_comparison ctx inp φ' hφ' (fun j => K (j + j₀)) (fun j => hK_valid (j + j₀))
    Ω' (fun j => π (j + j₀)) (fun j => hπ_marg (j + j₀)) u_F x y hxF hy
    (fun j z hz => hK_J (j + j₀) z (Finset.mem_of_mem_erase hz))
    ctx.cLab ctx.cLab_pos
    (fun j => stdLabelComp (ctx.H (φ' j)) (ctx.S (φ' j)) ctx.P ctx.flip y)
    (fun j => stdLabelComp_isProb (ctx.H (φ' j)) (ctx.S (φ' j)) ctx.P ctx.flip ctx.r_le_q y)
    (fun j => stdLabelDenom (ctx.S (φ' j)) ctx.P y)
    (fun j v => stdLabelDenom_pos ctx (φ' j) y v)
    (fun j v hv f => by
      rw [hK_J (j + j₀) y (ctx.P.self_mem_downSubtree ctx.origin y)]
      exact ctx.stdLabelKernel_uniform_bound (φ' j) y hv f)
    (fun j => tau_val (j + j₀)) (fun j => E (j + j₀))
    (hE_pos.subseq (fun j => j + j₀))
    (fun j ω h => hE_tau (j + j₀) ω h)
    (fun j ω h => ?_)
    (fun c hc => (hchild_loss c hc).subseq (fun _ _ h => Nat.add_lt_add_right h j₀))
    (hdiff_x.subseq (fun _ _ h => Nat.add_lt_add_right h j₀))
    (fun j => g_y (j + j₀))
    (fun j ω h => hpred_y (j + j₀) ω h)
  -- Verify `SScore Y ≤ B_y(Y) * ∏ τ^{β(J_c)}` in all three ruled-out cases.
  have htau1 : 1 ≤ tau_val (j + j₀) ω := hE_tau (j + j₀) ω h
  have htau_pos : 0 < tau_val (j + j₀) ω := lt_of_lt_of_le zero_lt_one htau1
  have hp1 : (ctx.H (φ' j)).p < 1 := (hj₀ (φ' j) (le_trans (Nat.le_add_left j₀ j) (hφ.id_le _))).1
  have hprod_ge1 : 1 ≤ ∏ c : ctx.P.children ctx.origin y,
      (tau_val (j + j₀) ω) ^ ctx.P.betaSet ctx.q (slopeH (ctx.H (φ' j)).p (tau_val (j + j₀) ω)) ctx.lam
        (ctx.P.downSubtree ctx.origin c.1) :=
    one_le_finset_prod Finset.univ fun c _ =>
      Real.one_le_rpow htau1 (le_trans zero_le_one
        (ctx.P.one_le_betaSet_downSubtree ctx.three_le_q ctx.pendant_roots
          (fun _ => ctx.three_le_lam) ctx.origin c.1))
  cases hA : ctx.P.isA y
  · -- `y ∈ B`, so `¬(r_y ≤ 2)`, i.e. `r_y ≥ 3`.
    have hr3 : 3 ≤ ctx.P.r y := by
      by_contra hlt; exact hnot ⟨hA, by omega⟩
    have hge2 : 2 ≤ ctx.P.r y - 1 := by omega
    have hleq : ctx.P.r y - 1 ≤ Nat.floor ctx.lam := by
      have := ctx.r_le_q y; unfold InductionContext.q at this; omega
    have hS1 : 1 ≤ (ctx.S (φ' j)).SScore ((π (j + j₀) ω).1 y) :=
      (ctx.S (φ' j)).one_le_SScore (le_of_lt hp1) _
    have hS_le_D : (ctx.S (φ' j)).SScore ((π (j + j₀) ω).1 y) ≤
        (ctx.S (φ' j)).DScore (ctx.P.r y - 1) ((π (j + j₀) ω).1 y) := by
      have hexp1 : (1 : ℝ) ≤ ((ctx.P.r y - 1 : ℕ) : ℝ) - 1 := by
        have : (2 : ℝ) ≤ ((ctx.P.r y - 1 : ℕ) : ℝ) := by exact_mod_cast hge2
        linarith
      calc
        (ctx.S (φ' j)).SScore ((π (j + j₀) ω).1 y)
            = ((ctx.S (φ' j)).SScore ((π (j + j₀) ω).1 y)) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ ((ctx.S (φ' j)).SScore ((π (j + j₀) ω).1 y)) ^ (((ctx.P.r y - 1 : ℕ) : ℝ) - 1) :=
              Real.rpow_le_rpow_of_exponent_le hS1 hexp1
        _ ≤ (ctx.S (φ' j)).DScore (ctx.P.r y - 1) ((π (j + j₀) ω).1 y) :=
              (ctx.S (φ' j)).SScore_rpow_le_DScore hge2 hleq _
    have hB_eq : stdLabelDenom (ctx.S (φ' j)) ctx.P y ((π (j + j₀) ω).1 y) =
        (ctx.S (φ' j)).DScore (ctx.P.r y - 1) ((π (j + j₀) ω).1 y) := by
      unfold stdLabelDenom
      have hnot2 : ¬(ctx.P.r y ≤ 2) := by omega
      simp [hA, hnot2]
    rw [hB_eq]
    have hD_nn := le_of_lt ((ctx.S (φ' j)).DScore_pos (ctx.P.r y - 1) ((π (j + j₀) ω).1 y))
    exact le_trans hS_le_D (by nlinarith)
  · -- `y ∈ A`: split on `r_y = q` vs `r_y < q`.
    by_cases hq : ctx.P.r y = ctx.q
    · have hB_eq : stdLabelDenom (ctx.S (φ' j)) ctx.P y ((π (j + j₀) ω).1 y) =
          (ctx.S (φ' j)).DeltaScore ((π (j + j₀) ω).1 y) := by
        unfold stdLabelDenom
        change (if ctx.P.isA y then if ctx.P.r y = ctx.q then _ else 1 else _) = _
        simp [hA, hq]
      rw [hB_eq]
      have hS_le := (ctx.S (φ' j)).SScore_le_DeltaScore ((π (j + j₀) ω).1 y)
      have hD_nn := le_of_lt ((ctx.S (φ' j)).DeltaScore_pos ((π (j + j₀) ω).1 y))
      exact le_trans hS_le (by nlinarith)
    · have hlt : ctx.P.r y < ctx.q := lt_of_le_of_ne (ctx.r_le_q y) hq
      have hB_eq : stdLabelDenom (ctx.S (φ' j)) ctx.P y ((π (j + j₀) ω).1 y) = 1 := by
        unfold stdLabelDenom
        change (if ctx.P.isA y then if ctx.P.r y = ctx.q then _ else 1 else _) = _
        simp [hA, hq]
      rw [hB_eq, one_mul]
      have hS_le_tau : (ctx.S (φ' j)).SScore ((π (j + j₀) ω).1 y) ≤ tau_val (j + j₀) ω :=
        le_trans ((ctx.S (φ' j)).SScore_le_DeltaScore _) (hE_A_low (j + j₀) ω h hA hlt)
      have hby0 : ctx.P.bVert ctx.q y = 0 := by
        unfold ConnectedPiece.bVert bVertex; simp [hA, hq]
      have hsuper := betaVal_superadd ctx.q (slopeH (ctx.H (φ' j)).p (tau_val (j + j₀) ω)) ctx.lam
        (ctx.P.bVert ctx.q y) (ctx.P.bSet ctx.q (ctx.P.downSubtree ctx.origin y))
        (ctx.P.children ctx.origin y) (fun c => ctx.P.bSet ctx.q (ctx.P.downSubtree ctx.origin c))
        (fun _ => ctx.three_le_lam) (ctx.P.bSet_downSubtree_eq ctx.origin y ctx.q)
      rw [hby0, Nat.cast_zero, zero_add] at hsuper
      have hbeta1 : 1 ≤ ctx.P.betaSet ctx.q (slopeH (ctx.H (φ' j)).p (tau_val (j + j₀) ω)) ctx.lam
          (ctx.P.downSubtree ctx.origin y) :=
        ctx.P.one_le_betaSet_downSubtree ctx.three_le_q ctx.pendant_roots
          (fun _ => ctx.three_le_lam) ctx.origin y
      have hsum_ge1 : 1 ≤ ∑ c : ctx.P.children ctx.origin y,
          ctx.P.betaSet ctx.q (slopeH (ctx.H (φ' j)).p (tau_val (j + j₀) ω)) ctx.lam
            (ctx.P.downSubtree ctx.origin c.1) := by
        rw [Finset.sum_coe_sort (ctx.P.children ctx.origin y)
          (fun c => ctx.P.betaSet ctx.q (slopeH (ctx.H (φ' j)).p (tau_val (j + j₀) ω)) ctx.lam
            (ctx.P.downSubtree ctx.origin c))]
        exact le_trans hbeta1 hsuper
      calc
        (ctx.S (φ' j)).SScore ((π (j + j₀) ω).1 y)
            ≤ tau_val (j + j₀) ω := hS_le_tau
        _ = (tau_val (j + j₀) ω) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (tau_val (j + j₀) ω) ^ (∑ c : ctx.P.children ctx.origin y,
              ctx.P.betaSet ctx.q (slopeH (ctx.H (φ' j)).p (tau_val (j + j₀) ω)) ctx.lam
                (ctx.P.downSubtree ctx.origin c.1)) :=
              Real.rpow_le_rpow_of_exponent_le htau1 hsum_ge1
        _ = ∏ c : ctx.P.children ctx.origin y,
              (tau_val (j + j₀) ω) ^ ctx.P.betaSet ctx.q (slopeH (ctx.H (φ' j)).p (tau_val (j + j₀) ω)) ctx.lam
                (ctx.P.downSubtree ctx.origin c.1) :=
              (finset_prod_rpow_eq Finset.univ htau_pos _).symm

/-- Corollary of Shared Core A for §8.3: if `y ∈ P.children origin x` has `P.r y = 2` and uses
`condPairKernel` (while strict descendants of `y` use `stdLabelKernel`), then `X_y` CANNOT be
predicted from `W` when `X_x` is diffuse given `W` (`powers.tex`, §§6.3, 8.3). -/
theorem single_child_rules_out_cond_pair (ctx : InductionContext) (inp : InductionInputs ctx)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (Ω : ProbSeq.{0})
    (π : ∀ j, Ω.Ω j → (ctx.I → Fin (ctx.n (φ j))) × AllLabels ctx.P (ctx.n (φ j)))
    (u_F x y : ctx.I) (hy2 : ctx.P.r y = 2)
    (hxF : x ∈ ctx.P.downSubtree ctx.origin u_F)
    (hy : y ∈ ctx.P.children ctx.origin x)
    (hπ_marg : ∀ j, marginal (Ω.law j) (π j) =
      jointExpLaw (ctx.H (φ j)) ctx.P ctx.origin ctx.flip
        (modLabelKernels (ctx.H (φ j)) (ctx.S (φ j)) ctx.P y hy2))
    (tau_val : ∀ j, Ω.Ω j → ℝ)
    (E : ∀ j, Ω.Ω j → Prop)
    (hE_pos : PositiveEvent Ω E)
    (hE_tau : ∀ j ω, E j ω → 1 ≤ tau_val j ω)
    (hchild_loss : ∀ c ∈ ctx.P.children ctx.origin y,
      ArbitrarilySmallLoss Ω E
        (fun j ω => ctx.stdLikRatio (φ j) c (π j ω))
        (fun j ω => ((ctx.H (φ j)).M ctx.lam)⁻¹ *
          (ctx.H (φ j)).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin c)) *
          (tau_val j ω) ^ (-ctx.P.betaSet ctx.q (slopeH (ctx.H (φ j)).p (tau_val j ω)) ctx.lam
            (ctx.P.downSubtree ctx.origin c))))
    (hdiff_x : IsDiffuse Ω E (fun j ω => (π j ω).1 x)
      (fun j ω => ctx.subtreeRecordOf u_F (φ j) (π j ω)))
    (g_y : ∀ j, ctx.SubtreeRecord u_F (φ j) → Fin (ctx.n (φ j)))
    (hpred_y : ∀ j ω, E j ω → (π j ω).1 y = g_y j (ctx.subtreeRecordOf u_F (φ j) (π j ω))) :
    False := by
  refine single_child_comparison ctx inp φ hφ
    (fun j => modLabelKernels (ctx.H (φ j)) (ctx.S (φ j)) ctx.P y hy2)
    (fun j => modLabelKernels_isValid (ctx.H (φ j)) (ctx.S (φ j)) ctx.P ctx.flip ctx.r_le_q y hy2)
    Ω π hπ_marg u_F x y hxF hy
    (fun j z hz => by
      unfold modLabelKernels
      rw [Function.update_of_ne (Finset.mem_erase.mp hz).1])
    (max 1 ctx.c_unif_min⁻¹) (lt_of_lt_of_le zero_lt_one (le_max_left 1 _))
    (fun j => condPairComp (ctx.H (φ j)) (ctx.S (φ j)) ctx.P ctx.flip y hy2)
    (fun j => condPairComp_isProb (ctx.H (φ j)) (ctx.S (φ j)) ctx.P ctx.flip y hy2)
    (fun j => (ctx.S (φ j)).DScore 2)
    (fun j v => (ctx.S (φ j)).DScore_pos 2 v)
    (fun j v hv f => by
      unfold modLabelKernels
      simp only [Function.update_self]
      refine le_trans (condPairKernel_bound (ctx.H (φ j)) (ctx.S (φ j)) ctx.P ctx.flip y hy2 hv f) ?_
      have hC : max 1 (ctx.S (φ j)).c_unif⁻¹ ≤ max 1 ctx.c_unif_min⁻¹ :=
        max_le_max_left 1 (inv_anti₀ ctx.c_unif_min_pos (ctx.c_unif_le (φ j)))
      refine div_le_div_of_nonneg_right ?_ (le_of_lt ((ctx.S (φ j)).DScore_pos 2 v))
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC (inv_nonneg.mpr (pow_nonneg (le_of_lt (ctx.H (φ j)).p_pos) _)))
        ((condPairComp_isProb (ctx.H (φ j)) (ctx.S (φ j)) ctx.P ctx.flip y hy2).1 f))
    tau_val E hE_pos hE_tau
    (fun j ω h => ?_)
    hchild_loss hdiff_x g_y hpred_y
  have htau1 : 1 ≤ tau_val j ω := hE_tau j ω h
  have hprod_ge1 : 1 ≤ ∏ c : ctx.P.children ctx.origin y,
      (tau_val j ω) ^ ctx.P.betaSet ctx.q (slopeH (ctx.H (φ j)).p (tau_val j ω)) ctx.lam
        (ctx.P.downSubtree ctx.origin c.1) :=
    one_le_finset_prod Finset.univ fun c _ =>
      Real.one_le_rpow htau1 (le_trans zero_le_one
        (ctx.P.one_le_betaSet_downSubtree ctx.three_le_q ctx.pendant_roots
          (fun _ => ctx.three_le_lam) ctx.origin c.1))
  have hS_le : (ctx.S (φ j)).SScore ((π j ω).1 y) ≤ (ctx.S (φ j)).DScore 2 ((π j ω).1 y) := by
    have hD := (ctx.S (φ j)).SScore_rpow_le_DScore le_rfl (ctx.S (φ j)).q_ge_two ((π j ω).1 y)
    norm_num at hD
    exact hD
  have hD_nn := le_of_lt ((ctx.S (φ j)).DScore_pos 2 ((π j ω).1 y))
  nlinarith

/-- Marginal projection onto `(X_x, f_x, X_{v₀})` at a class-`A` vertex `x` with `r_x = q`
equals `pendantCondStarLaw` (`powers.tex`, §6.3). -/
lemma marginal_jointExpLaw_pendant_cond (ctx : InductionContext) (j : ℕ)
    {K : LabelKernels ctx.P (ctx.n j)}
    (hK : IsValidKernels (ctx.H j) ctx.P ctx.flip K)
    {x : ctx.I} (hxA : ctx.P.isA x = true) (hrq : ctx.P.r x = ctx.q)
    (hKx : K x = stdLabelKernel (ctx.H j) (ctx.S j) ctx.P x)
    {v₀ : ctx.I} (hv₀ : v₀ ∈ ctx.P.nbrs x) :
    marginal (jointExpLaw (ctx.H j) ctx.P ctx.origin ctx.flip K)
      (fun ω => (ω.1 x, ω.2 x ∘ finCongr hrq.symm, ω.1 v₀)) =
      ctx.pendantCondStarLaw j := by
  classical
  funext ⟨u, g, w⟩
  let β_v : ctx.P.nbrs x → Type := fun v => if v.1 = v₀ then Fin (ctx.n j) else Unit
  let obs_v : ∀ v : ctx.P.nbrs x,
      ((ctx.P.downSubtree x v.1 → Fin (ctx.n j)) ×
        SubLabels ctx.P (ctx.n j) (ctx.P.downSubtree x v.1)) → β_v v :=
    fun v ω_v =>
      if hv : v.1 = v₀ then cast (by simp [β_v, hv]) (ω_v.1 ⟨v.1, ctx.P.self_mem_downSubtree x v.1⟩)
      else cast (by simp [β_v, hv]) ()
  let bv : ∀ v : ctx.P.nbrs x, β_v v := fun v =>
    if hv : v.1 = v₀ then cast (by simp [β_v, hv]) w else cast (by simp [β_v, hv]) ()
  have heq : ∀ ω : (ctx.I → Fin (ctx.n j)) × AllLabels ctx.P (ctx.n j),
      (ω.1 x, ω.2 x ∘ finCongr hrq.symm, ω.1 v₀) = (u, g, w) ↔
      (ω.1 x, ω.2 x ∘ finCongr hrq.symm,
        fun v : ctx.P.nbrs x => obs_v v (fun z => ω.1 z.1, fun z => ω.2 z.1)) = (u, g, bv) := by
    intro ω
    constructor
    · intro h
      rcases Prod.mk.inj h with ⟨hu, h2⟩
      rcases Prod.mk.inj h2 with ⟨hg, hw⟩
      refine Prod.ext hu (Prod.ext hg ?_)
      funext v
      dsimp only [obs_v, bv]
      by_cases hv : v.1 = v₀
      · simp only [hv, ↓reduceDIte]; congr 1
      · simp only [hv, ↓reduceDIte]
    · intro h
      rcases Prod.mk.inj h with ⟨hu, h2⟩
      rcases Prod.mk.inj h2 with ⟨hg, hrest⟩
      refine Prod.ext hu (Prod.ext hg ?_)
      have hv := congrFun hrest ⟨v₀, hv₀⟩
      dsimp only [obs_v, bv] at hv
      simp only [↓reduceDIte] at hv
      exact (cast_inj _).mp hv
  have hmarg_eq : marginal (jointExpLaw (ctx.H j) ctx.P ctx.origin ctx.flip K)
      (fun ω => (ω.1 x, ω.2 x ∘ finCongr hrq.symm, ω.1 v₀)) (u, g, w) =
      marginal (jointExpLaw (ctx.H j) ctx.P ctx.origin ctx.flip K)
      (fun ω => (ω.1 x, ω.2 x ∘ finCongr hrq.symm,
        fun v : ctx.P.nbrs x => obs_v v (fun z => ω.1 z.1, fun z => ω.2 z.1))) (u, g, bv) := by
    unfold marginal
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h : (ω.1 x, ω.2 x ∘ finCongr hrq.symm, ω.1 v₀) = (u, g, w)
    · simp [h, (heq ω).mp h]
    · simp [h, mt (heq ω).mpr h]
  rw [hmarg_eq, marginal_jointExpLaw_reroot (ctx.H j) ctx.P ctx.origin x ctx.flip K
    (fun f => f ∘ finCongr hrq.symm) obs_v u g bv]
  have hsideA : ctx.P.hostSide ctx.flip x = ctx.hostA := by
    unfold ConnectedPiece.hostSide InductionContext.hostA; simp [hxA]
  rw [hsideA]
  have hKf : marginal (K x u) (fun f => f ∘ finCongr hrq.symm) g =
      (ctx.S j).conditionedListKernel ctx.q u g := by
    rw [hKx]
    unfold marginal stdLabelKernel
    rw [Finset.sum_eq_single (g ∘ finCongr hrq) (fun f _ hf => ?_)
      (fun h => (h (Finset.mem_univ _)).elim)]
    · have hcomp : (g ∘ finCongr hrq) ∘ finCongr hrq.symm = g := by funext i; simp
      have hrq' : ctx.P.r x = Nat.floor ctx.lam := hrq
      simp only [hcomp, hxA, hrq', ↓reduceIte, ↓reduceDIte]
      rfl
    · have hne : f ∘ finCongr hrq.symm ≠ g := fun h => hf (by funext i; have := congrFun h (finCongr hrq i); simpa using this)
      simp [hne]
  rw [hKf]
  unfold InductionContext.pendantCondStarLaw
  by_cases hnu : 0 < (ctx.H j).nuClass ctx.hostA u
  · obtain ⟨hd, hs⟩ := (ctx.H j).degH_pos_of_nuClass_pos hnu
    have hs' : (ctx.H j).hostG.side u = ctx.P.hostSide ctx.flip x := by rw [hs, hsideA]
    have hfactor : ∀ v : ctx.P.nbrs x,
        marginal (fun ω_v => (ctx.H j).transP u (ω_v.1 ⟨v.1, ctx.P.self_mem_downSubtree x v.1⟩) *
          compFullLaw (ctx.H j) ctx.P x v.1 K (ω_v.1 ⟨v.1, ctx.P.self_mem_downSubtree x v.1⟩) ω_v)
          (obs_v v) (bv v) =
        if v = ⟨v₀, hv₀⟩ then (ctx.H j).transP u w else 1 := by
      intro v
      by_cases hv : v = ⟨v₀, hv₀⟩
      · subst hv
        simp only [↓reduceIte]
        rw [← marginal_transP_compFullLaw_root (ctx.H j) ctx.P x ctx.flip hK ⟨v₀, hv₀⟩ hs' w]
        unfold marginal
        refine Finset.sum_congr rfl fun ω_v _ => ?_
        have hiff : obs_v ⟨v₀, hv₀⟩ ω_v = bv ⟨v₀, hv₀⟩ ↔
            ω_v.1 ⟨v₀, ctx.P.self_mem_downSubtree x v₀⟩ = w := by
          dsimp only [obs_v, bv]; simp only [↓reduceDIte]; exact cast_inj _
        by_cases he : obs_v ⟨v₀, hv₀⟩ ω_v = bv ⟨v₀, hv₀⟩
        · simp [he, hiff.mp he]
        · simp [he, mt hiff.mpr he]
      · have hv1 : v.1 ≠ v₀ := fun h => hv (Subtype.ext h)
        simp only [hv, ↓reduceIte]
        have htriv : ∀ ω_v, obs_v v ω_v = bv v := fun ω_v => by dsimp only [obs_v, bv]; simp [hv1]
        unfold marginal; simp only [htriv, ↓reduceIte]
        exact sum_transP_mul_compFullLaw (ctx.H j) ctx.P x ctx.flip hK v hd hs'
    simp_rw [hfactor]
    simp
  · have hnu0 : (ctx.H j).nuClass ctx.hostA u = 0 :=
      le_antisymm (not_lt.mp hnu) ((ctx.H j).nuClass_nonneg _ _)
    simp [hnu0]

/-- Marginal projection onto `(X_x, (f_x, X_{vs 0}, ..., X_{vs (q - r_x)}))` at a class-`A`
vertex `x` with `r_x < q` equals `pendantOrdStarLaw` (`powers.tex`, §6.3). -/
lemma marginal_jointExpLaw_pendant_ord (ctx : InductionContext) (j : ℕ)
    {K : LabelKernels ctx.P (ctx.n j)}
    (hK : IsValidKernels (ctx.H j) ctx.P ctx.flip K)
    {x : ctx.I} (hxA : ctx.P.isA x = true) (hrlt : ctx.P.r x < ctx.q)
    (hKx : K x = stdLabelKernel (ctx.H j) (ctx.S j) ctx.P x)
    (vs : Fin (ctx.q + 1 - ctx.P.r x) → ctx.P.nbrs x) (hvs : Function.Injective vs) :
    marginal (jointExpLaw (ctx.H j) ctx.P ctx.origin ctx.flip K)
      (fun ω => (ω.1 x, fun i : Fin (ctx.q + 1) =>
        if hi : i.1 < ctx.P.r x then ω.2 x ⟨i.1, hi⟩
        else ω.1 (vs ⟨i.1 - ctx.P.r x, by omega⟩).1)) =
      ctx.pendantOrdStarLaw j := by
  classical
  funext ⟨u, t⟩
  let vsSet : Finset (ctx.P.nbrs x) := Finset.univ.image vs
  let β_v : ctx.P.nbrs x → Type := fun v => if v ∈ vsSet then Fin (ctx.n j) else Unit
  let obs_v : ∀ v : ctx.P.nbrs x,
      ((ctx.P.downSubtree x v.1 → Fin (ctx.n j)) ×
        SubLabels ctx.P (ctx.n j) (ctx.P.downSubtree x v.1)) → β_v v :=
    fun v ω_v =>
      if hv : v ∈ vsSet then cast (by simp [β_v, hv]) (ω_v.1 ⟨v.1, ctx.P.self_mem_downSubtree x v.1⟩)
      else cast (by simp [β_v, hv]) ()
  let bv : ∀ v : ctx.P.nbrs x, β_v v := fun v =>
    if hv : v ∈ vsSet then
      let k := (Finset.mem_image.mp hv).choose
      cast (by simp [β_v, hv]) (t ⟨ctx.P.r x + k.1, by omega⟩)
    else cast (by simp [β_v, hv]) ()
  have hbv_at : ∀ k : Fin (ctx.q + 1 - ctx.P.r x),
      bv (vs k) = cast (by simp [β_v, vsSet]) (t ⟨ctx.P.r x + k.1, by omega⟩) := by
    intro k
    have hv : vs k ∈ vsSet := Finset.mem_image_of_mem vs (Finset.mem_univ k)
    dsimp only [bv]
    simp only [hv, ↓reduceDIte]
    have hkeq : (Finset.mem_image.mp hv).choose = k := hvs (Finset.mem_image.mp hv).choose_spec.2
    congr 1; congr 1; exact Fin.ext (by dsimp only; rw [hkeq])
  let t_f : Fin (ctx.P.r x) → Fin (ctx.n j) := fun i => t ⟨i.1, by omega⟩
  have heq : ∀ ω : (ctx.I → Fin (ctx.n j)) × AllLabels ctx.P (ctx.n j),
      (ω.1 x, fun i : Fin (ctx.q + 1) =>
        if hi : i.1 < ctx.P.r x then ω.2 x ⟨i.1, hi⟩
        else ω.1 (vs ⟨i.1 - ctx.P.r x, by omega⟩).1) = (u, t) ↔
      (ω.1 x, ω.2 x,
        fun v : ctx.P.nbrs x => obs_v v (fun z => ω.1 z.1, fun z => ω.2 z.1)) = (u, t_f, bv) := by
    intro ω
    constructor
    · intro h
      rcases Prod.mk.inj h with ⟨hu, ht⟩
      refine Prod.ext hu (Prod.ext ?_ ?_)
      · funext i
        have hi := congrFun ht ⟨i.1, by omega⟩
        simp only [i.2, ↓reduceDIte] at hi
        exact hi
      · funext v
        by_cases hv : v ∈ vsSet
        · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv
          dsimp only
          rw [hbv_at k]
          dsimp only [obs_v]
          simp only [hv, ↓reduceDIte]
          congr 1
          have hk := congrFun ht ⟨ctx.P.r x + k.1, by omega⟩
          have hnot : ¬(ctx.P.r x + k.1 < ctx.P.r x) := by omega
          simp only [hnot, ↓reduceDIte] at hk
          have hsub : (⟨ctx.P.r x + k.1 - ctx.P.r x, by omega⟩ : Fin (ctx.q + 1 - ctx.P.r x)) = k :=
            Fin.ext (by dsimp only; omega)
          rwa [hsub] at hk
        · dsimp only [obs_v, bv]; simp only [hv, ↓reduceDIte]
    · intro h
      rcases Prod.mk.inj h with ⟨hu, h2⟩
      rcases Prod.mk.inj h2 with ⟨hf, hrest⟩
      refine Prod.ext hu ?_
      funext i
      by_cases hi : i.1 < ctx.P.r x
      · simp only [hi, ↓reduceDIte]
        exact congrFun hf ⟨i.1, hi⟩
      · simp only [hi, ↓reduceDIte]
        let k : Fin (ctx.q + 1 - ctx.P.r x) := ⟨i.1 - ctx.P.r x, by omega⟩
        have hv : vs k ∈ vsSet := Finset.mem_image_of_mem vs (Finset.mem_univ k)
        have hvk := congrFun hrest (vs k)
        rw [hbv_at k] at hvk
        dsimp only [obs_v] at hvk
        simp only [hv, ↓reduceDIte] at hvk
        have heq_t := (cast_inj _).mp hvk
        have hidx : (⟨ctx.P.r x + k.1, by omega⟩ : Fin (ctx.q + 1)) = i :=
          Fin.ext (by dsimp only [k]; omega)
        rwa [hidx] at heq_t
  have hmarg_eq : marginal (jointExpLaw (ctx.H j) ctx.P ctx.origin ctx.flip K)
      (fun ω => (ω.1 x, fun i : Fin (ctx.q + 1) =>
        if hi : i.1 < ctx.P.r x then ω.2 x ⟨i.1, hi⟩
        else ω.1 (vs ⟨i.1 - ctx.P.r x, by omega⟩).1)) (u, t) =
      marginal (jointExpLaw (ctx.H j) ctx.P ctx.origin ctx.flip K)
      (fun ω => (ω.1 x, ω.2 x,
        fun v : ctx.P.nbrs x => obs_v v (fun z => ω.1 z.1, fun z => ω.2 z.1))) (u, t_f, bv) := by
    unfold marginal
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h : (ω.1 x, fun i : Fin (ctx.q + 1) =>
        if hi : i.1 < ctx.P.r x then ω.2 x ⟨i.1, hi⟩
        else ω.1 (vs ⟨i.1 - ctx.P.r x, by omega⟩).1) = (u, t)
    · simp [h, (heq ω).mp h]
    · simp [h, mt (heq ω).mpr h]
  rw [hmarg_eq, marginal_jointExpLaw_reroot (ctx.H j) ctx.P ctx.origin x ctx.flip K
    (fun f => f) obs_v u t_f bv]
  have hsideA : ctx.P.hostSide ctx.flip x = ctx.hostA := by
    unfold ConnectedPiece.hostSide InductionContext.hostA; simp [hxA]
  rw [hsideA]
  have hKf : marginal (K x u) (fun f => f) t_f = ∏ i : Fin (ctx.P.r x), (ctx.H j).transP u (t_f i) := by
    rw [hKx]
    unfold marginal
    rw [Finset.sum_eq_single t_f (fun f _ hf => by simp [hf]) (fun h => (h (Finset.mem_univ _)).elim)]
    simp only [↓reduceIte]
    unfold stdLabelKernel
    have hne : ctx.P.r x ≠ Nat.floor ctx.lam := ne_of_lt hrlt
    simp [hxA, hne]
  rw [hKf]
  unfold InductionContext.pendantOrdStarLaw
  by_cases hnu : 0 < (ctx.H j).nuClass ctx.hostA u
  · obtain ⟨hd, hs⟩ := (ctx.H j).degH_pos_of_nuClass_pos hnu
    have hs' : (ctx.H j).hostG.side u = ctx.P.hostSide ctx.flip x := by rw [hs, hsideA]
    have hfactor : ∀ v : ctx.P.nbrs x,
        marginal (fun ω_v => (ctx.H j).transP u (ω_v.1 ⟨v.1, ctx.P.self_mem_downSubtree x v.1⟩) *
          compFullLaw (ctx.H j) ctx.P x v.1 K (ω_v.1 ⟨v.1, ctx.P.self_mem_downSubtree x v.1⟩) ω_v)
          (obs_v v) (bv v) =
        if hv : v ∈ vsSet then
          (ctx.H j).transP u (t ⟨ctx.P.r x + (Finset.mem_image.mp hv).choose.1, by omega⟩)
        else 1 := by
      intro v
      by_cases hv : v ∈ vsSet
      · simp only [hv, ↓reduceDIte]
        let k := (Finset.mem_image.mp hv).choose
        rw [← marginal_transP_compFullLaw_root (ctx.H j) ctx.P x ctx.flip hK v hs'
          (t ⟨ctx.P.r x + k.1, by omega⟩)]
        unfold marginal
        refine Finset.sum_congr rfl fun ω_v _ => ?_
        have hiff : obs_v v ω_v = bv v ↔
            ω_v.1 ⟨v.1, ctx.P.self_mem_downSubtree x v.1⟩ = t ⟨ctx.P.r x + k.1, by omega⟩ := by
          dsimp only [obs_v, bv]; simp only [hv, ↓reduceDIte]; exact cast_inj _
        by_cases he : obs_v v ω_v = bv v
        · simp [he, hiff.mp he]
        · simp [he, mt hiff.mpr he]
      · simp only [hv, ↓reduceDIte]
        have htriv : ∀ ω_v, obs_v v ω_v = bv v := fun ω_v => by dsimp only [obs_v, bv]; simp [hv]
        unfold marginal; simp only [htriv, ↓reduceIte]
        exact sum_transP_mul_compFullLaw (ctx.H j) ctx.P x ctx.flip hK v hd hs'
    simp_rw [hfactor]
    have hprod_vs :
        (∏ v : ctx.P.nbrs x,
          if hv : v ∈ vsSet then
            (ctx.H j).transP u (t ⟨ctx.P.r x + (Finset.mem_image.mp hv).choose.1, by omega⟩)
          else 1) =
        ∏ k : Fin (ctx.q + 1 - ctx.P.r x), (ctx.H j).transP u (t ⟨ctx.P.r x + k.1, by omega⟩) := by
      rw [← Finset.prod_subset (Finset.subset_univ vsSet) (fun v _ hv => by simp [hv]),
        Finset.prod_image (fun a _ b _ h => hvs h)]
      refine Finset.prod_congr rfl fun k _ => ?_
      have hv : vs k ∈ vsSet := Finset.mem_image_of_mem vs (Finset.mem_univ k)
      simp only [hv, ↓reduceDIte]
      have hkeq : (Finset.mem_image.mp hv).choose = k := hvs (Finset.mem_image.mp hv).choose_spec.2
      congr 1; congr 1; exact Fin.ext (by dsimp only; rw [hkeq])
    rw [hprod_vs, mul_assoc]
    congr 1
    -- Reassemble `∏_{i < r_x} * ∏_{k < q + 1 - r_x} = ∏_{i < q + 1}`.
    have hsplit_fin : (∏ i : Fin (ctx.q + 1), (ctx.H j).transP u (t i)) =
        (∏ i : Fin (ctx.P.r x), (ctx.H j).transP u (t ⟨i.1, by omega⟩)) *
        (∏ k : Fin (ctx.q + 1 - ctx.P.r x), (ctx.H j).transP u (t ⟨ctx.P.r x + k.1, by omega⟩)) := by
      let eAdd : Fin (ctx.P.r x) ⊕ Fin (ctx.q + 1 - ctx.P.r x) ≃ Fin (ctx.q + 1) :=
        (finSumFinEquiv).trans (finCongr (by omega))
      rw [← Fintype.prod_equiv eAdd
        (fun s : Fin (ctx.P.r x) ⊕ Fin (ctx.q + 1 - ctx.P.r x) => (ctx.H j).transP u (t (eAdd s)))
        (fun i : Fin (ctx.q + 1) => (ctx.H j).transP u (t i)) (fun _ => rfl),
        Fintype.prod_sum_type]
      rfl
    exact hsplit_fin.symm
  · have hnu0 : (ctx.H j).nuClass ctx.hostA u = 0 :=
      le_antisymm (not_lt.mp hnu) ((ctx.H j).nuClass_nonneg _ _)
    simp [hnu0]

/-- **Shared Core B (`fork_pendant_bound`, `powers.tex` §§6.3, 8.3):**
At a diffuse class-`A` vertex `x ∈ F` whose kernel is `stdLabelKernel x`, if `N_pred ⊆ P.nbrs x`
is a nonempty set of neighbours of `x` whose walk images are deterministically predicted from
`W = subtreeRecordOf u_F` on a positive event `E`, then `r_x < q` and `r_x + |N_pred| ≤ q`. -/
theorem fork_pendant_bound (ctx : InductionContext) (inp : InductionInputs ctx)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (K : ∀ j, LabelKernels ctx.P (ctx.n (φ j)))
    (hK_valid : ∀ j, IsValidKernels (ctx.H (φ j)) ctx.P ctx.flip (K j))
    (Ω : ProbSeq.{0})
    (π : ∀ j, Ω.Ω j → (ctx.I → Fin (ctx.n (φ j))) × AllLabels ctx.P (ctx.n (φ j)))
    (hπ_marg : ∀ j, marginal (Ω.law j) (π j) =
      jointExpLaw (ctx.H (φ j)) ctx.P ctx.origin ctx.flip (K j))
    (u_F x : ctx.I)
    (hxF : x ∈ ctx.P.downSubtree ctx.origin u_F)
    (hxA : ctx.P.isA x = true)
    (hKx : ∀ j, K j x = stdLabelKernel (ctx.H (φ j)) (ctx.S (φ j)) ctx.P x)
    (N_pred : Finset ctx.I) (hN_sub : N_pred ⊆ ctx.P.nbrs x) (hN_ne : N_pred.Nonempty)
    (E : ∀ j, Ω.Ω j → Prop)
    (hE_pos : PositiveEvent Ω E)
    (hdiff_x : IsDiffuse Ω E (fun j ω => (π j ω).1 x)
      (fun j ω => ctx.subtreeRecordOf u_F (φ j) (π j ω)))
    (g_N : ∀ v ∈ N_pred, ∀ j, ctx.SubtreeRecord u_F (φ j) → Fin (ctx.n (φ j)))
    (hpred_N : ∀ v (hv : v ∈ N_pred) j ω, E j ω →
      (π j ω).1 v = g_N v hv j (ctx.subtreeRecordOf u_F (φ j) (π j ω))) :
    ctx.P.r x < ctx.q ∧ ctx.P.r x + N_pred.card ≤ ctx.q := by
  classical
  have hrx_le : ctx.P.r x ≤ ctx.q := ctx.r_le_q x
  rcases hE_pos with ⟨ε, hε, hE_mass⟩
  -- Helper: on any positive-weight outcome of `jointExpLaw`, `X_x` is `G`-adjacent to `f_x i` and `X_v`.
  have hadj_props : ∀ j ω, 0 < Ω.law j ω →
      (∀ i : Fin (ctx.P.r x), (ctx.H (φ j)).hostG.graph.Adj ((π j ω).1 x) ((π j ω).2 x i)) ∧
      (∀ v ∈ ctx.P.nbrs x, (ctx.H (φ j)).hostG.graph.Adj ((π j ω).1 x) ((π j ω).1 v)) := by
    intro j ω hlaw
    have hjoint_pos : 0 < jointExpLaw (ctx.H (φ j)) ctx.P ctx.origin ctx.flip (K j) (π j ω) := by
      rw [← hπ_marg j]
      exact lt_of_lt_of_le hlaw (marginal_ge_law (Ω.isProb j).1 (π j) ω)
    have hw_pos : 0 < (ctx.H (φ j)).walkLaw ctx.P ctx.origin ctx.flip (π j ω).1 := by
      by_contra h0
      have hw0 : (ctx.H (φ j)).walkLaw ctx.P ctx.origin ctx.flip (π j ω).1 = 0 :=
        le_antisymm (not_lt.mp h0) ((ctx.H (φ j)).walkLaw_nonneg _ _ _ _)
      unfold jointExpLaw kernelBind at hjoint_pos
      rw [hw0, zero_mul] at hjoint_pos; exact lt_irrefl 0 hjoint_pos
    have hK_pos : 0 < K j x ((π j ω).1 x) ((π j ω).2 x) := by
      by_contra h0
      have hK0 : K j x ((π j ω).1 x) ((π j ω).2 x) = 0 :=
        le_antisymm (not_lt.mp h0) ((hK_valid j).1 x _ _)
      have hind0 : indepLabelLaw (K j) (π j ω).1 (π j ω).2 = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ x) hK0
      unfold jointExpLaw kernelBind at hjoint_pos
      rw [hind0, mul_zero] at hjoint_pos; exact lt_irrefl 0 hjoint_pos
    have hvp := (jointExpLaw_pos_vertex_props (hK_valid j).1 hjoint_pos x)
    refine ⟨((hK_valid j).2 x _ hvp.1 hvp.2.1).2 _ hK_pos, fun v hv => ?_⟩
    have hadjP : ctx.P.tree.Adj x v := (ctx.P.mem_nbrs_iff x v).mp hv
    exact (ctx.H (φ j)).subH_le (((ctx.H (φ j)).walkLaw_pos_properties ctx.P ctx.origin ctx.flip hw_pos).2 x v hadjP)
  by_cases hrq : ctx.P.r x = ctx.q
  · -- Case 1: `r_x = q`. Pick one predicted neighbour `v₀ ∈ N_pred` and apply `pendant_cond_q_step`.
    exfalso
    rcases hN_ne with ⟨v₀, hv₀N⟩
    have hv₀_nb : v₀ ∈ ctx.P.nbrs x := hN_sub hv₀N
    obtain ⟨C₀, j₀, hj₀⟩ := inp.pendant_cond_q_step (ε / 2) (by linarith)
    let E' : ∀ j, (Ω.subseq (fun j => j + j₀)).Ω j → Prop := fun j ω =>
      E (j + j₀) ω ∧ 0 < Ω.law (j + j₀) ω ∧
      (commonNbrs (ctx.H (φ (j + j₀))).hostG.graph
        (Fin.snoc ((π (j + j₀) ω).2 x ∘ finCongr hrq.symm) ((π (j + j₀) ω).1 v₀))).card ≤ C₀
    have hE'_pos : PositiveEvent (Ω.subseq (fun j => j + j₀)) E' := by
      refine ⟨ε / 2, by linarith, fun j => ?_⟩
      change ε / 2 ≤ prob (Ω.law (j + j₀)) (E' j)
      have hbad : prob (Ω.law (j + j₀)) (fun ω =>
          C₀ < (commonNbrs (ctx.H (φ (j + j₀))).hostG.graph
            (Fin.snoc ((π (j + j₀) ω).2 x ∘ finCongr hrq.symm) ((π (j + j₀) ω).1 v₀))).card) ≤ ε / 2 := by
        have hcomp : prob (Ω.law (j + j₀)) (fun ω =>
            C₀ < (commonNbrs (ctx.H (φ (j + j₀))).hostG.graph
              (Fin.snoc ((π (j + j₀) ω).2 x ∘ finCongr hrq.symm) ((π (j + j₀) ω).1 v₀))).card) =
            prob (ctx.pendantCondStarLaw (φ (j + j₀)))
              (fun t => C₀ < (commonNbrs (ctx.H (φ (j + j₀))).hostG.graph (Fin.snoc t.2.1 t.2.2)).card) := by
          rw [← marginal_jointExpLaw_pendant_cond ctx (φ (j + j₀)) (hK_valid (j + j₀)) hxA hrq
            (hKx (j + j₀)) hv₀_nb, ← hπ_marg (j + j₀)]
          rw [← prob_comp_eq_prob_marginal (marginal (Ω.law (j + j₀)) (π (j + j₀))),
            ← prob_comp_eq_prob_marginal (Ω.law (j + j₀)) (π (j + j₀))]
        rw [hcomp]
        exact hj₀ (φ (j + j₀)) (le_trans (Nat.le_add_left j₀ j) (hφ.id_le _))
      have hpos_eq := prob_and_law_pos (Ω.isProb (j + j₀)).1 (E (j + j₀))
      have hsplit := prob_le_prob_and_add_prob_and_not (Ω.law (j + j₀))
        (fun ω => E (j + j₀) ω ∧ 0 < Ω.law (j + j₀) ω)
        (fun ω => (commonNbrs (ctx.H (φ (j + j₀))).hostG.graph
          (Fin.snoc ((π (j + j₀) ω).2 x ∘ finCongr hrq.symm) ((π (j + j₀) ω).1 v₀))).card ≤ C₀)
      have h1 : prob (Ω.law (j + j₀)) (fun ω => (E (j + j₀) ω ∧ 0 < Ω.law (j + j₀) ω) ∧
          (commonNbrs (ctx.H (φ (j + j₀))).hostG.graph
            (Fin.snoc ((π (j + j₀) ω).2 x ∘ finCongr hrq.symm) ((π (j + j₀) ω).1 v₀))).card ≤ C₀) =
          prob (Ω.law (j + j₀)) (E' j) :=
        prob_congr (fun _ => rfl) fun ω => by simp [E', and_assoc]
      have h2 : prob (Ω.law (j + j₀)) (fun ω => (E (j + j₀) ω ∧ 0 < Ω.law (j + j₀) ω) ∧
          ¬((commonNbrs (ctx.H (φ (j + j₀))).hostG.graph
            (Fin.snoc ((π (j + j₀) ω).2 x ∘ finCongr hrq.symm) ((π (j + j₀) ω).1 v₀))).card ≤ C₀)) ≤
          ε / 2 :=
        le_trans (prob_mono (Ω.isProb (j + j₀)).1 fun ω h => lt_of_not_ge h.2) hbad
      have hmass := hE_mass (j + j₀)
      linarith
    let T : ∀ j, ctx.SubtreeRecord u_F (φ (j + j₀)) → Finset (Fin (ctx.n (φ (j + j₀)))) := fun j w =>
      let S := commonNbrs (ctx.H (φ (j + j₀))).hostG.graph
        (Fin.snoc (w.2 ⟨x, hxF⟩ ∘ finCongr hrq.symm) (g_N v₀ hv₀N (j + j₀) w))
      if S.card ≤ C₀ then S else ∅
    have hnotdiff := not_isDiffuse_of_mem_bounded_finset
      (X := fun j ω => (π (j + j₀) ω).1 x)
      (W := fun j ω => ctx.subtreeRecordOf u_F (φ (j + j₀)) (π (j + j₀) ω))
      hE'_pos C₀ T
      (fun j w => by dsimp only [T]; split_ifs with h <;> [exact h; simp])
      (fun j ω ⟨hEω, hlawω, hcardω⟩ => by
        have hv₀_eq := hpred_N v₀ hv₀N (j + j₀) ω hEω
        have hfx_eq : (ctx.subtreeRecordOf u_F (φ (j + j₀)) (π (j + j₀) ω)).2 ⟨x, hxF⟩ =
            (π (j + j₀) ω).2 x := rfl
        dsimp only [T]
        rw [hfx_eq, ← hv₀_eq]
        simp only [hcardω, ↓reduceIte]
        simp only [commonNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
        intro i
        refine Fin.lastCases ?_ (fun k => ?_) i
        · simp only [Fin.snoc_last]
          exact (hadj_props (j + j₀) ω hlawω).2 v₀ hv₀_nb
        · simp only [Fin.snoc_castSucc, Function.comp_apply]
          exact (hadj_props (j + j₀) ω hlawω).1 (finCongr hrq.symm k))
    exact hnotdiff ((hdiff_x.subseq (fun _ _ h => Nat.add_lt_add_right h j₀)).mono_event
      (fun j ω h => h.1))
  · -- Case 2: `r_x < q`. If `q + 1 ≤ r_x + N_pred.card`, apply `pendant_ord_star`.
    have hrlt : ctx.P.r x < ctx.q := lt_of_le_of_ne hrx_le hrq
    refine ⟨hrlt, ?_⟩
    by_contra hgt
    push Not at hgt
    have hk_le : ctx.q + 1 - ctx.P.r x ≤ N_pred.card := by omega
    let eN : Fin N_pred.card ≃ N_pred := (N_pred.equivFin).symm
    let vs : Fin (ctx.q + 1 - ctx.P.r x) → ctx.P.nbrs x := fun k =>
      ⟨(eN ⟨k.1, lt_of_lt_of_le k.2 hk_le⟩).1, hN_sub (eN ⟨k.1, lt_of_lt_of_le k.2 hk_le⟩).2⟩
    have hvs_inj : Function.Injective vs := fun k₁ k₂ heq => by
      have hval : (vs k₁).1 = (vs k₂).1 := congrArg Subtype.val heq
      change (eN ⟨k₁.1, lt_of_lt_of_le k₁.2 hk_le⟩).1 =
        (eN ⟨k₂.1, lt_of_lt_of_le k₂.2 hk_le⟩).1 at hval
      have h2 := eN.injective (Subtype.ext hval)
      have h3 : (⟨k₁.1, lt_of_lt_of_le k₁.2 hk_le⟩ : Fin N_pred.card).1 =
          (⟨k₂.1, lt_of_lt_of_le k₂.2 hk_le⟩ : Fin N_pred.card).1 := congrArg Fin.val h2
      exact Fin.ext h3
    have hvs_mem : ∀ k, (vs k).1 ∈ N_pred := fun k => (eN ⟨k.1, lt_of_lt_of_le k.2 hk_le⟩).2
    obtain ⟨C₀, j₀, hj₀⟩ := inp.pendant_ord_star (ε / 2) (by linarith)
    let tup : ∀ j, ((ctx.I → Fin (ctx.n (φ j))) × AllLabels ctx.P (ctx.n (φ j))) →
        (Fin (ctx.q + 1) → Fin (ctx.n (φ j))) := fun _ ω i =>
      if hi : i.1 < ctx.P.r x then ω.2 x ⟨i.1, hi⟩
      else ω.1 (vs ⟨i.1 - ctx.P.r x, by omega⟩).1
    let E' : ∀ j, (Ω.subseq (fun j => j + j₀)).Ω j → Prop := fun j ω =>
      E (j + j₀) ω ∧ 0 < Ω.law (j + j₀) ω ∧
      (commonNbrs (ctx.H (φ (j + j₀))).hostG.graph (tup (j + j₀) (π (j + j₀) ω))).card ≤ C₀
    have hE'_pos : PositiveEvent (Ω.subseq (fun j => j + j₀)) E' := by
      refine ⟨ε / 2, by linarith, fun j => ?_⟩
      change ε / 2 ≤ prob (Ω.law (j + j₀)) (E' j)
      have hbad : prob (Ω.law (j + j₀)) (fun ω =>
          C₀ < (commonNbrs (ctx.H (φ (j + j₀))).hostG.graph (tup (j + j₀) (π (j + j₀) ω))).card) ≤
          ε / 2 := by
        have hcomp : prob (Ω.law (j + j₀)) (fun ω =>
            C₀ < (commonNbrs (ctx.H (φ (j + j₀))).hostG.graph (tup (j + j₀) (π (j + j₀) ω))).card) =
            prob (ctx.pendantOrdStarLaw (φ (j + j₀)))
              (fun t => C₀ < (commonNbrs (ctx.H (φ (j + j₀))).hostG.graph t.2).card) := by
          rw [← marginal_jointExpLaw_pendant_ord ctx (φ (j + j₀)) (hK_valid (j + j₀)) hxA hrlt
            (hKx (j + j₀)) vs hvs_inj, ← hπ_marg (j + j₀)]
          rw [← prob_comp_eq_prob_marginal (marginal (Ω.law (j + j₀)) (π (j + j₀))),
            ← prob_comp_eq_prob_marginal (Ω.law (j + j₀)) (π (j + j₀))]
        rw [hcomp]
        exact hj₀ (φ (j + j₀)) (le_trans (Nat.le_add_left j₀ j) (hφ.id_le _))
      have hpos_eq := prob_and_law_pos (Ω.isProb (j + j₀)).1 (E (j + j₀))
      have hsplit := prob_le_prob_and_add_prob_and_not (Ω.law (j + j₀))
        (fun ω => E (j + j₀) ω ∧ 0 < Ω.law (j + j₀) ω)
        (fun ω => (commonNbrs (ctx.H (φ (j + j₀))).hostG.graph (tup (j + j₀) (π (j + j₀) ω))).card ≤ C₀)
      have h1 : prob (Ω.law (j + j₀)) (fun ω => (E (j + j₀) ω ∧ 0 < Ω.law (j + j₀) ω) ∧
          (commonNbrs (ctx.H (φ (j + j₀))).hostG.graph (tup (j + j₀) (π (j + j₀) ω))).card ≤ C₀) =
          prob (Ω.law (j + j₀)) (E' j) :=
        prob_congr (fun _ => rfl) fun ω => by simp [E', and_assoc]
      have h2 : prob (Ω.law (j + j₀)) (fun ω => (E (j + j₀) ω ∧ 0 < Ω.law (j + j₀) ω) ∧
          ¬((commonNbrs (ctx.H (φ (j + j₀))).hostG.graph (tup (j + j₀) (π (j + j₀) ω))).card ≤ C₀)) ≤
          ε / 2 :=
        le_trans (prob_mono (Ω.isProb (j + j₀)).1 fun ω h => lt_of_not_ge h.2) hbad
      have hmass := hE_mass (j + j₀)
      linarith
    let tupW : ∀ j, ctx.SubtreeRecord u_F (φ (j + j₀)) → (Fin (ctx.q + 1) → Fin (ctx.n (φ (j + j₀)))) :=
      fun j w i =>
        if hi : i.1 < ctx.P.r x then w.2 ⟨x, hxF⟩ ⟨i.1, hi⟩
        else g_N (vs ⟨i.1 - ctx.P.r x, by omega⟩).1 (hvs_mem ⟨i.1 - ctx.P.r x, by omega⟩) (j + j₀) w
    let T : ∀ j, ctx.SubtreeRecord u_F (φ (j + j₀)) → Finset (Fin (ctx.n (φ (j + j₀)))) := fun j w =>
      let S := commonNbrs (ctx.H (φ (j + j₀))).hostG.graph (tupW j w)
      if S.card ≤ C₀ then S else ∅
    have hnotdiff := not_isDiffuse_of_mem_bounded_finset
      (X := fun j ω => (π (j + j₀) ω).1 x)
      (W := fun j ω => ctx.subtreeRecordOf u_F (φ (j + j₀)) (π (j + j₀) ω))
      hE'_pos C₀ T
      (fun j w => by dsimp only [T]; split_ifs with h <;> [exact h; simp])
      (fun j ω ⟨hEω, hlawω, hcardω⟩ => by
        have htup_eq : tupW j (ctx.subtreeRecordOf u_F (φ (j + j₀)) (π (j + j₀) ω)) =
            tup (j + j₀) (π (j + j₀) ω) := by
          funext i
          dsimp only [tupW, tup]
          by_cases hi : i.1 < ctx.P.r x
          · simp only [hi, ↓reduceDIte]; rfl
          · simp only [hi, ↓reduceDIte]
            exact (hpred_N _ (hvs_mem ⟨i.1 - ctx.P.r x, by omega⟩) (j + j₀) ω hEω).symm
        dsimp only [T]
        rw [htup_eq]
        simp only [hcardω, ↓reduceIte]
        simp only [commonNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
        intro i
        dsimp only [tup]
        by_cases hi : i.1 < ctx.P.r x
        · simp only [hi, ↓reduceDIte]
          exact (hadj_props (j + j₀) ω hlawω).1 ⟨i.1, hi⟩
        · simp only [hi, ↓reduceDIte]
          exact (hadj_props (j + j₀) ω hlawω).2 (vs ⟨i.1 - ctx.P.r x, by omega⟩).1
            (vs ⟨i.1 - ctx.P.r x, by omega⟩).2)
    exact hnotdiff ((hdiff_x.subseq (fun _ _ h => Nat.add_lt_add_right h j₀)).mono_event
      (fun j ω h => h.1))

/-- Structural identity for a fork `x ∈ V = P.connComp (F \ S_pred) u_F`:
`P.nbrs x \ V` partitions into the selected children `P.children origin x \ V` (each lying in
`S_pred`) plus `P.parent origin x` iff `x = u_F ∧ u_F ≠ origin` (`e = 1`). -/
lemma fork_ext_nbrs_decomp {I : Type} [Fintype I] [DecidableEq I]
    (P : ConnectedPiece I) (origin u_F : I) {S_pred : Finset I}
    (huF : u_F ∈ P.downSubtree origin u_F \ S_pred) {x : I}
    (hxV : x ∈ P.connComp (P.downSubtree origin u_F \ S_pred) u_F) :
    let V := P.connComp (P.downSubtree origin u_F \ S_pred) u_F
    let e := if x = u_F ∧ u_F ≠ origin then 1 else 0
    (∀ v ∈ P.children origin x \ V, v ∈ S_pred) ∧
    (P.nbrs x \ V).card = (P.children origin x \ V).card + e ∧
    (x = u_F ∧ u_F ≠ origin →
      P.nbrs x \ V = insert (P.parent origin u_F) (P.children origin x \ V) ∧
      P.parent origin u_F ∉ P.children origin x \ V) ∧
    (¬(x = u_F ∧ u_F ≠ origin) → P.nbrs x \ V = P.children origin x \ V) := by
  classical
  set U := P.downSubtree origin u_F \ S_pred
  set V := P.connComp U u_F
  have hxF : x ∈ P.downSubtree origin u_F := (Finset.mem_sdiff.mp (P.connComp_subset huF hxV)).1
  have hch_pred : ∀ v ∈ P.children origin x \ V, v ∈ S_pred := by
    intro v hv
    rcases Finset.mem_sdiff.mp hv with ⟨hv_ch, hv_notV⟩
    have hvF : v ∈ P.downSubtree origin u_F :=
      downSubtree_subset_of_mem P hxF ((P.downSubtree_child_ssubset hv_ch).subset (P.self_mem_downSubtree origin v))
    have hadj : P.tree.Adj x v := ((P.mem_children_iff origin x v).mp hv_ch).1
    by_contra hnotS
    exact hv_notV (P.adj_mem_connComp_of_mem_U huF hxV hadj (Finset.mem_sdiff.mpr ⟨hvF, hnotS⟩))
  by_cases he : x = u_F ∧ u_F ≠ origin
  · rcases he with ⟨rfl, huo⟩
    have hnbrs := P.nbrs_eq_insert_parent_children huo
    have hp_not_ch := P.parent_notMem_children huo
    have hp_notV : P.parent origin x ∉ V := fun hm =>
      parent_notMem_downSubtree_self P huo (Finset.mem_sdiff.mp (P.connComp_subset huF hm)).1
    have hsdiff : P.nbrs x \ V = insert (P.parent origin x) (P.children origin x \ V) := by
      rw [hnbrs, Finset.insert_sdiff_of_notMem _ hp_notV]
    have hp_not_chV : P.parent origin x ∉ P.children origin x \ V :=
      fun hm => hp_not_ch (Finset.mem_sdiff.mp hm).1
    refine ⟨hch_pred, ?_, fun _ => ⟨hsdiff, hp_not_chV⟩, fun h => (h ⟨rfl, huo⟩).elim⟩
    have he_val : (if x = x ∧ x ≠ origin then 1 else 0) = 1 := by simp [huo]
    rw [he_val, hsdiff, Finset.card_insert_of_notMem hp_not_chV]
  · have hcase_eq : P.nbrs x \ V = P.children origin x \ V := by
      by_cases hxo : x = origin
      · subst hxo; rfl
      · have hne : x ≠ u_F := fun h => he ⟨h, h ▸ hxo⟩
        have hparV : P.parent origin x ∈ V := P.parent_mem_connComp_of_ne origin u_F huF hxV hne
        rw [P.nbrs_eq_insert_parent_children hxo, Finset.insert_sdiff_of_mem _ hparV]
    refine ⟨hch_pred, ?_, fun h => (he h).elim, fun _ => hcase_eq⟩
    simp [he, hcase_eq]

end Sec6_3

/-! ## Section 7: Sections 6.4–6.5 — Markov Reinsertion, Fork Factorization, and Recovery -/

section Sec6_4_Factorizations

/-- **Markov conditional reinsertion bound (`powers.tex`, §6.4):**
if given `(X, O_r)`, the omitted tuple `D` has conditional law `K_om(X, D)`, then
`σ_f(O_r, D) ≲ σ_r(O_r) * K_om(X, D)` outside arbitrarily small fixed loss on `E`,
including when `K_om` can vanish on some values of `D`. -/
theorem markov_reinsert_omitted
    (Ω : ProbSeq.{0})
    (αX αR αD : ℕ → Type)
    [∀ j, Fintype (αX j)] [∀ j, Fintype (αR j)] [∀ j, Fintype (αD j)]
    (X : ∀ j, Ω.Ω j → αX j)
    (O_r : ∀ j, Ω.Ω j → αR j)
    (D : ∀ j, Ω.Ω j → αD j)
    (K_om : ∀ j, αX j → αD j → ℝ)
    (hK_nn : ∀ j u d, 0 ≤ K_om j u d)
    (hmarkov : ∀ j u o d,
      marginal (Ω.law j) (fun ω => (X j ω, O_r j ω, D j ω)) (u, o, d) =
        marginal (Ω.law j) (fun ω => (X j ω, O_r j ω)) (u, o) * K_om j u d)
    (E : ∀ j, Ω.Ω j → Prop) :
    ArbitrarilySmallLoss Ω E
      (fun j ω => marginal (Ω.law j) (fun ω' => (O_r j ω', D j ω')) (O_r j ω, D j ω))
      (fun j ω => marginal (Ω.law j) (O_r j) (O_r j ω) * K_om j (X j ω) (D j ω)) := by
  let E' : ∀ j, Ω.Ω j → Prop := fun j ω => E j ω ∧ 0 < Ω.law j ω
  have hloss' : ArbitrarilySmallLoss Ω E'
      (fun j ω => marginal (Ω.law j) (fun ω' => (O_r j ω', D j ω')) (O_r j ω, D j ω))
      (fun j ω => marginal (Ω.law j) (O_r j) (O_r j ω) * K_om j (X j ω) (D j ω)) := by
    refine ArbitrarilySmallLoss.of_bounded_expect (B := 1) zero_le_one
      (fun j ω _ => marginal_nonneg (Ω.isProb j).1 _ _)
      (fun j ω hE' => ?_) (fun j => ?_)
    · have htriple_pos : 0 < marginal (Ω.law j) (fun ω' => (X j ω', O_r j ω', D j ω'))
          (X j ω, O_r j ω, D j ω) :=
        lt_of_lt_of_le hE'.2 (marginal_ge_law (Ω.isProb j).1 _ ω)
      rw [hmarkov j] at htriple_pos
      have hXO_pos : 0 < marginal (Ω.law j) (fun ω' => (X j ω', O_r j ω')) (X j ω, O_r j ω) := by
        by_contra h0
        have heq0 : marginal (Ω.law j) (fun ω' => (X j ω', O_r j ω')) (X j ω, O_r j ω) = 0 :=
          le_antisymm (not_lt.mp h0) (marginal_nonneg (Ω.isProb j).1 _ _)
        rw [heq0, zero_mul] at htriple_pos; exact lt_irrefl 0 htriple_pos
      have hK_pos : 0 < K_om j (X j ω) (D j ω) := by
        by_contra h0
        have heq0 : K_om j (X j ω) (D j ω) = 0 := le_antisymm (not_lt.mp h0) (hK_nn j _ _)
        rw [heq0, mul_zero] at htriple_pos; exact lt_irrefl 0 htriple_pos
      have hO_pos : 0 < marginal (Ω.law j) (O_r j) (O_r j ω) :=
        lt_of_lt_of_le hXO_pos (marginal_pair_le_right (Ω.isProb j).1 (X j) (O_r j) _ _)
      exact mul_pos hO_pos hK_pos
    · -- Bound `expect (restrict (Ω.law j) (E' j)) ≤ expect (Ω.law j) ≤ 1`.
      have hle_full : expect (restrict (Ω.law j) (E' j))
          (fun ω => marginal (Ω.law j) (fun ω' => (O_r j ω', D j ω')) (O_r j ω, D j ω) /
            (marginal (Ω.law j) (O_r j) (O_r j ω) * K_om j (X j ω) (D j ω))) ≤
          expect (Ω.law j)
          (fun ω => marginal (Ω.law j) (fun ω' => (O_r j ω', D j ω')) (O_r j ω, D j ω) /
            (marginal (Ω.law j) (O_r j) (O_r j ω) * K_om j (X j ω) (D j ω))) := by
        unfold expect restrict
        refine Finset.sum_le_sum fun ω _ => ?_
        have hrat_nn : 0 ≤ marginal (Ω.law j) (fun ω' => (O_r j ω', D j ω')) (O_r j ω, D j ω) /
            (marginal (Ω.law j) (O_r j) (O_r j ω) * K_om j (X j ω) (D j ω)) :=
          div_nonneg (marginal_nonneg (Ω.isProb j).1 _ _)
            (mul_nonneg (marginal_nonneg (Ω.isProb j).1 _ _) (hK_nn j _ _))
        split_ifs
        · exact le_rfl
        · rw [zero_mul]; exact mul_nonneg ((Ω.isProb j).1 ω) hrat_nn
      refine le_trans hle_full ?_
      rw [expect_comp_eq_expect_marginal (Ω.law j) (fun ω => (X j ω, O_r j ω, D j ω))
        (fun t : αX j × αR j × αD j =>
          marginal (Ω.law j) (fun ω' => (O_r j ω', D j ω')) (t.2.1, t.2.2) /
            (marginal (Ω.law j) (O_r j) t.2.1 * K_om j t.1 t.2.2))]
      unfold expect
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      have hinner : ∀ (u : αX j) (o : αR j),
          (∑ d : αD j, marginal (Ω.law j) (fun ω => (X j ω, O_r j ω, D j ω)) (u, o, d) *
            (marginal (Ω.law j) (fun ω' => (O_r j ω', D j ω')) (o, d) /
              (marginal (Ω.law j) (O_r j) o * K_om j u d))) ≤
          marginal (Ω.law j) (fun ω => (X j ω, O_r j ω)) (u, o) := by
        intro u o
        simp_rw [hmarkov j u o]
        by_cases ho : marginal (Ω.law j) (O_r j) o = 0
        · have hXO0 : marginal (Ω.law j) (fun ω => (X j ω, O_r j ω)) (u, o) = 0 :=
            le_antisymm (ho ▸ marginal_pair_le_right (Ω.isProb j).1 (X j) (O_r j) u o)
              (marginal_nonneg (Ω.isProb j).1 _ _)
          simp [hXO0]
        · have ho_pos : 0 < marginal (Ω.law j) (O_r j) o :=
            lt_of_le_of_ne (marginal_nonneg (Ω.isProb j).1 _ _) (Ne.symm ho)
          have hrew : ∀ d : αD j,
              marginal (Ω.law j) (fun ω => (X j ω, O_r j ω)) (u, o) * K_om j u d *
                (marginal (Ω.law j) (fun ω' => (O_r j ω', D j ω')) (o, d) /
                  (marginal (Ω.law j) (O_r j) o * K_om j u d)) =
              marginal (Ω.law j) (fun ω => (X j ω, O_r j ω)) (u, o) *
                (K_om j u d * ((marginal (Ω.law j) (fun ω' => (O_r j ω', D j ω')) (o, d) /
                  marginal (Ω.law j) (O_r j) o) / K_om j u d)) := by
            intro d; rw [div_div]; ring
          simp_rw [hrew, ← Finset.mul_sum]
          have hsum_le : ∑ d : αD j, K_om j u d *
              ((marginal (Ω.law j) (fun ω' => (O_r j ω', D j ω')) (o, d) /
                marginal (Ω.law j) (O_r j) o) / K_om j u d) ≤ 1 := by
            have h1 := sum_ratio_le_sum (K := K_om j u)
              (q := fun d => marginal (Ω.law j) (fun ω' => (O_r j ω', D j ω')) (o, d) /
                marginal (Ω.law j) (O_r j) o)
              (fun d => div_nonneg (marginal_nonneg (Ω.isProb j).1 _ _) (le_of_lt ho_pos))
            refine le_trans h1 ?_
            rw [← Finset.sum_div]
            have hsum_d : ∑ d : αD j, marginal (Ω.law j) (fun ω' => (O_r j ω', D j ω')) (o, d) =
                marginal (Ω.law j) (O_r j) o := by
              classical
              unfold marginal
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun ω _ => ?_
              by_cases hO : O_r j ω = o
              · rw [Finset.sum_eq_single (D j ω) (fun d _ hd => by simp [Ne.symm hd])
                  (fun h => (h (Finset.mem_univ _)).elim)]
                simp [hO]
              · simp [hO]
            rw [hsum_d, div_self ho]
          calc
            marginal (Ω.law j) (fun ω => (X j ω, O_r j ω)) (u, o) * _
                ≤ marginal (Ω.law j) (fun ω => (X j ω, O_r j ω)) (u, o) * 1 :=
                  mul_le_mul_of_nonneg_left hsum_le (marginal_nonneg (Ω.isProb j).1 _ _)
            _ = marginal (Ω.law j) (fun ω => (X j ω, O_r j ω)) (u, o) := mul_one _
      calc
        ∑ u : αX j, ∑ o : αR j, ∑ d : αD j, _
            ≤ ∑ u : αX j, ∑ o : αR j, marginal (Ω.law j) (fun ω => (X j ω, O_r j ω)) (u, o) :=
              Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun o _ => hinner u o
        _ = ∑ p : αX j × αR j, marginal (Ω.law j) (fun ω => (X j ω, O_r j ω)) p :=
              (Fintype.sum_prod_type _).symm
        _ = 1 := ((Ω.isProb j).marginal _).2
  intro η hη
  obtain ⟨C, hC, j₀, hj₀⟩ := hloss' η hη
  refine ⟨C, hC, j₀, fun j hj => ?_⟩
  have hpos_eq := prob_and_law_pos (Ω.isProb j).1
    (fun ω => E j ω ∧ ¬(marginal (Ω.law j) (fun ω' => (O_r j ω', D j ω')) (O_r j ω, D j ω) ≤
      C * (marginal (Ω.law j) (O_r j) (O_r j ω) * K_om j (X j ω) (D j ω))))
  rw [← hpos_eq]
  refine le_trans (le_of_eq (prob_congr (fun _ => rfl) fun ω => by simp only [E']; tauto))
    (hj₀ j hj)

/-- Canonical bijection splitting `SubLabels (downSubtree origin v)` into `(firstLabel v, DownRem v)`. -/
noncomputable def downBranchSplitEquiv {I : Type} [Fintype I] [DecidableEq I]
    (P : ConnectedPiece I) (origin v : I) (n : ℕ) :
    SubLabels P n (P.downSubtree origin v) ≃ Fin n × DownRem P origin v n where
  toFun w := (firstLabel P v (w ⟨v, P.self_mem_downSubtree origin v⟩), downBranchRemSub P origin v w)
  invFun p z :=
    if hz : z.1 = v then
      cast (by rw [hz]) ((splitFirstLabelEquiv P v n).symm (p.1, p.2.1))
    else p.2.2 ⟨z.1, Finset.mem_erase.mpr ⟨hz, z.2⟩⟩
  left_inv w := by
    funext ⟨z, hz⟩
    by_cases hzv : z = v
    · subst hzv
      simp only [↓reduceDIte, cast_eq]
      exact (splitFirstLabelEquiv P z n).left_inv _
    · simp [hzv, downBranchRemSub, restrictSubLabels]
  right_inv p := by
    rcases p with ⟨g, t, rest⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [↓reduceDIte, cast_eq]
      exact congrArg Prod.fst ((splitFirstLabelEquiv P v n).right_inv (g, t))
    · simp only [downBranchRemSub, ↓reduceDIte, cast_eq]
      exact congrArg Prod.snd ((splitFirstLabelEquiv P v n).right_inv (g, t))
    · funext ⟨z, hz⟩
      have hne : z ≠ v := (Finset.mem_erase.mp hz).1
      simp [downBranchRemSub, restrictSubLabels, hne]

/-- Exact downward branch marginal for `v ∈ P.children origin x` (`v ∈ B`, `K = stdLabelKernel`
on `downSubtree origin v`): `H.transP u vd * H.transP vd gd * downBranchRemLaw vd od`. -/
lemma marginal_compFullLaw_downBranch {I : Type} [Fintype I] [DecidableEq I] {n q : ℕ}
    (H : PrunedHost n) (S : ScoreSystem H q) (P : ConnectedPiece I) {origin x v : I}
    (hv : v ∈ P.children origin x) (hvB : P.isA v = false)
    {K : LabelKernels P n}
    (hK_v : ∀ z ∈ P.downSubtree origin v, K z = stdLabelKernel H S P z)
    (u vd gd : Fin n) (od : DownRem P origin v n) :
    marginal (fun ω_v : (P.downSubtree x v → Fin n) × SubLabels P n (P.downSubtree x v) =>
      H.transP u (ω_v.1 ⟨v, P.self_mem_downSubtree x v⟩) *
      compFullLaw H P x v K (ω_v.1 ⟨v, P.self_mem_downSubtree x v⟩) ω_v)
      (fun ω_v => (ω_v.1 ⟨v, P.self_mem_downSubtree x v⟩,
        firstLabel P v (ω_v.2 ⟨v, P.self_mem_downSubtree x v⟩),
        (tailLabel P v (ω_v.2 ⟨v, P.self_mem_downSubtree x v⟩),
         fun z : (P.downSubtree origin v).erase v =>
           ω_v.2 ⟨z.1, (P.downSubtree_reroot_child hv).symm ▸ Finset.mem_of_mem_erase z.2⟩)))
      (vd, gd, od) =
    H.transP u vd * H.transP vd gd * downBranchRemLaw H S P origin v vd od := by
  classical
  let wv : SubLabels P n (P.downSubtree origin v) := (downBranchSplitEquiv P origin v n).symm (gd, od)
  have hiff : ∀ ω_v : (P.downSubtree x v → Fin n) × SubLabels P n (P.downSubtree x v),
      (ω_v.1 ⟨v, P.self_mem_downSubtree x v⟩,
        firstLabel P v (ω_v.2 ⟨v, P.self_mem_downSubtree x v⟩),
        (tailLabel P v (ω_v.2 ⟨v, P.self_mem_downSubtree x v⟩),
         fun z : (P.downSubtree origin v).erase v =>
           ω_v.2 ⟨z.1, (P.downSubtree_reroot_child hv).symm ▸ Finset.mem_of_mem_erase z.2⟩)) = (vd, gd, od) ↔
      (ω_v.1 ⟨v, P.self_mem_downSubtree x v⟩,
        (fun z : P.downSubtree origin v =>
          ω_v.2 ⟨z.1, (P.downSubtree_reroot_child hv).symm ▸ z.2⟩)) = (vd, wv) := by
    intro ω_v
    constructor
    · intro h
      rcases Prod.mk.inj h with ⟨hvd, h2⟩
      refine Prod.ext hvd ?_
      apply (downBranchSplitEquiv P origin v n).injective
      rw [(downBranchSplitEquiv P origin v n).apply_symm_apply]
      exact h2
    · intro h
      rcases Prod.mk.inj h with ⟨hvd, hw⟩
      refine Prod.ext hvd ?_
      have h2 := congrArg (downBranchSplitEquiv P origin v n) hw
      rw [(downBranchSplitEquiv P origin v n).apply_symm_apply] at h2
      exact h2
  have hmarg_eq : marginal (fun ω_v : (P.downSubtree x v → Fin n) × SubLabels P n (P.downSubtree x v) =>
      H.transP u (ω_v.1 ⟨v, P.self_mem_downSubtree x v⟩) *
      compFullLaw H P x v K (ω_v.1 ⟨v, P.self_mem_downSubtree x v⟩) ω_v)
      (fun ω_v => (ω_v.1 ⟨v, P.self_mem_downSubtree x v⟩,
        firstLabel P v (ω_v.2 ⟨v, P.self_mem_downSubtree x v⟩),
        (tailLabel P v (ω_v.2 ⟨v, P.self_mem_downSubtree x v⟩),
         fun z : (P.downSubtree origin v).erase v =>
           ω_v.2 ⟨z.1, (P.downSubtree_reroot_child hv).symm ▸ Finset.mem_of_mem_erase z.2⟩)))
      (vd, gd, od) =
      marginal (fun ω_v : (P.downSubtree x v → Fin n) × SubLabels P n (P.downSubtree x v) =>
      H.transP u (ω_v.1 ⟨v, P.self_mem_downSubtree x v⟩) *
      compFullLaw H P x v K (ω_v.1 ⟨v, P.self_mem_downSubtree x v⟩) ω_v)
      (fun ω_v => (ω_v.1 ⟨v, P.self_mem_downSubtree x v⟩,
        (fun z : P.downSubtree origin v =>
          ω_v.2 ⟨z.1, (P.downSubtree_reroot_child hv).symm ▸ z.2⟩)))
      (vd, wv) := by
    unfold marginal
    refine Finset.sum_congr rfl fun ω_v _ => ?_
    by_cases h : (ω_v.1 ⟨v, P.self_mem_downSubtree x v⟩,
        (fun z : P.downSubtree origin v =>
          ω_v.2 ⟨z.1, (P.downSubtree_reroot_child hv).symm ▸ z.2⟩)) = (vd, wv)
    · simp [h, (hiff ω_v).mpr h]
    · simp [h, mt (hiff ω_v).mp h]
  rw [hmarg_eq, marginal_compFullLaw_child_firstImg_labels H P hv K u vd wv,
    subtreeL_congr_K H P origin v hK_v vd wv,
    subtreeL_eq_mul_prod_children H P origin (stdLabelKernel H S P) v vd wv]
  have hfirst : firstLabel P v (wv ⟨v, P.self_mem_downSubtree origin v⟩) = gd := by
    have := congrArg Prod.fst ((downBranchSplitEquiv P origin v n).apply_symm_apply (gd, od))
    exact this
  have htail : tailLabel P v (wv ⟨v, P.self_mem_downSubtree origin v⟩) = od.1 := by
    have := congrArg (fun p => p.2.1) ((downBranchSplitEquiv P origin v n).apply_symm_apply (gd, od))
    exact this
  have hrest : restrictSubLabels (Finset.erase_subset v _) wv = od.2 := by
    have := congrArg (fun p => p.2.2) ((downBranchSplitEquiv P origin v n).apply_symm_apply (gd, od))
    exact this
  have hKv : stdLabelKernel H S P v vd (wv ⟨v, P.self_mem_downSubtree origin v⟩) =
      H.transP vd gd * stdTailKernel H S P v vd od.1 := by
    unfold stdLabelKernel; simp only [hvB, Bool.false_eq_true, ↓reduceIte, hfirst, htail]
  rw [hKv]
  unfold downBranchRemLaw
  have hprod_eq :
      (∏ c : P.children origin v,
        subtreeK H P origin (stdLabelKernel H S P) c.1 vd
          (restrictSubLabels (P.downSubtree_child_ssubset c.2).subset wv)) =
      ∏ c : P.children origin v,
        subtreeK H P origin (stdLabelKernel H S P) c.1 vd
          (fun w => od.2 ⟨w.1, Finset.mem_erase.mpr ⟨by
            intro h0; have hw2 := w.2; rw [h0] at hw2
            exact P.self_notMem_biUnion_children_downSubtree origin v
              (Finset.mem_biUnion.mpr ⟨c.1, c.2, hw2⟩),
            (P.downSubtree_child_ssubset c.2).subset w.2⟩⟩) := by
    refine Finset.prod_congr rfl fun c _ => ?_
    congr 1; funext w
    rw [← hrest]; rfl
  rw [hprod_eq]; ring

/-- Upward branch remainder type `o_u` at a fork `x ∈ F` with `x ≠ u_F` (`v_u = parent origin x ∈ B`):
optional anchor (`none` if `u_F = origin`, `some c` if `u_F ≠ origin`), `tailLabel v_u`, and labels on
`(F ∩ P.downSubtree x v_u).erase v_u`. -/
abbrev UpRem {I : Type} [Fintype I] [DecidableEq I]
    (P : ConnectedPiece I) (origin u_F x : I) (n : ℕ) :=
  Option (Fin n) × (Fin (P.r (P.parent origin x) - 1) → Fin n) ×
    SubLabels P n ((P.downSubtree origin u_F ∩ P.downSubtree x (P.parent origin x)).erase (P.parent origin x))

/-- Base configuration of the upward component `P.downSubtree x (P.parent origin x)` with
`firstLabel (P.parent origin x)` stripped off. -/
abbrev UpBase {I : Type} [Fintype I] [DecidableEq I]
    (P : ConnectedPiece I) (origin x : I) (n : ℕ) :=
  (P.downSubtree x (P.parent origin x) → Fin n) ×
  (Fin (P.r (P.parent origin x) - 1) → Fin n) ×
  SubLabels P n ((P.downSubtree x (P.parent origin x)).erase (P.parent origin x))

/-- Canonical bijection splitting an upward component pair `ω_u` into `(firstLabel v_u, UpBase)`. -/
noncomputable def splitUpFirstLabelEquiv {I : Type} [Fintype I] [DecidableEq I]
    (P : ConnectedPiece I) (origin x : I) (n : ℕ) :
    ((P.downSubtree x (P.parent origin x) → Fin n) ×
      SubLabels P n (P.downSubtree x (P.parent origin x))) ≃
    Fin n × UpBase P origin x n where
  toFun ω_u :=
    (firstLabel P (P.parent origin x) (ω_u.2 ⟨P.parent origin x, P.self_mem_downSubtree x _⟩),
     (ω_u.1,
      tailLabel P (P.parent origin x) (ω_u.2 ⟨P.parent origin x, P.self_mem_downSubtree x _⟩),
      restrictSubLabels (Finset.erase_subset _ _) ω_u.2))
  invFun p :=
    (p.2.1, fun z =>
      if hz : z.1 = P.parent origin x then
        cast (by rw [hz]) ((splitFirstLabelEquiv P (P.parent origin x) n).symm (p.1, p.2.2.1))
      else p.2.2.2 ⟨z.1, Finset.mem_erase.mpr ⟨hz, z.2⟩⟩)
  left_inv ω_u := by
    refine Prod.ext rfl ?_
    funext ⟨z, hz⟩
    by_cases hzv : z = P.parent origin x
    · subst hzv
      simp only [↓reduceDIte, cast_eq]
      exact (splitFirstLabelEquiv P (P.parent origin x) n).left_inv _
    · simp [hzv, restrictSubLabels]
  right_inv p := by
    rcases p with ⟨g, x_u, t, rest⟩
    refine Prod.ext ?_ (Prod.ext rfl (Prod.ext ?_ ?_))
    · simp only [↓reduceDIte, cast_eq]
      exact congrArg Prod.fst ((splitFirstLabelEquiv P (P.parent origin x) n).right_inv (g, t))
    · simp only [↓reduceDIte, cast_eq]
      exact congrArg Prod.snd ((splitFirstLabelEquiv P (P.parent origin x) n).right_inv (g, t))
    · funext ⟨z, hz⟩
      have hne : z ≠ P.parent origin x := (Finset.mem_erase.mp hz).1
      simp [restrictSubLabels, hne]

/-- Extract `UpRem` from `UpBase`. -/
noncomputable def upRemOfBase {I : Type} [Fintype I] [DecidableEq I]
    (P : ConnectedPiece I) (origin u_F x : I)
    (hxo : x ≠ origin) (hxF : x ∈ P.downSubtree origin u_F) {n : ℕ}
    (b : UpBase P origin x n) : UpRem P origin u_F x n :=
  (if hu : u_F = origin then none
   else some (b.1 ⟨P.parent origin u_F, by
     rw [P.downSubtree_reroot_parent hxo]
     exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm =>
       parent_notMem_downSubtree_self P hu (downSubtree_subset_of_mem P hxF hm)⟩⟩),
   b.2.1,
   fun z => b.2.2 ⟨z.1, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp z.2).1,
     (Finset.mem_inter.mp (Finset.mem_of_mem_erase z.2)).2⟩⟩)

/-- Extract `UpRem` from a full outcome `(x_I, f_I)`. -/
noncomputable def upBranchRemOf {I : Type} [Fintype I] [DecidableEq I]
    (P : ConnectedPiece I) (origin u_F x : I) {n : ℕ}
    (ω : (I → Fin n) × AllLabels P n) : UpRem P origin u_F x n :=
  (if u_F = origin then none else some (ω.1 (P.parent origin u_F)),
   tailLabel P (P.parent origin x) (ω.2 (P.parent origin x)),
   restrictLabels ((P.downSubtree origin u_F ∩ P.downSubtree x (P.parent origin x)).erase (P.parent origin x)) ω.2)

/-- Base weight on `UpBase` (obtained by stripping `H.transP vu (firstLabel v_u)` from
`compFullLaw H P x v_u K vu`). -/
noncomputable def upRemBaseWeight {I : Type} [Fintype I] [DecidableEq I] {n q : ℕ}
    (H : PrunedHost n) (S : ScoreSystem H q) (P : ConnectedPiece I) (origin x : I)
    (K : LabelKernels P n) (vu : Fin n) (b : UpBase P origin x n) : ℝ :=
  if b.1 ⟨P.parent origin x, P.self_mem_downSubtree x (P.parent origin x)⟩ = vu then
    (∏ z : { z : I // z ∈ (P.downSubtree x (P.parent origin x)).erase (P.parent origin x) },
      H.transP (b.1 ⟨P.parent x z.1, P.parent_mem_downSubtree_of_mem_erase x (P.parent origin x) z.2⟩)
               (b.1 ⟨z.1, Finset.mem_of_mem_erase z.2⟩)) *
    (stdTailKernel H S P (P.parent origin x) vu b.2.1 *
      ∏ z : { z : I // z ∈ (P.downSubtree x (P.parent origin x)).erase (P.parent origin x) },
        K z.1 (b.1 ⟨z.1, Finset.mem_of_mem_erase z.2⟩) (b.2.2 z))
  else 0

lemma compFullLaw_eq_transP_mul_upRemBaseWeight {I : Type} [Fintype I] [DecidableEq I] {n q : ℕ}
    (H : PrunedHost n) (S : ScoreSystem H q) (P : ConnectedPiece I) (origin x : I)
    {K : LabelKernels P n} (hvB : P.isA (P.parent origin x) = false)
    (hKv : K (P.parent origin x) = stdLabelKernel H S P (P.parent origin x))
    (vu : Fin n)
    (ω_u : (P.downSubtree x (P.parent origin x) → Fin n) ×
      SubLabels P n (P.downSubtree x (P.parent origin x))) :
    compFullLaw H P x (P.parent origin x) K vu ω_u =
      H.transP vu (splitUpFirstLabelEquiv P origin x n ω_u).1 *
      upRemBaseWeight H S P origin x K vu (splitUpFirstLabelEquiv P origin x n ω_u).2 := by
  unfold compFullLaw upRemBaseWeight
  dsimp only [splitUpFirstLabelEquiv, Equiv.coe_fn_mk, restrictSubLabels]
  by_cases hroot : ω_u.1 ⟨P.parent origin x, P.self_mem_downSubtree x (P.parent origin x)⟩ = vu
  · simp only [hroot, ↓reduceIte]
    have hlab : (∏ z : P.downSubtree x (P.parent origin x), K z.1 (ω_u.1 z) (ω_u.2 z)) =
        K (P.parent origin x) vu (ω_u.2 ⟨P.parent origin x, P.self_mem_downSubtree x (P.parent origin x)⟩) *
        ∏ z : { z : I // z ∈ (P.downSubtree x (P.parent origin x)).erase (P.parent origin x) },
          K z.1 (ω_u.1 ⟨z.1, Finset.mem_of_mem_erase z.2⟩) (ω_u.2 ⟨z.1, Finset.mem_of_mem_erase z.2⟩) := by
      let g : I → ℝ := fun z =>
        if hz : z ∈ P.downSubtree x (P.parent origin x) then K z (ω_u.1 ⟨z, hz⟩) (ω_u.2 ⟨z, hz⟩) else 1
      have h1 : (∏ z : P.downSubtree x (P.parent origin x), K z.1 (ω_u.1 z) (ω_u.2 z)) =
          ∏ z ∈ P.downSubtree x (P.parent origin x), g z := by
        rw [← Finset.prod_coe_sort (P.downSubtree x (P.parent origin x)) g]
        exact Finset.prod_congr rfl fun z _ => by simp [g, z.2]
      rw [h1, ← Finset.mul_prod_erase (P.downSubtree x (P.parent origin x)) g
        (P.self_mem_downSubtree x (P.parent origin x))]
      have hgv : g (P.parent origin x) =
          K (P.parent origin x) vu (ω_u.2 ⟨P.parent origin x, P.self_mem_downSubtree x (P.parent origin x)⟩) := by
        simp [g, P.self_mem_downSubtree x (P.parent origin x), hroot]
      rw [hgv]
      congr 1
      rw [← Finset.prod_coe_sort ((P.downSubtree x (P.parent origin x)).erase (P.parent origin x)) g]
      exact Finset.prod_congr rfl fun z _ => by simp [g, Finset.mem_of_mem_erase z.2]
    rw [hlab, hKv]
    unfold stdLabelKernel
    simp only [hvB, Bool.false_eq_true, ↓reduceIte]
    ring
  · simp [hroot]

lemma upRemBaseWeight_isProb {I : Type} [Fintype I] [DecidableEq I] {n q : ℕ}
    (H : PrunedHost n) (S : ScoreSystem H q) (P : ConnectedPiece I) (origin x : I) (flip : Bool)
    {K : LabelKernels P n} (hK : IsValidKernels H P flip K)
    (hr : ∀ z, P.r z ≤ q)
    (hvB : P.isA (P.parent origin x) = false)
    (hKv : K (P.parent origin x) = stdLabelKernel H S P (P.parent origin x))
    {vu : Fin n} (hd : 0 < H.degH vu) (hs : H.hostG.side vu = P.hostSide flip (P.parent origin x)) :
    IsProb (upRemBaseWeight H S P origin x K vu) := by
  refine ⟨fun b => ?_, ?_⟩
  · unfold upRemBaseWeight
    split_ifs
    · exact mul_nonneg (Finset.prod_nonneg fun _ _ => H.transP_nonneg _ _)
        (mul_nonneg ((stdTailKernel_isProb H S P hr _ hd).1 _)
          (Finset.prod_nonneg fun _ _ => hK.1 _ _ _))
    · exact le_rfl
  · have hcomp := (compFullLaw_isProb H P x flip hK (P.parent origin x) vu hd hs).2
    have hsum : (∑ ω_u, compFullLaw H P x (P.parent origin x) K vu ω_u) =
        (∑ g : Fin n, H.transP vu g) * (∑ b : UpBase P origin x n, upRemBaseWeight H S P origin x K vu b) := by
      rw [Fintype.sum_equiv (splitUpFirstLabelEquiv P origin x n) _
        (fun p : Fin n × UpBase P origin x n => H.transP vu p.1 * upRemBaseWeight H S P origin x K vu p.2)
        (fun ω_u => compFullLaw_eq_transP_mul_upRemBaseWeight H S P origin x hvB hKv vu ω_u),
        Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hsum, (H.transP_isProb_of_degH_pos hd).2, one_mul] at hcomp
    exact hcomp

/-- Unrestricted conditional law `L_u(v_u, o_u)` of the upward branch remainder `o_u` given
`X_{v_u} = v_u` (`powers.tex`, §§6.4, 8.3). -/
noncomputable def upBranchRemLaw {I : Type} [Fintype I] [DecidableEq I] {n q : ℕ}
    (H : PrunedHost n) (S : ScoreSystem H q) (P : ConnectedPiece I) (origin u_F x : I)
    (hxo : x ≠ origin) (hxF : x ∈ P.downSubtree origin u_F)
    (K : LabelKernels P n) (vu : Fin n) (ou : UpRem P origin u_F x n) : ℝ :=
  marginal (upRemBaseWeight H S P origin x K vu) (upRemOfBase P origin u_F x hxo hxF) ou

lemma upBranchRemLaw_isProb {I : Type} [Fintype I] [DecidableEq I] {n q : ℕ}
    (H : PrunedHost n) (S : ScoreSystem H q) (P : ConnectedPiece I) (origin u_F x : I) (flip : Bool)
    (hxo : x ≠ origin) (hxF : x ∈ P.downSubtree origin u_F)
    {K : LabelKernels P n} (hK : IsValidKernels H P flip K)
    (hr : ∀ z, P.r z ≤ q)
    (hvB : P.isA (P.parent origin x) = false)
    (hKv : K (P.parent origin x) = stdLabelKernel H S P (P.parent origin x))
    {vu : Fin n} (hd : 0 < H.degH vu) (hs : H.hostG.side vu = P.hostSide flip (P.parent origin x)) :
    IsProb (upBranchRemLaw H S P origin u_F x hxo hxF K vu) :=
  (upRemBaseWeight_isProb H S P origin x flip hK hr hvB hKv hd hs).marginal _

/-- Exact upward branch marginal: `H.transP u vu * H.transP vu gu * upBranchRemLaw vu ou`. -/
lemma marginal_compFullLaw_upBranch {I : Type} [Fintype I] [DecidableEq I] {n q : ℕ}
    (H : PrunedHost n) (S : ScoreSystem H q) (P : ConnectedPiece I) (origin u_F x : I)
    (hxo : x ≠ origin) (hxF : x ∈ P.downSubtree origin u_F)
    {K : LabelKernels P n}
    (hvB : P.isA (P.parent origin x) = false)
    (hKv : K (P.parent origin x) = stdLabelKernel H S P (P.parent origin x))
    (u vu gu : Fin n) (ou : UpRem P origin u_F x n) :
    marginal (fun ω_u : (P.downSubtree x (P.parent origin x) → Fin n) ×
        SubLabels P n (P.downSubtree x (P.parent origin x)) =>
      H.transP u (ω_u.1 ⟨P.parent origin x, P.self_mem_downSubtree x _⟩) *
      compFullLaw H P x (P.parent origin x) K (ω_u.1 ⟨P.parent origin x, P.self_mem_downSubtree x _⟩) ω_u)
      (fun ω_u => (ω_u.1 ⟨P.parent origin x, P.self_mem_downSubtree x _⟩,
        (splitUpFirstLabelEquiv P origin x n ω_u).1,
        upRemOfBase P origin u_F x hxo hxF (splitUpFirstLabelEquiv P origin x n ω_u).2))
      (vu, gu, ou) =
    H.transP u vu * H.transP vu gu * upBranchRemLaw H S P origin u_F x hxo hxF K vu ou := by
  classical
  unfold marginal upBranchRemLaw
  rw [Fintype.sum_equiv (splitUpFirstLabelEquiv P origin x n) _
    (fun p : Fin n × UpBase P origin x n =>
      if (p.2.1 ⟨P.parent origin x, P.self_mem_downSubtree x _⟩, p.1,
          upRemOfBase P origin u_F x hxo hxF p.2) = (vu, gu, ou) then
        H.transP u (p.2.1 ⟨P.parent origin x, P.self_mem_downSubtree x _⟩) *
          (H.transP (p.2.1 ⟨P.parent origin x, P.self_mem_downSubtree x _⟩) p.1 *
            upRemBaseWeight H S P origin x K (p.2.1 ⟨P.parent origin x, P.self_mem_downSubtree x _⟩) p.2)
      else 0) (fun ω_u => by
    have h21 : (splitUpFirstLabelEquiv P origin x n ω_u).2.1 = ω_u.1 := rfl
    dsimp only
    rw [h21]
    by_cases h : (ω_u.1 ⟨P.parent origin x, P.self_mem_downSubtree x _⟩,
        (splitUpFirstLabelEquiv P origin x n ω_u).1,
        upRemOfBase P origin u_F x hxo hxF (splitUpFirstLabelEquiv P origin x n ω_u).2) = (vu, gu, ou)
    · simp only [h, ↓reduceIte]
      rw [compFullLaw_eq_transP_mul_upRemBaseWeight H S P origin x hvB hKv]
    · simp only [h, ↓reduceIte])]
  rw [Fintype.sum_prod_type]
  have houter : ∀ g : Fin n,
      (∑ b : UpBase P origin x n,
        if (b.1 ⟨P.parent origin x, P.self_mem_downSubtree x _⟩, g,
            upRemOfBase P origin u_F x hxo hxF b) = (vu, gu, ou) then
          H.transP u (b.1 ⟨P.parent origin x, P.self_mem_downSubtree x _⟩) *
            (H.transP (b.1 ⟨P.parent origin x, P.self_mem_downSubtree x _⟩) g *
              upRemBaseWeight H S P origin x K (b.1 ⟨P.parent origin x, P.self_mem_downSubtree x _⟩) b)
        else 0) =
      if g = gu then
        H.transP u vu * H.transP vu gu *
          ∑ b : UpBase P origin x n,
            if upRemOfBase P origin u_F x hxo hxF b = ou then upRemBaseWeight H S P origin x K vu b else 0
      else 0 := by
    intro g
    by_cases hg : g = gu
    · subst hg
      simp only [↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hbu : b.1 ⟨P.parent origin x, P.self_mem_downSubtree x _⟩ = vu
      · by_cases hou : upRemOfBase P origin u_F x hxo hxF b = ou
        · simp only [hbu, hou, ↓reduceIte]; ring
        · simp [hou]
      · have hw0 : upRemBaseWeight H S P origin x K vu b = 0 := by
          unfold upRemBaseWeight; simp [hbu]
        simp [hbu, hw0]
    · simp only [hg, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ => ?_
      have hne : (b.1 ⟨P.parent origin x, P.self_mem_downSubtree x _⟩, g,
          upRemOfBase P origin u_F x hxo hxF b) ≠ (vu, gu, ou) :=
        fun h => hg (Prod.mk.inj (Prod.mk.inj h).2).1
      simp [hne]
  simp_rw [houter]
  rw [Finset.sum_ite_eq' Finset.univ gu]
  simp only [Finset.mem_univ, ↓reduceIte]
  unfold marginal
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hou : upRemOfBase P origin u_F x hxo hxF b = ou <;> simp [hou]

/-- Bundled discrete geometry of a fork `x ∈ V ⊆ F = P.downSubtree origin u_F` (`powers.tex`,
§§6.3–6.5, 7, 8): selected children `sel : Fin m`, omitted children `om : Fin k_om`, retained
downward children `kd : Fin k_d`, upward indicator `k_u ∈ {0, 1}`, and anchor indicator `e ∈ {0, 1}`. -/
structure ForkData {I : Type} [Fintype I] [DecidableEq I]
    (P : ConnectedPiece I) (origin u_F : I) (q : ℕ) where
  x : I
  hxF : x ∈ P.downSubtree origin u_F
  hxA : P.isA x = true
  hr_lt : P.r x < q
  m : ℕ
  k_om : ℕ
  k_d : ℕ
  I_sel : Finset I
  I_om : Finset I
  I_kd : Finset I
  hdisj_so : Disjoint I_sel I_om
  hdisj_sk : Disjoint I_sel I_kd
  hdisj_ok : Disjoint I_om I_kd
  hunion : I_sel ∪ I_om ∪ I_kd = P.children origin x
  sel : Fin m ≃ I_sel
  om : Fin k_om ≃ I_om
  kd : Fin k_d ≃ I_kd
  hm_pos : 1 ≤ m
  hfork_le : P.r x + (if x = u_F ∧ u_F ≠ origin then 1 else 0) + m ≤ q
  hfork_ge : 2 ≤ m + (if x = u_F ∧ u_F ≠ origin then 1 else 0)

namespace ForkData

variable {I : Type} [Fintype I] [DecidableEq I] {P : ConnectedPiece I} {origin u_F : I} {q : ℕ}
variable (fk : ForkData P origin u_F q)

def e : ℕ := if fk.x = u_F ∧ u_F ≠ origin then 1 else 0

def k_u : ℕ := if fk.x = u_F then 0 else 1

def r0 : ℕ := P.r fk.x + fk.e

lemma e_le_one : fk.e ≤ 1 := by unfold e; split_ifs <;> omega

lemma k_u_le_one : fk.k_u ≤ 1 := by unfold k_u; split_ifs <;> omega

lemma k_u_add_e_le_one : fk.k_u + fk.e ≤ 1 := by
  unfold k_u e; by_cases hx : fk.x = u_F <;> by_cases hu : u_F = origin <;> simp [hx, hu]; split_ifs <;> omega

lemma r0_add_m_le : fk.r0 + fk.m ≤ q := fk.hfork_le

lemma sel_mem_children (i : Fin fk.m) : (fk.sel i).1 ∈ P.children origin fk.x := by
  rw [← fk.hunion]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (fk.sel i).2)

lemma om_mem_children (i : Fin fk.k_om) : (fk.om i).1 ∈ P.children origin fk.x := by
  rw [← fk.hunion]; exact Finset.mem_union_left _ (Finset.mem_union_right _ (fk.om i).2)

lemma kd_mem_children (i : Fin fk.k_d) : (fk.kd i).1 ∈ P.children origin fk.x := by
  rw [← fk.hunion]; exact Finset.mem_union_right _ (fk.kd i).2

lemma child_isB {c : I} (hc : c ∈ P.children origin fk.x) : P.isA c = false := by
  have hadj := ((P.mem_children_iff origin fk.x c).mp hc).1
  have hne := P.proper hadj
  rw [fk.hxA] at hne
  cases h : P.isA c <;> simp_all

lemma x_ne_origin_of_ku (h : fk.k_u = 1) : fk.x ≠ origin := by
  have hne : fk.x ≠ u_F := by
    unfold k_u at h; by_cases hx : fk.x = u_F <;> simp [hx] at h; exact hx
  intro h0
  have hxF := fk.hxF
  rw [h0, P.mem_downSubtree_iff] at hxF
  unfold ConnectedPiece.IsDescendant at hxF
  rw [SimpleGraph.dist_self] at hxF
  exact hne (h0.trans ((P.dist_eq_zero_iff origin u_F).mp (by omega)))

lemma x_ne_uF_of_ku (h : fk.k_u = 1) : fk.x ≠ u_F := by
  unfold k_u at h; by_cases hx : fk.x = u_F <;> simp [hx] at h; exact hx

lemma x_ne_origin_of_fin_ku (i : Fin fk.k_u) : fk.x ≠ origin :=
  fk.x_ne_origin_of_ku (by have := i.2; have := fk.k_u_le_one; omega)

lemma parent_isB (hxo : fk.x ≠ origin) : P.isA (P.parent origin fk.x) = false := by
  have hadj := (P.isParent_parent origin hxo).1
  have hne := P.proper hadj
  rw [fk.hxA] at hne
  cases h : P.isA (P.parent origin fk.x) <;> simp_all

lemma parent_eq_of_e (he : fk.e = 1) : fk.x = u_F ∧ u_F ≠ origin := by
  unfold e at he; by_cases h : fk.x = u_F ∧ u_F ≠ origin <;> simp [h] at he; exact h

lemma downSubtree_child_subset_F {c : I} (hc : c ∈ P.children origin fk.x) :
    P.downSubtree origin c ⊆ P.downSubtree origin u_F :=
  Finset.Subset.trans (P.downSubtree_child_ssubset hc).subset (downSubtree_subset_of_mem P fk.hxF)

/-- Direct ordinary steps `D_dir : Fin r0 → Fin n` from `x` (`f_x`, plus anchor `c` at last slot if `e = 1`). -/
noncomputable def dirSteps {n : ℕ} (ω : (I → Fin n) × AllLabels P n) : Fin fk.r0 → Fin n :=
  fun i => if hi : i.1 < P.r fk.x then ω.2 fk.x ⟨i.1, hi⟩ else ω.1 (P.parent origin u_F)

/-- Selected child walk images `Y_sel : Fin m → Fin n`. -/
def selImgs {n : ℕ} (ω : (I → Fin n) × AllLabels P n) : Fin fk.m → Fin n :=
  fun i => ω.1 (fk.sel i).1

/-- Retained downward branch observable `i ↦ (firstLabel, downBranchRem)`. -/
noncomputable def kdObs {n : ℕ} (ω : (I → Fin n) × AllLabels P n) :
    ∀ i : Fin fk.k_d, Fin n × DownRem P origin (fk.kd i).1 n :=
  fun i => (firstLabel P (fk.kd i).1 (ω.2 (fk.kd i).1), downBranchRem P origin (fk.kd i).1 ω.2)

/-- Upward branch observable `i ↦ (firstLabel v_u, upBranchRem)`. -/
noncomputable def kuObs {n : ℕ} (ω : (I → Fin n) × AllLabels P n) :
    ∀ _i : Fin fk.k_u, Fin n × UpRem P origin u_F fk.x n :=
  fun _ => (firstLabel P (P.parent origin fk.x) (ω.2 (P.parent origin fk.x)),
    upBranchRemOf P origin u_F fk.x ω)

/-- Omitted downward branch labels `i ↦ W_L`. -/
noncomputable def omObs {n : ℕ} (ω : (I → Fin n) × AllLabels P n) :
    ∀ i : Fin fk.k_om, SubLabels P n (P.downSubtree origin (fk.om i).1) :=
  fun i => restrictLabels (P.downSubtree origin (fk.om i).1) ω.2

/-- Selected downward branch labels `i ↦ W_{J_i}`. -/
noncomputable def selLabels {n : ℕ} (ω : (I → Fin n) × AllLabels P n) :
    ∀ i : Fin fk.m, SubLabels P n (P.downSubtree origin (fk.sel i).1) :=
  fun i => restrictLabels (P.downSubtree origin (fk.sel i).1) ω.2

/-- Reduced observation `O_r` (matching `InductionInputs.lemma_comparison`). -/
abbrev RedObs (n : ℕ) :=
  ((Fin fk.r0 → Fin n) ×
    (∀ i : Fin fk.k_d, Fin n × DownRem P origin (fk.kd i).1 n) ×
    (∀ _i : Fin fk.k_u, Fin n × UpRem P origin u_F fk.x n)) ×
  (Fin fk.m → Fin n)

/-- Base comparison space (without `Y_sel`), matching `μ` of `lemma_comparison`. -/
abbrev BaseObs (n : ℕ) :=
  (Fin fk.r0 → Fin n) ×
  (∀ i : Fin fk.k_d, Fin n × DownRem P origin (fk.kd i).1 n) ×
  (∀ _i : Fin fk.k_u, Fin n × UpRem P origin u_F fk.x n)

noncomputable def baseObsOf {n : ℕ} (ω : (I → Fin n) × AllLabels P n) : fk.BaseObs n :=
  (fk.dirSteps ω, fk.kdObs ω, fk.kuObs ω)

noncomputable def redObsOf {n : ℕ} (ω : (I → Fin n) × AllLabels P n) : fk.RedObs n :=
  (fk.baseObsOf ω, fk.selImgs ω)

/-- Full reinserted record `O_f = (O_r, omObs)`. -/
abbrev FullObs (n : ℕ) :=
  fk.RedObs n × (∀ i : Fin fk.k_om, SubLabels P n (P.downSubtree origin (fk.om i).1))

noncomputable def fullObsOf {n : ℕ} (ω : (I → Fin n) × AllLabels P n) : fk.FullObs n :=
  (fk.redObsOf ω, fk.omObs ω)

/-- Complete record space `(BaseObs, omObs, selLabels)` in exact bijection with
`Option (Fin n) × SubLabels P n (P.downSubtree origin u_F)`. -/
abbrev FullRecord (n : ℕ) :=
  fk.BaseObs n ×
  (∀ i : Fin fk.k_om, SubLabels P n (P.downSubtree origin (fk.om i).1)) ×
  (∀ i : Fin fk.m, SubLabels P n (P.downSubtree origin (fk.sel i).1))

/-- Partition of `F = P.downSubtree origin u_F` around the fork `x`: every `z ∈ F` is either `x`,
in `downSubtree origin c` for a unique child `c ∈ P.children origin x`, or (when `k_u = 1`) in
`F ∩ P.downSubtree x (P.parent origin x)`. -/
lemma mem_F_cases {z : I} (hz : z ∈ P.downSubtree origin u_F) :
    z = fk.x ∨
    (∃ c ∈ P.children origin fk.x, z ∈ P.downSubtree origin c) ∨
    (fk.k_u = 1 ∧ z ∈ P.downSubtree origin u_F ∩ P.downSubtree fk.x (P.parent origin fk.x)) := by
  by_cases hzx : z ∈ P.downSubtree origin fk.x
  · by_cases heq : z = fk.x
    · exact Or.inl heq
    · obtain ⟨c, hc, hzc⟩ := P.exists_child_of_mem_downSubtree_ne hzx heq
      exact Or.inr (Or.inl ⟨c, hc, hzc⟩)
  · right; right
    have hne_uF : fk.x ≠ u_F := fun h0 => hzx (h0.symm ▸ hz)
    have hku1 : fk.k_u = 1 := by unfold k_u; simp [hne_uF]
    refine ⟨hku1, Finset.mem_inter.mpr ⟨hz, ?_⟩⟩
    rw [P.downSubtree_reroot_parent (fk.x_ne_origin_of_ku hku1)]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzx⟩

noncomputable def fullRecordOf {n : ℕ} (ω : (I → Fin n) × AllLabels P n) : fk.FullRecord n :=
  (fk.baseObsOf ω, fk.omObs ω, fk.selLabels ω)

/-- Deterministic extraction of `fk.FullRecord n` from `Option (Fin n) × SubLabels F`. -/
noncomputable def toFullRecord (n : ℕ)
    (w : Option (Fin n) × SubLabels P n (P.downSubtree origin u_F)) : fk.FullRecord n :=
  (((fun i : Fin fk.r0 =>
      if hi : i.1 < P.r fk.x then w.2 ⟨fk.x, fk.hxF⟩ ⟨i.1, hi⟩
      else w.1.getD (w.2 ⟨fk.x, fk.hxF⟩ ⟨0, P.r_pos fk.x⟩)),
    fun i : Fin fk.k_d =>
      let c := (fk.kd i).1
      let hc := fk.kd_mem_children i
      let hsub := fk.downSubtree_child_subset_F hc
      (firstLabel P c (w.2 ⟨c, hsub (P.self_mem_downSubtree origin c)⟩),
       (tailLabel P c (w.2 ⟨c, hsub (P.self_mem_downSubtree origin c)⟩),
        restrictSubLabels (Finset.Subset.trans (Finset.erase_subset c _) hsub) w.2)),
    fun i : Fin fk.k_u =>
      let hku1 : fk.k_u = 1 := by have := i.2; have := fk.k_u_le_one; omega
      let hvF : P.parent origin fk.x ∈ P.downSubtree origin u_F :=
        P.parent_mem_downSubtree_of_mem_erase origin u_F
          (Finset.mem_erase.mpr ⟨fk.x_ne_uF_of_ku hku1, fk.hxF⟩)
      (firstLabel P (P.parent origin fk.x) (w.2 ⟨P.parent origin fk.x, hvF⟩),
       (w.1,
        tailLabel P (P.parent origin fk.x) (w.2 ⟨P.parent origin fk.x, hvF⟩),
        restrictSubLabels (Finset.Subset.trans (Finset.erase_subset _ _) Finset.inter_subset_left) w.2))),
   fun i : Fin fk.k_om =>
     restrictSubLabels (fk.downSubtree_child_subset_F (fk.om_mem_children i)) w.2,
   fun i : Fin fk.m =>
     restrictSubLabels (fk.downSubtree_child_subset_F (fk.sel_mem_children i)) w.2)

lemma toFullRecord_eq_fullRecordOf {n : ℕ} (ω : (I → Fin n) × AllLabels P n) :
    fk.toFullRecord n
      (if u_F = origin then none else some (ω.1 (P.parent origin u_F)),
       restrictLabels (P.downSubtree origin u_F) ω.2) = fk.fullRecordOf ω := by
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext ?_ ?_)
  · funext i
    dsimp only [toFullRecord, fullRecordOf, baseObsOf, dirSteps]
    by_cases hi : i.1 < P.r fk.x
    · simp only [hi, ↓reduceDIte]; rfl
    · simp only [hi, ↓reduceDIte]
      have he1 : fk.e = 1 := by
        have h1 : i.1 < P.r fk.x + fk.e := i.2
        have h2 : fk.e ≤ 1 := fk.e_le_one
        omega
      have huo : u_F ≠ origin := (fk.parent_eq_of_e he1).2
      simp [huo]
  · funext i; rfl
  · funext i; rfl
  · funext i; rfl
  · funext i; rfl

lemma mem_I_kd_of_mem_children {c : I} (hc : c ∈ P.children origin fk.x)
    (hcs : c ∉ fk.I_sel) (hco : c ∉ fk.I_om) : c ∈ fk.I_kd := by
  rw [← fk.hunion] at hc
  rcases Finset.mem_union.mp hc with h1 | h2
  · rcases Finset.mem_union.mp h1 with hs | ho
    · exact (hcs hs).elim
    · exact (hco ho).elim
  · exact h2

/-- Reconstruction of `SubLabels F` from `fk.FullRecord n` (using only `rec.1.1` on indices
`< P.r fk.x`, `rec.1.2.1`, `rec.1.2.2`, `rec.2.1`, `rec.2.2`). -/
noncomputable def labelsOfFullRecord (n : ℕ) (rec : fk.FullRecord n) :
    SubLabels P n (P.downSubtree origin u_F) := fun z =>
  if hzx : z.1 = fk.x then
    cast (by rw [hzx]) (fun i : Fin (P.r fk.x) =>
      rec.1.1 ⟨i.1, lt_of_lt_of_le i.2 (by unfold r0; omega)⟩)
  else if hdesc : z.1 ∈ P.downSubtree origin fk.x then
    let c := (P.exists_child_of_mem_downSubtree_ne hdesc hzx).choose
    have hc : c ∈ P.children origin fk.x :=
      (P.exists_child_of_mem_downSubtree_ne hdesc hzx).choose_spec.1
    have hzc : z.1 ∈ P.downSubtree origin c :=
      (P.exists_child_of_mem_downSubtree_ne hdesc hzx).choose_spec.2
    if hcs : c ∈ fk.I_sel then
      have hci : (fk.sel (fk.sel.symm ⟨c, hcs⟩)).1 = c :=
        congrArg Subtype.val (fk.sel.apply_symm_apply ⟨c, hcs⟩)
      rec.2.2 (fk.sel.symm ⟨c, hcs⟩) ⟨z.1, hci.symm ▸ hzc⟩
    else if hco : c ∈ fk.I_om then
      have hci : (fk.om (fk.om.symm ⟨c, hco⟩)).1 = c :=
        congrArg Subtype.val (fk.om.apply_symm_apply ⟨c, hco⟩)
      rec.2.1 (fk.om.symm ⟨c, hco⟩) ⟨z.1, hci.symm ▸ hzc⟩
    else
      have hck : c ∈ fk.I_kd := fk.mem_I_kd_of_mem_children hc hcs hco
      have hci : (fk.kd (fk.kd.symm ⟨c, hck⟩)).1 = c :=
        congrArg Subtype.val (fk.kd.apply_symm_apply ⟨c, hck⟩)
      (downBranchSplitEquiv P origin (fk.kd (fk.kd.symm ⟨c, hck⟩)).1 n).symm
        (rec.1.2.1 (fk.kd.symm ⟨c, hck⟩)) ⟨z.1, hci.symm ▸ hzc⟩
  else
    have hne_uF : fk.x ≠ u_F := fun h0 => hdesc (h0.symm ▸ z.2)
    have hku1 : 0 < fk.k_u := by unfold k_u; simp [hne_uF]
    let urec := rec.1.2.2 ⟨0, hku1⟩
    if hzv : z.1 = P.parent origin fk.x then
      cast (by rw [hzv]) ((splitFirstLabelEquiv P (P.parent origin fk.x) n).symm (urec.1, urec.2.2.1))
    else
      have hz_up : z.1 ∈ P.downSubtree fk.x (P.parent origin fk.x) := by
        rw [P.downSubtree_reroot_parent (fk.x_ne_origin_of_ku (by have := fk.k_u_le_one; omega))]
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hdesc⟩
      urec.2.2.2 ⟨z.1, Finset.mem_erase.mpr ⟨hzv, Finset.mem_inter.mpr ⟨z.2, hz_up⟩⟩⟩

/-- Reconstruction of `Option (Fin n) × SubLabels F` from `fk.FullRecord n`. -/
noncomputable def ofFullRecord (n : ℕ) (rec : fk.FullRecord n) :
    Option (Fin n) × SubLabels P n (P.downSubtree origin u_F) :=
  (if hu : u_F = origin then none
   else if hxe : fk.x = u_F then
     have hlt : P.r fk.x < fk.r0 := by unfold r0 e; simp [hxe, hu]
     some (rec.1.1 ⟨P.r fk.x, hlt⟩)
   else
     have hku1 : 0 < fk.k_u := by unfold k_u; simp [hxe]
     (rec.1.2.2 ⟨0, hku1⟩).2.1,
   fk.labelsOfFullRecord n rec)

lemma labelsOfFullRecord_fullRecordOf {n : ℕ} (ω : (I → Fin n) × AllLabels P n) :
    fk.labelsOfFullRecord n (fk.fullRecordOf ω) =
      restrictLabels (P.downSubtree origin u_F) ω.2 := by
  funext ⟨z, hz⟩
  unfold labelsOfFullRecord
  dsimp only
  by_cases hzx : z = fk.x
  · subst hzx
    simp only [↓reduceDIte, cast_eq]
    funext i
    dsimp only [fullRecordOf, baseObsOf, dirSteps]
    simp only [i.2, ↓reduceDIte]
    rfl
  · simp only [hzx, ↓reduceDIte]
    by_cases hdesc : z ∈ P.downSubtree origin fk.x
    · simp only [hdesc, ↓reduceDIte]
      split_ifs with hcs hco
      · rfl
      · rfl
      · set c := (P.exists_child_of_mem_downSubtree_ne hdesc hzx).choose
        have hck : c ∈ fk.I_kd := fk.mem_I_kd_of_mem_children
          (P.exists_child_of_mem_downSubtree_ne hdesc hzx).choose_spec.1 hcs hco
        set i := fk.kd.symm ⟨c, hck⟩
        change (downBranchSplitEquiv P origin (fk.kd i).1 n).symm
          ((downBranchSplitEquiv P origin (fk.kd i).1 n)
            (restrictLabels (P.downSubtree origin (fk.kd i).1) ω.2)) _ = _
        rw [Equiv.symm_apply_apply]
        rfl
    · simp only [hdesc, ↓reduceDIte]
      by_cases hzv : z = P.parent origin fk.x
      · subst hzv
        simp only [↓reduceDIte, cast_eq]
        exact (splitFirstLabelEquiv P (P.parent origin fk.x) n).left_inv _
      · simp only [hzv, ↓reduceDIte]; rfl

lemma ofFullRecord_fullRecordOf {n : ℕ} (ω : (I → Fin n) × AllLabels P n) :
    fk.ofFullRecord n (fk.fullRecordOf ω) =
      (if u_F = origin then none else some (ω.1 (P.parent origin u_F)),
       restrictLabels (P.downSubtree origin u_F) ω.2) := by
  refine Prod.ext ?_ (fk.labelsOfFullRecord_fullRecordOf ω)
  dsimp only [ofFullRecord]
  by_cases hu : u_F = origin
  · simp [hu]
  · simp only [hu, ↓reduceDIte, ↓reduceIte]
    by_cases hxe : fk.x = u_F
    · rw [dite_eq_left hxe]
      dsimp only [fullRecordOf, baseObsOf, dirSteps]
      simp
    · rw [dite_eq_right hxe]
      dsimp only [fullRecordOf, baseObsOf, kuObs, upBranchRemOf]
      simp [hu]

/-- Master fork rerooting factorization (`powers.tex`, §§6.4–6.5): for ANY valid `K` agreeing with
`stdLabelKernel` on `P.downSubtree origin fk.x` and at `P.parent origin fk.x` (when `k_u = 1`),
the full joint marginal of `(X_x, D_dir, Y_sel, (v_d, g_d, o_d), (v_u, g_u, o_u), omObs, selLabels)`
under `jointExpLaw K` factors into the exact product of `ν(X_x)`, direct `transP` steps, selected
`transP * L_{J_i}`, retained downward `transP * transP * downBranchRemLaw`, upward
`transP * transP * upBranchRemLaw`, and omitted `subtreeK`. -/
theorem marginal_jointExpLaw_fork_decomp {n : ℕ} (H : PrunedHost n) (S : ScoreSystem H q)
    (flip : Bool) {K : LabelKernels P n} (hK : IsValidKernels H P flip K)
    (hK_down : ∀ z ∈ P.downSubtree origin fk.x, K z = stdLabelKernel H S P z)
    (hK_par : fk.k_u = 1 → K (P.parent origin fk.x) = stdLabelKernel H S P (P.parent origin fk.x))
    (x_img : Fin n)
    (d : Fin fk.r0 → Fin n)
    (y : Fin fk.m → Fin n)
    (vd gd : Fin fk.k_d → Fin n)
    (od : ∀ i : Fin fk.k_d, DownRem P origin (fk.kd i).1 n)
    (vu gu : Fin fk.k_u → Fin n)
    (ou : ∀ _i : Fin fk.k_u, UpRem P origin u_F fk.x n)
    (w_om : ∀ i : Fin fk.k_om, SubLabels P n (P.downSubtree origin (fk.om i).1))
    (w_sel : ∀ i : Fin fk.m, SubLabels P n (P.downSubtree origin (fk.sel i).1)) :
    marginal (jointExpLaw H P origin flip K)
      (fun ω => (ω.1 fk.x, fk.dirSteps ω, fk.selImgs ω,
        (fun i : Fin fk.k_d => (ω.1 (fk.kd i).1, (fk.kdObs ω i).1, (fk.kdObs ω i).2)),
        (fun i : Fin fk.k_u => (ω.1 (P.parent origin fk.x), (fk.kuObs ω i).1, (fk.kuObs ω i).2)),
        fk.omObs ω, fk.selLabels ω))
      (x_img, d, y, (fun i => (vd i, gd i, od i)), (fun i => (vu i, gu i, ou i)), w_om, w_sel) =
    H.nuClass (P.hostSide flip fk.x) x_img *
      (∏ a : Fin fk.r0, H.transP x_img (d a)) *
      (∏ a : Fin fk.m, H.transP x_img (y a)) *
      (∏ i : Fin fk.k_d, H.transP x_img (vd i) * H.transP (vd i) (gd i) *
        downBranchRemLaw H S P origin (fk.kd i).1 (vd i) (od i)) *
      (∏ i : Fin fk.k_u, H.transP x_img (vu i) * H.transP (vu i) (gu i) *
        upBranchRemLaw H S P origin u_F fk.x (fk.x_ne_origin_of_fin_ku i) fk.hxF K (vu i) (ou i)) *
      (∏ i : Fin fk.k_om, subtreeK H P origin K (fk.om i).1 x_img (w_om i)) *
      (∏ i : Fin fk.m, subtreeL H P origin K (fk.sel i).1 (y i) (w_sel i)) := by
  classical
  -- Transport helpers avoiding dependent elimination on projections.
  have hfirst_tr : ∀ {a b : I} (hab : a = b) (f : AllLabels P n),
      firstLabel P a (f a) = firstLabel P b (f b) := by rintro a _ rfl _; rfl
  have htail_tr : ∀ {a b : I} (hab : a = b) (f : AllLabels P n),
      tailLabel P b (f b) = (cast (by rw [hab]) (tailLabel P a (f a)) : Fin (P.r b - 1) → Fin n) := by
    rintro a _ rfl _; rfl
  have hsubL_tr : ∀ {a b : I} (hab : a = b) (y_val : Fin n)
      (w : SubLabels P n (P.downSubtree origin a)),
      subtreeL H P origin K b y_val (fun z => w ⟨z.1, hab.symm ▸ z.2⟩) =
        subtreeL H P origin K a y_val w := by rintro a _ rfl _ _; rfl
  have hsubK_tr : ∀ {a b : I} (hab : a = b) (x_val : Fin n)
      (w : SubLabels P n (P.downSubtree origin a)),
      subtreeK H P origin K b x_val (fun z => w ⟨z.1, hab.symm ▸ z.2⟩) =
        subtreeK H P origin K a x_val w := by rintro a _ rfl _ _; rfl
  have hdown_tr : ∀ {a b : I} (hab : a = b) (v_val : Fin n)
      (o : DownRem P origin a n),
      downBranchRemLaw H S P origin b v_val
        ((cast (by rw [hab]) o.1 : Fin (P.r b - 1) → Fin n),
         fun z => o.2 ⟨z.1, hab.symm ▸ z.2⟩) =
        downBranchRemLaw H S P origin a v_val o := by rintro a _ rfl _ _; rfl
  -- Classify each neighbour `v ∈ P.nbrs fk.x`.
  let β_v : P.nbrs fk.x → Type := fun v =>
    if v.1 ∈ fk.I_sel then Fin n × SubLabels P n (P.downSubtree origin v.1)
    else if v.1 ∈ fk.I_om then SubLabels P n (P.downSubtree origin v.1)
    else if v.1 ∈ fk.I_kd then Fin n × Fin n × DownRem P origin v.1 n
    else if fk.e = 1 then Fin n
    else if fk.k_u = 1 then Fin n × Fin n × UpRem P origin u_F fk.x n
    else Unit
  have hnot_ch_imp : ∀ v : P.nbrs fk.x, v.1 ∉ fk.I_sel → v.1 ∉ fk.I_om → v.1 ∉ fk.I_kd →
      fk.x ≠ origin ∧ v.1 = P.parent origin fk.x := by
    rintro ⟨vv, hvv⟩ hns hno hnk
    dsimp only at hns hno hnk ⊢
    have hnc : vv ∉ P.children origin fk.x := by
      rw [← fk.hunion]
      intro hm
      rcases Finset.mem_union.mp hm with h1 | h2
      · rcases Finset.mem_union.mp h1 with hs | ho
        · exact hns hs
        · exact hno ho
      · exact hnk h2
    by_cases hxo : fk.x = origin
    · exfalso; apply hnc; unfold ConnectedPiece.nbrs at hvv; rw [hxo] at hvv ⊢; exact hvv
    · refine ⟨hxo, ?_⟩
      rw [P.nbrs_eq_insert_parent_children hxo, Finset.mem_insert] at hvv
      exact hvv.resolve_right hnc
  let obs_v : ∀ v : P.nbrs fk.x,
      ((P.downSubtree fk.x v.1 → Fin n) × SubLabels P n (P.downSubtree fk.x v.1)) → β_v v :=
    fun v ω_v =>
      if hvs : v.1 ∈ fk.I_sel then
        have hch : v.1 ∈ P.children origin fk.x := by
          rw [← fk.hunion]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hvs)
        cast (by simp [β_v, hvs])
          (ω_v.1 ⟨v.1, P.self_mem_downSubtree fk.x v.1⟩,
           (fun z : P.downSubtree origin v.1 => ω_v.2 ⟨z.1, (P.downSubtree_reroot_child hch).symm ▸ z.2⟩))
      else if hvo : v.1 ∈ fk.I_om then
        have hch : v.1 ∈ P.children origin fk.x := by
          rw [← fk.hunion]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hvo)
        cast (by simp [β_v, hvs, hvo])
          (fun z : P.downSubtree origin v.1 => ω_v.2 ⟨z.1, (P.downSubtree_reroot_child hch).symm ▸ z.2⟩)
      else if hvk : v.1 ∈ fk.I_kd then
        have hch : v.1 ∈ P.children origin fk.x := by
          rw [← fk.hunion]; exact Finset.mem_union_right _ hvk
        cast (by simp [β_v, hvs, hvo, hvk])
          (ω_v.1 ⟨v.1, P.self_mem_downSubtree fk.x v.1⟩,
           firstLabel P v.1 (ω_v.2 ⟨v.1, P.self_mem_downSubtree fk.x v.1⟩),
           (tailLabel P v.1 (ω_v.2 ⟨v.1, P.self_mem_downSubtree fk.x v.1⟩),
            fun z : (P.downSubtree origin v.1).erase v.1 =>
              ω_v.2 ⟨z.1, (P.downSubtree_reroot_child hch).symm ▸ Finset.mem_of_mem_erase z.2⟩))
      else if he1 : fk.e = 1 then
        cast (by simp [β_v, hvs, hvo, hvk, he1]) (ω_v.1 ⟨v.1, P.self_mem_downSubtree fk.x v.1⟩)
      else if hku1 : fk.k_u = 1 then
        have hvp := hnot_ch_imp v hvs hvo hvk
        let ω_u : (P.downSubtree fk.x (P.parent origin fk.x) → Fin n) ×
            SubLabels P n (P.downSubtree fk.x (P.parent origin fk.x)) :=
          (fun z => ω_v.1 ⟨z.1, hvp.2.symm ▸ z.2⟩, fun z => ω_v.2 ⟨z.1, hvp.2.symm ▸ z.2⟩)
        cast (by simp [β_v, hvs, hvo, hvk, he1, hku1])
          (ω_u.1 ⟨P.parent origin fk.x, P.self_mem_downSubtree fk.x _⟩,
           (splitUpFirstLabelEquiv P origin fk.x n ω_u).1,
           upRemOfBase P origin u_F fk.x hvp.1 fk.hxF (splitUpFirstLabelEquiv P origin fk.x n ω_u).2)
      else cast (by simp [β_v, hvs, hvo, hvk, he1, hku1]) ()
  let bv : ∀ v : P.nbrs fk.x, β_v v := fun v =>
    if hvs : v.1 ∈ fk.I_sel then
      let i := fk.sel.symm ⟨v.1, hvs⟩
      have hv_eq : (fk.sel i).1 = v.1 := by simp [i]
      cast (by simp [β_v, hvs]) (y i, fun z : P.downSubtree origin v.1 => w_sel i ⟨z.1, hv_eq.symm ▸ z.2⟩)
    else if hvo : v.1 ∈ fk.I_om then
      let i := fk.om.symm ⟨v.1, hvo⟩
      have hv_eq : (fk.om i).1 = v.1 := by simp [i]
      cast (by simp [β_v, hvs, hvo]) (fun z : P.downSubtree origin v.1 => w_om i ⟨z.1, hv_eq.symm ▸ z.2⟩)
    else if hvk : v.1 ∈ fk.I_kd then
      let i := fk.kd.symm ⟨v.1, hvk⟩
      have hv_eq : (fk.kd i).1 = v.1 := by simp [i]
      cast (by simp [β_v, hvs, hvo, hvk])
        (vd i, gd i,
         ((cast (by rw [hv_eq]) (od i).1 : Fin (P.r v.1 - 1) → Fin n),
          fun z : (P.downSubtree origin v.1).erase v.1 => (od i).2 ⟨z.1, hv_eq.symm ▸ z.2⟩))
    else if he1 : fk.e = 1 then
      have hlt : P.r fk.x < fk.r0 := by unfold r0; omega
      cast (by simp [β_v, hvs, hvo, hvk, he1]) (d ⟨P.r fk.x, hlt⟩)
    else if hku1 : fk.k_u = 1 then
      cast (by simp [β_v, hvs, hvo, hvk, he1, hku1]) (vu ⟨0, by omega⟩, gu ⟨0, by omega⟩, ou ⟨0, by omega⟩)
    else cast (by simp [β_v, hvs, hvo, hvk, he1, hku1]) ()
  let d_f : Fin (P.r fk.x) → Fin n := fun i => d ⟨i.1, lt_of_lt_of_le i.2 (by unfold r0; omega)⟩
  -- Equivalence of the observation tuples.
  have heq_obs : ∀ ω : (I → Fin n) × AllLabels P n,
      (ω.1 fk.x, fk.dirSteps ω, fk.selImgs ω,
        (fun i : Fin fk.k_d => (ω.1 (fk.kd i).1, (fk.kdObs ω i).1, (fk.kdObs ω i).2)),
        (fun i : Fin fk.k_u => (ω.1 (P.parent origin fk.x), (fk.kuObs ω i).1, (fk.kuObs ω i).2)),
        fk.omObs ω, fk.selLabels ω) =
      (x_img, d, y, (fun i => (vd i, gd i, od i)), (fun i => (vu i, gu i, ou i)), w_om, w_sel) ↔
      (ω.1 fk.x, ω.2 fk.x, fun v : P.nbrs fk.x => obs_v v (fun z => ω.1 z.1, fun z => ω.2 z.1)) =
        (x_img, d_f, bv) := by
    intro ω
    constructor
    · intro h
      rcases Prod.mk.inj h with ⟨hx, h2⟩
      rcases Prod.mk.inj h2 with ⟨hd, h3⟩
      rcases Prod.mk.inj h3 with ⟨hy, h4⟩
      rcases Prod.mk.inj h4 with ⟨hkd, h5⟩
      rcases Prod.mk.inj h5 with ⟨hku, h6⟩
      rcases Prod.mk.inj h6 with ⟨hom, hsel⟩
      refine Prod.ext hx (Prod.ext ?_ ?_)
      · funext i
        have hi := congrFun hd ⟨i.1, lt_of_lt_of_le i.2 (by unfold r0; omega)⟩
        dsimp only [dirSteps] at hi
        simp only [i.2, ↓reduceDIte] at hi
        exact hi
      · funext v
        dsimp only [obs_v, bv]
        by_cases hvs : v.1 ∈ fk.I_sel
        · simp only [hvs, ↓reduceDIte]
          congr 1
          set i := fk.sel.symm ⟨v.1, hvs⟩
          have hv_eq : (fk.sel i).1 = v.1 := by simp [i]
          refine Prod.ext ?_ ?_
          · have hi := congrFun hy i; dsimp only [selImgs] at hi; rwa [hv_eq] at hi
          · funext z
            have hi := congrFun (congrFun hsel i) ⟨z.1, hv_eq.symm ▸ z.2⟩
            exact hi
        · simp only [hvs, ↓reduceDIte]
          by_cases hvo : v.1 ∈ fk.I_om
          · simp only [hvo, ↓reduceDIte]
            congr 1
            set i := fk.om.symm ⟨v.1, hvo⟩
            have hv_eq : (fk.om i).1 = v.1 := by simp [i]
            funext z
            exact congrFun (congrFun hom i) ⟨z.1, hv_eq.symm ▸ z.2⟩
          · simp only [hvo, ↓reduceDIte]
            by_cases hvk : v.1 ∈ fk.I_kd
            · simp only [hvk, ↓reduceDIte]
              congr 1
              set i := fk.kd.symm ⟨v.1, hvk⟩
              have hv_eq : (fk.kd i).1 = v.1 := by simp [i]
              have hi := congrFun hkd i
              rcases Prod.mk.inj hi with ⟨hvd_i, hrest_i⟩
              rcases Prod.mk.inj hrest_i with ⟨hgd_i, hod_i⟩
              refine Prod.ext (by rwa [hv_eq] at hvd_i) (Prod.ext ?_ (Prod.ext ?_ ?_))
              · exact (hfirst_tr hv_eq ω.2).symm.trans hgd_i
              · have ht := congrArg Prod.fst hod_i
                dsimp only [kdObs, downBranchRem] at ht
                rw [htail_tr hv_eq ω.2, ht]
              · funext z
                exact congrFun (congrArg Prod.snd hod_i) ⟨z.1, hv_eq.symm ▸ z.2⟩
            · simp only [hvk, ↓reduceDIte]
              have hvp := hnot_ch_imp v hvs hvo hvk
              by_cases he1 : fk.e = 1
              · simp only [he1, ↓reduceDIte]
                congr 1
                have hlt : P.r fk.x < fk.r0 := by unfold r0; omega
                have hpar_uF : v.1 = P.parent origin u_F := by
                  rw [hvp.2, (fk.parent_eq_of_e he1).1]
                have hdi := congrFun hd ⟨P.r fk.x, hlt⟩
                dsimp only [dirSteps] at hdi
                have hnot : ¬(P.r fk.x < P.r fk.x) := lt_irrefl _
                simp only [hnot, ↓reduceDIte] at hdi
                rw [hpar_uF]; exact hdi
              · simp only [he1, ↓reduceDIte]
                by_cases hku1 : fk.k_u = 1
                · simp only [hku1, ↓reduceDIte]
                  congr 1
                  have hi := congrFun hku ⟨0, by omega⟩
                  rcases Prod.mk.inj hi with ⟨hvu0, hrest0⟩
                  rcases Prod.mk.inj hrest0 with ⟨hgu0, hou0⟩
                  refine Prod.ext hvu0 (Prod.ext hgu0 ?_)
                  refine Prod.ext ?_ (Prod.ext ?_ ?_)
                  · have h1 := congrArg Prod.fst hou0
                    dsimp only [upRemOfBase, kuObs, upBranchRemOf] at h1 ⊢
                    by_cases hu : u_F = origin
                    · simp [hu] at h1 ⊢; exact h1
                    · simp [hu] at h1 ⊢; exact h1
                  · exact congrArg (fun p => p.2.1) hou0
                  · funext z; exact congrFun (congrArg (fun p => p.2.2) hou0) z
                · simp only [hku1, ↓reduceDIte]
    · intro h
      rcases Prod.mk.inj h with ⟨hx, h2⟩
      rcases Prod.mk.inj h2 with ⟨hfx, hrest⟩
      refine Prod.ext hx (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))))
      · funext i
        dsimp only [dirSteps]
        by_cases hi : i.1 < P.r fk.x
        · simp only [hi, ↓reduceDIte]
          exact congrFun hfx ⟨i.1, hi⟩
        · simp only [hi, ↓reduceDIte]
          have he1 : fk.e = 1 := by
            have h1 : i.1 < P.r fk.x + fk.e := i.2
            have h2 := fk.e_le_one; omega
          have hi_eq : i = ⟨P.r fk.x, by unfold r0; omega⟩ := by
            apply Fin.ext; dsimp only; have := i.2; unfold r0 at this; omega
          rw [hi_eq]
          have ⟨hxu, huo⟩ := fk.parent_eq_of_e he1
          have hxo : fk.x ≠ origin := fun h0 => huo (hxu.symm.trans h0)
          have hp_nb : P.parent origin fk.x ∈ P.nbrs fk.x := by
            rw [P.nbrs_eq_insert_parent_children hxo]; exact Finset.mem_insert_self _ _
          have hp_nc : P.parent origin fk.x ∉ P.children origin fk.x := P.parent_notMem_children hxo
          have hp_ns : P.parent origin fk.x ∉ fk.I_sel := fun hm => hp_nc (by rw [← fk.hunion]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hm))
          have hp_no : P.parent origin fk.x ∉ fk.I_om := fun hm => hp_nc (by rw [← fk.hunion]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hm))
          have hp_nk : P.parent origin fk.x ∉ fk.I_kd := fun hm => hp_nc (by rw [← fk.hunion]; exact Finset.mem_union_right _ hm)
          have hvp := congrFun hrest ⟨P.parent origin fk.x, hp_nb⟩
          dsimp only [obs_v, bv] at hvp
          simp only [hp_ns, hp_no, hp_nk, he1, ↓reduceDIte] at hvp
          have hval := (cast_inj _).mp hvp
          exact (congrArg (fun a => ω.1 (P.parent origin a)) hxu.symm).trans hval
      · funext i
        have hi_nb : (fk.sel i).1 ∈ P.nbrs fk.x := P.children_subset_nbrs origin fk.x (fk.sel_mem_children i)
        have hvi := congrFun hrest ⟨(fk.sel i).1, hi_nb⟩
        dsimp only [obs_v, bv] at hvi
        simp only [(fk.sel i).2, ↓reduceDIte] at hvi
        have hval := congrArg Prod.fst ((cast_inj _).mp hvi)
        dsimp only at hval
        have hsym : fk.sel.symm ⟨(fk.sel i).1, (fk.sel i).2⟩ = i := fk.sel.symm_apply_apply i
        dsimp only [selImgs]
        rwa [hsym] at hval
      · funext i
        have hi_nb : (fk.kd i).1 ∈ P.nbrs fk.x := P.children_subset_nbrs origin fk.x (fk.kd_mem_children i)
        have hi_ns : (fk.kd i).1 ∉ fk.I_sel := Finset.disjoint_right.mp fk.hdisj_sk (fk.kd i).2
        have hi_no : (fk.kd i).1 ∉ fk.I_om := Finset.disjoint_right.mp fk.hdisj_ok (fk.kd i).2
        have hvi := congrFun hrest ⟨(fk.kd i).1, hi_nb⟩
        dsimp only [obs_v, bv] at hvi
        simp only [hi_ns, hi_no, (fk.kd i).2, ↓reduceDIte] at hvi
        have hval := (cast_inj _).mp hvi
        have hkd_rhs : ∀ (i' : Fin fk.k_d) (_heq : i' = i) (hveq : (fk.kd i').1 = (fk.kd i).1),
            (vd i', gd i', ((cast (by rw [hveq]) (od i').1 : Fin (P.r (fk.kd i).1 - 1) → Fin n),
              fun z : (P.downSubtree origin (fk.kd i).1).erase (fk.kd i).1 =>
                (od i').2 ⟨z.1, hveq.symm ▸ z.2⟩)) =
            (vd i, gd i, od i) := by rintro _ rfl _; rfl
        exact hval.trans (hkd_rhs _ (fk.kd.symm_apply_apply i) (by simp))
      · funext i
        have hku1 : fk.k_u = 1 := by have := i.2; have := fk.k_u_le_one; omega
        have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by have := i.2; omega)
        subst hi0
        have he0 : fk.e ≠ 1 := by have := fk.k_u_add_e_le_one; omega
        have hxo := fk.x_ne_origin_of_ku hku1
        have hp_nb : P.parent origin fk.x ∈ P.nbrs fk.x := by
          rw [P.nbrs_eq_insert_parent_children hxo]; exact Finset.mem_insert_self _ _
        have hp_nc : P.parent origin fk.x ∉ P.children origin fk.x := P.parent_notMem_children hxo
        have hp_ns : P.parent origin fk.x ∉ fk.I_sel := fun hm => hp_nc (by rw [← fk.hunion]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hm))
        have hp_no : P.parent origin fk.x ∉ fk.I_om := fun hm => hp_nc (by rw [← fk.hunion]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hm))
        have hp_nk : P.parent origin fk.x ∉ fk.I_kd := fun hm => hp_nc (by rw [← fk.hunion]; exact Finset.mem_union_right _ hm)
        have hvp := congrFun hrest ⟨P.parent origin fk.x, hp_nb⟩
        dsimp only [obs_v, bv] at hvp
        simp only [hp_ns, hp_no, hp_nk, he0, hku1, ↓reduceDIte] at hvp
        have hval := (cast_inj _).mp hvp
        rcases Prod.mk.inj hval with ⟨hvu0, hrest0⟩
        rcases Prod.mk.inj hrest0 with ⟨hgu0, hou0⟩
        refine Prod.ext hvu0 (Prod.ext hgu0 ?_)
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · have h1 := congrArg Prod.fst hou0
          dsimp only [upRemOfBase, kuObs, upBranchRemOf] at h1 ⊢
          by_cases hu : u_F = origin
          · simp [hu] at h1 ⊢; exact h1
          · simp [hu] at h1 ⊢; exact h1
        · exact congrArg (fun p => p.2.1) hou0
        · funext z; exact congrFun (congrArg (fun p => p.2.2) hou0) z
      · funext i
        have hi_nb : (fk.om i).1 ∈ P.nbrs fk.x := P.children_subset_nbrs origin fk.x (fk.om_mem_children i)
        have hi_ns : (fk.om i).1 ∉ fk.I_sel := Finset.disjoint_right.mp fk.hdisj_so (fk.om i).2
        have hvi := congrFun hrest ⟨(fk.om i).1, hi_nb⟩
        dsimp only [obs_v, bv] at hvi
        simp only [hi_ns, (fk.om i).2, ↓reduceDIte] at hvi
        have hval := (cast_inj _).mp hvi
        have hom_rhs : ∀ (i' : Fin fk.k_om) (_heq : i' = i) (hveq : (fk.om i').1 = (fk.om i).1),
            (fun z : P.downSubtree origin (fk.om i).1 => w_om i' ⟨z.1, hveq.symm ▸ z.2⟩) = w_om i := by
          rintro _ rfl _; rfl
        exact hval.trans (hom_rhs _ (fk.om.symm_apply_apply i) (by simp))
      · funext i
        have hi_nb : (fk.sel i).1 ∈ P.nbrs fk.x := P.children_subset_nbrs origin fk.x (fk.sel_mem_children i)
        have hvi := congrFun hrest ⟨(fk.sel i).1, hi_nb⟩
        dsimp only [obs_v, bv] at hvi
        simp only [(fk.sel i).2, ↓reduceDIte] at hvi
        have hval := congrArg Prod.snd ((cast_inj _).mp hvi)
        have hsel_rhs : ∀ (i' : Fin fk.m) (_heq : i' = i) (hveq : (fk.sel i').1 = (fk.sel i).1),
            (fun z : P.downSubtree origin (fk.sel i).1 => w_sel i' ⟨z.1, hveq.symm ▸ z.2⟩) = w_sel i := by
          rintro _ rfl _; rfl
        exact hval.trans (hsel_rhs _ (fk.sel.symm_apply_apply i) (by simp))
  have hmarg_eq :
      marginal (jointExpLaw H P origin flip K)
        (fun ω => (ω.1 fk.x, fk.dirSteps ω, fk.selImgs ω,
          (fun i : Fin fk.k_d => (ω.1 (fk.kd i).1, (fk.kdObs ω i).1, (fk.kdObs ω i).2)),
          (fun i : Fin fk.k_u => (ω.1 (P.parent origin fk.x), (fk.kuObs ω i).1, (fk.kuObs ω i).2)),
          fk.omObs ω, fk.selLabels ω))
        (x_img, d, y, (fun i => (vd i, gd i, od i)), (fun i => (vu i, gu i, ou i)), w_om, w_sel) =
      marginal (jointExpLaw H P origin flip K)
        (fun ω => (ω.1 fk.x, ω.2 fk.x,
          fun v : P.nbrs fk.x => obs_v v (fun z => ω.1 z.1, fun z => ω.2 z.1)))
        (x_img, d_f, bv) := by
    unfold marginal
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h : (ω.1 fk.x, fk.dirSteps ω, fk.selImgs ω,
        (fun i : Fin fk.k_d => (ω.1 (fk.kd i).1, (fk.kdObs ω i).1, (fk.kdObs ω i).2)),
        (fun i : Fin fk.k_u => (ω.1 (P.parent origin fk.x), (fk.kuObs ω i).1, (fk.kuObs ω i).2)),
        fk.omObs ω, fk.selLabels ω) =
      (x_img, d, y, (fun i => (vd i, gd i, od i)), (fun i => (vu i, gu i, ou i)), w_om, w_sel)
    · simp [h, (heq_obs ω).mp h]
    · simp [h, mt (heq_obs ω).mpr h]
  rw [hmarg_eq, marginal_jointExpLaw_reroot H P origin fk.x flip K (fun f => f) obs_v x_img d_f bv]
  -- Evaluate `marginal (K fk.x x_img) id d_f = ∏ i : Fin (P.r fk.x), H.transP x_img (d_f i)`.
  have hKx_val : marginal (K fk.x x_img) (fun f => f) d_f =
      ∏ i : Fin (P.r fk.x), H.transP x_img (d_f i) := by
    rw [hK_down fk.x (P.self_mem_downSubtree origin fk.x)]
    unfold marginal
    rw [Finset.sum_eq_single d_f (fun f _ hf => by simp [hf]) (fun h => (h (Finset.mem_univ _)).elim)]
    simp only [↓reduceIte]
    unfold stdLabelKernel
    have hne : P.r fk.x ≠ q := ne_of_lt fk.hr_lt
    simp [fk.hxA, hne]
  rw [hKx_val]
  by_cases hnu : 0 < H.nuClass (P.hostSide flip fk.x) x_img
  · obtain ⟨hd_x, hs_x⟩ := H.degH_pos_of_nuClass_pos hnu
    -- Evaluate each neighbour factor `v ∈ P.nbrs fk.x`.
    let fNbr : I → ℝ := fun v =>
      if hvs : v ∈ fk.I_sel then
        let i := fk.sel.symm ⟨v, hvs⟩
        H.transP x_img (y i) * subtreeL H P origin K (fk.sel i).1 (y i) (w_sel i)
      else if hvo : v ∈ fk.I_om then
        let i := fk.om.symm ⟨v, hvo⟩
        subtreeK H P origin K (fk.om i).1 x_img (w_om i)
      else if hvk : v ∈ fk.I_kd then
        let i := fk.kd.symm ⟨v, hvk⟩
        H.transP x_img (vd i) * H.transP (vd i) (gd i) *
          downBranchRemLaw H S P origin (fk.kd i).1 (vd i) (od i)
      else if he1 : fk.e = 1 then
        H.transP x_img (d ⟨P.r fk.x, by unfold r0; omega⟩)
      else if hku1 : fk.k_u = 1 then
        let i : Fin fk.k_u := ⟨0, by omega⟩
        H.transP x_img (vu i) * H.transP (vu i) (gu i) *
          upBranchRemLaw H S P origin u_F fk.x (fk.x_ne_origin_of_fin_ku i) fk.hxF K (vu i) (ou i)
      else 1
    have hfactor : ∀ v : P.nbrs fk.x,
        marginal (fun ω_v => H.transP x_img (ω_v.1 ⟨v.1, P.self_mem_downSubtree fk.x v.1⟩) *
          compFullLaw H P fk.x v.1 K (ω_v.1 ⟨v.1, P.self_mem_downSubtree fk.x v.1⟩) ω_v)
          (obs_v v) (bv v) = fNbr v.1 := by
      intro v
      dsimp only [fNbr]
      by_cases hvs : v.1 ∈ fk.I_sel
      · simp only [hvs, ↓reduceDIte]
        set i := fk.sel.symm ⟨v.1, hvs⟩
        have hv_eq : (fk.sel i).1 = v.1 := by simp [i]
        have hch := fk.sel_mem_children i
        have hch' : v.1 ∈ P.children origin fk.x := hv_eq ▸ hch
        have h1 : marginal (fun ω_v => H.transP x_img (ω_v.1 ⟨v.1, P.self_mem_downSubtree fk.x v.1⟩) *
            compFullLaw H P fk.x v.1 K (ω_v.1 ⟨v.1, P.self_mem_downSubtree fk.x v.1⟩) ω_v)
            (obs_v v) (bv v) =
            marginal (fun ω_v => H.transP x_img (ω_v.1 ⟨v.1, P.self_mem_downSubtree fk.x v.1⟩) *
            compFullLaw H P fk.x v.1 K (ω_v.1 ⟨v.1, P.self_mem_downSubtree fk.x v.1⟩) ω_v)
            (fun ω_v => (ω_v.1 ⟨v.1, P.self_mem_downSubtree fk.x v.1⟩,
              fun z : P.downSubtree origin v.1 => ω_v.2 ⟨z.1, (P.downSubtree_reroot_child hch').symm ▸ z.2⟩))
            (y i, fun z : P.downSubtree origin v.1 => w_sel i ⟨z.1, hv_eq.symm ▸ z.2⟩) := by
          unfold marginal
          refine Finset.sum_congr rfl fun ω_v _ => ?_
          have hiff : obs_v v ω_v = bv v ↔
              (ω_v.1 ⟨v.1, P.self_mem_downSubtree fk.x v.1⟩,
                fun z : P.downSubtree origin v.1 => ω_v.2 ⟨z.1, (P.downSubtree_reroot_child hch').symm ▸ z.2⟩) =
              (y i, fun z : P.downSubtree origin v.1 => w_sel i ⟨z.1, hv_eq.symm ▸ z.2⟩) := by
            dsimp only [obs_v, bv]; simp only [hvs, ↓reduceDIte]; exact cast_inj _
          by_cases he : obs_v v ω_v = bv v
          · simp [he, hiff.mp he]
          · simp [he, mt hiff.mpr he]
        rw [h1, marginal_compFullLaw_child_firstImg_labels H P hch' K x_img (y i),
          hsubL_tr hv_eq (y i) (w_sel i)]
      · simp only [hvs, ↓reduceDIte]
        by_cases hvo : v.1 ∈ fk.I_om
        · simp only [hvo, ↓reduceDIte]
          set i := fk.om.symm ⟨v.1, hvo⟩
          have hv_eq : (fk.om i).1 = v.1 := by simp [i]
          have hch' : v.1 ∈ P.children origin fk.x := hv_eq ▸ fk.om_mem_children i
          have h1 : marginal (fun ω_v => H.transP x_img (ω_v.1 ⟨v.1, P.self_mem_downSubtree fk.x v.1⟩) *
              compFullLaw H P fk.x v.1 K (ω_v.1 ⟨v.1, P.self_mem_downSubtree fk.x v.1⟩) ω_v)
              (obs_v v) (bv v) =
              subtreeK H P origin K v.1 x_img
                (fun z : P.downSubtree origin v.1 => w_om i ⟨z.1, hv_eq.symm ▸ z.2⟩) := by
            rw [← marginal_compFullLaw_child_labels H P hch' K x_img]
            unfold marginal
            refine Finset.sum_congr rfl fun ω_v _ => ?_
            have hiff : obs_v v ω_v = bv v ↔
                (fun z : P.downSubtree origin v.1 => ω_v.2 ⟨z.1, (P.downSubtree_reroot_child hch').symm ▸ z.2⟩) =
                (fun z : P.downSubtree origin v.1 => w_om i ⟨z.1, hv_eq.symm ▸ z.2⟩) := by
              dsimp only [obs_v, bv]; simp only [hvs, hvo, ↓reduceDIte]; exact cast_inj _
            by_cases he : obs_v v ω_v = bv v
            · simp [he, hiff.mp he]
            · simp [he, mt hiff.mpr he]
          rw [h1, hsubK_tr hv_eq x_img (w_om i)]
        · simp only [hvo, ↓reduceDIte]
          by_cases hvk : v.1 ∈ fk.I_kd
          · simp only [hvk, ↓reduceDIte]
            set i := fk.kd.symm ⟨v.1, hvk⟩
            have hv_eq : (fk.kd i).1 = v.1 := by simp [i]
            have hch' : v.1 ∈ P.children origin fk.x := hv_eq ▸ fk.kd_mem_children i
            have hvB : P.isA v.1 = false := fk.child_isB hch'
            have hKv : ∀ z ∈ P.downSubtree origin v.1, K z = stdLabelKernel H S P z :=
              fun z hz => hK_down z ((P.downSubtree_child_ssubset hch').subset hz)
            let od_v : DownRem P origin v.1 n :=
              ((cast (by rw [hv_eq]) (od i).1 : Fin (P.r v.1 - 1) → Fin n),
               fun z : (P.downSubtree origin v.1).erase v.1 => (od i).2 ⟨z.1, hv_eq.symm ▸ z.2⟩)
            have h1 : marginal (fun ω_v => H.transP x_img (ω_v.1 ⟨v.1, P.self_mem_downSubtree fk.x v.1⟩) *
                compFullLaw H P fk.x v.1 K (ω_v.1 ⟨v.1, P.self_mem_downSubtree fk.x v.1⟩) ω_v)
                (obs_v v) (bv v) =
                H.transP x_img (vd i) * H.transP (vd i) (gd i) *
                  downBranchRemLaw H S P origin v.1 (vd i) od_v := by
              rw [← marginal_compFullLaw_downBranch H S P hch' hvB hKv x_img (vd i) (gd i) od_v]
              unfold marginal
              refine Finset.sum_congr rfl fun ω_v _ => ?_
              have hiff : obs_v v ω_v = bv v ↔
                  (ω_v.1 ⟨v.1, P.self_mem_downSubtree fk.x v.1⟩,
                    firstLabel P v.1 (ω_v.2 ⟨v.1, P.self_mem_downSubtree fk.x v.1⟩),
                    (tailLabel P v.1 (ω_v.2 ⟨v.1, P.self_mem_downSubtree fk.x v.1⟩),
                     fun z : (P.downSubtree origin v.1).erase v.1 =>
                       ω_v.2 ⟨z.1, (P.downSubtree_reroot_child hch').symm ▸ Finset.mem_of_mem_erase z.2⟩)) =
                  (vd i, gd i, od_v) := by
                dsimp only [obs_v, bv, od_v]; simp only [hvs, hvo, hvk, ↓reduceDIte]; exact cast_inj _
              by_cases he : obs_v v ω_v = bv v
              · simp [he, hiff.mp he]
              · simp [he, mt hiff.mpr he]
            rw [h1]
            congr 1
            exact hdown_tr hv_eq (vd i) (od i)
          · simp only [hvk, ↓reduceDIte]
            have hvp := hnot_ch_imp v hvs hvo hvk
            by_cases he1 : fk.e = 1
            · simp only [he1, ↓reduceDIte]
              have hlt : P.r fk.x < fk.r0 := by unfold r0; omega
              rw [← marginal_transP_compFullLaw_root H P fk.x flip hK v hs_x (d ⟨P.r fk.x, hlt⟩)]
              unfold marginal
              refine Finset.sum_congr rfl fun ω_v _ => ?_
              have hiff : obs_v v ω_v = bv v ↔
                  ω_v.1 ⟨v.1, P.self_mem_downSubtree fk.x v.1⟩ = d ⟨P.r fk.x, hlt⟩ := by
                dsimp only [obs_v, bv]; simp only [hvs, hvo, hvk, he1, ↓reduceDIte]; exact cast_inj _
              by_cases he : obs_v v ω_v = bv v
              · simp [he, hiff.mp he]
              · simp [he, mt hiff.mpr he]
            · simp only [he1, ↓reduceDIte]
              by_cases hku1 : fk.k_u = 1
              · simp only [hku1, ↓reduceDIte]
                have hvB : P.isA (P.parent origin fk.x) = false := fk.parent_isB hvp.1
                let i0 : Fin fk.k_u := ⟨0, by omega⟩
                have hup := marginal_compFullLaw_upBranch H S P origin u_F fk.x hvp.1 fk.hxF hvB
                  (hK_par hku1) x_img (vu i0) (gu i0) (ou i0)
                rw [← hup]
                -- Transport along `hvp.2 : v.1 = P.parent origin fk.x`.
                rcases v with ⟨vv, hvv⟩
                dsimp only at hvp hvs hvo hvk ⊢
                rcases hvp with ⟨hxo, hvp_eq⟩
                subst hvp_eq
                unfold marginal
                refine Finset.sum_congr rfl fun ω_v _ => ?_
                have hiff : obs_v ⟨P.parent origin fk.x, hvv⟩ ω_v = bv ⟨P.parent origin fk.x, hvv⟩ ↔
                    (ω_v.1 ⟨P.parent origin fk.x, P.self_mem_downSubtree fk.x _⟩,
                      (splitUpFirstLabelEquiv P origin fk.x n ω_v).1,
                      upRemOfBase P origin u_F fk.x hxo fk.hxF
                        (splitUpFirstLabelEquiv P origin fk.x n ω_v).2) =
                    (vu i0, gu i0, ou i0) := by
                  dsimp only [obs_v, bv]; simp only [hvs, hvo, hvk, he1, hku1, ↓reduceDIte]
                  exact cast_inj _
                by_cases he : obs_v ⟨P.parent origin fk.x, hvv⟩ ω_v = bv ⟨P.parent origin fk.x, hvv⟩
                · simp [he, hiff.mp he]
                · simp [he, mt hiff.mpr he]
              · simp only [hku1, ↓reduceDIte]
                have htriv : ∀ ω_v, obs_v v ω_v = bv v := fun ω_v => by
                  dsimp only [obs_v, bv]; simp [hvs, hvo, hvk, he1, hku1]
                unfold marginal; simp only [htriv, ↓reduceIte]
                exact sum_transP_mul_compFullLaw H P fk.x flip hK v hd_x hs_x
    simp_rw [hfactor]
    rw [Finset.prod_coe_sort (P.nbrs fk.x) fNbr]
    -- Split `∏ v ∈ P.nbrs fk.x, fNbr v` into children (`I_sel ∪ I_om ∪ I_kd`) and optional parent.
    have hchildren_prod :
        ∏ v ∈ P.children origin fk.x, fNbr v =
          (∏ a : Fin fk.m, H.transP x_img (y a)) *
          (∏ i : Fin fk.m, subtreeL H P origin K (fk.sel i).1 (y i) (w_sel i)) *
          (∏ i : Fin fk.k_om, subtreeK H P origin K (fk.om i).1 x_img (w_om i)) *
          (∏ i : Fin fk.k_d, H.transP x_img (vd i) * H.transP (vd i) (gd i) *
            downBranchRemLaw H S P origin (fk.kd i).1 (vd i) (od i)) := by
      have hdisj_so_k : Disjoint (fk.I_sel ∪ fk.I_om) fk.I_kd :=
        Finset.disjoint_union_left.mpr ⟨fk.hdisj_sk, fk.hdisj_ok⟩
      rw [← fk.hunion, Finset.prod_union hdisj_so_k, Finset.prod_union fk.hdisj_so]
      have hsel_p : ∏ v ∈ fk.I_sel, fNbr v =
          (∏ a : Fin fk.m, H.transP x_img (y a)) *
          (∏ i : Fin fk.m, subtreeL H P origin K (fk.sel i).1 (y i) (w_sel i)) := by
        rw [← Finset.prod_coe_sort fk.I_sel fNbr,
          ← Fintype.prod_equiv fk.sel (fun i => fNbr (fk.sel i).1) (fun v => fNbr v.1) (fun _ => rfl),
          ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hsym : fk.sel.symm ⟨(fk.sel i).1, (fk.sel i).2⟩ = i := fk.sel.symm_apply_apply i
        dsimp only [fNbr]; simp only [(fk.sel i).2, ↓reduceDIte]; rw [hsym]
      have hom_p : ∏ v ∈ fk.I_om, fNbr v =
          ∏ i : Fin fk.k_om, subtreeK H P origin K (fk.om i).1 x_img (w_om i) := by
        rw [← Finset.prod_coe_sort fk.I_om fNbr,
          ← Fintype.prod_equiv fk.om (fun i => fNbr (fk.om i).1) (fun v => fNbr v.1) (fun _ => rfl)]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hns : (fk.om i).1 ∉ fk.I_sel := Finset.disjoint_right.mp fk.hdisj_so (fk.om i).2
        have hsym : fk.om.symm ⟨(fk.om i).1, (fk.om i).2⟩ = i := fk.om.symm_apply_apply i
        dsimp only [fNbr]; simp only [hns, (fk.om i).2, ↓reduceDIte]; rw [hsym]
      have hkd_p : ∏ v ∈ fk.I_kd, fNbr v =
          ∏ i : Fin fk.k_d, H.transP x_img (vd i) * H.transP (vd i) (gd i) *
            downBranchRemLaw H S P origin (fk.kd i).1 (vd i) (od i) := by
        rw [← Finset.prod_coe_sort fk.I_kd fNbr,
          ← Fintype.prod_equiv fk.kd (fun i => fNbr (fk.kd i).1) (fun v => fNbr v.1) (fun _ => rfl)]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hns : (fk.kd i).1 ∉ fk.I_sel := Finset.disjoint_right.mp fk.hdisj_sk (fk.kd i).2
        have hno : (fk.kd i).1 ∉ fk.I_om := Finset.disjoint_right.mp fk.hdisj_ok (fk.kd i).2
        have hsym : fk.kd.symm ⟨(fk.kd i).1, (fk.kd i).2⟩ = i := fk.kd.symm_apply_apply i
        dsimp only [fNbr]; simp only [hns, hno, (fk.kd i).2, ↓reduceDIte]; rw [hsym]
      rw [hsel_p, hom_p, hkd_p]
    -- Combine direct steps `f_x` and optional parent (`e = 1` or `k_u = 1` or `x = origin`).
    by_cases hxo : fk.x = origin
    · have he0 : fk.e = 0 := by
        unfold e
        by_cases h : fk.x = u_F ∧ u_F ≠ origin
        · exact (h.2 (h.1.symm.trans hxo)).elim
        · simp [h]
      have hku0 : fk.k_u = 0 := by
        have hxu : fk.x = u_F := by
          have hxF := fk.hxF; rw [hxo, P.mem_downSubtree_iff] at hxF
          unfold ConnectedPiece.IsDescendant at hxF; rw [SimpleGraph.dist_self] at hxF
          exact hxo.trans ((P.dist_eq_zero_iff origin u_F).mp (by omega))
        unfold k_u; simp [hxu]
      have hnbrs_eq : P.nbrs fk.x = P.children origin fk.x := by unfold ConnectedPiece.nbrs; rw [hxo]
      have hr0_eq : fk.r0 = P.r fk.x := by unfold r0; omega
      have hd_eq : (∏ i : Fin (P.r fk.x), H.transP x_img (d_f i)) = ∏ a : Fin fk.r0, H.transP x_img (d a) := by
        refine Fintype.prod_equiv (finCongr hr0_eq.symm) _ _ fun i => rfl
      have hku_eq : (∏ i : Fin fk.k_u, H.transP x_img (vu i) * H.transP (vu i) (gu i) *
          upBranchRemLaw H S P origin u_F fk.x (fk.x_ne_origin_of_fin_ku i) fk.hxF K (vu i) (ou i)) = 1 :=
        Finset.prod_eq_one fun i _ => (Nat.not_lt_zero i.1 (hku0 ▸ i.2)).elim
      rw [hnbrs_eq, hchildren_prod, hd_eq, hku_eq]
      ring
    · rw [P.nbrs_eq_insert_parent_children hxo, Finset.prod_insert (P.parent_notMem_children hxo),
        hchildren_prod]
      have hp_nc := P.parent_notMem_children hxo
      have hp_ns : P.parent origin fk.x ∉ fk.I_sel := fun hm => hp_nc (by rw [← fk.hunion]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hm))
      have hp_no : P.parent origin fk.x ∉ fk.I_om := fun hm => hp_nc (by rw [← fk.hunion]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hm))
      have hp_nk : P.parent origin fk.x ∉ fk.I_kd := fun hm => hp_nc (by rw [← fk.hunion]; exact Finset.mem_union_right _ hm)
      by_cases he1 : fk.e = 1
      · have hku0 : fk.k_u = 0 := by have := fk.k_u_add_e_le_one; omega
        have hfp : fNbr (P.parent origin fk.x) = H.transP x_img (d ⟨P.r fk.x, by unfold r0; omega⟩) := by
          dsimp only [fNbr]; simp only [hp_ns, hp_no, hp_nk, he1, ↓reduceDIte]
        have hr0_eq : fk.r0 = P.r fk.x + 1 := by unfold r0; omega
        have hd_eq : (∏ i : Fin (P.r fk.x), H.transP x_img (d_f i)) *
            H.transP x_img (d ⟨P.r fk.x, by unfold r0; omega⟩) =
            ∏ a : Fin fk.r0, H.transP x_img (d a) := by
          have h1 : (∏ a : Fin fk.r0, H.transP x_img (d a)) =
              ∏ a : Fin (P.r fk.x + 1), H.transP x_img (d (finCongr hr0_eq.symm a)) :=
            (Fintype.prod_equiv (finCongr hr0_eq.symm) _ _ (fun _ => rfl)).symm
          rw [h1, Fin.prod_univ_castSucc]; rfl
        have hku_eq : (∏ i : Fin fk.k_u, H.transP x_img (vu i) * H.transP (vu i) (gu i) *
            upBranchRemLaw H S P origin u_F fk.x (fk.x_ne_origin_of_fin_ku i) fk.hxF K (vu i) (ou i)) = 1 :=
          Finset.prod_eq_one fun i _ => (Nat.not_lt_zero i.1 (hku0 ▸ i.2)).elim
        rw [hfp, hku_eq, ← hd_eq]
        ring
      · have he0 : fk.e = 0 := by have := fk.e_le_one; omega
        have hku1 : fk.k_u = 1 := by
          have hne_uF : fk.x ≠ u_F := by
            intro h0; apply he1; unfold e; simp [h0, h0 ▸ hxo]
          unfold k_u; simp [hne_uF]
        have hfp : fNbr (P.parent origin fk.x) =
            H.transP x_img (vu ⟨0, by omega⟩) * H.transP (vu ⟨0, by omega⟩) (gu ⟨0, by omega⟩) *
              upBranchRemLaw H S P origin u_F fk.x (fk.x_ne_origin_of_fin_ku ⟨0, by omega⟩) fk.hxF K
                (vu ⟨0, by omega⟩) (ou ⟨0, by omega⟩) := by
          dsimp only [fNbr]; simp only [hp_ns, hp_no, hp_nk, he1, hku1, ↓reduceDIte]
        have hr0_eq : fk.r0 = P.r fk.x := by unfold r0; omega
        have hd_eq : (∏ i : Fin (P.r fk.x), H.transP x_img (d_f i)) = ∏ a : Fin fk.r0, H.transP x_img (d a) :=
          Fintype.prod_equiv (finCongr hr0_eq.symm) _ _ fun _ => rfl
        have hku_eq : (∏ i : Fin fk.k_u, H.transP x_img (vu i) * H.transP (vu i) (gu i) *
            upBranchRemLaw H S P origin u_F fk.x (fk.x_ne_origin_of_fin_ku i) fk.hxF K (vu i) (ou i)) =
            H.transP x_img (vu ⟨0, by omega⟩) * H.transP (vu ⟨0, by omega⟩) (gu ⟨0, by omega⟩) *
              upBranchRemLaw H S P origin u_F fk.x (fk.x_ne_origin_of_fin_ku ⟨0, by omega⟩) fk.hxF K
                (vu ⟨0, by omega⟩) (ou ⟨0, by omega⟩) := by
          rw [Finset.prod_eq_single (⟨0, by omega⟩ : Fin fk.k_u)
            (fun i _ hi => (hi (Fin.ext (by have := i.2; omega))).elim)
            (fun h => (h (Finset.mem_univ _)).elim)]
        rw [hfp, hku_eq, hd_eq]
        ring
  · have hnu0 : H.nuClass (P.hostSide flip fk.x) x_img = 0 :=
      le_antisymm (not_lt.mp hnu) (H.nuClass_nonneg _ _)
    simp [hnu0]

lemma marginal_comp_fun {α β γ : Type*} [Fintype α] [Fintype β]
    (p : α → ℝ) (f : α → β) (g : β → γ) (c : γ) :
    marginal p (fun a => g (f a)) c = marginal (marginal p f) g c := by
  rw [marginal_eq_prob, marginal_eq_prob, ← prob_comp_eq_prob_marginal]

lemma marginal_fst_eq_sum {α β γ : Type*} [Fintype α] [Fintype γ]
    (p : α → ℝ) (f : α → β) (g : α → γ) (b : β) :
    marginal p f b = ∑ c : γ, marginal p (fun a => (f a, g a)) (b, c) := by
  classical
  unfold marginal
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hb : f a = b
  · rw [Finset.sum_eq_single (g a) (fun c _ hc => by simp [Ne.symm hc])
      (fun h => (h (Finset.mem_univ _)).elim)]
    simp [hb]
  · simp [hb]

/-- Distinctness of `(D_dir, Y_sel)` under `AllDistinct` (`powers.tex`, §6.4). -/
lemma dirSteps_selImgs_injective_of_allDistinct {n : ℕ}
    {ω : (I → Fin n) × AllLabels P n} (hdist : AllDistinct ω.1 ω.2) :
    Function.Injective (Sum.elim (fk.dirSteps ω) (fk.selImgs ω)) := by
  rcases hdist with ⟨hx_inj, hf_inj, hx_ne_f⟩
  rintro (a₁ | b₁) (a₂ | b₂) heq
  · dsimp only [Sum.elim, dirSteps] at heq
    by_cases h₁ : a₁.1 < P.r fk.x <;> by_cases h₂ : a₂.1 < P.r fk.x
    · simp only [h₁, h₂, ↓reduceDIte] at heq
      have hfin := (hf_inj fk.x fk.x ⟨a₁.1, h₁⟩ ⟨a₂.1, h₂⟩ heq).2
      have hval : a₁.1 = a₂.1 := by
        have hfeq : (⟨a₁.1, h₁⟩ : Fin (P.r fk.x)) = ⟨a₂.1, h₂⟩ := eq_of_heq hfin
        exact congrArg (Fin.val (n := P.r fk.x)) hfeq
      exact congrArg Sum.inl (Fin.ext hval)
    · simp only [h₁, h₂, ↓reduceDIte] at heq
      exact (hx_ne_f (P.parent origin u_F) fk.x ⟨a₁.1, h₁⟩ heq.symm).elim
    · simp only [h₁, h₂, ↓reduceDIte] at heq
      exact (hx_ne_f (P.parent origin u_F) fk.x ⟨a₂.1, h₂⟩ heq).elim
    · have h1 := a₁.2; have h2 := a₂.2; have he := fk.e_le_one
      unfold r0 at h1 h2
      exact congrArg Sum.inl (Fin.ext (by omega))
  · dsimp only [Sum.elim, dirSteps, selImgs] at heq
    by_cases h₁ : a₁.1 < P.r fk.x
    · simp only [h₁, ↓reduceDIte] at heq
      exact (hx_ne_f (fk.sel b₂).1 fk.x ⟨a₁.1, h₁⟩ heq.symm).elim
    · simp only [h₁, ↓reduceDIte] at heq
      have he1 : fk.e = 1 := by
        have h1 := a₁.2; unfold r0 at h1; have he := fk.e_le_one; omega
      have ⟨hxu, huo⟩ := fk.parent_eq_of_e he1
      have hpar_eq : P.parent origin fk.x = (fk.sel b₂).1 :=
        (congrArg (P.parent origin) hxu).trans (hx_inj heq)
      have hxo : fk.x ≠ origin := fun h0 => huo (hxu.symm.trans h0)
      have hch := fk.sel_mem_children b₂
      rw [← hpar_eq] at hch
      exact (P.parent_notMem_children hxo hch).elim
  · dsimp only [Sum.elim, dirSteps, selImgs] at heq
    by_cases h₂ : a₂.1 < P.r fk.x
    · simp only [h₂, ↓reduceDIte] at heq
      exact (hx_ne_f (fk.sel b₁).1 fk.x ⟨a₂.1, h₂⟩ heq).elim
    · simp only [h₂, ↓reduceDIte] at heq
      have he1 : fk.e = 1 := by
        have h2 := a₂.2; unfold r0 at h2; have he := fk.e_le_one; omega
      have ⟨hxu, huo⟩ := fk.parent_eq_of_e he1
      have hpar_eq : P.parent origin fk.x = (fk.sel b₁).1 :=
        (congrArg (P.parent origin) hxu).trans (hx_inj heq).symm
      have hxo : fk.x ≠ origin := fun h0 => huo (hxu.symm.trans h0)
      have hch := fk.sel_mem_children b₁
      rw [← hpar_eq] at hch
      exact (P.parent_notMem_children hxo hch).elim
  · dsimp only [Sum.elim, selImgs] at heq
    exact congrArg Sum.inr (fk.sel.injective (Subtype.ext (hx_inj heq)))

private lemma bool_eq_of_ne_of_eq_not {a b c : Bool} (hab : a ≠ b) (hac : a = !c) : b = c := by
  cases a <;> cases b <;> cases c <;> revert hab hac <;> decide

/-- Corollary 1 of `marginal_jointExpLaw_fork_decomp`: exact joint marginal required by
`InductionInputs.lemma_comparison` (summing out `omObs` and `selLabels`). -/
theorem marginal_fork_for_comparison {n : ℕ} (H : PrunedHost n) (S : ScoreSystem H q)
    (flip : Bool) {K : LabelKernels P n} (hK : IsValidKernels H P flip K)
    (hK_down : ∀ z ∈ P.downSubtree origin fk.x, K z = stdLabelKernel H S P z)
    (hK_par : fk.k_u = 1 → K (P.parent origin fk.x) = stdLabelKernel H S P (P.parent origin fk.x))
    (x_img : Fin n)
    (d : Fin fk.r0 → Fin n)
    (y : Fin fk.m → Fin n)
    (vd gd : Fin fk.k_d → Fin n)
    (od : ∀ i : Fin fk.k_d, DownRem P origin (fk.kd i).1 n)
    (vu gu : Fin fk.k_u → Fin n)
    (ou : ∀ _i : Fin fk.k_u, UpRem P origin u_F fk.x n) :
    marginal (jointExpLaw H P origin flip K)
      (fun ω => (ω.1 fk.x, fk.dirSteps ω, fk.selImgs ω,
        (fun i : Fin fk.k_d => (ω.1 (fk.kd i).1, (fk.kdObs ω i).1, (fk.kdObs ω i).2)),
        (fun i : Fin fk.k_u => (ω.1 (P.parent origin fk.x), (fk.kuObs ω i).1, (fk.kuObs ω i).2))))
      (x_img, d, y, (fun i => (vd i, gd i, od i)), (fun i => (vu i, gu i, ou i))) =
    H.nuClass (P.hostSide flip fk.x) x_img *
      (∏ a : Fin fk.r0, H.transP x_img (d a)) *
      (∏ a : Fin fk.m, H.transP x_img (y a)) *
      (∏ i : Fin fk.k_d, H.transP x_img (vd i) * H.transP (vd i) (gd i) *
        downBranchRemLaw H S P origin (fk.kd i).1 (vd i) (od i)) *
      (∏ i : Fin fk.k_u, H.transP x_img (vu i) * H.transP (vu i) (gu i) *
        upBranchRemLaw H S P origin u_F fk.x (fk.x_ne_origin_of_fin_ku i) fk.hxF K (vu i) (ou i)) := by
  let core : ((I → Fin n) × AllLabels P n) → _ := fun ω =>
    (ω.1 fk.x, fk.dirSteps ω, fk.selImgs ω,
      (fun i : Fin fk.k_d => (ω.1 (fk.kd i).1, (fk.kdObs ω i).1, (fk.kdObs ω i).2)),
      (fun i : Fin fk.k_u => (ω.1 (P.parent origin fk.x), (fk.kuObs ω i).1, (fk.kuObs ω i).2)))
  let c0 := (x_img, d, y, (fun i => (vd i, gd i, od i)), (fun i => (vu i, gu i, ou i)))
  rw [marginal_fst_eq_sum (jointExpLaw H P origin flip K) core (fun ω => (fk.omObs ω, fk.selLabels ω)) c0,
    Fintype.sum_prod_type]
  have hterm : ∀ w_om w_sel,
      marginal (jointExpLaw H P origin flip K)
        (fun ω => (core ω, (fk.omObs ω, fk.selLabels ω))) (c0, (w_om, w_sel)) =
      (H.nuClass (P.hostSide flip fk.x) x_img *
        (∏ a : Fin fk.r0, H.transP x_img (d a)) *
        (∏ a : Fin fk.m, H.transP x_img (y a)) *
        (∏ i : Fin fk.k_d, H.transP x_img (vd i) * H.transP (vd i) (gd i) *
          downBranchRemLaw H S P origin (fk.kd i).1 (vd i) (od i)) *
        (∏ i : Fin fk.k_u, H.transP x_img (vu i) * H.transP (vu i) (gu i) *
          upBranchRemLaw H S P origin u_F fk.x (fk.x_ne_origin_of_fin_ku i) fk.hxF K (vu i) (ou i))) *
        ((∏ i : Fin fk.k_om, subtreeK H P origin K (fk.om i).1 x_img (w_om i)) *
         (∏ i : Fin fk.m, subtreeL H P origin K (fk.sel i).1 (y i) (w_sel i))) := by
    intro w_om w_sel
    have heq : marginal (jointExpLaw H P origin flip K)
        (fun ω => (core ω, (fk.omObs ω, fk.selLabels ω))) (c0, (w_om, w_sel)) =
        marginal (jointExpLaw H P origin flip K)
          (fun ω => (ω.1 fk.x, fk.dirSteps ω, fk.selImgs ω,
            (fun i : Fin fk.k_d => (ω.1 (fk.kd i).1, (fk.kdObs ω i).1, (fk.kdObs ω i).2)),
            (fun i : Fin fk.k_u => (ω.1 (P.parent origin fk.x), (fk.kuObs ω i).1, (fk.kuObs ω i).2)),
            fk.omObs ω, fk.selLabels ω))
          (x_img, d, y, (fun i => (vd i, gd i, od i)), (fun i => (vu i, gu i, ou i)), w_om, w_sel) := by
      classical
      unfold marginal
      refine Finset.sum_congr rfl fun ω _ => ?_
      have hiff : (core ω, (fk.omObs ω, fk.selLabels ω)) = (c0, (w_om, w_sel)) ↔
          (ω.1 fk.x, fk.dirSteps ω, fk.selImgs ω,
            (fun i : Fin fk.k_d => (ω.1 (fk.kd i).1, (fk.kdObs ω i).1, (fk.kdObs ω i).2)),
            (fun i : Fin fk.k_u => (ω.1 (P.parent origin fk.x), (fk.kuObs ω i).1, (fk.kuObs ω i).2)),
            fk.omObs ω, fk.selLabels ω) =
          (x_img, d, y, (fun i => (vd i, gd i, od i)), (fun i => (vu i, gu i, ou i)), w_om, w_sel) := by
        simp [core, c0, and_assoc]
      by_cases h : (core ω, (fk.omObs ω, fk.selLabels ω)) = (c0, (w_om, w_sel))
      · simp [h, hiff.mp h]
      · simp [h, mt hiff.mpr h]
    rw [heq, fk.marginal_jointExpLaw_fork_decomp H S flip hK hK_down hK_par]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  by_cases hnu : 0 < H.nuClass (P.hostSide flip fk.x) x_img
  · obtain ⟨hd_x, hs_x⟩ := H.degH_pos_of_nuClass_pos hnu
    by_cases htr : ∀ a : Fin fk.m, 0 < H.transP x_img (y a)
    · have hsum_sel : ∑ w_sel : (∀ i : Fin fk.m, SubLabels P n (P.downSubtree origin (fk.sel i).1)),
          ∏ i : Fin fk.m, subtreeL H P origin K (fk.sel i).1 (y i) (w_sel i) = 1 := by
        rw [← Fintype.prod_sum]
        refine Finset.prod_eq_one fun i _ => ?_
        have hadjH := H.adj_of_transP_pos (htr i)
        have hdy : 0 < H.degH (y i) := H.degH_pos_of_adj (H.subH.symm.symm _ _ hadjH)
        have hsy : H.hostG.side (y i) = P.hostSide flip (fk.sel i).1 := by
          have hneH := H.hostG.proper (H.subH_le hadjH)
          have hneP := P.hostSide_adj flip ((P.mem_children_iff origin fk.x (fk.sel i).1).mp (fk.sel_mem_children i)).1
          rw [hs_x] at hneH
          exact bool_eq_of_ne_of_eq_not hneH hneP
        exact (subtreeL_isProb H P origin flip hK (fk.sel i).1 (y i) hdy hsy).2
      have hsum_om : ∑ w_om : (∀ i : Fin fk.k_om, SubLabels P n (P.downSubtree origin (fk.om i).1)),
          ∏ i : Fin fk.k_om, subtreeK H P origin K (fk.om i).1 x_img (w_om i) = 1 := by
        rw [← Fintype.prod_sum]
        refine Finset.prod_eq_one fun i _ => ?_
        have hch := fk.om_mem_children i
        have hco : (fk.om i).1 ≠ origin := by
          intro h0; have hp := (P.mem_children_iff origin fk.x (fk.om i).1).mp hch
          have h2 := hp.2; rw [h0, SimpleGraph.dist_self] at h2; omega
        have hpar : P.parent origin (fk.om i).1 = fk.x :=
          (P.eq_parent_of_isParent ((P.mem_children_iff origin fk.x (fk.om i).1).mp hch)).symm
        exact (subtreeK_isProb H P origin flip hK hco x_img hd_x (by rwa [hpar])).2
      simp_rw [hsum_sel, mul_one]
      rw [hsum_om, mul_one]
    · push Not at htr
      obtain ⟨a0, ha0⟩ := htr
      have ht0 : H.transP x_img (y a0) = 0 := le_antisymm ha0 (H.transP_nonneg _ _)
      have hprod0 : ∏ a : Fin fk.m, H.transP x_img (y a) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ a0) ht0
      simp only [hprod0, mul_zero, zero_mul]
  · have hnu0 : H.nuClass (P.hostSide flip fk.x) x_img = 0 :=
      le_antisymm (not_lt.mp hnu) (H.nuClass_nonneg _ _)
    simp only [hnu0, zero_mul]

/-- Corollary 2 of `marginal_jointExpLaw_fork_decomp`: exact Markov conditional factorization
for reinserting the omitted branches `omObs` given `(X_x, O_r)` (`powers.tex`, §6.4). -/
theorem marginal_fork_for_reinsert {n : ℕ} (H : PrunedHost n) (S : ScoreSystem H q)
    (flip : Bool) {K : LabelKernels P n} (hK : IsValidKernels H P flip K)
    (hK_down : ∀ z ∈ P.downSubtree origin fk.x, K z = stdLabelKernel H S P z)
    (hK_par : fk.k_u = 1 → K (P.parent origin fk.x) = stdLabelKernel H S P (P.parent origin fk.x))
    (x_img : Fin n) (o_r : fk.RedObs n)
    (w_om : ∀ i : Fin fk.k_om, SubLabels P n (P.downSubtree origin (fk.om i).1)) :
    marginal (jointExpLaw H P origin flip K)
      (fun ω => (ω.1 fk.x, fk.redObsOf ω, fk.omObs ω)) (x_img, o_r, w_om) =
    marginal (jointExpLaw H P origin flip K)
      (fun ω => (ω.1 fk.x, fk.redObsOf ω)) (x_img, o_r) *
      ∏ i : Fin fk.k_om, subtreeK H P origin K (fk.om i).1 x_img (w_om i) := by
  rcases o_r with ⟨⟨d, kd_o, ku_o⟩, y⟩
  let gd : Fin fk.k_d → Fin n := fun i => (kd_o i).1
  let od : ∀ i : Fin fk.k_d, DownRem P origin (fk.kd i).1 n := fun i => (kd_o i).2
  let gu : Fin fk.k_u → Fin n := fun i => (ku_o i).1
  let ou : ∀ _i : Fin fk.k_u, UpRem P origin u_F fk.x n := fun i => (ku_o i).2
  -- First express `marginal (X_x, O_r, omObs)` as `pref * ∏ i, subtreeK` by summing out `(vd, vu, w_sel)`.
  let pref : ℝ :=
    H.nuClass (P.hostSide flip fk.x) x_img *
      (∏ a : Fin fk.r0, H.transP x_img (d a)) *
      (∏ a : Fin fk.m, H.transP x_img (y a)) *
      (∑ vd : Fin fk.k_d → Fin n, ∏ i : Fin fk.k_d, H.transP x_img (vd i) * H.transP (vd i) (gd i) *
        downBranchRemLaw H S P origin (fk.kd i).1 (vd i) (od i)) *
      (∑ vu : Fin fk.k_u → Fin n, ∏ i : Fin fk.k_u, H.transP x_img (vu i) * H.transP (vu i) (gu i) *
        upBranchRemLaw H S P origin u_F fk.x (fk.x_ne_origin_of_fin_ku i) fk.hxF K (vu i) (ou i))
  have htriple : ∀ w_om' : (∀ i : Fin fk.k_om, SubLabels P n (P.downSubtree origin (fk.om i).1)),
      marginal (jointExpLaw H P origin flip K)
        (fun ω => (ω.1 fk.x, fk.redObsOf ω, fk.omObs ω)) (x_img, ((d, kd_o, ku_o), y), w_om') =
      pref * ∏ i : Fin fk.k_om, subtreeK H P origin K (fk.om i).1 x_img (w_om' i) := by
    intro w_om'
    rw [marginal_fst_eq_sum (jointExpLaw H P origin flip K)
      (fun ω => (ω.1 fk.x, fk.redObsOf ω, fk.omObs ω))
      (fun ω => ((fun i : Fin fk.k_d => ω.1 (fk.kd i).1),
                 (fun _i : Fin fk.k_u => ω.1 (P.parent origin fk.x)),
                 fk.selLabels ω))
      (x_img, ((d, kd_o, ku_o), y), w_om'),
      Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hterm : ∀ vd vu w_sel,
        marginal (jointExpLaw H P origin flip K)
          (fun ω => ((ω.1 fk.x, fk.redObsOf ω, fk.omObs ω),
            ((fun i : Fin fk.k_d => ω.1 (fk.kd i).1),
             (fun _i : Fin fk.k_u => ω.1 (P.parent origin fk.x)),
             fk.selLabels ω)))
          ((x_img, ((d, kd_o, ku_o), y), w_om'), (vd, vu, w_sel)) =
        (H.nuClass (P.hostSide flip fk.x) x_img *
          (∏ a : Fin fk.r0, H.transP x_img (d a)) *
          (∏ a : Fin fk.m, H.transP x_img (y a)) *
          (∏ i : Fin fk.k_d, H.transP x_img (vd i) * H.transP (vd i) (gd i) *
            downBranchRemLaw H S P origin (fk.kd i).1 (vd i) (od i)) *
          (∏ i : Fin fk.k_u, H.transP x_img (vu i) * H.transP (vu i) (gu i) *
            upBranchRemLaw H S P origin u_F fk.x (fk.x_ne_origin_of_fin_ku i) fk.hxF K (vu i) (ou i)) *
          (∏ i : Fin fk.k_om, subtreeK H P origin K (fk.om i).1 x_img (w_om' i))) *
        (∏ i : Fin fk.m, subtreeL H P origin K (fk.sel i).1 (y i) (w_sel i)) := by
      intro vd vu w_sel
      have heq : marginal (jointExpLaw H P origin flip K)
          (fun ω => ((ω.1 fk.x, fk.redObsOf ω, fk.omObs ω),
            ((fun i : Fin fk.k_d => ω.1 (fk.kd i).1),
             (fun _i : Fin fk.k_u => ω.1 (P.parent origin fk.x)),
             fk.selLabels ω)))
          ((x_img, ((d, kd_o, ku_o), y), w_om'), (vd, vu, w_sel)) =
          marginal (jointExpLaw H P origin flip K)
            (fun ω => (ω.1 fk.x, fk.dirSteps ω, fk.selImgs ω,
              (fun i : Fin fk.k_d => (ω.1 (fk.kd i).1, (fk.kdObs ω i).1, (fk.kdObs ω i).2)),
              (fun i : Fin fk.k_u => (ω.1 (P.parent origin fk.x), (fk.kuObs ω i).1, (fk.kuObs ω i).2)),
              fk.omObs ω, fk.selLabels ω))
            (x_img, d, y, (fun i => (vd i, gd i, od i)), (fun i => (vu i, gu i, ou i)), w_om', w_sel) := by
        classical
        unfold marginal
        refine Finset.sum_congr rfl fun ω _ => ?_
        have hiff : ((ω.1 fk.x, fk.redObsOf ω, fk.omObs ω),
            ((fun i : Fin fk.k_d => ω.1 (fk.kd i).1),
             (fun _i : Fin fk.k_u => ω.1 (P.parent origin fk.x)),
             fk.selLabels ω)) =
            ((x_img, ((d, kd_o, ku_o), y), w_om'), (vd, vu, w_sel)) ↔
            (ω.1 fk.x, fk.dirSteps ω, fk.selImgs ω,
              (fun i : Fin fk.k_d => (ω.1 (fk.kd i).1, (fk.kdObs ω i).1, (fk.kdObs ω i).2)),
              (fun i : Fin fk.k_u => (ω.1 (P.parent origin fk.x), (fk.kuObs ω i).1, (fk.kuObs ω i).2)),
              fk.omObs ω, fk.selLabels ω) =
            (x_img, d, y, (fun i => (vd i, gd i, od i)), (fun i => (vu i, gu i, ou i)), w_om', w_sel) := by
          unfold redObsOf baseObsOf
          constructor
          · intro h
            rcases Prod.mk.inj h with ⟨h1, h2⟩
            rcases Prod.mk.inj h1 with ⟨hx, h1'⟩
            rcases Prod.mk.inj h1' with ⟨hor, hom⟩
            rcases Prod.mk.inj hor with ⟨hbase, hy⟩
            rcases Prod.mk.inj hbase with ⟨hd, hbase'⟩
            rcases Prod.mk.inj hbase' with ⟨hkdo, hkuo⟩
            rcases Prod.mk.inj h2 with ⟨hvd, h2'⟩
            rcases Prod.mk.inj h2' with ⟨hvu, hsel⟩
            refine Prod.ext hx (Prod.ext hd (Prod.ext hy (Prod.ext ?_ (Prod.ext ?_ (Prod.ext hom hsel)))))
            · funext i
              exact Prod.ext (congrFun hvd i) (Prod.ext (congrArg Prod.fst (congrFun hkdo i))
                (congrArg Prod.snd (congrFun hkdo i)))
            · funext i
              exact Prod.ext (congrFun hvu i) (Prod.ext (congrArg Prod.fst (congrFun hkuo i))
                (congrArg Prod.snd (congrFun hkuo i)))
          · intro h
            rcases Prod.mk.inj h with ⟨hx, h2⟩
            rcases Prod.mk.inj h2 with ⟨hd, h3⟩
            rcases Prod.mk.inj h3 with ⟨hy, h4⟩
            rcases Prod.mk.inj h4 with ⟨hkd, h5⟩
            rcases Prod.mk.inj h5 with ⟨hku, h6⟩
            rcases Prod.mk.inj h6 with ⟨hom, hsel⟩
            refine Prod.ext (Prod.ext hx (Prod.ext (Prod.ext (Prod.ext hd (Prod.ext ?_ ?_)) hy) hom))
              (Prod.ext ?_ (Prod.ext ?_ hsel))
            · funext i; exact Prod.ext (congrArg (fun p => p.2.1) (congrFun hkd i))
                (congrArg (fun p => p.2.2) (congrFun hkd i))
            · funext i; exact Prod.ext (congrArg (fun p => p.2.1) (congrFun hku i))
                (congrArg (fun p => p.2.2) (congrFun hku i))
            · funext i; exact congrArg Prod.fst (congrFun hkd i)
            · funext i; exact congrArg Prod.fst (congrFun hku i)
        by_cases h : ((ω.1 fk.x, fk.redObsOf ω, fk.omObs ω),
            ((fun i : Fin fk.k_d => ω.1 (fk.kd i).1),
             (fun _i : Fin fk.k_u => ω.1 (P.parent origin fk.x)),
             fk.selLabels ω)) =
            ((x_img, ((d, kd_o, ku_o), y), w_om'), (vd, vu, w_sel))
        · simp [h, hiff.mp h]
        · simp [h, mt hiff.mpr h]
      rw [heq, fk.marginal_jointExpLaw_fork_decomp H S flip hK hK_down hK_par]
    simp_rw [hterm, ← Finset.mul_sum]
    by_cases hnu : 0 < H.nuClass (P.hostSide flip fk.x) x_img
    · obtain ⟨_, hs_x⟩ := H.degH_pos_of_nuClass_pos hnu
      by_cases htr : ∀ a : Fin fk.m, 0 < H.transP x_img (y a)
      · have hsum_sel : ∑ w_sel : (∀ i : Fin fk.m, SubLabels P n (P.downSubtree origin (fk.sel i).1)),
            ∏ i : Fin fk.m, subtreeL H P origin K (fk.sel i).1 (y i) (w_sel i) = 1 := by
          rw [← Fintype.prod_sum]
          refine Finset.prod_eq_one fun i _ => ?_
          have hadjH := H.adj_of_transP_pos (htr i)
          have hdy : 0 < H.degH (y i) := H.degH_pos_of_adj (H.subH.symm.symm _ _ hadjH)
          have hsy : H.hostG.side (y i) = P.hostSide flip (fk.sel i).1 := by
            have hneH := H.hostG.proper (H.subH_le hadjH)
            have hneP := P.hostSide_adj flip ((P.mem_children_iff origin fk.x (fk.sel i).1).mp (fk.sel_mem_children i)).1
            rw [hs_x] at hneH
            exact bool_eq_of_ne_of_eq_not hneH hneP
          exact (subtreeL_isProb H P origin flip hK (fk.sel i).1 (y i) hdy hsy).2
        simp_rw [hsum_sel, mul_one]
        dsimp only [pref]
        simp only [← Finset.sum_mul, ← Finset.mul_sum]
      · push Not at htr
        obtain ⟨a0, ha0⟩ := htr
        have ht0 : H.transP x_img (y a0) = 0 := le_antisymm ha0 (H.transP_nonneg _ _)
        have hprod0 : ∏ a : Fin fk.m, H.transP x_img (y a) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ a0) ht0
        dsimp only [pref]
        simp only [hprod0, mul_zero, zero_mul, Finset.sum_const_zero]
    · have hnu0 : H.nuClass (P.hostSide flip fk.x) x_img = 0 :=
        le_antisymm (not_lt.mp hnu) (H.nuClass_nonneg _ _)
      dsimp only [pref]
      simp only [hnu0, zero_mul, Finset.sum_const_zero]
  rw [htriple w_om]
  have hmarg_pair : marginal (jointExpLaw H P origin flip K)
      (fun ω => (ω.1 fk.x, fk.redObsOf ω)) (x_img, ((d, kd_o, ku_o), y)) = pref := by
    rw [marginal_fst_eq_sum (jointExpLaw H P origin flip K)
      (fun ω => (ω.1 fk.x, fk.redObsOf ω)) fk.omObs (x_img, ((d, kd_o, ku_o), y))]
    have heq2 : ∀ w_om', marginal (jointExpLaw H P origin flip K)
        (fun ω => ((ω.1 fk.x, fk.redObsOf ω), fk.omObs ω)) ((x_img, ((d, kd_o, ku_o), y)), w_om') =
        marginal (jointExpLaw H P origin flip K)
          (fun ω => (ω.1 fk.x, fk.redObsOf ω, fk.omObs ω)) (x_img, ((d, kd_o, ku_o), y), w_om') := by
      intro w_om'
      classical
      unfold marginal
      refine Finset.sum_congr rfl fun ω _ => ?_
      have hiff : ((ω.1 fk.x, fk.redObsOf ω), fk.omObs ω) = ((x_img, ((d, kd_o, ku_o), y)), w_om') ↔
          (ω.1 fk.x, fk.redObsOf ω, fk.omObs ω) = (x_img, ((d, kd_o, ku_o), y), w_om') := by
        simp [and_assoc]
      by_cases h : ((ω.1 fk.x, fk.redObsOf ω), fk.omObs ω) = ((x_img, ((d, kd_o, ku_o), y)), w_om')
      · simp [h, hiff.mp h]
      · simp [h, mt hiff.mpr h]
    simp_rw [heq2, htriple, ← Finset.mul_sum]
    by_cases hnu : 0 < H.nuClass (P.hostSide flip fk.x) x_img
    · obtain ⟨hd_x, hs_x⟩ := H.degH_pos_of_nuClass_pos hnu
      have hsum_om : ∑ w_om' : (∀ i : Fin fk.k_om, SubLabels P n (P.downSubtree origin (fk.om i).1)),
          ∏ i : Fin fk.k_om, subtreeK H P origin K (fk.om i).1 x_img (w_om' i) = 1 := by
        rw [← Fintype.prod_sum]
        refine Finset.prod_eq_one fun i _ => ?_
        have hch := fk.om_mem_children i
        have hco : (fk.om i).1 ≠ origin := by
          intro h0; have hp := (P.mem_children_iff origin fk.x (fk.om i).1).mp hch
          have h2 := hp.2; rw [h0, SimpleGraph.dist_self] at h2; omega
        have hpar : P.parent origin (fk.om i).1 = fk.x :=
          (P.eq_parent_of_isParent ((P.mem_children_iff origin fk.x (fk.om i).1).mp hch)).symm
        exact (subtreeK_isProb H P origin flip hK hco x_img hd_x (by rwa [hpar])).2
      rw [hsum_om, mul_one]
    · have hnu0 : H.nuClass (P.hostSide flip fk.x) x_img = 0 :=
        le_antisymm (not_lt.mp hnu) (H.nuClass_nonneg _ _)
      dsimp only [pref]
      simp only [hnu0, zero_mul]
  rw [hmarg_pair]

/-- Corollary 3 of `marginal_jointExpLaw_fork_decomp`: exact unrestricted recovery marginal
for `eq:recover` (`powers.tex`, §6.5):
`marginal (O_f, selLabels) (o_f, w_sel) = marginal O_f o_f * ∏ i, L_{J_i}(w_sel i | Y_i)`. -/
theorem marginal_fork_for_recover {n : ℕ} (H : PrunedHost n) (S : ScoreSystem H q)
    (flip : Bool) {K : LabelKernels P n} (hK : IsValidKernels H P flip K)
    (hK_down : ∀ z ∈ P.downSubtree origin fk.x, K z = stdLabelKernel H S P z)
    (hK_par : fk.k_u = 1 → K (P.parent origin fk.x) = stdLabelKernel H S P (P.parent origin fk.x))
    (o_f : fk.FullObs n)
    (w_sel : ∀ i : Fin fk.m, SubLabels P n (P.downSubtree origin (fk.sel i).1)) :
    marginal (jointExpLaw H P origin flip K)
      (fun ω => (fk.fullObsOf ω, fk.selLabels ω)) (o_f, w_sel) =
    marginal (jointExpLaw H P origin flip K) fk.fullObsOf o_f *
      ∏ i : Fin fk.m, subtreeL H P origin K (fk.sel i).1 (o_f.1.2 i) (w_sel i) := by
  rcases o_f with ⟨⟨⟨d, kd_o, ku_o⟩, y⟩, w_om⟩
  let gd : Fin fk.k_d → Fin n := fun i => (kd_o i).1
  let od : ∀ i : Fin fk.k_d, DownRem P origin (fk.kd i).1 n := fun i => (kd_o i).2
  let gu : Fin fk.k_u → Fin n := fun i => (ku_o i).1
  let ou : ∀ _i : Fin fk.k_u, UpRem P origin u_F fk.x n := fun i => (ku_o i).2
  let pref : ℝ :=
    ∑ x_img : Fin n,
      H.nuClass (P.hostSide flip fk.x) x_img *
        (∏ a : Fin fk.r0, H.transP x_img (d a)) *
        (∏ a : Fin fk.m, H.transP x_img (y a)) *
        (∑ vd : Fin fk.k_d → Fin n, ∏ i : Fin fk.k_d, H.transP x_img (vd i) * H.transP (vd i) (gd i) *
          downBranchRemLaw H S P origin (fk.kd i).1 (vd i) (od i)) *
        (∑ vu : Fin fk.k_u → Fin n, ∏ i : Fin fk.k_u, H.transP x_img (vu i) * H.transP (vu i) (gu i) *
          upBranchRemLaw H S P origin u_F fk.x (fk.x_ne_origin_of_fin_ku i) fk.hxF K (vu i) (ou i)) *
        (∏ i : Fin fk.k_om, subtreeK H P origin K (fk.om i).1 x_img (w_om i))
  have hpair : ∀ w_sel' : (∀ i : Fin fk.m, SubLabels P n (P.downSubtree origin (fk.sel i).1)),
      marginal (jointExpLaw H P origin flip K)
        (fun ω => (fk.fullObsOf ω, fk.selLabels ω)) ((((d, kd_o, ku_o), y), w_om), w_sel') =
      pref * ∏ i : Fin fk.m, subtreeL H P origin K (fk.sel i).1 (y i) (w_sel' i) := by
    intro w_sel'
    rw [marginal_fst_eq_sum (jointExpLaw H P origin flip K)
      (fun ω => (fk.fullObsOf ω, fk.selLabels ω))
      (fun ω => (ω.1 fk.x,
        (fun i : Fin fk.k_d => ω.1 (fk.kd i).1),
        (fun _i : Fin fk.k_u => ω.1 (P.parent origin fk.x))))
      ((((d, kd_o, ku_o), y), w_om), w_sel'),
      Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hterm : ∀ x_img vd vu,
        marginal (jointExpLaw H P origin flip K)
          (fun ω => ((fk.fullObsOf ω, fk.selLabels ω),
            (ω.1 fk.x, (fun i : Fin fk.k_d => ω.1 (fk.kd i).1),
              (fun _i : Fin fk.k_u => ω.1 (P.parent origin fk.x)))))
          (((((d, kd_o, ku_o), y), w_om), w_sel'), (x_img, vd, vu)) =
        (H.nuClass (P.hostSide flip fk.x) x_img *
          (∏ a : Fin fk.r0, H.transP x_img (d a)) *
          (∏ a : Fin fk.m, H.transP x_img (y a)) *
          (∏ i : Fin fk.k_d, H.transP x_img (vd i) * H.transP (vd i) (gd i) *
            downBranchRemLaw H S P origin (fk.kd i).1 (vd i) (od i)) *
          (∏ i : Fin fk.k_u, H.transP x_img (vu i) * H.transP (vu i) (gu i) *
            upBranchRemLaw H S P origin u_F fk.x (fk.x_ne_origin_of_fin_ku i) fk.hxF K (vu i) (ou i)) *
          (∏ i : Fin fk.k_om, subtreeK H P origin K (fk.om i).1 x_img (w_om i))) *
        (∏ i : Fin fk.m, subtreeL H P origin K (fk.sel i).1 (y i) (w_sel' i)) := by
      intro x_img vd vu
      have heq : marginal (jointExpLaw H P origin flip K)
          (fun ω => ((fk.fullObsOf ω, fk.selLabels ω),
            (ω.1 fk.x, (fun i : Fin fk.k_d => ω.1 (fk.kd i).1),
              (fun _i : Fin fk.k_u => ω.1 (P.parent origin fk.x)))))
          (((((d, kd_o, ku_o), y), w_om), w_sel'), (x_img, vd, vu)) =
          marginal (jointExpLaw H P origin flip K)
            (fun ω => (ω.1 fk.x, fk.dirSteps ω, fk.selImgs ω,
              (fun i : Fin fk.k_d => (ω.1 (fk.kd i).1, (fk.kdObs ω i).1, (fk.kdObs ω i).2)),
              (fun i : Fin fk.k_u => (ω.1 (P.parent origin fk.x), (fk.kuObs ω i).1, (fk.kuObs ω i).2)),
              fk.omObs ω, fk.selLabels ω))
            (x_img, d, y, (fun i => (vd i, gd i, od i)), (fun i => (vu i, gu i, ou i)), w_om, w_sel') := by
        classical
        unfold marginal
        refine Finset.sum_congr rfl fun ω _ => ?_
        have hiff : ((fk.fullObsOf ω, fk.selLabels ω),
            (ω.1 fk.x, (fun i : Fin fk.k_d => ω.1 (fk.kd i).1),
              (fun _i : Fin fk.k_u => ω.1 (P.parent origin fk.x)))) =
            (((((d, kd_o, ku_o), y), w_om), w_sel'), (x_img, vd, vu)) ↔
            (ω.1 fk.x, fk.dirSteps ω, fk.selImgs ω,
              (fun i : Fin fk.k_d => (ω.1 (fk.kd i).1, (fk.kdObs ω i).1, (fk.kdObs ω i).2)),
              (fun i : Fin fk.k_u => (ω.1 (P.parent origin fk.x), (fk.kuObs ω i).1, (fk.kuObs ω i).2)),
              fk.omObs ω, fk.selLabels ω) =
            (x_img, d, y, (fun i => (vd i, gd i, od i)), (fun i => (vu i, gu i, ou i)), w_om, w_sel') := by
          unfold fullObsOf redObsOf baseObsOf
          constructor
          · intro h
            rcases Prod.mk.inj h with ⟨h1, h2⟩
            rcases Prod.mk.inj h1 with ⟨hof, hsel⟩
            rcases Prod.mk.inj hof with ⟨hor, hom⟩
            rcases Prod.mk.inj hor with ⟨hbase, hy⟩
            rcases Prod.mk.inj hbase with ⟨hd, hbase'⟩
            rcases Prod.mk.inj hbase' with ⟨hkdo, hkuo⟩
            rcases Prod.mk.inj h2 with ⟨hx, h2'⟩
            rcases Prod.mk.inj h2' with ⟨hvd, hvu⟩
            refine Prod.ext hx (Prod.ext hd (Prod.ext hy (Prod.ext ?_ (Prod.ext ?_ (Prod.ext hom hsel)))))
            · funext i
              exact Prod.ext (congrFun hvd i) (Prod.ext (congrArg Prod.fst (congrFun hkdo i))
                (congrArg Prod.snd (congrFun hkdo i)))
            · funext i
              exact Prod.ext (congrFun hvu i) (Prod.ext (congrArg Prod.fst (congrFun hkuo i))
                (congrArg Prod.snd (congrFun hkuo i)))
          · intro h
            rcases Prod.mk.inj h with ⟨hx, h2⟩
            rcases Prod.mk.inj h2 with ⟨hd, h3⟩
            rcases Prod.mk.inj h3 with ⟨hy, h4⟩
            rcases Prod.mk.inj h4 with ⟨hkd, h5⟩
            rcases Prod.mk.inj h5 with ⟨hku, h6⟩
            rcases Prod.mk.inj h6 with ⟨hom, hsel⟩
            refine Prod.ext (Prod.ext (Prod.ext (Prod.ext (Prod.ext hd (Prod.ext ?_ ?_)) hy) hom) hsel)
              (Prod.ext hx (Prod.ext ?_ ?_))
            · funext i; exact Prod.ext (congrArg (fun p => p.2.1) (congrFun hkd i))
                (congrArg (fun p => p.2.2) (congrFun hkd i))
            · funext i; exact Prod.ext (congrArg (fun p => p.2.1) (congrFun hku i))
                (congrArg (fun p => p.2.2) (congrFun hku i))
            · funext i; exact congrArg Prod.fst (congrFun hkd i)
            · funext i; exact congrArg Prod.fst (congrFun hku i)
        by_cases h : ((fk.fullObsOf ω, fk.selLabels ω),
            (ω.1 fk.x, (fun i : Fin fk.k_d => ω.1 (fk.kd i).1),
              (fun _i : Fin fk.k_u => ω.1 (P.parent origin fk.x)))) =
            (((((d, kd_o, ku_o), y), w_om), w_sel'), (x_img, vd, vu))
        · simp [h, hiff.mp h]
        · simp [h, mt hiff.mpr h]
      rw [heq, fk.marginal_jointExpLaw_fork_decomp H S flip hK hK_down hK_par]
    simp_rw [hterm]
    dsimp only [pref]
    simp_rw [← Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun x_img _ => ?_
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
  rw [hpair w_sel]
  have hmarg_of : marginal (jointExpLaw H P origin flip K) fk.fullObsOf (((d, kd_o, ku_o), y), w_om) = pref := by
    rw [marginal_fst_eq_sum (jointExpLaw H P origin flip K) fk.fullObsOf fk.selLabels (((d, kd_o, ku_o), y), w_om)]
    simp_rw [hpair, ← Finset.mul_sum]
    by_cases hy_ok : ∀ i : Fin fk.m, 0 < H.degH (y i) ∧ H.hostG.side (y i) = P.hostSide flip (fk.sel i).1
    · have hsum_sel : ∑ w_sel' : (∀ i : Fin fk.m, SubLabels P n (P.downSubtree origin (fk.sel i).1)),
          ∏ i : Fin fk.m, subtreeL H P origin K (fk.sel i).1 (y i) (w_sel' i) = 1 := by
        rw [← Fintype.prod_sum]
        exact Finset.prod_eq_one fun i _ =>
          (subtreeL_isProb H P origin flip hK (fk.sel i).1 (y i) (hy_ok i).1 (hy_ok i).2).2
      rw [hsum_sel, mul_one]
    · push Not at hy_ok
      obtain ⟨i0, hi0⟩ := hy_ok
      have hpref0 : pref = 0 := by
        dsimp only [pref]
        refine Finset.sum_eq_zero fun x_img _ => ?_
        by_cases hnu : 0 < H.nuClass (P.hostSide flip fk.x) x_img
        · obtain ⟨_, hs_x⟩ := H.degH_pos_of_nuClass_pos hnu
          have ht0 : H.transP x_img (y i0) = 0 := by
            by_contra hne
            have htpos : 0 < H.transP x_img (y i0) :=
              lt_of_le_of_ne (H.transP_nonneg _ _) (Ne.symm hne)
            have hadjH := H.adj_of_transP_pos htpos
            have hdy : 0 < H.degH (y i0) := H.degH_pos_of_adj (H.subH.symm.symm _ _ hadjH)
            have hsy : H.hostG.side (y i0) = P.hostSide flip (fk.sel i0).1 := by
              have hneH := H.hostG.proper (H.subH_le hadjH)
              have hneP := P.hostSide_adj flip
                ((P.mem_children_iff origin fk.x (fk.sel i0).1).mp (fk.sel_mem_children i0)).1
              rw [hs_x] at hneH
              exact bool_eq_of_ne_of_eq_not hneH hneP
            exact hi0 hdy hsy
          have hprod0 : ∏ a : Fin fk.m, H.transP x_img (y a) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i0) ht0
          simp only [hprod0, mul_zero, zero_mul]
        · have hnu0 : H.nuClass (P.hostSide flip fk.x) x_img = 0 :=
            le_antisymm (not_lt.mp hnu) (H.nuClass_nonneg _ _)
          simp only [hnu0, zero_mul]
      rw [hpref0, zero_mul]
  rw [hmarg_of]

end ForkData

end Sec6_4_Factorizations

/-! ## Section 7B: Section 6.5 — Shared Core C (`fork_reinsert_and_recover`) -/

section Sec6_5_CoreC

lemma InductionContext.wSet_downSubtree_le_one (ctx : InductionContext) (u : ctx.I) :
    ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin u) ≤ 1 :=
  ctx.hbal (ctx.P.downSubtree ctx.origin u) (ctx.P.downSubtree_isConnectedSub_ind ctx.origin u)

/-- Branch price `a_L = min(α, w(L)/h - β(L))` (`powers.tex`, `eq:price`). -/
noncomputable def branchPrice (ctx : InductionContext) (u : ctx.I) (h : ℝ) : ℝ :=
  min (rankAlpha ctx.lam)
    (ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin u) / h -
      ctx.P.betaSet ctx.q h ctx.lam (ctx.P.downSubtree ctx.origin u))

/-- Fork comparison exponent `P_*` (`powers.tex`, `eq:reinsert`). -/
noncomputable def forkPStar (ctx : InductionContext) {u_F : ctx.I}
    (fk : ForkData ctx.P ctx.origin u_F ctx.q) (h : ℝ) : ℝ :=
  if h ≤ 0 then 0
  else if ctx.q = 3 then
    (fk.m : ℝ) + ∑ L ∈ fk.I_om ∪ fk.I_kd, branchPrice ctx L h
  else
    ((fk.m : ℝ) / ((ctx.q - fk.r0 : ℕ) : ℝ)) *
      (1 + rankAlpha ctx.lam * (fk.k_d : ℝ) + 2 * gamma ctx.q * (fk.k_u : ℝ))

/-- Selected-child saving `H_i = β(J_i) + (1 - w(J_i)) / h` (`powers.tex`, `eq:H`). -/
noncomputable def forkH (ctx : InductionContext) (u : ctx.I) (h : ℝ) : ℝ :=
  ctx.P.betaSet ctx.q h ctx.lam (ctx.P.downSubtree ctx.origin u) +
    (1 - ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin u)) / h

/-- Residual exponent `R_* = P_* - ∑_{i : Fin m} H_i` (`powers.tex`, `eq:H`). -/
noncomputable def forkRStar (ctx : InductionContext) {u_F : ctx.I}
    (fk : ForkData ctx.P ctx.origin u_F ctx.q) (h : ℝ) : ℝ :=
  forkPStar ctx fk h - ∑ i : Fin fk.m, forkH ctx (fk.sel i).1 h

/-- **Shared Core C (`fork_reinsert_and_recover`, `powers.tex` §§6.4–6.5, 8.3):**
Applies Lemma 7 (`lemma_comparison`), Markov reinsertion (`markov_reinsert_omitted`), and
selected-image recovery (`eq:recover`, `first_image_bound`) on ANY probability sequence `Ω`
with `π`-marginal `jointExpLaw K` agreeing with `stdLabelKernel` on `downSubtree origin fk.x`
and `parent origin fk.x` (when `k_u = 1`). Rules out `h = 0` and `R_* ≤ 0`, returning a positive
subevent `G_0` with `0 < h`, `0 < R_*`, and (when `q = 3, m = 1, e = 1`) the factored `ν(c) * ρ_lab`
comparison bound for §8.4. -/
theorem fork_reinsert_and_recover (ctx : InductionContext) (inp : InductionInputs ctx)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (K : ∀ j, LabelKernels ctx.P (ctx.n (φ j)))
    (hK_valid : ∀ j, IsValidKernels (ctx.H (φ j)) ctx.P ctx.flip (K j))
    (Ω : ProbSeq.{0})
    (π π_ref : ∀ j, Ω.Ω j → (ctx.I → Fin (ctx.n (φ j))) × AllLabels ctx.P (ctx.n (φ j)))
    (hπ_marg : ∀ j, marginal (Ω.law j) (π j) =
      jointExpLaw (ctx.H (φ j)) ctx.P ctx.origin ctx.flip (K j))
    (u_F : ctx.I)
    (fk : ForkData ctx.P ctx.origin u_F ctx.q)
    (hK_down : ∀ j z, z ∈ ctx.P.downSubtree ctx.origin fk.x →
      K j z = stdLabelKernel (ctx.H (φ j)) (ctx.S (φ j)) ctx.P z)
    (hK_par : fk.k_u = 1 → ∀ j,
      K j (ctx.P.parent ctx.origin fk.x) =
        stdLabelKernel (ctx.H (φ j)) (ctx.S (φ j)) ctx.P (ctx.P.parent ctx.origin fk.x))
    (hπ_ref_walk : ∀ j ω, (π_ref j ω).1 = (π j ω).1)
    (hπ_ref_down : ∀ j ω z, z ∈ ctx.P.downSubtree ctx.origin fk.x → (π_ref j ω).2 z = (π j ω).2 z)
    (hπ_ref_par : fk.k_u = 1 → ∀ j ω,
      (π_ref j ω).2 (ctx.P.parent ctx.origin fk.x) = (π j ω).2 (ctx.P.parent ctx.origin fk.x))
    (E : ∀ j, Ω.Ω j → Prop)
    (hE_pos : PositiveEvent Ω E)
    (hE_rank : ∀ j ω, E j ω → inp.rankSortEvent (φ j) (π_ref j ω))
    (hE_dist : ∀ j ω, E j ω → AllDistinct (π j ω).1 (π j ω).2)
    (g_sel : ∀ j, Fin fk.m → ctx.SubtreeRecord u_F (φ j) → Fin (ctx.n (φ j)))
    (hpred_sel : ∀ j ω, E j ω → ∀ i : Fin fk.m,
      (π j ω).1 (fk.sel i).1 = g_sel j i (ctx.subtreeRecordOf u_F (φ j) (π j ω)))
    (hdiff_kd : ∀ i : Fin fk.k_d, IsDiffuse Ω E
      (fun j ω => (π j ω).1 (fk.kd i).1)
      (fun j ω => ctx.subtreeRecordOf u_F (φ j) (π j ω)))
    (hdiff_ku : ∀ _i : Fin fk.k_u, IsDiffuse Ω E
      (fun j ω => (π j ω).1 (ctx.P.parent ctx.origin fk.x))
      (fun j ω => ctx.subtreeRecordOf u_F (φ j) (π j ω)))
    (hIH_om : ∀ i : Fin fk.k_om,
      ArbitrarilySmallLoss Ω E
        (fun j ω => ctx.stdLikRatio (φ j) (fk.om i).1 (π j ω))
        (fun j ω => ((ctx.H (φ j)).M ctx.lam)⁻¹ *
          (ctx.H (φ j)).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin (fk.om i).1)) *
          (inp.tau (φ j) (π j ω).1) ^ (-ctx.P.betaSet ctx.q
            (slopeH (ctx.H (φ j)).p (inp.tau (φ j) (π j ω).1)) ctx.lam
            (ctx.P.downSubtree ctx.origin (fk.om i).1))))
    (hIH_sel_ch : ∀ (i : Fin fk.m) (c : ctx.P.children ctx.origin (fk.sel i).1),
      ArbitrarilySmallLoss Ω E
        (fun j ω => ctx.stdLikRatio (φ j) c.1 (π j ω))
        (fun j ω => ((ctx.H (φ j)).M ctx.lam)⁻¹ *
          (ctx.H (φ j)).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin c.1)) *
          (inp.tau (φ j) (π j ω).1) ^ (-ctx.P.betaSet ctx.q
            (slopeH (ctx.H (φ j)).p (inp.tau (φ j) (π j ω).1)) ctx.lam
            (ctx.P.downSubtree ctx.origin c.1))))
    (hfixed_h :
      (∀ j ω, E j ω →
        slopeH (ctx.H (φ j)).p (inp.tau (φ j) (π j ω).1) = 0 ∧ fk.k_om = 0) ∨
      (∀ j ω, E j ω →
        0 < slopeH (ctx.H (φ j)).p (inp.tau (φ j) (π j ω).1) ∧
        (ctx.q ≠ 3 → fk.k_om = 0) ∧
        (ctx.q = 3 →
          (∀ i : Fin fk.k_om,
            ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin (fk.om i).1) /
                slopeH (ctx.H (φ j)).p (inp.tau (φ j) (π j ω).1) -
              ctx.P.betaSet ctx.q (slopeH (ctx.H (φ j)).p (inp.tau (φ j) (π j ω).1)) ctx.lam
                (ctx.P.downSubtree ctx.origin (fk.om i).1) ≤ rankAlpha ctx.lam) ∧
          (∀ i : Fin fk.k_d,
            rankAlpha ctx.lam ≤
            ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin (fk.kd i).1) /
                slopeH (ctx.H (φ j)).p (inp.tau (φ j) (π j ω).1) -
              ctx.P.betaSet ctx.q (slopeH (ctx.H (φ j)).p (inp.tau (φ j) (π j ω).1)) ctx.lam
                (ctx.P.downSubtree ctx.origin (fk.kd i).1))))) :
    ∃ (j₀ : ℕ) (G_0 : ∀ j, (Ω.subseq (fun j => j + j₀)).Ω j → Prop) (C_tot : ℝ),
      0 < C_tot ∧
      PositiveEvent (Ω.subseq (fun j => j + j₀)) G_0 ∧
      (∀ j ω, G_0 j ω →
        E (j + j₀) ω ∧
        0 < Ω.law (j + j₀) ω ∧
        (ctx.H (φ (j + j₀))).p < 1 ∧
        1 ≤ (ctx.H (φ (j + j₀))).M ctx.lam ∧
        0 < slopeH (ctx.H (φ (j + j₀))).p (inp.tau (φ (j + j₀)) (π (j + j₀) ω).1) ∧
        0 < forkRStar ctx fk
          (slopeH (ctx.H (φ (j + j₀))).p (inp.tau (φ (j + j₀)) (π (j + j₀) ω).1))) ∧
      (ctx.q = 3 → fk.m = 1 → fk.e = 1 →
        ∃ ρ_lab : ∀ j,
          SubLabels ctx.P (ctx.n (φ (j + j₀))) (ctx.P.downSubtree ctx.origin u_F) → ℝ,
          (∀ j, IsProb (ρ_lab j)) ∧
          ∀ j ω, G_0 j ω →
            prob (Ω.law (j + j₀)) (fun ω' => G_0 j ω' ∧
                ctx.subtreeRecordOf u_F (φ (j + j₀)) (π (j + j₀) ω') =
                ctx.subtreeRecordOf u_F (φ (j + j₀)) (π (j + j₀) ω)) ≤
              C_tot * ((ctx.H (φ (j + j₀))).M ctx.lam)⁻¹ *
                (ctx.H (φ (j + j₀))).nuClass
                  (ctx.P.hostSide ctx.flip (ctx.P.parent ctx.origin u_F))
                  ((π (j + j₀) ω).1 (ctx.P.parent ctx.origin u_F)) *
                ρ_lab j (restrictLabels (ctx.P.downSubtree ctx.origin u_F) (π (j + j₀) ω).2) *
                (inp.tau (φ (j + j₀)) (π (j + j₀) ω).1) ^
                  forkRStar ctx fk
                    (slopeH (ctx.H (φ (j + j₀))).p (inp.tau (φ (j + j₀)) (π (j + j₀) ω).1))) := by
  classical
  -- Step 0: Useful host-side identities at `fk.x` and `prob` index-transport helper.
  have hprob_idx : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) (P₁ : Ω.Ω k₁ → Prop) (P₂ : Ω.Ω k₂ → Prop),
      (∀ ω, P₁ ω ↔ P₂ (cast (by rw [hk]) ω)) → prob (Ω.law k₁) P₁ = prob (Ω.law k₂) P₂ := by
    rintro k₁ _ rfl P₁ P₂ hiff; exact prob_congr (fun _ => rfl) hiff
  set bX : Bool := ctx.P.hostSide ctx.flip fk.x
  have hchild_side : ∀ c ∈ ctx.P.children ctx.origin fk.x, ctx.P.hostSide ctx.flip c = !bX := by
    intro c hc
    have hne := ctx.P.hostSide_adj ctx.flip ((ctx.P.mem_children_iff ctx.origin fk.x c).mp hc).1
    cases h1 : ctx.P.hostSide ctx.flip fk.x <;> cases h2 : ctx.P.hostSide ctx.flip c <;>
      simp_all [bX]
  have hpar_side : ∀ (hxo : fk.x ≠ ctx.origin),
      ctx.P.hostSide ctx.flip (ctx.P.parent ctx.origin fk.x) = !bX := by
    intro hxo
    have hne := ctx.P.hostSide_adj ctx.flip (ctx.P.isParent_parent ctx.origin hxo).1
    cases h1 : ctx.P.hostSide ctx.flip fk.x <;>
      cases h2 : ctx.P.hostSide ctx.flip (ctx.P.parent ctx.origin fk.x) <;> simp_all [bX]
  -- Deterministic factorization of `redObsOf` from `W = subtreeRecordOf u_F` on `E`.
  have hred_fac : ∀ j, ∃ fR : ctx.SubtreeRecord u_F (φ j) → fk.RedObs (ctx.n (φ j)),
      ∀ ω, E j ω → fk.redObsOf (π j ω) = fR (ctx.subtreeRecordOf u_F (φ j) (π j ω)) := by
    intro j
    refine ⟨fun w => ((fk.toFullRecord (ctx.n (φ j)) w).1, fun i => g_sel j i w), fun ω hEω => ?_⟩
    have hto := fk.toFullRecord_eq_fullRecordOf (π j ω)
    have hbase : (fk.toFullRecord (ctx.n (φ j)) (ctx.subtreeRecordOf u_F (φ j) (π j ω))).1 =
        fk.baseObsOf (π j ω) := congrArg Prod.fst hto
    refine Prod.ext hbase.symm ?_
    funext i
    exact hpred_sel j ω hEω i
  -- Step 1: Apply Paired Comparison (Lemma 7 / `inp.lemma_comparison`).
  have hcomp_exists := inp.lemma_comparison φ hφ Ω fk.r0 fk.m fk.k_d fk.k_u bX
    fk.hm_pos fk.r0_add_m_le fk.k_u_le_one
    (fun i j => DownRem ctx.P ctx.origin (fk.kd i).1 (ctx.n (φ j)))
    (fun _ j => UpRem ctx.P ctx.origin u_F fk.x (ctx.n (φ j)))
    (fun j ω => (π j ω).1 fk.x)
    (fun j ω => fk.dirSteps (π j ω))
    (fun j ω => fk.selImgs (π j ω))
    (fun i j ω => (π j ω).1 (fk.kd i).1)
    (fun i j ω => (fk.kdObs (π j ω) i).1)
    (fun i j ω => (fk.kdObs (π j ω) i).2)
    (fun i j => downBranchRemLaw (ctx.H (φ j)) (ctx.S (φ j)) ctx.P ctx.origin (fk.kd i).1)
    (fun _ j ω => (π j ω).1 (ctx.P.parent ctx.origin fk.x))
    (fun i j ω => (fk.kuObs (π j ω) i).1)
    (fun i j ω => (fk.kuObs (π j ω) i).2)
    (fun i j => upBranchRemLaw (ctx.H (φ j)) (ctx.S (φ j)) ctx.P ctx.origin u_F fk.x
      (fk.x_ne_origin_of_fin_ku i) fk.hxF (K j))
    (fun j ω => inp.tau (φ j) (π j ω).1) E
    (fun i j v hd hs => downBranchRemLaw_isProb (ctx.H (φ j)) (ctx.S (φ j)) ctx.P ctx.origin ctx.flip
      ctx.r_le_q (fk.kd i).1 hd (by rw [hs, hchild_side _ (fk.kd_mem_children i)]))
    (fun i j v hd hs =>
      have hku1 : fk.k_u = 1 := by have := i.2; have := fk.k_u_le_one; omega
      upBranchRemLaw_isProb (ctx.H (φ j)) (ctx.S (φ j)) ctx.P ctx.origin u_F fk.x ctx.flip
        (fk.x_ne_origin_of_fin_ku i) fk.hxF (hK_valid j) ctx.r_le_q
        (fk.parent_isB (fk.x_ne_origin_of_fin_ku i)) (hK_par hku1 j) hd
        (by rw [hs, hpar_side (fk.x_ne_origin_of_fin_ku i)]))
    (fun j x d y vd gd od vu gu ou => by
      rw [ForkData.marginal_comp_fun (Ω.law j) (π j)
        (fun ω => (ω.1 fk.x, fk.dirSteps ω, fk.selImgs ω,
          (fun i : Fin fk.k_d => (ω.1 (fk.kd i).1, (fk.kdObs ω i).1, (fk.kdObs ω i).2)),
          (fun i : Fin fk.k_u => (ω.1 (ctx.P.parent ctx.origin fk.x), (fk.kuObs ω i).1, (fk.kuObs ω i).2)))),
        hπ_marg j]
      exact fk.marginal_fork_for_comparison (ctx.H (φ j)) (ctx.S (φ j)) ctx.flip (hK_valid j)
        (hK_down j) (fun h => hK_par h j) x d y vd gd od vu gu ou)
    hE_pos
    (fun j ω hEω => by
      have hrank := hE_rank j ω hEω
      have hw_eq := hπ_ref_walk j ω
      refine ⟨by rw [← hw_eq]; exact (inp.tau_bounds (φ j) (π_ref j ω) hrank).1,
        fk.dirSteps_selImgs_injective_of_allDistinct (hE_dist j ω hEω),
        by rw [← hw_eq]; exact inp.rank_A_low (φ j) (π_ref j ω) hrank fk.x fk.hxA fk.hr_lt,
        fun i => ?_, fun i => ?_⟩
      · have hch := fk.kd_mem_children i
        have hiB := fk.child_isB hch
        have hio : (fk.kd i).1 ≠ ctx.origin := by
          intro h0; have hp := (ctx.P.mem_children_iff ctx.origin fk.x (fk.kd i).1).mp hch
          have h2 := hp.2; rw [h0, SimpleGraph.dist_self] at h2; omega
        have hpar_eq : ctx.P.parent ctx.origin (fk.kd i).1 = fk.x :=
          (ctx.P.eq_parent_of_isParent ((ctx.P.mem_children_iff ctx.origin fk.x (fk.kd i).1).mp hch)).symm
        have hsort := inp.sort_downward_branch (φ j) (π_ref j ω) hrank (fk.kd i).1 hiB hio
          (by rw [hpar_eq]; exact fk.hr_lt)
        rw [hpar_eq, hchild_side _ hch] at hsort
        have hsub_i : ctx.P.downSubtree ctx.origin (fk.kd i).1 ⊆ ctx.P.downSubtree ctx.origin fk.x :=
          (ctx.P.downSubtree_child_ssubset hch).subset
        have hfkd : (π_ref j ω).2 (fk.kd i).1 = (π j ω).2 (fk.kd i).1 :=
          hπ_ref_down j ω (fk.kd i).1 (hsub_i (ctx.P.self_mem_downSubtree ctx.origin _))
        have hrem_eq : downBranchRem ctx.P ctx.origin (fk.kd i).1 (π_ref j ω).2 =
            downBranchRem ctx.P ctx.origin (fk.kd i).1 (π j ω).2 := by
          refine Prod.ext (congrArg (tailLabel ctx.P (fk.kd i).1) hfkd) ?_
          funext z
          exact hπ_ref_down j ω z.1 (hsub_i (Finset.mem_of_mem_erase z.2))
        have hfl_tau := inp.sort_first_label_tau (φ j) (π_ref j ω) hrank (fk.kd i).1 hiB
        rw [hw_eq, hfkd] at hfl_tau
        rw [hw_eq, hfkd, hrem_eq] at hsort
        exact ⟨hfl_tau, hsort.1, hsort.2⟩
      · have hku1 : fk.k_u = 1 := by have := i.2; have := fk.k_u_le_one; omega
        have hfl := inp.sort_first_label_tau (φ j) (π_ref j ω) hrank (ctx.P.parent ctx.origin fk.x)
          (fk.parent_isB (fk.x_ne_origin_of_fin_ku i))
        rw [hw_eq, hπ_ref_par hku1 j ω] at hfl
        exact hfl)
    (fun i => (hdiff_kd i).of_factor hred_fac)
    (fun i => (hdiff_ku i).of_factor hred_fac)
  obtain ⟨μ, hμ_prob, hμ_prod, hcomp_loss⟩ := hcomp_exists
  -- Step 2: Apply Markov reinsertion (`markov_reinsert_omitted`) for `omObs`.
  have hreins_loss : ArbitrarilySmallLoss Ω E
      (fun j ω => marginal (Ω.law j) (fun ω' => (fk.redObsOf (π j ω'), fk.omObs (π j ω')))
        (fk.redObsOf (π j ω), fk.omObs (π j ω)))
      (fun j ω => marginal (Ω.law j) (fun ω' => fk.redObsOf (π j ω')) (fk.redObsOf (π j ω)) *
        ∏ i : Fin fk.k_om, subtreeK (ctx.H (φ j)) ctx.P ctx.origin (K j) (fk.om i).1
          ((π j ω).1 fk.x) (fk.omObs (π j ω) i)) :=
    markov_reinsert_omitted Ω
      (fun j => Fin (ctx.n (φ j)))
      (fun j => fk.RedObs (ctx.n (φ j)))
      (fun j => ∀ i : Fin fk.k_om, SubLabels ctx.P (ctx.n (φ j)) (ctx.P.downSubtree ctx.origin (fk.om i).1))
      (fun j ω => (π j ω).1 fk.x)
      (fun j ω => fk.redObsOf (π j ω))
      (fun j ω => fk.omObs (π j ω))
      (fun j u d => ∏ i : Fin fk.k_om, subtreeK (ctx.H (φ j)) ctx.P ctx.origin (K j) (fk.om i).1 u (d i))
      (fun j u d => Finset.prod_nonneg fun i _ => subtreeK_nonneg _ _ _ (hK_valid j).1 _ _ _)
      (fun j u o d => by
        rw [ForkData.marginal_comp_fun (Ω.law j) (π j) (fun ω => (ω.1 fk.x, fk.redObsOf ω, fk.omObs ω)),
          ForkData.marginal_comp_fun (Ω.law j) (π j) (fun ω => (ω.1 fk.x, fk.redObsOf ω)),
          hπ_marg j]
        exact fk.marginal_fork_for_reinsert (ctx.H (φ j)) (ctx.S (φ j)) ctx.flip (hK_valid j)
          (hK_down j) (fun h => hK_par h j) u o d)
      E
  -- Step 3: Impose `0 < law`, `hcomp_loss`, `hreins_loss`, `hIH_om`, `hIH_sel_ch`, and `p < 1 ∧ 1 ≤ M`.
  have hE_law_pos : PositiveEvent Ω (fun j ω => E j ω ∧ 0 < Ω.law j ω) :=
    hE_pos.inter_law_pos
  let AllIdx := Unit ⊕ Unit ⊕ Fin fk.k_om ⊕ (Σ i : Fin fk.m, ctx.P.children ctx.origin (fk.sel i).1)
  let P_all : AllIdx → ℝ → ∀ j, Ω.Ω j → Prop := fun idx C j ω =>
    match idx with
    | Sum.inl () =>
      marginal (Ω.law j) (fun ω' => fk.redObsOf (π j ω')) (fk.redObsOf (π j ω)) ≤
        C * ((inp.tau (φ j) (π j ω).1) ^
          (((fk.m : ℝ) / ((ctx.q - fk.r0 : ℕ) : ℝ)) *
            (1 + rankAlpha ctx.lam * (fk.k_d : ℝ) + 2 * gamma ctx.q * (fk.k_u : ℝ))) *
          μ j (fk.baseObsOf (π j ω)) *
          ∏ i : Fin fk.m, (ctx.H (φ j)).nuClass (!bX) (fk.selImgs (π j ω) i))
    | Sum.inr (Sum.inl ()) =>
      marginal (Ω.law j) (fun ω' => fk.fullObsOf (π j ω')) (fk.fullObsOf (π j ω)) ≤
        C * (marginal (Ω.law j) (fun ω' => fk.redObsOf (π j ω')) (fk.redObsOf (π j ω)) *
          ∏ i : Fin fk.k_om, subtreeK (ctx.H (φ j)) ctx.P ctx.origin (K j) (fk.om i).1
            ((π j ω).1 fk.x) (fk.omObs (π j ω) i))
    | Sum.inr (Sum.inr (Sum.inl i)) =>
      ctx.stdLikRatio (φ j) (fk.om i).1 (π j ω) ≤
        C * (((ctx.H (φ j)).M ctx.lam)⁻¹ *
          (ctx.H (φ j)).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin (fk.om i).1)) *
          (inp.tau (φ j) (π j ω).1) ^ (-ctx.P.betaSet ctx.q
            (slopeH (ctx.H (φ j)).p (inp.tau (φ j) (π j ω).1)) ctx.lam
            (ctx.P.downSubtree ctx.origin (fk.om i).1)))
    | Sum.inr (Sum.inr (Sum.inr p)) =>
      ctx.stdLikRatio (φ j) p.2.1 (π j ω) ≤
        C * (((ctx.H (φ j)).M ctx.lam)⁻¹ *
          (ctx.H (φ j)).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin p.2.1)) *
          (inp.tau (φ j) (π j ω).1) ^ (-ctx.P.betaSet ctx.q
            (slopeH (ctx.H (φ j)).p (inp.tau (φ j) (π j ω).1)) ctx.lam
            (ctx.P.downSubtree ctx.origin p.2.1)))
  have hP_all : ∀ idx ∈ (Finset.univ : Finset AllIdx),
      HoldsOutsideSmallLoss Ω (fun j ω => E j ω ∧ 0 < Ω.law j ω) (P_all idx) := by
    intro idx _
    rcases idx with ⟨⟩ | ⟨⟩ | i | p
    · exact hcomp_loss.mono_event (fun _ _ h => h.1)
    · exact hreins_loss.mono_event (fun _ _ h => h.1)
    · exact (hIH_om i).mono_event (fun _ _ h => h.1)
    · exact (hIH_sel_ch p.1 p.2).mono_event (fun _ _ h => h.1)
  obtain ⟨C_all, j_sl, hC_all_pos, hE_sl_pos⟩ :=
    PositiveEvent.inter_finset_holdsOutsideSmallLoss Finset.univ hE_law_pos hP_all
  obtain ⟨j_pM, hj_pM⟩ := eventually_p_lt_one_and_M_ge_one ctx
  let j_base := max j_sl j_pM
  -- Raw (unshifted) event & comparison laws indexed by arbitrary `k : ℕ`, eliminating all `cast`s.
  let G_raw : ∀ k, Ω.Ω k → Prop := fun k ω =>
    (E k ω ∧ 0 < Ω.law k ω) ∧ ∀ idx : AllIdx, P_all idx (C_all idx) k ω
  let Ω_b := Ω.subseq (fun j => j + j_base)
  let G_b : ∀ j, Ω_b.Ω j → Prop := fun j ω => G_raw (j + j_base) ω
  have hGb_pos : PositiveEvent Ω_b G_b := by
    rcases hE_sl_pos with ⟨ε, hε, hb⟩
    refine ⟨ε, hε, fun j => ?_⟩
    have hj := hb (j + (j_base - j_sl))
    change ε ≤ prob (Ω.law (j + (j_base - j_sl) + j_sl))
      (fun ω => (E _ ω ∧ 0 < Ω.law _ ω) ∧ ∀ idx ∈ Finset.univ, P_all idx (C_all idx) _ ω) at hj
    change ε ≤ prob (Ω.law (j + j_base)) (G_raw (j + j_base))
    have hidx : j + (j_base - j_sl) + j_sl = j + j_base := by omega
    rw [← hprob_idx hidx _ (G_raw (j + j_base)) (fun ω => by
      have : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (ω₁ : Ω.Ω k₁),
          ((E k₁ ω₁ ∧ 0 < Ω.law k₁ ω₁) ∧ ∀ idx ∈ Finset.univ, P_all idx (C_all idx) k₁ ω₁) ↔
          G_raw k₂ (cast (by rw [hk]) ω₁) := by rintro k₁ _ rfl ω₁; simp [G_raw]
      exact this _ _ hidx ω)]
    exact hj
  -- Define `C_tot`, `ρ_full_raw`, `ρ_star_raw`.
  let C_c : ℝ := C_all (Sum.inl ())
  let C_r : ℝ := C_all (Sum.inr (Sum.inl ()))
  let C_om : Fin fk.k_om → ℝ := fun i => C_all (Sum.inr (Sum.inr (Sum.inl i)))
  let C_sc : ∀ (i : Fin fk.m), ctx.P.children ctx.origin (fk.sel i).1 → ℝ :=
    fun i c => C_all (Sum.inr (Sum.inr (Sum.inr ⟨i, c⟩)))
  have hCc_pos : 0 < C_c := hC_all_pos _ (Finset.mem_univ _)
  have hCr_pos : 0 < C_r := hC_all_pos _ (Finset.mem_univ _)
  have hCom_pos : ∀ i, 0 < C_om i := fun i => hC_all_pos _ (Finset.mem_univ _)
  have hCsc_pos : ∀ i c, 0 < C_sc i c := fun i c => hC_all_pos _ (Finset.mem_univ _)
  let C_tot : ℝ := C_r * C_c * (∏ i : Fin fk.k_om, C_om i) *
    (∏ i : Fin fk.m, ctx.cNuHi * ctx.cLab * ∏ c : ctx.P.children ctx.origin (fk.sel i).1, C_sc i c)
  have hC_tot_pos : 0 < C_tot :=
    mul_pos (mul_pos (mul_pos hCr_pos hCc_pos) (Finset.prod_pos fun i _ => hCom_pos i))
      (Finset.prod_pos fun i _ => mul_pos (mul_pos ctx.cNuHi_pos ctx.cLab_pos)
        (Finset.prod_pos fun c _ => hCsc_pos i c))
  let ρ_full_raw : ∀ k, fk.FullRecord (ctx.n (φ k)) → ℝ := fun k rec =>
    μ k rec.1 *
    (∏ i : Fin fk.k_om, ctx.stdSigma (φ k) (fk.om i).1 (rec.2.1 i)) *
    (∏ i : Fin fk.m, ctx.qStarLaw (φ k) (fk.sel i).1
      (stdLabelComp (ctx.H (φ k)) (ctx.S (φ k)) ctx.P ctx.flip (fk.sel i).1)
      (rec.2.2 i))
  have hρ_full_prob : ∀ k, IsProb (ρ_full_raw k) := fun k => by
    refine ⟨fun rec => mul_nonneg (mul_nonneg ((hμ_prob k).1 _)
      (Finset.prod_nonneg fun i _ => ((ctx.stdExpSeq.isProb _).marginal _).1 _))
      (Finset.prod_nonneg fun i _ => (ctx.qStarLaw_isProb _ _
        (stdLabelComp_isProb _ _ _ _ ctx.r_le_q _)).1 _), ?_⟩
    dsimp only [ρ_full_raw]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ b : fk.BaseObs (ctx.n (φ k)),
        (∑ p : (∀ i : Fin fk.k_om, SubLabels ctx.P (ctx.n (φ k)) (ctx.P.downSubtree ctx.origin (fk.om i).1)) ×
            (∀ i : Fin fk.m, SubLabels ctx.P (ctx.n (φ k)) (ctx.P.downSubtree ctx.origin (fk.sel i).1)),
          μ k b * (∏ i : Fin fk.k_om, ctx.stdSigma (φ k) (fk.om i).1 (p.1 i)) *
            (∏ i : Fin fk.m, ctx.qStarLaw (φ k) (fk.sel i).1
              (stdLabelComp (ctx.H (φ k)) (ctx.S (φ k)) ctx.P ctx.flip (fk.sel i).1) (p.2 i))) =
        μ k b := by
      intro b
      rw [Fintype.sum_prod_type]
      simp_rw [mul_assoc, ← Finset.mul_sum]
      have hsum_sel : ∑ w_sel : (∀ i : Fin fk.m, SubLabels ctx.P (ctx.n (φ k))
          (ctx.P.downSubtree ctx.origin (fk.sel i).1)),
          ∏ i : Fin fk.m, ctx.qStarLaw (φ k) (fk.sel i).1
            (stdLabelComp (ctx.H (φ k)) (ctx.S (φ k)) ctx.P ctx.flip (fk.sel i).1) (w_sel i) = 1 := by
        rw [← Fintype.prod_sum]
        exact Finset.prod_eq_one fun i _ =>
          (ctx.qStarLaw_isProb _ _ (stdLabelComp_isProb _ _ _ _ ctx.r_le_q _)).2
      have hsum_om : ∑ w_om : (∀ i : Fin fk.k_om, SubLabels ctx.P (ctx.n (φ k))
          (ctx.P.downSubtree ctx.origin (fk.om i).1)),
          ∏ i : Fin fk.k_om, ctx.stdSigma (φ k) (fk.om i).1 (w_om i) = 1 := by
        rw [← Fintype.prod_sum]
        exact Finset.prod_eq_one fun i _ => ((ctx.stdExpSeq.isProb _).marginal _).2
      simp_rw [hsum_sel, mul_one, hsum_om, mul_one]
    simp_rw [hinner]
    exact (hμ_prob k).2
  let ρ_star_raw : ∀ k, ctx.SubtreeRecord u_F (φ k) → ℝ :=
    fun k => marginal (ρ_full_raw k) (fk.ofFullRecord (ctx.n (φ k)))
  have hρ_star_prob : ∀ k, IsProb (ρ_star_raw k) := fun k => (hρ_full_prob k).marginal _
  -- Step 4: Master pointwise `eq:total` bound for ALL `k ≥ j_base` and `G_raw k ω`.
  have htotal_raw : ∀ (k : ℕ), j_base ≤ k → ∀ ω : Ω.Ω k, G_raw k ω →
      prob (Ω.law k) (fun ω' => G_raw k ω' ∧
          ctx.subtreeRecordOf u_F (φ k) (π k ω') = ctx.subtreeRecordOf u_F (φ k) (π k ω)) ≤
        C_tot * ((ctx.H (φ k)).M ctx.lam)⁻¹ ^ fk.m *
        ρ_full_raw k (fk.fullRecordOf (π k ω)) *
        ((inp.tau (φ k) (π k ω).1) ^
          (((fk.m : ℝ) / ((ctx.q - fk.r0 : ℕ) : ℝ)) *
            (1 + rankAlpha ctx.lam * (fk.k_d : ℝ) + 2 * gamma ctx.q * (fk.k_u : ℝ))) *
         (∏ i : Fin fk.k_om,
           (ctx.H (φ k)).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin (fk.om i).1)) *
           (inp.tau (φ k) (π k ω).1) ^ (-ctx.P.betaSet ctx.q
             (slopeH (ctx.H (φ k)).p (inp.tau (φ k) (π k ω).1)) ctx.lam
             (ctx.P.downSubtree ctx.origin (fk.om i).1))) *
         (∏ i : Fin fk.m,
           (ctx.H (φ k)).p ^ (1 - ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin (fk.sel i).1)) *
           (inp.tau (φ k) (π k ω).1) ^ (-ctx.P.betaSet ctx.q
             (slopeH (ctx.H (φ k)).p (inp.tau (φ k) (π k ω).1)) ctx.lam
             (ctx.P.downSubtree ctx.origin (fk.sel i).1)))) := by
    intro k hk ω hGbω
    set ωp := π k ω
    set ωr := π_ref k ω
    have hEω : E k ω := hGbω.1.1
    have hlawω : 0 < Ω.law k ω := hGbω.1.2
    have hrankω : inp.rankSortEvent (φ k) ωr := hE_rank k ω hEω
    have hw_eq : ωr.1 = ωp.1 := hπ_ref_walk k ω
    have hk_pM : j_pM ≤ φ k := le_trans (le_max_right j_sl j_pM) (le_trans hk (hφ.id_le k))
    have hM1 : 1 ≤ (ctx.H (φ k)).M ctx.lam := (hj_pM (φ k) hk_pM).2
    have hp_pos : 0 < (ctx.H (φ k)).p := (ctx.H (φ k)).p_pos
    have htau1 : 1 ≤ inp.tau (φ k) ωp.1 := by rw [← hw_eq]; exact (inp.tau_bounds (φ k) ωr hrankω).1
    have htau_pos : 0 < inp.tau (φ k) ωp.1 := lt_of_lt_of_le zero_lt_one htau1
    have hjoint_pos : 0 < jointExpLaw (ctx.H (φ k)) ctx.P ctx.origin ctx.flip (K k) ωp := by
      rw [← hπ_marg k]; exact lt_of_lt_of_le hlawω (marginal_ge_law (Ω.isProb k).1 (π k) ω)
    -- Step 4a (`eq:recover`): `Pr(G_raw, W = W ω) ≤ σ_f(O_f) * ∏ i, subtreeL`.
    have hrecover : prob (Ω.law k) (fun ω' => G_raw k ω' ∧
          ctx.subtreeRecordOf u_F (φ k) (π k ω') = ctx.subtreeRecordOf u_F (φ k) ωp) ≤
        marginal (Ω.law k) (fun ω' => fk.fullObsOf (π k ω')) (fk.fullObsOf ωp) *
        ∏ i : Fin fk.m, subtreeL (ctx.H (φ k)) ctx.P ctx.origin
          (stdLabelKernel (ctx.H (φ k)) (ctx.S (φ k)) ctx.P)
          (fk.sel i).1 (ωp.1 (fk.sel i).1) (fk.selLabels ωp i) := by
      have hsub : prob (Ω.law k) (fun ω' => G_raw k ω' ∧
            ctx.subtreeRecordOf u_F (φ k) (π k ω') = ctx.subtreeRecordOf u_F (φ k) ωp) ≤
          marginal (Ω.law k) (fun ω' => (fk.fullObsOf (π k ω'), fk.selLabels (π k ω')))
            (fk.fullObsOf ωp, fk.selLabels ωp) := by
        rw [marginal_eq_prob]
        refine prob_mono (Ω.isProb k).1 fun ω' ⟨hGb', hW'⟩ => ?_
        have hfull' : fk.fullRecordOf (π k ω') = fk.fullRecordOf ωp := by
          rw [← fk.toFullRecord_eq_fullRecordOf (π k ω'), ← fk.toFullRecord_eq_fullRecordOf ωp]
          exact congrArg (fk.toFullRecord (ctx.n (φ k))) hW'
        have hsel_eq : fk.selImgs (π k ω') = fk.selImgs ωp := by
          funext i
          dsimp only [ForkData.selImgs]
          rw [hpred_sel k ω' hGb'.1.1 i, hpred_sel k ω hEω i, hW']
        have hbase_eq : fk.baseObsOf (π k ω') = fk.baseObsOf ωp := congrArg (fun p => p.1) hfull'
        have hom_eq : fk.omObs (π k ω') = fk.omObs ωp := congrArg (fun p => p.2.1) hfull'
        have hsel_lab_eq : fk.selLabels (π k ω') = fk.selLabels ωp := congrArg (fun p => p.2.2) hfull'
        unfold ForkData.fullObsOf ForkData.redObsOf
        exact Prod.ext (Prod.ext (Prod.ext hbase_eq hsel_eq) hom_eq) hsel_lab_eq
      refine le_trans hsub ?_
      rw [ForkData.marginal_comp_fun (Ω.law k) (π k) (fun ω' => (fk.fullObsOf ω', fk.selLabels ω')),
        ForkData.marginal_comp_fun (Ω.law k) (π k) fk.fullObsOf, hπ_marg k,
        fk.marginal_fork_for_recover (ctx.H (φ k)) (ctx.S (φ k)) ctx.flip (hK_valid k)
          (hK_down k) (fun h => hK_par h k)]
      refine le_of_eq ?_
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      exact subtreeL_congr_K _ _ _ (fk.sel i).1
        (fun z hz => hK_down k z ((ctx.P.downSubtree_child_ssubset (fk.sel_mem_children i)).subset hz)) _ _
    -- Step 4b: Bound `σ_f(O_f)`.
    have hrein_pt := hGbω.2 (Sum.inr (Sum.inl ()))
    have hcmp_pt := hGbω.2 (Sum.inl ())
    dsimp only [P_all] at hrein_pt hcmp_pt
    have hσf_le : marginal (Ω.law k) (fun ω' => fk.fullObsOf (π k ω')) (fk.fullObsOf ωp) ≤
        C_r * (C_c * ((inp.tau (φ k) ωp.1) ^
          (((fk.m : ℝ) / ((ctx.q - fk.r0 : ℕ) : ℝ)) *
            (1 + rankAlpha ctx.lam * (fk.k_d : ℝ) + 2 * gamma ctx.q * (fk.k_u : ℝ))) *
          μ k (fk.baseObsOf ωp) *
          ∏ i : Fin fk.m, (ctx.H (φ k)).nuClass (!bX) (fk.selImgs ωp i)) *
          ∏ i : Fin fk.k_om, subtreeK (ctx.H (φ k)) ctx.P ctx.origin (K k) (fk.om i).1
            (ωp.1 fk.x) (fk.omObs ωp i)) := by
      refine le_trans hrein_pt (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hcmp_pt (Finset.prod_nonneg fun i _ =>
          subtreeK_nonneg _ _ _ (hK_valid k).1 _ _ _))
        (le_of_lt hCr_pos))
    -- Step 4c: Bound each omitted `subtreeK` via `hIH_om` (dropping `M⁻¹ ≤ 1`).
    have hK_om_le : ∏ i : Fin fk.k_om, subtreeK (ctx.H (φ k)) ctx.P ctx.origin (K k) (fk.om i).1
          (ωp.1 fk.x) (fk.omObs ωp i) ≤
        (∏ i : Fin fk.k_om, C_om i) *
        (∏ i : Fin fk.k_om, ctx.stdSigma (φ k) (fk.om i).1 (fk.omObs ωp i)) *
        (∏ i : Fin fk.k_om,
          (ctx.H (φ k)).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin (fk.om i).1)) *
          (inp.tau (φ k) ωp.1) ^ (-ctx.P.betaSet ctx.q
            (slopeH (ctx.H (φ k)).p (inp.tau (φ k) ωp.1)) ctx.lam
            (ctx.P.downSubtree ctx.origin (fk.om i).1))) := by
      have hterm_om : ∀ i : Fin fk.k_om,
          subtreeK (ctx.H (φ k)) ctx.P ctx.origin (K k) (fk.om i).1 (ωp.1 fk.x) (fk.omObs ωp i) ≤
          C_om i * ctx.stdSigma (φ k) (fk.om i).1 (fk.omObs ωp i) *
            ((ctx.H (φ k)).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin (fk.om i).1)) *
             (inp.tau (φ k) ωp.1) ^ (-ctx.P.betaSet ctx.q
               (slopeH (ctx.H (φ k)).p (inp.tau (φ k) ωp.1)) ctx.lam
               (ctx.P.downSubtree ctx.origin (fk.om i).1))) := by
        intro i
        have hch := fk.om_mem_children i
        have hco : (fk.om i).1 ≠ ctx.origin := by
          intro h0; have hp := (ctx.P.mem_children_iff ctx.origin fk.x (fk.om i).1).mp hch
          have h2 := hp.2; rw [h0, SimpleGraph.dist_self] at h2; omega
        have hpar : ctx.P.parent ctx.origin (fk.om i).1 = fk.x :=
          (ctx.P.eq_parent_of_isParent ((ctx.P.mem_children_iff ctx.origin fk.x (fk.om i).1).mp hch)).symm
        have hK_eq : subtreeK (ctx.H (φ k)) ctx.P ctx.origin (K k) (fk.om i).1 (ωp.1 fk.x) (fk.omObs ωp i) =
            subtreeK (ctx.H (φ k)) ctx.P ctx.origin
              (stdLabelKernel (ctx.H (φ k)) (ctx.S (φ k)) ctx.P) (fk.om i).1 (ωp.1 fk.x) (fk.omObs ωp i) :=
          subtreeK_congr_K _ _ _ _ (fun z hz => hK_down k z ((ctx.P.downSubtree_child_ssubset hch).subset hz)) _ _
        rw [hK_eq]
        have hx_nu : 0 < (ctx.H (φ k)).nuClass (ctx.P.hostSide ctx.flip (ctx.P.parent ctx.origin (fk.om i).1))
            (ωp.1 fk.x) := by
          rw [hpar]; exact (jointExpLaw_pos_vertex_props (hK_valid k).1 hjoint_pos fk.x).2.2
        rw [subtreeK_eq_sigma_mul_likRatio ctx (φ k) hco hx_nu (fk.omObs ωp i)]
        have hlik_eq : likelihoodRatio (ctx.stdExpLaw (φ k))
            (fun ω' => ω'.1 (ctx.P.parent ctx.origin (fk.om i).1))
            (fun ω' => restrictLabels (ctx.P.downSubtree ctx.origin (fk.om i).1) ω'.2)
            (ωp.1 fk.x) (fk.omObs ωp i) = ctx.stdLikRatio (φ k) (fk.om i).1 ωp := by
          unfold InductionContext.stdLikRatio ForkData.omObs
          have hpa : ωp.1 (ctx.P.parent ctx.origin (fk.om i).1) = ωp.1 fk.x := congrArg ωp.1 hpar
          rw [hpa]
        rw [hlik_eq]
        have hih_i := hGbω.2 (Sum.inr (Sum.inr (Sum.inl i)))
        dsimp only [P_all] at hih_i
        have hMinv_le1 : ((ctx.H (φ k)).M ctx.lam)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM1
        have hpt_nn : 0 ≤ (ctx.H (φ k)).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin (fk.om i).1)) *
            (inp.tau (φ k) ωp.1) ^ (-ctx.P.betaSet ctx.q
              (slopeH (ctx.H (φ k)).p (inp.tau (φ k) ωp.1)) ctx.lam
              (ctx.P.downSubtree ctx.origin (fk.om i).1)) :=
          mul_nonneg (Real.rpow_nonneg (le_of_lt hp_pos) _) (Real.rpow_nonneg (le_of_lt htau_pos) _)
        have hlik_le : ctx.stdLikRatio (φ k) (fk.om i).1 ωp ≤
            C_om i * ((ctx.H (φ k)).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin (fk.om i).1)) *
              (inp.tau (φ k) ωp.1) ^ (-ctx.P.betaSet ctx.q
                (slopeH (ctx.H (φ k)).p (inp.tau (φ k) ωp.1)) ctx.lam
                (ctx.P.downSubtree ctx.origin (fk.om i).1))) := by
          have h1 : ((ctx.H (φ k)).M ctx.lam)⁻¹ *
              (ctx.H (φ k)).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin (fk.om i).1)) *
              (inp.tau (φ k) ωp.1) ^ (-ctx.P.betaSet ctx.q
                (slopeH (ctx.H (φ k)).p (inp.tau (φ k) ωp.1)) ctx.lam
                (ctx.P.downSubtree ctx.origin (fk.om i).1)) ≤
              (ctx.H (φ k)).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin (fk.om i).1)) *
              (inp.tau (φ k) ωp.1) ^ (-ctx.P.betaSet ctx.q
                (slopeH (ctx.H (φ k)).p (inp.tau (φ k) ωp.1)) ctx.lam
                (ctx.P.downSubtree ctx.origin (fk.om i).1)) := by
            have := mul_le_mul_of_nonneg_right hMinv_le1 hpt_nn
            linarith
          exact le_trans hih_i (mul_le_mul_of_nonneg_left h1 (le_of_lt (hCom_pos i)))
        have hσ_nn : 0 ≤ ctx.stdSigma (φ k) (fk.om i).1 (fk.omObs ωp i) :=
          ((ctx.stdExpSeq.isProb _).marginal _).1 _
        calc
          ctx.stdSigma (φ k) (fk.om i).1 (fk.omObs ωp i) * ctx.stdLikRatio (φ k) (fk.om i).1 ωp
              ≤ ctx.stdSigma (φ k) (fk.om i).1 (fk.omObs ωp i) * (C_om i * _) :=
                mul_le_mul_of_nonneg_left hlik_le hσ_nn
          _ = C_om i * ctx.stdSigma (φ k) (fk.om i).1 (fk.omObs ωp i) * _ := by ring
      have hprod := finset_prod_le_prod Finset.univ
        (fun i _ => subtreeK_nonneg _ _ _ (hK_valid k).1 _ _ _) (fun i _ => hterm_om i)
      simpa only [Finset.prod_mul_distrib] using hprod
    -- Step 4d: Pair `∏ ν(Y_i)` with `∏ subtreeL` and apply `first_image_bound` on `ωr` (identical to `ωp` on `J_i`).
    have hsel_le :
        (∏ i : Fin fk.m, (ctx.H (φ k)).nuClass (!bX) (fk.selImgs ωp i)) *
        (∏ i : Fin fk.m, subtreeL (ctx.H (φ k)) ctx.P ctx.origin
          (stdLabelKernel (ctx.H (φ k)) (ctx.S (φ k)) ctx.P)
          (fk.sel i).1 (ωp.1 (fk.sel i).1) (fk.selLabels ωp i)) ≤
        (∏ i : Fin fk.m, ctx.cNuHi * ctx.cLab *
          ∏ c : ctx.P.children ctx.origin (fk.sel i).1, C_sc i c) *
        ((ctx.H (φ k)).M ctx.lam)⁻¹ ^ fk.m *
        (∏ i : Fin fk.m,
          (ctx.H (φ k)).p ^ (1 - ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin (fk.sel i).1)) *
          (inp.tau (φ k) ωp.1) ^ (-ctx.P.betaSet ctx.q
            (slopeH (ctx.H (φ k)).p (inp.tau (φ k) ωp.1)) ctx.lam
            (ctx.P.downSubtree ctx.origin (fk.sel i).1))) *
        (∏ i : Fin fk.m, ctx.qStarLaw (φ k) (fk.sel i).1
          (stdLabelComp (ctx.H (φ k)) (ctx.S (φ k)) ctx.P ctx.flip (fk.sel i).1)
          (fk.selLabels ωp i)) := by
      rw [← Finset.prod_mul_distrib]
      have hterm_sel : ∀ i : Fin fk.m,
          (ctx.H (φ k)).nuClass (!bX) (fk.selImgs ωp i) *
            subtreeL (ctx.H (φ k)) ctx.P ctx.origin
              (stdLabelKernel (ctx.H (φ k)) (ctx.S (φ k)) ctx.P)
              (fk.sel i).1 (ωp.1 (fk.sel i).1) (fk.selLabels ωp i) ≤
          (ctx.cNuHi * ctx.cLab * ∏ c : ctx.P.children ctx.origin (fk.sel i).1, C_sc i c) *
            ((ctx.H (φ k)).M ctx.lam)⁻¹ *
            ((ctx.H (φ k)).p ^ (1 - ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin (fk.sel i).1)) *
             (inp.tau (φ k) ωp.1) ^ (-ctx.P.betaSet ctx.q
               (slopeH (ctx.H (φ k)).p (inp.tau (φ k) ωp.1)) ctx.lam
               (ctx.P.downSubtree ctx.origin (fk.sel i).1))) *
            ctx.qStarLaw (φ k) (fk.sel i).1
              (stdLabelComp (ctx.H (φ k)) (ctx.S (φ k)) ctx.P ctx.flip (fk.sel i).1)
              (fk.selLabels ωp i) := by
        intro i
        have hside_i : (!bX) = ctx.P.hostSide ctx.flip (fk.sel i).1 :=
          (hchild_side _ (fk.sel_mem_children i)).symm
        rw [hside_i]
        have hsub_i : ctx.P.downSubtree ctx.origin (fk.sel i).1 ⊆ ctx.P.downSubtree ctx.origin fk.x :=
          (ctx.P.downSubtree_child_ssubset (fk.sel_mem_children i)).subset
        have hlab_i : restrictLabels (ctx.P.downSubtree ctx.origin (fk.sel i).1) ωr.2 =
            restrictLabels (ctx.P.downSubtree ctx.origin (fk.sel i).1) ωp.2 := by
          funext z; exact hπ_ref_down k ω z.1 (hsub_i z.2)
        have hY_nu : 0 < (ctx.H (φ k)).nuClass (ctx.P.hostSide ctx.flip (fk.sel i).1) (ωr.1 (fk.sel i).1) := by
          rw [hw_eq]; exact (jointExpLaw_pos_vertex_props (hK_valid k).1 hjoint_pos (fk.sel i).1).2.2
        have hfb := first_image_bound ctx inp hM1 hrankω (fk.sel i).1 hY_nu
          (fun c => le_of_lt (hCsc_pos i c))
          (fun c => by
            have hlik_eq : ctx.stdLikRatio (φ k) c.1 ωr = ctx.stdLikRatio (φ k) c.1 ωp := by
              unfold InductionContext.stdLikRatio
              have hlab_c : restrictLabels (ctx.P.downSubtree ctx.origin c.1) ωr.2 =
                  restrictLabels (ctx.P.downSubtree ctx.origin c.1) ωp.2 := by
                funext z
                exact hπ_ref_down k ω z.1 (hsub_i ((ctx.P.downSubtree_child_ssubset c.2).subset z.2))
              rw [hw_eq, hlab_c]
            rw [hlik_eq, hw_eq]
            exact hGbω.2 (Sum.inr (Sum.inr (Sum.inr ⟨i, c⟩))))
        rw [hw_eq, hlab_i] at hfb
        dsimp only [ForkData.selImgs, ForkData.selLabels]
        linarith
      have hprod := finset_prod_le_prod Finset.univ
        (fun i _ => mul_nonneg ((ctx.H (φ k)).nuClass_nonneg _ _)
          (subtreeL_nonneg _ _ _ (stdLabelKernel_isValid _ _ _ ctx.flip ctx.r_le_q).1 _ _ _))
        (fun i _ => hterm_sel i)
      have hM_pow : ∏ _i : Fin fk.m, ((ctx.H (φ k)).M ctx.lam)⁻¹ =
          ((ctx.H (φ k)).M ctx.lam)⁻¹ ^ fk.m := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      refine le_trans hprod (le_of_eq ?_)
      simp only [Finset.prod_mul_distrib, hM_pow]
    -- Combine Steps 4a–4d.
    have hL_prod_nn : 0 ≤ ∏ i : Fin fk.m, subtreeL (ctx.H (φ k)) ctx.P ctx.origin
        (stdLabelKernel (ctx.H (φ k)) (ctx.S (φ k)) ctx.P)
        (fk.sel i).1 (ωp.1 (fk.sel i).1) (fk.selLabels ωp i) :=
      Finset.prod_nonneg fun i _ =>
        subtreeL_nonneg _ _ _ (stdLabelKernel_isValid _ _ _ ctx.flip ctx.r_le_q).1 _ _ _
    have hstep1 := le_trans hrecover (mul_le_mul_of_nonneg_right hσf_le hL_prod_nn)
    have hfront1_nn : 0 ≤ C_r * C_c * (inp.tau (φ k) ωp.1) ^
        (((fk.m : ℝ) / ((ctx.q - fk.r0 : ℕ) : ℝ)) *
          (1 + rankAlpha ctx.lam * (fk.k_d : ℝ) + 2 * gamma ctx.q * (fk.k_u : ℝ))) *
        μ k (fk.baseObsOf ωp) :=
      mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hCr_pos) (le_of_lt hCc_pos))
        (Real.rpow_nonneg (le_of_lt htau_pos) _)) ((hμ_prob k).1 _)
    have hnu_prod_nn : 0 ≤ ∏ i : Fin fk.m, (ctx.H (φ k)).nuClass (!bX) (fk.selImgs ωp i) :=
      Finset.prod_nonneg fun i _ => (ctx.H (φ k)).nuClass_nonneg _ _
    have hrew1 : C_r * (C_c * ((inp.tau (φ k) ωp.1) ^
        (((fk.m : ℝ) / ((ctx.q - fk.r0 : ℕ) : ℝ)) *
          (1 + rankAlpha ctx.lam * (fk.k_d : ℝ) + 2 * gamma ctx.q * (fk.k_u : ℝ))) *
        μ k (fk.baseObsOf ωp) *
        ∏ i : Fin fk.m, (ctx.H (φ k)).nuClass (!bX) (fk.selImgs ωp i)) *
        ∏ i : Fin fk.k_om, subtreeK (ctx.H (φ k)) ctx.P ctx.origin (K k) (fk.om i).1
          (ωp.1 fk.x) (fk.omObs ωp i)) *
        ∏ i : Fin fk.m, subtreeL (ctx.H (φ k)) ctx.P ctx.origin
          (stdLabelKernel (ctx.H (φ k)) (ctx.S (φ k)) ctx.P)
          (fk.sel i).1 (ωp.1 (fk.sel i).1) (fk.selLabels ωp i) =
      (C_r * C_c * (inp.tau (φ k) ωp.1) ^
        (((fk.m : ℝ) / ((ctx.q - fk.r0 : ℕ) : ℝ)) *
          (1 + rankAlpha ctx.lam * (fk.k_d : ℝ) + 2 * gamma ctx.q * (fk.k_u : ℝ))) *
        μ k (fk.baseObsOf ωp)) *
      ((∏ i : Fin fk.k_om, subtreeK (ctx.H (φ k)) ctx.P ctx.origin (K k) (fk.om i).1
          (ωp.1 fk.x) (fk.omObs ωp i)) *
       ((∏ i : Fin fk.m, (ctx.H (φ k)).nuClass (!bX) (fk.selImgs ωp i)) *
        (∏ i : Fin fk.m, subtreeL (ctx.H (φ k)) ctx.P ctx.origin
          (stdLabelKernel (ctx.H (φ k)) (ctx.S (φ k)) ctx.P)
          (fk.sel i).1 (ωp.1 (fk.sel i).1) (fk.selLabels ωp i)))) := by ring
    rw [hrew1] at hstep1
    have hmul_om_sel := mul_le_mul hK_om_le hsel_le
      (mul_nonneg hnu_prod_nn hL_prod_nn)
      (mul_nonneg (mul_nonneg (Finset.prod_nonneg fun i _ => le_of_lt (hCom_pos i))
        (Finset.prod_nonneg fun i _ => ((ctx.stdExpSeq.isProb _).marginal _).1 _))
        (Finset.prod_nonneg fun i _ => mul_nonneg (Real.rpow_nonneg (le_of_lt hp_pos) _)
          (Real.rpow_nonneg (le_of_lt htau_pos) _)))
    have hstep2 := le_trans hstep1 (mul_le_mul_of_nonneg_left hmul_om_sel hfront1_nn)
    refine le_trans hstep2 (le_of_eq ?_)
    dsimp only [C_tot, ρ_full_raw, ForkData.fullRecordOf]
    ring
  -- Step 5: Rule out `h = 0`, then pass to `h > 0` and rewrite `eq:total` with `τ^{forkRStar}`.
  rcases hfixed_h with hh0 | hhpos
  · -- Case `h = 0`: `Pr(G_b) ≤ C_tot * M^{-m} → 0`, immediate contradiction.
    exfalso
    have hM_tend : Tendsto (fun j => (ctx.H (φ (j + j_base))).M ctx.lam) atTop atTop :=
      ctx.M_tendsto_atTop.comp ((hφ.comp (fun _ _ h => Nat.add_lt_add_right h j_base)).tendsto_atTop)
    refine false_of_positiveEvent_le_const_inv_pow (C := C_tot) hGb_pos hM_tend fk.hm_pos ⟨0, fun j _ => ?_⟩
    set k := j + j_base
    have hk : j_base ≤ k := Nat.le_add_left j_base j
    have hk_pM : j_pM ≤ φ k := le_trans (le_max_right j_sl j_pM) (le_trans hk (hφ.id_le k))
    change prob (Ω.law k) (G_raw k) ≤ C_tot * ((ctx.H (φ k)).M ctx.lam)⁻¹ ^ fk.m
    rw [← sum_prob_and_eq (Ω.law k) (G_raw k) (fun ω => ctx.subtreeRecordOf u_F (φ k) (π k ω))]
    have hterm : ∀ w : ctx.SubtreeRecord u_F (φ k),
        prob (Ω.law k) (fun ω => G_raw k ω ∧ ctx.subtreeRecordOf u_F (φ k) (π k ω) = w) ≤
        C_tot * ((ctx.H (φ k)).M ctx.lam)⁻¹ ^ fk.m * ρ_star_raw k w := by
      intro w
      by_cases hex : ∃ ω, G_raw k ω ∧ ctx.subtreeRecordOf u_F (φ k) (π k ω) = w
      · rcases hex with ⟨ω, hGbω, rfl⟩
        have hhp := hh0 k ω hGbω.1.1
        have hp1 : (ctx.H (φ k)).p < 1 := (hj_pM (φ k) hk_pM).1
        have hp0 : 0 < (ctx.H (φ k)).p := (ctx.H (φ k)).p_pos
        have htau1 : 1 ≤ inp.tau (φ k) (π k ω).1 := by
          rw [← hπ_ref_walk k ω]; exact (inp.tau_bounds (φ k) (π_ref k ω) (hE_rank k ω hGbω.1.1)).1
        have htau_eq1 : inp.tau (φ k) (π k ω).1 = 1 := (slopeH_eq_zero_iff hp0 hp1 htau1).mp hhp.1
        have hpow_cmp : (inp.tau (φ k) (π k ω).1) ^
            (((fk.m : ℝ) / ((ctx.q - fk.r0 : ℕ) : ℝ)) *
              (1 + rankAlpha ctx.lam * (fk.k_d : ℝ) + 2 * gamma ctx.q * (fk.k_u : ℝ))) = 1 := by
          rw [htau_eq1, Real.one_rpow]
        have hom_one : ∏ i : Fin fk.k_om,
            (ctx.H (φ k)).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin (fk.om i).1)) *
            (inp.tau (φ k) (π k ω).1) ^ (-ctx.P.betaSet ctx.q
              (slopeH (ctx.H (φ k)).p (inp.tau (φ k) (π k ω).1)) ctx.lam
              (ctx.P.downSubtree ctx.origin (fk.om i).1)) = 1 :=
          Finset.prod_eq_one fun i _ => (Nat.not_lt_zero i.1 (hhp.2 ▸ i.2)).elim
        have hsel_le1 : ∏ i : Fin fk.m,
            (ctx.H (φ k)).p ^ (1 - ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin (fk.sel i).1)) *
            (inp.tau (φ k) (π k ω).1) ^ (-ctx.P.betaSet ctx.q
              (slopeH (ctx.H (φ k)).p (inp.tau (φ k) (π k ω).1)) ctx.lam
              (ctx.P.downSubtree ctx.origin (fk.sel i).1)) ≤ 1 := by
          refine finset_prod_le_one Finset.univ
            (fun i _ => by rw [htau_eq1, Real.one_rpow, mul_one]; exact Real.rpow_nonneg (le_of_lt hp0) _)
            (fun i _ => by
              rw [htau_eq1, Real.one_rpow, mul_one]
              exact Real.rpow_le_one (le_of_lt hp0) (le_of_lt hp1)
                (by linarith [ctx.wSet_downSubtree_le_one (fk.sel i).1]))
        have htot := htotal_raw k hk ω hGbω
        rw [hom_one, hpow_cmp, one_mul, one_mul] at htot
        have hρ_le : ρ_full_raw k (fk.fullRecordOf (π k ω)) ≤
            ρ_star_raw k (ctx.subtreeRecordOf u_F (φ k) (π k ω)) := by
          unfold InductionContext.subtreeRecordOf
          rw [← fk.ofFullRecord_fullRecordOf (π k ω)]
          exact marginal_ge_law (hρ_full_prob k).1 _ _
        have hfront_nn : 0 ≤ C_tot * ((ctx.H (φ k)).M ctx.lam)⁻¹ ^ fk.m :=
          mul_nonneg (le_of_lt hC_tot_pos)
            (pow_nonneg (inv_nonneg.mpr (le_trans zero_le_one (hj_pM (φ k) hk_pM).2)) _)
        calc
          prob (Ω.law k) (fun ω' => G_raw k ω' ∧ ctx.subtreeRecordOf u_F (φ k) (π k ω') = ctx.subtreeRecordOf u_F (φ k) (π k ω))
              ≤ C_tot * ((ctx.H (φ k)).M ctx.lam)⁻¹ ^ fk.m * ρ_full_raw k (fk.fullRecordOf (π k ω)) * 1 :=
                le_trans htot (mul_le_mul_of_nonneg_left hsel_le1 (mul_nonneg hfront_nn ((hρ_full_prob k).1 _)))
          _ = C_tot * ((ctx.H (φ k)).M ctx.lam)⁻¹ ^ fk.m * ρ_full_raw k (fk.fullRecordOf (π k ω)) := mul_one _
          _ ≤ C_tot * ((ctx.H (φ k)).M ctx.lam)⁻¹ ^ fk.m * ρ_star_raw k (ctx.subtreeRecordOf u_F (φ k) (π k ω)) :=
                mul_le_mul_of_nonneg_left hρ_le hfront_nn
      · have h0 : prob (Ω.law k) (fun ω => G_raw k ω ∧ ctx.subtreeRecordOf u_F (φ k) (π k ω) = w) = 0 := by
          rw [prob_eq_sum_filter]
          refine Finset.sum_eq_zero fun ω hω => (hex ⟨ω, (Finset.mem_filter.mp hω).2⟩).elim
        rw [h0]
        exact mul_nonneg (mul_nonneg (le_of_lt hC_tot_pos)
          (pow_nonneg (inv_nonneg.mpr (le_trans zero_le_one (hj_pM (φ k) hk_pM).2)) _))
          ((hρ_star_prob k).1 w)
    calc
      ∑ w, prob (Ω.law k) (fun ω => G_raw k ω ∧ ctx.subtreeRecordOf u_F (φ k) (π k ω) = w)
          ≤ ∑ w, C_tot * ((ctx.H (φ k)).M ctx.lam)⁻¹ ^ fk.m * ρ_star_raw k w := Finset.sum_le_sum fun w _ => hterm w
      _ = C_tot * ((ctx.H (φ k)).M ctx.lam)⁻¹ ^ fk.m * ∑ w, ρ_star_raw k w := (Finset.mul_sum _ _ _).symm
      _ = C_tot * ((ctx.H (φ k)).M ctx.lam)⁻¹ ^ fk.m := by rw [(hρ_star_prob k).2, mul_one]
  · -- Case `h > 0`: convert raw factor to `τ^{forkRStar}` for all `k ≥ j_base`.
    have htotal_R : ∀ (k : ℕ), j_base ≤ k → ∀ ω : Ω.Ω k, G_raw k ω →
        prob (Ω.law k) (fun ω' => G_raw k ω' ∧
            ctx.subtreeRecordOf u_F (φ k) (π k ω') = ctx.subtreeRecordOf u_F (φ k) (π k ω)) ≤
          C_tot * ((ctx.H (φ k)).M ctx.lam)⁻¹ ^ fk.m *
          ρ_full_raw k (fk.fullRecordOf (π k ω)) *
          (inp.tau (φ k) (π k ω).1) ^
            forkRStar ctx fk (slopeH (ctx.H (φ k)).p (inp.tau (φ k) (π k ω).1)) := by
      intro k hk ω hGbω
      set ωp := π k ω
      set τ := inp.tau (φ k) ωp.1
      set h := slopeH (ctx.H (φ k)).p τ
      have ⟨hh_pos, hq_ne3, hq_eq3⟩ := hhpos k ω hGbω.1.1
      have hk_pM : j_pM ≤ φ k := le_trans (le_max_right j_sl j_pM) (le_trans hk (hφ.id_le k))
      have hp0 : 0 < (ctx.H (φ k)).p := (ctx.H (φ k)).p_pos
      have hp1 : (ctx.H (φ k)).p < 1 := (hj_pM (φ k) hk_pM).1
      have htau1 : 1 ≤ τ := by
        dsimp only [τ, ωp]; rw [← hπ_ref_walk k ω]
        exact (inp.tau_bounds (φ k) (π_ref k ω) (hE_rank k ω hGbω.1.1)).1
      have htau_gt1 : 1 < τ := (slopeH_pos_iff hp0 hp1 htau1).mp hh_pos
      have htau_pos : 0 < τ := lt_trans zero_lt_one htau_gt1
      have hom_eq :
          (∏ i : Fin fk.k_om,
            (ctx.H (φ k)).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin (fk.om i).1)) *
            τ ^ (-ctx.P.betaSet ctx.q h ctx.lam (ctx.P.downSubtree ctx.origin (fk.om i).1))) =
          τ ^ (∑ i : Fin fk.k_om,
            (ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin (fk.om i).1) / h -
              ctx.P.betaSet ctx.q h ctx.lam (ctx.P.downSubtree ctx.origin (fk.om i).1))) := by
        rw [← finset_prod_rpow_eq Finset.univ htau_pos]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← rpow_div_slopeH hp0 hp1 htau_gt1, ← Real.rpow_add htau_pos, sub_eq_add_neg]
      have hsel_eq :
          (∏ i : Fin fk.m,
            (ctx.H (φ k)).p ^ (1 - ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin (fk.sel i).1)) *
            τ ^ (-ctx.P.betaSet ctx.q h ctx.lam (ctx.P.downSubtree ctx.origin (fk.sel i).1))) =
          τ ^ (-∑ i : Fin fk.m, forkH ctx (fk.sel i).1 h) := by
        rw [← Finset.sum_neg_distrib, ← finset_prod_rpow_eq Finset.univ htau_pos]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← rpow_neg_div_slopeH hp0 hp1 htau_gt1, ← Real.rpow_add htau_pos]
        congr 1; unfold forkH; ring
      have hexp_le :
          ((fk.m : ℝ) / ((ctx.q - fk.r0 : ℕ) : ℝ)) *
            (1 + rankAlpha ctx.lam * (fk.k_d : ℝ) + 2 * gamma ctx.q * (fk.k_u : ℝ)) +
          (∑ i : Fin fk.k_om,
            (ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin (fk.om i).1) / h -
              ctx.P.betaSet ctx.q h ctx.lam (ctx.P.downSubtree ctx.origin (fk.om i).1))) ≤
          forkPStar ctx fk h := by
        unfold forkPStar
        have hnotle : ¬(h ≤ 0) := not_le.mpr hh_pos
        simp only [hnotle, ↓reduceIte]
        by_cases hq3 : ctx.q = 3
        · have hr1 : ctx.P.r fk.x = 1 := by
            have h1 := ctx.P.r_pos fk.x
            have h2 := fk.hfork_le
            have h3 := fk.hfork_ge
            have h4 := fk.e_le_one
            unfold ForkData.e at h4
            omega
          have hmt : fk.m = 3 - fk.r0 := by
            have h2 := fk.hfork_le; have h3 := fk.hfork_ge; have h4 := fk.e_le_one
            unfold ForkData.r0 ForkData.e at *; omega
          have hm_pos : (0 : ℝ) < (fk.m : ℝ) := Nat.cast_pos.mpr fk.hm_pos
          have hdiv1 : (fk.m : ℝ) / ((3 - fk.r0 : ℕ) : ℝ) = 1 := by
            rw [← hmt, div_self (ne_of_gt hm_pos)]
          have hup : 1 + 2 * gamma 3 * (fk.k_u : ℝ) ≤ (fk.m : ℝ) :=
            upward_branch_bound (q := 3) le_rfl fk.e_le_one fk.hfork_ge fk.k_u_add_e_le_one
          have hsum_price :
              ∑ L ∈ fk.I_om ∪ fk.I_kd, branchPrice ctx L h =
                (∑ i : Fin fk.k_om,
                  (ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin (fk.om i).1) / h -
                    ctx.P.betaSet ctx.q h ctx.lam (ctx.P.downSubtree ctx.origin (fk.om i).1))) +
                rankAlpha ctx.lam * (fk.k_d : ℝ) := by
            rw [Finset.sum_union fk.hdisj_ok]
            congr 1
            · rw [← Finset.sum_coe_sort fk.I_om,
                ← Fintype.sum_equiv fk.om (fun i => branchPrice ctx (fk.om i).1 h)
                  (fun v => branchPrice ctx v.1 h) (fun _ => rfl)]
              refine Finset.sum_congr rfl fun i _ => ?_
              unfold branchPrice
              exact min_eq_right ((hq_eq3 hq3).1 i)
            · rw [← Finset.sum_coe_sort fk.I_kd,
                ← Fintype.sum_equiv fk.kd (fun i => branchPrice ctx (fk.kd i).1 h)
                  (fun v => branchPrice ctx v.1 h) (fun _ => rfl)]
              trans (∑ _i : Fin fk.k_d, rankAlpha ctx.lam)
              · refine Finset.sum_congr rfl fun i _ => ?_
                unfold branchPrice
                exact min_eq_left ((hq_eq3 hq3).2 i)
              · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
          rw [hsum_price]
          simp only [hq3, ↓reduceIte]
          rw [hdiv1, one_mul]
          linarith
        · simp only [hq3, ↓reduceIte]
          have hkom0 := hq_ne3 hq3
          have hsum0 : (∑ i : Fin fk.k_om,
              (ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin (fk.om i).1) / h -
                ctx.P.betaSet ctx.q h ctx.lam (ctx.P.downSubtree ctx.origin (fk.om i).1))) = 0 :=
            Finset.sum_eq_zero fun i _ => (Nat.not_lt_zero i.1 (hkom0 ▸ i.2)).elim
          rw [hsum0, add_zero]
      have htot := htotal_raw k hk ω hGbω
      rw [hom_eq, hsel_eq, ← Real.rpow_add htau_pos, ← Real.rpow_add htau_pos] at htot
      have hpow_le : τ ^ ((((fk.m : ℝ) / ((ctx.q - fk.r0 : ℕ) : ℝ)) *
          (1 + rankAlpha ctx.lam * (fk.k_d : ℝ) + 2 * gamma ctx.q * (fk.k_u : ℝ))) +
          (∑ i : Fin fk.k_om,
            (ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin (fk.om i).1) / h -
              ctx.P.betaSet ctx.q h ctx.lam (ctx.P.downSubtree ctx.origin (fk.om i).1))) +
          (-∑ i : Fin fk.m, forkH ctx (fk.sel i).1 h)) ≤ τ ^ forkRStar ctx fk h := by
        refine Real.rpow_le_rpow_of_exponent_le htau1 ?_
        unfold forkRStar; linarith
      have hfront_nn : 0 ≤ C_tot * ((ctx.H (φ k)).M ctx.lam)⁻¹ ^ fk.m *
          ρ_full_raw k (fk.fullRecordOf ωp) :=
        mul_nonneg (mul_nonneg (le_of_lt hC_tot_pos)
          (pow_nonneg (inv_nonneg.mpr (le_trans zero_le_one (hj_pM (φ k) hk_pM).2)) _))
          ((hρ_full_prob k).1 _)
      exact le_trans htot (mul_le_mul_of_nonneg_left hpow_le hfront_nn)
    -- Step 6: Rule out `forkRStar ≤ 0` (`o(1)` mass) and obtain `G_0` with `0 < forkRStar`.
    have hle0_tend : Tendsto (fun j => prob (Ω_b.law j) (fun ω =>
        G_b j ω ∧ forkRStar ctx fk
          (slopeH (ctx.H (φ (j + j_base))).p (inp.tau (φ (j + j_base)) (π (j + j_base) ω).1)) ≤ 0))
        atTop (nhds 0) := by
      have hM_tend : Tendsto (fun j => (ctx.H (φ (j + j_base))).M ctx.lam) atTop atTop :=
        ctx.M_tendsto_atTop.comp ((hφ.comp (fun _ _ h => Nat.add_lt_add_right h j_base)).tendsto_atTop)
      have hupper : Tendsto (fun j => C_tot * ((ctx.H (φ (j + j_base))).M ctx.lam)⁻¹ ^ fk.m)
          atTop (nhds 0) := by
        have h1 : Tendsto (fun j => ((ctx.H (φ (j + j_base))).M ctx.lam)⁻¹ ^ fk.m)
            atTop (nhds ((0 : ℝ) ^ fk.m)) := (tendsto_inv_atTop_zero.comp hM_tend).pow fk.m
        rw [zero_pow (by have := fk.hm_pos; omega)] at h1
        simpa using h1.const_mul C_tot
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
        (fun j => prob_nonneg (Ω_b.isProb j).1 _) (fun j => ?_)
      set k := j + j_base
      have hk : j_base ≤ k := Nat.le_add_left j_base j
      have hk_pM : j_pM ≤ φ k := le_trans (le_max_right j_sl j_pM) (le_trans hk (hφ.id_le k))
      change prob (Ω.law k) (fun ω => G_raw k ω ∧ forkRStar ctx fk
        (slopeH (ctx.H (φ k)).p (inp.tau (φ k) (π k ω).1)) ≤ 0) ≤
        C_tot * ((ctx.H (φ k)).M ctx.lam)⁻¹ ^ fk.m
      rw [← sum_prob_and_eq (Ω.law k) _ (fun ω => ctx.subtreeRecordOf u_F (φ k) (π k ω))]
      have hterm : ∀ w : ctx.SubtreeRecord u_F (φ k),
          prob (Ω.law k) (fun ω => (G_raw k ω ∧ forkRStar ctx fk
              (slopeH (ctx.H (φ k)).p (inp.tau (φ k) (π k ω).1)) ≤ 0) ∧
            ctx.subtreeRecordOf u_F (φ k) (π k ω) = w) ≤
          C_tot * ((ctx.H (φ k)).M ctx.lam)⁻¹ ^ fk.m * ρ_star_raw k w := by
        intro w
        by_cases hex : ∃ ω, (G_raw k ω ∧ forkRStar ctx fk
            (slopeH (ctx.H (φ k)).p (inp.tau (φ k) (π k ω).1)) ≤ 0) ∧
            ctx.subtreeRecordOf u_F (φ k) (π k ω) = w
        · rcases hex with ⟨ω, ⟨hGbω, hRle⟩, rfl⟩
          have hsub : prob (Ω.law k) (fun ω' => (G_raw k ω' ∧ forkRStar ctx fk
                (slopeH (ctx.H (φ k)).p (inp.tau (φ k) (π k ω').1)) ≤ 0) ∧
              ctx.subtreeRecordOf u_F (φ k) (π k ω') = ctx.subtreeRecordOf u_F (φ k) (π k ω)) ≤
              prob (Ω.law k) (fun ω' => G_raw k ω' ∧
                ctx.subtreeRecordOf u_F (φ k) (π k ω') = ctx.subtreeRecordOf u_F (φ k) (π k ω)) :=
            prob_mono (Ω.isProb k).1 fun _ h => ⟨h.1.1, h.2⟩
          have htau1 : 1 ≤ inp.tau (φ k) (π k ω).1 := by
            rw [← hπ_ref_walk k ω]; exact (inp.tau_bounds (φ k) (π_ref k ω) (hE_rank k ω hGbω.1.1)).1
          have hpow1 : (inp.tau (φ k) (π k ω).1) ^ forkRStar ctx fk
              (slopeH (ctx.H (φ k)).p (inp.tau (φ k) (π k ω).1)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos htau1 hRle
          have hρ_le : ρ_full_raw k (fk.fullRecordOf (π k ω)) ≤
              ρ_star_raw k (ctx.subtreeRecordOf u_F (φ k) (π k ω)) := by
            unfold InductionContext.subtreeRecordOf
            rw [← fk.ofFullRecord_fullRecordOf (π k ω)]
            exact marginal_ge_law (hρ_full_prob k).1 _ _
          have hfront_nn : 0 ≤ C_tot * ((ctx.H (φ k)).M ctx.lam)⁻¹ ^ fk.m :=
            mul_nonneg (le_of_lt hC_tot_pos)
              (pow_nonneg (inv_nonneg.mpr (le_trans zero_le_one (hj_pM (φ k) hk_pM).2)) _)
          calc
            prob (Ω.law k) (fun ω' => (G_raw k ω' ∧ _) ∧ _)
                ≤ C_tot * ((ctx.H (φ k)).M ctx.lam)⁻¹ ^ fk.m * ρ_full_raw k (fk.fullRecordOf (π k ω)) *
                  (inp.tau (φ k) (π k ω).1) ^ forkRStar ctx fk _ :=
                  le_trans hsub (htotal_R k hk ω hGbω)
            _ ≤ C_tot * ((ctx.H (φ k)).M ctx.lam)⁻¹ ^ fk.m * ρ_full_raw k (fk.fullRecordOf (π k ω)) * 1 :=
                  mul_le_mul_of_nonneg_left hpow1 (mul_nonneg hfront_nn ((hρ_full_prob k).1 _))
            _ = C_tot * ((ctx.H (φ k)).M ctx.lam)⁻¹ ^ fk.m * ρ_full_raw k (fk.fullRecordOf (π k ω)) := mul_one _
            _ ≤ C_tot * ((ctx.H (φ k)).M ctx.lam)⁻¹ ^ fk.m * ρ_star_raw k (ctx.subtreeRecordOf u_F (φ k) (π k ω)) :=
                  mul_le_mul_of_nonneg_left hρ_le hfront_nn
        · have h0 : prob (Ω.law k) (fun ω => (G_raw k ω ∧ forkRStar ctx fk
              (slopeH (ctx.H (φ k)).p (inp.tau (φ k) (π k ω).1)) ≤ 0) ∧
              ctx.subtreeRecordOf u_F (φ k) (π k ω) = w) = 0 := by
            rw [prob_eq_sum_filter]
            refine Finset.sum_eq_zero fun ω hω => (hex ⟨ω, (Finset.mem_filter.mp hω).2⟩).elim
          rw [h0]
          exact mul_nonneg (mul_nonneg (le_of_lt hC_tot_pos)
            (pow_nonneg (inv_nonneg.mpr (le_trans zero_le_one (hj_pM (φ k) hk_pM).2)) _))
            ((hρ_star_prob k).1 w)
      calc
        ∑ w, prob (Ω.law k) _ ≤ ∑ w, C_tot * ((ctx.H (φ k)).M ctx.lam)⁻¹ ^ fk.m * ρ_star_raw k w :=
            Finset.sum_le_sum fun w _ => hterm w
        _ = C_tot * ((ctx.H (φ k)).M ctx.lam)⁻¹ ^ fk.m * ∑ w, ρ_star_raw k w := (Finset.mul_sum _ _ _).symm
        _ = C_tot * ((ctx.H (φ k)).M ctx.lam)⁻¹ ^ fk.m := by rw [(hρ_star_prob k).2, mul_one]
    obtain ⟨j_r, hGr_pos⟩ := hGb_pos.inter_compl_tendsto_zero hle0_tend
    let j_fin := j_r + j_base
    let G_0 : ∀ j, (Ω.subseq (fun j => j + j_fin)).Ω j → Prop := fun j ω =>
      G_raw (j + j_fin) ω ∧
      0 < forkRStar ctx fk
        (slopeH (ctx.H (φ (j + j_fin))).p (inp.tau (φ (j + j_fin)) (π (j + j_fin) ω).1))
    have hG0_pos : PositiveEvent (Ω.subseq (fun j => j + j_fin)) G_0 := by
      rcases hGr_pos with ⟨ε, hε, hb⟩
      refine ⟨ε, hε, fun j => ?_⟩
      have hj := hb j
      dsimp only [ProbSeq.subseq, Ω_b, G_b] at hj ⊢
      let Q : ∀ k, Ω.Ω k → Prop := fun k ω =>
        G_raw k ω ∧ 0 < forkRStar ctx fk
          (slopeH (ctx.H (φ k)).p (inp.tau (φ k) (π k ω).1))
      have hcongr : prob (Ω.law (j + j_r + j_base))
          (fun ω => G_raw (j + j_r + j_base) ω ∧ ¬(G_raw (j + j_r + j_base) ω ∧
            forkRStar ctx fk (slopeH (ctx.H (φ (j + j_r + j_base))).p
              (inp.tau (φ (j + j_r + j_base)) (π (j + j_r + j_base) ω).1)) ≤ 0)) =
          prob (Ω.law (j + j_r + j_base)) (Q (j + j_r + j_base)) :=
        prob_congr (fun _ => rfl) fun ω =>
          ⟨fun ⟨h1, h2⟩ => ⟨h1, lt_of_not_ge (fun hle => h2 ⟨h1, hle⟩)⟩,
           fun ⟨h1, hgt⟩ => ⟨h1, fun ⟨_, hle⟩ => not_lt.mpr hle hgt⟩⟩
      have hidx : j + j_r + j_base = j + j_fin := by omega
      have hshift : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂),
          prob (Ω.law k₁) (Q k₁) = prob (Ω.law k₂) (Q k₂) := by
        rintro k₁ _ rfl; rfl
      exact le_trans hj (le_of_eq (hcongr.trans (hshift _ _ hidx)))
    have hfin_ge_base : ∀ j, j_base ≤ j + j_fin := fun j => by dsimp only [j_fin]; omega
    have hfin_ge_pM : ∀ j, j_pM ≤ φ (j + j_fin) := fun j =>
      le_trans (le_max_right j_sl j_pM) (le_trans (hfin_ge_base j) (hφ.id_le _))
    refine ⟨j_fin, G_0, C_tot, hC_tot_pos, hG0_pos, fun j ω hG0 => ?_, fun hq3 hm1 he1 => ?_⟩
    · refine ⟨hG0.1.1.1, hG0.1.1.2,
        (hj_pM (φ (j + j_fin)) (hfin_ge_pM j)).1,
        (hj_pM (φ (j + j_fin)) (hfin_ge_pM j)).2,
        (hhpos _ ω hG0.1.1.1).1, hG0.2⟩
    · -- Step 7: When `q = 3, m = 1, e = 1`, extract `ρ_lab` with `ρ_full = ν(c) * ρ_lab_no_c`.
      have hr1 : ctx.P.r fk.x = 1 := by
        have h1 := ctx.P.r_pos fk.x; have h2 := fk.hfork_le
        unfold ForkData.e at he1; omega
      have hr0_eq : fk.r0 = 2 := by unfold ForkData.r0; omega
      have hmt : fk.m = ctx.q - fk.r0 := by omega
      have ⟨hxu, huo⟩ := fk.parent_eq_of_e he1
      obtain ⟨μ_d, μ_u, hμd_prob, hμu_prob, hμ_fac⟩ := hμ_prod hmt
      let NoAnchor (j : ℕ) :=
        Fin (ctx.n (φ (j + j_fin))) ×
        (∀ i : Fin fk.k_d, Fin (ctx.n (φ (j + j_fin))) × DownRem ctx.P ctx.origin (fk.kd i).1 (ctx.n (φ (j + j_fin)))) ×
        (∀ _i : Fin fk.k_u, Fin (ctx.n (φ (j + j_fin))) × UpRem ctx.P ctx.origin u_F fk.x (ctx.n (φ (j + j_fin)))) ×
        (∀ i : Fin fk.k_om, SubLabels ctx.P (ctx.n (φ (j + j_fin))) (ctx.P.downSubtree ctx.origin (fk.om i).1)) ×
        (∀ i : Fin fk.m, SubLabels ctx.P (ctx.n (φ (j + j_fin))) (ctx.P.downSubtree ctx.origin (fk.sel i).1))
      let padRec : ∀ j, NoAnchor j → fk.FullRecord (ctx.n (φ (j + j_fin))) := fun j r =>
        (((fun a : Fin fk.r0 => if a.1 = 0 then r.1 else ⟨0, (ctx.H (φ (j + j_fin))).n_pos⟩),
          r.2.1, r.2.2.1), r.2.2.2.1, r.2.2.2.2)
      let stripRec : ∀ j, fk.FullRecord (ctx.n (φ (j + j_fin))) → NoAnchor j := fun _ rec =>
        (rec.1.1 ⟨0, by omega⟩, rec.1.2.1, rec.1.2.2, rec.2.1, rec.2.2)
      let ρ_no : ∀ j, NoAnchor j → ℝ := fun j r =>
        (ctx.H (φ (j + j_fin))).nuClass (!bX) r.1 *
        (∏ i : Fin fk.k_d, μ_d i (j + j_fin) (r.2.1 i)) *
        (∏ i : Fin fk.k_u, μ_u i (j + j_fin) (r.2.2.1 i)) *
        (∏ i : Fin fk.k_om, ctx.stdSigma (φ (j + j_fin)) (fk.om i).1 (r.2.2.2.1 i)) *
        (∏ i : Fin fk.m, ctx.qStarLaw (φ (j + j_fin)) (fk.sel i).1
          (stdLabelComp (ctx.H (φ (j + j_fin))) (ctx.S (φ (j + j_fin))) ctx.P ctx.flip (fk.sel i).1)
          (r.2.2.2.2 i))
      have hρ_no_prob : ∀ j, IsProb (ρ_no j) := fun j => by
        refine ⟨fun r => mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
          ((ctx.H _).nuClass_nonneg _ _) (Finset.prod_nonneg fun i _ => (hμd_prob i _).1 _))
          (Finset.prod_nonneg fun i _ => (hμu_prob i _).1 _))
          (Finset.prod_nonneg fun i _ => ((ctx.stdExpSeq.isProb _).marginal _).1 _))
          (Finset.prod_nonneg fun i _ => (ctx.qStarLaw_isProb _ _
            (stdLabelComp_isProb _ _ _ _ ctx.r_le_q _)).1 _), ?_⟩
        dsimp only [ρ_no]
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum]
        have h1 : ∑ w : (∀ i : Fin fk.m, SubLabels ctx.P (ctx.n (φ (j + j_fin)))
            (ctx.P.downSubtree ctx.origin (fk.sel i).1)),
            ∏ i : Fin fk.m, ctx.qStarLaw (φ (j + j_fin)) (fk.sel i).1
              (stdLabelComp (ctx.H (φ (j + j_fin))) (ctx.S (φ (j + j_fin))) ctx.P ctx.flip (fk.sel i).1)
              (w i) = 1 := by
          rw [← Fintype.prod_sum]
          exact Finset.prod_eq_one fun i _ =>
            (ctx.qStarLaw_isProb _ _ (stdLabelComp_isProb _ _ _ _ ctx.r_le_q _)).2
        have h2 : ∑ w : (∀ i : Fin fk.k_om, SubLabels ctx.P (ctx.n (φ (j + j_fin)))
            (ctx.P.downSubtree ctx.origin (fk.om i).1)),
            ∏ i : Fin fk.k_om, ctx.stdSigma (φ (j + j_fin)) (fk.om i).1 (w i) = 1 := by
          rw [← Fintype.prod_sum]
          exact Finset.prod_eq_one fun i _ => ((ctx.stdExpSeq.isProb _).marginal _).2
        have h3 : ∑ w : (∀ _i : Fin fk.k_u, Fin (ctx.n (φ (j + j_fin))) ×
            UpRem ctx.P ctx.origin u_F fk.x (ctx.n (φ (j + j_fin)))),
            ∏ i : Fin fk.k_u, μ_u i (j + j_fin) (w i) = 1 := by
          rw [← Fintype.prod_sum]
          exact Finset.prod_eq_one fun i _ => (hμu_prob i _).2
        have h4 : ∑ w : (∀ i : Fin fk.k_d, Fin (ctx.n (φ (j + j_fin))) ×
            DownRem ctx.P ctx.origin (fk.kd i).1 (ctx.n (φ (j + j_fin)))),
            ∏ i : Fin fk.k_d, μ_d i (j + j_fin) (w i) = 1 := by
          rw [← Fintype.prod_sum]
          exact Finset.prod_eq_one fun i _ => (hμd_prob i _).2
        simp_rw [h1, mul_one, h2, mul_one, h3, mul_one, h4, mul_one]
        exact ((ctx.H _).nuClass_isProb _).2
      let ρ_lab : ∀ j, SubLabels ctx.P (ctx.n (φ (j + j_fin))) (ctx.P.downSubtree ctx.origin u_F) → ℝ :=
        fun j => marginal (ρ_no j) (fun r => fk.labelsOfFullRecord (ctx.n (φ (j + j_fin))) (padRec j r))
      refine ⟨ρ_lab, fun j => (hρ_no_prob j).marginal _, fun j ω hG0ω => ?_⟩
      set k := j + j_fin
      set ωp := π k ω
      have htot_fin :
          prob (Ω.law k) (fun ω' => G_0 j ω' ∧
              ctx.subtreeRecordOf u_F (φ k) (π k ω') = ctx.subtreeRecordOf u_F (φ k) ωp) ≤
            C_tot * ((ctx.H (φ k)).M ctx.lam)⁻¹ *
            ρ_full_raw k (fk.fullRecordOf ωp) *
            (inp.tau (φ k) ωp.1) ^ forkRStar ctx fk (slopeH (ctx.H (φ k)).p (inp.tau (φ k) ωp.1)) := by
        have hsub : prob (Ω.law k) (fun ω' => G_0 j ω' ∧
              ctx.subtreeRecordOf u_F (φ k) (π k ω') = ctx.subtreeRecordOf u_F (φ k) ωp) ≤
            prob (Ω.law k) (fun ω' => G_raw k ω' ∧
              ctx.subtreeRecordOf u_F (φ k) (π k ω') = ctx.subtreeRecordOf u_F (φ k) ωp) :=
          prob_mono (Ω.isProb k).1 fun _ h => ⟨h.1.1, h.2⟩
        have hstep := htotal_R k (hfin_ge_base j) ω hG0ω.1
        have hpow1 : ((ctx.H (φ k)).M ctx.lam)⁻¹ ^ fk.m = ((ctx.H (φ k)).M ctx.lam)⁻¹ := by
          rw [hm1, pow_one]
        rw [hpow1] at hstep
        exact le_trans hsub hstep
      have hprod_r0 : (∏ a : Fin fk.r0, (ctx.H (φ k)).nuClass (!bX) (fk.dirSteps ωp a)) =
          (ctx.H (φ k)).nuClass (!bX) (fk.dirSteps ωp ⟨0, by omega⟩) *
          (ctx.H (φ k)).nuClass (!bX) (ωp.1 (ctx.P.parent ctx.origin u_F)) := by
        have heq2 : (∏ a : Fin fk.r0, (ctx.H (φ k)).nuClass (!bX) (fk.dirSteps ωp a)) =
            ∏ a : Fin 2, (ctx.H (φ k)).nuClass (!bX) (fk.dirSteps ωp (finCongr hr0_eq.symm a)) :=
          (Fintype.prod_equiv (finCongr hr0_eq.symm) _ _ (fun _ => rfl)).symm
        rw [heq2, Fin.prod_univ_two]
        congr 1
        dsimp only [finCongr, ForkData.dirSteps]
        have hnot : ¬(1 < ctx.P.r fk.x) := by omega
        simp [hnot]
      have hpar_side_uF : (!bX) = ctx.P.hostSide ctx.flip (ctx.P.parent ctx.origin u_F) := by
        have hxo : fk.x ≠ ctx.origin := fun h0 => huo (hxu.symm.trans h0)
        rw [← hxu, hpar_side hxo]
      have hfac_eq :
          ρ_full_raw k (fk.fullRecordOf ωp) =
          (ctx.H (φ k)).nuClass (ctx.P.hostSide ctx.flip (ctx.P.parent ctx.origin u_F))
            (ωp.1 (ctx.P.parent ctx.origin u_F)) *
          ρ_no j (stripRec j (fk.fullRecordOf ωp)) := by
        dsimp only [ρ_full_raw, ForkData.fullRecordOf]
        rw [hμ_fac k (fk.baseObsOf ωp)]
        dsimp only [ForkData.baseObsOf, ρ_no, stripRec]
        rw [hprod_r0, ← hpar_side_uF]
        ring
      have hpad_labels :
          fk.labelsOfFullRecord (ctx.n (φ k)) (padRec j (stripRec j (fk.fullRecordOf ωp))) =
            restrictLabels (ctx.P.downSubtree ctx.origin u_F) ωp.2 := by
        rw [← fk.labelsOfFullRecord_fullRecordOf ωp]
        funext ⟨z, hz⟩
        unfold ForkData.labelsOfFullRecord
        dsimp only
        by_cases hzx : z = fk.x
        · subst hzx
          simp only [↓reduceDIte, cast_eq]
          funext i
          have hi0 : i.1 = 0 := by have := i.2; omega
          dsimp only [padRec, stripRec]
          simp only [hi0, ↓reduceIte]
        · simp only [hzx, ↓reduceDIte]
          have hdesc : z ∈ ctx.P.downSubtree ctx.origin fk.x := hxu.symm ▸ hz
          simp only [hdesc, ↓reduceDIte]
          split_ifs <;> rfl
      have hρ_lab_ge : ρ_no j (stripRec j (fk.fullRecordOf ωp)) ≤
          ρ_lab j (restrictLabels (ctx.P.downSubtree ctx.origin u_F) ωp.2) := by
        rw [← hpad_labels]
        exact marginal_ge_law (hρ_no_prob j).1 _ _
      rw [hfac_eq] at htot_fin
      have hfront_nn : 0 ≤ C_tot * ((ctx.H (φ k)).M ctx.lam)⁻¹ *
          (ctx.H (φ k)).nuClass (ctx.P.hostSide ctx.flip (ctx.P.parent ctx.origin u_F))
            (ωp.1 (ctx.P.parent ctx.origin u_F)) :=
        mul_nonneg (mul_nonneg (le_of_lt hC_tot_pos)
          (inv_nonneg.mpr (le_trans zero_le_one (hj_pM (φ k) (hfin_ge_pM j)).2)))
          ((ctx.H _).nuClass_nonneg _ _)
      have htau_nn : 0 ≤ (inp.tau (φ k) ωp.1) ^
          forkRStar ctx fk (slopeH (ctx.H (φ k)).p (inp.tau (φ k) ωp.1)) :=
        Real.rpow_nonneg (le_trans zero_le_one (by
          dsimp only [ωp]
          rw [← hπ_ref_walk k ω]
          exact (inp.tau_bounds (φ k) (π_ref k ω) (hE_rank k ω hG0ω.1.1.1)).1)) _
      calc
        prob (Ω.law k) (fun ω' => G_0 j ω' ∧
              ctx.subtreeRecordOf u_F (φ k) (π k ω') = ctx.subtreeRecordOf u_F (φ k) ωp)
            ≤ C_tot * ((ctx.H (φ k)).M ctx.lam)⁻¹ *
              ((ctx.H (φ k)).nuClass (ctx.P.hostSide ctx.flip (ctx.P.parent ctx.origin u_F))
                (ωp.1 (ctx.P.parent ctx.origin u_F)) *
              ρ_no j (stripRec j (fk.fullRecordOf ωp))) *
              (inp.tau (φ k) ωp.1) ^ forkRStar ctx fk (slopeH (ctx.H (φ k)).p (inp.tau (φ k) ωp.1)) := htot_fin
        _ = (C_tot * ((ctx.H (φ k)).M ctx.lam)⁻¹ *
              (ctx.H (φ k)).nuClass (ctx.P.hostSide ctx.flip (ctx.P.parent ctx.origin u_F))
                (ωp.1 (ctx.P.parent ctx.origin u_F))) *
              ρ_no j (stripRec j (fk.fullRecordOf ωp)) *
              (inp.tau (φ k) ωp.1) ^ forkRStar ctx fk (slopeH (ctx.H (φ k)).p (inp.tau (φ k) ωp.1)) := by ring
        _ ≤ (C_tot * ((ctx.H (φ k)).M ctx.lam)⁻¹ *
              (ctx.H (φ k)).nuClass (ctx.P.hostSide ctx.flip (ctx.P.parent ctx.origin u_F))
                (ωp.1 (ctx.P.parent ctx.origin u_F))) *
              ρ_lab j (restrictLabels (ctx.P.downSubtree ctx.origin u_F) ωp.2) *
              (inp.tau (φ k) ωp.1) ^ forkRStar ctx fk (slopeH (ctx.H (φ k)).p (inp.tau (φ k) ωp.1)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ_lab_ge hfront_nn) htau_nn

end Sec6_5_CoreC

/-! ## Section 8: Sections 7 & 8 — High-Density, Two-Child, One-Child (`N_1 ≥ 1`), and Label-Change Closures -/

section Sec7_8_NumericalClosures

/-- **Section 7 (`q ≥ 4`) closure (`powers.tex`, §7.1–§7.3):**
Given `q ≥ 4`, `k_om = 0`, `r_y ≤ 2` on selected children, `0 < h ≤ 1`, positive weights on all
child branches, and `β(L) ≤ w(L)/h` on remaining downward branches, `R_* > 0` is impossible
(handles both `(q, ε) ≠ (4, 1)` and the integer endpoint `(q, ε) = (4, 1)`). -/
theorem contradiction_high_density (ctx : InductionContext) (hq4 : 4 ≤ ctx.q)
    {u_F : ctx.I} (fk : ForkData ctx.P ctx.origin u_F ctx.q)
    (hkom0 : fk.k_om = 0)
    (hsel_r : ∀ i : Fin fk.m, ctx.P.r (fk.sel i).1 ≤ 2)
    {h : ℝ} (hh_pos : 0 < h) (hh_le : h ≤ 1)
    (hw_sel_pos : ∀ i : Fin fk.m,
      0 < ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin (fk.sel i).1))
    (hw_kd_pos : ∀ i : Fin fk.k_d,
      0 < ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin (fk.kd i).1))
    (hitem1_kd : ∀ i : Fin fk.k_d,
      ctx.P.betaSet ctx.q h ctx.lam (ctx.P.downSubtree ctx.origin (fk.kd i).1) ≤
        ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin (fk.kd i).1) / h)
    (hR_pos : 0 < forkRStar ctx fk h) :
    False := by
  classical
  have hq3 : ctx.q ≠ 3 := by omega
  set eps : ℝ := epsOfLam ctx.lam
  have heps_ioc := epsOfLam_mem_Ioc ctx.lam_nonneg
  have heps_eq : eps = (ctx.q : ℝ) + 1 - ctx.lam := by
    dsimp only [eps]; unfold epsOfLam InductionContext.q; ring
  have hcard_sel : fk.I_sel.card = fk.m := by
    have h1 := Fintype.card_congr fk.sel
    rw [Fintype.card_fin, Fintype.card_coe] at h1
    exact h1.symm
  have hcard_kd : fk.I_kd.card = fk.k_d := by
    have h1 := Fintype.card_congr fk.kd
    rw [Fintype.card_fin, Fintype.card_coe] at h1
    exact h1.symm
  have hIom_empty : fk.I_om = ∅ := by
    have h1 := Fintype.card_congr fk.om
    rw [Fintype.card_fin, Fintype.card_coe, hkom0] at h1
    exact Finset.card_eq_zero.mp h1.symm
  have hunion_sk : fk.I_sel ∪ fk.I_kd = ctx.P.children ctx.origin fk.x := by
    rw [← fk.hunion, hIom_empty, Finset.union_empty]
  -- Weight balance at `fk.x`: `(1 + r_x - λ) + ∑_{I_sel} w + ∑_{I_kd} w ≤ 1`.
  have hbal_x : (1 + (ctx.P.r fk.x : ℝ) - ctx.lam) +
      (∑ c ∈ fk.I_sel, ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin c)) +
      (∑ L ∈ fk.I_kd, ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin L)) ≤ 1 := by
    have h1 := ctx.wSet_downSubtree_le_one fk.x
    rw [ctx.P.wSet_downSubtree_eq ctx.origin fk.x ctx.lam, ← hunion_sk,
      Finset.sum_union fk.hdisj_sk] at h1
    unfold ConnectedPiece.wVert at h1
    linarith
  -- Since `q ≥ 4`, `betaSet = bCount`.
  have hbeta_eq : ∀ U : Finset ctx.I,
      ctx.P.betaSet ctx.q h ctx.lam U = (bCount ctx.q ctx.P.isA ctx.P.r U : ℝ) := by
    intro U; unfold ConnectedPiece.betaSet ConnectedPiece.bSet betaVal; simp [hq3]
  set t : ℕ := ctx.q - fk.r0
  have htre : t + ctx.P.r fk.x + fk.e = ctx.q := by
    have h1 := fk.hfork_le; dsimp only [t]; unfold ForkData.r0 ForkData.e at *; omega
  have hme : 2 ≤ fk.I_sel.card + fk.e := by rw [hcard_sel]; exact fk.hfork_ge
  have hmt : fk.I_sel.card ≤ t := by
    rw [hcard_sel]; have h1 := fk.hfork_le; unfold ForkData.r0 ForkData.e at *; omega
  have hsum_H_eq : ∑ i : Fin fk.m, forkH ctx (fk.sel i).1 h =
      ∑ c ∈ fk.I_sel, forkH ctx c h := by
    rw [← Finset.sum_coe_sort fk.I_sel (fun c => forkH ctx c h)]
    exact Fintype.sum_equiv fk.sel (fun i => forkH ctx (fk.sel i).1 h)
      (fun c => forkH ctx c.1 h) (fun _ => rfl)
  have hR_eq : forkRStar ctx fk h =
      ((fk.I_sel.card : ℝ) / (t : ℝ)) *
        (1 + alpha ctx.q eps * (fk.I_kd.card : ℝ) + 2 * gamma ctx.q * (fk.k_u : ℝ)) -
      ∑ c ∈ fk.I_sel, forkH ctx c h := by
    unfold forkRStar forkPStar
    have hnotle : ¬(h ≤ 0) := not_le.mpr hh_pos
    simp only [hnotle, hq3, ↓reduceIte]
    rw [hcard_sel, hcard_kd, hsum_H_eq]
    rfl
  -- Helper: positive weights and `r ≤ 2` indexed over `fk.I_sel` and `fk.I_kd`.
  have hw_sel' : ∀ c ∈ fk.I_sel, 0 < ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin c) := by
    intro c hc
    have h1 := hw_sel_pos (fk.sel.symm ⟨c, hc⟩)
    have hce : (fk.sel (fk.sel.symm ⟨c, hc⟩)).1 = c := congrArg Subtype.val (fk.sel.apply_symm_apply ⟨c, hc⟩)
    rwa [hce] at h1
  have hw_kd' : ∀ L ∈ fk.I_kd, 0 < ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin L) := by
    intro L hL
    have h1 := hw_kd_pos (fk.kd.symm ⟨L, hL⟩)
    have hLe : (fk.kd (fk.kd.symm ⟨L, hL⟩)).1 = L := congrArg Subtype.val (fk.kd.apply_symm_apply ⟨L, hL⟩)
    rwa [hLe] at h1
  have hitem1_kd' : ∀ L ∈ fk.I_kd,
      (bCount ctx.q ctx.P.isA ctx.P.r (ctx.P.downSubtree ctx.origin L) : ℝ) ≤
        ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin L) / h := by
    intro L hL
    have h1 := hitem1_kd (fk.kd.symm ⟨L, hL⟩)
    have hLe : (fk.kd (fk.kd.symm ⟨L, hL⟩)).1 = L := congrArg Subtype.val (fk.kd.apply_symm_apply ⟨L, hL⟩)
    rw [hLe, hbeta_eq] at h1
    exact h1
  by_cases h41 : ctx.q = 4 ∧ eps = 1
  · -- Integer endpoint `(q, ε) = (4, 1)` (`λ = 4`).
    rcases h41 with ⟨hq4eq, heps1⟩
    have hlam4 : ctx.lam = 4 := by
      rw [hq4eq, heps1] at heps_eq; norm_num at heps_eq; linarith
    have hw_sel1 : ∀ c ∈ fk.I_sel, ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin c) = 1 := by
      intro c hc
      rw [hlam4]; exact endpoint_q4_weight_eq_one (hlam4 ▸ hw_sel' c hc) (hlam4 ▸ ctx.wSet_downSubtree_le_one c)
    have hw_kd1 : ∀ L ∈ fk.I_kd, ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin L) = 1 := by
      intro L hL
      rw [hlam4]; exact endpoint_q4_weight_eq_one (hlam4 ▸ hw_kd' L hL) (hlam4 ▸ ctx.wSet_downSubtree_le_one L)
    have hsum_kd_le : ∑ L ∈ fk.I_kd, ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin L) ≤
        (t : ℝ) + (fk.e : ℝ) - (fk.I_sel.card : ℝ) := by
      have hsel_sum : ∑ c ∈ fk.I_sel, ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin c) =
          (fk.I_sel.card : ℝ) := by
        rw [Finset.sum_congr rfl hw_sel1, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hq_real : (t : ℝ) + (ctx.P.r fk.x : ℝ) + (fk.e : ℝ) = 4 := by
        have : t + ctx.P.r fk.x + fk.e = 4 := by omega
        exact_mod_cast this
      rw [hsel_sum] at hbal_x
      linarith
    have hell_le : fk.I_kd.card ≤ t :=
      endpoint_q4_ell_le_t fk.e_le_one hme hw_kd1 hsum_kd_le
    have hH_ge2 : ∀ c ∈ fk.I_sel, (2 : ℝ) ≤ forkH ctx c h := by
      intro c hc
      unfold forkH
      rw [hw_sel1 c hc, sub_self, zero_div, add_zero, hbeta_eq, hq4eq]
      have hry : ctx.P.r c ≤ 2 := by
        have h1 := hsel_r (fk.sel.symm ⟨c, hc⟩)
        have hce : (fk.sel (fk.sel.symm ⟨c, hc⟩)).1 = c :=
          congrArg Subtype.val (fk.sel.apply_symm_apply ⟨c, hc⟩)
        rwa [hce] at h1
      have hb2 : 2 ≤ bCount 4 ctx.P.isA ctx.P.r (ctx.P.downSubtree ctx.origin c) :=
        endpoint_q4_b_ge_two (ctx.P.self_mem_downSubtree ctx.origin c) hry
          (fun z _ => hq4eq ▸ ctx.r_le_q z) (hlam4 ▸ hw_sel' c hc)
      exact_mod_cast hb2
    have hle0 := high_density_endpoint_q4_Rstar_le_zero fk.e_le_one hme hmt fk.k_u_add_e_le_one
      hell_le hH_ge2
    have hq_alpha : alpha ctx.q eps = alpha 4 1 := by rw [hq4eq, heps1]
    have hq_gamma : gamma ctx.q = gamma 4 := by rw [hq4eq]
    rw [hR_eq, hq_alpha, hq_gamma] at hR_pos
    linarith
  · -- General case `q ≥ 4`, `(q, ε) ≠ (4, 1)`.
    let δ : ctx.I → ℝ := fun c => 1 - ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin c)
    let H_val : ctx.I → ℝ := fun c => forkH ctx c h
    have hpos_branch : ∀ c ∈ ctx.P.children ctx.origin fk.x,
        highC1 ctx.q eps * ((ctx.P.downSubtree ctx.origin c).card : ℝ) + highC0 ctx.q +
          highA ctx.q * ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin c) ≤
        (bCount ctx.q ctx.P.isA ctx.P.r (ctx.P.downSubtree ctx.origin c) : ℝ) := by
      intro c hc
      exact position_count_ineq ctx.three_le_q heps_eq (fun z _ => ctx.r_le_q z)
        (ctx.P.downSubtree_structural_count ctx.pendant_roots ctx.origin c (fk.child_isB hc))
    have hδ_nn : ∀ c ∈ fk.I_sel, 0 ≤ δ c := fun c _ => by
      dsimp only [δ]; linarith [ctx.wSet_downSubtree_le_one c]
    have hδ_le1 : ∀ c ∈ fk.I_sel, δ c ≤ 1 := fun c hc => by
      dsimp only [δ]; linarith [hw_sel' c hc]
    have hH_ge : ∀ c ∈ fk.I_sel, highC1 ctx.q eps + highC0 ctx.q * δ c ≤ H_val c - 1 := by
      intro c hc
      have hc_ch : c ∈ ctx.P.children ctx.origin fk.x := by
        rw [← hunion_sk]; exact Finset.mem_union_left _ hc
      exact high_H_sub_one_ge hq4 heps_ioc.2 hh_pos hh_le rfl (hδ_nn c hc)
        (Finset.card_pos.mpr (ctx.P.downSubtree_nonempty ctx.origin c))
        (by dsimp only [H_val, forkH, δ]; rw [hbeta_eq]) (hpos_branch c hc_ch)
    have hpair : ∀ c ∈ fk.I_sel, ∀ L ∈ fk.I_kd,
        highC1 ctx.q eps + highC0 ctx.q * δ c ≤
          ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin L) * (H_val c - 1) := by
      intro c hc L hL
      have hc_ch : c ∈ ctx.P.children ctx.origin fk.x := by
        rw [← hunion_sk]; exact Finset.mem_union_left _ hc
      have hL_ch : L ∈ ctx.P.children ctx.origin fk.x := by
        rw [← hunion_sk]; exact Finset.mem_union_right _ hL
      exact high_branch_compare_pair hq4 heps_ioc.2 rfl (hδ_nn c hc) (hw_kd' L hL)
        (by dsimp only [H_val, forkH, δ]; rw [hbeta_eq])
        (hpos_branch c hc_ch) (hpos_branch L hL_ch) (hitem1_kd' L hL)
        (determinant_ineq_finset (ctx.P.downSubtree_nonempty ctx.origin c) (hδ_nn c hc) (hw_kd' L hL))
    have hI_ne : fk.I_sel.Nonempty := Finset.card_pos.mp (by rw [hcard_sel]; exact fk.hm_pos)
    have hR_nn : 0 ≤ (∑ c ∈ fk.I_sel, H_val c) / (fk.I_sel.card : ℝ) - 1 := by
      have hRC := high_R_ge_Cstar_pos hq4 heps_ioc.2 hI_ne hδ_nn hH_ge
      linarith [hRC.1, hRC.2]
    set Bstar : ℝ := (t : ℝ) + 1 + (fk.e : ℝ) - eps - (fk.I_sel.card : ℝ) + ∑ c ∈ fk.I_sel, δ c
    have hsum_wL : ∑ L ∈ fk.I_kd, ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin L) ≤ Bstar :=
      high_sum_wL_le_Bstar htre heps_eq (fun _ _ => rfl) hbal_x
    have hell_bound := high_ell_Cstar_le_Bstar_R hI_ne hR_nn hpair hsum_wL
    have hle0 := high_density_Rstar_le_zero hq4 (le_of_lt heps_ioc.1) heps_ioc.2 h41
      (ctx.P.r_pos fk.x) htre fk.e_le_one hme hmt fk.k_u_add_e_le_one hδ_nn hδ_le1 hH_ge rfl
      hell_bound
    rw [hR_eq] at hR_pos
    linarith

/-- **Shared Core D (`contradiction_q3_m2`, `powers.tex` §§8.2, 8.3):**
When `q = 3` and `m = 2` (reused on BOTH the standard space in §8.2 AND the coupled space in §8.3),
`R_* > 0` is impossible. -/
theorem contradiction_q3_m2 (ctx : InductionContext) (hq3 : ctx.q = 3)
    {u_F : ctx.I} (fk : ForkData ctx.P ctx.origin u_F ctx.q)
    (hm2 : fk.m = 2)
    (hsel_r : ∀ i : Fin fk.m, ctx.P.r (fk.sel i).1 ≤ 2)
    {h : ℝ} (hh_pos : 0 < h)
    (hw_sel_pos : ∀ i : Fin fk.m,
      0 < ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin (fk.sel i).1))
    (hw_add_pos : ∀ L ∈ fk.I_om ∪ fk.I_kd,
      0 < ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin L))
    (hitem1_add : ∀ L ∈ fk.I_om ∪ fk.I_kd,
      ctx.P.betaSet ctx.q h ctx.lam (ctx.P.downSubtree ctx.origin L) ≤
        ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin L) / h)
    (hR_pos : 0 < forkRStar ctx fk h) :
    False := by
  classical
  set s : ℝ := ctx.lam - 3
  have hs : 0 ≤ s := by dsimp only [s]; linarith [ctx.three_le_lam]
  have hlam_eq : ctx.lam = 3 + s := by dsimp only [s]; ring
  set z : ℝ := s / h
  have hz : 0 ≤ z := div_nonneg hs (le_of_lt hh_pos)
  have hα3 : rankAlpha ctx.lam = 3 / 5 := by
    unfold rankAlpha; change alpha ctx.q (epsOfLam ctx.lam) = 3 / 5
    rw [hq3]; exact alpha_three _
  have hbeta3 : ∀ U : Finset ctx.I,
      ctx.P.betaSet ctx.q h ctx.lam U = betaThree z (bCount 3 ctx.P.isA ctx.P.r U) := by
    intro U
    unfold ConnectedPiece.betaSet ConnectedPiece.bSet betaVal
    simp only [hq3, hh_pos, and_self, ↓reduceIte]; rfl
  have hr_x1 : ctx.P.r fk.x = 1 := by
    have h1 := ctx.P.r_pos fk.x; have h2 := fk.hfork_le; omega
  let i0 : Fin fk.m := ⟨0, by omega⟩
  let i1 : Fin fk.m := ⟨1, by omega⟩
  set y0 : ctx.I := (fk.sel i0).1
  set y1 : ctx.I := (fk.sel i1).1
  have hy01 : y0 ≠ y1 := fun h0 => by
    have hfin := fk.sel.injective (Subtype.ext h0)
    have hval := congrArg Fin.val hfin
    dsimp only [i0, i1] at hval; omega
  have hIsel_eq : fk.I_sel = {y0, y1} := by
    apply Finset.eq_of_subset_of_card_le
    · intro c hc
      have h1 : y0 ∈ ({y0, y1} : Finset ctx.I) := Finset.mem_insert_self y0 {y1}
      have h2 : y1 ∈ ({y0, y1} : Finset ctx.I) := Finset.mem_insert_of_mem (Finset.mem_singleton_self y1)
      let i := fk.sel.symm ⟨c, hc⟩
      have hce : (fk.sel i).1 = c := congrArg Subtype.val (fk.sel.apply_symm_apply ⟨c, hc⟩)
      have hi : i = i0 ∨ i = i1 := by
        have := i.2; rcases (show i.1 = 0 ∨ i.1 = 1 by omega) with h0 | h1
        · exact Or.inl (Fin.ext h0)
        · exact Or.inr (Fin.ext h1)
      rcases hi with hi0 | hi1
      · rw [hi0] at hce; rwa [← hce]
      · rw [hi1] at hce; rwa [← hce]
    · rw [Finset.card_pair hy01]
      have h1 := Fintype.card_congr fk.sel
      rw [Fintype.card_fin, Fintype.card_coe, hm2] at h1
      omega
  set I_add : Finset ctx.I := fk.I_om ∪ fk.I_kd
  have hdisj_sa : Disjoint fk.I_sel I_add :=
    Finset.disjoint_union_right.mpr ⟨fk.hdisj_so, fk.hdisj_sk⟩
  have hunion_sa : fk.I_sel ∪ I_add = ctx.P.children ctx.origin fk.x := by
    rw [← Finset.union_assoc, fk.hunion]
  -- Define `δ, D, u` for the two selected children `y0, y1`, and `W, a` on `I_add`.
  set w0 := ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin y0)
  set w1 := ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin y1)
  set δ0 := 1 - w0
  set δ1 := 1 - w1
  set D0 := δ0 / h
  set D1 := δ1 / h
  set u0 := betaThree z (bCount 3 ctx.P.isA ctx.P.r (ctx.P.downSubtree ctx.origin y0)) - 1 + D0
  set u1 := betaThree z (bCount 3 ctx.P.isA ctx.P.r (ctx.P.downSubtree ctx.origin y1)) - 1 + D1
  have hδ0 : 0 ≤ δ0 := by dsimp only [δ0, w0]; linarith [ctx.wSet_downSubtree_le_one y0]
  have hδ1 : 0 ≤ δ1 := by dsimp only [δ1, w1]; linarith [ctx.wSet_downSubtree_le_one y1]
  have hD0 : 0 ≤ D0 := div_nonneg hδ0 (le_of_lt hh_pos)
  have hD1 : 0 ≤ D1 := div_nonneg hδ1 (le_of_lt hh_pos)
  have hd0 := three_dU_eq (isA := ctx.P.isA) (r := ctx.P.r) (U := ctx.P.downSubtree ctx.origin y0)
    hlam_eq (fun v _ => ctx.P.r_pos v) (fun v _ => hq3 ▸ ctx.r_le_q v)
  have hd1 := three_dU_eq (isA := ctx.P.isA) (r := ctx.P.r) (U := ctx.P.downSubtree ctx.origin y1)
    hlam_eq (fun v _ => ctx.P.r_pos v) (fun v _ => hq3 ▸ ctx.r_le_q v)
  have hb0_ge1 : 1 ≤ bCount 3 ctx.P.isA ctx.P.r (ctx.P.downSubtree ctx.origin y0) := by
    have := three_dU_ge_one hs (hw_sel_pos i0) hd0; omega
  have hb1_ge1 : 1 ≤ bCount 3 ctx.P.isA ctx.P.r (ctx.P.downSubtree ctx.origin y1) := by
    have := three_dU_ge_one hs (hw_sel_pos i1) hd1; omega
  have hu0 : 0 ≤ u0 := by
    have h1 : (1 : ℝ) ≤ betaThree z (bCount 3 ctx.P.isA ctx.P.r (ctx.P.downSubtree ctx.origin y0)) :=
      le_min (by exact_mod_cast hb0_ge1) (threeK_ge_one hz)
    linarith
  have hu1 : 0 ≤ u1 := by
    have h1 : (1 : ℝ) ≤ betaThree z (bCount 3 ctx.P.isA ctx.P.r (ctx.P.downSubtree ctx.origin y1)) :=
      le_min (by exact_mod_cast hb1_ge1) (threeK_ge_one hz)
    linarith
  -- Weight balance at `fk.x`: `(-1 - s) + (1 - δ0) + (1 - δ1) + ∑_{I_add} w ≤ 1`.
  have hbal_x : (-1 - s) + (1 - δ0) + (1 - δ1) +
      ∑ L ∈ I_add, ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin L) ≤ 1 := by
    have h1 := ctx.wSet_downSubtree_le_one fk.x
    rw [ctx.P.wSet_downSubtree_eq ctx.origin fk.x ctx.lam, ← hunion_sa,
      Finset.sum_union hdisj_sa, hIsel_eq, Finset.sum_pair hy01] at h1
    have hwv : ctx.P.wVert ctx.lam fk.x = -1 - s := by
      unfold ConnectedPiece.wVert; rw [hr_x1, hlam_eq]; push_cast; ring
    rw [hwv] at h1
    dsimp only [δ0, δ1, w0, w1]
    linarith
  have hsumW : ∑ L ∈ I_add, (ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin L) / h) ≤ z + D0 + D1 :=
    three_two_children_sum_W hh_pos hbal_x
  have ha_nn : ∀ L ∈ I_add, 0 ≤ branchPrice ctx L h := fun L hL => by
    unfold branchPrice
    refine le_min (by rw [hα3]; norm_num) ?_
    linarith [hitem1_add L hL]
  have ha_le : ∀ L ∈ I_add, branchPrice ctx L h ≤ 3 / 5 := fun L _ => by
    unfold branchPrice; rw [← hα3]; exact min_le_left _ _
  have hWL_ge : ∀ L ∈ I_add,
      betaThree z (bCount 3 ctx.P.isA ctx.P.r (ctx.P.downSubtree ctx.origin L)) + branchPrice ctx L h ≤
      ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin L) / h := fun L _ => by
    unfold branchPrice
    rw [hbeta3]
    linarith [min_le_right (rankAlpha ctx.lam)
      (ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin L) / h -
        betaThree z (bCount 3 ctx.P.isA ctx.P.r (ctx.P.downSubtree ctx.origin L)))]
  have hweak0 : ∀ L ∈ I_add, branchPrice ctx L h * (z + D0) ≤
      (ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin L) / h) * u0 := fun L hL =>
    three_weak_ineq hs hh_pos (hw_sel_pos i0) (hw_add_pos L hL) rfl hδ0 rfl rfl hd0
      (three_dU_eq hlam_eq (fun v _ => ctx.P.r_pos v) (fun v _ => hq3 ▸ ctx.r_le_q v))
      (fun hb1 => card_ge_two_of_root_lt_three_and_b_pos (ctx.P.self_mem_downSubtree ctx.origin y0)
        (hsel_r i0) (fun v _ => hq3 ▸ ctx.r_le_q v) (by omega))
      (determinant_ineq_finset (ctx.P.downSubtree_nonempty ctx.origin y0) hδ0 (hw_add_pos L hL))
      (ha_nn L hL) (ha_le L hL) (hWL_ge L hL) rfl rfl
  have hweak1 : ∀ L ∈ I_add, branchPrice ctx L h * (z + D1) ≤
      (ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin L) / h) * u1 := fun L hL =>
    three_weak_ineq hs hh_pos (hw_sel_pos i1) (hw_add_pos L hL) rfl hδ1 rfl rfl hd1
      (three_dU_eq hlam_eq (fun v _ => ctx.P.r_pos v) (fun v _ => hq3 ▸ ctx.r_le_q v))
      (fun hb1 => card_ge_two_of_root_lt_three_and_b_pos (ctx.P.self_mem_downSubtree ctx.origin y1)
        (hsel_r i1) (fun v _ => hq3 ▸ ctx.r_le_q v) (by omega))
      (determinant_ineq_finset (ctx.P.downSubtree_nonempty ctx.origin y1) hδ1 (hw_add_pos L hL))
      (ha_nn L hL) (ha_le L hL) (hWL_ge L hL) rfl rfl
  have hle0 := three_two_children_Rstar_le_zero hz hD0 hD1 hu0 hu1
    (fun L hL => div_pos (hw_add_pos L hL) hh_pos) ha_nn hsumW hweak0 hweak1
  have hR_eq : forkRStar ctx fk h = (2 + ∑ L ∈ I_add, branchPrice ctx L h) - ((u0 + 1) + (u1 + 1)) := by
    unfold forkRStar forkPStar
    have hnotle : ¬(h ≤ 0) := not_le.mpr hh_pos
    simp only [hnotle, hq3, ↓reduceIte]
    have hsum_sel : ∑ i : Fin fk.m, forkH ctx (fk.sel i).1 h = (u0 + 1) + (u1 + 1) := by
      have h1 : (∑ i : Fin fk.m, forkH ctx (fk.sel i).1 h) =
          ∑ i : Fin 2, forkH ctx (fk.sel (finCongr hm2.symm i)).1 h :=
        (Fintype.sum_equiv (finCongr hm2.symm) _ _ (fun _ => rfl)).symm
      rw [h1, Fin.sum_univ_two]
      have h0f : finCongr hm2.symm (0 : Fin 2) = i0 := Fin.ext rfl
      have h1f : finCongr hm2.symm (1 : Fin 2) = i1 := Fin.ext rfl
      rw [h0f, h1f]
      have h0e : forkH ctx (fk.sel i0).1 h = u0 + 1 := by
        unfold forkH; rw [hbeta3]; dsimp only [u0, D0, δ0, w0, y0]; ring
      have h1e : forkH ctx (fk.sel i1).1 h = u1 + 1 := by
        unfold forkH; rw [hbeta3]; dsimp only [u1, D1, δ1, w1, y1]; ring
      rw [h0e, h1e]
    rw [hsum_sel, hm2]; dsimp only [I_add]; push_cast; ring
  rw [hR_eq] at hR_pos
  linarith

/-- **Section 8.4 closure (`q = 3, m = 1, e = 1, N_1(J) ≥ 1`, `powers.tex`, §8.4):**
Using `three_one_child_main` + `residual_implies_beta_bound` and §6.1 Items 2 & 3
(`prune_low_cond_mass_loss` + `expect_comparison_ratio_le_one`), derives `eq:likelihood` on a
positive subevent of `G_0`, contradicting the counterexample condition `E_bad`. -/
theorem contradiction_q3_m1_n1_pos (ctx : InductionContext) (inp : InductionInputs ctx)
    (hq3 : ctx.q = 3)
    {u_F : ctx.I} (huo : u_F ≠ ctx.origin)
    (fk : ForkData ctx.P ctx.origin u_F ctx.q)
    (hm1 : fk.m = 1) (he1 : fk.e = 1)
    (hn1 : 1 ≤ n1Count ctx.P.r (ctx.P.downSubtree ctx.origin (fk.sel ⟨0, by omega⟩).1))
    (φ : ℕ → ℕ)
    (G_0 : ∀ j, (ctx.stdExpSeq.subseq φ).Ω j → Prop)
    (hG0_pos : PositiveEvent (ctx.stdExpSeq.subseq φ) G_0)
    (C_tot : ℝ) (hC_tot : 0 < C_tot)
    (ρ_lab : ∀ j, SubLabels ctx.P (ctx.n (φ j)) (ctx.P.downSubtree ctx.origin u_F) → ℝ)
    (hρ_prob : ∀ j, IsProb (ρ_lab j))
    (hw_sel_pos : 0 < ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin (fk.sel ⟨0, by omega⟩).1))
    (hw_add_pos : ∀ L ∈ fk.I_om ∪ fk.I_kd,
      0 < ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin L))
    (hG0_props : ∀ j ω, G_0 j ω →
      inp.rankSortEvent (φ j) ω ∧
      0 < ctx.stdExpLaw (φ j) ω ∧
      (ctx.H (φ j)).p < 1 ∧
      1 ≤ (ctx.H (φ j)).M ctx.lam ∧
      0 < slopeH (ctx.H (φ j)).p (inp.tau (φ j) ω.1) ∧
      0 < forkRStar ctx fk (slopeH (ctx.H (φ j)).p (inp.tau (φ j) ω.1)) ∧
      (∀ L ∈ fk.I_om ∪ fk.I_kd,
        ctx.P.betaSet ctx.q (slopeH (ctx.H (φ j)).p (inp.tau (φ j) ω.1)) ctx.lam
          (ctx.P.downSubtree ctx.origin L) ≤
        ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin L) /
          slopeH (ctx.H (φ j)).p (inp.tau (φ j) ω.1)))
    (htot_bound : ∀ j ω, G_0 j ω →
      prob (ctx.stdExpLaw (φ j)) (fun ω' => G_0 j ω' ∧
          ctx.subtreeRecordOf u_F (φ j) ω' = ctx.subtreeRecordOf u_F (φ j) ω) ≤
        C_tot * ((ctx.H (φ j)).M ctx.lam)⁻¹ *
          (ctx.H (φ j)).nuClass (ctx.P.hostSide ctx.flip (ctx.P.parent ctx.origin u_F))
            (ω.1 (ctx.P.parent ctx.origin u_F)) *
          ρ_lab j (restrictLabels (ctx.P.downSubtree ctx.origin u_F) ω.2) *
          (inp.tau (φ j) ω.1) ^
            forkRStar ctx fk (slopeH (ctx.H (φ j)).p (inp.tau (φ j) ω.1)))
    (hE_bad : ∀ j ω, G_0 j ω →
      ((j : ℝ) + 1) *
        (((ctx.H (φ j)).M ctx.lam)⁻¹ *
          (ctx.H (φ j)).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin u_F)) *
          (inp.tau (φ j) ω.1) ^ (-ctx.P.betaSet ctx.q
            (slopeH (ctx.H (φ j)).p (inp.tau (φ j) ω.1)) ctx.lam
            (ctx.P.downSubtree ctx.origin u_F))) <
        ctx.stdLikRatio (φ j) u_F ω) :
    False := by
  classical
  have ⟨hxu, _⟩ := fk.parent_eq_of_e he1
  have hr_x1 : ctx.P.r fk.x = 1 := by
    have h1 := ctx.P.r_pos fk.x; have h2 := fk.hfork_le
    unfold ForkData.e at he1; omega
  let i0 : Fin fk.m := ⟨0, by omega⟩
  set y : ctx.I := (fk.sel i0).1
  have hIsel_eq : fk.I_sel = {y} := by
    apply Finset.eq_of_subset_of_card_le
    · intro c hc
      let i := fk.sel.symm ⟨c, hc⟩
      have hi0 : i = i0 := Fin.ext (by have := i.2; dsimp only [i0]; omega)
      have hce : (fk.sel i).1 = c := congrArg Subtype.val (fk.sel.apply_symm_apply ⟨c, hc⟩)
      rw [← hce, hi0]; exact Finset.mem_singleton_self y
    · rw [Finset.card_singleton]
      have h1 := Fintype.card_congr fk.sel
      rw [Fintype.card_fin, Fintype.card_coe, hm1] at h1
      omega
  set I_add : Finset ctx.I := fk.I_om ∪ fk.I_kd
  have hdisj_sa : Disjoint fk.I_sel I_add :=
    Finset.disjoint_union_right.mpr ⟨fk.hdisj_so, fk.hdisj_sk⟩
  have hunion_sa : fk.I_sel ∪ I_add = ctx.P.children ctx.origin fk.x := by
    rw [← Finset.union_assoc, fk.hunion]
  set s : ℝ := ctx.lam - 3
  have hs : 0 ≤ s := by dsimp only [s]; linarith [ctx.three_le_lam]
  have hlam_eq : ctx.lam = 3 + s := by dsimp only [s]; ring
  have hα3 : rankAlpha ctx.lam = 3 / 5 := by
    unfold rankAlpha; change alpha ctx.q (epsOfLam ctx.lam) = 3 / 5
    rw [hq3]; exact alpha_three _
  -- Weight identity `w(F) = (-1 - s) + w(J) + ∑_{L ∈ I_add} w(L)`.
  have hwF_eq : ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin u_F) =
      (-1 - s) + ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin y) +
      ∑ L ∈ I_add, ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin L) := by
    rw [← hxu, ctx.P.wSet_downSubtree_eq ctx.origin fk.x ctx.lam, ← hunion_sa,
      Finset.sum_union hdisj_sa, hIsel_eq, Finset.sum_singleton]
    have hwv : ctx.P.wVert ctx.lam fk.x = -1 - s := by
      unfold ConnectedPiece.wVert; rw [hr_x1, hlam_eq]; push_cast; ring
    rw [hwv]; ring
  -- Step 1: Pointwise `τ^{forkRStar} ≤ p^{-w(F)} * τ^{-β(F)}` on `G_0 j ω`.
  have htau_res : ∀ j ω, G_0 j ω →
      (inp.tau (φ j) ω.1) ^ forkRStar ctx fk (slopeH (ctx.H (φ j)).p (inp.tau (φ j) ω.1)) ≤
        (ctx.H (φ j)).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin u_F)) *
        (inp.tau (φ j) ω.1) ^ (-ctx.P.betaSet ctx.q
          (slopeH (ctx.H (φ j)).p (inp.tau (φ j) ω.1)) ctx.lam
          (ctx.P.downSubtree ctx.origin u_F)) := by
    intro j ω hG0
    obtain ⟨hrank, _, hp1, _, hh_pos, hR_pos, hitem1⟩ := hG0_props j ω hG0
    set τ := inp.tau (φ j) ω.1
    set h := slopeH (ctx.H (φ j)).p τ
    have hp0 : 0 < (ctx.H (φ j)).p := (ctx.H (φ j)).p_pos
    have htau1 : 1 ≤ τ := (inp.tau_bounds (φ j) ω hrank).1
    have htau_gt1 : 1 < τ := (slopeH_pos_iff hp0 hp1 htau1).mp hh_pos
    have htau_pos : 0 < τ := lt_trans zero_lt_one htau_gt1
    have hbeta3 : ∀ U : Finset ctx.I,
        ctx.P.betaSet ctx.q h ctx.lam U = betaThree (s / h) (bCount 3 ctx.P.isA ctx.P.r U) := by
      intro U; unfold ConnectedPiece.betaSet ConnectedPiece.bSet betaVal
      simp only [hq3, hh_pos, and_self, ↓reduceIte]; rfl
    set wJ := ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin y)
    set δ := 1 - wJ
    set D := δ / h
    set rstar := betaThree (s / h) (bCount 3 ctx.P.isA ctx.P.r (ctx.P.downSubtree ctx.origin y)) - 1
    set u := rstar + D
    have hδ : 0 ≤ δ := by dsimp only [δ, wJ]; linarith [ctx.wSet_downSubtree_le_one y]
    have hR_eq : forkRStar ctx fk h = (∑ L ∈ I_add, branchPrice ctx L h) - u := by
      unfold forkRStar forkPStar
      have hnotle : ¬(h ≤ 0) := not_le.mpr hh_pos
      simp only [hnotle, hq3, ↓reduceIte]
      have hsum_sel : ∑ i : Fin fk.m, forkH ctx (fk.sel i).1 h = u + 1 := by
        rw [Finset.sum_eq_single i0 (fun i _ hi => (hi (Fin.ext (by have := i.2; dsimp only [i0]; omega))).elim)
          (fun h => (h (Finset.mem_univ _)).elim)]
        unfold forkH; dsimp only [u, rstar, D, δ, wJ, y]; rw [hbeta3]; ring
      rw [hsum_sel, hm1]; push_cast; ring
    have hres : threeK (s / h) ≤ ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin u_F) / h - forkRStar ctx fk h :=
      three_one_child_main hs hh_pos hw_sel_pos rfl hδ rfl hn1
        (three_dU_eq hlam_eq (fun v _ => ctx.P.r_pos v) (fun v _ => hq3 ▸ ctx.r_le_q v))
        (bCount_three_le_card (fun v _ => hq3 ▸ ctx.r_le_q v))
        rfl rfl hwF_eq hR_eq hR_pos hw_add_pos (fun _ _ => rfl)
        (fun L hL => by unfold branchPrice; refine le_min (by rw [hα3]; norm_num) ?_; linarith [hitem1 L hL])
        (fun L _ => by unfold branchPrice; rw [← hα3]; exact min_le_left _ _)
        (fun L _ => by
          unfold branchPrice
          rw [hbeta3]
          linarith [min_le_right (rankAlpha ctx.lam)
            (ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin L) / h -
              betaThree (s / h) (bCount 3 ctx.P.isA ctx.P.r (ctx.P.downSubtree ctx.origin L)))])
        (fun L _ => three_dU_eq hlam_eq (fun v _ => ctx.P.r_pos v) (fun v _ => hq3 ▸ ctx.r_le_q v))
        (fun L hL => determinant_ineq_finset (ctx.P.downSubtree_nonempty ctx.origin y) hδ (hw_add_pos L hL))
    have hexp_le : forkRStar ctx fk h ≤
        ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin u_F) / h -
        ctx.P.betaSet ctx.q h ctx.lam (ctx.P.downSubtree ctx.origin u_F) := by
      rw [hbeta3]; exact residual_implies_beta_bound hres
    calc
      τ ^ forkRStar ctx fk h
          ≤ τ ^ (ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin u_F) / h -
              ctx.P.betaSet ctx.q h ctx.lam (ctx.P.downSubtree ctx.origin u_F)) :=
            Real.rpow_le_rpow_of_exponent_le htau1 hexp_le
      _ = τ ^ (ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin u_F) / h) *
          τ ^ (-ctx.P.betaSet ctx.q h ctx.lam (ctx.P.downSubtree ctx.origin u_F)) := by
            rw [sub_eq_add_neg, Real.rpow_add htau_pos]
      _ = (ctx.H (φ j)).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin u_F)) *
          τ ^ (-ctx.P.betaSet ctx.q h ctx.lam (ctx.P.downSubtree ctx.origin u_F)) := by
            rw [rpow_div_slopeH hp0 hp1 htau_gt1]
  -- Step 2: Apply Items 2 & 3 (`prune_low_cond_mass_loss` + `expect_comparison_ratio_le_one`) at large `j`.
  rcases hG0_pos with ⟨ε, hε, hG0_mass⟩
  obtain ⟨j, hj⟩ := exists_nat_gt ((4 / ε) * C_tot * (4 / ε))
  have hε4_pos : 0 < ε / 4 := by linarith
  have h4ε_pos : 0 < 4 / ε := div_pos (by norm_num) hε
  let p := ctx.stdExpLaw (φ j)
  have hp_prob : IsProb p := ctx.stdExpSeq.isProb (φ j)
  let B1 : (ctx.stdExpSeq.subseq φ).Ω j → Prop := fun ω => G_0 j ω ∧
    condProb p (G_0 j) (ctx.subtreeRecordOf u_F (φ j)) (ctx.subtreeRecordOf u_F (φ j) ω) < ε / 4
  let B2 : (ctx.stdExpSeq.subseq φ).Ω j → Prop := fun ω =>
    4 / ε ≤ ρ_lab j (restrictLabels (ctx.P.downSubtree ctx.origin u_F) ω.2) /
      ctx.stdSigma (φ j) u_F (restrictLabels (ctx.P.downSubtree ctx.origin u_F) ω.2)
  have hB1 : prob p B1 ≤ ε / 4 := by
    have h1 := prune_low_cond_mass_loss hp_prob.1 (G_0 j) (ctx.subtreeRecordOf u_F (φ j)) (le_of_lt hε4_pos)
    rw [hp_prob.2, mul_one] at h1; exact h1
  have hB2 : prob p B2 ≤ ε / 4 := by
    have hnn : ∀ ω : (ctx.stdExpSeq.subseq φ).Ω j,
        0 ≤ ρ_lab j (restrictLabels (ctx.P.downSubtree ctx.origin u_F) ω.2) /
        ctx.stdSigma (φ j) u_F (restrictLabels (ctx.P.downSubtree ctx.origin u_F) ω.2) := fun ω =>
      div_nonneg ((hρ_prob j).1 _) ((hp_prob.marginal _).1 _)
    have hm := markov_subprob_div hp_prob.1 hnn h4ε_pos
    have hexp : expect p (fun ω : (ctx.stdExpSeq.subseq φ).Ω j =>
        ρ_lab j (restrictLabels (ctx.P.downSubtree ctx.origin u_F) ω.2) /
        ctx.stdSigma (φ j) u_F (restrictLabels (ctx.P.downSubtree ctx.origin u_F) ω.2)) ≤ 1 :=
      expect_comparison_ratio_le_one
        (fun ω : (ctx.stdExpSeq.subseq φ).Ω j => restrictLabels (ctx.P.downSubtree ctx.origin u_F) ω.2)
        (hρ_prob j).isSubProb
    have hdiv : 1 / (4 / ε) = ε / 4 := by field_simp [ne_of_gt hε]
    calc
      prob p B2 ≤ expect p _ / (4 / ε) := hm
      _ ≤ 1 / (4 / ε) := div_le_div_of_nonneg_right hexp (le_of_lt h4ε_pos)
      _ = ε / 4 := hdiv
  let Good : _ → Prop := fun ω => G_0 j ω ∧ ¬B1 ω ∧ ¬B2 ω
  have hGood_pos : 0 < prob p Good := by
    have hmass : ε ≤ prob p (G_0 j) := hG0_mass j
    have hsub : prob p (G_0 j) ≤ prob p Good + prob p (fun ω => B1 ω ∨ B2 ω) := by
      have h1 : prob p (G_0 j) ≤ prob p (fun ω => Good ω ∨ (B1 ω ∨ B2 ω)) :=
        prob_mono hp_prob.1 fun ω hG => by
          by_cases h1 : B1 ω
          · exact Or.inr (Or.inl h1)
          · by_cases h2 : B2 ω
            · exact Or.inr (Or.inr h2)
            · exact Or.inl ⟨hG, h1, h2⟩
      exact le_trans h1 (prob_or_le hp_prob.1 _ _)
    have hor := prob_or_le hp_prob.1 B1 B2
    linarith
  have hex_good : ∃ ω, Good ω := by
    by_contra hnone
    push Not at hnone
    have h0 : prob p Good = 0 := by
      unfold prob; exact Finset.sum_eq_zero fun ω _ => by simp [hnone ω]
    linarith
  rcases hex_good with ⟨ω, hG0, hnotB1, hnotB2⟩
  -- Step 3: Cancel `ν(c) * σ_F(wF)` to contradict `hE_bad j ω hG0`.
  have hcond_ge : ε / 4 ≤ condProb p (G_0 j) (ctx.subtreeRecordOf u_F (φ j))
      (ctx.subtreeRecordOf u_F (φ j) ω) := by
    by_contra hlt; push Not at hlt; exact hnotB1 ⟨hG0, hlt⟩
  have hrat_lt : ρ_lab j (restrictLabels (ctx.P.downSubtree ctx.origin u_F) ω.2) /
      ctx.stdSigma (φ j) u_F (restrictLabels (ctx.P.downSubtree ctx.origin u_F) ω.2) < 4 / ε :=
    lt_of_not_ge hnotB2
  have hlaw_pos : 0 < ctx.stdExpLaw (φ j) ω := (hG0_props j ω hG0).2.1
  have hvalid := stdLabelKernel_isValid (ctx.H (φ j)) (ctx.S (φ j)) ctx.P ctx.flip ctx.r_le_q
  have hc_nu_pos : 0 < (ctx.H (φ j)).nuClass (ctx.P.hostSide ctx.flip (ctx.P.parent ctx.origin u_F))
      (ω.1 (ctx.P.parent ctx.origin u_F)) :=
    (jointExpLaw_pos_vertex_props hvalid.1 hlaw_pos (ctx.P.parent ctx.origin u_F)).2.2
  have hσ_pos : 0 < ctx.stdSigma (φ j) u_F (restrictLabels (ctx.P.downSubtree ctx.origin u_F) ω.2) :=
    lt_of_lt_of_le hlaw_pos (marginal_ge_law hp_prob.1 _ ω)
  have hρ_le_σ : ρ_lab j (restrictLabels (ctx.P.downSubtree ctx.origin u_F) ω.2) ≤
      (4 / ε) * ctx.stdSigma (φ j) u_F (restrictLabels (ctx.P.downSubtree ctx.origin u_F) ω.2) :=
    le_of_lt ((div_lt_iff₀ hσ_pos).mp hrat_lt)
  -- Exact identity: `marginal p (subtreeRecordOf u_F) (W ω) = ν(c) * σ_F(wF) * stdLikRatio u_F ω`.
  have hmarg_eq : marginal p (ctx.subtreeRecordOf u_F (φ j)) (ctx.subtreeRecordOf u_F (φ j) ω) =
      (ctx.H (φ j)).nuClass (ctx.P.hostSide ctx.flip (ctx.P.parent ctx.origin u_F))
        (ω.1 (ctx.P.parent ctx.origin u_F)) *
      ctx.stdSigma (φ j) u_F (restrictLabels (ctx.P.downSubtree ctx.origin u_F) ω.2) *
      ctx.stdLikRatio (φ j) u_F ω := by
    have hrec_pair : marginal p (ctx.subtreeRecordOf u_F (φ j)) (ctx.subtreeRecordOf u_F (φ j) ω) =
        marginal p (fun ω' => (ω'.1 (ctx.P.parent ctx.origin u_F),
          restrictLabels (ctx.P.downSubtree ctx.origin u_F) ω'.2))
          (ω.1 (ctx.P.parent ctx.origin u_F), restrictLabels (ctx.P.downSubtree ctx.origin u_F) ω.2) := by
      rw [marginal_eq_prob, marginal_eq_prob]
      refine prob_congr (fun _ => rfl) fun ω' => ?_
      unfold InductionContext.subtreeRecordOf
      simp [huo]
    rw [hrec_pair]
    dsimp only [p, InductionContext.stdExpLaw]
    rw [marginal_jointExpLaw_anchor_subLabels (ctx.H (φ j)) ctx.P ctx.origin ctx.flip hvalid huo,
      subtreeK_eq_sigma_mul_likRatio ctx (φ j) huo hc_nu_pos]
    unfold InductionContext.stdLikRatio
    ring
  have hmarg_le := marginal_le_inv_mul_prob_of_condProb_ge hp_prob.1 (G_0 j)
    (ctx.subtreeRecordOf u_F (φ j)) hε4_pos hcond_ge
  have hinv_eq : (ε / 4)⁻¹ = 4 / ε := by field_simp [ne_of_gt hε]
  rw [hinv_eq, hmarg_eq] at hmarg_le
  have hM_nn : 0 ≤ ((ctx.H (φ j)).M ctx.lam)⁻¹ :=
    inv_nonneg.mpr (le_trans zero_le_one (hG0_props j ω hG0).2.2.2.1)
  have hpt_nn : 0 ≤ (ctx.H (φ j)).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin u_F)) *
      (inp.tau (φ j) ω.1) ^ (-ctx.P.betaSet ctx.q
        (slopeH (ctx.H (φ j)).p (inp.tau (φ j) ω.1)) ctx.lam
        (ctx.P.downSubtree ctx.origin u_F)) :=
    mul_nonneg (Real.rpow_nonneg (le_of_lt (ctx.H (φ j)).p_pos) _)
      (Real.rpow_nonneg (le_trans zero_le_one (inp.tau_bounds (φ j) ω (hG0_props j ω hG0).1).1) _)
  have hchain : (ctx.H (φ j)).nuClass (ctx.P.hostSide ctx.flip (ctx.P.parent ctx.origin u_F))
        (ω.1 (ctx.P.parent ctx.origin u_F)) *
      ctx.stdSigma (φ j) u_F (restrictLabels (ctx.P.downSubtree ctx.origin u_F) ω.2) *
      ctx.stdLikRatio (φ j) u_F ω ≤
      (ctx.H (φ j)).nuClass (ctx.P.hostSide ctx.flip (ctx.P.parent ctx.origin u_F))
        (ω.1 (ctx.P.parent ctx.origin u_F)) *
      ctx.stdSigma (φ j) u_F (restrictLabels (ctx.P.downSubtree ctx.origin u_F) ω.2) *
      (((4 / ε) * C_tot * (4 / ε)) *
        (((ctx.H (φ j)).M ctx.lam)⁻¹ *
          (ctx.H (φ j)).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin u_F)) *
          (inp.tau (φ j) ω.1) ^ (-ctx.P.betaSet ctx.q
            (slopeH (ctx.H (φ j)).p (inp.tau (φ j) ω.1)) ctx.lam
            (ctx.P.downSubtree ctx.origin u_F)))) := by
    have h1 := le_trans hmarg_le (mul_le_mul_of_nonneg_left (htot_bound j ω hG0) (le_of_lt h4ε_pos))
    have h2 : (4 / ε) * (C_tot * ((ctx.H (φ j)).M ctx.lam)⁻¹ *
          (ctx.H (φ j)).nuClass (ctx.P.hostSide ctx.flip (ctx.P.parent ctx.origin u_F))
            (ω.1 (ctx.P.parent ctx.origin u_F)) *
          ρ_lab j (restrictLabels (ctx.P.downSubtree ctx.origin u_F) ω.2) *
          (inp.tau (φ j) ω.1) ^ forkRStar ctx fk (slopeH (ctx.H (φ j)).p (inp.tau (φ j) ω.1))) ≤
        (4 / ε) * (C_tot * ((ctx.H (φ j)).M ctx.lam)⁻¹ *
          (ctx.H (φ j)).nuClass (ctx.P.hostSide ctx.flip (ctx.P.parent ctx.origin u_F))
            (ω.1 (ctx.P.parent ctx.origin u_F)) *
          ((4 / ε) * ctx.stdSigma (φ j) u_F (restrictLabels (ctx.P.downSubtree ctx.origin u_F) ω.2)) *
          ((ctx.H (φ j)).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin u_F)) *
           (inp.tau (φ j) ω.1) ^ (-ctx.P.betaSet ctx.q
             (slopeH (ctx.H (φ j)).p (inp.tau (φ j) ω.1)) ctx.lam
             (ctx.P.downSubtree ctx.origin u_F)))) := by
      have hf_nn : 0 ≤ (4 / ε) * (C_tot * ((ctx.H (φ j)).M ctx.lam)⁻¹ *
          (ctx.H (φ j)).nuClass (ctx.P.hostSide ctx.flip (ctx.P.parent ctx.origin u_F))
            (ω.1 (ctx.P.parent ctx.origin u_F))) :=
        mul_nonneg (le_of_lt h4ε_pos) (mul_nonneg (mul_nonneg (le_of_lt hC_tot) hM_nn) (le_of_lt hc_nu_pos))
      have hmul := mul_le_mul hρ_le_σ (htau_res j ω hG0)
        (Real.rpow_nonneg (le_trans zero_le_one (inp.tau_bounds (φ j) ω (hG0_props j ω hG0).1).1) _)
        (mul_nonneg (le_of_lt h4ε_pos) (le_of_lt hσ_pos))
      have h3 := mul_le_mul_of_nonneg_left hmul hf_nn
      linarith
    refine le_trans (le_trans h1 h2) (le_of_eq ?_)
    ring
  have hlik_le := le_of_mul_le_mul_left hchain (mul_pos hc_nu_pos hσ_pos)
  have hbad := hE_bad j ω hG0
  have hMpt_pos : 0 < ((ctx.H (φ j)).M ctx.lam)⁻¹ *
      (ctx.H (φ j)).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin u_F)) *
      (inp.tau (φ j) ω.1) ^ (-ctx.P.betaSet ctx.q
        (slopeH (ctx.H (φ j)).p (inp.tau (φ j) ω.1)) ctx.lam
        (ctx.P.downSubtree ctx.origin u_F)) :=
    mul_pos (mul_pos (inv_pos.mpr (lt_of_lt_of_le zero_lt_one (hG0_props j ω hG0).2.2.2.1))
      (Real.rpow_pos_of_pos (ctx.H (φ j)).p_pos _))
      (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (inp.tau_bounds (φ j) ω (hG0_props j ω hG0).1).1) _)
  have hlt_bad : ((4 / ε) * C_tot * (4 / ε)) *
      (((ctx.H (φ j)).M ctx.lam)⁻¹ *
        (ctx.H (φ j)).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin u_F)) *
        (inp.tau (φ j) ω.1) ^ (-ctx.P.betaSet ctx.q
          (slopeH (ctx.H (φ j)).p (inp.tau (φ j) ω.1)) ctx.lam
          (ctx.P.downSubtree ctx.origin u_F))) <
      ((j : ℝ) + 1) *
      (((ctx.H (φ j)).M ctx.lam)⁻¹ *
        (ctx.H (φ j)).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin u_F)) *
        (inp.tau (φ j) ω.1) ^ (-ctx.P.betaSet ctx.q
          (slopeH (ctx.H (φ j)).p (inp.tau (φ j) ω.1)) ctx.lam
          (ctx.P.downSubtree ctx.origin u_F))) :=
    mul_lt_mul_of_pos_right (by linarith) hMpt_pos
  linarith

end Sec7_8_NumericalClosures

/-! ## Section 8D: Shared Fork Orchestration Helpers & Section 8.3 Label-Change Closure -/

section Sec8_3_And_ForkOrchestration

private lemma prob_exists_finset_le_sum {α ι : Type*} [Fintype α] [DecidableEq ι]
    {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) (s : Finset ι) (B : ι → α → Prop) :
    prob p (fun a => ∃ i ∈ s, B i a) ≤ ∑ i ∈ s, prob p (B i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, false_and, exists_false, Finset.sum_empty]
    unfold prob; simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have hsub : prob p (fun a => ∃ j ∈ insert i s, B j a) ≤
        prob p (fun a => B i a ∨ ∃ j ∈ s, B j a) :=
      prob_mono hp fun a ⟨j, hj, hBj⟩ => by
        rcases Finset.mem_insert.mp hj with rfl | hjs
        · exact Or.inl hBj
        · exact Or.inr ⟨j, hjs, hBj⟩
    exact le_trans hsub (le_trans (prob_or_le hp _ _) (add_le_add le_rfl ih))

private lemma ArbitrarilySmallLoss.congr_fg {S : ProbSeq} {E : ∀ j, S.Ω j → Prop}
    {f₁ f₂ g₁ g₂ : ∀ j, S.Ω j → ℝ}
    (h : ArbitrarilySmallLoss S E f₁ g₁)
    (hf : ∀ j a, f₁ j a = f₂ j a) (hg : ∀ j a, g₁ j a = g₂ j a) :
    ArbitrarilySmallLoss S E f₂ g₂ := by
  have hfe : f₁ = f₂ := funext fun j => funext fun a => hf j a
  have hge : g₁ = g₂ := funext fun j => funext fun a => hg j a
  rwa [← hfe, ← hge]

private lemma exists_mem_of_positiveEvent {S : ProbSeq} {E : ∀ j, S.Ω j → Prop}
    (hE : PositiveEvent S E) (j : ℕ) : ∃ ω : S.Ω j, E j ω := by
  rcases hE with ⟨ε, hε, hb⟩
  by_contra hnone
  push Not at hnone
  have h0 : prob (S.law j) (E j) = 0 := by
    unfold prob; exact Finset.sum_eq_zero fun ω _ => by simp [hnone ω]
  linarith [hb j]

private lemma not_isDiffuse_of_predicted_on_positiveEvent {S : ProbSeq} {β γ : ℕ → Type*}
    [∀ j, Fintype (β j)] [∀ j, Fintype (γ j)]
    {E : ∀ j, S.Ω j → Prop} (hE : PositiveEvent S E)
    {X : ∀ j, S.Ω j → γ j} {W : ∀ j, S.Ω j → β j}
    (g : ∀ j, β j → γ j)
    (hpred : ∀ j ω, E j ω → X j ω = g j (W j ω))
    (hdiff : IsDiffuse S E X W) : False := by
  rcases hE with ⟨ε, hε, hb⟩
  obtain ⟨j, hj⟩ := (Metric.tendsto_atTop.mp hdiff) (ε / 2) (by linarith)
  have hdist := hj j le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (bestPredSuccess_nonneg (S.isProb j).1 _ _ _)] at hdist
  have hle : ε ≤ bestPredSuccess (S.law j) (E j) (X j) (W j) :=
    le_trans (hb j) (le_trans (le_of_eq (prob_congr (fun _ => rfl) fun ω =>
      ⟨fun h => ⟨h, hpred j ω h⟩, fun h => h.1⟩))
      (prob_predict_le_bestPredSuccess (S.isProb j).1 _ _ _ (g j)))
  linarith

private lemma stdLikRatio_congr (ctx : InductionContext) (j : ℕ) (u : ctx.I)
    {ω₁ ω₂ : (ctx.I → Fin (ctx.n j)) × AllLabels ctx.P (ctx.n j)}
    (hw : ω₁.1 = ω₂.1)
    (hl : ∀ z ∈ ctx.P.downSubtree ctx.origin u, ω₁.2 z = ω₂.2 z) :
    ctx.stdLikRatio j u ω₁ = ctx.stdLikRatio j u ω₂ := by
  unfold InductionContext.stdLikRatio
  have h1 : ω₁.1 (ctx.P.parent ctx.origin u) = ω₂.1 (ctx.P.parent ctx.origin u) := congrFun hw _
  have h2 : restrictLabels (ctx.P.downSubtree ctx.origin u) ω₁.2 =
      restrictLabels (ctx.P.downSubtree ctx.origin u) ω₂.2 := by
    funext ⟨z, hz⟩; exact hl z hz
  rw [h1, h2]

private lemma slopeH_nonneg_and_le_one {p τ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (h1 : 1 ≤ τ) (h2 : τ ≤ p⁻¹) :
    0 ≤ slopeH p τ ∧ slopeH p τ ≤ 1 := by
  have hpos : 0 < Real.log (1 / p) := Real.log_pos ((one_lt_div hp0).mpr hp1)
  have hτ0 : 0 < τ := lt_of_lt_of_le zero_lt_one h1
  unfold slopeH
  refine ⟨div_nonneg (Real.log_nonneg h1) (le_of_lt hpos), (div_le_one hpos).mpr ?_⟩
  rw [one_div]
  exact Real.log_le_log hτ0 h2

private lemma downSubtree_child_mem_erase {I : Type} [Fintype I] [DecidableEq I]
    (P : ConnectedPiece I) {origin u_F x c : I}
    (hxF : x ∈ P.downSubtree origin u_F) (hc : c ∈ P.children origin x) :
    c ∈ (P.downSubtree origin u_F).erase u_F := by
  have hcF : c ∈ P.downSubtree origin u_F :=
    downSubtree_subset_of_mem P hxF ((P.downSubtree_child_ssubset hc).subset (P.self_mem_downSubtree origin c))
  refine Finset.mem_erase.mpr ⟨?_, hcF⟩
  intro hcu
  subst hcu
  have hdx := (P.mem_downSubtree_iff origin c x).mp hxF
  have hdc := ((P.mem_children_iff origin x c).mp hc).2
  unfold ConnectedPiece.IsDescendant at hdx
  omega

private lemma downSubtree_desc_mem_erase {I : Type} [Fintype I] [DecidableEq I]
    (P : ConnectedPiece I) {origin u_F x z : I}
    (hxF : x ∈ P.downSubtree origin u_F) (hzx : z ∈ (P.downSubtree origin x).erase x) :
    z ∈ (P.downSubtree origin u_F).erase u_F := by
  rcases Finset.mem_erase.mp hzx with ⟨hzne, hzxF⟩
  obtain ⟨c, hc, hzc⟩ := P.exists_child_of_mem_downSubtree_ne hzxF hzne
  have hcF : c ∈ P.downSubtree origin u_F := (Finset.mem_erase.mp (downSubtree_child_mem_erase P hxF hc)).2
  have hzF : z ∈ P.downSubtree origin u_F := downSubtree_subset_of_mem P hcF hzc
  refine Finset.mem_erase.mpr ⟨?_, hzF⟩
  intro hzu
  subst hzu
  have hdx := (P.mem_downSubtree_iff origin z x).mp hxF
  have hdz := (P.mem_downSubtree_iff origin x z).mp hzxF
  unfold ConnectedPiece.IsDescendant at hdx hdz
  exact hzne ((P.dist_eq_zero_iff x z).mp (by omega)).symm

/-- Shared registration helper (used in both §6.3 and §8.3): given a maximal jointly predicted
set `S_pred ⊆ F = P.downSubtree origin u_F` with `u_F ∉ S_pred` on a positive distinct event `E`,
the diffuse component `V = P.connComp (F \ S_pred) u_F` contains a fork `x ∈ V` with at least two
neighbours outside `V`. -/
theorem exists_fork_of_maximal_predicted_set (ctx : InductionContext) (inp : InductionInputs ctx)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (K : ∀ j, LabelKernels ctx.P (ctx.n (φ j)))
    (hK_valid : ∀ j, IsValidKernels (ctx.H (φ j)) ctx.P ctx.flip (K j))
    (Ω : ProbSeq.{0})
    (π : ∀ j, Ω.Ω j → (ctx.I → Fin (ctx.n (φ j))) × AllLabels ctx.P (ctx.n (φ j)))
    (hπ_marg : ∀ j, marginal (Ω.law j) (π j) =
      jointExpLaw (ctx.H (φ j)) ctx.P ctx.origin ctx.flip (K j))
    (u_F : ctx.I) (S_pred : Finset ctx.I)
    (hSF : S_pred ⊆ ctx.P.downSubtree ctx.origin u_F)
    (huF_notS : u_F ∉ S_pred)
    (g_S : ∀ j, S_pred → ctx.SubtreeRecord u_F (φ j) → Fin (ctx.n (φ j)))
    (E : ∀ j, Ω.Ω j → Prop)
    (hE_pos : PositiveEvent Ω E)
    (hE_dist : ∀ j ω, E j ω → AllDistinct (π j ω).1 (π j ω).2)
    (hE_pred : ∀ j ω, E j ω → ∀ z : S_pred,
      (π j ω).1 z.1 = g_S j z (ctx.subtreeRecordOf u_F (φ j) (π j ω)))
    (hE_diff : ∀ z ∈ ctx.P.downSubtree ctx.origin u_F \ S_pred,
      IsDiffuse Ω E (fun j ω => (π j ω).1 z)
        (fun j ω => ctx.subtreeRecordOf u_F (φ j) (π j ω))) :
    ∃ x ∈ ctx.P.connComp (ctx.P.downSubtree ctx.origin u_F \ S_pred) u_F,
      2 ≤ (ctx.P.nbrs x \ ctx.P.connComp (ctx.P.downSubtree ctx.origin u_F \ S_pred) u_F).card := by
  classical
  set U := ctx.P.downSubtree ctx.origin u_F \ S_pred
  set V := ctx.P.connComp U u_F
  have huU : u_F ∈ U := Finset.mem_sdiff.mpr ⟨ctx.P.self_mem_downSubtree ctx.origin u_F, huF_notS⟩
  have hV_conn : ctx.P.IsConnectedSub V := ctx.P.connComp_isConnectedSub huU
  have hV_sub_F : V ⊆ ctx.P.downSubtree ctx.origin u_F := fun v hv =>
    (Finset.mem_sdiff.mp (ctx.P.connComp_subset huU hv)).1
  have hB_memS : ∀ {w : ctx.I}, w ∈ extBoundary ctx.P V → w ∈ ctx.P.downSubtree ctx.origin u_F →
      w ∈ S_pred := by
    intro w hwB hwF
    rcases (Finset.mem_filter.mp hwB).2 with ⟨hw_notV, u, huV, hadj⟩
    by_contra hnotS
    exact hw_notV (ctx.P.adj_mem_connComp_of_mem_U huU huV hadj (Finset.mem_sdiff.mpr ⟨hwF, hnotS⟩))
  have hB_outside : ∀ {w : ctx.I}, w ∈ extBoundary ctx.P V → w ∉ ctx.P.downSubtree ctx.origin u_F →
      u_F ≠ ctx.origin ∧ w = ctx.P.parent ctx.origin u_F := by
    intro w hwB hw_notF
    rcases (Finset.mem_filter.mp hwB).2 with ⟨_, u, huV, hadj⟩
    have huF : u ∈ ctx.P.downSubtree ctx.origin u_F := hV_sub_F huV
    by_cases huo : u = ctx.origin
    · subst huo
      have huFo : u_F = ctx.origin := by
        have hd := (ctx.P.mem_downSubtree_iff ctx.origin u_F ctx.origin).mp huF
        unfold ConnectedPiece.IsDescendant at hd
        rw [SimpleGraph.dist_self] at hd
        exact ((ctx.P.dist_eq_zero_iff ctx.origin u_F).mp (by omega)).symm
      exfalso
      apply hw_notF
      rw [huFo, ctx.P.mem_downSubtree_iff]
      unfold ConnectedPiece.IsDescendant
      rw [SimpleGraph.dist_self, zero_add]
    · have hw_nb : w ∈ ctx.P.nbrs u := (ctx.P.mem_nbrs_iff u w).mpr hadj
      rw [ctx.P.nbrs_eq_insert_parent_children huo] at hw_nb
      rcases Finset.mem_insert.mp hw_nb with rfl | hw_ch
      · by_cases hu_eq : u = u_F
        · subst hu_eq; exact ⟨huo, rfl⟩
        · exact (hw_notF (ctx.P.parent_mem_downSubtree_of_mem_erase ctx.origin u_F
            (Finset.mem_erase.mpr ⟨hu_eq, huF⟩))).elim
      · exact (hw_notF (downSubtree_subset_of_mem ctx.P huF
          ((ctx.P.downSubtree_child_ssubset hw_ch).subset (ctx.P.self_mem_downSubtree ctx.origin w)))).elim
  refine inp.registration_diffuse φ hφ K hK_valid Ω π hπ_marg V hV_conn E hE_pos hE_dist ?_
  intro z hzV
  have hdz : IsDiffuse Ω E (fun j ω => (π j ω).1 z)
      (fun j ω => ctx.subtreeRecordOf u_F (φ j) (π j ω)) :=
    hE_diff z (ctx.P.connComp_subset huU hzV)
  refine hdz.of_factor fun j => ?_
  refine ⟨fun rec =>
      (fun ⟨v, hvV⟩ => rec.2 ⟨v, hV_sub_F hvV⟩,
       fun ⟨w, hwB⟩ =>
         if hwF : w ∈ ctx.P.downSubtree ctx.origin u_F then
           g_S j ⟨w, hB_memS hwB hwF⟩ rec
         else
           rec.1.getD ⟨0, (ctx.H (φ j)).n_pos⟩),
    fun ω hEω => ?_⟩
  refine Prod.ext (funext fun ⟨v, hvV⟩ => rfl) (funext fun ⟨w, hwB⟩ => ?_)
  dsimp only [extBoundaryVals]
  by_cases hwF : w ∈ ctx.P.downSubtree ctx.origin u_F
  · simp only [hwF, ↓reduceDIte]
    exact hE_pred j ω hEω ⟨w, hB_memS hwB hwF⟩
  · simp only [hwF, ↓reduceDIte]
    obtain ⟨huo, rfl⟩ := hB_outside hwB hwF
    unfold InductionContext.subtreeRecordOf
    simp [huo]

/-- Shared branch-fixing and reinsertion pipeline (used in both §8.3 and §9): given a fork `x ∈ V`
with `x ∈ A`, fork inequalities, and agreement of `K` and `π_ref` with standard labels on
`downSubtree origin x` and `parent origin x`, imposes Item 1 on remaining children, eliminates
`h = 0`, fixes the omitted branch set `I_om`, builds `ForkData`, and runs Shared Core C
(`fork_reinsert_and_recover`). -/
theorem fork_fix_branches_and_reinsert (ctx : InductionContext) (inp : InductionInputs ctx)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (K : ∀ j, LabelKernels ctx.P (ctx.n (φ j)))
    (hK_valid : ∀ j, IsValidKernels (ctx.H (φ j)) ctx.P ctx.flip (K j))
    (Ω : ProbSeq.{0})
    (π π_ref : ∀ j, Ω.Ω j → (ctx.I → Fin (ctx.n (φ j))) × AllLabels ctx.P (ctx.n (φ j)))
    (hπ_marg : ∀ j, marginal (Ω.law j) (π j) =
      jointExpLaw (ctx.H (φ j)) ctx.P ctx.origin ctx.flip (K j))
    (hπ_ref_marg : ∀ j, marginal (Ω.law j) (π_ref j) = ctx.stdExpLaw (φ j))
    (u_F : ctx.I) (S_pred : Finset ctx.I)
    (huF_notS : u_F ∉ S_pred)
    (x : ctx.I)
    (hxV : x ∈ ctx.P.connComp (ctx.P.downSubtree ctx.origin u_F \ S_pred) u_F)
    (hxA : ctx.P.isA x = true)
    (hm_pos : 1 ≤ (ctx.P.children ctx.origin x \
      ctx.P.connComp (ctx.P.downSubtree ctx.origin u_F \ S_pred) u_F).card)
    (hfork_le : ctx.P.r x + (if x = u_F ∧ u_F ≠ ctx.origin then 1 else 0) +
      (ctx.P.children ctx.origin x \
        ctx.P.connComp (ctx.P.downSubtree ctx.origin u_F \ S_pred) u_F).card ≤ ctx.q)
    (hfork_ge : 2 ≤ (ctx.P.children ctx.origin x \
      ctx.P.connComp (ctx.P.downSubtree ctx.origin u_F \ S_pred) u_F).card +
      (if x = u_F ∧ u_F ≠ ctx.origin then 1 else 0))
    (hK_down : ∀ j z, z ∈ ctx.P.downSubtree ctx.origin x →
      K j z = stdLabelKernel (ctx.H (φ j)) (ctx.S (φ j)) ctx.P z)
    (hK_par : (if x = u_F then 0 else 1) = 1 → ∀ j,
      K j (ctx.P.parent ctx.origin x) =
        stdLabelKernel (ctx.H (φ j)) (ctx.S (φ j)) ctx.P (ctx.P.parent ctx.origin x))
    (hπ_ref_walk : ∀ j ω, (π_ref j ω).1 = (π j ω).1)
    (hπ_ref_down : ∀ j ω z, z ∈ ctx.P.downSubtree ctx.origin x → (π_ref j ω).2 z = (π j ω).2 z)
    (hπ_ref_par : (if x = u_F then 0 else 1) = 1 → ∀ j ω,
      (π_ref j ω).2 (ctx.P.parent ctx.origin x) = (π j ω).2 (ctx.P.parent ctx.origin x))
    (g_S : ∀ j, S_pred → ctx.SubtreeRecord u_F (φ j) → Fin (ctx.n (φ j)))
    (E : ∀ j, Ω.Ω j → Prop)
    (hE_pos : PositiveEvent Ω E)
    (hE_rank : ∀ j ω, E j ω → inp.rankSortEvent (φ j) (π_ref j ω))
    (hE_dist : ∀ j ω, E j ω → AllDistinct (π j ω).1 (π j ω).2)
    (hE_pred : ∀ j ω, E j ω → ∀ z : S_pred,
      (π j ω).1 z.1 = g_S j z (ctx.subtreeRecordOf u_F (φ j) (π j ω)))
    (hE_diff : ∀ z ∈ ctx.P.downSubtree ctx.origin u_F \ S_pred,
      IsDiffuse Ω E (fun j ω => (π j ω).1 z)
        (fun j ω => ctx.subtreeRecordOf u_F (φ j) (π j ω)))
    (hIH : ∀ z ∈ (ctx.P.downSubtree ctx.origin u_F).erase u_F, LikBoundHolds ctx inp z) :
    ∃ (ψ : ℕ → ℕ) (fk : ForkData ctx.P ctx.origin u_F ctx.q)
      (G_0 : ∀ j, (Ω.subseq ψ).Ω j → Prop) (C_tot : ℝ),
      StrictMono ψ ∧
      fk.x = x ∧
      fk.I_sel = ctx.P.children ctx.origin x \
        ctx.P.connComp (ctx.P.downSubtree ctx.origin u_F \ S_pred) u_F ∧
      (ctx.q ≠ 3 → fk.k_om = 0) ∧
      0 < C_tot ∧
      PositiveEvent (Ω.subseq ψ) G_0 ∧
      (∀ c ∈ ctx.P.children ctx.origin x,
        0 < ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin c)) ∧
      (∀ j ω, G_0 j ω →
        E (ψ j) ω ∧
        0 < Ω.law (ψ j) ω ∧
        (ctx.H (φ (ψ j))).p < 1 ∧
        1 ≤ (ctx.H (φ (ψ j))).M ctx.lam ∧
        0 < slopeH (ctx.H (φ (ψ j))).p (inp.tau (φ (ψ j)) (π (ψ j) ω).1) ∧
        slopeH (ctx.H (φ (ψ j))).p (inp.tau (φ (ψ j)) (π (ψ j) ω).1) ≤ 1 ∧
        0 < forkRStar ctx fk
          (slopeH (ctx.H (φ (ψ j))).p (inp.tau (φ (ψ j)) (π (ψ j) ω).1)) ∧
        ∀ L ∈ fk.I_om ∪ fk.I_kd,
          ctx.P.betaSet ctx.q (slopeH (ctx.H (φ (ψ j))).p (inp.tau (φ (ψ j)) (π (ψ j) ω).1)) ctx.lam
            (ctx.P.downSubtree ctx.origin L) ≤
          ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin L) /
            slopeH (ctx.H (φ (ψ j))).p (inp.tau (φ (ψ j)) (π (ψ j) ω).1)) ∧
      (ctx.q = 3 → fk.m = 1 → fk.e = 1 →
        ∃ ρ_lab : ∀ j,
          SubLabels ctx.P (ctx.n (φ (ψ j))) (ctx.P.downSubtree ctx.origin u_F) → ℝ,
          (∀ j, IsProb (ρ_lab j)) ∧
          ∀ j ω, G_0 j ω →
            prob (Ω.law (ψ j)) (fun ω' => G_0 j ω' ∧
                ctx.subtreeRecordOf u_F (φ (ψ j)) (π (ψ j) ω') =
                ctx.subtreeRecordOf u_F (φ (ψ j)) (π (ψ j) ω)) ≤
              C_tot * ((ctx.H (φ (ψ j))).M ctx.lam)⁻¹ *
                (ctx.H (φ (ψ j))).nuClass
                  (ctx.P.hostSide ctx.flip (ctx.P.parent ctx.origin u_F))
                  ((π (ψ j) ω).1 (ctx.P.parent ctx.origin u_F)) *
                ρ_lab j (restrictLabels (ctx.P.downSubtree ctx.origin u_F) (π (ψ j) ω).2) *
                (inp.tau (φ (ψ j)) (π (ψ j) ω).1) ^
                  forkRStar ctx fk
                    (slopeH (ctx.H (φ (ψ j))).p (inp.tau (φ (ψ j)) (π (ψ j) ω).1))) := by
  classical
  set U := ctx.P.downSubtree ctx.origin u_F \ S_pred
  set V := ctx.P.connComp U u_F
  have huU : u_F ∈ U := Finset.mem_sdiff.mpr ⟨ctx.P.self_mem_downSubtree ctx.origin u_F, huF_notS⟩
  have hxF : x ∈ ctx.P.downSubtree ctx.origin u_F :=
    (Finset.mem_sdiff.mp (ctx.P.connComp_subset huU hxV)).1
  set I_sel : Finset ctx.I := ctx.P.children ctx.origin x \ V
  set I_rem : Finset ctx.I := ctx.P.children ctx.origin x \ I_sel
  have hsel_sub_S : ∀ c ∈ I_sel, c ∈ S_pred :=
    (fork_ext_nbrs_decomp ctx.P ctx.origin u_F huU hxV).1
  have hrem_sub_V : ∀ c ∈ I_rem, c ∈ V := by
    intro c hc
    rcases Finset.mem_sdiff.mp hc with ⟨hc_ch, hc_nots⟩
    by_contra hnotV
    exact hc_nots (Finset.mem_sdiff.mpr ⟨hc_ch, hnotV⟩)
  have hch_IH : ∀ c ∈ ctx.P.children ctx.origin x, LikBoundHolds ctx inp c :=
    fun c hc => hIH c (downSubtree_child_mem_erase ctx.P hxF hc)
  have hw_ch_pos : ∀ c ∈ ctx.P.children ctx.origin x,
      0 < ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin c) :=
    fun c hc => (item1_of_likelihood_bound ctx inp (hch_IH c hc)).1
  -- Step 1: Impose Item 1 (`h > 0 → β(L) ≤ w(L)/h`) on all `L ∈ I_rem`, and shift to `p < 1`.
  let BadRem : ∀ j, Ω.Ω j → Prop := fun j ω =>
    ∃ L ∈ I_rem,
      inp.rankSortEvent (φ j) (π_ref j ω) ∧
      0 < slopeH (ctx.H (φ j)).p (inp.tau (φ j) (π_ref j ω).1) ∧
      ¬(ctx.P.betaSet ctx.q (slopeH (ctx.H (φ j)).p (inp.tau (φ j) (π_ref j ω).1)) ctx.lam
          (ctx.P.downSubtree ctx.origin L) ≤
        ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin L) /
          slopeH (ctx.H (φ j)).p (inp.tau (φ j) (π_ref j ω).1))
  have hBadRem_tend : Tendsto (fun j => prob (Ω.law j) (BadRem j)) atTop (nhds 0) := by
    have hsum_tend : Tendsto (fun j => ∑ L ∈ I_rem, prob (Ω.law j) (fun ω =>
        inp.rankSortEvent (φ j) (π_ref j ω) ∧
        0 < slopeH (ctx.H (φ j)).p (inp.tau (φ j) (π_ref j ω).1) ∧
        ¬(ctx.P.betaSet ctx.q (slopeH (ctx.H (φ j)).p (inp.tau (φ j) (π_ref j ω).1)) ctx.lam
            (ctx.P.downSubtree ctx.origin L) ≤
          ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin L) /
            slopeH (ctx.H (φ j)).p (inp.tau (φ j) (π_ref j ω).1)))) atTop (nhds 0) := by
      have hterm : ∀ L ∈ I_rem, Tendsto (fun j => prob (Ω.law j) (fun ω =>
          inp.rankSortEvent (φ j) (π_ref j ω) ∧
          0 < slopeH (ctx.H (φ j)).p (inp.tau (φ j) (π_ref j ω).1) ∧
          ¬(ctx.P.betaSet ctx.q (slopeH (ctx.H (φ j)).p (inp.tau (φ j) (π_ref j ω).1)) ctx.lam
              (ctx.P.downSubtree ctx.origin L) ≤
            ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin L) /
              slopeH (ctx.H (φ j)).p (inp.tau (φ j) (π_ref j ω).1)))) atTop (nhds 0) := by
        intro L hL
        have hL_ch : L ∈ ctx.P.children ctx.origin x := (Finset.mem_sdiff.mp hL).1
        have ht := ((item1_of_likelihood_bound ctx inp (hch_IH L hL_ch)).2).comp hφ.tendsto_atTop
        have heq : (fun j => prob (Ω.law j) (fun ω =>
            inp.rankSortEvent (φ j) (π_ref j ω) ∧
            0 < slopeH (ctx.H (φ j)).p (inp.tau (φ j) (π_ref j ω).1) ∧
            ¬(ctx.P.betaSet ctx.q (slopeH (ctx.H (φ j)).p (inp.tau (φ j) (π_ref j ω).1)) ctx.lam
                (ctx.P.downSubtree ctx.origin L) ≤
              ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin L) /
                slopeH (ctx.H (φ j)).p (inp.tau (φ j) (π_ref j ω).1)))) =
            (fun j => prob (ctx.stdExpLaw (φ j)) (fun ω =>
              inp.rankSortEvent (φ j) ω ∧
              0 < slopeH (ctx.H (φ j)).p (inp.tau (φ j) ω.1) ∧
              ¬(ctx.P.betaSet ctx.q (slopeH (ctx.H (φ j)).p (inp.tau (φ j) ω.1)) ctx.lam
                  (ctx.P.downSubtree ctx.origin L) ≤
                ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin L) /
                  slopeH (ctx.H (φ j)).p (inp.tau (φ j) ω.1)))) := by
          funext j
          rw [← hπ_ref_marg j]
          exact prob_comp_eq_prob_marginal (Ω.law j) (π_ref j)
            (fun ω : (ctx.I → Fin (ctx.n (φ j))) × AllLabels ctx.P (ctx.n (φ j)) =>
              inp.rankSortEvent (φ j) ω ∧
              0 < slopeH (ctx.H (φ j)).p (inp.tau (φ j) ω.1) ∧
              ¬(ctx.P.betaSet ctx.q (slopeH (ctx.H (φ j)).p (inp.tau (φ j) ω.1)) ctx.lam
                  (ctx.P.downSubtree ctx.origin L) ≤
                ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin L) /
                  slopeH (ctx.H (φ j)).p (inp.tau (φ j) ω.1)))
        rw [heq]; exact ht
      simpa using tendsto_finsetSum I_rem hterm
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_tend
      (fun j => prob_nonneg (Ω.isProb j).1 _)
      (fun j => prob_exists_finset_le_sum (Ω.isProb j).1 I_rem _)
  obtain ⟨j₁, hE₁_pos⟩ := hE_pos.inter_compl_tendsto_zero hBadRem_tend
  obtain ⟨j_pM, hj_pM⟩ := eventually_p_lt_one_and_M_ge_one ctx
  let j_sh : ℕ := max j₁ j_pM
  let E₁ : ∀ j, (Ω.subseq (fun j => j + j_sh)).Ω j → Prop :=
    fun j ω => E (j + j_sh) ω ∧ ¬BadRem (j + j_sh) ω
  have hE₁_sh_pos : PositiveEvent (Ω.subseq (fun j => j + j_sh)) E₁ := by
    rcases hE₁_pos with ⟨ε, hε, hb⟩
    refine ⟨ε, hε, fun j => ?_⟩
    have hj := hb (j + (j_sh - j₁))
    have hidx : j + (j_sh - j₁) + j₁ = j + j_sh := by dsimp only [j_sh]; omega
    let Q : ∀ k, Ω.Ω k → Prop := fun k ω => E k ω ∧ ¬BadRem k ω
    have hshift : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂),
        prob (Ω.law k₁) (Q k₁) = prob (Ω.law k₂) (Q k₂) := by
      rintro k₁ _ rfl; rfl
    dsimp only [ProbSeq.subseq] at hj ⊢
    exact le_trans hj (le_of_eq (hshift _ _ hidx))
  have hp1_sh : ∀ j, (ctx.H (φ (j + j_sh))).p < 1 := fun j =>
    (hj_pM (φ (j + j_sh)) (le_trans (le_max_right j₁ j_pM) (le_trans (Nat.le_add_left j_sh j) (hφ.id_le _)))).1
  -- Helper: transport `LikBoundHolds` from `stdExpLaw` via `π_ref` to `π` on any `z ∈ (downSubtree origin x).erase x`.
  have hIH_transport : ∀ (χ : ℕ → ℕ) (hχ : StrictMono χ) (E' : ∀ j, (Ω.subseq χ).Ω j → Prop),
      (∀ j ω, E' j ω → E (χ j) ω) →
      ∀ z ∈ (ctx.P.downSubtree ctx.origin x).erase x,
        ArbitrarilySmallLoss (Ω.subseq χ) E'
          (fun j ω => ctx.stdLikRatio (φ (χ j)) z (π (χ j) ω))
          (fun j ω => ((ctx.H (φ (χ j))).M ctx.lam)⁻¹ *
            (ctx.H (φ (χ j))).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin z)) *
            (inp.tau (φ (χ j)) (π (χ j) ω).1) ^ (-ctx.P.betaSet ctx.q
              (slopeH (ctx.H (φ (χ j))).p (inp.tau (φ (χ j)) (π (χ j) ω).1)) ctx.lam
              (ctx.P.downSubtree ctx.origin z))) := by
    intro χ hχ E' hsub z hz
    have hL := (hIH z (downSubtree_desc_mem_erase ctx.P hxF hz)).subseq (hφ.comp hχ)
    have hcomp := ArbitrarilySmallLoss.comp_marginal (Ω₁ := Ω.subseq χ) (Ω₂ := ctx.stdExpSeq.subseq (φ ∘ χ))
      (fun j => π_ref (χ j)) (fun j => hπ_ref_marg (χ j)) hL
    have hmono := hcomp.mono_event (E' := E') (fun j ω h => hE_rank (χ j) ω (hsub j ω h))
    have hsub_x : ctx.P.downSubtree ctx.origin z ⊆ ctx.P.downSubtree ctx.origin x :=
      downSubtree_subset_of_mem ctx.P (Finset.mem_erase.mp hz).2
    exact hmono.congr_fg
      (fun j ω => stdLikRatio_congr ctx (φ (χ j)) z (hπ_ref_walk (χ j) ω)
        (fun w hw => hπ_ref_down (χ j) ω w (hsub_x hw)))
      (fun j ω => by dsimp only [Function.comp_apply]; rw [hπ_ref_walk (χ j) ω])
  -- Step 2: Partition by `0 < slopeH` (`Bool`).
  obtain ⟨b_h, ψ₁, hψ₁, hE₂_pos⟩ := exists_positive_subevent_of_finite_partition hE₁_sh_pos
    (fun j ω => decide (0 < slopeH (ctx.H (φ (j + j_sh))).p (inp.tau (φ (j + j_sh)) (π (j + j_sh) ω).1)))
  let χ₁ : ℕ → ℕ := fun j => ψ₁ j + j_sh
  have hχ₁ : StrictMono χ₁ := fun a b hab => Nat.add_lt_add_right (hψ₁ hab) j_sh
  cases b_h
  · -- Branch `h = 0`: immediately ruled out by `fork_reinsert_and_recover`!
    exfalso
    let fk0 : ForkData ctx.P ctx.origin u_F ctx.q :=
      { x := x
        hxF := hxF
        hxA := hxA
        hr_lt := by omega
        m := I_sel.card
        k_om := 0
        k_d := I_rem.card
        I_sel := I_sel
        I_om := ∅
        I_kd := I_rem
        hdisj_so := Finset.disjoint_empty_right _
        hdisj_sk := Finset.disjoint_sdiff
        hdisj_ok := Finset.disjoint_empty_left _
        hunion := by
          rw [Finset.union_empty, Finset.union_sdiff_of_subset Finset.sdiff_subset]
        sel := I_sel.equivFin.symm
        om := (Finset.equivFin ∅).symm.trans (Equiv.refl _)
        kd := I_rem.equivFin.symm
        hm_pos := hm_pos
        hfork_le := hfork_le
        hfork_ge := hfork_ge }
    let E₂ : ∀ j, (Ω.subseq χ₁).Ω j → Prop := fun j ω =>
      E₁ (ψ₁ j) ω ∧
      decide (0 < slopeH (ctx.H (φ (χ₁ j))).p (inp.tau (φ (χ₁ j)) (π (χ₁ j) ω).1)) = false
    have hE₂_pos' : PositiveEvent (Ω.subseq χ₁) E₂ := hE₂_pos
    have hsel_eq_I : fk0.I_sel = I_sel := rfl
    obtain ⟨j₀, G_0, C_tot, _, hG0_pos, hG0_props, _⟩ :=
      fork_reinsert_and_recover ctx inp (φ ∘ χ₁) (hφ.comp hχ₁)
        (fun j => K (χ₁ j)) (fun j => hK_valid (χ₁ j))
        (Ω.subseq χ₁) (fun j => π (χ₁ j)) (fun j => π_ref (χ₁ j))
        (fun j => hπ_marg (χ₁ j)) u_F fk0
        (fun j z hz => hK_down (χ₁ j) z hz) (fun h j => hK_par h (χ₁ j))
        (fun j ω => hπ_ref_walk (χ₁ j) ω) (fun j ω z hz => hπ_ref_down (χ₁ j) ω z hz)
        (fun h j ω => hπ_ref_par h (χ₁ j) ω) E₂ hE₂_pos'
        (fun j ω h => hE_rank (χ₁ j) ω h.1.1)
        (fun j ω h => hE_dist (χ₁ j) ω h.1.1)
        (fun j i => g_S (χ₁ j) ⟨(fk0.sel i).1, hsel_sub_S _ (fk0.sel i).2⟩)
        (fun j ω h i => hE_pred (χ₁ j) ω h.1.1 ⟨(fk0.sel i).1, hsel_sub_S _ (fk0.sel i).2⟩)
        (fun i => ((hE_diff (fk0.kd i).1 (ctx.P.connComp_subset huU (hrem_sub_V _ (fk0.kd i).2))).subseq hχ₁).mono_event
          (fun _ _ h => h.1.1))
        (fun i => by
          have hne : x ≠ u_F := fk0.x_ne_uF_of_ku (by have := i.2; have := fk0.k_u_le_one; omega)
          have hparV := ctx.P.parent_mem_connComp_of_ne ctx.origin u_F huU hxV hne
          exact ((hE_diff _ (ctx.P.connComp_subset huU hparV)).subseq hχ₁).mono_event (fun _ _ h => h.1.1))
        (fun i => (Nat.not_lt_zero i.1 i.2).elim)
        (fun i c => hIH_transport χ₁ hχ₁ E₂ (fun _ _ h => h.1.1) c.1
          (downSubtree_desc_mem_erase ctx.P (ctx.P.self_mem_downSubtree ctx.origin x)
            (downSubtree_child_mem_erase ctx.P
              ((ctx.P.downSubtree_child_ssubset (fk0.sel_mem_children i)).subset
                (ctx.P.self_mem_downSubtree ctx.origin _)) c.2)))
        (Or.inl fun j ω h => by
          have hnotpos : ¬(0 < slopeH (ctx.H (φ (χ₁ j))).p (inp.tau (φ (χ₁ j)) (π (χ₁ j) ω).1)) :=
            of_decide_eq_false h.2
          have hrank := hE_rank (χ₁ j) ω h.1.1
          have htb := inp.tau_bounds (φ (χ₁ j)) (π_ref (χ₁ j) ω) hrank
          rw [hπ_ref_walk (χ₁ j) ω] at htb
          have hnn := (slopeH_nonneg_and_le_one (ctx.H _).p_pos (hp1_sh (ψ₁ j)) htb.1 htb.2).1
          exact ⟨le_antisymm (not_lt.mp hnotpos) hnn, rfl⟩)
    obtain ⟨ω₀, hω₀⟩ := exists_mem_of_positiveEvent hG0_pos 0
    have hprops := hG0_props 0 ω₀ hω₀
    exact (of_decide_eq_false hprops.1.2) hprops.2.2.2.2.1
  · -- Branch `0 < h`: fix omitted subset `I_om` (empty if `q ≠ 3`, partitioned by `w/h - β ≤ α` if `q = 3`).
    let E₂ : ∀ j, (Ω.subseq χ₁).Ω j → Prop := fun j ω =>
      E₁ (ψ₁ j) ω ∧
      0 < slopeH (ctx.H (φ (χ₁ j))).p (inp.tau (φ (χ₁ j)) (π (χ₁ j) ω).1)
    have hE₂_pos' : PositiveEvent (Ω.subseq χ₁) E₂ := by
      rcases hE₂_pos with ⟨ε, hε, hb⟩
      refine ⟨ε, hε, fun j => le_trans (hb j) (le_of_eq (prob_congr (fun _ => rfl) fun ω => ?_))⟩
      dsimp only [E₂, χ₁]
      simp only [decide_eq_true_eq]
    -- Partition by `w(L)/h - β(L) ≤ α` when `q = 3`, trivial when `q ≠ 3`.
    have hpart_om : ∃ (ψ₂ : ℕ → ℕ) (I_om I_kd : Finset ctx.I)
        (E₃ : ∀ j, ((Ω.subseq χ₁).subseq ψ₂).Ω j → Prop),
        StrictMono ψ₂ ∧
        (ctx.q ≠ 3 → I_om = ∅) ∧
        Disjoint I_om I_kd ∧
        I_om ∪ I_kd = I_rem ∧
        PositiveEvent ((Ω.subseq χ₁).subseq ψ₂) E₃ ∧
        (∀ j ω, E₃ j ω → E₂ (ψ₂ j) ω) ∧
        (ctx.q = 3 → ∀ j ω, E₃ j ω →
          (∀ L ∈ I_om,
            ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin L) /
                slopeH (ctx.H (φ (χ₁ (ψ₂ j)))).p (inp.tau (φ (χ₁ (ψ₂ j))) (π (χ₁ (ψ₂ j)) ω).1) -
              ctx.P.betaSet ctx.q
                (slopeH (ctx.H (φ (χ₁ (ψ₂ j)))).p (inp.tau (φ (χ₁ (ψ₂ j))) (π (χ₁ (ψ₂ j)) ω).1))
                ctx.lam (ctx.P.downSubtree ctx.origin L) ≤ rankAlpha ctx.lam) ∧
          (∀ L ∈ I_kd,
            rankAlpha ctx.lam ≤
            ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin L) /
                slopeH (ctx.H (φ (χ₁ (ψ₂ j)))).p (inp.tau (φ (χ₁ (ψ₂ j))) (π (χ₁ (ψ₂ j)) ω).1) -
              ctx.P.betaSet ctx.q
                (slopeH (ctx.H (φ (χ₁ (ψ₂ j)))).p (inp.tau (φ (χ₁ (ψ₂ j))) (π (χ₁ (ψ₂ j)) ω).1))
                ctx.lam (ctx.P.downSubtree ctx.origin L))) := by
      by_cases hq3 : ctx.q = 3
      · let f_om : ∀ j, (Ω.subseq χ₁).Ω j → (I_rem → Bool) := fun j ω L =>
          decide (ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin L.1) /
              slopeH (ctx.H (φ (χ₁ j))).p (inp.tau (φ (χ₁ j)) (π (χ₁ j) ω).1) -
            ctx.P.betaSet ctx.q
              (slopeH (ctx.H (φ (χ₁ j))).p (inp.tau (φ (χ₁ j)) (π (χ₁ j) ω).1))
              ctx.lam (ctx.P.downSubtree ctx.origin L.1) ≤ rankAlpha ctx.lam)
        obtain ⟨b₀, ψ₂, hψ₂, hE₃_pos⟩ :=
          exists_positive_subevent_of_finite_partition hE₂_pos' f_om
        let I_om := I_rem.filter (fun L => if hL : L ∈ I_rem then b₀ ⟨L, hL⟩ else false)
        let I_kd := I_rem \ I_om
        refine ⟨ψ₂, I_om, I_kd, fun j ω => E₂ (ψ₂ j) ω ∧ f_om (ψ₂ j) ω = b₀, hψ₂,
          fun hne => (hne hq3).elim, Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset (Finset.filter_subset _ _), hE₃_pos,
          fun _ _ h => h.1, fun _ j ω ⟨_, hfb⟩ => ⟨fun L hL => ?_, fun L hL => ?_⟩⟩
        · have hLm : L ∈ I_rem := (Finset.mem_filter.mp hL).1
          have hbL : b₀ ⟨L, hLm⟩ = true := by
            have h1 := (Finset.mem_filter.mp hL).2
            simpa [hLm] using h1
          have hdec := congrFun hfb ⟨L, hLm⟩
          rw [hbL] at hdec
          exact of_decide_eq_true hdec
        · rcases Finset.mem_sdiff.mp hL with ⟨hLm, hnot⟩
          have hbL : b₀ ⟨L, hLm⟩ = false := by
            cases hval : b₀ ⟨L, hLm⟩
            · rfl
            · exfalso; exact hnot (Finset.mem_filter.mpr ⟨hLm, by simp [hLm, hval]⟩)
          have hdec := congrFun hfb ⟨L, hLm⟩
          rw [hbL] at hdec
          exact le_of_lt (lt_of_not_ge (of_decide_eq_false hdec))
      · refine ⟨id, ∅, I_rem, E₂, strictMono_id, fun _ => rfl, Finset.disjoint_empty_left _,
          Finset.empty_union _, hE₂_pos', fun _ _ h => h, fun h => (hq3 h).elim⟩
    obtain ⟨ψ₂, I_om, I_kd, E₃, hψ₂, hIom_q4, hdisj_ok, hunion_ok, hE₃_pos, hE₃_sub, hE₃_q3⟩ := hpart_om
    let χ₂ : ℕ → ℕ := fun j => χ₁ (ψ₂ j)
    have hχ₂ : StrictMono χ₂ := hχ₁.comp hψ₂
    have hdisj_sr : Disjoint I_sel I_rem := Finset.disjoint_sdiff
    have hdisj_so : Disjoint I_sel I_om :=
      Finset.disjoint_of_subset_right (by rw [← hunion_ok]; exact Finset.subset_union_left) hdisj_sr
    have hdisj_sk : Disjoint I_sel I_kd :=
      Finset.disjoint_of_subset_right (by rw [← hunion_ok]; exact Finset.subset_union_right) hdisj_sr
    have hunion_all : I_sel ∪ I_om ∪ I_kd = ctx.P.children ctx.origin x := by
      rw [Finset.union_assoc, hunion_ok, Finset.union_sdiff_of_subset Finset.sdiff_subset]
    let fk : ForkData ctx.P ctx.origin u_F ctx.q :=
      { x := x
        hxF := hxF
        hxA := hxA
        hr_lt := by omega
        m := I_sel.card
        k_om := I_om.card
        k_d := I_kd.card
        I_sel := I_sel
        I_om := I_om
        I_kd := I_kd
        hdisj_so := hdisj_so
        hdisj_sk := hdisj_sk
        hdisj_ok := hdisj_ok
        hunion := hunion_all
        sel := I_sel.equivFin.symm
        om := I_om.equivFin.symm
        kd := I_kd.equivFin.symm
        hm_pos := hm_pos
        hfork_le := hfork_le
        hfork_ge := hfork_ge }
    have hkom_q4 : ctx.q ≠ 3 → fk.k_om = 0 := fun hne => by
      change I_om.card = 0; rw [hIom_q4 hne, Finset.card_empty]
    have hE₃_pos' : PositiveEvent (Ω.subseq χ₂) E₃ := hE₃_pos
    obtain ⟨j₀, G_0, C_tot, hC_tot, hG0_pos, hG0_props, hq3_m1⟩ :=
      fork_reinsert_and_recover ctx inp (φ ∘ χ₂) (hφ.comp hχ₂)
        (fun j => K (χ₂ j)) (fun j => hK_valid (χ₂ j))
        (Ω.subseq χ₂) (fun j => π (χ₂ j)) (fun j => π_ref (χ₂ j))
        (fun j => hπ_marg (χ₂ j)) u_F fk
        (fun j z hz => hK_down (χ₂ j) z hz) (fun h j => hK_par h (χ₂ j))
        (fun j ω => hπ_ref_walk (χ₂ j) ω) (fun j ω z hz => hπ_ref_down (χ₂ j) ω z hz)
        (fun h j ω => hπ_ref_par h (χ₂ j) ω) E₃ hE₃_pos'
        (fun j ω h => hE_rank (χ₂ j) ω (hE₃_sub j ω h).1.1)
        (fun j ω h => hE_dist (χ₂ j) ω (hE₃_sub j ω h).1.1)
        (fun j i => g_S (χ₂ j) ⟨(fk.sel i).1, hsel_sub_S _ (fk.sel i).2⟩)
        (fun j ω h i => hE_pred (χ₂ j) ω (hE₃_sub j ω h).1.1 ⟨(fk.sel i).1, hsel_sub_S _ (fk.sel i).2⟩)
        (fun i => by
          have hi_rem : (fk.kd i).1 ∈ I_rem := by rw [← hunion_ok]; exact Finset.mem_union_right _ (fk.kd i).2
          exact ((hE_diff _ (ctx.P.connComp_subset huU (hrem_sub_V _ hi_rem))).subseq hχ₂).mono_event
            (fun j ω h => (hE₃_sub j ω h).1.1))
        (fun i => by
          have hne : x ≠ u_F := fk.x_ne_uF_of_ku (by have := i.2; have := fk.k_u_le_one; omega)
          have hparV := ctx.P.parent_mem_connComp_of_ne ctx.origin u_F huU hxV hne
          exact ((hE_diff _ (ctx.P.connComp_subset huU hparV)).subseq hχ₂).mono_event
            (fun j ω h => (hE₃_sub j ω h).1.1))
        (fun i => hIH_transport χ₂ hχ₂ E₃ (fun j ω h => (hE₃_sub j ω h).1.1) (fk.om i).1
          (downSubtree_child_mem_erase ctx.P (ctx.P.self_mem_downSubtree ctx.origin x) (fk.om_mem_children i)))
        (fun i c => hIH_transport χ₂ hχ₂ E₃ (fun j ω h => (hE₃_sub j ω h).1.1) c.1
          (downSubtree_desc_mem_erase ctx.P (ctx.P.self_mem_downSubtree ctx.origin x)
            (downSubtree_child_mem_erase ctx.P
              ((ctx.P.downSubtree_child_ssubset (fk.sel_mem_children i)).subset
                (ctx.P.self_mem_downSubtree ctx.origin _)) c.2)))
        (Or.inr fun j ω h => ⟨(hE₃_sub j ω h).2, hkom_q4, fun hq3 =>
          ⟨fun i => (hE₃_q3 hq3 j ω h).1 _ (fk.om i).2,
           fun i => (hE₃_q3 hq3 j ω h).2 _ (fk.kd i).2⟩⟩)
    let ψ : ℕ → ℕ := fun j => χ₂ (j + j₀)
    have hψ : StrictMono ψ := hχ₂.comp (fun _ _ h => Nat.add_lt_add_right h j₀)
    refine ⟨ψ, fk, G_0, C_tot, hψ, rfl, rfl, hkom_q4, hC_tot, hG0_pos, hw_ch_pos, ?_, hq3_m1⟩
    intro j ω hG0
    obtain ⟨hE3ω, hlaw_pos, hp1, hM1, hh_pos, hR_pos⟩ := hG0_props j ω hG0
    have hE2ω := hE₃_sub (j + j₀) ω hE3ω
    have hEω := hE2ω.1.1
    have hnotBad := hE2ω.1.2
    have hrank := hE_rank (ψ j) ω hEω
    have htb := inp.tau_bounds (φ (ψ j)) (π_ref (ψ j) ω) hrank
    rw [hπ_ref_walk (ψ j) ω] at htb
    have hh_le := (slopeH_nonneg_and_le_one (ctx.H _).p_pos hp1 htb.1 htb.2).2
    refine ⟨hEω, hlaw_pos, hp1, hM1, hh_pos, hh_le, hR_pos, fun L hL => ?_⟩
    have hL_rem : L ∈ I_rem := hunion_ok ▸ hL
    by_contra hnotle
    apply hnotBad
    refine ⟨L, hL_rem, hrank, ?_, ?_⟩
    · rw [hπ_ref_walk (ψ j) ω]; exact hh_pos
    · rw [hπ_ref_walk (ψ j) ω]; exact hnotle

/-- Data-processing bound for Section 8.3 coupled kernel resampling (`powers.tex`, §8.3):
if `D` is deterministically predicted from `W` on `E` and `f_plus` is sampled independently from
a probability kernel `K (D a)` (with new record `U (W a) f_plus`), then `bestPredSuccess` on the
coupled space is at most `bestPredSuccess` on the original space. -/
theorem bestPredSuccess_kernelBind_le {α β β' γ δ η : Type*}
    [Fintype α] [Fintype β] [Fintype β'] [Fintype γ] [Fintype δ] [Fintype η] [Nonempty γ]
    {p : α → ℝ} (hp : ∀ a, 0 ≤ p a)
    (E : α → Prop) (X : α → γ) (W : α → β) (D : α → δ)
    (g_d : β → δ) (hpred : ∀ a, E a → D a = g_d (W a))
    (K : δ → η → ℝ) (hK : ∀ d, IsProb (K d))
    (U : β → η → β') :
    bestPredSuccess (fun af : α × η => p af.1 * K (D af.1) af.2)
      (fun af => E af.1) (fun af => X af.1) (fun af => U (W af.1) af.2) ≤
    bestPredSuccess p E X W := by
  classical
  have hp' : ∀ af : α × η, 0 ≤ p af.1 * K (D af.1) af.2 := fun af =>
    mul_nonneg (hp af.1) ((hK (D af.1)).1 af.2)
  obtain ⟨g, hg⟩ := exists_predictor_eq_bestPredSuccess hp'
    (fun af : α × η => E af.1) (fun af => X af.1) (fun af => U (W af.1) af.2)
  rw [← hg]
  have hsplit : prob (fun af : α × η => p af.1 * K (D af.1) af.2)
      (fun af => E af.1 ∧ X af.1 = g (U (W af.1) af.2)) =
      ∑ w : β, ∑ f : η, K (g_d w) f *
        prob p (fun a => (E a ∧ X a = g (U w f)) ∧ W a = w) := by
    unfold prob
    rw [Fintype.sum_prod_type]
    have hinner : ∀ a : α,
        (∑ f : η, if E a ∧ X a = g (U (W a) f) then p a * K (D a) f else 0) =
        ∑ w : β, ∑ f : η,
          if (E a ∧ X a = g (U w f)) ∧ W a = w then K (g_d w) f * p a else 0 := by
      intro a
      rw [Finset.sum_eq_single (W a)
        (fun w _ hne => Finset.sum_eq_zero fun f _ => by
          have : ¬W a = w := Ne.symm hne
          simp [this])
        (fun h => (h (Finset.mem_univ _)).elim)]
      refine Finset.sum_congr rfl fun f _ => ?_
      by_cases hE : E a
      · have hDa := hpred a hE
        by_cases hX : X a = g (U (W a) f)
        · simp [hE, hX, hDa, mul_comm]
        · simp [hE, hX]
      · simp [hE]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> ring
  rw [hsplit]
  unfold bestPredSuccess
  refine Finset.sum_le_sum fun w _ => ?_
  calc
    ∑ f : η, K (g_d w) f * prob p (fun a => (E a ∧ X a = g (U w f)) ∧ W a = w)
        ≤ ∑ f : η, K (g_d w) f * (marginal p W w * maxCondAtom p E X W w) := by
          refine Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left ?_ ((hK (g_d w)).1 f)
          rw [← marginal_mul_condProb hp (fun a => E a ∧ X a = g (U w f)) W w]
          exact mul_le_mul_of_nonneg_left (condAtom_le_maxCondAtom p E X W w (g (U w f)))
            (marginal_nonneg hp W w)
    _ = (∑ f : η, K (g_d w) f) * (marginal p W w * maxCondAtom p E X W w) :=
          (Finset.sum_mul _ _ _).symm
    _ = marginal p W w * maxCondAtom p E X W w := by rw [(hK (g_d w)).2, one_mul]

/-- **Section 8.3 closure (`q = 3, m = 1, e = 1, N_1(J) = 0`, `powers.tex`, §8.3):**
Replaces the ordinary pair `f_y` at the unique selected child `y ∈ B` (`r_y = 2`) with an
independent conditioned pair `f_y^+` on a coupled probability space, proves `{u_F} ∪ children u_F`
all become diffuse given `W^+` (using `bestPredSuccess_kernelBind_le` and
`single_child_rules_out_cond_pair`), extracts a new fork `x' ≠ u_F` with `r_{x'} = 1, m' = 2,
e' = 0` outside `J = downSubtree origin y` (since `N_1(J) = 0`), and derives `False` via Shared
Cores C and D (`contradiction_q3_m2`). -/
theorem contradiction_q3_m1_n1_zero (ctx : InductionContext) (inp : InductionInputs ctx)
    (hq3 : ctx.q = 3)
    {u_F y : ctx.I} (hy_ch : y ∈ ctx.P.children ctx.origin u_F)
    (hyB : ctx.P.isA y = false) (hy_le2 : ctx.P.r y ≤ 2)
    (hN1_zero : n1Count ctx.P.r (ctx.P.downSubtree ctx.origin y) = 0)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (E_old : ∀ j, (ctx.stdExpSeq.subseq φ).Ω j → Prop)
    (hE_old_pos : PositiveEvent (ctx.stdExpSeq.subseq φ) E_old)
    (hE_old_rank : ∀ j ω, E_old j ω → inp.rankSortEvent (φ j) ω)
    (g_y : ∀ j, ctx.SubtreeRecord u_F (φ j) → Fin (ctx.n (φ j)))
    (hpred_y : ∀ j ω, E_old j ω → ω.1 y = g_y j (ctx.subtreeRecordOf u_F (φ j) ω))
    (hdiff_uF : IsDiffuse (ctx.stdExpSeq.subseq φ) E_old
      (fun _ ω => ω.1 u_F) (fun j ω => ctx.subtreeRecordOf u_F (φ j) ω))
    (hdiff_other_ch : ∀ c ∈ ctx.P.children ctx.origin u_F, c ≠ y →
      IsDiffuse (ctx.stdExpSeq.subseq φ) E_old
        (fun _ ω => ω.1 c) (fun j ω => ctx.subtreeRecordOf u_F (φ j) ω))
    (hIH : ∀ z ∈ (ctx.P.downSubtree ctx.origin u_F).erase u_F, LikBoundHolds ctx inp z) :
    False := by
  classical
  have hy2 : ctx.P.r y = 2 := by
    have h1 := ctx.P.r_pos y
    have hne1 : ctx.P.r y ≠ 1 := by
      intro h1eq
      have hmem : y ∈ (ctx.P.downSubtree ctx.origin y).filter (fun z => ctx.P.r z = 1) :=
        Finset.mem_filter.mpr ⟨ctx.P.self_mem_downSubtree ctx.origin y, h1eq⟩
      have hpos : 0 < n1Count ctx.P.r (ctx.P.downSubtree ctx.origin y) :=
        Finset.card_pos.mpr ⟨y, hmem⟩
      omega
    omega
  -- Step 1: Coupled probability space `Ω_c` with latent `ω_old ~ stdExpLaw` and independent `f_plus ~ condPairKernel`.
  let Ω_c : ProbSeq.{0} :=
    { Ω := fun j =>
        ((ctx.I → Fin (ctx.n (φ j))) × AllLabels ctx.P (ctx.n (φ j))) ×
        (Fin (ctx.P.r y) → Fin (ctx.n (φ j)))
      law := fun j ω =>
        ctx.stdExpLaw (φ j) ω.1 *
        condPairKernel (ctx.H (φ j)) (ctx.S (φ j)) ctx.P y hy2 (ω.1.1 y) ω.2
      isProb := fun j =>
        IsProb.kernelBind (ctx.stdExpSeq.isProb (φ j))
          (fun ω_old => condPairKernel_isProb (ctx.H (φ j)) (ctx.S (φ j)) ctx.P y hy2 (ω_old.1 y)) }
  let projOld : ∀ j, Ω_c.Ω j → (ctx.I → Fin (ctx.n (φ j))) × AllLabels ctx.P (ctx.n (φ j)) :=
    fun _ ω => ω.1
  let projNew : ∀ j, Ω_c.Ω j → (ctx.I → Fin (ctx.n (φ j))) × AllLabels ctx.P (ctx.n (φ j)) :=
    fun _ ω => (ω.1.1, Function.update ω.1.2 y ω.2)
  have hprojOld_marg : ∀ j, marginal (Ω_c.law j) (projOld j) = ctx.stdExpLaw (φ j) := by
    intro j; funext ω_old
    unfold marginal
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single ω_old
      (fun a _ hne => Finset.sum_eq_zero fun f _ => by
        have : ¬projOld j (a, f) = ω_old := hne
        simp [this])
      (fun h => (h (Finset.mem_univ _)).elim)]
    simp only [projOld, ↓reduceIte, Ω_c, ← Finset.mul_sum,
      (condPairKernel_isProb (ctx.H (φ j)) (ctx.S (φ j)) ctx.P y hy2 (ω_old.1 y)).2, mul_one]
  have hprojNew_marg : ∀ j, marginal (Ω_c.law j) (projNew j) = ctx.modExpLaw (φ j) y hy2 := by
    intro j; funext ⟨x, f⟩
    unfold marginal
    rw [Fintype.sum_prod_type]
    dsimp only [Ω_c, projNew]
    -- Re-index `ω_old` as `(x', f')`; only `x' = x`, `f_plus = f y`, and `f' = Function.update f y f_old` contribute.
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x
      (fun x' _ hne => Finset.sum_eq_zero fun f' _ => Finset.sum_eq_zero fun f_plus _ => by
        have : ¬(x', Function.update f' y f_plus) = (x, f) := fun h => hne (congrArg Prod.fst h)
        simp [this])
      (fun h => (h (Finset.mem_univ _)).elim)]
    have hinner : ∀ f' : AllLabels ctx.P (ctx.n (φ j)),
        (∑ f_plus : Fin (ctx.P.r y) → Fin (ctx.n (φ j)),
          if (x, Function.update f' y f_plus) = (x, f) then
            ctx.stdExpLaw (φ j) (x, f') *
              condPairKernel (ctx.H (φ j)) (ctx.S (φ j)) ctx.P y hy2 (x y) f_plus
          else 0) =
        if f' = Function.update f y (f' y) then
          ctx.stdExpLaw (φ j) (x, f') *
            condPairKernel (ctx.H (φ j)) (ctx.S (φ j)) ctx.P y hy2 (x y) (f y)
        else 0 := by
      intro f'
      rw [Finset.sum_eq_single (f y)
        (fun f_plus _ hne => by
          have : ¬(x, Function.update f' y f_plus) = (x, f) := by
            intro h
            have h2 : Function.update f' y f_plus = f := congrArg Prod.snd h
            have h3 := congrFun h2 y
            simp only [Function.update_self] at h3
            exact hne h3
          simp [this])
        (fun h => (h (Finset.mem_univ _)).elim)]
      have hiff : (x, Function.update f' y (f y)) = (x, f) ↔ f' = Function.update f y (f' y) := by
        constructor
        · intro h
          have h2 : Function.update f' y (f y) = f := congrArg Prod.snd h
          funext z
          by_cases hzy : z = y
          · subst hzy; simp [Function.update_self]
          · have hz := congrFun h2 z
            simpa [Function.update_of_ne hzy] using hz
        · intro h
          refine Prod.ext rfl ?_
          funext z
          dsimp only
          by_cases hzy : z = y
          · subst hzy; simp [Function.update_self]
          · rw [Function.update_of_ne hzy, h, Function.update_of_ne hzy]
      exact if_congr hiff rfl rfl
    simp_rw [hinner]
    -- Collapse `∑ f'` to `∑ f_old` via `f' = Function.update f y f_old`.
    have hsum_fold :
        (∑ f' : AllLabels ctx.P (ctx.n (φ j)),
          if f' = Function.update f y (f' y) then
            ctx.stdExpLaw (φ j) (x, f') *
              condPairKernel (ctx.H (φ j)) (ctx.S (φ j)) ctx.P y hy2 (x y) (f y)
          else 0) =
        ∑ f_old : Fin (ctx.P.r y) → Fin (ctx.n (φ j)),
          ctx.stdExpLaw (φ j) (x, Function.update f y f_old) *
            condPairKernel (ctx.H (φ j)) (ctx.S (φ j)) ctx.P y hy2 (x y) (f y) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_nbij (fun f' => f' y)
        (fun _ _ => Finset.mem_univ _)
        (fun f₁ h₁ f₂ h₂ heq => by
          dsimp only at heq
          rw [(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2, heq])
        (fun f_old _ => ⟨Function.update f y f_old,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Function.update_self]⟩,
          by simp [Function.update_self]⟩)
        (fun f' h' => by
          conv_lhs => rw [(Finset.mem_filter.mp h').2])
    rw [hsum_fold]
    unfold InductionContext.stdExpLaw InductionContext.modExpLaw jointExpLaw kernelBind indepLabelLaw
    dsimp only
    by_cases hwpos : 0 < (ctx.H (φ j)).walkLaw ctx.P ctx.origin ctx.flip x
    · have hprop := ((ctx.H (φ j)).walkLaw_pos_properties ctx.P ctx.origin ctx.flip hwpos).1 y
      have hstd_y : IsProb (stdLabelKernel (ctx.H (φ j)) (ctx.S (φ j)) ctx.P y (x y)) :=
        ((stdLabelKernel_isValid (ctx.H (φ j)) (ctx.S (φ j)) ctx.P ctx.flip ctx.r_le_q).2
          y (x y) hprop.1 hprop.2).1
      have hfac_term : ∀ f_old : Fin (ctx.P.r y) → Fin (ctx.n (φ j)),
          (ctx.H (φ j)).walkLaw ctx.P ctx.origin ctx.flip x *
            (∏ z : ctx.I, stdLabelKernel (ctx.H (φ j)) (ctx.S (φ j)) ctx.P z (x z)
              (Function.update f y f_old z)) *
            condPairKernel (ctx.H (φ j)) (ctx.S (φ j)) ctx.P y hy2 (x y) (f y) =
          ((ctx.H (φ j)).walkLaw ctx.P ctx.origin ctx.flip x *
            (∏ z : ctx.I, modLabelKernels (ctx.H (φ j)) (ctx.S (φ j)) ctx.P y hy2 z (x z) (f z))) *
            stdLabelKernel (ctx.H (φ j)) (ctx.S (φ j)) ctx.P y (x y) f_old := by
        intro f_old
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ y),
          ← Finset.mul_prod_erase Finset.univ (fun z => modLabelKernels _ _ _ y hy2 z (x z) (f z)) (Finset.mem_univ y)]
        have hprod_eq :
            ∏ z ∈ Finset.univ.erase y, stdLabelKernel (ctx.H (φ j)) (ctx.S (φ j)) ctx.P z (x z)
              (Function.update f y f_old z) =
            ∏ z ∈ Finset.univ.erase y,
              modLabelKernels (ctx.H (φ j)) (ctx.S (φ j)) ctx.P y hy2 z (x z) (f z) := by
          refine Finset.prod_congr rfl fun z hz => ?_
          have hzy := (Finset.mem_erase.mp hz).1
          unfold modLabelKernels
          rw [Function.update_of_ne hzy, Function.update_of_ne hzy]
        rw [hprod_eq, Function.update_self]
        unfold modLabelKernels
        simp only [Function.update_self]
        ring
      simp_rw [hfac_term, ← Finset.mul_sum, hstd_y.2, mul_one]
    · have hw0 : (ctx.H (φ j)).walkLaw ctx.P ctx.origin ctx.flip x = 0 :=
        le_antisymm (not_lt.mp hwpos) ((ctx.H (φ j)).walkLaw_nonneg _ _ _ _)
      simp [hw0]
  -- Step 2: Lift `E_old` to `E_c` on `Ω_c` and prove diffuseness transfer via `bestPredSuccess_kernelBind_le`.
  let E_c : ∀ j, Ω_c.Ω j → Prop := fun j ω => E_old j (projOld j ω)
  have hE_c_pos : PositiveEvent Ω_c E_c := by
    rcases hE_old_pos with ⟨ε, hε, hb⟩
    refine ⟨ε, hε, fun j => ?_⟩
    have heq : prob (Ω_c.law j) (E_c j) = prob (ctx.stdExpLaw (φ j)) (E_old j) := by
      rw [← hprojOld_marg j]; exact prob_comp_eq_prob_marginal (Ω_c.law j) (projOld j) (E_old j)
    rw [heq]; exact hb j
  have hdiff_transfer : ∀ (z : ctx.I),
      IsDiffuse (ctx.stdExpSeq.subseq φ) E_old
        (fun _ ω => ω.1 z) (fun j ω => ctx.subtreeRecordOf u_F (φ j) ω) →
      IsDiffuse Ω_c E_c (fun j ω => (projNew j ω).1 z)
        (fun j ω => ctx.subtreeRecordOf u_F (φ j) (projNew j ω)) := by
    intro z hdz
    have : ∀ j, Nonempty (Fin (ctx.n (φ j))) := fun j => ⟨⟨0, (ctx.H (φ j)).n_pos⟩⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdz
      (fun j => bestPredSuccess_nonneg (Ω_c.isProb j).1 _ _ _) fun j => ?_
    let updRec : ctx.SubtreeRecord u_F (φ j) → (Fin (ctx.P.r y) → Fin (ctx.n (φ j))) →
        ctx.SubtreeRecord u_F (φ j) := fun rec f_plus =>
      (rec.1, fun w => if hwy : w.1 = y then cast (by rw [hwy]) f_plus else rec.2 w)
    have hW_eq : (fun ω : Ω_c.Ω j => ctx.subtreeRecordOf u_F (φ j) (projNew j ω)) =
        (fun ω : Ω_c.Ω j => updRec (ctx.subtreeRecordOf u_F (φ j) ω.1) ω.2) := by
      funext ⟨ω_old, f_plus⟩
      refine Prod.ext rfl (funext fun ⟨w, hw⟩ => ?_)
      dsimp only [updRec, InductionContext.subtreeRecordOf, projNew, restrictLabels]
      by_cases hwy : w = y
      · subst hwy; simp [Function.update_self]
      · simp [hwy]
    dsimp only [ProbSeq.subseq]
    rw [hW_eq]
    exact bestPredSuccess_kernelBind_le (ctx.stdExpSeq.isProb (φ j)).1 (E_old j)
      (fun ω => ω.1 z) (ctx.subtreeRecordOf u_F (φ j)) (fun ω => ω.1 y) (g_y j)
      (fun ω h => hpred_y j ω h)
      (condPairKernel (ctx.H (φ j)) (ctx.S (φ j)) ctx.P y hy2)
      (fun v => condPairKernel_isProb (ctx.H (φ j)) (ctx.S (φ j)) ctx.P y hy2 v)
      updRec
  have hdiff_uF_c : IsDiffuse Ω_c E_c (fun j ω => (projNew j ω).1 u_F)
      (fun j ω => ctx.subtreeRecordOf u_F (φ j) (projNew j ω)) :=
    hdiff_transfer u_F hdiff_uF
  -- Step 3: Prove `y` is ALSO diffuse given `W^+` on `E_c`, using `single_child_rules_out_cond_pair`.
  have hdiff_y_c : IsDiffuse Ω_c E_c (fun j ω => (projNew j ω).1 y)
      (fun j ω => ctx.subtreeRecordOf u_F (φ j) (projNew j ω)) := by
    have : ∀ j, Nonempty (Fin (ctx.n (φ j))) := fun j => ⟨⟨0, (ctx.H (φ j)).n_pos⟩⟩
    by_contra hnot
    obtain ⟨ψ, ε, g_yp, hψ, hε, hsucc⟩ := not_isDiffuse_iff_exists_predictor_subseq.mp hnot
    let E_yp : ∀ j, (Ω_c.subseq ψ).Ω j → Prop := fun j ω =>
      E_c (ψ j) ω ∧ (projNew (ψ j) ω).1 y = g_yp j (ctx.subtreeRecordOf u_F (φ (ψ j)) (projNew (ψ j) ω))
    have hE_yp_pos : PositiveEvent (Ω_c.subseq ψ) E_yp := ⟨ε, hε, hsucc⟩
    exact single_child_rules_out_cond_pair ctx inp (φ ∘ ψ) (hφ.comp hψ)
      (Ω_c.subseq ψ) (fun j => projNew (ψ j)) u_F u_F y hy2
      (ctx.P.self_mem_downSubtree ctx.origin u_F) hy_ch
      (fun j => hprojNew_marg (ψ j))
      (fun j ω => inp.tau (φ (ψ j)) (projNew (ψ j) ω).1)
      E_yp hE_yp_pos
      (fun j ω h => (inp.tau_bounds (φ (ψ j)) (projOld (ψ j) ω) (hE_old_rank (ψ j) _ h.1)).1)
      (fun c hc => by
        have hc_er : c ∈ (ctx.P.downSubtree ctx.origin u_F).erase u_F :=
          downSubtree_desc_mem_erase ctx.P (ctx.P.self_mem_downSubtree ctx.origin u_F)
            (downSubtree_child_mem_erase ctx.P
              ((ctx.P.downSubtree_child_ssubset hy_ch).subset (ctx.P.self_mem_downSubtree ctx.origin y)) hc)
        have hL := (hIH c hc_er).subseq (hφ.comp hψ)
        have hcomp := ArbitrarilySmallLoss.comp_marginal (Ω₁ := Ω_c.subseq ψ)
          (Ω₂ := ctx.stdExpSeq.subseq (φ ∘ ψ)) (fun j => projOld (ψ j))
          (fun j => hprojOld_marg (ψ j)) hL
        have hmono := hcomp.mono_event (E' := E_yp) (fun j ω h => hE_old_rank (ψ j) _ h.1)
        have hy_not_c : y ∉ ctx.P.downSubtree ctx.origin c := by
          intro hyc
          have h1 := ((ctx.P.mem_children_iff ctx.origin y c).mp hc).2
          have h2 := (ctx.P.mem_downSubtree_iff ctx.origin c y).mp hyc
          unfold ConnectedPiece.IsDescendant at h2; omega
        exact hmono.congr_fg
          (fun j ω => stdLikRatio_congr ctx (φ (ψ j)) c rfl fun z hz => by
            have hzy : z ≠ y := fun h0 => hy_not_c (h0 ▸ hz)
            exact (Function.update_of_ne hzy _ _).symm)
          (fun _ _ => rfl))
      ((hdiff_uF_c.subseq hψ).mono_event fun _ _ h => h.1)
      g_yp (fun _ _ h => h.2)
  -- Step 4: Impose `AllDistinct` under `modExpLaw` and extract maximal jointly predicted `S^+ ⊆ F`.
  have hdist_tend : Tendsto (fun j => prob (Ω_c.law j) (fun ω =>
      ¬AllDistinct (projNew j ω).1 (projNew j ω).2)) atTop (nhds 0) := by
    have heq : (fun j => prob (Ω_c.law j) (fun ω => ¬AllDistinct (projNew j ω).1 (projNew j ω).2)) =
        (fun j => prob (ctx.modExpLaw (φ j) y hy2) (fun ω => ¬AllDistinct ω.1 ω.2)) := by
      funext j
      rw [← hprojNew_marg j]
      exact prob_comp_eq_prob_marginal (Ω_c.law j) (projNew j)
        (fun ω : (ctx.I → Fin (ctx.n (φ j))) × AllLabels ctx.P (ctx.n (φ j)) => ¬AllDistinct ω.1 ω.2)
    rw [heq]; exact (inp.distinct_mod y hy2).comp hφ.tendsto_atTop
  obtain ⟨j_d, hEc_d_pos⟩ := hE_c_pos.inter_compl_tendsto_zero hdist_tend
  have : ∀ j, Nonempty (Fin (ctx.n (φ (j + j_d)))) := fun j => ⟨⟨0, (ctx.H _).n_pos⟩⟩
  obtain ⟨S_plus, ψ_m, g_plus, hSF_p, hψ_m, hEp_pos, hEp_diff⟩ :=
    exists_maximal_predicted_set_ind (S := Ω_c.subseq (fun j => j + j_d))
      (ctx.P.downSubtree ctx.origin u_F)
      (fun j ω => E_c (j + j_d) ω ∧ ¬¬AllDistinct (projNew (j + j_d) ω).1 (projNew (j + j_d) ω).2)
      hEc_d_pos
      (fun j ω => (projNew (j + j_d) ω).1)
      (fun j ω => ctx.subtreeRecordOf u_F (φ (j + j_d)) (projNew (j + j_d) ω))
  let χ : ℕ → ℕ := fun j => ψ_m j + j_d
  have hχ : StrictMono χ := fun a b hab => Nat.add_lt_add_right (hψ_m hab) j_d
  let E_p : ∀ j, (Ω_c.subseq χ).Ω j → Prop := fun j ω =>
    (E_c (χ j) ω ∧ ¬¬AllDistinct (projNew (χ j) ω).1 (projNew (χ j) ω).2) ∧
    ∀ z : S_plus, (projNew (χ j) ω).1 z.1 = g_plus j z (ctx.subtreeRecordOf u_F (φ (χ j)) (projNew (χ j) ω))
  have hEp_pos' : PositiveEvent (Ω_c.subseq χ) E_p := hEp_pos
  -- Step 5: `{u_F} ∪ P.children origin u_F ⊆ V^+ := P.connComp (F \ S_plus) u_F`.
  have hnot_mem_S : ∀ z : ctx.I,
      IsDiffuse Ω_c E_c (fun j ω => (projNew j ω).1 z)
        (fun j ω => ctx.subtreeRecordOf u_F (φ j) (projNew j ω)) →
      z ∉ S_plus := fun z hdz hzS =>
    not_isDiffuse_of_predicted_on_positiveEvent hEp_pos' (fun j => g_plus j ⟨z, hzS⟩)
      (fun _ _ h => h.2 ⟨z, hzS⟩) ((hdz.subseq hχ).mono_event (fun _ _ h => h.1.1))
  have huF_notS : u_F ∉ S_plus := hnot_mem_S u_F hdiff_uF_c
  have hch_notS : ∀ c ∈ ctx.P.children ctx.origin u_F, c ∉ S_plus := by
    intro c hc
    by_cases hcy : c = y
    · subst hcy; exact hnot_mem_S c hdiff_y_c
    · exact hnot_mem_S c (hdiff_transfer c (hdiff_other_ch c hc hcy))
  set U_p := ctx.P.downSubtree ctx.origin u_F \ S_plus
  set V_p := ctx.P.connComp U_p u_F
  have huU_p : u_F ∈ U_p := Finset.mem_sdiff.mpr ⟨ctx.P.self_mem_downSubtree ctx.origin u_F, huF_notS⟩
  have hch_in_Vp : ∀ c ∈ ctx.P.children ctx.origin u_F, c ∈ V_p := by
    intro c hc
    have hcF : c ∈ ctx.P.downSubtree ctx.origin u_F :=
      (ctx.P.downSubtree_child_ssubset hc).subset (ctx.P.self_mem_downSubtree ctx.origin c)
    exact ctx.P.adj_mem_connComp_of_mem_U huU_p (ctx.P.self_mem_connComp huU_p)
      ((ctx.P.mem_children_iff ctx.origin u_F c).mp hc).1
      (Finset.mem_sdiff.mpr ⟨hcF, hch_notS c hc⟩)
  -- Step 6: Apply registration on `V_p` to find new fork `x' ∈ V_p`, `x' ≠ u_F`, `r_{x'} = 1, m' = 2`.
  obtain ⟨x', hx'Vp, hx'_deg⟩ := exists_fork_of_maximal_predicted_set ctx inp (φ ∘ χ) (hφ.comp hχ)
    (fun j => modLabelKernels (ctx.H (φ (χ j))) (ctx.S (φ (χ j))) ctx.P y hy2)
    (fun j => modLabelKernels_isValid (ctx.H (φ (χ j))) (ctx.S (φ (χ j))) ctx.P ctx.flip ctx.r_le_q y hy2)
    (Ω_c.subseq χ) (fun j => projNew (χ j)) (fun j => hprojNew_marg (χ j))
    u_F S_plus hSF_p huF_notS g_plus E_p hEp_pos'
    (fun _ _ h => not_not.mp h.1.2)
    (fun _ _ h => h.2)
    hEp_diff
  have hx'F : x' ∈ ctx.P.downSubtree ctx.origin u_F :=
    (Finset.mem_sdiff.mp (ctx.P.connComp_subset huU_p hx'Vp)).1
  have hdecomp := fork_ext_nbrs_decomp ctx.P ctx.origin u_F huU_p hx'Vp
  have hx'_ne : x' ≠ u_F := by
    intro h0; subst h0
    have hempty : ctx.P.children ctx.origin x' \ V_p = ∅ :=
      Finset.sdiff_eq_empty_iff_subset.mpr hch_in_Vp
    have hcard := hdecomp.2.1
    rw [hempty, Finset.card_empty, zero_add] at hcard
    have : (if x' = x' ∧ x' ≠ ctx.origin then 1 else 0) ≤ 1 := by split_ifs <;> omega
    omega
  have he'_zero : (if x' = u_F ∧ u_F ≠ ctx.origin then 1 else 0) = 0 := by simp [hx'_ne]
  set I_sel' : Finset ctx.I := ctx.P.children ctx.origin x' \ V_p
  have hm'_ge2 : 2 ≤ I_sel'.card := by
    have hcard := hdecomp.2.1; dsimp only [I_sel', V_p, U_p] at *; rw [he'_zero, add_zero] at hcard; omega
  -- Step 7: Shared Core A on every `c' ∈ I_sel'` (`y ∉ downSubtree origin c'`).
  have hsel'_B_r : ∀ c' ∈ I_sel', ctx.P.isA c' = false ∧ ctx.P.r c' ≤ 2 := by
    intro c' hc'
    have hc'_ch : c' ∈ ctx.P.children ctx.origin x' := (Finset.mem_sdiff.mp hc').1
    have hc'_S : c' ∈ S_plus := hdecomp.1 c' hc'
    have hy_not_c' : y ∉ ctx.P.downSubtree ctx.origin c' :=
      ctx.P.child_notMem_descendant_of_ne hx'F hx'_ne hy_ch hc'_ch
    exact fork_child_must_be_B_le_2 ctx inp (φ ∘ χ) (hφ.comp hχ)
      (fun j => modLabelKernels (ctx.H (φ (χ j))) (ctx.S (φ (χ j))) ctx.P y hy2)
      (fun j => modLabelKernels_isValid (ctx.H (φ (χ j))) (ctx.S (φ (χ j))) ctx.P ctx.flip ctx.r_le_q y hy2)
      (Ω_c.subseq χ) (fun j => projNew (χ j)) (fun j => hprojNew_marg (χ j))
      u_F x' c' hx'F hc'_ch
      (fun j z hz => by
        have hzy : z ≠ y := fun h0 => hy_not_c' (h0 ▸ hz)
        unfold modLabelKernels; exact Function.update_of_ne hzy _ _)
      (fun j ω => inp.tau (φ (χ j)) (projNew (χ j) ω).1)
      E_p hEp_pos'
      (fun j ω h => (inp.tau_bounds (φ (χ j)) (projOld (χ j) ω) (hE_old_rank (χ j) _ h.1.1)).1)
      (fun j ω h hA hlt => inp.rank_A_low (φ (χ j)) (projOld (χ j) ω) (hE_old_rank (χ j) _ h.1.1) c' hA hlt)
      (fun c'' hc'' => by
        have hc''_er : c'' ∈ (ctx.P.downSubtree ctx.origin u_F).erase u_F :=
          downSubtree_desc_mem_erase ctx.P hx'F
            (downSubtree_child_mem_erase ctx.P
              ((ctx.P.downSubtree_child_ssubset hc'_ch).subset (ctx.P.self_mem_downSubtree ctx.origin c')) hc'')
        have hL := (hIH c'' hc''_er).subseq (hφ.comp hχ)
        have hcomp := ArbitrarilySmallLoss.comp_marginal (Ω₁ := Ω_c.subseq χ)
          (Ω₂ := ctx.stdExpSeq.subseq (φ ∘ χ)) (fun j => projOld (χ j))
          (fun j => hprojOld_marg (χ j)) hL
        have hmono := hcomp.mono_event (E' := E_p) (fun j ω h => hE_old_rank (χ j) _ h.1.1)
        exact hmono.congr_fg
          (fun j ω => stdLikRatio_congr ctx (φ (χ j)) c'' rfl fun z hz => by
            have hz_c' : z ∈ ctx.P.downSubtree ctx.origin c' :=
              (ctx.P.downSubtree_child_ssubset hc'').subset hz
            have hzy : z ≠ y := fun h0 => hy_not_c' (h0 ▸ hz_c')
            exact (Function.update_of_ne hzy _ _).symm)
          (fun _ _ => rfl))
      (hEp_diff x' (ctx.P.connComp_subset huU_p hx'Vp))
      (fun j => g_plus j ⟨c', hc'_S⟩)
      (fun j ω h => h.2 ⟨c', hc'_S⟩)
  -- Step 8: Deduce `x' ∈ A`, `x' ≠ y`, Shared Core B → `r_{x'} = 1, m' = 2`, `x' ∉ J`, then Core C + Core D!
  obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp (by omega : 0 < I_sel'.card)
  have hx'A : ctx.P.isA x' = true := by
    have hadj := ((ctx.P.mem_children_iff ctx.origin x' c₀).mp (Finset.mem_sdiff.mp hc₀).1).1
    have hne := ctx.P.proper hadj
    rw [(hsel'_B_r c₀ hc₀).1] at hne
    cases h : ctx.P.isA x' <;> simp_all
  have hx'_ne_y : x' ≠ y := fun h0 => by rw [h0, hyB] at hx'A; exact Bool.false_ne_true hx'A
  have hpendant := fork_pendant_bound ctx inp (φ ∘ χ) (hφ.comp hχ)
    (fun j => modLabelKernels (ctx.H (φ (χ j))) (ctx.S (φ (χ j))) ctx.P y hy2)
    (fun j => modLabelKernels_isValid (ctx.H (φ (χ j))) (ctx.S (φ (χ j))) ctx.P ctx.flip ctx.r_le_q y hy2)
    (Ω_c.subseq χ) (fun j => projNew (χ j)) (fun j => hprojNew_marg (χ j))
    u_F x' hx'F hx'A
    (fun j => by unfold modLabelKernels; exact Function.update_of_ne hx'_ne_y _ _)
    I_sel' (fun v hv => (ctx.P.mem_nbrs_iff x' v).mpr
      ((ctx.P.mem_children_iff ctx.origin x' v).mp (Finset.mem_sdiff.mp hv).1).1)
    ⟨c₀, hc₀⟩ E_p hEp_pos'
    (hEp_diff x' (ctx.P.connComp_subset huU_p hx'Vp))
    (fun v hv j => g_plus j ⟨v, hdecomp.1 v hv⟩)
    (fun v hv j ω h => h.2 ⟨v, hdecomp.1 v hv⟩)
  have hr_x'1 : ctx.P.r x' = 1 := by have := ctx.P.r_pos x'; omega
  have hm'_eq2 : I_sel'.card = 2 := by omega
  have hx'_notJ : x' ∉ ctx.P.downSubtree ctx.origin y := by
    intro hx'J
    have hmem : x' ∈ (ctx.P.downSubtree ctx.origin y).filter (fun z => ctx.P.r z = 1) :=
      Finset.mem_filter.mpr ⟨hx'J, hr_x'1⟩
    have hpos : 0 < n1Count ctx.P.r (ctx.P.downSubtree ctx.origin y) := Finset.card_pos.mpr ⟨x', hmem⟩
    omega
  obtain ⟨hy_not_x', hpar_ne_y⟩ := ctx.P.notMem_downSubtree_and_parent_ne hx'F hx'_ne hy_ch hx'_notJ
  obtain ⟨ψ_f, fk', G_0', C_tot', _, hfk'_x, hfk'_sel, _, _, hG0'_pos, hw_ch_pos', hG0'_props, _⟩ :=
    fork_fix_branches_and_reinsert ctx inp (φ ∘ χ) (hφ.comp hχ)
      (fun j => modLabelKernels (ctx.H (φ (χ j))) (ctx.S (φ (χ j))) ctx.P y hy2)
      (fun j => modLabelKernels_isValid (ctx.H (φ (χ j))) (ctx.S (φ (χ j))) ctx.P ctx.flip ctx.r_le_q y hy2)
      (Ω_c.subseq χ) (fun j => projNew (χ j)) (fun j => projOld (χ j))
      (fun j => hprojNew_marg (χ j)) (fun j => hprojOld_marg (χ j))
      u_F S_plus huF_notS x' hx'Vp hx'A (by dsimp only [I_sel', V_p, U_p] at hm'_ge2; omega)
      (by dsimp only [I_sel', V_p, U_p] at hm'_eq2; rw [he'_zero]; omega)
      (by dsimp only [I_sel', V_p, U_p] at hm'_ge2; rw [he'_zero]; omega)
      (fun j z hz => by
        have hzy : z ≠ y := fun h0 => hy_not_x' (h0 ▸ hz)
        unfold modLabelKernels; exact Function.update_of_ne hzy _ _)
      (fun _ j => by unfold modLabelKernels; exact Function.update_of_ne hpar_ne_y _ _)
      (fun _ _ => rfl)
      (fun j ω z hz => by
        have hzy : z ≠ y := fun h0 => hy_not_x' (h0 ▸ hz)
        exact (Function.update_of_ne hzy _ _).symm)
      (fun _ j ω => (Function.update_of_ne hpar_ne_y _ _).symm)
      g_plus E_p hEp_pos'
      (fun j ω h => hE_old_rank (χ j) _ h.1.1)
      (fun _ _ h => not_not.mp h.1.2)
      (fun _ _ h => h.2)
      hEp_diff hIH
  obtain ⟨ω₀, hω₀⟩ := exists_mem_of_positiveEvent hG0'_pos 0
  obtain ⟨_, _, _, _, hh_pos, _, hR_pos, hitem1⟩ := hG0'_props 0 ω₀ hω₀
  have hfk'_m2 : fk'.m = 2 := by
    have h1 := Fintype.card_congr fk'.sel
    rw [Fintype.card_fin, Fintype.card_coe, hfk'_sel] at h1
    dsimp only [I_sel', V_p, U_p] at hm'_eq2
    omega
  exact contradiction_q3_m2 ctx hq3 fk' hfk'_m2
    (fun i => (hsel'_B_r (fk'.sel i).1 ((Finset.ext_iff.mp hfk'_sel _).mp (fk'.sel i).2)).2)
    hh_pos
    (fun i => hw_ch_pos' (fk'.sel i).1 (by have h := fk'.sel_mem_children i; rwa [hfk'_x] at h))
    (fun L hL => hw_ch_pos' L (by
      rw [← hfk'_x, ← fk'.hunion]
      rcases Finset.mem_union.mp hL with ho | hk
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ ho)
      · exact Finset.mem_union_right _ hk))
    hitem1 hR_pos

end Sec8_3_And_ForkOrchestration

/-! ## Section 9: Main Induction (Lemma 8) and Terminal Contradiction at `F = I` (`q ≥ 3`) -/

section Sec9_MainTheorems

private lemma marginal_id_eq {α : Type*} [Fintype α] (p : α → ℝ) :
    marginal p (fun a => a) = p := by
  classical
  funext a
  unfold marginal
  rw [Finset.sum_eq_single a (fun b _ hne => by simp [hne]) (fun h => (h (Finset.mem_univ _)).elim)]
  simp

/-- Unified induction step (`powers.tex`, §§6.2–8.4): given a positive rank/sorting event `E` on
`F = P.downSubtree origin u_F` (contained in the counterexample set when `u_F ≠ origin`) and
`LikBoundHolds` on all strict descendants of `u_F`, derives `False` across all regimes
(`q ≥ 4`, `q = 3 ∧ m = 2`, `q = 3 ∧ m = 1 ∧ N_1(J) = 0`, and `q = 3 ∧ m = 1 ∧ N_1(J) ≥ 1`). -/
theorem fork_setup_and_contradiction (ctx : InductionContext) (inp : InductionInputs ctx)
    (u_F : ctx.I) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (E : ∀ j, (ctx.stdExpSeq.subseq φ).Ω j → Prop)
    (hE_pos : PositiveEvent (ctx.stdExpSeq.subseq φ) E)
    (hE_rank : ∀ j ω, E j ω → inp.rankSortEvent (φ j) ω)
    (hIH : ∀ z ∈ (ctx.P.downSubtree ctx.origin u_F).erase u_F, LikBoundHolds ctx inp z)
    (hE_bad : u_F ≠ ctx.origin → ∀ j ω, E j ω →
      ((j : ℝ) + 1) *
        (((ctx.H (φ j)).M ctx.lam)⁻¹ *
          (ctx.H (φ j)).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin u_F)) *
          (inp.tau (φ j) ω.1) ^ (-ctx.P.betaSet ctx.q
            (slopeH (ctx.H (φ j)).p (inp.tau (φ j) ω.1)) ctx.lam
            (ctx.P.downSubtree ctx.origin u_F))) <
        ctx.stdLikRatio (φ j) u_F ω) :
    False := by
  classical
  -- Step 1: By §6.2 (`first_image_must_be_diffuse`), `X_{u_F}` is diffuse given `W`.
  have hdiff_uF : IsDiffuse (ctx.stdExpSeq.subseq φ) E
      (fun _ ω => ω.1 u_F) (fun j ω => ctx.subtreeRecordOf u_F (φ j) ω) :=
    first_image_must_be_diffuse ctx inp u_F φ hφ E hE_rank
      (fun c hc => hIH c (downSubtree_child_mem_erase ctx.P (ctx.P.self_mem_downSubtree ctx.origin u_F) hc))
      hE_bad
  -- Step 2: Impose `AllDistinct` (`o(1)` loss) and extract maximal jointly predicted `S_pred ⊆ F`.
  obtain ⟨j_d, hEd_pos⟩ := hE_pos.inter_compl_tendsto_zero (inp.distinct_std.comp hφ.tendsto_atTop)
  have : ∀ j, Nonempty (Fin (ctx.n (φ (j + j_d)))) := fun j => ⟨⟨0, (ctx.H _).n_pos⟩⟩
  obtain ⟨S_pred, ψ_m, g_S, hSF, hψ_m, hEm_pos, hEm_diff⟩ :=
    exists_maximal_predicted_set_ind (S := (ctx.stdExpSeq.subseq φ).subseq (fun j => j + j_d))
      (ctx.P.downSubtree ctx.origin u_F)
      (fun j ω => E (j + j_d) ω ∧ ¬¬AllDistinct ω.1 ω.2)
      hEd_pos
      (fun _ ω => ω.1)
      (fun j ω => ctx.subtreeRecordOf u_F (φ (j + j_d)) ω)
  let χ_idx : ℕ → ℕ := fun j => ψ_m j + j_d
  have hχ_idx : StrictMono χ_idx := fun a b hab => Nat.add_lt_add_right (hψ_m hab) j_d
  let φ_m : ℕ → ℕ := φ ∘ χ_idx
  have hφ_m : StrictMono φ_m := hφ.comp hχ_idx
  let E_m : ∀ j, (ctx.stdExpSeq.subseq φ_m).Ω j → Prop := fun j ω =>
    (E (χ_idx j) ω ∧ ¬¬AllDistinct ω.1 ω.2) ∧
    ∀ z : S_pred, ω.1 z.1 = g_S j z (ctx.subtreeRecordOf u_F (φ_m j) ω)
  have hEm_pos' : PositiveEvent (ctx.stdExpSeq.subseq φ_m) E_m := hEm_pos
  have hEm_diff' : ∀ z ∈ ctx.P.downSubtree ctx.origin u_F \ S_pred,
      IsDiffuse (ctx.stdExpSeq.subseq φ_m) E_m (fun _ ω => ω.1 z)
        (fun j ω => ctx.subtreeRecordOf u_F (φ_m j) ω) := hEm_diff
  -- Step 3: `u_F ∉ S_pred` because `X_{u_F}` is diffuse given `W`.
  have huF_notS : u_F ∉ S_pred := fun huS =>
    not_isDiffuse_of_predicted_on_positiveEvent hEm_pos' (fun j => g_S j ⟨u_F, huS⟩)
      (fun _ _ h => h.2 ⟨u_F, huS⟩) ((hdiff_uF.subseq hχ_idx).mono_event (fun _ _ h => h.1.1))
  -- Step 4: Registration on `V = P.connComp (F \ S_pred) u_F` yields a fork `x ∈ V`.
  set U := ctx.P.downSubtree ctx.origin u_F \ S_pred
  set V := ctx.P.connComp U u_F
  have huU : u_F ∈ U := Finset.mem_sdiff.mpr ⟨ctx.P.self_mem_downSubtree ctx.origin u_F, huF_notS⟩
  obtain ⟨x, hxV, hx_deg⟩ := exists_fork_of_maximal_predicted_set ctx inp φ_m hφ_m
    (fun j => stdLabelKernel (ctx.H (φ_m j)) (ctx.S (φ_m j)) ctx.P)
    (fun j => stdLabelKernel_isValid (ctx.H (φ_m j)) (ctx.S (φ_m j)) ctx.P ctx.flip ctx.r_le_q)
    (ctx.stdExpSeq.subseq φ_m) (fun _ ω => ω) (fun j => marginal_id_eq _)
    u_F S_pred hSF huF_notS g_S E_m hEm_pos'
    (fun _ _ h => not_not.mp h.1.2) (fun _ _ h => h.2) hEm_diff'
  have hxF : x ∈ ctx.P.downSubtree ctx.origin u_F :=
    (Finset.mem_sdiff.mp (ctx.P.connComp_subset huU hxV)).1
  have hdecomp := fork_ext_nbrs_decomp ctx.P ctx.origin u_F huU hxV
  set I_sel : Finset ctx.I := ctx.P.children ctx.origin x \ V
  set e_val : ℕ := if x = u_F ∧ u_F ≠ ctx.origin then 1 else 0
  have he_le1 : e_val ≤ 1 := by dsimp only [e_val]; split_ifs <;> omega
  have hfork_ge : 2 ≤ I_sel.card + e_val := by
    have h1 := hdecomp.2.1; dsimp only [I_sel, V, U, e_val] at *; omega
  have hm_pos : 1 ≤ I_sel.card := by omega
  -- Step 5: Shared Core A on every `c ∈ I_sel` ⇒ `c ∈ B, r_c ≤ 2`, hence `x ∈ A`.
  have hsel_B_r : ∀ c ∈ I_sel, ctx.P.isA c = false ∧ ctx.P.r c ≤ 2 := by
    intro c hc
    have hc_ch : c ∈ ctx.P.children ctx.origin x := (Finset.mem_sdiff.mp hc).1
    have hc_S : c ∈ S_pred := hdecomp.1 c hc
    exact fork_child_must_be_B_le_2 ctx inp φ_m hφ_m
      (fun j => stdLabelKernel (ctx.H (φ_m j)) (ctx.S (φ_m j)) ctx.P)
      (fun j => stdLabelKernel_isValid (ctx.H (φ_m j)) (ctx.S (φ_m j)) ctx.P ctx.flip ctx.r_le_q)
      (ctx.stdExpSeq.subseq φ_m) (fun _ ω => ω) (fun j => marginal_id_eq _)
      u_F x c hxF hc_ch (fun _ _ _ => rfl)
      (fun j ω => inp.tau (φ_m j) ω.1) E_m hEm_pos'
      (fun j ω h => (inp.tau_bounds (φ_m j) ω (hE_rank (χ_idx j) ω h.1.1)).1)
      (fun j ω h hA hlt => inp.rank_A_low (φ_m j) ω (hE_rank (χ_idx j) ω h.1.1) c hA hlt)
      (fun c' hc' =>
        ((hIH c' (downSubtree_desc_mem_erase ctx.P hxF
          (downSubtree_child_mem_erase ctx.P
            ((ctx.P.downSubtree_child_ssubset hc_ch).subset (ctx.P.self_mem_downSubtree ctx.origin c)) hc'))).subseq hφ_m).mono_event
          (fun j ω h => hE_rank (χ_idx j) ω h.1.1))
      (hEm_diff' x (ctx.P.connComp_subset huU hxV))
      (fun j => g_S j ⟨c, hc_S⟩) (fun _ _ h => h.2 ⟨c, hc_S⟩)
  obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp (by omega : 0 < I_sel.card)
  have hxA : ctx.P.isA x = true := by
    have hadj := ((ctx.P.mem_children_iff ctx.origin x c₀).mp (Finset.mem_sdiff.mp hc₀).1).1
    have hne := ctx.P.proper hadj
    rw [(hsel_B_r c₀ hc₀).1] at hne
    cases h : ctx.P.isA x <;> simp_all
  -- Step 6: Shared Core B on `N_pred = P.nbrs x \ V` ⇒ `r_x < q` and `r_x + e + m ≤ q`.
  set N_pred : Finset ctx.I := ctx.P.nbrs x \ V
  have hN_ne : N_pred.Nonempty := Finset.card_pos.mp (by omega)
  have hN_pred_fn : ∃ g_N : ∀ v ∈ N_pred, ∀ j, ctx.SubtreeRecord u_F (φ_m j) → Fin (ctx.n (φ_m j)),
      ∀ v (hv : v ∈ N_pred) j ω, E_m j ω →
        ω.1 v = g_N v hv j (ctx.subtreeRecordOf u_F (φ_m j) ω) := by
    refine ⟨fun v hv j rec =>
      if hvs : v ∈ I_sel then g_S j ⟨v, hdecomp.1 v hvs⟩ rec
      else rec.1.getD ⟨0, (ctx.H (φ_m j)).n_pos⟩,
      fun v hv j ω hEm => ?_⟩
    by_cases hvs : v ∈ I_sel
    · simp only [hvs, ↓reduceDIte]
      exact hEm.2 ⟨v, hdecomp.1 v hvs⟩
    · simp only [hvs, ↓reduceDIte]
      by_cases he : x = u_F ∧ u_F ≠ ctx.origin
      · have hmem : v ∈ insert (ctx.P.parent ctx.origin u_F) I_sel := by
          dsimp only [N_pred, I_sel, V, U] at hv ⊢
          rwa [(hdecomp.2.2.1 he).1] at hv
        rcases Finset.mem_insert.mp hmem with rfl | hvc
        · unfold InductionContext.subtreeRecordOf; simp [he.2]
        · exact (hvs hvc).elim
      · have hmem : v ∈ I_sel := by
          dsimp only [N_pred, I_sel, V, U] at hv ⊢
          rwa [hdecomp.2.2.2 he] at hv
        exact (hvs hmem).elim
  obtain ⟨g_N, hg_N⟩ := hN_pred_fn
  have hpendant := fork_pendant_bound ctx inp φ_m hφ_m
    (fun j => stdLabelKernel (ctx.H (φ_m j)) (ctx.S (φ_m j)) ctx.P)
    (fun j => stdLabelKernel_isValid (ctx.H (φ_m j)) (ctx.S (φ_m j)) ctx.P ctx.flip ctx.r_le_q)
    (ctx.stdExpSeq.subseq φ_m) (fun _ ω => ω) (fun j => marginal_id_eq _)
    u_F x hxF hxA (fun _ => rfl) N_pred Finset.sdiff_subset hN_ne E_m hEm_pos'
    (hEm_diff' x (ctx.P.connComp_subset huU hxV)) g_N hg_N
  have hfork_le : ctx.P.r x + e_val + I_sel.card ≤ ctx.q := by
    have h1 := hpendant.2; have h2 := hdecomp.2.1
    dsimp only [N_pred, I_sel, V, U, e_val] at h1 ⊢
    omega
  -- Step 7: Handle §8.3 (`q = 3, m = 1, N_1(J) = 0`) BEFORE branch-fixing so `E_m` preserves full diffuseness!
  by_cases h83 : ctx.q = 3 ∧ I_sel.card = 1 ∧ n1Count ctx.P.r (ctx.P.downSubtree ctx.origin c₀) = 0
  · rcases h83 with ⟨hq3, hm1, hN1_zero⟩
    have he1 : e_val = 1 := by omega
    have hxe : x = u_F ∧ u_F ≠ ctx.origin := by
      dsimp only [e_val] at he1; by_cases h : x = u_F ∧ u_F ≠ ctx.origin <;> simp [h] at he1; exact h
    have hIsel_sing : I_sel = {c₀} := Finset.card_eq_one.mp hm1 |>.elim fun y hy => by
      have hcy : c₀ = y := Finset.mem_singleton.mp (hy ▸ hc₀)
      rwa [hcy]
    have hc₀_ch : c₀ ∈ ctx.P.children ctx.origin u_F := hxe.1 ▸ (Finset.mem_sdiff.mp hc₀).1
    have hc₀_S : c₀ ∈ S_pred := hdecomp.1 c₀ hc₀
    exact contradiction_q3_m1_n1_zero ctx inp hq3 hc₀_ch (hsel_B_r c₀ hc₀).1 (hsel_B_r c₀ hc₀).2
      hN1_zero φ_m hφ_m E_m hEm_pos' (fun j ω h => hE_rank (χ_idx j) ω h.1.1)
      (fun j => g_S j ⟨c₀, hc₀_S⟩) (fun _ _ h => h.2 ⟨c₀, hc₀_S⟩)
      (hEm_diff' u_F huU)
      (fun c hc hc_ne => by
        have hc_not_sel : c ∉ I_sel := by rw [hIsel_sing]; exact Finset.notMem_singleton.mpr hc_ne
        have hcV : c ∈ V := by
          by_contra hnotV
          exact hc_not_sel (Finset.mem_sdiff.mpr ⟨hxe.1.symm ▸ hc, hnotV⟩)
        exact hEm_diff' c (ctx.P.connComp_subset huU hcV))
      hIH
  -- Step 8: Run Shared Branch-Fixing + Shared Core C (`fork_fix_branches_and_reinsert`) and close all remaining cases!
  obtain ⟨ψ_f, fk, G_0, C_tot, hψ_f, hfk_x, hfk_sel, hkom_q4, hC_tot, hG0_pos, hw_ch_pos, hG0_props, hq3_m1_bound⟩ :=
    fork_fix_branches_and_reinsert ctx inp φ_m hφ_m
      (fun j => stdLabelKernel (ctx.H (φ_m j)) (ctx.S (φ_m j)) ctx.P)
      (fun j => stdLabelKernel_isValid (ctx.H (φ_m j)) (ctx.S (φ_m j)) ctx.P ctx.flip ctx.r_le_q)
      (ctx.stdExpSeq.subseq φ_m) (fun _ ω => ω) (fun _ ω => ω)
      (fun j => marginal_id_eq _) (fun j => marginal_id_eq _)
      u_F S_pred huF_notS x hxV hxA hm_pos hfork_le hfork_ge
      (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)
      g_S E_m hEm_pos' (fun j ω h => hE_rank (χ_idx j) ω h.1.1)
      (fun _ _ h => not_not.mp h.1.2) (fun _ _ h => h.2) hEm_diff' hIH
  have hfk_m_eq : fk.m = I_sel.card := by
    have h1 := Fintype.card_congr fk.sel
    rw [Fintype.card_fin, Fintype.card_coe, hfk_sel] at h1
    exact h1
  by_cases hq4 : 4 ≤ ctx.q
  · -- §7 (`q ≥ 4`): `contradiction_high_density`.
    obtain ⟨ω₀, hω₀⟩ := exists_mem_of_positiveEvent hG0_pos 0
    obtain ⟨_, _, _, _, hh_pos, hh_le, hR_pos, hitem1⟩ := hG0_props 0 ω₀ hω₀
    exact contradiction_high_density ctx hq4 fk (hkom_q4 (by omega))
      (fun i => (hsel_B_r (fk.sel i).1 ((Finset.ext_iff.mp hfk_sel _).mp (fk.sel i).2)).2)
      hh_pos hh_le
      (fun i => hw_ch_pos (fk.sel i).1 (by have h := fk.sel_mem_children i; rwa [hfk_x] at h))
      (fun i => hw_ch_pos (fk.kd i).1 (by have h := fk.kd_mem_children i; rwa [hfk_x] at h))
      (fun i => hitem1 (fk.kd i).1 (Finset.mem_union_right _ (fk.kd i).2))
      hR_pos
  · -- `q = 3`: split `fk.m = 2` (§8.2) vs `fk.m = 1, fk.e = 1, N_1(J) ≥ 1` (§8.4).
    have hq3 : ctx.q = 3 := by have := ctx.three_le_q; omega
    by_cases hm2 : fk.m = 2
    · obtain ⟨ω₀, hω₀⟩ := exists_mem_of_positiveEvent hG0_pos 0
      obtain ⟨_, _, _, _, hh_pos, _, hR_pos, hitem1⟩ := hG0_props 0 ω₀ hω₀
      exact contradiction_q3_m2 ctx hq3 fk hm2
        (fun i => (hsel_B_r (fk.sel i).1 ((Finset.ext_iff.mp hfk_sel _).mp (fk.sel i).2)).2)
        hh_pos
        (fun i => hw_ch_pos (fk.sel i).1 (by have h := fk.sel_mem_children i; rwa [hfk_x] at h))
        (fun L hL => hw_ch_pos L (by
          rw [← hfk_x, ← fk.hunion]
          rcases Finset.mem_union.mp hL with ho | hk
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ ho)
          · exact Finset.mem_union_right _ hk))
        hitem1 hR_pos
    · have hm1 : fk.m = 1 := by
        have h1 := ctx.P.r_pos fk.x; have h2 := fk.hfork_le; have h3 := fk.hfork_ge
        have h4 := fk.e_le_one; unfold ForkData.e at h4; omega
      have he1 : fk.e = 1 := by
        have h3 := fk.hfork_ge; have h4 := fk.e_le_one; unfold ForkData.e at h4 ⊢; omega
      have ⟨hxu, huo⟩ := fk.parent_eq_of_e he1
      have hsel0_eq : (fk.sel ⟨0, by omega⟩).1 = c₀ := by
        have hmem : (fk.sel ⟨0, by omega⟩).1 ∈ I_sel :=
          (Finset.ext_iff.mp hfk_sel _).mp (fk.sel ⟨0, by omega⟩).2
        have hsing : I_sel = {c₀} := Finset.card_eq_one.mp (by rw [← hfk_m_eq]; exact hm1) |>.elim fun y hy => by
          have hcy : c₀ = y := Finset.mem_singleton.mp (hy ▸ hc₀)
          rwa [hcy]
        exact Finset.mem_singleton.mp (hsing ▸ hmem)
      have hn1_pos : 1 ≤ n1Count ctx.P.r (ctx.P.downSubtree ctx.origin (fk.sel ⟨0, by omega⟩).1) := by
        rw [hsel0_eq]
        by_contra hlt
        exact h83 ⟨hq3, by rw [← hfk_m_eq]; exact hm1, by omega⟩
      obtain ⟨ρ_lab, hρ_prob, htot_bound⟩ := hq3_m1_bound hq3 hm1 he1
      exact contradiction_q3_m1_n1_pos ctx inp hq3 huo fk hm1 he1 hn1_pos (φ_m ∘ ψ_f)
        G_0 hG0_pos C_tot hC_tot ρ_lab hρ_prob
        (hw_ch_pos (fk.sel ⟨0, by omega⟩).1 (by have h := fk.sel_mem_children ⟨0, by omega⟩; rwa [hfk_x] at h))
        (fun L hL => hw_ch_pos L (by
          rw [← hfk_x, ← fk.hunion]
          rcases Finset.mem_union.mp hL with ho | hk
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ ho)
          · exact Finset.mem_union_right _ hk))
        (fun j ω hG0 => by
          obtain ⟨hEmω, hlaw, hp1, hM1, hh_pos, _, hR_pos, hitem1⟩ := hG0_props j ω hG0
          exact ⟨hE_rank (χ_idx (ψ_f j)) ω hEmω.1.1, hlaw, hp1, hM1, hh_pos, hR_pos, hitem1⟩)
        htot_bound
        (fun j ω hG0 => by
          have hEmω := (hG0_props j ω hG0).1
          have hbad := hE_bad huo (χ_idx (ψ_f j)) ω hEmω.1.1
          have hj_le : j ≤ χ_idx (ψ_f j) := le_trans (hψ_f.id_le j) (hχ_idx.id_le (ψ_f j))
          have hj_cast : (j : ℝ) + 1 ≤ ((χ_idx (ψ_f j) : ℕ) : ℝ) + 1 := by
            have : (j : ℝ) ≤ ((χ_idx (ψ_f j) : ℕ) : ℝ) := by exact_mod_cast hj_le
            linarith
          have hterm_nn : 0 ≤ ((ctx.H (φ_m (ψ_f j))).M ctx.lam)⁻¹ *
              (ctx.H (φ_m (ψ_f j))).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin u_F)) *
              (inp.tau (φ_m (ψ_f j)) ω.1) ^ (-ctx.P.betaSet ctx.q
                (slopeH (ctx.H (φ_m (ψ_f j))).p (inp.tau (φ_m (ψ_f j)) ω.1)) ctx.lam
                (ctx.P.downSubtree ctx.origin u_F)) :=
            mul_nonneg (mul_nonneg
              (inv_nonneg.mpr (le_trans zero_le_one (hG0_props j ω hG0).2.2.2.1))
              (Real.rpow_nonneg (le_of_lt (ctx.H _).p_pos) _))
              (Real.rpow_nonneg (le_trans zero_le_one
                (inp.tau_bounds (φ_m (ψ_f j)) ω (hE_rank (χ_idx (ψ_f j)) ω hEmω.1.1)).1) _)
          exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hj_cast hterm_nn) hbad)

/-- **Lemma 8 (Likelihood bound, `powers.tex`, §6–§8):**
For every proper downward subtree `F = P.downSubtree origin u` (`u ≠ origin`), on `rankSortEvent`,
the likelihood ratio satisfies
`R_F(c, W_F) ≲ M⁻¹ · p^{-w(F)} · τ^{-β(F)}`
outside arbitrarily small fixed probability loss. Proved by strong induction on `|F|`. -/
theorem lemma_likelihood_bound (ctx : InductionContext) (inp : InductionInputs ctx)
    (u : ctx.I) (hu : u ≠ ctx.origin) :
    LikBoundHolds ctx inp u := by
  suffices h : ∀ k : ℕ, ∀ v : ctx.I, v ≠ ctx.origin →
      (ctx.P.downSubtree ctx.origin v).card ≤ k → LikBoundHolds ctx inp v from
    h _ u hu le_rfl
  intro k
  induction k with
  | zero =>
    intro v _ hcard
    exact (Nat.not_lt_zero _
      (lt_of_lt_of_le (Finset.card_pos.mpr (ctx.P.downSubtree_nonempty ctx.origin v)) hcard)).elim
  | succ k ih =>
    intro v hvo hcard
    have hIH : ∀ z ∈ (ctx.P.downSubtree ctx.origin v).erase v, LikBoundHolds ctx inp z := by
      intro z hz
      rcases Finset.mem_erase.mp hz with ⟨hzv, hzF⟩
      have hzo : z ≠ ctx.origin := by
        intro h0; subst h0
        have hd := (ctx.P.mem_downSubtree_iff ctx.origin v ctx.origin).mp hzF
        unfold ConnectedPiece.IsDescendant at hd
        rw [SimpleGraph.dist_self] at hd
        exact hvo ((ctx.P.dist_eq_zero_iff ctx.origin v).mp (by omega)).symm
      have hss : ctx.P.downSubtree ctx.origin z ⊂ ctx.P.downSubtree ctx.origin v := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨downSubtree_subset_of_mem ctx.P hzF, fun heq => ?_⟩
        have hvz : v ∈ ctx.P.downSubtree ctx.origin z := heq ▸ ctx.P.self_mem_downSubtree ctx.origin v
        have h1 := (ctx.P.mem_downSubtree_iff ctx.origin v z).mp hzF
        have h2 := (ctx.P.mem_downSubtree_iff ctx.origin z v).mp hvz
        unfold ConnectedPiece.IsDescendant at h1 h2
        exact hzv ((ctx.P.dist_eq_zero_iff v z).mp (by omega)).symm
      exact ih z hzo (by have := Finset.card_lt_card hss; omega)
    by_contra hnot
    obtain ⟨η₀, φ, hη₀, hφ, hbound⟩ := not_arbitrarilySmallLoss_exists_subseq hnot
    exact fork_setup_and_contradiction ctx inp v φ hφ
      (fun j ω => inp.rankSortEvent (φ j) ω ∧
        ((j : ℝ) + 1) * (((ctx.H (φ j)).M ctx.lam)⁻¹ *
          (ctx.H (φ j)).p ^ (-ctx.P.wSet ctx.lam (ctx.P.downSubtree ctx.origin v)) *
          (inp.tau (φ j) ω.1) ^ (-ctx.P.betaSet ctx.q
            (slopeH (ctx.H (φ j)).p (inp.tau (φ j) ω.1)) ctx.lam
            (ctx.P.downSubtree ctx.origin v))) < ctx.stdLikRatio (φ j) v ω)
      ⟨η₀, hη₀, hbound⟩
      (fun _ _ h => h.1)
      hIH
      (fun _ _ _ h => h.2)

/-- **Terminal step at `F = I` (`powers.tex`, §§6–8):**
Applying the induction step to the full piece `F = P.downSubtree origin origin = I` using
`lemma_likelihood_bound` on all strict descendants `z ≠ origin` yields a contradiction, ruling out
any minimal counterexample with `q = ⌊λ⌋ ≥ 3`. -/
theorem no_minimal_counterexample_q_ge_3 (ctx : InductionContext) (inp : InductionInputs ctx) :
    False :=
  fork_setup_and_contradiction ctx inp ctx.origin id strictMono_id
    inp.rankSortEvent inp.rankSort_positive (fun _ _ h => h)
    (fun z hz => lemma_likelihood_bound ctx inp z (Finset.mem_erase.mp hz).1)
    (fun hne => (hne rfl).elim)

end Sec9_MainTheorems

end BalancedTreePowers
