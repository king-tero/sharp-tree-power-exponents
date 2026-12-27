import BalancedTreePowers.Defs
import BalancedTreePowers.Prob
import BalancedTreePowers.Numerical
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Interval

/-!
# Shared Tree-Walk, Pruned-Host, Score-System, and Rank/Sorting Interface

Frozen shared interface for Sections 2–8 and Appendix A of *One root neighbour suffices for
powers of balanced trees* (`powers.tex`), built on `Defs`, `Prob`, and `Numerical`:

1. `ConnectedPiece`: connected interior tree `I`, root-leaf counts `r : I → ℕ` (`r_z ≥ 1`),
   vertex weights `w_z = 1 + r_z - λ`, subset weights `w(J)`, balance condition `eq:bal`,
   class bipartition `A`/`B`, local/subtree gains `b_z`, `b(F)`, `β(F)`, and rooted
   parent/child/downward-subtree traversal from a chosen origin.
2. `PrunedHost`: bipartite spanning subgraph `H ⊆ G` on `Fin n` with degree bounds
   `c_lo * d ≤ d_H(v) ≤ c_hi * d` on nonzero-degree vertices, `p = d / n`, `M = n * p^λ`,
   stationary class law `ν(v) = d_H(v) / e(H)`, uniform transition `P(x, v)`, exact
   reversibility `ν(x) P(x, v) = ν(v) P(v, x)`, stationary tree walk `walkLaw` with exact
   rerooting invariance (`walkLaw_reroot`), probability/marginal lemmas (`walkLaw_isProb`,
   `walkLaw_marginal`, `walkLaw_marginal_ancestorClosed`), and two-step escape predicate.
3. `ScoreSystem`, `LabelLaw`, and Section 4 rank/sorting primitives: distinct neighbour
   lists, coverage `W_μ(x)`, scores `D_j(x)`, `Δ(x)`, `S(x)`, `T(u) = max 2 (Δ u)`,
   `eq:delta`, ordinary label and conditioned-list kernels with proven `eq:label` bounds,
   threshold slope `h = log τ / log(1/p)`, rank interval `InRankInterval`, and Section 4.1
   branch likelihood / log-slope functions `σ_1`, `r_o`, `R_o`, `ℓ_o` with their exact
   normalization and log-power bounds.
-/

namespace BalancedTreePowers

open Finset SimpleGraph

/-! ## 1. Connected Interior Piece and Rooted Tree Traversal -/

/-- A connected interior tree `I` after Section 2.1 reduction: each position `z ∈ I` carries
`r z ≥ 1` distinct root leaves and a proper 2-coloring `isA : I → Bool` (`true` = class `A`,
`false` = class `B`). -/
structure ConnectedPiece (I : Type*) [Fintype I] [DecidableEq I] where
  tree : SimpleGraph I
  isTree : tree.IsTree
  r : I → ℕ
  r_pos : ∀ z : I, 1 ≤ r z
  isA : I → Bool
  proper : ∀ ⦃u v : I⦄, tree.Adj u v → isA u ≠ isA v

namespace ConnectedPiece

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A subset `J ⊆ I` is connected in `P.tree` (nonempty with connected induced subgraph). -/
def IsConnectedSub (P : ConnectedPiece I) (J : Finset I) : Prop :=
  J.Nonempty ∧ (P.tree.induce (J : Set I)).Connected

/-- Local vertex weight `w_z = 1 + r_z - λ` (`powers.tex`, Section 2.1). -/
noncomputable def wVert (P : ConnectedPiece I) (lam : ℝ) (z : I) : ℝ :=
  1 + (P.r z : ℝ) - lam

/-- Subset weight `w(J) = ∑_{z ∈ J} (1 + r_z - λ)` (`powers.tex`, Section 2.1). -/
noncomputable def wSet (P : ConnectedPiece I) (lam : ℝ) (J : Finset I) : ℝ :=
  treeWeight lam P.r J

/-- Connected balance condition `eq:bal`: `w(J) ≤ 1` for every nonempty connected `J ⊆ I`. -/
def SatisfiesBal (P : ConnectedPiece I) (lam : ℝ) : Prop :=
  ∀ J : Finset I, P.IsConnectedSub J → P.wSet lam J ≤ 1

/-- Local conditioned-list gain `b_z` from Section 4. -/
def bVert (P : ConnectedPiece I) (q : ℕ) (z : I) : ℕ :=
  bVertex q (P.isA z) (P.r z)

/-- Subtree gain sum `b(F) = ∑_{z ∈ F} b_z` from Section 4. -/
def bSet (P : ConnectedPiece I) (q : ℕ) (F : Finset I) : ℕ :=
  bCount q P.isA P.r F

/-- Truncated gain `β(F)` from Section 6. -/
noncomputable def betaSet (P : ConnectedPiece I) (q : ℕ) (h lam : ℝ) (F : Finset I) : ℝ :=
  betaVal q h lam (P.bSet q F)

/-- Count `N_1(F)` of positions in `F` with exactly one root. -/
def n1Set (P : ConnectedPiece I) (F : Finset I) : ℕ :=
  n1Count P.r F

/-- A pendant position (leaf, or sole vertex) of the interior tree `I`. -/
noncomputable def IsPendant (P : ConnectedPiece I) (z : I) : Prop := by
  classical exact P.tree.degree z ≤ 1

lemma singleton_isConnectedSub (P : ConnectedPiece I) (z : I) :
    P.IsConnectedSub ({z} : Finset I) := by
  refine ⟨Finset.singleton_nonempty z, ?_⟩
  have : Nonempty ({z} : Finset I) := ⟨⟨z, Finset.mem_singleton_self z⟩⟩
  refine ⟨fun u v => ?_⟩
  have hu : u.1 = z := by simpa using u.2
  have hv : v.1 = z := by simpa using v.2
  have huv : u = v := Subtype.ext (hu.trans hv.symm)
  subst huv
  exact SimpleGraph.Reachable.refl u

lemma r_le_lam_of_bal (P : ConnectedPiece I) {lam : ℝ} (hbal : P.SatisfiesBal lam) (z : I) :
    (P.r z : ℝ) ≤ lam := by
  have h := hbal {z} (P.singleton_isConnectedSub z)
  simp [wSet, treeWeight] at h
  linarith

lemma r_le_floor_of_bal (P : ConnectedPiece I) {lam : ℝ} (hbal : P.SatisfiesBal lam) (z : I) :
    P.r z ≤ Nat.floor lam := by
  have h0 : 0 ≤ lam := by
    have hr := P.r_le_lam_of_bal hbal z
    have h1 : (1 : ℝ) ≤ (P.r z : ℝ) := by exact_mod_cast P.r_pos z
    linarith
  exact (Nat.le_floor_iff h0).mpr (P.r_le_lam_of_bal hbal z)

/-! ### Rooted Tree Traversal from a Chosen Origin -/

/-- Distance (depth) of `v` from `origin` in the interior tree. -/
noncomputable def depth (P : ConnectedPiece I) (origin v : I) : ℕ :=
  P.tree.dist origin v

/-- `p` is the parent of `c` in the traversal away from `origin`. -/
def IsParent (P : ConnectedPiece I) (origin p c : I) : Prop :=
  P.tree.Adj p c ∧ P.tree.dist origin c = P.tree.dist origin p + 1

lemma path_length_eq_dist (P : ConnectedPiece I) {u v : I}
    (p : P.tree.Walk u v) (hp : p.IsPath) : p.length = P.tree.dist u v := by
  obtain ⟨w, hw⟩ := (P.isTree.connected u v).exists_walk_length_eq_dist
  have hbp : w.bypass.IsPath := w.bypass_isPath
  have heq : p = w.bypass := (P.isTree.existsUnique_path u v).unique hp hbp
  have hle1 : P.tree.dist u v ≤ w.bypass.length := SimpleGraph.dist_le w.bypass
  have hle2 : w.bypass.length ≤ P.tree.dist u v := hw ▸ w.length_bypass_le_length
  rw [heq]
  omega

lemma dist_eq_zero_iff (P : ConnectedPiece I) (u v : I) :
    P.tree.dist u v = 0 ↔ u = v := by
  rw [SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable]
  simp [P.isTree.connected u v]

lemma dist_triangle (P : ConnectedPiece I) (u v w : I) :
    P.tree.dist u w ≤ P.tree.dist u v + P.tree.dist v w :=
  (P.isTree.connected u v).dist_triangle_left w

lemma dist_adj (P : ConnectedPiece I) {u v : I} (h : P.tree.Adj u v) :
    P.tree.dist u v = 1 := by
  have hle : P.tree.dist u v ≤ 1 := SimpleGraph.dist_le (Walk.cons h Walk.nil)
  have hne : P.tree.dist u v ≠ 0 := by
    rw [ne_eq, P.dist_eq_zero_iff]
    exact P.tree.ne_of_adj h
  omega

/-- Every vertex `v ≠ origin` in a tree has a unique parent toward `origin`. -/
theorem existsUnique_parent (P : ConnectedPiece I) (origin : I) {v : I} (hv : v ≠ origin) :
    ∃! p : I, P.IsParent origin p v := by
  obtain ⟨q, hq, _⟩ := P.isTree.existsUnique_path v origin
  have hlen : q.length = P.tree.dist v origin := P.path_length_eq_dist q hq
  have hpos : q.length ≠ 0 := by
    rw [hlen]
    intro h0
    exact hv ((P.dist_eq_zero_iff v origin).mp h0)
  cases q with
  | nil => exact False.elim (hpos rfl)
  | @cons _ p _ hvp rest =>
    have hrest : rest.IsPath := hq.of_cons
    have hrlen : rest.length = P.tree.dist p origin := P.path_length_eq_dist rest hrest
    have hp_is : P.IsParent origin p v := by
      refine ⟨P.tree.symm.symm _ _ hvp, ?_⟩
      rw [P.tree.dist_comm (u := origin) (v := v), P.tree.dist_comm (u := origin) (v := p)]
      simp only [Walk.length_cons] at hlen
      omega
    refine ⟨p, hp_is, ?_⟩
    intro p' hp'
    obtain ⟨q', hq', _⟩ := P.isTree.existsUnique_path p' origin
    have hq'len : q'.length = P.tree.dist p' origin := P.path_length_eq_dist q' hq'
    have hvnot : v ∉ q'.support := by
      intro hmem
      have hdrop := Walk.length_dropUntil_le_length q' hmem
      have hdist_le := SimpleGraph.dist_le (q'.dropUntil v hmem)
      rw [SimpleGraph.dist_comm] at hdist_le
      rw [hq'len, SimpleGraph.dist_comm] at hdrop
      have := hp'.2
      omega
    have hcons_path : (Walk.cons (P.tree.symm.symm _ _ hp'.1) q').IsPath :=
      Walk.IsPath.cons hq' hvnot
    have heq := (P.isTree.existsUnique_path v origin).unique hcons_path hq
    have hsnd := congrArg (fun w => w.getVert 1) heq
    simpa using hsnd

/-- Parent of `v` in the traversal from `origin` (with `parent origin origin = origin`). -/
noncomputable def parent (P : ConnectedPiece I) (origin v : I) : I :=
  if h : v = origin then origin else (P.existsUnique_parent origin h).exists.choose

lemma parent_self (P : ConnectedPiece I) (origin : I) : P.parent origin origin = origin := by
  unfold parent
  simp

lemma isParent_parent (P : ConnectedPiece I) (origin : I) {v : I} (hv : v ≠ origin) :
    P.IsParent origin (P.parent origin v) v := by
  unfold parent
  simp only [hv, ↓reduceDIte]
  exact (P.existsUnique_parent origin hv).exists.choose_spec

lemma eq_parent_of_isParent (P : ConnectedPiece I) {origin p v : I}
    (h : P.IsParent origin p v) : p = P.parent origin v := by
  have hv : v ≠ origin := by
    intro h0
    subst h0
    have h2 := h.2
    rw [SimpleGraph.dist_self] at h2
    omega
  exact (P.existsUnique_parent origin hv).unique h (P.isParent_parent origin hv)

lemma parent_adj (P : ConnectedPiece I) (origin : I) {v : I} (hv : v ≠ origin) :
    P.tree.Adj (P.parent origin v) v :=
  (P.isParent_parent origin hv).1

lemma dist_parent_add_one (P : ConnectedPiece I) (origin : I) {v : I} (hv : v ≠ origin) :
    P.tree.dist origin v = P.tree.dist origin (P.parent origin v) + 1 :=
  (P.isParent_parent origin hv).2

lemma parent_of_adj_origin (P : ConnectedPiece I) {origin v : I} (hadj : P.tree.Adj origin v) :
    P.parent origin v = origin := by
  symm
  apply P.eq_parent_of_isParent
  refine ⟨hadj, ?_⟩
  rw [P.dist_adj hadj, SimpleGraph.dist_self]

/-- Rerooting across a single edge `o₁ ~ o₂` leaves the parent of every vertex `z ∉ {o₁, o₂}`
unchanged. -/
lemma parent_eq_of_adj_origin (P : ConnectedPiece I) {o₁ o₂ z : I}
    (hadj : P.tree.Adj o₁ o₂) (hz1 : z ≠ o₁) (hz2 : z ≠ o₂) :
    P.parent o₁ z = P.parent o₂ z := by
  set p := P.parent o₁ z
  have hp : P.IsParent o₁ p z := P.isParent_parent o₁ hz1
  apply P.eq_parent_of_isParent
  refine ⟨hp.1, ?_⟩
  rcases P.isTree.dist_eq_dist_add_one_of_adj o₂ hp.1 with h1 | h2
  · exfalso
    have ht1 : P.tree.dist o₁ z ≤ 1 + P.tree.dist o₂ z := by
      have := P.dist_triangle o₁ o₂ z
      rwa [P.dist_adj hadj] at this
    have ht2 : P.tree.dist o₂ p ≤ 1 + P.tree.dist o₁ p := by
      have := P.dist_triangle o₂ o₁ p
      rwa [P.dist_adj (P.tree.symm.symm _ _ hadj)] at this
    have hd_eq : P.tree.dist o₁ p = P.tree.dist o₂ z := by
      have hhp := hp.2
      omega
    obtain ⟨q2, hq2, _⟩ := P.isTree.existsUnique_path z o₂
    have hq2len : q2.length = P.tree.dist z o₂ := P.path_length_eq_dist q2 hq2
    have ho1_not : o₁ ∉ q2.support := by
      intro hmem
      have htake := Walk.length_takeUntil_le_length q2 hmem
      have hdle := SimpleGraph.dist_le (q2.takeUntil o₁ hmem)
      rw [P.tree.dist_comm (u := z) (v := o₁)] at hdle
      rw [hq2len, P.tree.dist_comm (u := z) (v := o₂)] at htake
      have hhp := hp.2
      omega
    have hq2_cat : (q2.concat (P.tree.symm.symm _ _ hadj)).IsPath :=
      Walk.IsPath.concat hq2 ho1_not (P.tree.symm.symm _ _ hadj)
    obtain ⟨q1, hq1, _⟩ := P.isTree.existsUnique_path p o₁
    have hq1len : q1.length = P.tree.dist p o₁ := P.path_length_eq_dist q1 hq1
    have hz_not : z ∉ q1.support := by
      intro hmem
      have hdrop := Walk.length_dropUntil_le_length q1 hmem
      have hdle := SimpleGraph.dist_le (q1.dropUntil z hmem)
      rw [P.tree.dist_comm (u := z) (v := o₁)] at hdle
      rw [hq1len, P.tree.dist_comm (u := p) (v := o₁)] at hdrop
      have hhp := hp.2
      omega
    have hq1_cons : (Walk.cons (P.tree.symm.symm _ _ hp.1) q1).IsPath :=
      Walk.IsPath.cons hq1 hz_not
    have heq := (P.isTree.existsUnique_path z o₁).unique hq1_cons hq2_cat
    cases q2 with
    | nil => exact hz2 rfl
    | @cons _ w _ hzw rest =>
      have hsnd := congrArg (fun u => u.getVert 1) heq
      have hpw : p = w := by simpa using hsnd
      have hrest : rest.IsPath := hq2.of_cons
      have hrlen : rest.length = P.tree.dist w o₂ := P.path_length_eq_dist rest hrest
      have hdist_pw : P.tree.dist o₂ p = P.tree.dist w o₂ := by
        rw [hpw, P.tree.dist_comm]
      simp only [Walk.length_cons] at hq2len
      rw [P.tree.dist_comm (u := z) (v := o₂)] at hq2len
      omega
  · exact h2

/-- Children of `p` in the traversal from `origin`. -/
noncomputable def children (P : ConnectedPiece I) (origin p : I) : Finset I := by
  classical exact Finset.univ.filter (fun c => P.IsParent origin p c)

lemma mem_children_iff (P : ConnectedPiece I) (origin p c : I) :
    c ∈ P.children origin p ↔ P.IsParent origin p c := by
  classical simp [children]

/-- `v` is a descendant of `u` (weakly) in the traversal from `origin`, characterized
equivalently by `dist(origin, u) + dist(u, v) = dist(origin, v)`. -/
def IsDescendant (P : ConnectedPiece I) (origin u v : I) : Prop :=
  P.tree.dist origin u + P.tree.dist u v = P.tree.dist origin v

lemma isDescendant_refl (P : ConnectedPiece I) (origin u : I) :
    P.IsDescendant origin u u := by
  simp [IsDescendant]

lemma isDescendant_antisymm (P : ConnectedPiece I) {origin u v : I}
    (h1 : P.IsDescendant origin u v) (h2 : P.IsDescendant origin v u) : u = v := by
  unfold IsDescendant at h1 h2
  have h0 : P.tree.dist u v = 0 := by omega
  exact (P.dist_eq_zero_iff u v).mp h0

lemma isDescendant_trans (P : ConnectedPiece I) {origin u v w : I}
    (h1 : P.IsDescendant origin u v) (h2 : P.IsDescendant origin v w) :
    P.IsDescendant origin u w := by
  unfold IsDescendant at h1 h2 ⊢
  have ht1 := P.dist_triangle origin u w
  have ht2 := P.dist_triangle u v w
  omega

lemma isDescendant_origin (P : ConnectedPiece I) (origin v : I) :
    P.IsDescendant origin origin v := by
  simp [IsDescendant]

lemma isDescendant_of_isParent (P : ConnectedPiece I) {origin p c : I}
    (h : P.IsParent origin p c) : P.IsDescendant origin p c := by
  unfold IsDescendant
  rw [P.dist_adj h.1, h.2]

/-- Downward subtree rooted at `u` in the traversal away from `origin`. -/
noncomputable def downSubtree (P : ConnectedPiece I) (origin u : I) : Finset I := by
  classical exact Finset.univ.filter (fun v => P.IsDescendant origin u v)

lemma mem_downSubtree_iff (P : ConnectedPiece I) (origin u v : I) :
    v ∈ P.downSubtree origin u ↔ P.IsDescendant origin u v := by
  classical simp [downSubtree]

lemma self_mem_downSubtree (P : ConnectedPiece I) (origin u : I) :
    u ∈ P.downSubtree origin u :=
  (P.mem_downSubtree_iff origin u u).mpr (P.isDescendant_refl origin u)

lemma downSubtree_nonempty (P : ConnectedPiece I) (origin u : I) :
    (P.downSubtree origin u).Nonempty :=
  ⟨u, P.self_mem_downSubtree origin u⟩

lemma downSubtree_origin (P : ConnectedPiece I) (origin : I) :
    P.downSubtree origin origin = Finset.univ := by
  ext v
  simp [mem_downSubtree_iff, isDescendant_origin]

lemma downSubtree_child_ssubset (P : ConnectedPiece I) {origin u c : I}
    (hc : c ∈ P.children origin u) :
    P.downSubtree origin c ⊂ P.downSubtree origin u := by
  rw [P.mem_children_iff] at hc
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro v hv
    rw [P.mem_downSubtree_iff] at hv ⊢
    exact P.isDescendant_trans (P.isDescendant_of_isParent hc) hv
  · intro heq
    have hu : u ∈ P.downSubtree origin c := heq ▸ P.self_mem_downSubtree origin u
    rw [P.mem_downSubtree_iff] at hu
    have huc := P.isDescendant_antisymm (P.isDescendant_of_isParent hc) hu
    exact P.tree.ne_of_adj hc.1 huc

lemma card_downSubtree_child_lt (P : ConnectedPiece I) {origin u c : I}
    (hc : c ∈ P.children origin u) :
    (P.downSubtree origin c).card < (P.downSubtree origin u).card :=
  Finset.card_lt_card (P.downSubtree_child_ssubset hc)

/-- Every vertex `v ∈ downSubtree origin u` with `v ≠ u` lies in the downward subtree of a
unique child of `u`. -/
lemma exists_child_of_mem_downSubtree_ne (P : ConnectedPiece I) {origin u v : I}
    (hv : v ∈ P.downSubtree origin u) (hne : v ≠ u) :
    ∃ c ∈ P.children origin u, v ∈ P.downSubtree origin c := by
  rw [P.mem_downSubtree_iff] at hv
  obtain ⟨q, hq, _⟩ := P.isTree.existsUnique_path u v
  have hlen : q.length = P.tree.dist u v := P.path_length_eq_dist q hq
  cases q with
  | nil => exact False.elim (hne rfl)
  | @cons _ c _ huc rest =>
    have hrest : rest.IsPath := hq.of_cons
    have hrlen : rest.length = P.tree.dist c v := P.path_length_eq_dist rest hrest
    simp only [Walk.length_cons] at hlen
    have hdist_c : P.tree.dist origin c = P.tree.dist origin u + 1 := by
      rcases P.isTree.dist_eq_dist_add_one_of_adj origin huc with h1 | h2
      · exfalso
        have htri := P.dist_triangle origin c v
        unfold IsDescendant at hv
        omega
      · exact h2
    have hchild : c ∈ P.children origin u := (P.mem_children_iff origin u c).mpr ⟨huc, hdist_c⟩
    refine ⟨c, hchild, ?_⟩
    rw [P.mem_downSubtree_iff]
    unfold IsDescendant at hv ⊢
    omega

lemma downSubtree_disjoint_children (P : ConnectedPiece I) {origin u c₁ c₂ : I}
    (h1 : c₁ ∈ P.children origin u) (h2 : c₂ ∈ P.children origin u) (hne : c₁ ≠ c₂) :
    Disjoint (P.downSubtree origin c₁) (P.downSubtree origin c₂) := by
  rw [P.mem_children_iff] at h1 h2
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  rw [P.mem_downSubtree_iff] at hv1 hv2
  unfold IsDescendant at hv1 hv2
  obtain ⟨q1, hq1, _⟩ := P.isTree.existsUnique_path c₁ v
  obtain ⟨q2, hq2, _⟩ := P.isTree.existsUnique_path c₂ v
  have hq1len := P.path_length_eq_dist q1 hq1
  have hq2len := P.path_length_eq_dist q2 hq2
  have hu1 : u ∉ q1.support := by
    intro hmem
    have hdrop := Walk.length_dropUntil_le_length q1 hmem
    have hdle := SimpleGraph.dist_le (q1.dropUntil u hmem)
    have htri := P.dist_triangle origin u v
    have hduv : P.tree.dist u v ≤ P.tree.dist u c₁ + P.tree.dist c₁ v := P.dist_triangle u c₁ v
    have hadj1 := P.dist_adj h1.1
    have hd1 := h1.2
    omega
  have hu2 : u ∉ q2.support := by
    intro hmem
    have hdrop := Walk.length_dropUntil_le_length q2 hmem
    have hdle := SimpleGraph.dist_le (q2.dropUntil u hmem)
    have htri := P.dist_triangle origin u v
    have hduv : P.tree.dist u v ≤ P.tree.dist u c₂ + P.tree.dist c₂ v := P.dist_triangle u c₂ v
    have hadj2 := P.dist_adj h2.1
    have hd2 := h2.2
    omega
  have hp1 : (Walk.cons h1.1 q1).IsPath := Walk.IsPath.cons hq1 hu1
  have hp2 : (Walk.cons h2.1 q2).IsPath := Walk.IsPath.cons hq2 hu2
  have heq := (P.isTree.existsUnique_path u v).unique hp1 hp2
  have hsnd := congrArg (fun w => w.getVert 1) heq
  exact hne (by simpa using hsnd)

/-- Exact partition of `downSubtree origin u` into `{u}` and the disjoint downward subtrees
of its children. -/
lemma downSubtree_eq_insert_biUnion_children (P : ConnectedPiece I) (origin u : I) :
    P.downSubtree origin u =
      insert u ((P.children origin u).biUnion (fun c => P.downSubtree origin c)) := by
  ext v
  simp only [Finset.mem_insert, Finset.mem_biUnion]
  constructor
  · intro hv
    by_cases hvu : v = u
    · exact Or.inl hvu
    · exact Or.inr (P.exists_child_of_mem_downSubtree_ne hv hvu)
  · rintro (rfl | ⟨c, hc, hvc⟩)
    · exact P.self_mem_downSubtree origin v
    · exact (P.downSubtree_child_ssubset hc).subset hvc

/-- Every downward subtree contains a pendant position of `I` (a maximum-depth vertex). -/
lemma exists_pendant_in_downSubtree (P : ConnectedPiece I) (origin u : I) :
    ∃ z ∈ P.downSubtree origin u, P.IsPendant z := by
  classical
  obtain ⟨z, hz, hmax⟩ := Finset.exists_max_image (P.downSubtree origin u) (P.depth origin)
    (P.downSubtree_nonempty origin u)
  refine ⟨z, hz, ?_⟩
  unfold IsPendant
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_le_one.mpr ?_
  intro w₁ hw₁ w₂ hw₂
  rw [SimpleGraph.mem_neighborFinset] at hw₁ hw₂
  have h1 : P.IsParent origin w₁ z := by
    refine ⟨P.tree.symm.symm _ _ hw₁, ?_⟩
    rcases P.isTree.dist_eq_dist_add_one_of_adj origin hw₁ with hlt | hgt
    · exact hlt
    · exfalso
      have hw₁_desc : w₁ ∈ P.downSubtree origin u := by
        rw [P.mem_downSubtree_iff] at hz ⊢
        exact P.isDescendant_trans hz (P.isDescendant_of_isParent ⟨hw₁, hgt⟩)
      have hle := hmax w₁ hw₁_desc
      unfold depth at hle
      omega
  have h2 : P.IsParent origin w₂ z := by
    refine ⟨P.tree.symm.symm _ _ hw₂, ?_⟩
    rcases P.isTree.dist_eq_dist_add_one_of_adj origin hw₂ with hlt | hgt
    · exact hlt
    · exfalso
      have hw₂_desc : w₂ ∈ P.downSubtree origin u := by
        rw [P.mem_downSubtree_iff] at hz ⊢
        exact P.isDescendant_trans hz (P.isDescendant_of_isParent ⟨hw₂, hgt⟩)
      have hle := hmax w₂ hw₂_desc
      unfold depth at hle
      omega
  rw [P.eq_parent_of_isParent h1, P.eq_parent_of_isParent h2]

/-- A subset `S ⊆ I` is ancestor-closed from `origin` if it contains `origin` and the parent
of every non-origin member. -/
def IsAncestorClosed (P : ConnectedPiece I) (origin : I) (S : Finset I) : Prop :=
  origin ∈ S ∧ ∀ z ∈ S, z ≠ origin → P.parent origin z ∈ S

lemma singleton_origin_isAncestorClosed (P : ConnectedPiece I) (origin : I) :
    P.IsAncestorClosed origin ({origin} : Finset I) := by
  refine ⟨Finset.mem_singleton_self origin, ?_⟩
  intro z hz hne
  exact False.elim (hne (Finset.mem_singleton.mp hz))

lemma univ_isAncestorClosed (P : ConnectedPiece I) (origin : I) :
    P.IsAncestorClosed origin Finset.univ :=
  ⟨Finset.mem_univ origin, fun _ _ _ => Finset.mem_univ _⟩

end ConnectedPiece

/-! ## 2. Pruned Bipartite Host, Stationary Law, Reversibility, and Tree Walk -/

/-- A pruned bipartite host `G` on `Fin n` with a spanning subgraph `H ⊆ G` having
`≥ c_edge * n * d` edges, nonzero `H`-degrees in `[c_lo * d, c_hi * d]`, and `G`-degrees
at most `c_G * d` (`powers.tex`, Section 2.2). -/
structure PrunedHost (n : ℕ) where
  hostG : BipartiteHost n
  subH : SimpleGraph (Fin n)
  subH_le : subH ≤ hostG.graph
  d : ℝ
  c_lo : ℝ
  c_hi : ℝ
  c_edge : ℝ
  c_G : ℝ
  n_pos : 0 < n
  d_pos : 0 < d
  c_lo_pos : 0 < c_lo
  c_hi_pos : 0 < c_hi
  c_edge_pos : 0 < c_edge
  c_G_pos : 0 < c_G
  edgeCountH_ge : c_edge * (n : ℝ) * d ≤ (edgeCount subH : ℝ)
  degH_bounds : ∀ v : Fin n,
    0 < (by classical exact subH.degree v) →
    c_lo * d ≤ (by classical exact (subH.degree v : ℝ)) ∧
      (by classical exact (subH.degree v : ℝ)) ≤ c_hi * d
  degG_le : ∀ v : Fin n, (by classical exact (hostG.graph.degree v : ℝ)) ≤ c_G * d

namespace PrunedHost

variable {n : ℕ}

/-- `H` viewed as a `BipartiteHost n` inheriting the 2-coloring of `hostG`. -/
def hostH (H : PrunedHost n) : BipartiteHost n where
  graph := H.subH
  side := H.hostG.side
  proper := fun _ _ hadj => H.hostG.proper (H.subH_le hadj)

/-- Degree of `v` in `H`. -/
noncomputable def degH (H : PrunedHost n) (v : Fin n) : ℕ := by
  classical exact H.subH.degree v

/-- Degree of `v` in `G`. -/
noncomputable def degG (H : PrunedHost n) (v : Fin n) : ℕ := by
  classical exact H.hostG.graph.degree v

/-- Edge count `e(H)`. -/
noncomputable def edgeCountH (H : PrunedHost n) : ℕ :=
  edgeCount H.subH

lemma edgeCountH_pos (H : PrunedHost n) : 0 < H.edgeCountH := by
  have h1 : (0 : ℝ) < H.c_edge * (n : ℝ) * H.d := by
    have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr H.n_pos
    exact mul_pos (mul_pos H.c_edge_pos hn) H.d_pos
  have h2 : (0 : ℝ) < (H.edgeCountH : ℝ) := lt_of_lt_of_le h1 H.edgeCountH_ge
  exact_mod_cast h2

/-- Edge density parameter `p = d / n`. -/
noncomputable def p (H : PrunedHost n) : ℝ :=
  H.d / (n : ℝ)

lemma p_pos (H : PrunedHost n) : 0 < H.p :=
  div_pos H.d_pos (Nat.cast_pos.mpr H.n_pos)

/-- Scale parameter `M = n * p^λ` (`powers.tex`, Section 2.2). -/
noncomputable def M (H : PrunedHost n) (lam : ℝ) : ℝ :=
  (n : ℝ) * H.p ^ lam

lemma M_pos (H : PrunedHost n) (lam : ℝ) : 0 < H.M lam :=
  mul_pos (Nat.cast_pos.mpr H.n_pos) (Real.rpow_pos_of_pos H.p_pos lam)

/-- Vertices of `Fin n` on host side `b : Bool`. -/
def sideFinset (H : PrunedHost n) (b : Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun v => H.hostG.side v = b)

lemma isBipartiteWith_sides (H : PrunedHost n) (b : Bool) :
    H.subH.IsBipartiteWith (H.sideFinset b : Set (Fin n)) (H.sideFinset (!b) : Set (Fin n)) where
  disjoint := by
    rw [Set.disjoint_left]
    intro v hv1 hv2
    simp only [Finset.mem_coe, sideFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
    cases b <;> simp_all
  mem_of_adj := by
    intro u v hadj
    have hne : H.hostG.side u ≠ H.hostG.side v := H.hostG.proper (H.subH_le hadj)
    simp only [Finset.mem_coe, sideFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hb : b <;> cases hu : H.hostG.side u <;> cases hv : H.hostG.side v <;> simp_all

/-- On each host class separately, the sum of `H`-degrees equals `e(H)`. -/
lemma sum_degH_side_eq_edgeCountH (H : PrunedHost n) (b : Bool) :
    ∑ v ∈ H.sideFinset b, H.degH v = H.edgeCountH := by
  classical
  have h := SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges (H.isBipartiteWith_sides b)
  rw [edgeCountH, edgeCount_eq_card_edgeFinset, ← h]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold degH
  simp only [← SimpleGraph.card_neighborFinset_eq_degree]

lemma edgeCountH_le_n_mul_c_hi_mul_d (H : PrunedHost n) :
    (H.edgeCountH : ℝ) ≤ (n : ℝ) * (H.c_hi * H.d) := by
  rw [← H.sum_degH_side_eq_edgeCountH false, Nat.cast_sum]
  calc
    ∑ v ∈ H.sideFinset false, (H.degH v : ℝ)
        ≤ ∑ _v ∈ H.sideFinset false, (H.c_hi * H.d) := by
          refine Finset.sum_le_sum fun v _ => ?_
          by_cases hd : 0 < H.degH v
          · exact (H.degH_bounds v hd).2
          · have h0 : H.degH v = 0 := by omega
            rw [h0, Nat.cast_zero]
            exact mul_nonneg (le_of_lt H.c_hi_pos) (le_of_lt H.d_pos)
    _ = ((H.sideFinset false).card : ℝ) * (H.c_hi * H.d) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) * (H.c_hi * H.d) := by
          have hc : ((H.sideFinset false).card : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast (show (H.sideFinset false).card ≤ n by
              simpa [Fintype.card_fin] using Finset.card_le_univ (H.sideFinset false))
          exact mul_le_mul_of_nonneg_right hc (mul_nonneg (le_of_lt H.c_hi_pos) (le_of_lt H.d_pos))

/-- Stationary weight `ν(v) = d_H(v) / e(H)` (`powers.tex`, Section 2.2). -/
noncomputable def nu (H : PrunedHost n) (v : Fin n) : ℝ :=
  (H.degH v : ℝ) / (H.edgeCountH : ℝ)

lemma nu_nonneg (H : PrunedHost n) (v : Fin n) : 0 ≤ H.nu v :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Stationary probability law `ν` on a single host class `b : Bool`. -/
noncomputable def nuClass (H : PrunedHost n) (b : Bool) (v : Fin n) : ℝ :=
  if H.hostG.side v = b then H.nu v else 0

lemma nuClass_eq_ite (H : PrunedHost n) (b : Bool) (v : Fin n) :
    H.nuClass b v = if H.hostG.side v = b then H.nu v else 0 := by
  rw [nuClass]

lemma nuClass_nonneg (H : PrunedHost n) (b : Bool) (v : Fin n) : 0 ≤ H.nuClass b v := by
  unfold nuClass
  split_ifs
  · exact H.nu_nonneg v
  · exact le_rfl

lemma nuClass_isProb (H : PrunedHost n) (b : Bool) : IsProb (H.nuClass b) := by
  refine ⟨H.nuClass_nonneg b, ?_⟩
  unfold nuClass nu
  rw [← Finset.sum_filter]
  change ∑ v ∈ H.sideFinset b, (H.degH v : ℝ) / (H.edgeCountH : ℝ) = 1
  rw [← Finset.sum_div, ← Nat.cast_sum, H.sum_degH_side_eq_edgeCountH b]
  have hpos : (0 : ℝ) < (H.edgeCountH : ℝ) := Nat.cast_pos.mpr H.edgeCountH_pos
  exact div_self (ne_of_gt hpos)

lemma degH_pos_of_nuClass_pos (H : PrunedHost n) {b : Bool} {v : Fin n}
    (h : 0 < H.nuClass b v) : 0 < H.degH v ∧ H.hostG.side v = b := by
  unfold nuClass at h
  by_cases hs : H.hostG.side v = b
  · simp only [hs, ↓reduceIte] at h
    refine ⟨?_, hs⟩
    by_contra h0
    have hd0 : H.degH v = 0 := by omega
    unfold nu at h
    rw [hd0, Nat.cast_zero, zero_div] at h
    exact lt_irrefl 0 h
  · simp only [hs, ↓reduceIte] at h
    exact False.elim (lt_irrefl 0 h)

/-- Uniform `H`-neighbour transition kernel `P(x, v)`. -/
noncomputable def transP (H : PrunedHost n) (x v : Fin n) : ℝ := by
  classical exact if H.subH.Adj x v then 1 / (H.degH x : ℝ) else 0

lemma transP_nonneg (H : PrunedHost n) (x v : Fin n) : 0 ≤ H.transP x v := by
  classical
  unfold transP
  split_ifs
  · positivity
  · exact le_rfl

lemma degH_pos_of_adj (H : PrunedHost n) {x v : Fin n} (hadj : H.subH.Adj x v) :
    0 < H.degH x := by
  classical
  change 0 < H.subH.degree x
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨v, (SimpleGraph.mem_neighborFinset H.subH x v).mpr hadj⟩

lemma adj_of_transP_pos (H : PrunedHost n) {x v : Fin n} (h : 0 < H.transP x v) :
    H.subH.Adj x v := by
  classical
  unfold transP at h
  by_contra hnot
  simp only [hnot, ↓reduceIte] at h
  exact lt_irrefl 0 h

lemma transP_isProb_of_degH_pos (H : PrunedHost n) {x : Fin n} (hx : 0 < H.degH x) :
    IsProb (H.transP x) := by
  classical
  refine ⟨H.transP_nonneg x, ?_⟩
  unfold transP
  rw [← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun v : Fin n => H.subH.Adj x v) = H.subH.neighborFinset x := by
    ext v
    simp [SimpleGraph.mem_neighborFinset]
  rw [hfilt, Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
  change (H.degH x : ℝ) * (1 / (H.degH x : ℝ)) = 1
  have hpos : (0 : ℝ) < (H.degH x : ℝ) := Nat.cast_pos.mpr hx
  field_simp [ne_of_gt hpos]

lemma transP_isSubProb (H : PrunedHost n) (x : Fin n) : IsSubProb (H.transP x) := by
  by_cases hx : 0 < H.degH x
  · exact (H.transP_isProb_of_degH_pos hx).isSubProb
  · refine ⟨H.transP_nonneg x, ?_⟩
    have h0 : ∀ v, H.transP x v = 0 := by
      intro v
      by_contra hne
      have hpos : 0 < H.transP x v := lt_of_le_of_ne (H.transP_nonneg x v) (Ne.symm hne)
      exact hx (H.degH_pos_of_adj (H.adj_of_transP_pos hpos))
    simp [h0]

/-- Exact reversibility `ν(x) P(x, v) = ν(v) P(v, x)` (`powers.tex`, Section 2.2). -/
theorem nu_mul_transP_symm (H : PrunedHost n) (x v : Fin n) :
    H.nu x * H.transP x v = H.nu v * H.transP v x := by
  classical
  unfold nu transP
  by_cases hadj : H.subH.Adj x v
  · have hsym : H.subH.Adj v x := H.subH.symm.symm _ _ hadj
    simp only [hadj, hsym, ↓reduceIte]
    have hx : (0 : ℝ) < (H.degH x : ℝ) := Nat.cast_pos.mpr (H.degH_pos_of_adj hadj)
    have hv : (0 : ℝ) < (H.degH v : ℝ) := Nat.cast_pos.mpr (H.degH_pos_of_adj hsym)
    have he : (0 : ℝ) < (H.edgeCountH : ℝ) := Nat.cast_pos.mpr H.edgeCountH_pos
    field_simp [ne_of_gt hx, ne_of_gt hv, ne_of_gt he]
  · have hnsym : ¬H.subH.Adj v x := fun h => hadj (H.subH.symm.symm _ _ h)
    simp only [hadj, hnsym, ↓reduceIte, mul_zero]

/-- Class-restricted reversibility `ν_b(x) P(x, v) = ν_{!b}(v) P(v, x)`. -/
theorem nuClass_mul_transP_symm (H : PrunedHost n) (b : Bool) (x v : Fin n) :
    H.nuClass b x * H.transP x v = H.nuClass (!b) v * H.transP v x := by
  by_cases hadj : H.subH.Adj x v
  · have hne : H.hostG.side x ≠ H.hostG.side v := H.hostH.proper hadj
    unfold nuClass
    cases hb : b <;> cases hx : H.hostG.side x <;> cases hv : H.hostG.side v <;>
      simp_all [H.nu_mul_transP_symm]
  · have hnsym : ¬H.subH.Adj v x := fun h => hadj (H.subH.symm.symm _ _ h)
    have hp1 : H.transP x v = 0 := by classical simp [transP, hadj]
    have hp2 : H.transP v x = 0 := by classical simp [transP, hnsym]
    rw [hp1, hp2, mul_zero, mul_zero]

/-- Ordinary-step comparison bound `P(x, v) ≤ (c_hi / c_lo^2) * p⁻¹ * ν(v)`
(`powers.tex`, Section 3.1). -/
theorem transP_le_inv_p_mul_nu (H : PrunedHost n) (x v : Fin n) :
    H.transP x v ≤ (H.c_hi / H.c_lo ^ 2) * H.p⁻¹ * H.nu v := by
  classical
  by_cases hadj : H.subH.Adj x v
  · have hsym : H.subH.Adj v x := H.subH.symm.symm _ _ hadj
    have hx_pos := H.degH_pos_of_adj hadj
    have hv_pos := H.degH_pos_of_adj hsym
    have hx_lo : H.c_lo * H.d ≤ (H.degH x : ℝ) := (H.degH_bounds x hx_pos).1
    have hv_lo : H.c_lo * H.d ≤ (H.degH v : ℝ) := (H.degH_bounds v hv_pos).1
    have he_le : (H.edgeCountH : ℝ) ≤ (n : ℝ) * (H.c_hi * H.d) := H.edgeCountH_le_n_mul_c_hi_mul_d
    have hxd : (0 : ℝ) < (H.degH x : ℝ) := Nat.cast_pos.mpr hx_pos
    have hvd : (0 : ℝ) < (H.degH v : ℝ) := Nat.cast_pos.mpr hv_pos
    have hed : (0 : ℝ) < (H.edgeCountH : ℝ) := Nat.cast_pos.mpr H.edgeCountH_pos
    have hnd : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr H.n_pos
    have hd : 0 < H.d := H.d_pos
    have hcl : 0 < H.c_lo := H.c_lo_pos
    have hch : 0 < H.c_hi := H.c_hi_pos
    unfold transP nu p
    simp only [hadj, ↓reduceIte]
    have h1 : (H.c_lo * H.d) * (H.c_lo * H.d) ≤ (H.degH x : ℝ) * (H.degH v : ℝ) :=
      mul_le_mul hx_lo hv_lo (mul_nonneg (le_of_lt hcl) (le_of_lt hd)) (le_of_lt hxd)
    have h2 : (H.edgeCountH : ℝ) * H.c_lo ^ 2 * H.d ≤
        (n : ℝ) * H.c_hi * ((H.degH x : ℝ) * (H.degH v : ℝ)) := by
      calc
        (H.edgeCountH : ℝ) * H.c_lo ^ 2 * H.d
            ≤ ((n : ℝ) * (H.c_hi * H.d)) * H.c_lo ^ 2 * H.d := by
              have hnonneg : 0 ≤ H.c_lo ^ 2 * H.d := by positivity
              nlinarith
        _ = (n : ℝ) * H.c_hi * ((H.c_lo * H.d) * (H.c_lo * H.d)) := by ring
        _ ≤ (n : ℝ) * H.c_hi * ((H.degH x : ℝ) * (H.degH v : ℝ)) := by
              have hnonneg : 0 ≤ (n : ℝ) * H.c_hi := by positivity
              exact mul_le_mul_of_nonneg_left h1 hnonneg
    rw [inv_div]
    have hden_pos : 0 < H.c_lo ^ 2 * H.d * (H.edgeCountH : ℝ) := by positivity
    rw [show H.c_hi / H.c_lo ^ 2 * ((n : ℝ) / H.d) * ((H.degH v : ℝ) / (H.edgeCountH : ℝ)) =
        ((n : ℝ) * H.c_hi * (H.degH v : ℝ)) / (H.c_lo ^ 2 * H.d * (H.edgeCountH : ℝ)) by ring]
    rw [div_le_div_iff₀ hxd hden_pos]
    nlinarith
  · have h0 : H.transP x v = 0 := by simp [transP, hadj]
    rw [h0]
    have h1 : 0 ≤ H.c_hi / H.c_lo ^ 2 := div_nonneg (le_of_lt H.c_hi_pos) (sq_nonneg _)
    have h2 : 0 ≤ H.p⁻¹ := inv_nonneg.mpr (le_of_lt H.p_pos)
    exact mul_nonneg (mul_nonneg h1 h2) (H.nu_nonneg v)

/-! ### Stationary Tree Walk, Rerooting Invariance, and Marginals -/

section TreeWalk

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Stationary tree walk distribution rooted at `origin` with class orientation `flip`
(position `z` maps to host side `xor (P.isA z) flip`). -/
noncomputable def walkLaw (H : PrunedHost n) (P : ConnectedPiece I) (origin : I)
    (flip : Bool) (x : I → Fin n) : ℝ :=
  H.nuClass (xor (P.isA origin) flip) (x origin) *
    ∏ z ∈ Finset.univ.erase origin, H.transP (x (P.parent origin z)) (x z)

lemma walkLaw_nonneg (H : PrunedHost n) (P : ConnectedPiece I) (origin : I)
    (flip : Bool) (x : I → Fin n) : 0 ≤ H.walkLaw P origin flip x :=
  mul_nonneg (H.nuClass_nonneg _ _) (Finset.prod_nonneg fun _ _ => H.transP_nonneg _ _)

/-- Rerooting across a single tree edge preserves `walkLaw` identically. -/
lemma walkLaw_reroot_adj (H : PrunedHost n) (P : ConnectedPiece I) {o₁ o₂ : I}
    (hadj : P.tree.Adj o₁ o₂) (flip : Bool) (x : I → Fin n) :
    H.walkLaw P o₁ flip x = H.walkLaw P o₂ flip x := by
  have hne : o₁ ≠ o₂ := P.tree.ne_of_adj hadj
  have ho2_mem : o₂ ∈ Finset.univ.erase o₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ o₂⟩
  have ho1_mem : o₁ ∈ Finset.univ.erase o₂ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ o₁⟩
  unfold walkLaw
  rw [← Finset.mul_prod_erase _ _ ho2_mem, ← Finset.mul_prod_erase _ _ ho1_mem]
  rw [P.parent_of_adj_origin hadj, P.parent_of_adj_origin (P.tree.symm.symm _ _ hadj)]
  have hrest_set : (Finset.univ.erase o₁).erase o₂ = (Finset.univ.erase o₂).erase o₁ := by
    ext z; simp [and_comm]
  have hrest_prod :
      ∏ z ∈ (Finset.univ.erase o₁).erase o₂, H.transP (x (P.parent o₁ z)) (x z) =
      ∏ z ∈ (Finset.univ.erase o₂).erase o₁, H.transP (x (P.parent o₂ z)) (x z) := by
    rw [hrest_set]
    refine Finset.prod_congr rfl fun z hz => ?_
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hz
    rw [P.parent_eq_of_adj_origin hadj hz.1 hz.2]
  have hside : xor (P.isA o₂) flip = !(xor (P.isA o₁) flip) := by
    have hdiff := P.proper hadj
    cases h1 : P.isA o₁ <;> cases h2 : P.isA o₂ <;> cases flip <;> simp_all
  rw [← mul_assoc, ← mul_assoc, hrest_prod, hside, H.nuClass_mul_transP_symm]

/-- Exact rerooting invariance of the stationary tree walk (`powers.tex`, Section 2.2):
`walkLaw` is independent of the chosen origin `o₁, o₂ ∈ I`. -/
theorem walkLaw_reroot (H : PrunedHost n) (P : ConnectedPiece I) (o₁ o₂ : I)
    (flip : Bool) (x : I → Fin n) :
    H.walkLaw P o₁ flip x = H.walkLaw P o₂ flip x := by
  obtain ⟨w⟩ := P.isTree.connected o₁ o₂
  induction w with
  | nil => rfl
  | @cons a b c hab _ ih =>
    exact (H.walkLaw_reroot_adj P hab flip x).trans ih

/-- Partial tree-walk weight on a subset `S ⊆ I` (reading only coordinates in `S` when `S`
is ancestor-closed from `origin`). -/
noncomputable def partialWalkWeight (H : PrunedHost n) (P : ConnectedPiece I) (origin : I)
    (flip : Bool) (S : Finset I) (x : I → Fin n) : ℝ :=
  H.nuClass (xor (P.isA origin) flip) (x origin) *
    ∏ z ∈ S.erase origin, H.transP (x (P.parent origin z)) (x z)

lemma partialWalkWeight_univ (H : PrunedHost n) (P : ConnectedPiece I) (origin : I)
    (flip : Bool) (x : I → Fin n) :
    H.partialWalkWeight P origin flip Finset.univ x = H.walkLaw P origin flip x := rfl

lemma partialWalkWeight_nonneg (H : PrunedHost n) (P : ConnectedPiece I) (origin : I)
    (flip : Bool) (S : Finset I) (x : I → Fin n) :
    0 ≤ H.partialWalkWeight P origin flip S x :=
  mul_nonneg (H.nuClass_nonneg _ _) (Finset.prod_nonneg fun _ _ => H.transP_nonneg _ _)

lemma partialWalkWeight_congr (H : PrunedHost n) (P : ConnectedPiece I) (origin : I)
    (flip : Bool) {S : Finset I} (hS : P.IsAncestorClosed origin S) {x y : I → Fin n}
    (hxy : ∀ z ∈ S, x z = y z) :
    H.partialWalkWeight P origin flip S x = H.partialWalkWeight P origin flip S y := by
  unfold partialWalkWeight
  rw [hxy origin hS.1]
  congr 1
  refine Finset.prod_congr rfl fun z hz => ?_
  rcases Finset.mem_erase.mp hz with ⟨hne, hzS⟩
  rw [hxy (P.parent origin z) (hS.2 z hzS hne), hxy z hzS]

lemma degH_pos_of_partialWalkWeight_pos (H : PrunedHost n) (P : ConnectedPiece I) (origin : I)
    (flip : Bool) {S : Finset I} (hS : P.IsAncestorClosed origin S) {x : I → Fin n}
    (hpos : 0 < H.partialWalkWeight P origin flip S x) :
    ∀ z ∈ S, 0 < H.degH (x z) := by
  unfold partialWalkWeight at hpos
  have hnu_pos : 0 < H.nuClass (xor (P.isA origin) flip) (x origin) := by
    by_contra h0
    have hnu0 : H.nuClass (xor (P.isA origin) flip) (x origin) = 0 :=
      le_antisymm (not_lt.mp h0) (H.nuClass_nonneg _ _)
    rw [hnu0, zero_mul] at hpos
    exact lt_irrefl 0 hpos
  have hprod_pos : 0 < ∏ z ∈ S.erase origin, H.transP (x (P.parent origin z)) (x z) := by
    by_contra h0
    have hp0 : ∏ z ∈ S.erase origin, H.transP (x (P.parent origin z)) (x z) = 0 :=
      le_antisymm (not_lt.mp h0) (Finset.prod_nonneg fun _ _ => H.transP_nonneg _ _)
    rw [hp0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  intro z hzS
  by_cases hzo : z = origin
  · subst hzo
    exact (H.degH_pos_of_nuClass_pos hnu_pos).1
  · have hmem : z ∈ S.erase origin := Finset.mem_erase.mpr ⟨hzo, hzS⟩
    have htz_pos : 0 < H.transP (x (P.parent origin z)) (x z) := by
      by_contra h0
      have hz0 : H.transP (x (P.parent origin z)) (x z) = 0 :=
        le_antisymm (not_lt.mp h0) (H.transP_nonneg _ _)
      have hp0 : ∏ w ∈ S.erase origin, H.transP (x (P.parent origin w)) (x w) = 0 :=
        Finset.prod_eq_zero hmem hz0
      linarith
    have hadj := H.adj_of_transP_pos htz_pos
    exact H.degH_pos_of_adj (H.subH.symm.symm _ _ hadj)

/-- Marginal of `walkLaw` on any ancestor-closed subset `S ⊆ I` equals `partialWalkWeight`
evaluated on any extension of the assignment on `S`. -/
theorem marginal_walkLaw_ancestorClosed (H : PrunedHost n) (P : ConnectedPiece I) (origin : I)
    (flip : Bool) {S : Finset I} (hS : P.IsAncestorClosed origin S) (x₀ : S → Fin n) :
    marginal (H.walkLaw P origin flip) (fun x : I → Fin n => fun z : S => x z.1) x₀ =
      H.partialWalkWeight P origin flip S (fun z => if hz : z ∈ S then x₀ ⟨z, hz⟩ else ⟨0, H.n_pos⟩) := by
  classical
  -- Induct on `(Finset.univ \ S).card`, adding a min-depth vertex outside `S` at each step.
  suffices h : ∀ k : ℕ, ∀ (S : Finset I) (hS : P.IsAncestorClosed origin S),
      (Finset.univ \ S).card = k →
      ∀ (x₀ : S → Fin n),
        marginal (H.walkLaw P origin flip) (fun x : I → Fin n => fun z : S => x z.1) x₀ =
          H.partialWalkWeight P origin flip S
            (fun z => if hz : z ∈ S then x₀ ⟨z, hz⟩ else ⟨0, H.n_pos⟩) by
    exact h (Finset.univ \ S).card S hS rfl x₀
  intro k
  induction k with
  | zero =>
    intro S hS hcard x₀
    have hSuniv : S = Finset.univ := by
      have hemp : Finset.univ \ S = ∅ := Finset.card_eq_zero.mp hcard
      rw [Finset.sdiff_eq_empty_iff_subset] at hemp
      exact Finset.Subset.antisymm (Finset.subset_univ S) hemp
    let extX : I → Fin n := fun z => if hz : z ∈ S then x₀ ⟨z, hz⟩ else ⟨0, H.n_pos⟩
    have huniq : ∀ x : I → Fin n, (fun z : S => x z.1) = x₀ ↔ x = extX := by
      intro x
      constructor
      · intro hx
        funext z
        have hzS : z ∈ S := hSuniv ▸ Finset.mem_univ z
        have h1 := congrFun hx ⟨z, hzS⟩
        simpa [extX, hzS] using h1
      · rintro rfl
        funext ⟨z, hz⟩
        simp [extX, hz]
    unfold marginal
    trans (∑ x : I → Fin n, if x = extX then H.walkLaw P origin flip x else 0)
    · refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h1 : (fun z : S => x z.1) = x₀
      · have h2 : x = extX := (huniq x).mp h1
        subst h2
        simp [h1]
      · have h2 : x ≠ extX := mt (huniq x).mpr h1
        simp [h1, h2]
    · simp [hSuniv, extX, partialWalkWeight_univ]
  | succ k ih =>
    intro S hS hcard x₀
    have hdiff_ne : (Finset.univ \ S).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨w, hw_diff, hw_min⟩ := Finset.exists_min_image (Finset.univ \ S) (P.depth origin) hdiff_ne
    have hw_notS : w ∉ S := (Finset.mem_sdiff.mp hw_diff).2
    have hw_ne_orig : w ≠ origin := fun h0 => hw_notS (h0 ▸ hS.1)
    have hpw_mem : P.parent origin w ∈ S := by
      by_contra hnot
      have hp_diff : P.parent origin w ∈ Finset.univ \ S :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
      have hle := hw_min (P.parent origin w) hp_diff
      have hdist := P.dist_parent_add_one origin hw_ne_orig
      unfold ConnectedPiece.depth at hle
      omega
    let S' : Finset I := insert w S
    have hS' : P.IsAncestorClosed origin S' := by
      refine ⟨Finset.mem_insert_of_mem hS.1, ?_⟩
      intro z hz hne
      rcases Finset.mem_insert.mp hz with rfl | hzS
      · exact Finset.mem_insert_of_mem hpw_mem
      · exact Finset.mem_insert_of_mem (hS.2 z hzS hne)
    have hcard' : (Finset.univ \ S').card = k := by
      have hsub : Finset.univ \ S' = (Finset.univ \ S).erase w := by
        ext z; simp [S']
      rw [hsub, Finset.card_erase_of_mem hw_diff, hcard]
      omega
    let extFn : Fin n → (S' → Fin n) := fun y z =>
      if hz : z.1 = w then y else x₀ ⟨z.1, (Finset.mem_insert.mp z.2).resolve_left hz⟩
    let baseX : I → Fin n := fun z => if hz : z ∈ S then x₀ ⟨z, hz⟩ else ⟨0, H.n_pos⟩
    have hsplit : marginal (H.walkLaw P origin flip) (fun x : I → Fin n => fun z : S => x z.1) x₀ =
        ∑ y : Fin n,
          marginal (H.walkLaw P origin flip) (fun x : I → Fin n => fun z : S' => x z.1) (extFn y) := by
      unfold marginal
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hmatch : (fun z : S => x z.1) = x₀
      · simp only [hmatch, ↓reduceIte]
        have huniq_y : ∀ y : Fin n, (fun z : S' => x z.1) = extFn y ↔ y = x w := by
          intro y
          constructor
          · intro hy
            have h1 := congrFun hy ⟨w, Finset.mem_insert_self w S⟩
            simpa [extFn] using h1.symm
          · rintro rfl
            funext ⟨z, hz⟩
            by_cases hzw : z = w
            · subst hzw; simp [extFn]
            · have hzS : z ∈ S := (Finset.mem_insert.mp hz).resolve_left hzw
              have h1 := congrFun hmatch ⟨z, hzS⟩
              simpa [extFn, hzw] using h1
        symm
        trans (∑ y : Fin n, if y = x w then H.walkLaw P origin flip x else 0)
        · refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hy : (fun z : S' => x z.1) = extFn y
          · have hy2 : y = x w := (huniq_y y).mp hy
            simp only [hy, hy2, ↓reduceIte]
          · have hy2 : y ≠ x w := mt (huniq_y y).mpr hy
            simp only [hy, hy2, ↓reduceIte]
        · simp
      · simp only [hmatch, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun y _ => ?_
        have hne : (fun z : S' => x z.1) ≠ extFn y := by
          intro hy
          apply hmatch
          funext ⟨z, hzS⟩
          have hzw : z ≠ w := fun h => hw_notS (h ▸ hzS)
          have h1 := congrFun hy ⟨z, Finset.mem_insert_of_mem hzS⟩
          simpa [extFn, hzw] using h1
        simp only [hne, ↓reduceIte]
    rw [hsplit]
    have hstep : ∀ y : Fin n,
        marginal (H.walkLaw P origin flip) (fun x : I → Fin n => fun z : S' => x z.1) (extFn y) =
          H.partialWalkWeight P origin flip S baseX * H.transP (baseX (P.parent origin w)) y := by
      intro y
      rw [ih S' hS' hcard' (extFn y)]
      set extX : I → Fin n := fun z => if hz : z ∈ S' then extFn y ⟨z, hz⟩ else ⟨0, H.n_pos⟩
      have hagree : ∀ z ∈ S, extX z = baseX z := by
        intro z hzS
        have hzw : z ≠ w := fun h => hw_notS (h ▸ hzS)
        have hzS' : z ∈ S' := Finset.mem_insert_of_mem hzS
        simp [extX, baseX, extFn, hzS, hzS', hzw]
      have hxw : extX w = y := by
        have hwS' : w ∈ S' := Finset.mem_insert_self w S
        simp [extX, extFn, hwS']
      have herase : S'.erase origin = insert w (S.erase origin) := by
        ext z
        simp only [S', Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hne, rfl | hzS⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hne, hzS⟩
        · rintro (rfl | ⟨hne, hzS⟩)
          · exact ⟨hw_ne_orig, Or.inl rfl⟩
          · exact ⟨hne, Or.inr hzS⟩
      have hw_not_er : w ∉ S.erase origin := fun h => hw_notS (Finset.mem_erase.mp h).2
      unfold partialWalkWeight
      rw [herase, Finset.prod_insert hw_not_er, hxw, hagree (P.parent origin w) hpw_mem,
        hagree origin hS.1]
      have hprod_eq : ∏ z ∈ S.erase origin, H.transP (extX (P.parent origin z)) (extX z) =
          ∏ z ∈ S.erase origin, H.transP (baseX (P.parent origin z)) (baseX z) := by
        refine Finset.prod_congr rfl fun z hz => ?_
        rcases Finset.mem_erase.mp hz with ⟨hne, hzS⟩
        rw [hagree (P.parent origin z) (hS.2 z hzS hne), hagree z hzS]
      rw [hprod_eq]
      ring
    simp_rw [hstep, ← Finset.mul_sum]
    by_cases hpos : 0 < H.partialWalkWeight P origin flip S baseX
    · have hp_deg : 0 < H.degH (baseX (P.parent origin w)) :=
        H.degH_pos_of_partialWalkWeight_pos P origin flip hS hpos (P.parent origin w) hpw_mem
      rw [(H.transP_isProb_of_degH_pos hp_deg).2, mul_one]
    · have h0 : H.partialWalkWeight P origin flip S baseX = 0 :=
        le_antisymm (not_lt.mp hpos) (H.partialWalkWeight_nonneg P origin flip S baseX)
      rw [h0, zero_mul]

/-- The marginal of `walkLaw` at `origin` is the stationary class law `nuClass`. -/
theorem walkLaw_marginal_origin (H : PrunedHost n) (P : ConnectedPiece I) (origin : I)
    (flip : Bool) :
    marginal (H.walkLaw P origin flip) (fun x : I → Fin n => x origin) =
      H.nuClass (xor (P.isA origin) flip) := by
  classical
  funext v
  let x₀ : ({origin} : Finset I) → Fin n := fun _ => v
  have hmarg := H.marginal_walkLaw_ancestorClosed P origin flip
    (P.singleton_origin_isAncestorClosed origin) x₀
  have heq : marginal (H.walkLaw P origin flip) (fun x : I → Fin n => x origin) v =
      marginal (H.walkLaw P origin flip)
        (fun x : I → Fin n => fun z : ({origin} : Finset I) => x z.1) x₀ := by
    unfold marginal
    refine Finset.sum_congr rfl fun x _ => ?_
    have hiff : x origin = v ↔ (fun z : ({origin} : Finset I) => x z.1) = x₀ := by
      constructor
      · intro h
        funext ⟨z, hz⟩
        have hzo : z = origin := Finset.mem_singleton.mp hz
        subst hzo
        exact h
      · intro h
        exact congrFun h ⟨origin, Finset.mem_singleton_self origin⟩
    by_cases h1 : x origin = v
    · simp [h1, hiff.mp h1]
    · simp [h1, mt hiff.mpr h1]
  rw [heq, hmarg]
  simp [partialWalkWeight, x₀]

/-- The marginal of `walkLaw` at ANY position `z ∈ I` is `nuClass (xor (P.isA z) flip)`. -/
theorem walkLaw_marginal (H : PrunedHost n) (P : ConnectedPiece I) (origin z : I)
    (flip : Bool) :
    marginal (H.walkLaw P origin flip) (fun x : I → Fin n => x z) =
      H.nuClass (xor (P.isA z) flip) := by
  have heq : H.walkLaw P origin flip = H.walkLaw P z flip := by
    funext x; exact H.walkLaw_reroot P origin z flip x
  rw [heq]
  exact H.walkLaw_marginal_origin P z flip

/-- `walkLaw` is a probability distribution on `I → Fin n`. -/
theorem walkLaw_isProb (H : PrunedHost n) (P : ConnectedPiece I) (origin : I) (flip : Bool) :
    IsProb (H.walkLaw P origin flip) := by
  refine ⟨H.walkLaw_nonneg P origin flip, ?_⟩
  rw [← sum_marginal (H.walkLaw P origin flip) (fun x => x origin),
    H.walkLaw_marginal_origin P origin flip]
  exact (H.nuClass_isProb _).2

/-- Every assignment `x` in the support of `walkLaw` respects all host sides, has positive
`H`-degree everywhere, and maps every tree edge to an edge of `H`. -/
lemma walkLaw_pos_properties (H : PrunedHost n) (P : ConnectedPiece I) (origin : I)
    (flip : Bool) {x : I → Fin n} (hpos : 0 < H.walkLaw P origin flip x) :
    (∀ z : I, 0 < H.degH (x z) ∧ H.hostG.side (x z) = xor (P.isA z) flip) ∧
    (∀ u v : I, P.tree.Adj u v → H.subH.Adj (x u) (x v)) := by
  have hvert : ∀ z : I, 0 < H.degH (x z) ∧ H.hostG.side (x z) = xor (P.isA z) flip := by
    intro z
    rw [H.walkLaw_reroot P origin z flip x] at hpos
    unfold walkLaw at hpos
    have hnu : 0 < H.nuClass (xor (P.isA z) flip) (x z) := by
      by_contra h0
      have heq0 : H.nuClass (xor (P.isA z) flip) (x z) = 0 :=
        le_antisymm (not_lt.mp h0) (H.nuClass_nonneg _ _)
      rw [heq0, zero_mul] at hpos
      exact lt_irrefl 0 hpos
    exact H.degH_pos_of_nuClass_pos hnu
  refine ⟨hvert, ?_⟩
  intro u v hadj
  rw [H.walkLaw_reroot P origin u flip x] at hpos
  unfold walkLaw at hpos
  have hv_mem : v ∈ Finset.univ.erase u :=
    Finset.mem_erase.mpr ⟨(P.tree.ne_of_adj hadj).symm, Finset.mem_univ v⟩
  have ht_pos : 0 < H.transP (x u) (x v) := by
    by_contra h0
    have ht0 : H.transP (x u) (x v) = 0 := le_antisymm (not_lt.mp h0) (H.transP_nonneg _ _)
    have hp0 : ∏ z ∈ Finset.univ.erase u, H.transP (x (P.parent u z)) (x z) = 0 := by
      refine Finset.prod_eq_zero hv_mem ?_
      rwa [P.parent_of_adj_origin hadj]
    rw [hp0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  exact H.adj_of_transP_pos ht_pos

end TreeWalk

/-! ### Two-Step Escape Predicate (`powers.tex`, eq. (2)) -/

/-- Two-step transition probability `P^2(x, z)` in `H`. -/
noncomputable def twoStepProb (H : PrunedHost n) (x z : Fin n) : ℝ :=
  ∑ y : Fin n, H.transP x y * H.transP y z

/-- Probability `P^2(x, N_G(z))` that a two-step `H`-walk from `x` lands in `N_G(z)`. -/
noncomputable def twoStepToNbrs (H : PrunedHost n) (x z : Fin n) : ℝ := by
  classical exact ∑ y : Fin n, if H.hostG.graph.Adj z y then H.twoStepProb x y else 0

/-- Quantitative two-step escape bound `sup_{d_H(x) > 0, z} P^2(x, N_G(z)) ≤ ε`. -/
def TwoStepEscapeBound (H : PrunedHost n) (eps : ℝ) : Prop :=
  ∀ x z : Fin n, 0 < H.degH x → H.twoStepToNbrs x z ≤ eps

/-- Asymptotic two-step escape (`powers.tex`, eq. (2)):
`sup_{d_H(x) > 0, z} P^2(x, N_G(z)) = o(1)` along a sequence of pruned hosts. -/
def TwoStepEscapeSeq {n : ℕ → ℕ} (H : ∀ j, PrunedHost (n j)) : Prop :=
  ∀ eps : ℝ, 0 < eps → ∃ j₀ : ℕ, ∀ j ≥ j₀, (H j).TwoStepEscapeBound eps

end PrunedHost

/-! ## 3. Score System, Label Laws, and Section 4 Rank / Sorting Primitives -/

/-- An ordered `j`-list has distinct entries. -/
def IsDistinctList {V : Type*} {j : ℕ} (f : Fin j → V) : Prop :=
  Function.Injective f

/-- An ordered `j`-list of distinct neighbours of `x` in `G`. -/
def IsNbrList {n j : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n) (f : Fin j → Fin n) : Prop :=
  Function.Injective f ∧ ∀ i : Fin j, G.Adj x (f i)

/-- Common `G`-neighbours `N_G(F)` of the entries of a `j`-list `f`. -/
noncomputable def commonNbrs {n j : ℕ} (G : SimpleGraph (Fin n)) (f : Fin j → Fin n) :
    Finset (Fin n) := by
  classical exact Finset.univ.filter (fun x => ∀ i : Fin j, G.Adj x (f i))

/-- Coverage `W_μ(x) = Pr_{f ~ μ}(f ⊆ N_G(x))` (`powers.tex`, Section 3.1). -/
noncomputable def listCoverage {n j : ℕ} (G : SimpleGraph (Fin n))
    (μ : (Fin j → Fin n) → ℝ) (x : Fin n) : ℝ :=
  prob μ (fun f => ∀ i : Fin j, G.Adj x (f i))

/-- Score system (`powers.tex`, Section 3.1) for a pruned host `H` and integer `q ≥ 2`:
comparison laws `μ_j` on distinct opposite-class `j`-lists (`2 ≤ j ≤ q`), uniform lower
bound on `W_{μ_j}(x)`, and the reciprocal score bound `eq:delta`. -/
structure ScoreSystem {n : ℕ} (H : PrunedHost n) (q : ℕ) where
  q_ge_two : 2 ≤ q
  mu : Bool → (j : ℕ) → (Fin j → Fin n) → ℝ
  mu_isProb : ∀ b j, 2 ≤ j → j ≤ q → IsProb (mu b j)
  mu_support : ∀ b j, 2 ≤ j → j ≤ q → ∀ f, 0 < mu b j f →
    Function.Injective f ∧ ∀ i : Fin j, H.hostG.side (f i) = !b
  c_unif : ℝ
  c_unif_pos : 0 < c_unif
  W_lower : ∀ j, 2 ≤ j → j ≤ q → ∀ x : Fin n,
    c_unif * H.p ^ j ≤ listCoverage H.hostG.graph (mu (H.hostG.side x) j) x
  eq_delta : ∀ j, 2 ≤ j → j ≤ q → ∀ f : Fin j → Fin n, Function.Injective f →
    ∑ x ∈ commonNbrs H.hostG.graph f,
      (1 : ℝ) / max 1 (listCoverage H.hostG.graph (mu (H.hostG.side x) j) x / H.p ^ j) ≤
        2 * (n : ℝ) * H.p ^ j

namespace ScoreSystem

variable {n q : ℕ} {H : PrunedHost n}

/-- Coverage `W_{μ_j}(x)` at vertex `x`. -/
noncomputable def WScore (S : ScoreSystem H q) (j : ℕ) (x : Fin n) : ℝ :=
  listCoverage H.hostG.graph (S.mu (H.hostG.side x) j) x

/-- Normalized list score `D_j(x) = max(1, p^{-j} W_{μ_j}(x))` (`powers.tex`, Section 3.1). -/
noncomputable def DScore (S : ScoreSystem H q) (j : ℕ) (x : Fin n) : ℝ :=
  max 1 (S.WScore j x / H.p ^ j)

/-- Top list score `Δ(x) = D_q(x)`. -/
noncomputable def DeltaScore (S : ScoreSystem H q) (x : Fin n) : ℝ :=
  S.DScore q x

/-- Truncated score `T(u) = max(2, Δ(u))` (`powers.tex`, Section 4.1). -/
noncomputable def TScore (S : ScoreSystem H q) (x : Fin n) : ℝ :=
  max 2 (S.DeltaScore x)

/-- Combined posterior score `S(x) = min(p⁻¹, min_{2 ≤ j ≤ q} D_j(x)^{1/(j - 1)})`
(`powers.tex`, Section 3.1). -/
noncomputable def SScore (S : ScoreSystem H q) (x : Fin n) : ℝ :=
  min H.p⁻¹
    ((Finset.Icc 2 q).inf' (Finset.nonempty_Icc.mpr S.q_ge_two)
      (fun j => (S.DScore j x) ^ (1 / ((j : ℝ) - 1))))

lemma one_le_DScore (S : ScoreSystem H q) (j : ℕ) (x : Fin n) : 1 ≤ S.DScore j x :=
  le_max_left 1 _

lemma DScore_pos (S : ScoreSystem H q) (j : ℕ) (x : Fin n) : 0 < S.DScore j x :=
  lt_of_lt_of_le zero_lt_one (S.one_le_DScore j x)

lemma one_le_DeltaScore (S : ScoreSystem H q) (x : Fin n) : 1 ≤ S.DeltaScore x :=
  S.one_le_DScore q x

lemma DeltaScore_pos (S : ScoreSystem H q) (x : Fin n) : 0 < S.DeltaScore x :=
  S.DScore_pos q x

lemma two_le_TScore (S : ScoreSystem H q) (x : Fin n) : 2 ≤ S.TScore x :=
  le_max_left 2 _

lemma TScore_pos (S : ScoreSystem H q) (x : Fin n) : 0 < S.TScore x :=
  lt_of_lt_of_le (by norm_num) (S.two_le_TScore x)

lemma DeltaScore_le_TScore (S : ScoreSystem H q) (x : Fin n) :
    S.DeltaScore x ≤ S.TScore x :=
  le_max_right 2 _

lemma eq_delta_DScore (S : ScoreSystem H q) {j : ℕ} (hj2 : 2 ≤ j) (hjq : j ≤ q)
    {f : Fin j → Fin n} (hf : Function.Injective f) :
    ∑ x ∈ commonNbrs H.hostG.graph f, (1 : ℝ) / S.DScore j x ≤ 2 * (n : ℝ) * H.p ^ j :=
  S.eq_delta j hj2 hjq f hf

lemma SScore_le_inv_p (S : ScoreSystem H q) (x : Fin n) : S.SScore x ≤ H.p⁻¹ :=
  min_le_left _ _

lemma SScore_le_DScore_rpow (S : ScoreSystem H q) {j : ℕ} (hj2 : 2 ≤ j) (hjq : j ≤ q)
    (x : Fin n) :
    S.SScore x ≤ (S.DScore j x) ^ (1 / ((j : ℝ) - 1)) := by
  refine le_trans (min_le_right _ _) ?_
  exact Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨hj2, hjq⟩)

lemma one_le_SScore (S : ScoreSystem H q) (hp1 : H.p ≤ 1) (x : Fin n) :
    1 ≤ S.SScore x := by
  unfold SScore
  refine le_min ?_ ?_
  · exact (one_le_inv₀ H.p_pos).mpr hp1
  · rw [Finset.le_inf'_iff]
    intro j hj
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    have hexp : 0 ≤ (1 : ℝ) / ((j : ℝ) - 1) := by
      have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
      have : (0 : ℝ) < (j : ℝ) - 1 := by linarith
      positivity
    exact Real.one_le_rpow (S.one_le_DScore j x) hexp

lemma SScore_nonneg (S : ScoreSystem H q) (x : Fin n) : 0 ≤ S.SScore x := by
  unfold SScore
  refine le_min (inv_nonneg.mpr (le_of_lt H.p_pos)) ?_
  rw [Finset.le_inf'_iff]
  intro j _
  exact Real.rpow_nonneg (le_of_lt (S.DScore_pos j x)) _

lemma SScore_rpow_le_DScore (S : ScoreSystem H q) {j : ℕ} (hj2 : 2 ≤ j) (hjq : j ≤ q)
    (x : Fin n) :
    (S.SScore x) ^ ((j : ℝ) - 1) ≤ S.DScore j x := by
  have hj_real : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
  have hj1_pos : (0 : ℝ) < (j : ℝ) - 1 := by linarith
  have hle := S.SScore_le_DScore_rpow hj2 hjq x
  calc
    (S.SScore x) ^ ((j : ℝ) - 1)
        ≤ ((S.DScore j x) ^ (1 / ((j : ℝ) - 1))) ^ ((j : ℝ) - 1) :=
          Real.rpow_le_rpow (S.SScore_nonneg x) hle (le_of_lt hj1_pos)
    _ = S.DScore j x := by
          rw [← Real.rpow_mul (le_of_lt (S.DScore_pos j x))]
          have hexp : 1 / ((j : ℝ) - 1) * ((j : ℝ) - 1) = 1 :=
            one_div_mul_cancel (ne_of_gt hj1_pos)
          rw [hexp, Real.rpow_one]

lemma SScore_le_DeltaScore_gamma (S : ScoreSystem H q) (x : Fin n) :
    S.SScore x ≤ (S.DeltaScore x) ^ (gamma q) :=
  S.SScore_le_DScore_rpow S.q_ge_two le_rfl x

lemma SScore_le_DeltaScore (S : ScoreSystem H q) (x : Fin n) :
    S.SScore x ≤ S.DeltaScore x := by
  have hle := S.SScore_le_DeltaScore_gamma x
  have hg : gamma q ≤ 1 := by
    unfold gamma
    have hq : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast S.q_ge_two
    have hden : (1 : ℝ) ≤ (q : ℝ) - 1 := by linarith
    exact (div_le_one (by linarith)).mpr hden
  exact le_trans hle (by
    calc
      (S.DeltaScore x) ^ (gamma q) ≤ (S.DeltaScore x) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (S.one_le_DeltaScore x) hg
      _ = S.DeltaScore x := Real.rpow_one _)

/-! ### Conditioned-List and Ordinary-Label Kernels (`eq:label`) -/

/-- Conditioned `j`-list kernel at `x`: `μ_j` conditioned on lying in `N_G(x)`
(`powers.tex`, Section 3.1). -/
noncomputable def conditionedListKernel (S : ScoreSystem H q) (j : ℕ) (x : Fin n)
    (f : Fin j → Fin n) : ℝ := by
  classical
  exact if ∀ i : Fin j, H.hostG.graph.Adj x (f i) then
    S.mu (H.hostG.side x) j f / S.WScore j x
  else 0

lemma WScore_pos (S : ScoreSystem H q) {j : ℕ} (hj2 : 2 ≤ j) (hjq : j ≤ q) (x : Fin n) :
    0 < S.WScore j x := by
  have hlow := S.W_lower j hj2 hjq x
  have hpos : 0 < S.c_unif * H.p ^ j := mul_pos S.c_unif_pos (pow_pos H.p_pos j)
  exact lt_of_lt_of_le hpos hlow

lemma conditionedListKernel_isProb (S : ScoreSystem H q) {j : ℕ} (hj2 : 2 ≤ j) (hjq : j ≤ q)
    (x : Fin n) : IsProb (S.conditionedListKernel j x) := by
  classical
  have hWpos := S.WScore_pos hj2 hjq x
  refine ⟨fun f => ?_, ?_⟩
  · unfold conditionedListKernel
    split_ifs
    · exact div_nonneg ((S.mu_isProb _ j hj2 hjq).1 f) (le_of_lt hWpos)
    · exact le_rfl
  · unfold conditionedListKernel
    have hsum : (∑ f : Fin j → Fin n,
        if ∀ i : Fin j, H.hostG.graph.Adj x (f i) then S.mu (H.hostG.side x) j f / S.WScore j x else 0) =
        S.WScore j x / S.WScore j x := by
      unfold WScore listCoverage prob
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun f _ => ?_
      by_cases hf : ∀ i : Fin j, H.hostG.graph.Adj x (f i)
      · simp [hf]
      · simp [hf]
    rw [hsum]
    exact div_self (ne_of_gt hWpos)

lemma conditionedListKernel_support (S : ScoreSystem H q) {j : ℕ} (hj2 : 2 ≤ j) (hjq : j ≤ q)
    (x : Fin n) {f : Fin j → Fin n} (hf : 0 < S.conditionedListKernel j x f) :
    IsNbrList H.hostG.graph x f := by
  classical
  unfold conditionedListKernel at hf
  by_cases hadj : ∀ i : Fin j, H.hostG.graph.Adj x (f i)
  · simp [hadj] at hf
    have hmu : 0 < S.mu (H.hostG.side x) j f := by
      by_contra h0
      have hm0 : S.mu (H.hostG.side x) j f = 0 :=
        le_antisymm (not_lt.mp h0) ((S.mu_isProb _ j hj2 hjq).1 f)
      rw [hm0, zero_div] at hf
      exact lt_irrefl 0 hf
    exact ⟨(S.mu_support _ j hj2 hjq f hmu).1, hadj⟩
  · simp [hadj] at hf

/-- Exact `eq:label` upper bound for a conditioned `j`-list (`powers.tex`, Section 3.1):
`K(f | x) ≤ max(1, 1/c_unif) * p^{-j} * μ_j(f) / D_j(x)`. -/
theorem conditionedListKernel_bound (S : ScoreSystem H q) {j : ℕ} (hj2 : 2 ≤ j) (hjq : j ≤ q)
    (x : Fin n) (f : Fin j → Fin n) :
    S.conditionedListKernel j x f ≤
      max 1 S.c_unif⁻¹ * (H.p ^ j)⁻¹ * S.mu (H.hostG.side x) j f / S.DScore j x := by
  classical
  have hWpos := S.WScore_pos hj2 hjq x
  have hpj : 0 < H.p ^ j := pow_pos H.p_pos j
  have hmu0 : 0 ≤ S.mu (H.hostG.side x) j f := (S.mu_isProb _ j hj2 hjq).1 f
  have hDpos := S.DScore_pos j x
  unfold conditionedListKernel
  split_ifs with hadj
  · suffices hinv : (S.WScore j x)⁻¹ ≤ max 1 S.c_unif⁻¹ * (H.p ^ j)⁻¹ / S.DScore j x by
      calc
        S.mu (H.hostG.side x) j f / S.WScore j x
            = S.mu (H.hostG.side x) j f * (S.WScore j x)⁻¹ := div_eq_mul_inv _ _
        _ ≤ S.mu (H.hostG.side x) j f * (max 1 S.c_unif⁻¹ * (H.p ^ j)⁻¹ / S.DScore j x) :=
              mul_le_mul_of_nonneg_left hinv hmu0
        _ = max 1 S.c_unif⁻¹ * (H.p ^ j)⁻¹ * S.mu (H.hostG.side x) j f / S.DScore j x := by ring
    rw [le_div_iff₀ hDpos]
    by_cases hbig : 1 ≤ S.WScore j x / H.p ^ j
    · have hD : S.DScore j x = S.WScore j x / H.p ^ j := max_eq_right hbig
      rw [hD]
      have h1 : (S.WScore j x)⁻¹ * (S.WScore j x / H.p ^ j) = 1 * (H.p ^ j)⁻¹ := by
        field_simp [ne_of_gt hWpos, ne_of_gt hpj]
      rw [h1]
      exact mul_le_mul_of_nonneg_right (le_max_left 1 _) (inv_nonneg.mpr (le_of_lt hpj))
    · push Not at hbig
      have hD : S.DScore j x = 1 := max_eq_left (le_of_lt hbig)
      rw [hD, mul_one]
      have hlow : S.c_unif * H.p ^ j ≤ S.WScore j x := S.W_lower j hj2 hjq x
      have h1 : (S.WScore j x)⁻¹ ≤ S.c_unif⁻¹ * (H.p ^ j)⁻¹ := by
        rw [← mul_inv]
        exact inv_anti₀ (mul_pos S.c_unif_pos hpj) hlow
      exact le_trans h1
        (mul_le_mul_of_nonneg_right (le_max_right 1 _) (inv_nonneg.mpr (le_of_lt hpj)))
  · have hC : 0 ≤ max 1 S.c_unif⁻¹ := le_trans zero_le_one (le_max_left 1 _)
    exact div_nonneg (mul_nonneg (mul_nonneg hC (inv_nonneg.mpr (le_of_lt hpj))) hmu0)
      (le_of_lt hDpos)

end ScoreSystem

/-- General `eq:label` comparison bound predicate (`powers.tex`, eq. (7)) for a local label
kernel `K` producing `r`-lists at a vertex `x`. -/
def LabelComparisonBound {n r : ℕ} (H : PrunedHost n)
    (K : Fin n → (Fin r → Fin n) → ℝ)
    (ρ : (Fin r → Fin n) → ℝ) (B : Fin n → ℝ) (C : ℝ) : Prop :=
  IsProb ρ ∧ (∀ x, 0 < B x) ∧
    ∀ x f, K x f ≤ C * (H.p ^ r)⁻¹ * ρ f / B x

/-- Ordinary single-label kernel (`P`-step in `H`). -/
noncomputable def ordinaryLabelKernel {n : ℕ} (H : PrunedHost n) (x : Fin n)
    (f : Fin 1 → Fin n) : ℝ :=
  H.transP x (f 0)

/-- Comparison probability for an ordinary single label on host side `b_lbl`. -/
noncomputable def ordinaryLabelComp {n : ℕ} (H : PrunedHost n) (b_lbl : Bool)
    (f : Fin 1 → Fin n) : ℝ :=
  H.nuClass b_lbl (f 0)

lemma ordinaryLabelComp_isProb {n : ℕ} (H : PrunedHost n) (b_lbl : Bool) :
    IsProb (ordinaryLabelComp H b_lbl) := by
  refine ⟨fun f => H.nuClass_nonneg b_lbl (f 0), ?_⟩
  let e : (Fin 1 → Fin n) ≃ Fin n := Equiv.funUnique (Fin 1) (Fin n)
  have hsum : ∑ f : Fin 1 → Fin n, ordinaryLabelComp H b_lbl f = ∑ v : Fin n, H.nuClass b_lbl v :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [hsum]
  exact (H.nuClass_isProb b_lbl).2

/-- Exact `eq:label` bound for an ordinary label at vertices of side `b_x`. -/
theorem ordinaryLabelKernel_bound {n : ℕ} (H : PrunedHost n) (b_x : Bool)
    {x : Fin n} (hx : H.hostG.side x = b_x) (f : Fin 1 → Fin n) :
    ordinaryLabelKernel H x f ≤
      (H.c_hi / H.c_lo ^ 2) * (H.p ^ 1)⁻¹ * ordinaryLabelComp H (!b_x) f / 1 := by
  rw [pow_one, div_one]
  unfold ordinaryLabelKernel ordinaryLabelComp
  by_cases hadj : H.subH.Adj x (f 0)
  · have hside : H.hostG.side (f 0) = !b_x := by
      have hne : H.hostG.side x ≠ H.hostG.side (f 0) := H.hostG.proper (H.subH_le hadj)
      rw [hx] at hne
      cases b_x <;> cases hf : H.hostG.side (f 0) <;> simp_all
    unfold PrunedHost.nuClass
    simp only [hside, ↓reduceIte]
    exact H.transP_le_inv_p_mul_nu x (f 0)
  · have h0 : H.transP x (f 0) = 0 := by classical simp [PrunedHost.transP, hadj]
    rw [h0]
    have h1 : 0 ≤ H.c_hi / H.c_lo ^ 2 := div_nonneg (le_of_lt H.c_hi_pos) (sq_nonneg _)
    have h2 : 0 ≤ H.p⁻¹ := inv_nonneg.mpr (le_of_lt H.p_pos)
    exact mul_nonneg (mul_nonneg h1 h2) (H.nuClass_nonneg _ _)

/-- Joint label law on a tree `I` given walk images `x : I → Fin n` when per-position labels
are drawn independently via kernels `K z (x z)`. -/
def indepLabelLaw {I : Type*} [Fintype I] {n : ℕ} {r : I → ℕ}
    (K : ∀ z : I, Fin n → (Fin (r z) → Fin n) → ℝ)
    (x : I → Fin n) (f : ∀ z : I, Fin (r z) → Fin n) : ℝ :=
  ∏ z : I, K z (x z) (f z)

lemma indepLabelLaw_nonneg {I : Type*} [Fintype I] {n : ℕ} {r : I → ℕ}
    {K : ∀ z : I, Fin n → (Fin (r z) → Fin n) → ℝ}
    (hK : ∀ z x g, 0 ≤ K z x g) (x : I → Fin n) (f : ∀ z : I, Fin (r z) → Fin n) :
    0 ≤ indepLabelLaw K x f :=
  Finset.prod_nonneg fun z _ => hK z (x z) (f z)

lemma indepLabelLaw_isProb {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} {r : I → ℕ}
    {K : ∀ z : I, Fin n → (Fin (r z) → Fin n) → ℝ} {x : I → Fin n}
    (hK : ∀ z, IsProb (K z (x z))) :
    IsProb (indepLabelLaw K x) := by
  refine ⟨fun f => Finset.prod_nonneg fun z _ => (hK z).1 (f z), ?_⟩
  unfold indepLabelLaw
  rw [← Fintype.prod_sum (fun z g => K z (x z) g)]
  exact Finset.prod_eq_one fun z _ => (hK z).2

/-! ### Section 4 Rank Threshold Parameters and Section 4.1 Branch Likelihood / Log-Slope -/

/-- Threshold slope `h = log τ / log(1 / p)` (`powers.tex`, eq. (8)). -/
noncomputable def slopeH (p tau : ℝ) : ℝ :=
  Real.log tau / Real.log (1 / p)

lemma slopeH_mem_Icc {p tau : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ht1 : 1 ≤ tau)
    (htp : tau ≤ p⁻¹) :
    0 ≤ slopeH p tau ∧ slopeH p tau ≤ 1 := by
  unfold slopeH
  have h1p : 1 < 1 / p := (one_lt_div hp0).mpr hp1
  have hlogp : 0 < Real.log (1 / p) := Real.log_pos h1p
  have hlogt0 : 0 ≤ Real.log tau := Real.log_nonneg ht1
  have hlogt1 : Real.log tau ≤ Real.log (1 / p) := by
    rw [one_div]
    exact Real.log_le_log (lt_of_lt_of_le zero_lt_one ht1) htp
  exact ⟨div_nonneg hlogt0 (le_of_lt hlogp), (div_le_one hlogp).mpr hlogt1⟩

/-- Fractional gap `ε = ⌊λ⌋ + 1 - λ ∈ (0, 1]` (`powers.tex`, eq. (8)). -/
noncomputable def epsOfLam (lam : ℝ) : ℝ :=
  ((Nat.floor lam : ℕ) + 1 : ℝ) - lam

lemma epsOfLam_mem_Ioc {lam : ℝ} (hlam : 0 ≤ lam) :
    0 < epsOfLam lam ∧ epsOfLam lam ≤ 1 := by
  unfold epsOfLam
  have h1 : (Nat.floor lam : ℝ) ≤ lam := Nat.floor_le hlam
  have h2 : lam < (Nat.floor lam : ℝ) + 1 := Nat.lt_floor_add_one lam
  exact ⟨by linarith, by linarith⟩

/-- Slope slack `ξ` as a function of `λ` (`powers.tex`, eq. (8)). -/
noncomputable def rankXi (lam : ℝ) : ℝ :=
  xi (Nat.floor lam) (epsOfLam lam)

/-- Comparison slope `α = γ + ξ` as a function of `λ` (`powers.tex`, eq. (8)). -/
noncomputable def rankAlpha (lam : ℝ) : ℝ :=
  alpha (Nat.floor lam) (epsOfLam lam)

/-- Rank interval condition `t ∈ [l_η(v), h_η(v)]` from Lemma 4 (`powers.tex`, Section 4):
both non-strict tails of `Δ` at `t` under a uniform `H`-neighbour of `v` have mass `≥ η`. -/
def InRankInterval {n q : ℕ} (H : PrunedHost n) (S : ScoreSystem H q)
    (η : ℝ) (v : Fin n) (t : ℝ) : Prop :=
  η ≤ lowerTail (H.transP v) S.DeltaScore t ∧ η ≤ upperTail (H.transP v) S.DeltaScore t

lemma InRankInterval.mono_eta {n q : ℕ} {H : PrunedHost n} {S : ScoreSystem H q}
    {η₁ η₂ : ℝ} (hη : η₁ ≤ η₂) {v : Fin n} {t : ℝ}
    (h : InRankInterval H S η₂ v t) : InRankInterval H S η₁ v t :=
  ⟨le_trans hη h.1, le_trans hη h.2⟩

/-- Marginal observation weight `σ_1(o) = ∑_v ν_{b_v}(v) L_v(o)` on an additional branch
whose first position lies on host side `b_v` (`powers.tex`, Section 4.1). -/
noncomputable def branchSigma1 {n : ℕ} {β : Type*} (H : PrunedHost n) (b_v : Bool)
    (L : Fin n → β → ℝ) (o : β) : ℝ :=
  ∑ v : Fin n, H.nuClass b_v v * L v o

/-- Branch likelihood ratio `r_o(u) = (∑_v P(u, v) L_v(o)) / σ_1(o)`
(`powers.tex`, Section 4.1). -/
noncomputable def branchLikRatio {n : ℕ} {β : Type*} (H : PrunedHost n) (b_v : Bool)
    (L : Fin n → β → ℝ) (o : β) (u : Fin n) : ℝ :=
  (∑ v : Fin n, H.transP u v * L v o) / branchSigma1 H b_v L o

/-- Smoothed branch likelihood `R_o(u) = (1 + r_o(u)) / 2` (`powers.tex`, Section 4.1). -/
noncomputable def branchSmoothRatio {n : ℕ} {β : Type*} (H : PrunedHost n) (b_v : Bool)
    (L : Fin n → β → ℝ) (o : β) (u : Fin n) : ℝ :=
  (1 + branchLikRatio H b_v L o u) / 2

/-- Clamped logarithmic slope `ℓ_o(u) = max(0, min(γ, log R_o(u) / log T(u)))`
(`powers.tex`, Section 4.1). -/
noncomputable def branchLogSlope {n q : ℕ} {β : Type*} (H : PrunedHost n) (S : ScoreSystem H q)
    (b_v : Bool) (L : Fin n → β → ℝ) (o : β) (u : Fin n) : ℝ :=
  max 0 (min (gamma q) (Real.log (branchSmoothRatio H b_v L o u) / Real.log (S.TScore u)))

lemma branchSigma1_nonneg {n : ℕ} {β : Type*} (H : PrunedHost n) (b_v : Bool)
    {L : Fin n → β → ℝ} (hL : ∀ v o, 0 ≤ L v o) (o : β) :
    0 ≤ branchSigma1 H b_v L o :=
  Finset.sum_nonneg fun v _ => mul_nonneg (H.nuClass_nonneg b_v v) (hL v o)

lemma branchLikRatio_nonneg {n : ℕ} {β : Type*} (H : PrunedHost n) (b_v : Bool)
    {L : Fin n → β → ℝ} (hL : ∀ v o, 0 ≤ L v o) (o : β) (u : Fin n) :
    0 ≤ branchLikRatio H b_v L o u :=
  div_nonneg (Finset.sum_nonneg fun v _ => mul_nonneg (H.transP_nonneg u v) (hL v o))
    (branchSigma1_nonneg H b_v hL o)

lemma half_le_branchSmoothRatio {n : ℕ} {β : Type*} (H : PrunedHost n) (b_v : Bool)
    {L : Fin n → β → ℝ} (hL : ∀ v o, 0 ≤ L v o) (o : β) (u : Fin n) :
    (1 / 2 : ℝ) ≤ branchSmoothRatio H b_v L o u := by
  unfold branchSmoothRatio
  linarith [branchLikRatio_nonneg H b_v hL o u]

lemma branchLikRatio_le_two_mul_smooth {n : ℕ} {β : Type*} (H : PrunedHost n) (b_v : Bool)
    (L : Fin n → β → ℝ) (o : β) (u : Fin n) :
    branchLikRatio H b_v L o u ≤ 2 * branchSmoothRatio H b_v L o u := by
  unfold branchSmoothRatio
  linarith

/-- Normalization `∑_u ν_{!b_v}(u) r_o(u) = 1` whenever `σ_1(o) > 0` (by reversibility). -/
theorem sum_nuClass_mul_branchLikRatio_eq_one {n : ℕ} {β : Type*} (H : PrunedHost n) (b_v : Bool)
    {L : Fin n → β → ℝ} {o : β} (hσ : 0 < branchSigma1 H b_v L o) :
    ∑ u : Fin n, H.nuClass (!b_v) u * branchLikRatio H b_v L o u = 1 := by
  unfold branchLikRatio
  simp_rw [mul_div_assoc', ← Finset.sum_div]
  have hnum : ∑ u : Fin n, H.nuClass (!b_v) u * ∑ v : Fin n, H.transP u v * L v o =
      branchSigma1 H b_v L o := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    unfold branchSigma1
    refine Finset.sum_congr rfl fun v _ => ?_
    have hterm : ∀ u : Fin n,
        H.nuClass (!b_v) u * (H.transP u v * L v o) =
          (H.nuClass b_v v * L v o) * H.transP v u := by
      intro u
      have hrev := H.nuClass_mul_transP_symm (!b_v) u v
      rw [Bool.not_not] at hrev
      calc
        H.nuClass (!b_v) u * (H.transP u v * L v o)
            = (H.nuClass (!b_v) u * H.transP u v) * L v o := by ring
        _ = (H.nuClass b_v v * H.transP v u) * L v o := by rw [hrev]
        _ = (H.nuClass b_v v * L v o) * H.transP v u := by ring
    simp_rw [hterm, ← Finset.mul_sum]
    by_cases hv : 0 < H.degH v
    · rw [(H.transP_isProb_of_degH_pos hv).2, mul_one]
    · have hnu0 : H.nuClass b_v v = 0 := by
        unfold PrunedHost.nuClass PrunedHost.nu
        have hd0 : H.degH v = 0 := by omega
        simp [hd0]
      rw [hnu0, zero_mul, zero_mul]
  rw [hnum]
  exact div_self (ne_of_gt hσ)

/-- Normalization `∑_u ν_{!b_v}(u) R_o(u) = 1` whenever `σ_1(o) > 0` (`powers.tex`, Section 5.3). -/
theorem sum_nuClass_mul_branchSmoothRatio_eq_one {n : ℕ} {β : Type*} (H : PrunedHost n) (b_v : Bool)
    {L : Fin n → β → ℝ} {o : β} (hσ : 0 < branchSigma1 H b_v L o) :
    ∑ u : Fin n, H.nuClass (!b_v) u * branchSmoothRatio H b_v L o u = 1 := by
  have hsplit : ∀ u : Fin n, H.nuClass (!b_v) u * branchSmoothRatio H b_v L o u =
      (1 / 2 : ℝ) * H.nuClass (!b_v) u +
        (1 / 2 : ℝ) * (H.nuClass (!b_v) u * branchLikRatio H b_v L o u) := by
    intro u; unfold branchSmoothRatio; ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [(H.nuClass_isProb (!b_v)).2, sum_nuClass_mul_branchLikRatio_eq_one H b_v hσ]
  ring

/-- Normalization `∑_o σ_1(o) r_o(u) = 1` at any `u` of positive `H`-degree on side `!b_v`
(`powers.tex`, Section 5.3). -/
theorem sum_branchSigma1_mul_branchLikRatio_eq_one {n : ℕ} {β : Type*} [Fintype β]
    (H : PrunedHost n) (b_v : Bool) {L : Fin n → β → ℝ} (hL : ∀ v, IsProb (L v))
    {u : Fin n} (hu_deg : 0 < H.degH u) (hu_side : H.hostG.side u = !b_v) :
    ∑ o : β, branchSigma1 H b_v L o * branchLikRatio H b_v L o u = 1 := by
  have hterm : ∀ o : β,
      branchSigma1 H b_v L o * branchLikRatio H b_v L o u = ∑ v : Fin n, H.transP u v * L v o := by
    intro o
    unfold branchLikRatio
    by_cases hσ : branchSigma1 H b_v L o = 0
    · rw [hσ, zero_mul]
      symm
      refine Finset.sum_eq_zero fun v _ => ?_
      by_cases hadj : H.subH.Adj u v
      · have hv_side : H.hostG.side v = b_v := by
          have hne : H.hostG.side u ≠ H.hostG.side v := H.hostG.proper (H.subH_le hadj)
          rw [hu_side] at hne
          cases b_v <;> cases hv : H.hostG.side v <;> simp_all
        have hv_deg : 0 < H.degH v := H.degH_pos_of_adj (H.subH.symm.symm _ _ hadj)
        have hv_nu_pos : 0 < H.nuClass b_v v := by
          unfold PrunedHost.nuClass PrunedHost.nu
          simp only [hv_side, ↓reduceIte]
          exact div_pos (Nat.cast_pos.mpr hv_deg) (Nat.cast_pos.mpr H.edgeCountH_pos)
        have hzero_term : H.nuClass b_v v * L v o = 0 := by
          have hle : H.nuClass b_v v * L v o ≤ branchSigma1 H b_v L o :=
            Finset.single_le_sum (fun w _ => mul_nonneg (H.nuClass_nonneg b_v w) ((hL w).1 o))
              (Finset.mem_univ v)
          have hge : 0 ≤ H.nuClass b_v v * L v o := mul_nonneg (le_of_lt hv_nu_pos) ((hL v).1 o)
          linarith
        rcases mul_eq_zero.mp hzero_term with hnu0 | hL0
        · exact False.elim (ne_of_gt hv_nu_pos hnu0)
        · rw [hL0, mul_zero]
      · have hp0 : H.transP u v = 0 := by classical simp [PrunedHost.transP, hadj]
        rw [hp0, zero_mul]
    · exact mul_div_cancel₀ _ hσ
  simp_rw [hterm]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, fun v => (hL v).2, mul_one]
  exact (H.transP_isProb_of_degH_pos hu_deg).2

lemma branchLogSlope_mem_Icc {n q : ℕ} {β : Type*} (H : PrunedHost n) (S : ScoreSystem H q)
    (b_v : Bool) (L : Fin n → β → ℝ) (o : β) (u : Fin n) :
    0 ≤ branchLogSlope H S b_v L o u ∧ branchLogSlope H S b_v L o u ≤ gamma q := by
  unfold branchLogSlope
  refine ⟨le_max_left 0 _, max_le (le_of_lt (gamma_pos S.q_ge_two)) (min_le_left _ _)⟩

/-- Lower bound `T(g)^{ℓ_o(g)} / 2 ≤ R_o(g)` (`powers.tex`, Section 5.3). -/
theorem TScore_rpow_logSlope_le_two_mul_smooth {n q : ℕ} {β : Type*}
    (H : PrunedHost n) (S : ScoreSystem H q) (b_v : Bool) {L : Fin n → β → ℝ}
    (hL : ∀ v o, 0 ≤ L v o) (o : β) (u : Fin n) :
    (S.TScore u) ^ (branchLogSlope H S b_v L o u) / 2 ≤ branchSmoothRatio H b_v L o u := by
  have hR_half : (1 / 2 : ℝ) ≤ branchSmoothRatio H b_v L o u :=
    half_le_branchSmoothRatio H b_v hL o u
  have hT2 : (2 : ℝ) ≤ S.TScore u := S.two_le_TScore u
  have hTpos : 0 < S.TScore u := S.TScore_pos u
  have hlogT_pos : 0 < Real.log (S.TScore u) := Real.log_pos (by linarith)
  by_cases hR1 : branchSmoothRatio H b_v L o u ≤ 1
  · have hlogR : Real.log (branchSmoothRatio H b_v L o u) ≤ 0 :=
      Real.log_nonpos (by linarith) hR1
    have hdiv : Real.log (branchSmoothRatio H b_v L o u) / Real.log (S.TScore u) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hlogR (le_of_lt hlogT_pos)
    have hslope0 : branchLogSlope H S b_v L o u = 0 := by
      unfold branchLogSlope
      exact max_eq_left (le_trans (min_le_right _ _) hdiv)
    rw [hslope0, Real.rpow_zero]
    linarith
  · push Not at hR1
    have hslope_le : branchLogSlope H S b_v L o u ≤
        Real.log (branchSmoothRatio H b_v L o u) / Real.log (S.TScore u) := by
      unfold branchLogSlope
      refine max_le ?_ (min_le_right _ _)
      exact div_nonneg (Real.log_nonneg (le_of_lt hR1)) (le_of_lt hlogT_pos)
    have hpow : (S.TScore u) ^ (branchLogSlope H S b_v L o u) ≤ branchSmoothRatio H b_v L o u := by
      calc
        (S.TScore u) ^ (branchLogSlope H S b_v L o u)
            ≤ (S.TScore u) ^ (Real.log (branchSmoothRatio H b_v L o u) / Real.log (S.TScore u)) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) hslope_le
        _ = Real.exp (Real.log (S.TScore u) *
              (Real.log (branchSmoothRatio H b_v L o u) / Real.log (S.TScore u))) :=
              Real.rpow_def_of_pos hTpos _
        _ = Real.exp (Real.log (branchSmoothRatio H b_v L o u)) := by
              rw [mul_div_cancel₀ _ (ne_of_gt hlogT_pos)]
        _ = branchSmoothRatio H b_v L o u := Real.exp_log (by linarith)
    linarith

/-- Upper bound `R_o(X) ≤ max(1, (1 + C)/2) * T(X)^{ℓ_o(X)}` whenever `r_o(X) ≤ C * Δ(X)^γ`
(`powers.tex`, Section 5.3). -/
theorem smooth_le_const_mul_TScore_rpow_logSlope {n q : ℕ} {β : Type*}
    (H : PrunedHost n) (S : ScoreSystem H q) (b_v : Bool) {L : Fin n → β → ℝ}
    (hL : ∀ v o, 0 ≤ L v o) (o : β) (u : Fin n) {C : ℝ} (hC : 0 ≤ C)
    (hr : branchLikRatio H b_v L o u ≤ C * (S.DeltaScore u) ^ (gamma q)) :
    branchSmoothRatio H b_v L o u ≤
      max 1 ((1 + C) / 2) * (S.TScore u) ^ (branchLogSlope H S b_v L o u) := by
  have hR_half : (1 / 2 : ℝ) ≤ branchSmoothRatio H b_v L o u :=
    half_le_branchSmoothRatio H b_v hL o u
  have hT2 : (2 : ℝ) ≤ S.TScore u := S.two_le_TScore u
  have hTpos : 0 < S.TScore u := S.TScore_pos u
  have hlogT_pos : 0 < Real.log (S.TScore u) := Real.log_pos (by linarith)
  have hslope0 : 0 ≤ branchLogSlope H S b_v L o u := (branchLogSlope_mem_Icc H S b_v L o u).1
  have hTpow_ge1 : 1 ≤ (S.TScore u) ^ (branchLogSlope H S b_v L o u) :=
    Real.one_le_rpow (by linarith) hslope0
  by_cases hR1 : branchSmoothRatio H b_v L o u ≤ 1
  · calc
      branchSmoothRatio H b_v L o u ≤ 1 := hR1
      _ = 1 * 1 := by ring
      _ ≤ max 1 ((1 + C) / 2) * (S.TScore u) ^ (branchLogSlope H S b_v L o u) :=
          mul_le_mul (le_max_left 1 _) hTpow_ge1 zero_le_one (le_trans zero_le_one (le_max_left 1 _))
  · push Not at hR1
    by_cases hcap : gamma q ≤ Real.log (branchSmoothRatio H b_v L o u) / Real.log (S.TScore u)
    · have hslope_eq : branchLogSlope H S b_v L o u = gamma q := by
        unfold branchLogSlope
        rw [min_eq_left hcap, max_eq_right (le_of_lt (gamma_pos S.q_ge_two))]
      rw [hslope_eq]
      have hD_le_T : (S.DeltaScore u) ^ (gamma q) ≤ (S.TScore u) ^ (gamma q) :=
        Real.rpow_le_rpow (le_of_lt (S.DeltaScore_pos u)) (S.DeltaScore_le_TScore u)
          (le_of_lt (gamma_pos S.q_ge_two))
      have hTgamma_ge1 : 1 ≤ (S.TScore u) ^ (gamma q) :=
        Real.one_le_rpow (by linarith) (le_of_lt (gamma_pos S.q_ge_two))
      have hR_le : branchSmoothRatio H b_v L o u ≤ ((1 + C) / 2) * (S.TScore u) ^ (gamma q) := by
        unfold branchSmoothRatio
        nlinarith
      exact le_trans hR_le
        (mul_le_mul_of_nonneg_right (le_max_right 1 _) (by positivity))
    · push Not at hcap
      have hq_nonneg : 0 ≤ Real.log (branchSmoothRatio H b_v L o u) / Real.log (S.TScore u) :=
        div_nonneg (Real.log_nonneg (le_of_lt hR1)) (le_of_lt hlogT_pos)
      have hslope_eq : branchLogSlope H S b_v L o u =
          Real.log (branchSmoothRatio H b_v L o u) / Real.log (S.TScore u) := by
        unfold branchLogSlope
        rw [min_eq_right (le_of_lt hcap), max_eq_right hq_nonneg]
      rw [hslope_eq, Real.rpow_def_of_pos hTpos, mul_div_cancel₀ _ (ne_of_gt hlogT_pos),
        Real.exp_log (by linarith)]
      calc
        branchSmoothRatio H b_v L o u
            = 1 * branchSmoothRatio H b_v L o u := (one_mul _).symm
        _ ≤ max 1 ((1 + C) / 2) * branchSmoothRatio H b_v L o u :=
            mul_le_mul_of_nonneg_right (le_max_left 1 _) (by linarith)

end BalancedTreePowers
