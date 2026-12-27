import BalancedTreePowers.Defs
import BalancedTreePowers.Prob
import BalancedTreePowers.Numerical
import BalancedTreePowers.Walk
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Setup: Reduction, Pruning, Registration, Diffusion Packing, and Pendant Test

Formalization of Section 2 (§2.1–§2.5) of *One root neighbour suffices for powers of
balanced trees* (`powers.tex`):

1. **§2.1 Reduction to a minimal connected interior piece:**
   * Independent `1/2`-marking helper (`card_markings_fixing`).
   * Prescribed bipartite gluing lemma (`gluing_prescribed_copy`).
   * Prescribed bipartite Kővári–Sós–Turán bound (`kST_bipartite_bound`), giving both
     the single-position `|I| = 1` bound and `p = d/n → 0`.
   * Connection between `ConnectedPiece` (`Walk.lean`) and `RootedTree` (`Defs.lean`):
     `piecePower`, `restrictSub`, `MinimalCounterexample`,
     `reduction_to_minimal_connected_piece`, and `theoremTwoStmt_of_no_minimalCounterexample`.
2. **§2.2 Pruning and sampling:**
   * `CounterexampleSeq`, `prune_counterexample_seq` (ratio-maximizing subgraph +
     high/low-degree pruning), `prune_edge_fraction` (positive-fraction edge pruning
     preserving `hostG`, `d`, `p`, `M`, and `ratio_sub`), `TwoStepEscapeSeq` (`eq:escape`),
     and `o(1)` distinctness/collision bounds for independent local label kernels.
3. **§2.3 Lemma 4 (Registration, `lem:reg`):**
   * `lemma_registration` via maximal group registers, conflict-degree cap, conflict-graph
     independent `1/2`-marking, and greedy packing of `k` disjoint interiors.
4. **§2.4 Prediction and greedy packing (`sec:predict`):**
   * `registration_of_diffuse_component`.
5. **§2.5 Pendant test (`eq:pendant`):**
   * `pendant_common_nbrs_bounded`, `pendant_ordinary_star_bounded`, and
     `pendant_roots_eq_floor` (`r = ⌊λ⌋`).
-/

namespace BalancedTreePowers

open Finset SimpleGraph Filter

/-! ## Helper Combinatorics: Induced Subgraphs, 1/2-Marking, Peeling, and Kővári–Sós–Turán -/

/-- Vertices of a bipartite graph on side `b : Bool`. -/
def BipartiteGraph.sideFinset {V : Type*} [Fintype V] [DecidableEq V]
    (H : BipartiteGraph V) (b : Bool) : Finset V :=
  Finset.univ.filter (fun v => H.side v = b)

lemma BipartiteGraph.isBipartiteWith_sides {V : Type*} [Fintype V] [DecidableEq V]
    (H : BipartiteGraph V) (b : Bool) :
    H.graph.IsBipartiteWith (H.sideFinset b : Set V) (H.sideFinset (!b) : Set V) where
  disjoint := by
    rw [Set.disjoint_left]
    intro v hv1 hv2
    simp only [Finset.mem_coe, sideFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
    cases b <;> simp_all
  mem_of_adj := by
    intro u v hadj
    have hne : H.side u ≠ H.side v := H.proper hadj
    simp only [Finset.mem_coe, sideFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hb : b <;> cases hu : H.side u <;> cases hv : H.side v <;> simp_all

lemma BipartiteGraph.sum_deg_side_eq_edgeCount {V : Type*} [Fintype V] [DecidableEq V]
    (H : BipartiteGraph V) (b : Bool) :
    ∑ v ∈ H.sideFinset b, (by classical exact H.graph.degree v) = edgeCount H.graph := by
  classical
  have h := SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges (H.isBipartiteWith_sides b)
  rw [edgeCount_eq_card_edgeFinset, ← h]

/-- Flipping the 2-coloring of a bipartite graph by `b : Bool`. -/
def BipartiteGraph.flipSide {V : Type*} (F : BipartiteGraph V) (b : Bool) : BipartiteGraph V where
  graph := F.graph
  side := fun v => xor (F.side v) b
  proper := fun _ _ hadj => by
    have h := F.proper hadj
    cases b <;> cases hu : F.side _ <;> cases hv : F.side _ <;> simp_all

lemma hasPrescribedCopy_flipSide_iff {V W : Type*} (H : BipartiteGraph W) (F : BipartiteGraph V)
    (b flip : Bool) :
    HasPrescribedCopy H (F.flipSide b) flip ↔ HasPrescribedCopy H F (xor b flip) := by
  unfold HasPrescribedCopy BipartiteGraph.flipSide
  constructor <;> rintro ⟨f, hf, hcol⟩ <;> refine ⟨f, hf, fun v => ?_⟩
  · simpa [Bool.xor_assoc] using hcol v
  · simpa [Bool.xor_assoc] using hcol v

lemma exBipartite_flipSide {V : Type*} (n : ℕ) (F : BipartiteGraph V) (b flip : Bool) :
    exBipartite n (F.flipSide b) flip = exBipartite n F (xor b flip) := by
  unfold exBipartite
  congr 1
  ext m
  simp [hasPrescribedCopy_flipSide_iff]

/-- Equivalence of `BipartiteGraph`s preserving adjacency and sides preserves `HasPrescribedCopy`. -/
lemma hasPrescribedCopy_congr_equiv {V₁ V₂ W : Type*} (H : BipartiteGraph W)
    (F₁ : BipartiteGraph V₁) (F₂ : BipartiteGraph V₂) (flip : Bool)
    (e : V₁ ≃ V₂)
    (hadj : ∀ u v : V₁, F₁.graph.Adj u v ↔ F₂.graph.Adj (e u) (e v))
    (hside : ∀ u : V₁, F₁.side u = F₂.side (e u)) :
    HasPrescribedCopy H F₁ flip ↔ HasPrescribedCopy H F₂ flip := by
  constructor
  · rintro ⟨f, hf_inj, hf_col⟩
    refine ⟨⟨fun v => f (e.symm v), fun h => f.map_rel' ?_⟩,
      hf_inj.comp e.symm.injective, fun v => ?_⟩
    · rw [hadj]; simpa using h
    · change H.side (f (e.symm v)) = xor (F₂.side v) flip
      rw [hf_col (e.symm v), hside (e.symm v), e.apply_symm_apply]
  · rintro ⟨f, hf_inj, hf_col⟩
    refine ⟨⟨fun u => f (e u), fun h => f.map_rel' ((hadj _ _).mp h)⟩,
      hf_inj.comp e.injective, fun u => ?_⟩
    change H.side (f (e u)) = xor (F₁.side u) flip
    rw [hf_col (e u), hside u]

lemma exBipartite_congr_equiv {V₁ V₂ : Type*} (n : ℕ)
    (F₁ : BipartiteGraph V₁) (F₂ : BipartiteGraph V₂) (flip : Bool)
    (e : V₁ ≃ V₂)
    (hadj : ∀ u v : V₁, F₁.graph.Adj u v ↔ F₂.graph.Adj (e u) (e v))
    (hside : ∀ u : V₁, F₁.side u = F₂.side (e u)) :
    exBipartite n F₁ flip = exBipartite n F₂ flip := by
  unfold exBipartite
  congr 1
  ext m
  simp [hasPrescribedCopy_congr_equiv _ F₁ F₂ flip e hadj hside]

lemma edgeCount_induce_eq_card_filter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) :
    edgeCount (G.induce (S : Set V)) =
      (by classical exact (G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ S)).card) := by
  classical
  rw [edgeCount_eq_card_edgeFinset]
  refine Finset.card_bij
    (fun e _ => Sym2.map (fun x : { v : V // v ∈ S } => x.1) e) ?_ ?_ ?_
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_filter,
        Sym2.map_mk] at he ⊢
      refine ⟨he, fun w hw => ?_⟩
      rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact u.2
      · exact v.2
  · intro e₁ _ e₂ _ h
    exact Sym2.map.injective Subtype.val_injective h
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      have hu : u ∈ S := he.2 u (Sym2.mem_mk_left u v)
      have hv : v ∈ S := he.2 v (Sym2.mem_mk_right u v)
      refine ⟨s(⟨u, hu⟩, ⟨v, hv⟩), ?_, by simp⟩
      simpa [SimpleGraph.mem_edgeFinset] using he.1

lemma edgeCount_induce_erase {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) {v : V} (hv : v ∈ S) :
    edgeCount (G.induce (S : Set V)) =
      edgeCount (G.induce ((S.erase v : Finset V) : Set V)) +
        (by classical exact (G.induce (S : Set V)).degree ⟨v, hv⟩) := by
  classical
  rw [edgeCount_induce_eq_card_filter, edgeCount_induce_eq_card_filter]
  let E_S := G.edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ S)
  let E_no := E_S.filter (fun e => v ∉ e)
  let E_yes := E_S.filter (fun e => v ∈ e)
  have hpart : E_S.card = E_no.card + E_yes.card := by
    have := Finset.card_filter_add_card_filter_not (s := E_S) (p := fun e => v ∈ e)
    change E_yes.card + E_no.card = E_S.card at this
    omega
  have hno_eq : E_no = G.edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ S.erase v) := by
    ext e
    simp only [E_no, E_S, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨he, hall⟩, hnot⟩
      exact ⟨he, fun w hw => ⟨fun h => hnot (h ▸ hw), hall w hw⟩⟩
    · rintro ⟨he, hall⟩
      refine ⟨⟨he, fun w hw => (hall w hw).2⟩, fun hvmem => (hall v hvmem).1 rfl⟩
  have hyes_eq : E_yes.card = (G.induce (S : Set V)).degree ⟨v, hv⟩ := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun (u : { w : V // w ∈ S }) _ => s(v, u.1)) ?_ ?_ ?_ |>.symm
    · intro u hu
      rw [SimpleGraph.mem_neighborFinset] at hu
      simp only [E_yes, E_S, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet]
      refine ⟨⟨hu, fun w hw => ?_⟩, Sym2.mem_mk_left _ _⟩
      rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact hv
      · exact u.2
    · intro u₁ hu₁ u₂ hu₂ heq
      rw [SimpleGraph.mem_neighborFinset] at hu₁ hu₂
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Subtype.ext h2
      · exfalso
        have hne : v ≠ u₁.1 := G.ne_of_adj hu₁
        exact hne (by
          have h2 : u₁.1 = v := by
            rcases Sym2.eq_iff.mp heq with ⟨_, _⟩ | ⟨_, h2'⟩
            · exact (G.ne_of_adj hu₂ h1).elim
            · exact h2'
          exact h2.symm)
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
        simp only [E_yes, E_S, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
          SimpleGraph.mem_edgeSet] at he
        rcases Sym2.mem_iff.mp he.2 with rfl | rfl
        · have hb : b ∈ S := he.1.2 b (Sym2.mem_mk_right _ _)
          refine ⟨⟨b, hb⟩, ?_, rfl⟩
          rw [SimpleGraph.mem_neighborFinset]; exact he.1.1
        · have ha : a ∈ S := he.1.2 a (Sym2.mem_mk_left _ _)
          refine ⟨⟨a, ha⟩, ?_, Sym2.eq_swap⟩
          rw [SimpleGraph.mem_neighborFinset]; exact G.symm.symm _ _ he.1.1
  rw [← hno_eq, ← hyes_eq]
  exact hpart

/-- Minimal-subset low-degree peeling: for any graph `G` on `V` and threshold `t : ℝ`,
there exists a subset `S ⊆ Finset.univ` with `e(G[S]) ≥ e(G) - t * (|V| - |S|)` whose
induced minimum degree is at least `t`. -/
theorem exists_peeled_min_degree_subset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (t : ℝ) :
    ∃ S : Finset V,
      (edgeCount G : ℝ) - t * ((Fintype.card V - S.card : ℕ) : ℝ) ≤
        (edgeCount (G.induce (S : Set V)) : ℝ) ∧
      ∀ v (hv : v ∈ S),
        t ≤ ((by classical exact (G.induce (S : Set V)).degree ⟨v, hv⟩ : ℕ) : ℝ) := by
  classical
  let Good : Finset (Finset V) :=
    Finset.univ.filter (fun S =>
      (edgeCount G : ℝ) - t * ((Fintype.card V - S.card : ℕ) : ℝ) ≤
        (edgeCount (G.induce (S : Set V)) : ℝ))
  have huniv_mem : Finset.univ ∈ Good := by
    simp only [Good, Finset.mem_filter, Finset.mem_univ, Finset.card_univ, Nat.sub_self,
      Nat.cast_zero, mul_zero, sub_zero, true_and]
    rw [edgeCount_induce_eq_card_filter, edgeCount_eq_card_edgeFinset]
    have hfilt : G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ (Finset.univ : Finset V)) =
        G.edgeFinset := by
      ext e; simp
    rw [hfilt]
  obtain ⟨S, hSmem, hSmin⟩ := Finset.exists_min_image Good Finset.card ⟨Finset.univ, huniv_mem⟩
  have hScond : (edgeCount G : ℝ) - t * ((Fintype.card V - S.card : ℕ) : ℝ) ≤
      (edgeCount (G.induce (S : Set V)) : ℝ) := (Finset.mem_filter.mp hSmem).2
  refine ⟨S, hScond, fun v hv => ?_⟩
  by_contra hlt
  push Not at hlt
  let S' := S.erase v
  have hcard_lt : S'.card < S.card := Finset.card_erase_lt_of_mem hv
  have hcard_eq : S'.card + 1 = S.card := by
    have := Finset.card_erase_add_one hv
    exact this
  have hS_le : S.card ≤ Fintype.card V := Finset.card_le_univ S
  have hsub_eq : (Fintype.card V - S'.card : ℕ) = (Fintype.card V - S.card : ℕ) + 1 := by omega
  have hedge : (edgeCount (G.induce (S : Set V)) : ℝ) =
      (edgeCount (G.induce (S' : Set V)) : ℝ) +
        ((G.induce (S : Set V)).degree ⟨v, hv⟩ : ℝ) := by
    exact_mod_cast edgeCount_induce_erase G S hv
  have hS'_mem : S' ∈ Good := by
    simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hsub_eq, Nat.cast_add, Nat.cast_one]
    linarith
  have hle := hSmin S' hS'_mem
  omega

/-- Induced bipartite graph on a subset `S ⊆ V`, transported to `Fin S.card`. -/
noncomputable def BipartiteGraph.induceFin {V : Type*} [Fintype V] [DecidableEq V]
    (H : BipartiteGraph V) (S : Finset V) : BipartiteHost S.card := by
  classical
  let e : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  exact {
    graph := {
      Adj := fun i j => H.graph.Adj (e.symm i).1 (e.symm j).1
      symm := ⟨fun _ _ h => H.graph.symm.symm _ _ h⟩
      loopless := ⟨fun i h => H.graph.loopless.irrefl _ h⟩
    }
    side := fun i => H.side (e.symm i).1
    proper := fun _ _ h => H.proper h
  }

lemma BipartiteGraph.edgeCount_induceFin {V : Type*} [Fintype V] [DecidableEq V]
    (H : BipartiteGraph V) (S : Finset V) :
    edgeCount (H.induceFin S).graph = edgeCount (H.graph.induce (S : Set V)) := by
  classical
  let e : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  rw [edgeCount_eq_card_edgeFinset, edgeCount_eq_card_edgeFinset]
  refine Finset.card_bij (fun x _ => Sym2.map e.symm x) ?_ ?_ ?_
  · intro x hx
    induction x using Sym2.ind with
    | _ i j =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Sym2.map_mk] at hx ⊢
      exact hx
  · intro x₁ _ x₂ _ h
    exact (Sym2.map.injective e.symm.injective) h
  · intro y hy
    refine ⟨Sym2.map e y, ?_, ?_⟩
    · induction y using Sym2.ind with
      | _ u v =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Sym2.map_mk] at hy ⊢
        simpa [induceFin, e] using hy
    · rw [Sym2.map_map]
      simp

lemma BipartiteGraph.hasPrescribedCopy_of_induceFin {V W : Type*} [Fintype V] [DecidableEq V]
    {H : BipartiteGraph V} {F : BipartiteGraph W} {flip : Bool} {S : Finset V}
    (hc : HasPrescribedCopy (H.induceFin S) F flip) : HasPrescribedCopy H F flip := by
  classical
  let e : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  rcases hc with ⟨f, hf_inj, hf_col⟩
  refine ⟨⟨fun w => (e.symm (f w)).1, fun hadj => f.map_rel' hadj⟩, ?_, ?_⟩
  · intro w₁ w₂ h
    exact hf_inj (e.symm.injective (Subtype.ext h))
  · intro w
    simpa [induceFin, e] using hf_col w

/-- Independent `1/2`-marking count: out of all `2^|V|` Boolean markings `m : V → Bool`,
fixing `m = true` on `T` and `m = false` on disjoint `F` leaves `2^(|V| - |T| - |F|)` markings. -/
lemma card_markings_fixing {V : Type*} [Fintype V] [DecidableEq V]
    (T F : Finset V) (hdisj : Disjoint T F) :
    (Finset.univ.filter (fun m : V → Bool =>
      (∀ v ∈ T, m v = true) ∧ (∀ v ∈ F, m v = false))).card * 2 ^ (T.card + F.card) =
      Fintype.card (V → Bool) := by
  classical
  let U : Finset V := Finset.univ \ (T ∪ F)
  have hcardU : U.card + (T.card + F.card) = Fintype.card V := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (T ∪ F))
    rw [Finset.card_univ, Finset.card_union_of_disjoint hdisj] at h1
    exact h1
  let S := Finset.univ.filter (fun m : V → Bool =>
    (∀ v ∈ T, m v = true) ∧ (∀ v ∈ F, m v = false))
  have hbij : S.card = Fintype.card (U → Bool) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun m _ => fun u : U => m u.1) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro m₁ hm₁ m₂ hm₂ heq
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hm₁ hm₂
      funext v
      by_cases hvT : v ∈ T
      · rw [hm₁.1 v hvT, hm₂.1 v hvT]
      · by_cases hvF : v ∈ F
        · rw [hm₁.2 v hvF, hm₂.2 v hvF]
        · have hvU : v ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, by simp [hvT, hvF]⟩
          exact congrFun heq ⟨v, hvU⟩
    · intro g _
      let m : V → Bool := fun v =>
        if hvU : v ∈ U then g ⟨v, hvU⟩
        else if v ∈ T then true else false
      refine ⟨m, ?_, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun v hvT => ?_, fun v hvF => ?_⟩
        · have hvnotU : v ∉ U := by simp [U, hvT]
          simp [m, hvnotU, hvT]
        · have hvnotU : v ∉ U := by simp [U, hvF]
          have hvnotT : v ∉ T := Finset.disjoint_right.mp hdisj hvF
          simp [m, hvnotU, hvnotT]
      · funext ⟨v, hvU⟩
        simp [m, hvU]
  rw [hbij, Fintype.card_fun, Fintype.card_coe, Fintype.card_bool, Fintype.card_fun,
    Fintype.card_bool, ← pow_add, hcardU]

/-- Number of injective functions `Fin k → α` taking values in `S : Finset α` equals
`S.card.descFactorial k`. -/
lemma card_injective_into_finset {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (k : ℕ) :
    (Finset.univ.filter (fun f : Fin k → α => Function.Injective f ∧ ∀ i, f i ∈ S)).card =
      S.card.descFactorial k := by
  classical
  induction k with
  | zero =>
    have h1 : (Finset.univ.filter (fun f : Fin 0 → α =>
        Function.Injective f ∧ ∀ i, f i ∈ S)) = Finset.univ := by
      ext f; simp [Function.Injective]
    rw [h1, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero, Nat.descFactorial_zero]
  | succ k ih =>
    let A := Finset.univ.filter (fun f : Fin (k + 1) → α => Function.Injective f ∧ ∀ i, f i ∈ S)
    let B := Finset.univ.filter (fun f : Fin k → α => Function.Injective f ∧ ∀ i, f i ∈ S)
    have hfiber : ∀ g ∈ B,
        (A.filter (fun f => (fun i : Fin k => f i.castSucc) = g)).card = S.card - k := by
      intro g hg
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hg
      let img := Finset.univ.image g
      have himg_sub : img ⊆ S := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        exact hg.2 i
      have himg_card : img.card = k := by
        rw [Finset.card_image_of_injective _ hg.1, Finset.card_univ, Fintype.card_fin]
      have hbij : (A.filter (fun f => (fun i : Fin k => f i.castSucc) = g)).card =
          (S \ img).card := by
        refine Finset.card_bij (fun f _ => f (Fin.last k)) ?_ ?_ ?_
        · intro f hf
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hf
          rw [Finset.mem_sdiff]
          refine ⟨hf.1.2 (Fin.last k), ?_⟩
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
          have hgi : f i.castSucc = f (Fin.last k) := by
            rw [← hi]; exact congrFun hf.2 i
          exact (Fin.castSucc_ne_last i) (hf.1.1 hgi)
        · intro f₁ hf₁ f₂ hf₂ heq
          simp only [Finset.mem_filter] at hf₁ hf₂
          funext i
          refine Fin.lastCases heq (fun j => ?_) i
          rw [congrFun hf₁.2 j, congrFun hf₂.2 j]
        · intro x hx
          rw [Finset.mem_sdiff] at hx
          let f : Fin (k + 1) → α := Fin.snoc g x
          refine ⟨f, ?_, by simp [f]⟩
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · intro i j
            refine Fin.lastCases ?_ (fun i' => ?_) i
            · refine Fin.lastCases (fun _ => rfl) (fun j' hij => ?_) j
              simp only [f, Fin.snoc_last, Fin.snoc_castSucc] at hij
              exact False.elim (hx.2 (Finset.mem_image.mpr ⟨j', Finset.mem_univ _, hij.symm⟩))
            · refine Fin.lastCases (fun hij => ?_) (fun j' hij => ?_) j
              · simp only [f, Fin.snoc_last, Fin.snoc_castSucc] at hij
                exact False.elim (hx.2 (Finset.mem_image.mpr ⟨i', Finset.mem_univ _, hij⟩))
              · simp only [f, Fin.snoc_castSucc] at hij
                exact congrArg Fin.castSucc (hg.1 hij)
          · intro i
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simpa [f] using hx.1
            · simpa [f] using hg.2 j
          · funext i
            simp [f]
      rw [hbij, Finset.card_sdiff_of_subset himg_sub, himg_card]
    have hpart : A.card = ∑ g ∈ B, (A.filter (fun f => (fun i : Fin k => f i.castSucc) = g)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext f
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · intro hf
          refine ⟨fun i => f i.castSucc, ?_, hf, rfl⟩
          simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
          exact ⟨fun i j hij => Fin.castSucc_injective k (hf.1 hij), fun i => hf.2 i.castSucc⟩
        · rintro ⟨_, _, hf, _⟩; exact hf
      · intro g₁ _ g₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro f hf1 hf2
        simp only [Finset.mem_filter] at hf1 hf2
        exact hne (hf1.2.symm.trans hf2.2)
    rw [hpart, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, ih,
      Nat.descFactorial_succ, mul_comm]

lemma sub_pow_le_descFactorial (m k : ℕ) : (m - k) ^ k ≤ m.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ]
    have hle1 : m - (k + 1) ≤ m - k := by omega
    have hle2 : (m - (k + 1)) ^ k ≤ (m - k) ^ k := Nat.pow_le_pow_left hle1 k
    calc
      (m - (k + 1)) ^ (k + 1) = (m - (k + 1)) * (m - (k + 1)) ^ k := by rw [pow_succ']
      _ ≤ (m - k) * (m - k) ^ k := Nat.mul_le_mul hle1 hle2
      _ ≤ (m - k) * m.descFactorial k := Nat.mul_le_mul_left _ ih

/-- Prescribed bipartite Kővári–Sós–Turán bound: if a bipartite host `H` on `Fin n` has no
complete bipartite subgraph `K_{a, b}` with `a` vertices on side `!s_c` and `b` vertices on
side `s_c`, then `e(H) ≤ (a + b) * n^(2 - 1/a)`. -/
theorem kST_bipartite_bound {n a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (s_c : Bool)
    (H : BipartiteHost n)
    (hfree : ¬ ∃ (A B : Finset (Fin n)), A.card = a ∧ B.card = b ∧
      (∀ u ∈ A, H.side u = !s_c) ∧ (∀ v ∈ B, H.side v = s_c) ∧
      ∀ u ∈ A, ∀ v ∈ B, H.graph.Adj v u) :
    (edgeCount H.graph : ℝ) ≤ ((a : ℝ) + (b : ℝ)) * (n : ℝ) ^ (2 - 1 / (a : ℝ)) := by
  classical
  by_cases hn0 : n = 0
  · subst hn0
    rw [edgeCount_eq_zero_of_card_le_one H.graph (by simp), Nat.cast_zero]
    positivity
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hb_ge1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  let S_c := H.sideFinset s_c
  let L_set := Finset.univ.filter (fun f : Fin a → Fin n =>
    Function.Injective f ∧ ∀ i, H.side (f i) = !s_c)
  have hcommon_le : ∀ f ∈ L_set,
      (S_c.filter (fun v => ∀ i, H.graph.Adj v (f i))).card ≤ b := by
    intro f hf
    by_contra hgt
    push Not at hgt
    have hge : b ≤ (S_c.filter (fun v => ∀ i, H.graph.Adj v (f i))).card := le_of_lt hgt
    obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hge
    simp only [L_set, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    let A := Finset.univ.image f
    have hAcard : A.card = a := by
      rw [Finset.card_image_of_injective _ hf.1, Finset.card_univ, Fintype.card_fin]
    apply hfree
    refine ⟨A, B, hAcard, hBcard, ?_, ?_, ?_⟩
    · intro u hu
      rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
      exact hf.2 i
    · intro v hv
      have hv' := hBsub hv
      simp only [S_c, BipartiteGraph.sideFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hv'
      exact hv'.1
    · intro u hu v hv
      rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
      exact (Finset.mem_filter.mp (hBsub hv)).2 i
  have hdouble : ∑ v ∈ S_c, (H.graph.degree v).descFactorial a ≤ b * n ^ a := by
    have h1 : ∑ v ∈ S_c, (H.graph.degree v).descFactorial a =
        ∑ v ∈ S_c, (L_set.filter (fun f => ∀ i, H.graph.Adj v (f i))).card := by
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← card_injective_into_finset]
      congr 1
      ext f
      simp only [L_set, Finset.mem_filter, Finset.mem_univ, true_and,
        SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨hinj, hadj⟩
        refine ⟨⟨hinj, fun i => ?_⟩, hadj⟩
        have hvs : H.side v = s_c := (Finset.mem_filter.mp hv).2
        have hne := H.proper (hadj i)
        rw [hvs] at hne
        cases s_c <;> cases hs : H.side (f i) <;> simp_all
      · rintro ⟨⟨hinj, _⟩, hadj⟩
        exact ⟨hinj, hadj⟩
    rw [h1]
    have hcomm : ∑ v ∈ S_c, (L_set.filter (fun f => ∀ i, H.graph.Adj v (f i))).card =
        ∑ f ∈ L_set, (S_c.filter (fun v => ∀ i, H.graph.Adj v (f i))).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [hcomm]
    calc
      ∑ f ∈ L_set, (S_c.filter (fun v => ∀ i, H.graph.Adj v (f i))).card
          ≤ ∑ _f ∈ L_set, b := Finset.sum_le_sum hcommon_le
      _ = L_set.card * b := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ n ^ a * b := by
            have hL : L_set.card ≤ n ^ a := by
              have := Finset.card_le_univ L_set
              simpa [Fintype.card_fun, Fintype.card_fin] using this
            exact Nat.mul_le_mul_right b hL
      _ = b * n ^ a := mul_comm _ _
  let x : Fin n → ℝ := fun v => ((H.graph.degree v - a : ℕ) : ℝ)
  have hx_nonneg : ∀ v ∈ S_c, 0 ≤ x v := fun v _ => Nat.cast_nonneg _
  have hsum_pow : ∑ v ∈ S_c, (x v) ^ a ≤ (b : ℝ) * (n : ℝ) ^ a := by
    have hnat : ∑ v ∈ S_c, (H.graph.degree v - a) ^ a ≤ b * n ^ a :=
      le_trans (Finset.sum_le_sum fun v _ => sub_pow_le_descFactorial (H.graph.degree v) a) hdouble
    have hcast : ((∑ v ∈ S_c, (H.graph.degree v - a) ^ a : ℕ) : ℝ) ≤ ((b * n ^ a : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simpa [x] using hcast
  have hsum_x : ∑ v ∈ S_c, x v ≤ (b : ℝ) * (n : ℝ) ^ (2 - 1 / (a : ℝ)) := by
    by_cases ha1 : a = 1
    · subst ha1
      have hpow1 : (2 : ℝ) - 1 / ((1 : ℕ) : ℝ) = 1 := by norm_num
      rw [hpow1, Real.rpow_one]
      simpa using hsum_pow
    · have ha_gt1 : (1 : ℝ) < (a : ℝ) := by exact_mod_cast (show 1 < a by omega)
      have hθ0 : (0 : ℝ) < 1 / (a : ℝ) := div_pos zero_lt_one ha_pos
      have hθ1 : 1 / (a : ℝ) < 1 := (div_lt_one ha_pos).mpr ha_gt1
      have hhold := holder_rpow_weighted S_c (w := fun _ => (1 : ℝ))
        (f := fun v => (x v) ^ a) (θ := 1 / (a : ℝ)) hθ0 hθ1
        (fun _ _ => zero_le_one) (fun v hv => pow_nonneg (hx_nonneg v hv) a)
      have hlhs : ∑ v ∈ S_c, (1 : ℝ) * ((x v) ^ a) ^ (1 / (a : ℝ)) = ∑ v ∈ S_c, x v := by
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [one_mul, ← Real.rpow_natCast, ← Real.rpow_mul (hx_nonneg v hv),
          mul_one_div_cancel (ne_of_gt ha_pos), Real.rpow_one]
      rw [hlhs] at hhold
      have hcard_le : (∑ _v ∈ S_c, (1 : ℝ)) ≤ (n : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast (show S_c.card ≤ n by simpa using Finset.card_le_univ S_c)
      have hsum1 : ∑ v ∈ S_c, (1 : ℝ) * (x v) ^ a = ∑ v ∈ S_c, (x v) ^ a := by simp
      rw [hsum1] at hhold
      have hterm1 : (∑ _v ∈ S_c, (1 : ℝ)) ^ (1 - 1 / (a : ℝ)) ≤ (n : ℝ) ^ (1 - 1 / (a : ℝ)) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => zero_le_one) hcard_le (by linarith)
      have hterm2 : (∑ v ∈ S_c, (x v) ^ a) ^ (1 / (a : ℝ)) ≤
          ((b : ℝ) * (n : ℝ) ^ a) ^ (1 / (a : ℝ)) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun v hv => pow_nonneg (hx_nonneg v hv) a)
          hsum_pow (le_of_lt hθ0)
      have hbn : ((b : ℝ) * (n : ℝ) ^ a) ^ (1 / (a : ℝ)) = (b : ℝ) ^ (1 / (a : ℝ)) * (n : ℝ) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
          ← Real.rpow_mul (by positivity), mul_one_div_cancel (ne_of_gt ha_pos), Real.rpow_one]
      have hb_pow : (b : ℝ) ^ (1 / (a : ℝ)) ≤ (b : ℝ) := by
        calc
          (b : ℝ) ^ (1 / (a : ℝ)) ≤ (b : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hb_ge1 (le_of_lt hθ1)
          _ = (b : ℝ) := Real.rpow_one _
      have hn_comb : (n : ℝ) ^ (1 - 1 / (a : ℝ)) * (n : ℝ) = (n : ℝ) ^ (2 - 1 / (a : ℝ)) := by
        have hpos : (0 : ℝ) < (n : ℝ) := by linarith
        calc
          (n : ℝ) ^ (1 - 1 / (a : ℝ)) * (n : ℝ)
              = (n : ℝ) ^ (1 - 1 / (a : ℝ)) * (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (n : ℝ) ^ ((1 - 1 / (a : ℝ)) + 1) := (Real.rpow_add hpos _ _).symm
          _ = (n : ℝ) ^ (2 - 1 / (a : ℝ)) := by congr 1; ring
      calc
        ∑ v ∈ S_c, x v
            ≤ (∑ _v ∈ S_c, (1 : ℝ)) ^ (1 - 1 / (a : ℝ)) *
                (∑ v ∈ S_c, (x v) ^ a) ^ (1 / (a : ℝ)) := hhold
        _ ≤ (n : ℝ) ^ (1 - 1 / (a : ℝ)) * ((b : ℝ) * (n : ℝ) ^ a) ^ (1 / (a : ℝ)) :=
              mul_le_mul hterm1 hterm2 (Real.rpow_nonneg (Finset.sum_nonneg fun v hv =>
                pow_nonneg (hx_nonneg v hv) a) _) (by positivity)
        _ = (b : ℝ) ^ (1 / (a : ℝ)) * ((n : ℝ) ^ (1 - 1 / (a : ℝ)) * (n : ℝ)) := by
              rw [hbn]; ring
        _ = (b : ℝ) ^ (1 / (a : ℝ)) * (n : ℝ) ^ (2 - 1 / (a : ℝ)) := by rw [hn_comb]
        _ ≤ (b : ℝ) * (n : ℝ) ^ (2 - 1 / (a : ℝ)) :=
              mul_le_mul_of_nonneg_right hb_pow (by positivity)
  have hedge_le : (edgeCount H.graph : ℝ) ≤ (a : ℝ) * (n : ℝ) + ∑ v ∈ S_c, x v := by
    rw [← H.sum_deg_side_eq_edgeCount s_c, Nat.cast_sum]
    have hpt : ∀ v ∈ S_c, ((H.graph.degree v : ℕ) : ℝ) ≤ (a : ℝ) + x v := by
      intro v _
      dsimp only [x]
      have hnat : H.graph.degree v ≤ a + (H.graph.degree v - a) := by omega
      exact_mod_cast hnat
    calc
      ∑ v ∈ S_c, ((H.graph.degree v : ℕ) : ℝ)
          ≤ ∑ v ∈ S_c, ((a : ℝ) + x v) := Finset.sum_le_sum hpt
      _ = (S_c.card : ℝ) * (a : ℝ) + ∑ v ∈ S_c, x v := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (a : ℝ) + ∑ v ∈ S_c, x v := by
            have hsc : (S_c.card : ℝ) ≤ (n : ℝ) := by
              exact_mod_cast (show S_c.card ≤ n by simpa using Finset.card_le_univ S_c)
            nlinarith
      _ = (a : ℝ) * (n : ℝ) + ∑ v ∈ S_c, x v := by ring
  have hexp_ge1 : (1 : ℝ) ≤ 2 - 1 / (a : ℝ) := by
    have : 1 / (a : ℝ) ≤ 1 := (div_le_one ha_pos).mpr (by exact_mod_cast ha)
    linarith
  have hn_le_rpow : (n : ℝ) ≤ (n : ℝ) ^ (2 - 1 / (a : ℝ)) := by
    calc
      (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ (2 - 1 / (a : ℝ)) := Real.rpow_le_rpow_of_exponent_le hn_real hexp_ge1
  calc
    (edgeCount H.graph : ℝ)
        ≤ (a : ℝ) * (n : ℝ) + (b : ℝ) * (n : ℝ) ^ (2 - 1 / (a : ℝ)) := by linarith
    _ ≤ (a : ℝ) * (n : ℝ) ^ (2 - 1 / (a : ℝ)) + (b : ℝ) * (n : ℝ) ^ (2 - 1 / (a : ℝ)) := by
          nlinarith
    _ = ((a : ℝ) + (b : ℝ)) * (n : ℝ) ^ (2 - 1 / (a : ℝ)) := by ring

/-- Any bipartite graph `F` on `V` embeds as a prescribed copy into any host containing
a complete bipartite subgraph `K_{a, b}` with `a = |F|`, `b = |F|` (hence `e(H) ≤ 2|V| n^(2 - 1/|V|)`). -/
theorem kST_of_no_prescribed_copy {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (F : BipartiteGraph V) (flip : Bool) (hV : 1 ≤ Fintype.card V)
    (H : BipartiteHost n) (hfree : ¬HasPrescribedCopy H F flip) :
    (edgeCount H.graph : ℝ) ≤
      (2 * (Fintype.card V : ℝ)) * (n : ℝ) ^ (2 - 1 / (Fintype.card V : ℝ)) := by
  classical
  have hnoK : ¬ ∃ (A B : Finset (Fin n)), A.card = Fintype.card V ∧ B.card = Fintype.card V ∧
      (∀ u ∈ A, H.side u = !true) ∧ (∀ v ∈ B, H.side v = true) ∧
      ∀ u ∈ A, ∀ v ∈ B, H.graph.Adj v u := by
    rintro ⟨A, B, hA, hB, hAs, hBs, hadj⟩
    apply hfree
    let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let eA : Fin (Fintype.card V) ≃ A := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hA])).symm
    let eB : Fin (Fintype.card V) ≃ B := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hB])).symm
    let f : V → Fin n := fun v =>
      if xor (F.side v) flip = true then (eB (eV v)).1 else (eA (eV v)).1
    have hside_f : ∀ v : V, H.side (f v) = xor (F.side v) flip := by
      intro v
      dsimp only [f]
      split_ifs with h
      · rw [h, hBs _ (eB (eV v)).2]
      · have hfalse : xor (F.side v) flip = false := Bool.eq_false_iff.mpr h
        rw [hfalse, hAs _ (eA (eV v)).2]; rfl
    refine ⟨⟨f, ?_⟩, ?_, hside_f⟩
    · intro u v huv
      have hne : F.side u ≠ F.side v := F.proper huv
      have hxne : xor (F.side u) flip ≠ xor (F.side v) flip := by
        cases flip <;> cases hu : F.side u <;> cases hv : F.side v <;> simp_all
      dsimp only [f]
      cases hu : xor (F.side u) flip <;> cases hv : xor (F.side v) flip
      · exact False.elim (hxne (by rw [hu, hv]))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact H.graph.symm.symm _ _ (hadj _ (eA (eV u)).2 _ (eB (eV v)).2)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact hadj _ (eA (eV v)).2 _ (eB (eV u)).2
      · exact False.elim (hxne (by rw [hu, hv]))
    · intro u v heq
      change f u = f v at heq
      have hsc : xor (F.side u) flip = xor (F.side v) flip := by
        rw [← hside_f u, ← hside_f v, heq]
      dsimp only [f] at heq
      by_cases hu : xor (F.side u) flip = true
      · have hv : xor (F.side v) flip = true := by rwa [← hsc]
        simp only [hu, hv, ↓reduceIte] at heq
        exact eV.injective (eB.injective (Subtype.ext heq))
      · have hv : xor (F.side v) flip ≠ true := by rwa [← hsc]
        simp only [hu, hv] at heq
        exact eV.injective (eA.injective (Subtype.ext heq))
  have hbound := kST_bipartite_bound hV hV true H hnoK
  convert hbound using 2
  ring

/-! ## §2.1 Prescribed Bipartite Gluing Lemma and Reduction to Minimal Connected Piece -/

/-- Gluing two bipartite graphs `F₀` and `F` at a single designated vertex `r₀ ~ r₁`
with matching sides (`F₀.side r₀ = F.side r₁`). -/
def gluedBipartite {V₀ V₁ : Type*} (F₀ : BipartiteGraph V₀) (r₀ : V₀)
    (F : BipartiteGraph V₁) (r₁ : V₁) (hside : F₀.side r₀ = F.side r₁) :
    BipartiteGraph (V₀ ⊕ { v : V₁ // v ≠ r₁ }) where
  graph := {
    Adj := fun a b => match a, b with
      | Sum.inl u, Sum.inl u' => F₀.graph.Adj u u'
      | Sum.inr v, Sum.inr v' => F.graph.Adj v.1 v'.1
      | Sum.inl u, Sum.inr v => u = r₀ ∧ F.graph.Adj r₁ v.1
      | Sum.inr v, Sum.inl u => u = r₀ ∧ F.graph.Adj v.1 r₁
    symm := ⟨by
      rintro (u | v) (u' | v') h
      · exact F₀.graph.symm.symm _ _ h
      · exact ⟨h.1, F.graph.symm.symm _ _ h.2⟩
      · exact ⟨h.1, F.graph.symm.symm _ _ h.2⟩
      · exact F.graph.symm.symm _ _ h⟩
    loopless := ⟨by
      rintro (u | v) h
      · exact F₀.graph.loopless.irrefl u h
      · exact F.graph.loopless.irrefl v.1 h⟩
  }
  side := fun x => match x with
    | Sum.inl u => F₀.side u
    | Sum.inr v => F.side v.1
  proper := by
    rintro (u | v) (u' | v') h
    · exact F₀.proper h
    · rcases h with ⟨rfl, hadj⟩
      change F₀.side u ≠ F.side v'.1
      rw [hside]
      exact F.proper hadj
    · rcases h with ⟨rfl, hadj⟩
      change F.side v.1 ≠ F₀.side u'
      rw [hside]
      exact F.proper hadj
    · exact F.proper h

/-- Dong–Gao–Liu / Liu–Dai prescribed bipartite gluing lemma (`powers.tex`, Section 2.1):
if `F₀` and `F` satisfy `exBipartite(n, ·, flip) ≤ C * n^α` (`α ≥ 1`), then gluing them at
a single root `r₀ ~ r₁` preserves the `O(n^α)` prescribed bipartite extremal bound. -/
theorem gluing_prescribed_copy {V₀ V₁ : Type*} [Fintype V₀] [DecidableEq V₀]
    [Fintype V₁] [DecidableEq V₁]
    (F₀ : BipartiteGraph V₀) (r₀ : V₀) (F : BipartiteGraph V₁) (r₁ : V₁)
    (hside : F₀.side r₀ = F.side r₁) (flip : Bool) {α C₀ C₁ : ℝ}
    (hα : 1 ≤ α) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁)
    (hb₀ : ∀ n : ℕ, (exBipartite n F₀ flip : ℝ) ≤ C₀ * (n : ℝ) ^ α)
    (hb₁ : ∀ n : ℕ, (exBipartite n F flip : ℝ) ≤ C₁ * (n : ℝ) ^ α) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (exBipartite n (gluedBipartite F₀ r₀ F r₁ hside) flip : ℝ) ≤ C * (n : ℝ) ^ α := by
  classical
  let M₀ : ℕ := Fintype.card V₀
  let C : ℝ := C₀ + (M₀ : ℝ) + (2 : ℝ) ^ (2 + M₀) * C₁
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun n => ?_⟩
  by_cases hn0 : n = 0
  · subst hn0
    rw [exBipartite_zero, Nat.cast_zero]
    positivity
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
  have hn_le_rpow : (n : ℝ) ≤ (n : ℝ) ^ α := by
    calc
      (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ α := Real.rpow_le_rpow_of_exponent_le hn_ge1 hα
  suffices hforall : ∀ H : BipartiteHost n,
      ¬HasPrescribedCopy H (gluedBipartite F₀ r₀ F r₁ hside) flip →
      (edgeCount H.graph : ℝ) ≤ C * (n : ℝ) ^ α by
    have hnat : exBipartite n (gluedBipartite F₀ r₀ F r₁ hside) flip ≤
        Nat.floor (C * (n : ℝ) ^ α) := by
      refine exBipartite_le_of_forall fun H hH => ?_
      exact (Nat.le_floor_iff (by positivity)).mpr (hforall H hH)
    have hcast : (exBipartite n (gluedBipartite F₀ r₀ F r₁ hside) flip : ℝ) ≤
        (Nat.floor (C * (n : ℝ) ^ α) : ℝ) := by exact_mod_cast hnat
    exact le_trans hcast (Nat.floor_le (by positivity))
  intro H hHfree
  let s_des : Bool := xor (F.side r₁) flip
  let IsBad : Fin n → Prop := fun v =>
    H.side v = s_des ∧
    ∃ B : Finset (Fin n), v ∉ B ∧ B.card ≤ M₀ ∧
      ∀ (g : F.graph →g H.graph), Function.Injective g →
        (∀ w : V₁, H.side (g w) = xor (F.side w) flip) → g r₁ = v →
        ∃ w : V₁, g w ∈ B
  let Bad : Finset (Fin n) := Finset.univ.filter IsBad
  let Good : Finset (Fin n) := Finset.univ \ Bad
  -- Step 1: Induced subgraph on `Good` avoids `F₀`, so has ≤ `C₀ * n^α` edges.
  have hGood_free : ¬HasPrescribedCopy (H.induceFin Good) F₀ flip := by
    intro hc
    rcases hc with ⟨f₀', hf₀'_inj, hf₀'_col⟩
    let eG : Good ≃ Fin Good.card := Fintype.equivFinOfCardEq (Fintype.card_coe Good)
    let f₀ : F₀.graph →g H.graph := ⟨fun u => (eG.symm (f₀' u)).1, fun hadj => f₀'.map_rel' hadj⟩
    have hf₀_inj : Function.Injective f₀ := fun u₁ u₂ h =>
      hf₀'_inj (eG.symm.injective (Subtype.ext h))
    have hf₀_col : ∀ u : V₀, H.side (f₀ u) = xor (F₀.side u) flip := fun u => by
      simpa [BipartiteGraph.induceFin, eG, f₀] using hf₀'_col u
    have hv_good : f₀ r₀ ∈ Good := (eG.symm (f₀' r₀)).2
    have hv_notBad : ¬IsBad (f₀ r₀) := by
      have := (Finset.mem_sdiff.mp hv_good).2
      simpa [Bad] using this
    have hv_side : H.side (f₀ r₀) = s_des := by
      rw [hf₀_col r₀, hside]
    let B₀ : Finset (Fin n) := (Finset.univ.image f₀).erase (f₀ r₀)
    have hB₀_notmem : f₀ r₀ ∉ B₀ := Finset.notMem_erase _ _
    have hB₀_card : B₀.card ≤ M₀ :=
      le_trans (Finset.card_erase_le) (le_trans Finset.card_image_le (by simp [M₀]))
    have hex_g : ∃ (g : F.graph →g H.graph), Function.Injective g ∧
        (∀ w : V₁, H.side (g w) = xor (F.side w) flip) ∧ g r₁ = f₀ r₀ ∧
        ∀ w : V₁, g w ∉ B₀ := by
      by_contra hnone
      apply hv_notBad
      refine ⟨hv_side, B₀, hB₀_notmem, hB₀_card, fun g hg_inj hg_col hgr => ?_⟩
      by_contra hnot
      push Not at hnot
      exact hnone ⟨g, hg_inj, hg_col, hgr, hnot⟩
    rcases hex_g with ⟨g, hg_inj, hg_col, hgr, hg_avoid⟩
    apply hHfree
    let φ : V₀ ⊕ { v : V₁ // v ≠ r₁ } → Fin n
      | Sum.inl u => f₀ u
      | Sum.inr v => g v.1
    refine ⟨⟨φ, ?_⟩, ?_, ?_⟩
    · rintro (u | v) (u' | v') hadj
      · exact f₀.map_rel' hadj
      · rcases hadj with ⟨hu, h1⟩
        change H.graph.Adj (f₀ u) (g v'.1)
        rw [hu, ← hgr]
        exact g.map_rel' h1
      · rcases hadj with ⟨hu', h1⟩
        change H.graph.Adj (g v.1) (f₀ u')
        rw [hu', ← hgr]
        exact g.map_rel' h1
      · exact g.map_rel' hadj
    · rintro (u | v) (u' | v') h
      · exact congrArg Sum.inl (hf₀_inj h)
      · exfalso
        have hgv_ne : g v'.1 ≠ f₀ r₀ := by
          rw [← hgr]; exact fun heq => v'.2 (hg_inj heq)
        have hmem : g v'.1 ∈ B₀ := Finset.mem_erase.mpr
          ⟨hgv_ne, Finset.mem_image.mpr ⟨u, Finset.mem_univ u, h⟩⟩
        exact hg_avoid v'.1 hmem
      · exfalso
        have hgv_ne : g v.1 ≠ f₀ r₀ := by
          rw [← hgr]; exact fun heq => v.2 (hg_inj heq)
        have hmem : g v.1 ∈ B₀ := Finset.mem_erase.mpr
          ⟨hgv_ne, Finset.mem_image.mpr ⟨u', Finset.mem_univ u', h.symm⟩⟩
        exact hg_avoid v.1 hmem
      · exact congrArg Sum.inr (Subtype.ext (hg_inj h))
    · rintro (u | v)
      · exact hf₀_col u
      · exact hg_col v.1
  have hGood_edges : (edgeCount (H.graph.induce (Good : Set (Fin n))) : ℝ) ≤ C₀ * (n : ℝ) ^ α := by
    rw [← H.edgeCount_induceFin Good]
    have h1 : (edgeCount (H.induceFin Good).graph : ℝ) ≤
        (exBipartite Good.card F₀ flip : ℝ) := by
      exact_mod_cast edgeCount_le_exBipartite hGood_free
    have h2 := hb₀ Good.card
    have hcard : (Good.card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (show Good.card ≤ n by simpa using Finset.card_le_univ Good)
    have hpow : (Good.card : ℝ) ^ α ≤ (n : ℝ) ^ α :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hcard (by linarith)
    calc
      (edgeCount (H.induceFin Good).graph : ℝ) ≤ C₀ * (Good.card : ℝ) ^ α := le_trans h1 h2
      _ ≤ C₀ * (n : ℝ) ^ α := mul_le_mul_of_nonneg_left hpow (le_of_lt hC₀)
  -- Step 2: Fix a blocking set `blk v` for each `v ∈ Bad`.
  let blk : Fin n → Finset (Fin n) := fun v =>
    if hv : IsBad v then hv.2.choose else ∅
  have hblk_spec : ∀ v ∈ Bad, v ∉ blk v ∧ (blk v).card ≤ M₀ ∧
      ∀ (g : F.graph →g H.graph), Function.Injective g →
        (∀ w : V₁, H.side (g w) = xor (F.side w) flip) → g r₁ = v →
        ∃ w : V₁, g w ∈ blk v := by
    intro v hv
    have hbad : IsBad v := (Finset.mem_filter.mp hv).2
    simp only [blk, hbad, ↓reduceDIte]
    exact hbad.2.choose_spec
  let E_good : Finset (Sym2 (Fin n)) := H.graph.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ Good)
  let E_bad : Finset (Sym2 (Fin n)) := H.graph.edgeFinset.filter (fun e => ∃ v ∈ e, v ∈ Bad)
  have hsplit_all : edgeCount H.graph = E_good.card + E_bad.card := by
    rw [edgeCount_eq_card_edgeFinset, ← Finset.card_union_of_disjoint]
    · congr 1
      ext e
      simp only [E_good, E_bad, Finset.mem_union, Finset.mem_filter, Good, Finset.mem_sdiff,
        Finset.mem_univ, true_and]
      constructor
      · intro he
        by_cases h : ∃ v ∈ e, v ∈ Bad
        · exact Or.inr ⟨he, h⟩
        · push Not at h
          exact Or.inl ⟨he, h⟩
      · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
    · rw [Finset.disjoint_left]
      intro e h1 h2
      rcases (Finset.mem_filter.mp h2).2 with ⟨v, hve, hvBad⟩
      have hvGood := (Finset.mem_filter.mp h1).2 v hve
      exact (Finset.mem_sdiff.mp hvGood).2 hvBad
  have hEgood_eq : E_good.card = edgeCount (H.graph.induce (Good : Set (Fin n))) := by
    rw [edgeCount_induce_eq_card_filter]
    congr 1
    ext e
    simp [E_good]
  let pairsBad : Finset (Fin n × Fin n) :=
    (Bad ×ˢ Finset.univ).filter (fun p => H.graph.Adj p.1 p.2)
  have hEbad_eq : E_bad.card = pairsBad.card := by
    refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_ |>.symm
    · intro p hp
      simp only [pairsBad, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hp
      simp only [E_bad, Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact ⟨hp.2, p.1, Sym2.mem_mk_left _ _, hp.1⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [pairsBad, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        and_true] at hp₁ hp₂
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exfalso
        have hs1 : H.side p₁.1 = s_des := (Finset.mem_filter.mp hp₁.1).2.1
        have hs2 : H.side p₂.1 = s_des := (Finset.mem_filter.mp hp₂.1).2.1
        have hne := H.proper hp₁.2
        rw [hs1, h2, hs2] at hne
        exact hne rfl
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        simp only [E_bad, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
          SimpleGraph.mem_edgeSet] at he
        rcases he.2 with ⟨w, hw, hwBad⟩
        rcases Sym2.mem_iff.mp hw with hwu | hwv
        · subst hwu
          refine ⟨(w, v), ?_, rfl⟩
          simp [pairsBad, hwBad, he.1]
        · subst hwv
          refine ⟨(w, u), ?_, Sym2.eq_swap⟩
          simp [pairsBad, hwBad, H.graph.symm.symm _ _ he.1]
  let pairsBlk := pairsBad.filter (fun p => p.2 ∈ blk p.1)
  let pairsFree := pairsBad.filter (fun p => p.2 ∉ blk p.1)
  have hpairs_split : pairsBad.card = pairsBlk.card + pairsFree.card :=
    (Finset.card_filter_add_card_filter_not (s := pairsBad) (p := fun p => p.2 ∈ blk p.1)).symm
  have hBlk_le : pairsBlk.card ≤ M₀ * n := by
    have hsub : pairsBlk ⊆ Bad.biUnion (fun v => (blk v).image (fun u => (v, u))) := by
      intro p hp
      simp only [pairsBlk, pairsBad, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        and_true] at hp
      exact Finset.mem_biUnion.mpr ⟨p.1, hp.1.1, Finset.mem_image.mpr ⟨p.2, hp.2, rfl⟩⟩
    calc
      pairsBlk.card ≤ (Bad.biUnion (fun v => (blk v).image (fun u => (v, u)))).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ v ∈ Bad, ((blk v).image (fun u => (v, u))).card := Finset.card_biUnion_le
      _ ≤ ∑ v ∈ Bad, (blk v).card := Finset.sum_le_sum fun v _ => Finset.card_image_le
      _ ≤ ∑ _v ∈ Bad, M₀ := Finset.sum_le_sum fun v hv => (hblk_spec v hv).2.1
      _ = Bad.card * M₀ := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ n * M₀ := Nat.mul_le_mul_right M₀ (by simpa using Finset.card_le_univ Bad)
      _ = M₀ * n := mul_comm _ _
  -- Step 3: Independent 1/2-marking `m : Fin n → Bool`.
  let keepSet : (Fin n → Bool) → Finset (Fin n) := fun m =>
    Finset.univ.filter (fun x =>
      if H.side x = s_des then
        x ∈ Bad ∧ m x = true ∧ ∀ w ∈ blk x, m w = false
      else
        m x = true)
  have hkeep_free : ∀ m : Fin n → Bool, ¬HasPrescribedCopy (H.induceFin (keepSet m)) F flip := by
    intro m hc
    rcases hc with ⟨g', hg'_inj, hg'_col⟩
    let eK : keepSet m ≃ Fin (keepSet m).card :=
      Fintype.equivFinOfCardEq (Fintype.card_coe (keepSet m))
    let g : F.graph →g H.graph := ⟨fun w => (eK.symm (g' w)).1, fun hadj => g'.map_rel' hadj⟩
    have hg_inj : Function.Injective g := fun w₁ w₂ h =>
      hg'_inj (eK.symm.injective (Subtype.ext h))
    have hg_col : ∀ w : V₁, H.side (g w) = xor (F.side w) flip := fun w => by
      simpa [BipartiteGraph.induceFin, eK, g] using hg'_col w
    have hmem_keep : ∀ w : V₁, g w ∈ keepSet m := fun w => (eK.symm (g' w)).2
    have hm_true : ∀ w : V₁, m (g w) = true := by
      intro w
      have h1 := (Finset.mem_filter.mp (hmem_keep w)).2
      by_cases hs : H.side (g w) = s_des
      · simp only [hs, ↓reduceIte] at h1; exact h1.2.1
      · simp only [hs, ↓reduceIte] at h1; exact h1
    have hr1_keep := (Finset.mem_filter.mp (hmem_keep r₁)).2
    have hr1_side : H.side (g r₁) = s_des := hg_col r₁
    simp only [hr1_side, ↓reduceIte] at hr1_keep
    obtain ⟨w, hw_blk⟩ := (hblk_spec (g r₁) hr1_keep.1).2.2 g hg_inj hg_col rfl
    have hfalse : m (g w) = false := hr1_keep.2.2 (g w) hw_blk
    have htrue : m (g w) = true := hm_true w
    simp [hfalse] at htrue
  have hsurv_pair : ∀ p ∈ pairsFree,
      Fintype.card (Fin n → Bool) ≤
        2 ^ (2 + M₀) * (Finset.univ.filter (fun m : Fin n → Bool =>
          p.1 ∈ keepSet m ∧ p.2 ∈ keepSet m)).card := by
    intro p hp
    simp only [pairsFree, pairsBad, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      and_true] at hp
    have hvBad : p.1 ∈ Bad := hp.1.1
    have hadj : H.graph.Adj p.1 p.2 := hp.1.2
    have hu_notBlk : p.2 ∉ blk p.1 := hp.2
    have hv_notBlk : p.1 ∉ blk p.1 := (hblk_spec p.1 hvBad).1
    have hblk_card : (blk p.1).card ≤ M₀ := (hblk_spec p.1 hvBad).2.1
    have hv_side : H.side p.1 = s_des := (Finset.mem_filter.mp hvBad).2.1
    have hu_side : H.side p.2 ≠ s_des := by rw [← hv_side]; exact (H.proper hadj).symm
    have hne : p.1 ≠ p.2 := H.graph.ne_of_adj hadj
    let T : Finset (Fin n) := {p.1, p.2}
    have hTcard : T.card = 2 := Finset.card_pair hne
    have hdisj : Disjoint T (blk p.1) := by
      rw [Finset.disjoint_left]
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact hv_notBlk
      · rw [Finset.mem_singleton.mp hx2]; exact hu_notBlk
    have hfix := card_markings_fixing T (blk p.1) hdisj
    have hsub : Finset.univ.filter (fun m : Fin n → Bool =>
        (∀ x ∈ T, m x = true) ∧ (∀ w ∈ blk p.1, m w = false)) ⊆
        Finset.univ.filter (fun m : Fin n → Bool => p.1 ∈ keepSet m ∧ p.2 ∈ keepSet m) := by
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
      refine ⟨?_, ?_⟩
      · simp only [keepSet, Finset.mem_filter, Finset.mem_univ, true_and, hv_side, ↓reduceIte]
        exact ⟨hvBad, hm.1 p.1 (Finset.mem_insert_self _ _), hm.2⟩
      · simp only [keepSet, Finset.mem_filter, Finset.mem_univ, true_and, hu_side, ↓reduceIte]
        exact hm.1 p.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hcard_le := Finset.card_le_card hsub
    have hpow_le : 2 ^ (T.card + (blk p.1).card) ≤ 2 ^ (2 + M₀) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    calc
      Fintype.card (Fin n → Bool)
          = (Finset.univ.filter (fun m : Fin n → Bool =>
              (∀ x ∈ T, m x = true) ∧ (∀ w ∈ blk p.1, m w = false))).card *
                2 ^ (T.card + (blk p.1).card) := by convert hfix.symm
      _ ≤ (Finset.univ.filter (fun m : Fin n → Bool =>
              p.1 ∈ keepSet m ∧ p.2 ∈ keepSet m)).card * 2 ^ (2 + M₀) :=
            Nat.mul_le_mul hcard_le hpow_le
      _ = 2 ^ (2 + M₀) * (Finset.univ.filter (fun m : Fin n → Bool =>
              p.1 ∈ keepSet m ∧ p.2 ∈ keepSet m)).card := mul_comm _ _
  have hsurv_le_edges : ∀ m : Fin n → Bool,
      ((pairsFree.filter (fun p => p.1 ∈ keepSet m ∧ p.2 ∈ keepSet m)).card : ℝ) ≤
        C₁ * (n : ℝ) ^ α := by
    intro m
    have hle_ind : (pairsFree.filter (fun p => p.1 ∈ keepSet m ∧ p.2 ∈ keepSet m)).card ≤
        edgeCount (H.graph.induce (keepSet m : Set (Fin n))) := by
      rw [edgeCount_induce_eq_card_filter]
      refine Finset.card_le_card_of_injOn (fun p => s(p.1, p.2)) ?_ ?_
      · intro p hp
        simp only [Finset.mem_coe, pairsFree, pairsBad, Finset.mem_filter, Finset.mem_product,
          Finset.mem_univ, and_true] at hp
        simp only [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
          SimpleGraph.mem_edgeSet]
        refine ⟨hp.1.1.2, fun w hw => ?_⟩
        rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact hp.2.1
        · exact hp.2.2
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_coe, pairsFree, pairsBad, Finset.mem_filter, Finset.mem_product,
          Finset.mem_univ, and_true] at hp₁ hp₂
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Prod.ext h1 h2
        · exfalso
          have hs1 : H.side p₁.1 = s_des := (Finset.mem_filter.mp hp₁.1.1.1).2.1
          have hs2 : H.side p₂.1 = s_des := (Finset.mem_filter.mp hp₂.1.1.1).2.1
          have hne := H.proper hp₁.1.1.2
          rw [hs1, h2, hs2] at hne
          exact hne rfl
    rw [← H.edgeCount_induceFin (keepSet m)] at hle_ind
    have h1 : ((pairsFree.filter (fun p => p.1 ∈ keepSet m ∧ p.2 ∈ keepSet m)).card : ℝ) ≤
        (exBipartite (keepSet m).card F flip : ℝ) := by
      exact_mod_cast le_trans hle_ind (edgeCount_le_exBipartite (hkeep_free m))
    have h2 := hb₁ (keepSet m).card
    have hcard : ((keepSet m).card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (show (keepSet m).card ≤ n by simpa using Finset.card_le_univ (keepSet m))
    have hpow : ((keepSet m).card : ℝ) ^ α ≤ (n : ℝ) ^ α :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hcard (by linarith)
    exact le_trans (le_trans h1 h2) (mul_le_mul_of_nonneg_left hpow (le_of_lt hC₁))
  have hFree_le : (pairsFree.card : ℝ) ≤ (2 : ℝ) ^ (2 + M₀) * C₁ * (n : ℝ) ^ α := by
    have hsum_nat : pairsFree.card * Fintype.card (Fin n → Bool) ≤
        2 ^ (2 + M₀) * ∑ m : Fin n → Bool,
          (pairsFree.filter (fun p => p.1 ∈ keepSet m ∧ p.2 ∈ keepSet m)).card := by
      have h1 : pairsFree.card * Fintype.card (Fin n → Bool) =
          ∑ _p ∈ pairsFree, Fintype.card (Fin n → Bool) := by
        rw [Finset.sum_const, smul_eq_mul]
      rw [h1]
      calc
        ∑ _p ∈ pairsFree, Fintype.card (Fin n → Bool)
            ≤ ∑ p ∈ pairsFree, 2 ^ (2 + M₀) *
                (Finset.univ.filter (fun m : Fin n → Bool =>
                  p.1 ∈ keepSet m ∧ p.2 ∈ keepSet m)).card := Finset.sum_le_sum hsurv_pair
        _ = 2 ^ (2 + M₀) * ∑ p ∈ pairsFree,
              (Finset.univ.filter (fun m : Fin n → Bool =>
                p.1 ∈ keepSet m ∧ p.2 ∈ keepSet m)).card := (Finset.mul_sum _ _ _).symm
        _ = 2 ^ (2 + M₀) * ∑ m : Fin n → Bool,
              (pairsFree.filter (fun p => p.1 ∈ keepSet m ∧ p.2 ∈ keepSet m)).card := by
              congr 1
              simp_rw [Finset.card_filter]
              exact Finset.sum_comm
    have hsum_real : (pairsFree.card : ℝ) * (Fintype.card (Fin n → Bool) : ℝ) ≤
        (2 : ℝ) ^ (2 + M₀) * ((Fintype.card (Fin n → Bool) : ℝ) * (C₁ * (n : ℝ) ^ α)) := by
      have hcast : (pairsFree.card : ℝ) * (Fintype.card (Fin n → Bool) : ℝ) ≤
          (2 : ℝ) ^ (2 + M₀) * ∑ m : Fin n → Bool,
            ((pairsFree.filter (fun p => p.1 ∈ keepSet m ∧ p.2 ∈ keepSet m)).card : ℝ) := by
        exact_mod_cast hsum_nat
      have hsum_bound : ∑ m : Fin n → Bool,
          ((pairsFree.filter (fun p => p.1 ∈ keepSet m ∧ p.2 ∈ keepSet m)).card : ℝ) ≤
          (Fintype.card (Fin n → Bool) : ℝ) * (C₁ * (n : ℝ) ^ α) := by
        calc
          ∑ m : Fin n → Bool,
              ((pairsFree.filter (fun p => p.1 ∈ keepSet m ∧ p.2 ∈ keepSet m)).card : ℝ)
              ≤ ∑ _m : Fin n → Bool, (C₁ * (n : ℝ) ^ α) :=
                Finset.sum_le_sum fun m _ => hsurv_le_edges m
          _ = (Fintype.card (Fin n → Bool) : ℝ) * (C₁ * (n : ℝ) ^ α) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact le_trans hcast (mul_le_mul_of_nonneg_left hsum_bound (by positivity))
    have hcard_pos : (0 : ℝ) < (Fintype.card (Fin n → Bool) : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨fun _ => false⟩
    have hmul : (pairsFree.card : ℝ) * (Fintype.card (Fin n → Bool) : ℝ) ≤
        ((2 : ℝ) ^ (2 + M₀) * C₁ * (n : ℝ) ^ α) * (Fintype.card (Fin n → Bool) : ℝ) := by
      linarith
    exact le_of_mul_le_mul_right hmul hcard_pos
  have hBlk_real : (pairsBlk.card : ℝ) ≤ (M₀ : ℝ) * (n : ℝ) ^ α := by
    have h1 : (pairsBlk.card : ℝ) ≤ (M₀ : ℝ) * (n : ℝ) := by exact_mod_cast hBlk_le
    nlinarith
  have htot : (edgeCount H.graph : ℝ) =
      (edgeCount (H.graph.induce (Good : Set (Fin n))) : ℝ) +
        (pairsBlk.card : ℝ) + (pairsFree.card : ℝ) := by
    have hnat : edgeCount H.graph =
        edgeCount (H.graph.induce (Good : Set (Fin n))) + pairsBlk.card + pairsFree.card := by
      omega
    exact_mod_cast hnat
  rw [htot]
  dsimp only [C]
  linarith

/-! ### Connecting `ConnectedPiece` (`Walk.lean`) to `RootedTree` (`Defs.lean`) -/

namespace ConnectedPiece

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Vertex type of the `k`-th power of a `ConnectedPiece I`: shared root leaves `(z, idx)`
together with `k` disjoint copies of the interior `I`. -/
abbrev PiecePowerVertex (P : ConnectedPiece I) (k : ℕ) :=
  (Σ z : I, Fin (P.r z)) ⊕ (Fin k × I)

/-- The `k`-th rooted power of `P : ConnectedPiece I` as a 2-colored `BipartiteGraph`. -/
def piecePower (P : ConnectedPiece I) (k : ℕ) : BipartiteGraph (PiecePowerVertex P k) where
  graph := {
    Adj := fun a b => match a, b with
      | Sum.inl _, Sum.inl _ => False
      | Sum.inl ⟨z, _⟩, Sum.inr (_, w) => z = w
      | Sum.inr (_, w), Sum.inl ⟨z, _⟩ => w = z
      | Sum.inr (i, u), Sum.inr (j, v) => i = j ∧ P.tree.Adj u v
    symm := ⟨by
      rintro (⟨z, idx⟩ | ⟨i, u⟩) (⟨w, jdx⟩ | ⟨j, v⟩) h
      · exact h
      · exact h.symm
      · exact h.symm
      · exact ⟨h.1.symm, P.tree.symm.symm _ _ h.2⟩⟩
    loopless := ⟨by
      rintro (⟨z, idx⟩ | ⟨i, u⟩) h
      · exact h
      · exact P.tree.loopless.irrefl u h.2⟩
  }
  side := fun x => match x with
    | Sum.inl ⟨z, _⟩ => !(P.isA z)
    | Sum.inr (_, z) => P.isA z
  proper := by
    rintro (⟨z, idx⟩ | ⟨i, u⟩) (⟨w, jdx⟩ | ⟨j, v⟩) h
    · exact False.elim h
    · change (!P.isA z) ≠ P.isA v
      rw [h]; cases P.isA v <;> simp
    · change P.isA u ≠ (!P.isA w)
      rw [h]; cases P.isA w <;> simp
    · exact P.proper h.2

/-- Transport a `ConnectedPiece I` along an equivalence `e : I ≃ J`. -/
def mapEquiv {J : Type*} [Fintype J] [DecidableEq J] (P : ConnectedPiece I) (e : I ≃ J) :
    ConnectedPiece J where
  tree := {
    Adj := fun u v => P.tree.Adj (e.symm u) (e.symm v)
    symm := ⟨fun _ _ h => P.tree.symm.symm _ _ h⟩
    loopless := ⟨fun u h => P.tree.loopless.irrefl _ h⟩
  }
  isTree := by
    let iso : P.tree ≃g ({
        Adj := fun u v => P.tree.Adj (e.symm u) (e.symm v)
        symm := ⟨fun _ _ h => P.tree.symm.symm _ _ h⟩
        loopless := ⟨fun u h => P.tree.loopless.irrefl _ h⟩
      } : SimpleGraph J) := {
      toEquiv := e
      map_rel_iff' := by intro u v; simp
    }
    refine ⟨iso.connected_iff.mp P.isTree.connected, fun u p hp => ?_⟩
    exact P.isTree.isAcyclic (p.map iso.symm.toHom) (hp.map iso.symm.injective)
  r := fun u => P.r (e.symm u)
  r_pos := fun u => P.r_pos (e.symm u)
  isA := fun u => P.isA (e.symm u)
  proper := fun _ _ h => P.proper h

lemma mapEquiv_satisfiesBal {J : Type*} [Fintype J] [DecidableEq J]
    (P : ConnectedPiece I) (e : I ≃ J) {lam : ℝ} (hbal : P.SatisfiesBal lam) :
    (P.mapEquiv e).SatisfiesBal lam := by
  intro K hK
  let K' : Finset I := K.map e.symm.toEmbedding
  have hK'conn : P.IsConnectedSub K' := by
    refine ⟨hK.1.map, ?_⟩
    have hne : Nonempty K' := ⟨⟨e.symm hK.1.choose, Finset.mem_map.mpr ⟨_, hK.1.choose_spec, rfl⟩⟩⟩
    refine ⟨fun u v => ?_⟩
    obtain ⟨u0, hu0, hu0eq⟩ := Finset.mem_map.mp u.2
    obtain ⟨v0, hv0, hv0eq⟩ := Finset.mem_map.mp v.2
    obtain ⟨w⟩ := hK.2 ⟨u0, hu0⟩ ⟨v0, hv0⟩
    have hmap : ∀ {a b : K} (p : ((P.mapEquiv e).tree.induce (K : Set J)).Walk a b),
        (P.tree.induce (K' : Set I)).Reachable
          ⟨e.symm a.1, Finset.mem_map.mpr ⟨a.1, a.2, rfl⟩⟩
          ⟨e.symm b.1, Finset.mem_map.mpr ⟨b.1, b.2, rfl⟩⟩ := by
      intro a b p
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x y z hxy _ ih =>
        have hadj' : (P.tree.induce (K' : Set I)).Adj
            ⟨e.symm x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
            ⟨e.symm y.1, Finset.mem_map.mpr ⟨y.1, y.2, rfl⟩⟩ := hxy
        exact SimpleGraph.Reachable.trans hadj'.reachable ih
    have hr := hmap w
    have hu_eq : (⟨e.symm u0, Finset.mem_map.mpr ⟨u0, hu0, rfl⟩⟩ : K') = u :=
      Subtype.ext hu0eq
    have hv_eq : (⟨e.symm v0, Finset.mem_map.mpr ⟨v0, hv0, rfl⟩⟩ : K') = v :=
      Subtype.ext hv0eq
    rwa [hu_eq, hv_eq] at hr
  have hw_eq : (P.mapEquiv e).wSet lam K = P.wSet lam K' := by
    unfold wSet treeWeight
    rw [Finset.sum_map]
    rfl
  rw [hw_eq]
  exact hbal K' hK'conn

lemma exBipartite_piecePower_mapEquiv {J : Type*} [Fintype J] [DecidableEq J]
    (P : ConnectedPiece I) (e : I ≃ J) (k n : ℕ) (flip : Bool) :
    exBipartite n ((P.mapEquiv e).piecePower k) flip = exBipartite n (P.piecePower k) flip := by
  let σ : (Σ z : I, Fin (P.r z)) ≃ (Σ u : J, Fin ((P.mapEquiv e).r u)) :=
    Equiv.sigmaCongr e (fun z => Equiv.cast (by simp [mapEquiv]))
  let eqv : PiecePowerVertex P k ≃ PiecePowerVertex (P.mapEquiv e) k :=
    Equiv.sumCongr σ (Equiv.prodCongr (Equiv.refl (Fin k)) e)
  symm
  refine exBipartite_congr_equiv n (P.piecePower k) ((P.mapEquiv e).piecePower k) flip eqv ?_ ?_
  · rintro (⟨z, idx⟩ | ⟨i, u⟩) (⟨w, jdx⟩ | ⟨j, v⟩)
    · exact Iff.rfl
    · change z = v ↔ e z = e v
      exact e.injective.eq_iff.symm
    · change u = w ↔ e u = e w
      exact e.injective.eq_iff.symm
    · change (i = j ∧ P.tree.Adj u v) ↔ (i = j ∧ P.tree.Adj (e.symm (e u)) (e.symm (e v)))
      rw [e.symm_apply_apply, e.symm_apply_apply]
  · rintro (⟨z, idx⟩ | ⟨i, u⟩)
    · change (!P.isA z) = (!P.isA (e.symm (e z)))
      rw [e.symm_apply_apply]
    · change P.isA u = P.isA (e.symm (e u))
      rw [e.symm_apply_apply]

/-- Restriction of `P : ConnectedPiece I` to a nonempty connected subset `J ⊆ I`. -/
def restrictSub (P : ConnectedPiece I) (J : Finset I) (hJ : P.IsConnectedSub J) :
    ConnectedPiece J where
  tree := P.tree.induce (J : Set I)
  isTree := by
    refine ⟨hJ.2, fun u p hp => ?_⟩
    let emb : P.tree.induce (J : Set I) ↪g P.tree :=
      SimpleGraph.Embedding.induce (J : Set I)
    exact P.isTree.isAcyclic (p.map emb.toHom) (hp.map emb.injective)
  r := fun z => P.r z.1
  r_pos := fun z => P.r_pos z.1
  isA := fun z => P.isA z.1
  proper := fun _ _ h => P.proper h

lemma restrictSub_satisfiesBal (P : ConnectedPiece I) (J : Finset I) (hJ : P.IsConnectedSub J)
    {lam : ℝ} (hbal : P.SatisfiesBal lam) :
    (P.restrictSub J hJ).SatisfiesBal lam := by
  intro K hK
  let K' : Finset I := K.map ⟨Subtype.val, Subtype.val_injective⟩
  have hK'conn : P.IsConnectedSub K' := by
    refine ⟨hK.1.map, ?_⟩
    have hne : Nonempty K' := ⟨⟨hK.1.choose.1, Finset.mem_map.mpr ⟨_, hK.1.choose_spec, rfl⟩⟩⟩
    refine ⟨fun u v => ?_⟩
    obtain ⟨u0, hu0, hu0eq⟩ := Finset.mem_map.mp u.2
    obtain ⟨v0, hv0, hv0eq⟩ := Finset.mem_map.mp v.2
    obtain ⟨w⟩ := hK.2 ⟨u0, hu0⟩ ⟨v0, hv0⟩
    have hmap : ∀ {a b : K} (p : ((P.restrictSub J hJ).tree.induce (K : Set J)).Walk a b),
        (P.tree.induce (K' : Set I)).Reachable
          ⟨a.1.1, Finset.mem_map.mpr ⟨a.1, a.2, rfl⟩⟩
          ⟨b.1.1, Finset.mem_map.mpr ⟨b.1, b.2, rfl⟩⟩ := by
      intro a b p
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x y z hxy _ ih =>
        have hadj' : (P.tree.induce (K' : Set I)).Adj
            ⟨x.1.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
            ⟨y.1.1, Finset.mem_map.mpr ⟨y.1, y.2, rfl⟩⟩ := hxy
        exact SimpleGraph.Reachable.trans hadj'.reachable ih
    have hr := hmap w
    have hu_eq : (⟨u0.1, Finset.mem_map.mpr ⟨u0, hu0, rfl⟩⟩ : K') = u := Subtype.ext hu0eq
    have hv_eq : (⟨v0.1, Finset.mem_map.mpr ⟨v0, hv0, rfl⟩⟩ : K') = v := Subtype.ext hv0eq
    rwa [hu_eq, hv_eq] at hr
  have hw_eq : (P.restrictSub J hJ).wSet lam K = P.wSet lam K' := by
    unfold wSet treeWeight
    rw [Finset.sum_map]
    rfl
  rw [hw_eq]
  exact hbal K' hK'conn

/-- Prescribed `O(n^(2 - 1/λ))` bipartite extremal bound for `P.piecePower k`. -/
def HasPrescribedPowerBound (P : ConnectedPiece I) (lam : ℝ) (k : ℕ) (flip : Bool) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    (exBipartite n (P.piecePower k) flip : ℝ) ≤ C * (n : ℝ) ^ (2 - 1 / lam)

/-- Single-position bound (`|I| = 1`, `powers.tex`, lines 291–295): for any `ConnectedPiece I`
with `Fintype.card I = 1` and `SatisfiesBal lam`, its `k`-th power satisfies the prescribed
`O(n^(2 - 1/lam))` bound. -/
theorem hasPrescribedPowerBound_of_card_eq_one (P : ConnectedPiece I) {lam : ℝ} {k : ℕ}
    (hcard : Fintype.card I = 1) (hk : 1 ≤ k) (hbal : P.SatisfiesBal lam) (flip : Bool) :
    P.HasPrescribedPowerBound lam k flip := by
  classical
  obtain ⟨z₀⟩ := P.isTree.connected.nonempty
  have hsub : Subsingleton I := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcard)
  let r := P.r z₀
  have hr_pos : 1 ≤ r := P.r_pos z₀
  have hr_le_lam : (r : ℝ) ≤ lam := P.r_le_lam_of_bal hbal z₀
  have hr_real_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hlam_pos : (0 : ℝ) < lam := lt_of_lt_of_le hr_real_pos hr_le_lam
  refine ⟨(r : ℝ) + (k : ℝ), by positivity, fun n => ?_⟩
  by_cases hn0 : n = 0
  · subst hn0
    rw [exBipartite_zero, Nat.cast_zero]
    positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn0)
  have hexp_le : 2 - 1 / (r : ℝ) ≤ 2 - 1 / lam := by
    have : 1 / lam ≤ 1 / (r : ℝ) := one_div_le_one_div_of_le hr_real_pos hr_le_lam
    linarith
  suffices hforall : ∀ H : BipartiteHost n, ¬HasPrescribedCopy H (P.piecePower k) flip →
      (edgeCount H.graph : ℝ) ≤ ((r : ℝ) + (k : ℝ)) * (n : ℝ) ^ (2 - 1 / lam) by
    have hnat : exBipartite n (P.piecePower k) flip ≤
        Nat.floor (((r : ℝ) + (k : ℝ)) * (n : ℝ) ^ (2 - 1 / lam)) := by
      refine exBipartite_le_of_forall fun H hH => ?_
      exact (Nat.le_floor_iff (by positivity)).mpr (hforall H hH)
    exact le_trans (by exact_mod_cast hnat) (Nat.floor_le (by positivity))
  intro H hfree
  let s_c : Bool := xor (P.isA z₀) flip
  have hnoK : ¬ ∃ (A B : Finset (Fin n)), A.card = r ∧ B.card = k ∧
      (∀ u ∈ A, H.side u = !s_c) ∧ (∀ v ∈ B, H.side v = s_c) ∧
      ∀ u ∈ A, ∀ v ∈ B, H.graph.Adj v u := by
    rintro ⟨A, B, hA, hB, hAs, hBs, hadj⟩
    apply hfree
    let eA : Fin r ≃ A := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hA])).symm
    let eB : Fin k ≃ B := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hB])).symm
    let φ : PiecePowerVertex P k → Fin n
      | Sum.inl ⟨z, idx⟩ => (eA (cast (by rw [Subsingleton.elim z z₀]) idx)).1
      | Sum.inr (i, _) => (eB i).1
    refine ⟨⟨φ, ?_⟩, ?_, ?_⟩
    · rintro (⟨z, idx⟩ | ⟨i, u⟩) (⟨w, jdx⟩ | ⟨j, v⟩) h
      · exact False.elim h
      · exact H.graph.symm.symm _ _ (hadj _ (eA _).2 _ (eB j).2)
      · exact hadj _ (eA _).2 _ (eB i).2
      · exfalso
        have huv : u = v := Subsingleton.elim u v
        exact P.tree.loopless.irrefl u (huv ▸ h.2)
    · rintro (⟨z, idx⟩ | ⟨i, u⟩) (⟨w, jdx⟩ | ⟨j, v⟩) heq
      · have hzw : z = w := Subsingleton.elim z w
        subst hzw
        have hidx := eA.injective (Subtype.ext heq)
        have hcast : idx = jdx := by simpa using hidx
        subst hcast; rfl
      · exfalso
        change φ (Sum.inl ⟨z, idx⟩) = φ (Sum.inr (j, v)) at heq
        have h1 : H.side (φ (Sum.inl ⟨z, idx⟩)) = !s_c := hAs _ (eA _).2
        have h2 : H.side (φ (Sum.inr (j, v))) = s_c := hBs _ (eB j).2
        rw [heq] at h1
        cases s_c <;> simp_all
      · exfalso
        change φ (Sum.inr (i, u)) = φ (Sum.inl ⟨w, jdx⟩) at heq
        have h1 : H.side (φ (Sum.inr (i, u))) = s_c := hBs _ (eB i).2
        have h2 : H.side (φ (Sum.inl ⟨w, jdx⟩)) = !s_c := hAs _ (eA _).2
        rw [heq] at h1
        cases s_c <;> simp_all
      · have hij : i = j := eB.injective (Subtype.ext heq)
        have huv : u = v := Subsingleton.elim u v
        subst hij; subst huv; rfl
    · rintro (⟨z, idx⟩ | ⟨i, u⟩)
      · have hzw : z = z₀ := Subsingleton.elim z z₀
        have h1 : H.side (φ (Sum.inl ⟨z, idx⟩)) = !s_c := hAs _ (eA _).2
        change H.side (φ (Sum.inl ⟨z, idx⟩)) = xor (!(P.isA z)) flip
        rw [h1, hzw]
        dsimp only [s_c]
        cases P.isA z₀ <;> cases flip <;> rfl
      · have huv : u = z₀ := Subsingleton.elim u z₀
        change H.side (φ (Sum.inr (i, u))) = xor (P.isA u) flip
        rw [huv]
        exact hBs _ (eB i).2
  have hkST := kST_bipartite_bound hr_pos hk s_c H hnoK
  have hpow_le : (n : ℝ) ^ (2 - 1 / (r : ℝ)) ≤ (n : ℝ) ^ (2 - 1 / lam) :=
    Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_le
  exact le_trans hkST (mul_le_mul_of_nonneg_left hpow_le (by positivity))

/-- At `λ = 1`, `SatisfiesBal 1` forces `|I| = 1`, so `HasPrescribedPowerBound` holds directly. -/
theorem hasPrescribedPowerBound_of_lam_eq_one (P : ConnectedPiece I) {k : ℕ}
    (hk : 1 ≤ k) (hbal : P.SatisfiesBal 1) (flip : Bool) :
    P.HasPrescribedPowerBound 1 k flip := by
  have huniv_conn : P.IsConnectedSub Finset.univ := by
    refine ⟨⟨P.isTree.connected.nonempty.some, Finset.mem_univ _⟩, ?_⟩
    have : Nonempty (Finset.univ : Finset I) :=
      ⟨⟨P.isTree.connected.nonempty.some, Finset.mem_univ _⟩⟩
    refine ⟨fun u v => ?_⟩
    obtain ⟨w⟩ := P.isTree.connected u.1 v.1
    have hlift : ∀ {a b : I} (p : P.tree.Walk a b),
        (P.tree.induce ((Finset.univ : Finset I) : Set I)).Reachable
          ⟨a, Finset.mem_univ a⟩ ⟨b, Finset.mem_univ b⟩ := by
      intro a b p
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x y z hxy _ ih =>
        have hadj' : (P.tree.induce ((Finset.univ : Finset I) : Set I)).Adj
            ⟨x, Finset.mem_univ x⟩ ⟨y, Finset.mem_univ y⟩ := hxy
        exact SimpleGraph.Reachable.trans hadj'.reachable ih
    exact hlift w
  have hw := hbal Finset.univ huniv_conn
  have hge : (Fintype.card I : ℝ) ≤ P.wSet 1 Finset.univ := by
    unfold wSet treeWeight
    have hpt : ∀ z ∈ (Finset.univ : Finset I), (1 : ℝ) ≤ 1 + (P.r z : ℝ) - 1 := by
      intro z _
      have hr : (1 : ℝ) ≤ (P.r z : ℝ) := by exact_mod_cast P.r_pos z
      linarith
    calc
      (Fintype.card I : ℝ) = ∑ _z ∈ (Finset.univ : Finset I), (1 : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      _ ≤ ∑ z ∈ (Finset.univ : Finset I), (1 + (P.r z : ℝ) - 1) := Finset.sum_le_sum hpt
  have hcard_le : Fintype.card I ≤ 1 := by
    have : (Fintype.card I : ℝ) ≤ 1 := le_trans hge hw
    exact_mod_cast this
  have hcard_pos : 0 < Fintype.card I := Fintype.card_pos_iff.mpr P.isTree.connected.nonempty
  exact P.hasPrescribedPowerBound_of_card_eq_one (by omega) hk hbal flip

end ConnectedPiece

/-- A minimal connected counterexample piece for a fixed real `λ > 1` (`powers.tex`, §2.1):
`|I| ≥ 2`, `SatisfiesBal lam`, its `k`-th power fails `O(n^(2 - 1/λ))` in orientation `flip`,
while every proper connected subpiece satisfies `O(n^(2 - 1/λ))` for EVERY fixed power `K ≥ 1`
and BOTH class orientations. -/
structure MinimalCounterexample (lam : ℝ) where
  m : ℕ
  piece : ConnectedPiece (Fin m)
  k : ℕ
  flip : Bool
  lam_gt_one : 1 < lam
  m_ge_two : 2 ≤ m
  k_pos : 1 ≤ k
  bal : piece.SatisfiesBal lam
  fails : ¬ piece.HasPrescribedPowerBound lam k flip
  minimal : ∀ (J : Finset (Fin m)) (hJ : piece.IsConnectedSub J),
    J.card < m → ∀ (K : ℕ) (fl : Bool), 1 ≤ K →
      (piece.restrictSub J hJ).HasPrescribedPowerBound lam K fl

/-! ### Reducing `RootedTree` to Connected Interior Pieces (via Gluing Induction) -/

section RootedTreeDecomposition

/-- Helper: path length equals distance in any tree `T : SimpleGraph V`. -/
private lemma tree_path_length_eq_dist {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) {u v : V} (p : T.Walk u v) (hp : p.IsPath) : p.length = T.dist u v := by
  obtain ⟨w, hw⟩ := (hT.connected u v).exists_walk_length_eq_dist
  have hbp : w.bypass.IsPath := w.bypass_isPath
  have heq : p = w.bypass := (hT.existsUnique_path u v).unique hp hbp
  have hle1 : T.dist u v ≤ w.bypass.length := SimpleGraph.dist_le w.bypass
  have hle2 : w.bypass.length ≤ T.dist u v := hw ▸ w.length_bypass_le_length
  rw [heq]; omega

/-- Helper: any walk of length at most `T.dist a b` in a connected graph is a path. -/
private lemma walk_isPath_of_length_le_dist {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hconn : T.Connected) {a b : V} (w : T.Walk a b) (hlen : w.length ≤ T.dist a b) : w.IsPath := by
  induction w with
  | nil => exact Walk.IsPath.nil
  | @cons x y z hxy rest ih =>
    have htri : T.dist x z ≤ T.dist x y + T.dist y z := (hconn x y).dist_triangle_left z
    have hdxy : T.dist x y ≤ 1 := SimpleGraph.dist_le (Walk.cons hxy Walk.nil)
    simp only [Walk.length_cons] at hlen
    have hrest : rest.IsPath := ih (by omega)
    refine Walk.IsPath.cons hrest ?_
    intro hmem
    have h1 := Walk.length_dropUntil_le_length rest hmem
    have h2 := SimpleGraph.dist_le (rest.dropUntil x hmem)
    omega

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- In a tree `T`, if `T[I]` is connected and `r ∈ R` is a root, then `r` has a unique
neighbour in `I`. -/
private lemma root_existsUnique_interior_nbr (T : RootedTree V)
    (hconn : (T.tree.induce (T.interior : Set V)).Connected) {r : V} (hr : r ∈ T.roots) :
    ∃! z : T.interior, T.tree.Adj r z.1 := by
  obtain ⟨z₀, hz₀⟩ := T.interior_nonempty
  obtain ⟨p, hp, _⟩ := T.isTree.existsUnique_path r z₀
  cases p with
  | nil => exact False.elim ((T.mem_interior_iff.mp hz₀) hr)
  | @cons _ w _ hrw rest =>
    have hw_int : w ∈ T.interior := by
      rw [T.mem_interior_iff]
      intro hwR
      exact T.roots_indep hr hwR hrw
    refine ⟨⟨w, hw_int⟩, hrw, ?_⟩
    rintro ⟨z, hz⟩ hrz
    by_contra hne
    have hzw : z ≠ w := fun h => hne (Subtype.ext h)
    obtain ⟨q_ind⟩ := hconn ⟨z, hz⟩ ⟨w, hw_int⟩
    let emb : T.tree.induce (T.interior : Set V) ↪g T.tree :=
      SimpleGraph.Embedding.induce (T.interior : Set V)
    let q := (q_ind.map emb.toHom).bypass
    have hq_path : q.IsPath := Walk.bypass_isPath _
    have hr_not_q : r ∉ q.support := by
      intro hmem
      have hsub := Walk.support_bypass_subset_support (q_ind.map emb.toHom) hmem
      rw [Walk.support_map, List.mem_map] at hsub
      rcases hsub with ⟨x, _, hxr⟩
      have hxr' : x.1 = r := hxr
      exact (T.mem_interior_iff.mp x.2) (hxr' ▸ hr)
    have hpath1 : (Walk.cons hrz q).IsPath := Walk.IsPath.cons hq_path hr_not_q
    have hpath2 : (Walk.cons hrw Walk.nil).IsPath := by
      simp [T.tree.ne_of_adj hrw]
    have heq := (T.isTree.existsUnique_path r w).unique hpath1 hpath2
    have hlen := congrArg Walk.length heq
    have hq0 : q.length = 0 := by
      change q.length + 1 = 1 at hlen
      omega
    have hzw' : z = w := Walk.eq_of_length_eq_zero hq0
    exact hzw hzw'

/-- Convert a `RootedTree V` with connected interior and `EveryNonRootHasRootNeighbour` into
a `ConnectedPiece T.interior`. -/
noncomputable def RootedTree.toConnectedPiece (T : RootedTree V)
    (hconn : (T.tree.induce (T.interior : Set V)).Connected)
    (hnbr : T.EveryNonRootHasRootNeighbour) :
    ConnectedPiece T.interior where
  tree := T.tree.induce (T.interior : Set V)
  isTree := by
    refine ⟨hconn, fun u p hp => ?_⟩
    let emb : T.tree.induce (T.interior : Set V) ↪g T.tree :=
      SimpleGraph.Embedding.induce (T.interior : Set V)
    exact T.isTree.isAcyclic (p.map emb.toHom) (hp.map emb.injective)
  r := fun z => (by classical exact (T.roots.filter (fun r => T.tree.Adj z.1 r)).card)
  r_pos := fun z => by
    classical
    obtain ⟨r, hr, hadj⟩ := hnbr z.1 z.2
    exact Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨hr, hadj⟩⟩
  isA := fun z => T.canonicalSide z.1
  proper := fun _ _ h => T.canonicalSide_proper h

/-- When `T[I]` is connected, `T.maxDensity ≤ lam` implies `(T.toConnectedPiece).SatisfiesBal lam`. -/
lemma RootedTree.toConnectedPiece_satisfiesBal (T : RootedTree V)
    (hconn : (T.tree.induce (T.interior : Set V)).Connected)
    (hnbr : T.EveryNonRootHasRootNeighbour)
    {lam : ℝ} (hlam : T.maxDensity ≤ lam) :
    (T.toConnectedPiece hconn hnbr).SatisfiesBal lam := by
  classical
  intro J hJ
  let J' : Finset V := J.map ⟨Subtype.val, Subtype.val_injective⟩
  have hJ'sub : J' ⊆ T.interior := by
    intro v hv
    rcases Finset.mem_map.mp hv with ⟨z, _, rfl⟩
    exact z.2
  have hJ'ne : J'.Nonempty := hJ.1.map
  have hJ'card : J'.card = J.card := Finset.card_map _
  have hmax : (T.eCount J' : ℝ) / (J'.card : ℝ) ≤ lam :=
    le_trans (T.le_maxDensity hJ'sub hJ'ne) hlam
  have hJpos : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.mpr hJ.1.card_pos
  have he_le : (T.eCount J' : ℝ) ≤ lam * (J.card : ℝ) := by
    rw [hJ'card, div_le_iff₀ hJpos] at hmax
    exact hmax
  let E_int := T.tree.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ J')
  let E_root := T.tree.edgeFinset.filter (fun e => ∃ u ∈ J', ∃ r ∈ T.roots, e = s(u, r))
  have hdisj : Disjoint E_int E_root := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    rcases (Finset.mem_filter.mp h2).2 with ⟨u, _, r, hr, rfl⟩
    have hrJ' := (Finset.mem_filter.mp h1).2 r (Sym2.mem_mk_right _ _)
    exact (T.mem_interior_iff.mp (hJ'sub hrJ')) hr
  have hunion : T.edgesOn J' = E_int ∪ E_root := by
    ext e
    simp only [RootedTree.edgesOn, E_int, E_root, Finset.mem_union, Finset.mem_filter]
    tauto
  have heCount_eq : T.eCount J' = E_int.card + E_root.card := by
    rw [RootedTree.eCount, hunion, Finset.card_union_of_disjoint hdisj]
  have hJ'tree : (T.tree.induce (J' : Set V)).IsTree := by
    refine ⟨?_, fun u p hp => ?_⟩
    · have hne : Nonempty J' := ⟨⟨hJ.1.choose.1, Finset.mem_map.mpr ⟨_, hJ.1.choose_spec, rfl⟩⟩⟩
      refine ⟨fun u v => ?_⟩
      obtain ⟨u0, hu0, hu0eq⟩ := Finset.mem_map.mp u.2
      obtain ⟨v0, hv0, hv0eq⟩ := Finset.mem_map.mp v.2
      obtain ⟨w⟩ := hJ.2 ⟨u0, hu0⟩ ⟨v0, hv0⟩
      have hmap : ∀ {a b : J}
          (p : ((T.toConnectedPiece hconn hnbr).tree.induce (J : Set T.interior)).Walk a b),
          (T.tree.induce (J' : Set V)).Reachable
            ⟨a.1.1, Finset.mem_map.mpr ⟨a.1, a.2, rfl⟩⟩
            ⟨b.1.1, Finset.mem_map.mpr ⟨b.1, b.2, rfl⟩⟩ := by
        intro a b p
        induction p with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons x y z hxy _ ih =>
          have hadj' : (T.tree.induce (J' : Set V)).Adj
              ⟨x.1.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
              ⟨y.1.1, Finset.mem_map.mpr ⟨y.1, y.2, rfl⟩⟩ := hxy
          exact SimpleGraph.Reachable.trans hadj'.reachable ih
      have hr := hmap w
      have hu_eq : (⟨u0.1, Finset.mem_map.mpr ⟨u0, hu0, rfl⟩⟩ : J') = u := Subtype.ext hu0eq
      have hv_eq : (⟨v0.1, Finset.mem_map.mpr ⟨v0, hv0, rfl⟩⟩ : J') = v := Subtype.ext hv0eq
      rwa [hu_eq, hv_eq] at hr
    · let emb : T.tree.induce (J' : Set V) ↪g T.tree := SimpleGraph.Embedding.induce (J' : Set V)
      exact T.isTree.isAcyclic (p.map emb.toHom) (hp.map emb.injective)
  have hEint_card : E_int.card + 1 = J.card := by
    have h1 := edgeCount_of_isTree hJ'tree
    rw [edgeCount_induce_eq_card_filter] at h1
    have h2 : Fintype.card (J' : Set V) = J'.card := Fintype.card_coe J'
    rw [h2, hJ'card] at h1
    convert h1 using 2
  have hEroot_card : E_root.card = ∑ z ∈ J, (T.toConnectedPiece hconn hnbr).r z := by
    have hbiU : E_root = J.biUnion (fun z =>
        (T.roots.filter (fun r => T.tree.Adj z.1 r)).image (fun r => s(z.1, r))) := by
      ext e
      simp only [E_root, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image,
        SimpleGraph.mem_edgeFinset]
      constructor
      · rintro ⟨he, u, huJ', r, hr, rfl⟩
        rcases Finset.mem_map.mp huJ' with ⟨z, hzJ, rfl⟩
        exact ⟨z, hzJ, r, ⟨hr, he⟩, rfl⟩
      · rintro ⟨z, hzJ, r, ⟨hr, hadj⟩, rfl⟩
        exact ⟨hadj, z.1, Finset.mem_map.mpr ⟨z, hzJ, rfl⟩, r, hr, rfl⟩
    rw [hbiU, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.card_image_of_injective]
      · rfl
      · intro r₁ r₂ heq
        rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, h2⟩
        · exact h2
        · exact h2.trans h1
    · intro z₁ _ z₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e he1 he2
      rcases Finset.mem_image.mp he1 with ⟨r₁, hr₁, rfl⟩
      rcases Finset.mem_image.mp he2 with ⟨r₂, hr₂, heq⟩
      simp only [Finset.mem_filter] at hr₁ hr₂
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hne (Subtype.ext h1.symm)
      · exact (T.mem_interior_iff.mp z₂.2) (h1 ▸ hr₁.1)
  have hnat : T.eCount J' + 1 = J.card + ∑ z ∈ J, (T.toConnectedPiece hconn hnbr).r z := by omega
  have hcast : (T.eCount J' : ℝ) + 1 =
      (J.card : ℝ) + ((∑ z ∈ J, (T.toConnectedPiece hconn hnbr).r z : ℕ) : ℝ) := by
    exact_mod_cast hnat
  unfold ConnectedPiece.wSet
  rw [treeWeight_eq]
  linarith

/-- When `T[I]` is connected, `T.treePower k` is isomorphic (preserving 2-coloring identically)
to `(T.toConnectedPiece hconn hnbr).piecePower k`. -/
lemma RootedTree.exBipartite_treePower_eq_piecePower (T : RootedTree V)
    (hconn : (T.tree.induce (T.interior : Set V)).Connected)
    (hnbr : T.EveryNonRootHasRootNeighbour) (k n : ℕ) (flip : Bool) :
    exBipartite n (T.treePower k) flip =
      exBipartite n ((T.toConnectedPiece hconn hnbr).piecePower k) flip := by
  classical
  let P := T.toConnectedPiece hconn hnbr
  let owner : { v : V // v ∈ T.roots } → T.interior := fun r =>
    (root_existsUnique_interior_nbr T hconn r.2).exists.choose
  have howner_adj : ∀ r : { v : V // v ∈ T.roots }, T.tree.Adj r.1 (owner r).1 := fun r =>
    (root_existsUnique_interior_nbr T hconn r.2).exists.choose_spec
  have howner_uniq : ∀ (r : { v : V // v ∈ T.roots }) (z : T.interior),
      T.tree.Adj r.1 z.1 → z = owner r := fun r z hadj =>
    (root_existsUnique_interior_nbr T hconn r.2).unique hadj (howner_adj r)
  let eqvRoot : { v : V // v ∈ T.roots } ≃ (Σ z : T.interior, Fin (P.r z)) := by
    let e_z : ∀ z : T.interior,
        { r : { v : V // v ∈ T.roots } // owner r = z } ≃ Fin (P.r z) := fun z =>
      (Equiv.ofBijective
        (fun x : { r : { v : V // v ∈ T.roots } // owner r = z } =>
          (⟨x.1.1, Finset.mem_filter.mpr ⟨x.1.2, by
            have := howner_adj x.1; rw [x.2] at this; exact T.tree.symm.symm _ _ this⟩⟩ :
            { r : V // r ∈ T.roots.filter (fun r => T.tree.Adj z.1 r) }))
        ⟨fun a b h => by
          dsimp only at h
          have hval : a.1.1 = b.1.1 :=
            congrArg (fun x : { r : V // r ∈ T.roots.filter (fun r => T.tree.Adj z.1 r) } => x.1) h
          exact Subtype.ext (Subtype.ext hval),
         fun y => by
          have hy := Finset.mem_filter.mp y.2
          refine ⟨⟨⟨y.1, hy.1⟩, ?_⟩, Subtype.ext rfl⟩
          exact (howner_uniq ⟨y.1, hy.1⟩ z (T.tree.symm.symm _ _ hy.2)).symm⟩).trans
      (Fintype.equivFinOfCardEq (Fintype.card_coe _))
    exact (Equiv.sigmaFiberEquiv owner).symm.trans (Equiv.sigmaCongrRight e_z)
  have heqvRoot_fst : ∀ r : { v : V // v ∈ T.roots }, (eqvRoot r).1 = owner r := fun _ => rfl
  let eqv : RootedTree.TreePowerVertex T k ≃ ConnectedPiece.PiecePowerVertex P k :=
    Equiv.sumCongr eqvRoot (Equiv.refl _)
  refine exBipartite_congr_equiv n (T.treePower k) (P.piecePower k) flip eqv ?_ ?_
  · rintro (r | ⟨i, u⟩) (r' | ⟨j, v⟩)
    · exact Iff.rfl
    · simp only [RootedTree.treePower, RootedTree.treePowerGraph, ConnectedPiece.piecePower, eqv,
        Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply]
      change T.tree.Adj r.1 v.1 ↔ (eqvRoot r).1 = v
      rw [heqvRoot_fst]
      constructor
      · intro h; exact (howner_uniq r v h).symm
      · rintro rfl; exact howner_adj r
    · simp only [RootedTree.treePower, RootedTree.treePowerGraph, ConnectedPiece.piecePower, eqv,
        Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply]
      change T.tree.Adj u.1 r'.1 ↔ u = (eqvRoot r').1
      rw [heqvRoot_fst]
      constructor
      · intro h; exact howner_uniq r' u (T.tree.symm.symm _ _ h)
      · rintro rfl; exact T.tree.symm.symm _ _ (howner_adj r')
    · simp only [RootedTree.treePower, RootedTree.treePowerGraph, ConnectedPiece.piecePower, eqv,
        Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply]
      rfl
  · rintro (r | ⟨i, u⟩)
    · simp only [RootedTree.treePower, RootedTree.treePowerProj, ConnectedPiece.piecePower, eqv,
        Equiv.sumCongr_apply, Sum.map_inl]
      change T.canonicalSide r.1 = !(P.isA (eqvRoot r).1)
      rw [heqvRoot_fst]
      have hne := T.canonicalSide_proper (howner_adj r)
      change T.canonicalSide r.1 = !(T.canonicalSide (owner r).1)
      cases hr : T.canonicalSide r.1 <;> cases ho : T.canonicalSide (owner r).1 <;> simp_all
    · simp only [RootedTree.treePower, RootedTree.treePowerProj, ConnectedPiece.piecePower, eqv,
        Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply]
      rfl

/-- Splitting a `RootedTree V` whose interior `T[I]` is disconnected at a single root `r₀`
into two strictly smaller `RootedTree`s whose `k`-th powers glue at `r₀` to give `T.treePower k`. -/
private lemma rootedTree_split_disconnected (T : RootedTree V)
    (hdisc : ¬(T.tree.induce (T.interior : Set V)).Connected)
    (hnbr : T.EveryNonRootHasRootNeighbour) :
    ∃ (V₀ V₁ : Finset V) (r₀ : V) (_hr₀R : r₀ ∈ T.roots) (hr₀0 : r₀ ∈ V₀) (hr₀1 : r₀ ∈ V₁)
      (T₀ : RootedTree V₀) (T₁ : RootedTree V₁),
      T₀.interior.card < T.interior.card ∧
      T₁.interior.card < T.interior.card ∧
      T₀.EveryNonRootHasRootNeighbour ∧
      T₁.EveryNonRootHasRootNeighbour ∧
      T₀.maxDensity ≤ T.maxDensity ∧
      T₁.maxDensity ≤ T.maxDensity ∧
      (∀ k,
        ∃ b₀ b₁ : Bool,
          let F₀ := (T₀.treePower k).flipSide b₀
          let F₁ := (T₁.treePower k).flipSide b₁
          ∃ (hr0 : (⟨r₀, hr₀0⟩ : V₀) ∈ T₀.roots) (hr1 : (⟨r₀, hr₀1⟩ : V₁) ∈ T₁.roots)
            (hs : F₀.side (Sum.inl ⟨⟨r₀, hr₀0⟩, hr0⟩) = F₁.side (Sum.inl ⟨⟨r₀, hr₀1⟩, hr1⟩)),
            ∀ n flip, exBipartite n (T.treePower k) flip =
              exBipartite n (gluedBipartite F₀ (Sum.inl ⟨⟨r₀, hr₀0⟩, hr0⟩)
                F₁ (Sum.inl ⟨⟨r₀, hr₀1⟩, hr1⟩) hs) flip) := by
  classical
  let G_I := T.tree.induce (T.interior : Set V)
  let comp : T.interior → Finset V := fun z =>
    T.interior.filter (fun w => ∃ hw : w ∈ T.interior, G_I.Reachable z ⟨w, hw⟩)
  have hcomp_ne : ∀ z : T.interior, (comp z).Nonempty := fun z =>
    ⟨z.1, Finset.mem_filter.mpr ⟨z.2, z.2, SimpleGraph.Reachable.refl z⟩⟩
  let minDist : T.interior → ℕ := fun z =>
    (comp z).inf' (hcomp_ne z) (fun w => T.tree.dist T.baseRoot w)
  have hI_ne : (Finset.univ : Finset T.interior).Nonempty :=
    ⟨⟨T.interior_nonempty.choose, T.interior_nonempty.choose_spec⟩, Finset.mem_univ _⟩
  obtain ⟨z₀, _, hz₀_max⟩ := Finset.exists_max_image Finset.univ minDist hI_ne
  obtain ⟨z₁_val, hz₁_comp, hz₁_min⟩ :=
    Finset.exists_min_image (comp z₀) (fun w => T.tree.dist T.baseRoot w) (hcomp_ne z₀)
  have hz₁_int : z₁_val ∈ T.interior := (Finset.mem_filter.mp hz₁_comp).1
  have hz₁_reach : G_I.Reachable z₀ ⟨z₁_val, hz₁_int⟩ := (Finset.mem_filter.mp hz₁_comp).2.choose_spec
  have hminDist_z₀ : minDist z₀ = T.tree.dist T.baseRoot z₁_val := by
    apply le_antisymm
    · exact Finset.inf'_le _ hz₁_comp
    · rw [Finset.le_inf'_iff]; exact hz₁_min
  -- Find the parent `r₀` of `z₁_val` toward `T.baseRoot`.
  have hz₁_ne_base : z₁_val ≠ T.baseRoot := fun h =>
    (T.mem_interior_iff.mp hz₁_int) (h ▸ T.baseRoot_mem_roots)
  obtain ⟨p_z1, hp_z1, _⟩ := T.isTree.existsUnique_path z₁_val T.baseRoot
  have hp_len : p_z1.length = T.tree.dist z₁_val T.baseRoot :=
    tree_path_length_eq_dist T.isTree p_z1 hp_z1
  have hp_pos : p_z1.length ≠ 0 := by
    rw [hp_len]
    intro h0
    rw [SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable] at h0
    rcases h0 with h | h
    · exact hz₁_ne_base h
    · exact h (T.isTree.connected _ _)
  obtain ⟨r₀, hr₀_adj, hr₀_dist⟩ :
      ∃ r₀ : V, T.tree.Adj r₀ z₁_val ∧
        T.tree.dist T.baseRoot z₁_val = T.tree.dist T.baseRoot r₀ + 1 := by
    cases p_z1 with
    | nil => exact False.elim (hp_pos rfl)
    | @cons _ r₀ _ hz1r rest =>
      have hrest_len : rest.length = T.tree.dist r₀ T.baseRoot :=
        tree_path_length_eq_dist T.isTree rest hp_z1.of_cons
      refine ⟨r₀, T.tree.symm.symm _ _ hz1r, ?_⟩
      rw [T.tree.dist_comm (u := T.baseRoot) (v := z₁_val),
        T.tree.dist_comm (u := T.baseRoot) (v := r₀)]
      simp only [Walk.length_cons] at hp_len
      omega
  have hr₀R : r₀ ∈ T.roots := by
    by_contra hnotR
    have hr₀I : r₀ ∈ T.interior := T.mem_interior_iff.mpr hnotR
    have hr₀_comp : r₀ ∈ comp z₀ := Finset.mem_filter.mpr
      ⟨hr₀I, hr₀I, hz₁_reach.trans (SimpleGraph.Adj.reachable (T.tree.symm.symm _ _ hr₀_adj))⟩
    have hle := hz₁_min r₀ hr₀_comp
    omega
  -- Downward subtree `D` of `z₁_val` away from `T.baseRoot`.
  let D : Finset V := Finset.univ.filter (fun v =>
    T.tree.dist T.baseRoot z₁_val + T.tree.dist z₁_val v = T.tree.dist T.baseRoot v)
  have hz₁D : z₁_val ∈ D := by simp [D]
  have hr₀_notD : r₀ ∉ D := by
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hbase_notD : T.baseRoot ∉ D := by
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.dist_self]
    omega
  -- Crucial boundary property: the ONLY edge leaving `D` is `z₁_val ~ r₀`.
  have hD_boundary : ∀ u v : V, u ∈ D → v ∉ D → T.tree.Adj u v → u = z₁_val ∧ v = r₀ := by
    intro u v huD hvnotD huv
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at huD hvnotD
    have hduv : T.tree.dist u v = 1 := by
      have hle : T.tree.dist u v ≤ 1 := SimpleGraph.dist_le (Walk.cons huv Walk.nil)
      have hne : T.tree.dist u v ≠ 0 := by
        rw [ne_eq, SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable]
        push Not
        exact ⟨T.tree.ne_of_adj huv, T.isTree.connected u v⟩
      omega
    have htri1 := (T.isTree.connected T.baseRoot z₁_val).dist_triangle_left v
    have htri2 := (T.isTree.connected z₁_val u).dist_triangle_left v
    rcases T.isTree.dist_eq_dist_add_one_of_adj T.baseRoot huv with hlt | hgt
    · -- `dist(base, u) = dist(base, v) + 1`
      by_cases huz : u = z₁_val
      · subst huz
        refine ⟨rfl, ?_⟩
        -- Both `r₀` and `v` are adjacent to `u` with `dist(base, ·) + 1 = dist(base, u)`, so `v = r₀`.
        obtain ⟨q1, hq1, _⟩ := T.isTree.existsUnique_path r₀ T.baseRoot
        obtain ⟨q2, hq2, _⟩ := T.isTree.existsUnique_path v T.baseRoot
        have hq1l := tree_path_length_eq_dist T.isTree q1 hq1
        have hq2l := tree_path_length_eq_dist T.isTree q2 hq2
        have hu_not1 : u ∉ q1.support := by
          intro hm
          have h1 := Walk.length_dropUntil_le_length q1 hm
          have h2 := SimpleGraph.dist_le (q1.dropUntil u hm)
          rw [T.tree.dist_comm (u := u) (v := T.baseRoot)] at h2
          rw [hq1l, T.tree.dist_comm (u := r₀) (v := T.baseRoot)] at h1
          omega
        have hu_not2 : u ∉ q2.support := by
          intro hm
          have h1 := Walk.length_dropUntil_le_length q2 hm
          have h2 := SimpleGraph.dist_le (q2.dropUntil u hm)
          rw [T.tree.dist_comm (u := u) (v := T.baseRoot)] at h2
          rw [hq2l, T.tree.dist_comm (u := v) (v := T.baseRoot)] at h1
          omega
        have heq := (T.isTree.existsUnique_path u T.baseRoot).unique
          (Walk.IsPath.cons hq1 hu_not1 (h := T.tree.symm.symm _ _ hr₀_adj))
          (Walk.IsPath.cons hq2 hu_not2 (h := huv))
        have hsnd := congrArg (fun w => w.getVert 1) heq
        exact (by simpa using hsnd : r₀ = v).symm
      · exfalso
        -- Since `u ≠ z₁_val`, `dist(z₁_val, u) ≥ 1`, and we must have `dist(z₁_val, u) = dist(z₁_val, v) + 1`.
        rcases T.isTree.dist_eq_dist_add_one_of_adj z₁_val huv with hzl | hzg
        · exact hvnotD (by omega)
        · -- Then `dist(z₁, v) = dist(z₁, u) + 1`, so `dist(base, z₁) + dist(z₁, v) = dist(base, v) + 2`,
          -- impossible since the unique path from `u` to `base` passes through `z₁` AND starts with `u ~ v`.
          obtain ⟨q1, hq1, _⟩ := T.isTree.existsUnique_path u z₁_val
          obtain ⟨q2, hq2, _⟩ := T.isTree.existsUnique_path z₁_val T.baseRoot
          have hq1l := tree_path_length_eq_dist T.isTree q1 hq1
          have hq2l := tree_path_length_eq_dist T.isTree q2 hq2
          obtain ⟨qv, hqv, _⟩ := T.isTree.existsUnique_path v T.baseRoot
          have hqvl := tree_path_length_eq_dist T.isTree qv hqv
          have hu_notv : u ∉ qv.support := by
            intro hm
            have h1 := Walk.length_dropUntil_le_length qv hm
            have h2 := SimpleGraph.dist_le (qv.dropUntil u hm)
            rw [T.tree.dist_comm (u := u) (v := T.baseRoot)] at h2
            rw [hqvl, T.tree.dist_comm (u := v) (v := T.baseRoot)] at h1
            omega
          have hpath_uv : (Walk.cons huv qv).IsPath := Walk.IsPath.cons hqv hu_notv
          have hpath_cat : (q1.append q2).IsPath := by
            have hlen_app : (q1.append q2).length = T.tree.dist u T.baseRoot := by
              rw [Walk.length_append, hq1l, hq2l, T.tree.dist_comm (u := u) (v := z₁_val),
                T.tree.dist_comm (u := z₁_val) (v := T.baseRoot),
                T.tree.dist_comm (u := u) (v := T.baseRoot)]
              omega
            exact walk_isPath_of_length_le_dist T.isTree.connected _ (le_of_eq hlen_app)
          have heq := (T.isTree.existsUnique_path u T.baseRoot).unique hpath_uv hpath_cat
          cases q1 with
          | nil => exact huz rfl
          | @cons _ w _ huw rest =>
            have hsnd := congrArg (fun x => x.getVert 1) heq
            have hvw : v = w := by simpa using hsnd
            have hrlen := tree_path_length_eq_dist T.isTree rest hq1.of_cons
            simp only [Walk.length_cons] at hq1l
            rw [T.tree.dist_comm (u := u) (v := z₁_val)] at hq1l
            have hdist_vw : T.tree.dist w z₁_val = T.tree.dist z₁_val v := by
              rw [← hvw, T.tree.dist_comm]
            omega
    · -- `dist(base, v) = dist(base, u) + 1`, so `v ∈ D`!
      exfalso
      rcases T.isTree.dist_eq_dist_add_one_of_adj z₁_val huv with hzl | hzg
      · omega
      · exact hvnotD (by omega)
  -- Show `comp z₀ ⊆ D` and `D ∩ T.interior = comp z₀`.
  have hwalk_stay_D : ∀ {a b : T.interior}, a.1 ∈ D → G_I.Reachable a b → b.1 ∈ D := by
    intro a b haD hr
    obtain ⟨w⟩ := hr
    induction w with
    | nil => exact haD
    | @cons x y z hxy _ ih =>
      apply ih
      by_contra hynotD
      have ⟨_, hyr₀⟩ := hD_boundary x.1 y.1 haD hynotD hxy
      exact (T.mem_interior_iff.mp y.2) (hyr₀ ▸ hr₀R)
  have hcomp_sub_D : comp z₀ ⊆ D := by
    intro w hw
    have hwI : w ∈ T.interior := (Finset.mem_filter.mp hw).1
    have hreach : G_I.Reachable ⟨z₁_val, hz₁_int⟩ ⟨w, hwI⟩ :=
      hz₁_reach.symm.trans (Finset.mem_filter.mp hw).2.choose_spec
    exact hwalk_stay_D hz₁D hreach
  have hD_int_eq : D ∩ T.interior = comp z₀ := by
    apply Finset.Subset.antisymm
    · intro v hv
      rcases Finset.mem_inter.mp hv with ⟨hvD, hvI⟩
      by_contra hnot
      have hcomp_v_sub_D : comp ⟨v, hvI⟩ ⊆ D := by
        intro w hw
        have hwI : w ∈ T.interior := (Finset.mem_filter.mp hw).1
        exact hwalk_stay_D hvD (Finset.mem_filter.mp hw).2.choose_spec
      have hz1_not_v : z₁_val ∉ comp ⟨v, hvI⟩ := by
        intro hm
        have hr : G_I.Reachable ⟨v, hvI⟩ ⟨z₁_val, hz₁_int⟩ :=
          (Finset.mem_filter.mp hm).2.choose_spec
        exact hnot (Finset.mem_filter.mpr ⟨hvI, hvI, hz₁_reach.trans hr.symm⟩)
      have hgt : minDist z₀ < minDist ⟨v, hvI⟩ := by
        rw [hminDist_z₀]
        unfold minDist
        rw [Finset.lt_inf'_iff]
        intro w hw
        have hwD := hcomp_v_sub_D hw
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hwD
        have hwne : w ≠ z₁_val := fun h => hz1_not_v (h ▸ hw)
        have hd_pos : 0 < T.tree.dist z₁_val w := by
          by_contra h0
          have h0' : T.tree.dist z₁_val w = 0 := by omega
          rw [SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable] at h0'
          rcases h0' with h | h
          · exact hwne h.symm
          · exact h (T.isTree.connected _ _)
        omega
      have hle := hz₀_max ⟨v, hvI⟩ (Finset.mem_univ _)
      omega
    · intro w hw
      exact Finset.mem_inter.mpr ⟨hcomp_sub_D hw, (Finset.mem_filter.mp hw).1⟩
  -- Since `G_I` is disconnected, there exists an interior vertex `z₂ ∉ comp z₀ = D ∩ T.interior`.
  have hz₂_ex : ∃ z₂ ∈ T.interior, z₂ ∉ D := by
    by_contra hall
    push Not at hall
    apply hdisc
    have : Nonempty T.interior := ⟨z₀⟩
    refine ⟨fun u v => ?_⟩
    have hu : u.1 ∈ comp z₀ := by
      rw [← hD_int_eq]; exact Finset.mem_inter.mpr ⟨hall u.1 u.2, u.2⟩
    have hv : v.1 ∈ comp z₀ := by
      rw [← hD_int_eq]; exact Finset.mem_inter.mpr ⟨hall v.1 v.2, v.2⟩
    exact ((Finset.mem_filter.mp hu).2.choose_spec).symm.trans
      (Finset.mem_filter.mp hv).2.choose_spec
  obtain ⟨z₂, hz₂I, hz₂notD⟩ := hz₂_ex
  -- Define `V₀ = univ \ D` and `V₁ = insert r₀ D`.
  let V₀ : Finset V := Finset.univ \ D
  let V₁ : Finset V := insert r₀ D
  have hr₀0 : r₀ ∈ V₀ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hr₀_notD⟩
  have hr₀1 : r₀ ∈ V₁ := Finset.mem_insert_self r₀ D
  have hz₂0 : z₂ ∈ V₀ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz₂notD⟩
  have hz₁1 : z₁_val ∈ V₁ := Finset.mem_insert_of_mem hz₁D
  have hbase0 : T.baseRoot ∈ V₀ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hbase_notD⟩
  -- Both `T.tree.induce V₀` and `T.tree.induce V₁` are trees.
  have hT₀_tree : (T.tree.induce (V₀ : Set V)).IsTree := by
    refine ⟨?_, fun u p hp => ?_⟩
    · have : Nonempty V₀ := ⟨⟨T.baseRoot, hbase0⟩⟩
      refine ⟨fun u v => ?_⟩
      suffices hreach : ∀ x : V₀,
          (T.tree.induce (V₀ : Set V)).Reachable x ⟨T.baseRoot, hbase0⟩ by
        exact (hreach u).trans (hreach v).symm
      intro x
      obtain ⟨p, hp, _⟩ := T.isTree.existsUnique_path x.1 T.baseRoot
      have hstay : ∀ w ∈ p.support, w ∈ V₀ := by
        intro w hw
        by_contra hnotV₀
        have hwD : w ∈ D := by
          simp only [V₀, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hnotV₀
          exact hnotV₀
        -- Since `x.1 ∉ D` and `w ∈ D` lies on the unique path from `x.1` to `baseRoot`,
        -- `T.tree.dist baseRoot x = dist baseRoot w + dist w x`, so `x ∈ D`, contradiction!
        have hlen := tree_path_length_eq_dist T.isTree p hp
        have htake := tree_path_length_eq_dist T.isTree (p.takeUntil w hw) (hp.takeUntil hw)
        have hdrop := tree_path_length_eq_dist T.isTree (p.dropUntil w hw) (hp.dropUntil hw)
        have hsum : (p.takeUntil w hw).length + (p.dropUntil w hw).length = p.length := by
          rw [← Walk.length_append, Walk.take_spec]
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hwD
        have htri := (T.isTree.connected z₁_val w).dist_triangle_left x.1
        have htri2 := (T.isTree.connected T.baseRoot z₁_val).dist_triangle_left x.1
        rw [T.tree.dist_comm (u := x.1) (v := T.baseRoot)] at hlen
        rw [T.tree.dist_comm (u := w) (v := T.baseRoot)] at hdrop
        rw [T.tree.dist_comm (u := x.1) (v := w)] at htake
        have hxD : x.1 ∈ D := by
          simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        exact (Finset.mem_sdiff.mp x.2).2 hxD
      have hlift : ∀ {a b : V} (q : T.tree.Walk a b) (hq : ∀ w ∈ q.support, w ∈ V₀),
          (T.tree.induce (V₀ : Set V)).Reachable
            ⟨a, hq a (Walk.start_mem_support q)⟩ ⟨b, hq b (Walk.end_mem_support q)⟩ := by
        intro a b q hq
        induction q with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons a₁ b₁ c₁ hab _ ih =>
          have hrest := ih (fun w hw => hq w (List.mem_cons_of_mem a₁ hw))
          have hadj' : (T.tree.induce (V₀ : Set V)).Adj
              ⟨a₁, hq a₁ (Walk.start_mem_support _)⟩
              ⟨b₁, hq b₁ (List.mem_cons_of_mem a₁ (Walk.start_mem_support _))⟩ := hab
          exact SimpleGraph.Reachable.trans hadj'.reachable hrest
      exact hlift p hstay
    · let emb : T.tree.induce (V₀ : Set V) ↪g T.tree := SimpleGraph.Embedding.induce (V₀ : Set V)
      exact T.isTree.isAcyclic (p.map emb.toHom) (hp.map emb.injective)
  have hT₁_tree : (T.tree.induce (V₁ : Set V)).IsTree := by
    refine ⟨?_, fun u p hp => ?_⟩
    · have : Nonempty V₁ := ⟨⟨z₁_val, hz₁1⟩⟩
      refine ⟨fun u v => ?_⟩
      suffices hreach : ∀ x : V₁,
          (T.tree.induce (V₁ : Set V)).Reachable x ⟨z₁_val, hz₁1⟩ by
        exact (hreach u).trans (hreach v).symm
      intro x
      rcases Finset.mem_insert.mp x.2 with hxr | hxD
      · have hx_eq : x = ⟨r₀, hr₀1⟩ := Subtype.ext hxr
        rw [hx_eq]
        have hadj' : (T.tree.induce (V₁ : Set V)).Adj ⟨r₀, hr₀1⟩ ⟨z₁_val, hz₁1⟩ := hr₀_adj
        exact hadj'.reachable
      · obtain ⟨p, hp, _⟩ := T.isTree.existsUnique_path x.1 z₁_val
        have hstay : ∀ w ∈ p.support, w ∈ V₁ := by
          intro w hw
          refine Finset.mem_insert_of_mem ?_
          have hlen := tree_path_length_eq_dist T.isTree p hp
          have htake := tree_path_length_eq_dist T.isTree (p.takeUntil w hw) (hp.takeUntil hw)
          have hdrop := tree_path_length_eq_dist T.isTree (p.dropUntil w hw) (hp.dropUntil hw)
          have hsum : (p.takeUntil w hw).length + (p.dropUntil w hw).length = p.length := by
            rw [← Walk.length_append, Walk.take_spec]
          simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hxD ⊢
          have htri1 := (T.isTree.connected T.baseRoot z₁_val).dist_triangle_left w
          have htri2 := (T.isTree.connected T.baseRoot w).dist_triangle_left x.1
          rw [T.tree.dist_comm (u := x.1) (v := z₁_val)] at hlen
          rw [T.tree.dist_comm (u := w) (v := z₁_val)] at hdrop
          rw [T.tree.dist_comm (u := x.1) (v := w)] at htake
          omega
        have hlift : ∀ {a b : V} (q : T.tree.Walk a b) (hq : ∀ w ∈ q.support, w ∈ V₁),
            (T.tree.induce (V₁ : Set V)).Reachable
              ⟨a, hq a (Walk.start_mem_support q)⟩ ⟨b, hq b (Walk.end_mem_support q)⟩ := by
          intro a b q hq
          induction q with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons a₁ b₁ c₁ hab _ ih =>
            have hrest := ih (fun w hw => hq w (List.mem_cons_of_mem a₁ hw))
            have hadj' : (T.tree.induce (V₁ : Set V)).Adj
                ⟨a₁, hq a₁ (Walk.start_mem_support _)⟩
                ⟨b₁, hq b₁ (List.mem_cons_of_mem a₁ (Walk.start_mem_support _))⟩ := hab
            exact SimpleGraph.Reachable.trans hadj'.reachable hrest
        exact hlift p hstay
    · let emb : T.tree.induce (V₁ : Set V) ↪g T.tree := SimpleGraph.Embedding.induce (V₁ : Set V)
      exact T.isTree.isAcyclic (p.map emb.toHom) (hp.map emb.injective)
  let R₀ : Finset V₀ := Finset.univ.filter (fun x : V₀ => x.1 ∈ T.roots)
  let R₁ : Finset V₁ := Finset.univ.filter (fun x : V₁ => x.1 ∈ T.roots)
  let T₀ : RootedTree V₀ := {
    tree := T.tree.induce (V₀ : Set V)
    isTree := hT₀_tree
    roots := R₀
    roots_nonempty := ⟨⟨r₀, hr₀0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₀R⟩⟩
    roots_indep := fun _ _ h1 h2 =>
      T.roots_indep (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    interior_nonempty := ⟨⟨z₂, hz₂0⟩, by
      simp [R₀, T.mem_interior_iff.mp hz₂I]⟩
  }
  let T₁ : RootedTree V₁ := {
    tree := T.tree.induce (V₁ : Set V)
    isTree := hT₁_tree
    roots := R₁
    roots_nonempty := ⟨⟨r₀, hr₀1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₀R⟩⟩
    roots_indep := fun _ _ h1 h2 =>
      T.roots_indep (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    interior_nonempty := ⟨⟨z₁_val, hz₁1⟩, by
      simp [R₁, T.mem_interior_iff.mp hz₁_int]⟩
  }
  have hT₀_int_lt : T₀.interior.card < T.interior.card := by
    have hlt : (T₀.interior.map ⟨Subtype.val, Subtype.val_injective⟩) ⊂ T.interior := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro v hv
        rcases Finset.mem_map.mp hv with ⟨x, hx, rfl⟩
        rw [T₀.mem_interior_iff] at hx
        exact T.mem_interior_iff.mpr fun hr => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)
      · intro heq
        have hm : z₁_val ∈ T₀.interior.map ⟨Subtype.val, Subtype.val_injective⟩ :=
          heq.symm ▸ hz₁_int
        rcases Finset.mem_map.mp hm with ⟨x, _, hxz⟩
        have hxz' : x.1 = z₁_val := hxz
        exact (Finset.mem_sdiff.mp x.2).2 (hxz' ▸ hz₁D)
    simpa [Finset.card_map] using Finset.card_lt_card hlt
  have hT₁_int_lt : T₁.interior.card < T.interior.card := by
    have hlt : (T₁.interior.map ⟨Subtype.val, Subtype.val_injective⟩) ⊂ T.interior := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro v hv
        rcases Finset.mem_map.mp hv with ⟨x, hx, rfl⟩
        rw [T₁.mem_interior_iff] at hx
        exact T.mem_interior_iff.mpr fun hr => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)
      · intro heq
        have hm : z₂ ∈ T₁.interior.map ⟨Subtype.val, Subtype.val_injective⟩ :=
          heq.symm ▸ hz₂I
        rcases Finset.mem_map.mp hm with ⟨x, _, hxz⟩
        have hxz' : x.1 = z₂ := hxz
        rcases Finset.mem_insert.mp x.2 with hxr | hxD
        · exact (T.mem_interior_iff.mp hz₂I) (hxz' ▸ hxr ▸ hr₀R)
        · exact hz₂notD (hxz' ▸ hxD)
    simpa [Finset.card_map] using Finset.card_lt_card hlt
  have hT₀_nbr : T₀.EveryNonRootHasRootNeighbour := by
    intro x hx
    have hxI : x.1 ∈ T.interior := by
      rw [T₀.mem_interior_iff] at hx
      exact T.mem_interior_iff.mpr fun hr => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)
    obtain ⟨r, hr, hadj⟩ := hnbr x.1 hxI
    have hr0 : r ∈ V₀ := by
      by_contra hnot
      have hrD : r ∈ D := by
        simp only [V₀, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hnot; exact hnot
      have hxnotD : x.1 ∉ D := (Finset.mem_sdiff.mp x.2).2
      have ⟨_, hxr⟩ := hD_boundary r x.1 hrD hxnotD (T.tree.symm.symm _ _ hadj)
      exact (T.mem_interior_iff.mp hxI) (hxr ▸ hr₀R)
    exact ⟨⟨r, hr0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, hadj⟩
  have hT₁_nbr : T₁.EveryNonRootHasRootNeighbour := by
    intro x hx
    have hxI : x.1 ∈ T.interior := by
      rw [T₁.mem_interior_iff] at hx
      exact T.mem_interior_iff.mpr fun hr => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)
    have hxD : x.1 ∈ D := by
      rcases Finset.mem_insert.mp x.2 with hxr | hxD
      · exact False.elim ((T.mem_interior_iff.mp hxI) (hxr ▸ hr₀R))
      · exact hxD
    obtain ⟨r, hr, hadj⟩ := hnbr x.1 hxI
    have hr1 : r ∈ V₁ := by
      by_cases hrD : r ∈ D
      · exact Finset.mem_insert_of_mem hrD
      · have ⟨_, hrr⟩ := hD_boundary x.1 r hxD hrD hadj
        rw [hrr]; exact hr₀1
    exact ⟨⟨r, hr1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, hadj⟩
  -- `T₀.maxDensity ≤ T.maxDensity` and `T₁.maxDensity ≤ T.maxDensity`.
  have hmax_le_of_induce : ∀ (W : Finset V) (TW : RootedTree W),
      TW.tree = T.tree.induce (W : Set V) →
      TW.roots = Finset.univ.filter (fun x : W => x.1 ∈ T.roots) →
      TW.maxDensity ≤ T.maxDensity := by
    intro W TW htr hrt
    rw [TW.maxDensity_le_iff]
    intro U hU hUne
    let U' : Finset V := U.map ⟨Subtype.val, Subtype.val_injective⟩
    have hU'sub : U' ⊆ T.interior := by
      intro v hv
      rcases Finset.mem_map.mp hv with ⟨x, hx, rfl⟩
      have hxI := hU hx
      rw [TW.mem_interior_iff, hrt] at hxI
      exact T.mem_interior_iff.mpr fun hr => hxI (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)
    have hU'card : U'.card = U.card := Finset.card_map _
    have he_le : TW.eCount U ≤ T.eCount U' := by
      unfold RootedTree.eCount
      refine Finset.card_le_card_of_injOn
        (Sym2.map (fun x : W => x.1)) ?_ (Sym2.map.injective Subtype.val_injective).injOn
      intro e he
      simp only [Finset.mem_coe, TW.mem_edgesOn_iff_subset_union_roots] at he ⊢
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Sym2.map_mk, T.mem_edgesOn_iff_subset_union_roots, SimpleGraph.mem_edgeSet] at he ⊢
        refine ⟨by rw [htr] at he; exact he.1, fun v hv => ?_⟩
        rcases Sym2.mem_iff.mp hv with rfl | rfl
        · rcases Finset.mem_union.mp (he.2 a (Sym2.mem_mk_left _ _)) with haU | haR
          · exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨a, haU, rfl⟩)
          · rw [hrt] at haR; exact Finset.mem_union_right _ (Finset.mem_filter.mp haR).2
        · rcases Finset.mem_union.mp (he.2 b (Sym2.mem_mk_right _ _)) with hbU | hbR
          · exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨b, hbU, rfl⟩)
          · rw [hrt] at hbR; exact Finset.mem_union_right _ (Finset.mem_filter.mp hbR).2
    calc
      (TW.eCount U : ℝ) / (U.card : ℝ)
          ≤ (T.eCount U' : ℝ) / (U'.card : ℝ) := by
            rw [hU'card]
            exact div_le_div_of_nonneg_right (by exact_mod_cast he_le) (Nat.cast_nonneg _)
      _ ≤ T.maxDensity := T.le_maxDensity hU'sub hUne.map
  have hT₀_max : T₀.maxDensity ≤ T.maxDensity := hmax_le_of_induce V₀ T₀ rfl rfl
  have hT₁_max : T₁.maxDensity ≤ T.maxDensity := hmax_le_of_induce V₁ T₁ rfl rfl
  refine ⟨V₀, V₁, r₀, hr₀R, hr₀0, hr₀1, T₀, T₁, hT₀_int_lt, hT₁_int_lt, hT₀_nbr, hT₁_nbr,
    hT₀_max, hT₁_max, ?_⟩
  intro k
  have hcol0 : ∃ b₀ : Bool, ∀ x : V₀, xor (T₀.canonicalSide x) b₀ = T.canonicalSide x.1 := by
    rcases RootedTree.two_coloring_unique_of_connected T₀.isTree.connected
        (fun _ _ h => T₀.canonicalSide_proper h) (fun _ _ h => T.canonicalSide_proper h) with h | h
    · exact ⟨false, fun x => by simpa using h x⟩
    · exact ⟨true, fun x => by simpa using h x⟩
  have hcol1 : ∃ b₁ : Bool, ∀ x : V₁, xor (T₁.canonicalSide x) b₁ = T.canonicalSide x.1 := by
    rcases RootedTree.two_coloring_unique_of_connected T₁.isTree.connected
        (fun _ _ h => T₁.canonicalSide_proper h) (fun _ _ h => T.canonicalSide_proper h) with h | h
    · exact ⟨false, fun x => by simpa using h x⟩
    · exact ⟨true, fun x => by simpa using h x⟩
  obtain ⟨b₀, hb₀⟩ := hcol0
  obtain ⟨b₁, hb₁⟩ := hcol1
  have hr0 : (⟨r₀, hr₀0⟩ : V₀) ∈ T₀.roots := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₀R⟩
  have hr1 : (⟨r₀, hr₀1⟩ : V₁) ∈ T₁.roots := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₀R⟩
  let F₀ := (T₀.treePower k).flipSide b₀
  let F₁ := (T₁.treePower k).flipSide b₁
  have hs : F₀.side (Sum.inl ⟨⟨r₀, hr₀0⟩, hr0⟩) = F₁.side (Sum.inl ⟨⟨r₀, hr₀1⟩, hr1⟩) := by
    simp only [F₀, F₁, BipartiteGraph.flipSide, RootedTree.treePower, RootedTree.treePowerProj]
    rw [hb₀ ⟨r₀, hr₀0⟩, hb₁ ⟨r₀, hr₀1⟩]
  refine ⟨b₀, b₁, hr0, hr1, hs, fun n flip => ?_⟩
  let r₀_1 : RootedTree.TreePowerVertex T₁ k := Sum.inl ⟨⟨r₀, hr₀1⟩, hr1⟩
  let toGlued : RootedTree.TreePowerVertex T k →
      RootedTree.TreePowerVertex T₀ k ⊕ { x : RootedTree.TreePowerVertex T₁ k // x ≠ r₀_1 }
    | Sum.inl ⟨r, hr⟩ =>
      if hD : r ∈ D then
        Sum.inr ⟨Sum.inl ⟨⟨r, Finset.mem_insert_of_mem hD⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩,
          by
            intro h
            have h' : r = r₀ := by
              have h1 := congrArg (fun x => (RootedTree.treePowerProj T₁ k x).1) h
              exact h1
            exact hr₀_notD (h' ▸ hD)⟩
      else
        Sum.inl (Sum.inl ⟨⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hD⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩)
    | Sum.inr (i, ⟨u, hu⟩) =>
      if hD : u ∈ D then
        Sum.inr ⟨Sum.inr (i, ⟨⟨u, Finset.mem_insert_of_mem hD⟩,
          T₁.mem_interior_iff.mpr fun hr =>
            (T.mem_interior_iff.mp hu) (Finset.mem_filter.mp hr).2⟩),
          by intro h; exact Sum.inr_ne_inl h⟩
      else
        Sum.inl (Sum.inr (i, ⟨⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hD⟩⟩,
          T₀.mem_interior_iff.mpr fun hr =>
            (T.mem_interior_iff.mp hu) (Finset.mem_filter.mp hr).2⟩))
  let fromGlued :
      RootedTree.TreePowerVertex T₀ k ⊕ { x : RootedTree.TreePowerVertex T₁ k // x ≠ r₀_1 } →
      RootedTree.TreePowerVertex T k
    | Sum.inl (Sum.inl ⟨⟨r, _⟩, hr⟩) => Sum.inl ⟨r, (Finset.mem_filter.mp hr).2⟩
    | Sum.inl (Sum.inr (i, ⟨⟨u, _⟩, hu⟩)) =>
      Sum.inr (i, ⟨u, T.mem_interior_iff.mpr fun hr =>
        (T₀.mem_interior_iff.mp hu) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)⟩)
    | Sum.inr ⟨Sum.inl ⟨⟨r, _⟩, hr⟩, _⟩ => Sum.inl ⟨r, (Finset.mem_filter.mp hr).2⟩
    | Sum.inr ⟨Sum.inr (i, ⟨⟨u, _⟩, hu⟩), _⟩ =>
      Sum.inr (i, ⟨u, T.mem_interior_iff.mpr fun hr =>
        (T₁.mem_interior_iff.mp hu) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)⟩)
  let eqv : RootedTree.TreePowerVertex T k ≃
      RootedTree.TreePowerVertex T₀ k ⊕ { x : RootedTree.TreePowerVertex T₁ k // x ≠ r₀_1 } := {
    toFun := toGlued
    invFun := fromGlued
    left_inv := by
      rintro (⟨r, hr⟩ | ⟨i, ⟨u, hu⟩⟩) <;> dsimp only [toGlued] <;> split_ifs <;> rfl
    right_inv := by
      rintro ((⟨⟨r, hr0'⟩, hr⟩ | ⟨i, ⟨⟨u, hu0'⟩, hu⟩⟩) | ⟨⟨⟨r, hr1'⟩, hr⟩ | ⟨i, ⟨⟨u, hu1'⟩, hu⟩⟩, hne⟩)
      · have hnotD : r ∉ D := (Finset.mem_sdiff.mp hr0').2
        simp [fromGlued, toGlued, hnotD]
      · have hnotD : u ∉ D := (Finset.mem_sdiff.mp hu0').2
        simp [fromGlued, toGlued, hnotD]
      · have hrD : r ∈ D := by
          rcases Finset.mem_insert.mp hr1' with rfl | hD
          · exact False.elim (hne rfl)
          · exact hD
        simp [fromGlued, toGlued, hrD]
      · have huD : u ∈ D := by
          rcases Finset.mem_insert.mp hu1' with rfl | hD
          · exact False.elim ((T₁.mem_interior_iff.mp hu) hr1)
          · exact hD
        simp [fromGlued, toGlued, huD]
  }
  have hproj_val : ∀ x : RootedTree.TreePowerVertex T k,
      match eqv x with
      | Sum.inl y => (RootedTree.treePowerProj T₀ k y).1 = RootedTree.treePowerProj T k x
      | Sum.inr y => (RootedTree.treePowerProj T₁ k y.1).1 = RootedTree.treePowerProj T k x := by
    rintro (⟨r, hr⟩ | ⟨i, ⟨u, hu⟩⟩) <;> dsimp only [eqv, Equiv.coe_fn_mk, toGlued] <;> split_ifs <;> rfl
  refine exBipartite_congr_equiv n (T.treePower k)
    (gluedBipartite F₀ (Sum.inl ⟨⟨r₀, hr₀0⟩, hr0⟩) F₁ (Sum.inl ⟨⟨r₀, hr₀1⟩, hr1⟩) hs) flip eqv ?_ ?_
  · rintro (⟨r, hr⟩ | ⟨i, ⟨u, hu⟩⟩) (⟨r', hr'⟩ | ⟨j, ⟨v, hv⟩⟩)
    · dsimp only [eqv, Equiv.coe_fn_mk, toGlued]
      split_ifs <;> simp [RootedTree.treePower, RootedTree.treePowerGraph, gluedBipartite, F₀, F₁,
        BipartiteGraph.flipSide]
    · dsimp only [eqv, Equiv.coe_fn_mk, toGlued]
      split_ifs with h1 h2 h2
      · exact Iff.rfl
      · change T.tree.Adj r v ↔ _
        constructor
        · intro hadj
          have ⟨_, hv_r0⟩ := hD_boundary r v h1 h2 hadj
          exact False.elim ((T.mem_interior_iff.mp hv) (hv_r0 ▸ hr₀R))
        · intro h
          cases h.1
      · constructor
        · intro hadj
          have ⟨_, hr_r0⟩ := hD_boundary v r h2 h1 (T.tree.symm.symm _ _ hadj)
          refine ⟨?_, hr_r0 ▸ hadj⟩
          congr 1
          exact Subtype.ext (Subtype.ext hr_r0)
        · rintro ⟨heq, hadj⟩
          have hr_r0 : r = r₀ := by
            have h1' := congrArg (fun x => (RootedTree.treePowerProj T₀ k x).1) heq
            exact h1'
          change T.tree.Adj r v
          rwa [hr_r0]
      · exact Iff.rfl
    · dsimp only [eqv, Equiv.coe_fn_mk, toGlued]
      split_ifs with h1 h2 h2
      · exact Iff.rfl
      · constructor
        · intro hadj
          have ⟨_, hr'_r0⟩ := hD_boundary u r' h1 h2 hadj
          refine ⟨?_, hr'_r0 ▸ hadj⟩
          congr 1
          exact Subtype.ext (Subtype.ext hr'_r0)
        · rintro ⟨heq, hadj⟩
          have hr'_r0 : r' = r₀ := by
            have h1' := congrArg (fun x => (RootedTree.treePowerProj T₀ k x).1) heq
            exact h1'
          change T.tree.Adj u r'
          rwa [hr'_r0]
      · change T.tree.Adj u r' ↔ _
        constructor
        · intro hadj
          have ⟨_, hu_r0⟩ := hD_boundary r' u h2 h1 (T.tree.symm.symm _ _ hadj)
          exact False.elim ((T.mem_interior_iff.mp hu) (hu_r0 ▸ hr₀R))
        · intro h
          cases h.1
      · exact Iff.rfl
    · dsimp only [eqv, Equiv.coe_fn_mk, toGlued]
      split_ifs with h1 h2 h2
      · exact Iff.rfl
      · change (i = j ∧ T.tree.Adj u v) ↔ _
        constructor
        · rintro ⟨_, hadj⟩
          have ⟨_, hv_r0⟩ := hD_boundary u v h1 h2 hadj
          exact False.elim ((T.mem_interior_iff.mp hv) (hv_r0 ▸ hr₀R))
        · intro h
          cases h.1
      · change (i = j ∧ T.tree.Adj u v) ↔ _
        constructor
        · rintro ⟨_, hadj⟩
          have ⟨_, hu_r0⟩ := hD_boundary v u h2 h1 (T.tree.symm.symm _ _ hadj)
          exact False.elim ((T.mem_interior_iff.mp hu) (hu_r0 ▸ hr₀R))
        · intro h
          cases h.1
      · exact Iff.rfl
  · intro x
    have hp := hproj_val x
    cases hx : eqv x with
    | inl y =>
      rw [hx] at hp
      simp only [gluedBipartite, F₀, BipartiteGraph.flipSide, RootedTree.treePower]
      rw [hb₀, hp]
    | inr y =>
      rw [hx] at hp
      simp only [gluedBipartite, F₁, BipartiteGraph.flipSide, RootedTree.treePower]
      rw [hb₁, hp]

end RootedTreeDecomposition

/-- Per-`λ` §2.1 reduction (`powers.tex`, Section 2.1): if `λ ≥ 1` and (when `λ > 1`) there is no
`MinimalCounterexample lam`, then every `RootedTree V` with `T.maxDensity ≤ λ` and
`EveryNonRootHasRootNeighbour` satisfies the `O(n^{2-1/λ})` extremal and prescribed bipartite
bounds for all `k ≥ 1`. -/
theorem rootedTree_bound_of_no_minimalCounterexample {lam : ℝ} (hlam : 1 ≤ lam)
    (hno : 1 < lam → IsEmpty (MinimalCounterexample lam))
    {V : Type} [Fintype V] [DecidableEq V] (T : RootedTree V)
    (hmax : T.maxDensity ≤ lam) (hnbr : T.EveryNonRootHasRootNeighbour)
    (k : ℕ) (hk : 1 ≤ k) :
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (ex n (T.treePower k).graph : ℝ) ≤ C * (n : ℝ) ^ (2 - 1 / lam)) ∧
    (∀ flip : Bool, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (exBipartite n (T.treePower k) flip : ℝ) ≤ C * (n : ℝ) ^ (2 - 1 / lam)) := by
  classical
  -- Step 1: Every `ConnectedPiece (Fin m)` with `SatisfiesBal lam` has `HasPrescribedPowerBound`.
  have hpiece : ∀ (m : ℕ) (P : ConnectedPiece (Fin m)) (k' : ℕ) (flip : Bool),
      1 ≤ k' → P.SatisfiesBal lam → P.HasPrescribedPowerBound lam k' flip := by
    rcases eq_or_lt_of_le hlam with rfl | hlam_gt
    · intro m P k' flip hk' hbal
      exact P.hasPrescribedPowerBound_of_lam_eq_one hk' hbal flip
    · intro m P k' flip hk' hbal
      by_contra hfail
      let BadM : ℕ → Prop := fun m' =>
        ∃ (P' : ConnectedPiece (Fin m')) (k'' : ℕ) (fl' : Bool),
          1 ≤ k'' ∧ P'.SatisfiesBal lam ∧ ¬ P'.HasPrescribedPowerBound lam k'' fl'
      have hex : ∃ m', BadM m' := ⟨m, P, k', flip, hk', hbal, hfail⟩
      let m₀ := Nat.find hex
      obtain ⟨P₀, k₀, fl₀, hk₀, hbal₀, hfail₀⟩ := Nat.find_spec hex
      have hm₀_pos : 1 ≤ m₀ := by
        have hne := P₀.isTree.connected.nonempty
        have hpos : 0 < Fintype.card (Fin m₀) := Fintype.card_pos_iff.mpr hne
        rw [Fintype.card_fin] at hpos
        omega
      have hm₀_ge2 : 2 ≤ m₀ := by
        by_contra hlt
        have hm1 : m₀ = 1 := by omega
        exact hfail₀ (P₀.hasPrescribedPowerBound_of_card_eq_one
          (by rw [Fintype.card_fin]; exact hm1) hk₀ hbal₀ fl₀)
      have hmin : ∀ (J : Finset (Fin m₀)) (hJ : P₀.IsConnectedSub J),
          J.card < m₀ → ∀ (K : ℕ) (fl : Bool), 1 ≤ K →
            (P₀.restrictSub J hJ).HasPrescribedPowerBound lam K fl := by
        intro J hJ hlt K fl hK
        let e : J ≃ Fin J.card := Fintype.equivFinOfCardEq (Fintype.card_coe J)
        let P_J : ConnectedPiece (Fin J.card) := (P₀.restrictSub J hJ).mapEquiv e
        have hbal_J : P_J.SatisfiesBal lam :=
          ConnectedPiece.mapEquiv_satisfiesBal _ e (P₀.restrictSub_satisfiesBal J hJ hbal₀)
        have hnotBad : ¬ BadM J.card := Nat.find_min hex hlt
        have hbound_J : P_J.HasPrescribedPowerBound lam K fl := by
          by_contra hnf
          exact hnotBad ⟨P_J, K, fl, hK, hbal_J, hnf⟩
        rcases hbound_J with ⟨C, hC, hCbound⟩
        refine ⟨C, hC, fun n => ?_⟩
        rw [← ConnectedPiece.exBipartite_piecePower_mapEquiv (P₀.restrictSub J hJ) e K n fl]
        exact hCbound n
      exact (hno hlam_gt).false
        ⟨m₀, P₀, k₀, fl₀, hlam_gt, hm₀_ge2, hk₀, hbal₀, hfail₀, hmin⟩
  -- Step 2: By strong induction on `T'.interior.card`, prove the prescribed bipartite bound.
  have htree : ∀ (sz : ℕ) {V' : Type} [Fintype V'] [DecidableEq V'] (T' : RootedTree V'),
      T'.interior.card ≤ sz → T'.maxDensity ≤ lam → T'.EveryNonRootHasRootNeighbour →
      ∀ (k' : ℕ) (flip : Bool), 1 ≤ k' →
        ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
          (exBipartite n (T'.treePower k') flip : ℝ) ≤ C * (n : ℝ) ^ (2 - 1 / lam) := by
    intro sz
    induction sz with
    | zero =>
      intro V' _ _ T' hle
      have := T'.card_interior_pos
      omega
    | succ sz ih =>
      intro V' _ _ T' hle hmax' hnbr' k' flip hk'
      by_cases hconn : (T'.tree.induce (T'.interior : Set V')).Connected
      · let P := T'.toConnectedPiece hconn hnbr'
        have hbal := T'.toConnectedPiece_satisfiesBal hconn hnbr' hmax'
        let e : T'.interior ≃ Fin T'.interior.card :=
          Fintype.equivFinOfCardEq (Fintype.card_coe T'.interior)
        have hbal' := ConnectedPiece.mapEquiv_satisfiesBal P e hbal
        obtain ⟨C, hC, hCbound⟩ := hpiece T'.interior.card (P.mapEquiv e) k' flip hk' hbal'
        refine ⟨C, hC, fun n => ?_⟩
        rw [T'.exBipartite_treePower_eq_piecePower hconn hnbr' k' n flip,
          ← ConnectedPiece.exBipartite_piecePower_mapEquiv P e k' n flip]
        exact hCbound n
      · obtain ⟨V₀, V₁, r₀, hr₀R, hr₀0, hr₀1, T₀, T₁, hlt0, hlt1, hnbr0, hnbr1,
            hmax0, hmax1, hglue⟩ := rootedTree_split_disconnected T' hconn hnbr'
        obtain ⟨b₀, b₁, hr0, hr1, hs, hglue_eq⟩ := hglue k'
        obtain ⟨C₀, hC₀, hbound₀⟩ := ih T₀ (by omega) (le_trans hmax0 hmax') hnbr0
          k' (xor b₀ flip) hk'
        obtain ⟨C₁, hC₁, hbound₁⟩ := ih T₁ (by omega) (le_trans hmax1 hmax') hnbr1
          k' (xor b₁ flip) hk'
        have hα : 1 ≤ 2 - 1 / lam := by
          have h1 : 1 / lam ≤ 1 := (div_le_one (by linarith)).mpr hlam
          linarith
        have hb₀' : ∀ n : ℕ,
            (exBipartite n ((T₀.treePower k').flipSide b₀) flip : ℝ) ≤
              C₀ * (n : ℝ) ^ (2 - 1 / lam) := fun n => by
          rw [exBipartite_flipSide]; exact hbound₀ n
        have hb₁' : ∀ n : ℕ,
            (exBipartite n ((T₁.treePower k').flipSide b₁) flip : ℝ) ≤
              C₁ * (n : ℝ) ^ (2 - 1 / lam) := fun n => by
          rw [exBipartite_flipSide]; exact hbound₁ n
        obtain ⟨C, hC, hCbound⟩ := gluing_prescribed_copy
          ((T₀.treePower k').flipSide b₀) (Sum.inl ⟨⟨r₀, hr₀0⟩, hr0⟩)
          ((T₁.treePower k').flipSide b₁) (Sum.inl ⟨⟨r₀, hr₀1⟩, hr1⟩)
          hs flip hα hC₀ hC₁ hb₀' hb₁'
        refine ⟨C, hC, fun n => ?_⟩
        rw [hglue_eq n flip]
        exact hCbound n
  have hbip : ∀ flip : Bool, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (exBipartite n (T.treePower k) flip : ℝ) ≤ C * (n : ℝ) ^ (2 - 1 / lam) :=
    fun flip => htree T.interior.card T le_rfl hmax hnbr k flip hk
  refine ⟨?_, hbip⟩
  obtain ⟨C, hC, hCbound⟩ := hbip false
  refine ⟨2 * C, by positivity, fun n => ?_⟩
  have h1 : (ex n (T.treePower k).graph : ℝ) ≤ 2 * (exBipartite n (T.treePower k) false : ℝ) := by
    exact_mod_cast ex_le_two_mul_exBipartite n (T.treePower k) false
  linarith [hCbound n]

/-- Master §2.1 reduction (`powers.tex`, Section 2.1): if for every `λ > 1` there is no
`MinimalCounterexample lam`, then `TheoremTwoStmt` holds in full! -/
theorem theoremTwoStmt_of_no_minimalCounterexample
    (hno : ∀ lam : ℝ, 1 < lam → IsEmpty (MinimalCounterexample lam)) :
    TheoremTwoStmt := fun {_} _ _ T k hk hnbr =>
  rootedTree_bound_of_no_minimalCounterexample T.one_le_maxDensity
    (fun hgt => hno T.maxDensity hgt) T le_rfl hnbr k hk

/-- Contrapositive form of §2.1 reduction: if `TheoremTwoStmt` fails, there exists `λ > 1`
and a `MinimalCounterexample lam`. -/
theorem reduction_to_minimal_connected_piece (hfail : ¬TheoremTwoStmt) :
    ∃ lam : ℝ, 1 < lam ∧ Nonempty (MinimalCounterexample lam) := by
  by_contra hnone
  push Not at hnone
  apply hfail
  refine theoremTwoStmt_of_no_minimalCounterexample fun lam hlam => ?_
  exact hnone lam hlam

/-! ## §2.2 Pruning, Counterexample Sequences, Two-Step Escape, and Collision Bounds -/

/-- A pruned sequence of bipartite counterexamples for a `MinimalCounterexample lam`
(`powers.tex`, Section 2.2), carrying uniform degree/edge constants, the subgraph ratio bound
inherited from ratio-maximizing subgraphs, and `d_j → ∞`, `p_j → 0`, `M_j = n_j p_j^λ → ∞`. -/
structure CounterexampleSeq {lam : ℝ} (mc : MinimalCounterexample lam) where
  n : ℕ → ℕ
  H : ∀ j, PrunedHost (n j)
  no_copy : ∀ j, ¬HasPrescribedCopy (H j).hostG (mc.piece.piecePower mc.k) mc.flip
  c_lo_lb : ℝ
  c_hi_ub : ℝ
  c_edge_lb : ℝ
  c_G_ub : ℝ
  c_lo_lb_pos : 0 < c_lo_lb
  c_hi_ub_pos : 0 < c_hi_ub
  c_edge_lb_pos : 0 < c_edge_lb
  c_G_ub_pos : 0 < c_G_ub
  c_lo_ge : ∀ j, c_lo_lb ≤ (H j).c_lo
  c_hi_le : ∀ j, (H j).c_hi ≤ c_hi_ub
  c_edge_ge : ∀ j, c_edge_lb ≤ (H j).c_edge
  c_G_le : ∀ j, (H j).c_G ≤ c_G_ub
  C_sub : ℝ
  C_sub_pos : 0 < C_sub
  ratio_sub : ∀ j (T : Finset (Fin (n j))),
    (edgeCount ((H j).hostG.graph.induce (T : Set (Fin (n j)))) : ℝ) ≤
      C_sub * (n j : ℝ) * (H j).d * ((T.card : ℝ) / (n j : ℝ)) ^ (2 - 1 / lam)
  d_tendsto : Tendsto (fun j => (H j).d) atTop atTop
  p_tendsto : Tendsto (fun j => (H j).p) atTop (nhds 0)
  M_tendsto : Tendsto (fun j => (H j).M lam) atTop atTop

namespace CounterexampleSeq

/-- Passing to a strictly increasing subsequence preserves `CounterexampleSeq`. -/
def subseq {lam : ℝ} {mc : MinimalCounterexample lam} (seq : CounterexampleSeq mc)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : CounterexampleSeq mc where
  n := fun j => seq.n (φ j)
  H := fun j => seq.H (φ j)
  no_copy := fun j => seq.no_copy (φ j)
  c_lo_lb := seq.c_lo_lb
  c_hi_ub := seq.c_hi_ub
  c_edge_lb := seq.c_edge_lb
  c_G_ub := seq.c_G_ub
  c_lo_lb_pos := seq.c_lo_lb_pos
  c_hi_ub_pos := seq.c_hi_ub_pos
  c_edge_lb_pos := seq.c_edge_lb_pos
  c_G_ub_pos := seq.c_G_ub_pos
  c_lo_ge := fun j => seq.c_lo_ge (φ j)
  c_hi_le := fun j => seq.c_hi_le (φ j)
  c_edge_ge := fun j => seq.c_edge_ge (φ j)
  c_G_le := fun j => seq.c_G_le (φ j)
  C_sub := seq.C_sub
  C_sub_pos := seq.C_sub_pos
  ratio_sub := fun j T => seq.ratio_sub (φ j) T
  d_tendsto := seq.d_tendsto.comp hφ.tendsto_atTop
  p_tendsto := seq.p_tendsto.comp hφ.tendsto_atTop
  M_tendsto := seq.M_tendsto.comp hφ.tendsto_atTop

/-- `n j → ∞` along any `CounterexampleSeq`. -/
lemma n_tendsto {lam : ℝ} {mc : MinimalCounterexample lam} (seq : CounterexampleSeq mc) :
    Tendsto (fun j => (seq.n j : ℝ)) atTop atTop := by
  classical
  have hle : ∀ j, seq.c_edge_lb * (seq.H j).d ≤ (seq.n j : ℝ) := by
    intro j
    have he1 : seq.c_edge_lb * (seq.n j : ℝ) * (seq.H j).d ≤ ((seq.H j).edgeCountH : ℝ) := by
      unfold PrunedHost.edgeCountH
      have h1 := (seq.H j).edgeCountH_ge
      have h2 := seq.c_edge_ge j
      have hn : (0 : ℝ) ≤ (seq.n j : ℝ) := Nat.cast_nonneg _
      have hd : 0 ≤ (seq.H j).d := le_of_lt (seq.H j).d_pos
      exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hn) hd) h1
    have he2 : ((seq.H j).edgeCountH : ℝ) ≤ (seq.n j : ℝ) * (seq.n j : ℝ) := by
      have hcard : (seq.H j).edgeCountH ≤ (seq.n j) * (seq.n j) := by
        rw [← (seq.H j).sum_degH_side_eq_edgeCountH false]
        calc
          ∑ v ∈ (seq.H j).sideFinset false, (seq.H j).degH v
              ≤ ∑ _v ∈ (seq.H j).sideFinset false, seq.n j := by
                refine Finset.sum_le_sum fun v _ => ?_
                unfold PrunedHost.degH
                rw [← SimpleGraph.card_neighborFinset_eq_degree]
                have := Finset.card_le_univ ((seq.H j).subH.neighborFinset v)
                simpa [Fintype.card_fin] using this
          _ = ((seq.H j).sideFinset false).card * seq.n j := by
                rw [Finset.sum_const, smul_eq_mul]
          _ ≤ seq.n j * seq.n j := by
                have := Finset.card_le_univ ((seq.H j).sideFinset false)
                rw [Fintype.card_fin] at this
                exact Nat.mul_le_mul_right _ this
      exact_mod_cast hcard
    have hn_pos : (0 : ℝ) < (seq.n j : ℝ) := Nat.cast_pos.mpr (seq.H j).n_pos
    have hmul : (seq.c_edge_lb * (seq.H j).d) * (seq.n j : ℝ) ≤ (seq.n j : ℝ) * (seq.n j : ℝ) := by
      linarith
    exact le_of_mul_le_mul_right hmul hn_pos
  refine Filter.tendsto_atTop_mono hle ?_
  exact Filter.Tendsto.const_mul_atTop seq.c_edge_lb_pos seq.d_tendsto

/-- Quantitative two-step escape bound on a single `PrunedHost` satisfying the subgraph
ratio bound (`powers.tex`, eq. (2)). -/
theorem twoStepToNbrs_le_of_ratioSub {n : ℕ} {lam C_sub : ℝ} (hlam : 1 < lam) (hC : 0 < C_sub)
    (H : PrunedHost n)
    (hratio : ∀ T : Finset (Fin n),
      (edgeCount (H.hostG.graph.induce (T : Set (Fin n))) : ℝ) ≤
        C_sub * (n : ℝ) * H.d * ((T.card : ℝ) / (n : ℝ)) ^ (2 - 1 / lam))
    {x z : Fin n} (hx : 0 < H.degH x) :
    H.twoStepToNbrs x z ≤
      (2 * C_sub * (H.c_hi + H.c_G) ^ (2 - 1 / lam) / H.c_lo ^ 2) * H.p ^ (1 - 1 / lam) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr H.n_pos
  have hd_pos : 0 < H.d := H.d_pos
  have hcl_pos : 0 < H.c_lo := H.c_lo_pos
  have hp_pos : 0 < H.p := H.p_pos
  have hexp_pos : 0 < 2 - 1 / lam := by
    have : 1 / lam < 1 := (div_lt_one (by linarith)).mpr hlam
    linarith
  let T : Finset (Fin n) := H.subH.neighborFinset x ∪ H.hostG.graph.neighborFinset z
  let pairs : Finset (Fin n × Fin n) :=
    (T ×ˢ T).filter (fun q => H.hostG.graph.Adj q.1 q.2)
  -- Step 1: Bound `H.twoStepToNbrs x z` by `pairs.card / (c_lo * d)^2`.
  have hstep1 : H.twoStepToNbrs x z ≤ (pairs.card : ℝ) / (H.c_lo * H.d) ^ 2 := by
    unfold PrunedHost.twoStepToNbrs PrunedHost.twoStepProb
    have hrew : (∑ w : Fin n, if H.hostG.graph.Adj z w then
          ∑ y : Fin n, H.transP x y * H.transP y w else 0) =
        ∑ q : Fin n × Fin n, if H.hostG.graph.Adj z q.2 then
          H.transP x q.1 * H.transP q.1 q.2 else 0 := by
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hw : H.hostG.graph.Adj z w <;> simp [hw]
    rw [hrew]
    have hpt : ∀ q : Fin n × Fin n,
        (if H.hostG.graph.Adj z q.2 then H.transP x q.1 * H.transP q.1 q.2 else 0) ≤
          if q ∈ pairs then 1 / (H.c_lo * H.d) ^ 2 else 0 := by
      intro q
      by_cases hzw : H.hostG.graph.Adj z q.2
      · simp only [hzw, ↓reduceIte]
        by_cases hxy : H.subH.Adj x q.1
        · by_cases hyw : H.subH.Adj q.1 q.2
          · have hqmem : q ∈ pairs := by
              simp only [pairs, T, Finset.mem_filter, Finset.mem_product, Finset.mem_union,
                SimpleGraph.mem_neighborFinset]
              exact ⟨⟨Or.inl hxy, Or.inr hzw⟩, H.subH_le hyw⟩
            simp only [hqmem, ↓reduceIte]
            have hy_pos : 0 < H.degH q.1 := H.degH_pos_of_adj hyw
            have hx_lo : H.c_lo * H.d ≤ (H.degH x : ℝ) := (H.degH_bounds x hx).1
            have hy_lo : H.c_lo * H.d ≤ (H.degH q.1 : ℝ) := (H.degH_bounds q.1 hy_pos).1
            have h1 : H.transP x q.1 ≤ 1 / (H.c_lo * H.d) := by
              unfold PrunedHost.transP
              simp only [hxy, ↓reduceIte]
              exact one_div_le_one_div_of_le (mul_pos hcl_pos hd_pos) hx_lo
            have h2 : H.transP q.1 q.2 ≤ 1 / (H.c_lo * H.d) := by
              unfold PrunedHost.transP
              simp only [hyw, ↓reduceIte]
              exact one_div_le_one_div_of_le (mul_pos hcl_pos hd_pos) hy_lo
            calc
              H.transP x q.1 * H.transP q.1 q.2
                  ≤ (1 / (H.c_lo * H.d)) * (1 / (H.c_lo * H.d)) :=
                    mul_le_mul h1 h2 (H.transP_nonneg _ _) (by positivity)
              _ = 1 / (H.c_lo * H.d) ^ 2 := by ring
          · have h0 : H.transP q.1 q.2 = 0 := by simp [PrunedHost.transP, hyw]
            rw [h0, mul_zero]
            split_ifs <;> positivity
        · have h0 : H.transP x q.1 = 0 := by simp [PrunedHost.transP, hxy]
          rw [h0, zero_mul]
          split_ifs <;> positivity
      · simp only [hzw, ↓reduceIte]
        split_ifs <;> positivity
    calc
      ∑ q : Fin n × Fin n, (if H.hostG.graph.Adj z q.2 then H.transP x q.1 * H.transP q.1 q.2 else 0)
          ≤ ∑ q : Fin n × Fin n, (if q ∈ pairs then 1 / (H.c_lo * H.d) ^ 2 else 0) :=
            Finset.sum_le_sum fun q _ => hpt q
      _ = (pairs.card : ℝ) * (1 / (H.c_lo * H.d) ^ 2) := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
              Finset.sum_const, nsmul_eq_mul]
      _ = (pairs.card : ℝ) / (H.c_lo * H.d) ^ 2 := by ring
  -- Step 2: `pairs.card ≤ 2 * edgeCount (H.hostG.graph.induce T)`.
  have hpairs_le : pairs.card ≤ 2 * edgeCount (H.hostG.graph.induce (T : Set (Fin n))) := by
    rw [edgeCount_induce_eq_card_filter]
    let E_T := H.hostG.graph.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ T)
    have hpart : pairs.card = ∑ e ∈ E_T, (pairs.filter (fun q => s(q.1, q.2) = e)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext q
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · intro hq
          have hq' := Finset.mem_filter.mp hq
          have hqp := Finset.mem_product.mp hq'.1
          refine ⟨s(q.1, q.2), ?_, hq, rfl⟩
          simp only [E_T, Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
          refine ⟨hq'.2, fun v hv => ?_⟩
          rcases Sym2.mem_iff.mp hv with rfl | rfl
          · exact hqp.1
          · exact hqp.2
        · rintro ⟨_, _, hq, _⟩; exact hq
      · intro e₁ _ e₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro q h1 h2
        simp only [Finset.mem_filter] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
    rw [hpart]
    have hfiber : ∀ e ∈ E_T, (pairs.filter (fun q => s(q.1, q.2) = e)).card ≤ 2 := by
      intro e _
      induction e using Sym2.ind with
      | _ a b =>
        have hsub : pairs.filter (fun q => s(q.1, q.2) = s(a, b)) ⊆ ({(a, b), (b, a)} : Finset _) := by
          intro q hq
          have heq := (Finset.mem_filter.mp hq).2
          rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Finset.mem_insert.mpr (Or.inl (Prod.ext h1 h2))
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Prod.ext h1 h2)))
        exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
    calc
      ∑ e ∈ E_T, (pairs.filter (fun q => s(q.1, q.2) = e)).card
          ≤ ∑ _e ∈ E_T, 2 := Finset.sum_le_sum hfiber
      _ = E_T.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ = 2 * E_T.card := mul_comm _ _
      _ = 2 * _ := by congr 2; ext e; simp [E_T]
  -- Step 3: `|T| ≤ (c_hi + c_G) * d` and plug into `hratio`.
  have hTcard : (T.card : ℝ) ≤ (H.c_hi + H.c_G) * H.d := by
    have h1 : T.card ≤ H.degH x + H.degG z := by
      unfold PrunedHost.degH PrunedHost.degG
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_union_le _ _
    have h1r : (T.card : ℝ) ≤ (H.degH x : ℝ) + (H.degG z : ℝ) := by exact_mod_cast h1
    have hx_hi : (H.degH x : ℝ) ≤ H.c_hi * H.d := (H.degH_bounds x hx).2
    have hz_hi : (H.degG z : ℝ) ≤ H.c_G * H.d := H.degG_le z
    linarith
  have hdiv_le : (T.card : ℝ) / (n : ℝ) ≤ (H.c_hi + H.c_G) * H.p := by
    unfold PrunedHost.p
    rw [show (H.c_hi + H.c_G) * (H.d / (n : ℝ)) = ((H.c_hi + H.c_G) * H.d) / (n : ℝ) by ring]
    exact div_le_div_of_nonneg_right hTcard (le_of_lt hn_pos)
  have hrpow_le : ((T.card : ℝ) / (n : ℝ)) ^ (2 - 1 / lam) ≤
      (H.c_hi + H.c_G) ^ (2 - 1 / lam) * H.p ^ (2 - 1 / lam) := by
    rw [← Real.mul_rpow (by linarith [H.c_hi_pos, H.c_G_pos]) (le_of_lt hp_pos)]
    exact Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg _) (le_of_lt hn_pos))
      hdiv_le (le_of_lt hexp_pos)
  have hedge_bound : (pairs.card : ℝ) ≤
      2 * C_sub * (n : ℝ) * H.d * ((H.c_hi + H.c_G) ^ (2 - 1 / lam) * H.p ^ (2 - 1 / lam)) := by
    have hp_real : (pairs.card : ℝ) ≤ 2 * (edgeCount (H.hostG.graph.induce (T : Set (Fin n))) : ℝ) := by
      exact_mod_cast hpairs_le
    have hr := hratio T
    have h1 : (pairs.card : ℝ) ≤
        2 * (C_sub * (n : ℝ) * H.d * ((T.card : ℝ) / (n : ℝ)) ^ (2 - 1 / lam)) := by linarith
    have hcoeff : 0 ≤ 2 * (C_sub * (n : ℝ) * H.d) := by positivity
    calc
      (pairs.card : ℝ)
          ≤ 2 * (C_sub * (n : ℝ) * H.d) * ((T.card : ℝ) / (n : ℝ)) ^ (2 - 1 / lam) := by linarith
      _ ≤ 2 * (C_sub * (n : ℝ) * H.d) *
            ((H.c_hi + H.c_G) ^ (2 - 1 / lam) * H.p ^ (2 - 1 / lam)) :=
          mul_le_mul_of_nonneg_left hrpow_le hcoeff
      _ = 2 * C_sub * (n : ℝ) * H.d * ((H.c_hi + H.c_G) ^ (2 - 1 / lam) * H.p ^ (2 - 1 / lam)) := by
          ring
  have hp_split : H.p ^ (2 - 1 / lam) = H.p * H.p ^ (1 - 1 / lam) := by
    calc
      H.p ^ (2 - 1 / lam) = H.p ^ (1 + (1 - 1 / lam)) := by congr 1; ring
      _ = H.p ^ (1 : ℝ) * H.p ^ (1 - 1 / lam) := Real.rpow_add hp_pos _ _
      _ = H.p * H.p ^ (1 - 1 / lam) := by rw [Real.rpow_one]
  have hfinal :
      (2 * C_sub * (n : ℝ) * H.d * ((H.c_hi + H.c_G) ^ (2 - 1 / lam) * H.p ^ (2 - 1 / lam))) /
        (H.c_lo * H.d) ^ 2 =
      (2 * C_sub * (H.c_hi + H.c_G) ^ (2 - 1 / lam) / H.c_lo ^ 2) * H.p ^ (1 - 1 / lam) := by
    rw [hp_split]
    unfold PrunedHost.p
    field_simp [ne_of_gt hn_pos, ne_of_gt hd_pos, ne_of_gt hcl_pos]
  calc
    H.twoStepToNbrs x z ≤ (pairs.card : ℝ) / (H.c_lo * H.d) ^ 2 := hstep1
    _ ≤ (2 * C_sub * (n : ℝ) * H.d * ((H.c_hi + H.c_G) ^ (2 - 1 / lam) * H.p ^ (2 - 1 / lam))) /
          (H.c_lo * H.d) ^ 2 := div_le_div_of_nonneg_right hedge_bound (by positivity)
    _ = (2 * C_sub * (H.c_hi + H.c_G) ^ (2 - 1 / lam) / H.c_lo ^ 2) * H.p ^ (1 - 1 / lam) := hfinal

/-- Asymptotic two-step escape (`powers.tex`, eq. (2)) holds on every `CounterexampleSeq`. -/
theorem twoStepEscapeSeq {lam : ℝ} {mc : MinimalCounterexample lam} (seq : CounterexampleSeq mc) :
    PrunedHost.TwoStepEscapeSeq seq.H := by
  have hlam : 1 < lam := mc.lam_gt_one
  have hexp1 : 0 < 1 - 1 / lam := by
    have : 1 / lam < 1 := (div_lt_one (by linarith)).mpr hlam
    linarith
  have hexp2 : 0 < 2 - 1 / lam := by linarith
  let C_esc : ℝ := 2 * seq.C_sub * (seq.c_hi_ub + seq.c_G_ub) ^ (2 - 1 / lam) / seq.c_lo_lb ^ 2
  have hC_pos : 0 < C_esc := by
    have h1 : 0 < seq.c_hi_ub + seq.c_G_ub := by linarith [seq.c_hi_ub_pos, seq.c_G_ub_pos]
    have h2 : 0 < seq.c_lo_lb ^ 2 := sq_pos_of_pos seq.c_lo_lb_pos
    have h3 : 0 < seq.C_sub := seq.C_sub_pos
    positivity
  have hbound : ∀ j (x z : Fin (seq.n j)), 0 < (seq.H j).degH x →
      (seq.H j).twoStepToNbrs x z ≤ C_esc * (seq.H j).p ^ (1 - 1 / lam) := by
    intro j x z hx
    have h1 := twoStepToNbrs_le_of_ratioSub hlam seq.C_sub_pos (seq.H j) (seq.ratio_sub j) (z := z) hx
    have hnum : ((seq.H j).c_hi + (seq.H j).c_G) ^ (2 - 1 / lam) ≤
        (seq.c_hi_ub + seq.c_G_ub) ^ (2 - 1 / lam) :=
      Real.rpow_le_rpow (by linarith [(seq.H j).c_hi_pos, (seq.H j).c_G_pos])
        (by linarith [seq.c_hi_le j, seq.c_G_le j]) (le_of_lt hexp2)
    have hden : seq.c_lo_lb ^ 2 ≤ (seq.H j).c_lo ^ 2 :=
      pow_le_pow_left₀ (le_of_lt seq.c_lo_lb_pos) (seq.c_lo_ge j) 2
    have hcoef : 2 * seq.C_sub * ((seq.H j).c_hi + (seq.H j).c_G) ^ (2 - 1 / lam) /
          (seq.H j).c_lo ^ 2 ≤ C_esc := by
      dsimp only [C_esc]
      have h2C : 0 ≤ 2 * seq.C_sub := by linarith [seq.C_sub_pos]
      have hsum_nn : 0 ≤ seq.c_hi_ub + seq.c_G_ub := by linarith [seq.c_hi_ub_pos, seq.c_G_ub_pos]
      calc
        2 * seq.C_sub * ((seq.H j).c_hi + (seq.H j).c_G) ^ (2 - 1 / lam) / (seq.H j).c_lo ^ 2
            ≤ 2 * seq.C_sub * (seq.c_hi_ub + seq.c_G_ub) ^ (2 - 1 / lam) / (seq.H j).c_lo ^ 2 :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum h2C) (sq_nonneg _)
        _ ≤ 2 * seq.C_sub * (seq.c_hi_ub + seq.c_G_ub) ^ (2 - 1 / lam) / seq.c_lo_lb ^ 2 :=
              div_le_div_of_nonneg_left (mul_nonneg h2C (Real.rpow_nonneg hsum_nn _))
                (sq_pos_of_pos seq.c_lo_lb_pos) hden
    exact le_trans h1 (mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg (le_of_lt (seq.H j).p_pos) _))
  intro eps heps
  let δ : ℝ := (eps / C_esc) ^ (1 / (1 - 1 / lam))
  have hδ_pos : 0 < δ := by positivity
  have hp_t := Metric.tendsto_atTop.mp seq.p_tendsto δ hδ_pos
  obtain ⟨j₀, hj₀⟩ := hp_t
  refine ⟨j₀, fun j hj x z hx => ?_⟩
  have hdist := hj₀ j hj
  rw [Real.dist_eq, sub_zero, abs_of_pos (seq.H j).p_pos] at hdist
  have hpow_le : (seq.H j).p ^ (1 - 1 / lam) ≤ eps / C_esc := by
    calc
      (seq.H j).p ^ (1 - 1 / lam) ≤ δ ^ (1 - 1 / lam) :=
        Real.rpow_le_rpow (le_of_lt (seq.H j).p_pos) (le_of_lt hdist) (le_of_lt hexp1)
      _ = eps / C_esc := by
        dsimp only [δ]
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt hexp1), Real.rpow_one]
  have hmul : C_esc * (seq.H j).p ^ (1 - 1 / lam) ≤ eps := by
    calc
      C_esc * (seq.H j).p ^ (1 - 1 / lam) ≤ C_esc * (eps / C_esc) :=
        mul_le_mul_of_nonneg_left hpow_le (le_of_lt hC_pos)
      _ = eps := mul_div_cancel₀ eps (ne_of_gt hC_pos)
  exact le_trans (hbound j x z hx) hmul

end CounterexampleSeq

private lemma degree_congr_fintype {V : Type*} (G : SimpleGraph V) (v : V)
    (i₁ i₂ : Fintype (G.neighborSet v)) :
    @SimpleGraph.degree V G v i₁ = @SimpleGraph.degree V G v i₂ := by
  congr 1; exact Subsingleton.elim i₁ i₂

/-- Single-host positive-edge-fraction pruning (`powers.tex`, §2.2 & §3.3): given `H₀ ≤ H.subH`
retaining at least `α * e(H)` edges (`0 < α ≤ 1`), peeling vertices of degree `< (α c_edge / 4) d`
yields a new `PrunedHost n` on the SAME vertex set `Fin n`, with the SAME `hostG` and `d`
(hence the SAME `p`, `M`, and `ratio_sub`), and `subH' ≤ H₀`. -/
noncomputable def PrunedHost.pruneEdgeFraction {n : ℕ} (H : PrunedHost n)
    (H₀ : SimpleGraph (Fin n)) (hH₀_le : H₀ ≤ H.subH) {α : ℝ} (hα : 0 < α)
    (hfrac : α * (H.edgeCountH : ℝ) ≤ (edgeCount H₀ : ℝ)) :
    PrunedHost n := by
  classical
  let t : ℝ := (α * H.c_edge / 4) * H.d
  let hex := exists_peeled_min_degree_subset H₀ t
  let S : Finset (Fin n) := hex.choose
  have hS_edges : (edgeCount H₀ : ℝ) - t * ((Fintype.card (Fin n) - S.card : ℕ) : ℝ) ≤
      (edgeCount (H₀.induce (S : Set (Fin n))) : ℝ) := hex.choose_spec.1
  have hS_deg : ∀ v (hv : v ∈ S), t ≤ ((H₀.induce (S : Set (Fin n))).degree ⟨v, hv⟩ : ℝ) :=
    hex.choose_spec.2
  let subH' : SimpleGraph (Fin n) := {
    Adj := fun u v => u ∈ S ∧ v ∈ S ∧ H₀.Adj u v
    symm := ⟨fun _ _ ⟨h1, h2, h3⟩ => ⟨h2, h1, H₀.symm.symm _ _ h3⟩⟩
    loopless := ⟨fun u ⟨_, _, h3⟩ => H₀.loopless.irrefl u h3⟩
  }
  have hsub'_le_H₀ : subH' ≤ H₀ := fun _ _ h => h.2.2
  have hedge_eq : edgeCount subH' = edgeCount (H₀.induce (S : Set (Fin n))) := by
    rw [edgeCount_eq_card_edgeFinset, edgeCount_induce_eq_card_filter]
    congr 1
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_filter]
      change (u ∈ S ∧ v ∈ S ∧ H₀.Adj u v) ↔ (H₀.Adj u v ∧ ∀ w ∈ s(u, v), w ∈ S)
      constructor
      · rintro ⟨hu, hv, hadj⟩
        refine ⟨hadj, fun w hw => ?_⟩
        rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
      · rintro ⟨hadj, hall⟩
        exact ⟨hall u (Sym2.mem_mk_left _ _), hall v (Sym2.mem_mk_right _ _), hadj⟩
  have hedge_ge : (3 / 4 * α * H.c_edge) * (n : ℝ) * H.d ≤ (edgeCount subH' : ℝ) := by
    rw [hedge_eq]
    have hcard_le : ((Fintype.card (Fin n) - S.card : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (show Fintype.card (Fin n) - S.card ≤ n by simp)
    have ht_nonneg : 0 ≤ t := by
      dsimp only [t]; have := H.c_edge_pos; have := H.d_pos; positivity
    have h1 : α * (H.c_edge * (n : ℝ) * H.d) ≤ (edgeCount H₀ : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left H.edgeCountH_ge (le_of_lt hα)) hfrac
    have h2 : t * ((Fintype.card (Fin n) - S.card : ℕ) : ℝ) ≤ t * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hcard_le ht_nonneg
    dsimp only [t] at hS_edges h2
    linarith
  have hdeg_bounds : ∀ v : Fin n, 0 < (by classical exact subH'.degree v) →
      (α * H.c_edge / 4) * H.d ≤ (by classical exact (subH'.degree v : ℝ)) ∧
        (by classical exact (subH'.degree v : ℝ)) ≤ H.c_hi * H.d := by
    intro v hv_pos
    have hv_pos' : 0 < subH'.degree v := by convert hv_pos
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos] at hv_pos'
    obtain ⟨w, hw⟩ := hv_pos'
    rw [SimpleGraph.mem_neighborFinset] at hw
    have hvS : v ∈ S := hw.1
    have hdeg_eq : subH'.degree v = (H₀.induce (S : Set (Fin n))).degree ⟨v, hvS⟩ := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun (u : Fin n) (hu : u ∈ subH'.neighborFinset v) =>
          (⟨u, (SimpleGraph.mem_neighborFinset _ _ _ |>.mp hu).2.1⟩ : S)) ?_ ?_ ?_
      · intro u hu
        rw [SimpleGraph.mem_neighborFinset] at hu ⊢
        exact hu.2.2
      · intro u₁ _ u₂ _ h; exact congrArg Subtype.val h
      · intro u hu
        rw [SimpleGraph.mem_neighborFinset] at hu
        exact ⟨u.1, (SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨hvS, u.2, hu⟩, Subtype.ext rfl⟩
    have hdeg_cast : (by classical exact (subH'.degree v : ℝ)) = (subH'.degree v : ℝ) := by
      congr 1
    rw [hdeg_cast]
    refine ⟨?_, ?_⟩
    · rw [hdeg_eq]; convert hS_deg v hvS
    · have hle_H : subH'.degree v ≤ H.subH.degree v :=
        SimpleGraph.degree_le_of_le (le_trans hsub'_le_H₀ hH₀_le)
      have hvH : 0 < (by classical exact H.subH.degree v) := by
        have h1 : 0 < H.subH.degree v := lt_of_lt_of_le
          (by rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨w, by
            rw [SimpleGraph.mem_neighborFinset]; exact hw⟩) hle_H
        convert h1
      have hhi := (H.degH_bounds v hvH).2
      have hhi' : (H.subH.degree v : ℝ) ≤ H.c_hi * H.d := by convert hhi
      exact le_trans (by exact_mod_cast hle_H) hhi'
  exact {
    hostG := H.hostG
    subH := subH'
    subH_le := le_trans (le_trans hsub'_le_H₀ hH₀_le) H.subH_le
    d := H.d
    c_lo := α * H.c_edge / 4
    c_hi := H.c_hi
    c_edge := 3 / 4 * α * H.c_edge
    c_G := H.c_G
    n_pos := H.n_pos
    d_pos := H.d_pos
    c_lo_pos := by have := H.c_edge_pos; positivity
    c_hi_pos := H.c_hi_pos
    c_edge_pos := by have := H.c_edge_pos; positivity
    c_G_pos := H.c_G_pos
    edgeCountH_ge := hedge_ge
    degH_bounds := fun v hv => by
      have h1 := hdeg_bounds v (by rwa [degree_congr_fintype subH' v _ _] at hv)
      refine ⟨?_, ?_⟩
      · convert h1.1 using 2; exact degree_congr_fintype subH' v _ _
      · convert h1.2 using 2; exact degree_congr_fintype subH' v _ _
    degG_le := H.degG_le
  }

lemma PrunedHost.pruneEdgeFraction_subH_le {n : ℕ} (H : PrunedHost n)
    (H₀ : SimpleGraph (Fin n)) (hH₀_le : H₀ ≤ H.subH) {α : ℝ} (hα : 0 < α)
    (hfrac : α * (H.edgeCountH : ℝ) ≤ (edgeCount H₀ : ℝ)) :
    (H.pruneEdgeFraction H₀ hH₀_le hα hfrac).subH ≤ H₀ :=
  fun _ _ h => h.2.2

/-- Sequence-level positive-edge-fraction pruning (`prune_edge_fraction`, `powers.tex`, §2.2 & §3.3):
keeping any fixed positive fraction `α > 0` of edges of `seq.H j` produces a new `CounterexampleSeq`
with the EXACT same `n`, `hostG`, `d`, `p`, `M`, `ratio_sub`, and `subH' ≤ H₀`. -/
noncomputable def prune_edge_fraction {lam : ℝ} {mc : MinimalCounterexample lam}
    (seq : CounterexampleSeq mc) (H₀ : ∀ j, SimpleGraph (Fin (seq.n j)))
    (hH₀_le : ∀ j, H₀ j ≤ (seq.H j).subH) {α : ℝ} (hα : 0 < α)
    (hfrac : ∀ j, α * ((seq.H j).edgeCountH : ℝ) ≤ (edgeCount (H₀ j) : ℝ)) :
    CounterexampleSeq mc where
  n := seq.n
  H := fun j => (seq.H j).pruneEdgeFraction (H₀ j) (hH₀_le j) hα (hfrac j)
  no_copy := seq.no_copy
  c_lo_lb := α * seq.c_edge_lb / 4
  c_hi_ub := seq.c_hi_ub
  c_edge_lb := 3 / 4 * α * seq.c_edge_lb
  c_G_ub := seq.c_G_ub
  c_lo_lb_pos := by have := seq.c_edge_lb_pos; positivity
  c_hi_ub_pos := seq.c_hi_ub_pos
  c_edge_lb_pos := by have := seq.c_edge_lb_pos; positivity
  c_G_ub_pos := seq.c_G_ub_pos
  c_lo_ge := fun j => by
    change α * seq.c_edge_lb / 4 ≤ α * (seq.H j).c_edge / 4
    have := seq.c_edge_ge j
    nlinarith
  c_hi_le := seq.c_hi_le
  c_edge_ge := fun j => by
    change 3 / 4 * α * seq.c_edge_lb ≤ 3 / 4 * α * (seq.H j).c_edge
    have := seq.c_edge_ge j
    nlinarith
  c_G_le := seq.c_G_le
  C_sub := seq.C_sub
  C_sub_pos := seq.C_sub_pos
  ratio_sub := seq.ratio_sub
  d_tendsto := seq.d_tendsto
  p_tendsto := seq.p_tendsto
  M_tendsto := seq.M_tendsto

/-- Symmetry double-count on `U.powersetCard m`: for every `w ∈ U`,
`|U| * #{S ∈ U.powersetCard m | w ∈ S} = m * |U.powersetCard m|`. -/
private lemma card_powersetCard_mem_mul {α : Type*} [DecidableEq α]
    (U : Finset α) (m : ℕ) {w : α} (hw : w ∈ U) :
    U.card * ((U.powersetCard m).filter (fun S => w ∈ S)).card =
      m * (U.powersetCard m).card := by
  classical
  have hconst : ∀ u ∈ U,
      ((U.powersetCard m).filter (fun S => u ∈ S)).card =
        ((U.powersetCard m).filter (fun S => w ∈ S)).card := by
    intro u hu
    let σ := Equiv.swap u w
    refine Finset.card_bij (fun S _ => S.map σ.toEmbedding) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
      refine ⟨⟨?_, by rw [Finset.card_map]; exact hS.1.2⟩, ?_⟩
      · intro x hx
        rcases Finset.mem_map.mp hx with ⟨y, hyS, rfl⟩
        have hyU : y ∈ U := hS.1.1 hyS
        by_cases hyu : y = u
        · subst hyu; simpa [σ] using hw
        · by_cases hyw : y = w
          · subst hyw; simpa [σ] using hu
          · simpa [σ, Equiv.swap_apply_of_ne_of_ne hyu hyw] using hyU
      · exact Finset.mem_map.mpr ⟨u, hS.2, by simp [σ]⟩
    · intro S₁ _ S₂ _ h
      ext x
      have hx := Finset.ext_iff.mp h (σ x)
      simpa [Finset.mem_map] using hx
    · intro S hS
      refine ⟨S.map σ.toEmbedding, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
        refine ⟨⟨?_, by rw [Finset.card_map]; exact hS.1.2⟩, ?_⟩
        · intro x hx
          rcases Finset.mem_map.mp hx with ⟨y, hyS, rfl⟩
          have hyU : y ∈ U := hS.1.1 hyS
          by_cases hyu : y = u
          · subst hyu; simpa [σ] using hw
          · by_cases hyw : y = w
            · subst hyw; simpa [σ] using hu
            · simpa [σ, Equiv.swap_apply_of_ne_of_ne hyu hyw] using hyU
        · exact Finset.mem_map.mpr ⟨w, hS.2, by simp [σ]⟩
      · ext x
        simp only [Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
          simpa [σ] using hz
        · intro hx
          exact ⟨σ x, ⟨x, hx, rfl⟩, by simp [σ]⟩
  calc
    U.card * ((U.powersetCard m).filter (fun S => w ∈ S)).card
        = ∑ _u ∈ U, ((U.powersetCard m).filter (fun S => w ∈ S)).card := by
            rw [Finset.sum_const, smul_eq_mul]
    _ = ∑ u ∈ U, ((U.powersetCard m).filter (fun S => u ∈ S)).card :=
            Finset.sum_congr rfl fun u hu => (hconst u hu).symm
    _ = ∑ S ∈ U.powersetCard m, (U.filter (fun u => u ∈ S)).card := by
            simp_rw [Finset.card_filter]
            exact Finset.sum_comm
    _ = ∑ S ∈ U.powersetCard m, m := by
            refine Finset.sum_congr rfl fun S hS => ?_
            have h1 := Finset.mem_powersetCard.mp hS
            have hfilt : U.filter (fun u => u ∈ S) = S := by
              ext x; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hx => h1.1 hx
            rw [hfilt, h1.2]
    _ = (U.powersetCard m).card * m := by rw [Finset.sum_const, smul_eq_mul]
    _ = m * (U.powersetCard m).card := mul_comm _ _

private lemma prune_one_counterexample {lam : ℝ} (mc : MinimalCounterexample lam)
    (η : ℝ) (hη_pos : 0 < η) (hη_lt : η < 1 / 4)
    (hη_main : (2 / η) * (2 * η) ^ (2 - 1 / lam) ≤ 1 / 4) (j : ℕ) :
    ∃ (n : ℕ) (H : PrunedHost n),
      H.subH = H.hostG.graph ∧
      ¬HasPrescribedCopy H.hostG (mc.piece.piecePower mc.k) mc.flip ∧
      H.c_lo = 1 / 4 ∧ H.c_hi = 2 / η ∧ H.c_edge = 1 / 2 ∧ H.c_G = 2 / η ∧
      (∀ T : Finset (Fin n),
        (edgeCount (H.hostG.graph.induce (T : Set (Fin n))) : ℝ) ≤
          1 * (n : ℝ) * H.d * ((T.card : ℝ) / (n : ℝ)) ^ (2 - 1 / lam)) ∧
      (j : ℝ) + 1 ≤ H.d ∧
      (η / 2) * ((j : ℝ) + 1) ^ lam ≤ H.M lam ∧
      (∀ v : Fin n, (1 / 4) * H.d ≤ (H.degG v : ℝ)) := by
  classical
  have hlam : 1 < lam := mc.lam_gt_one
  have hlam_pos : 0 < lam := by linarith
  have hexp1 : 0 < 1 - 1 / lam := by
    have : 1 / lam < 1 := (div_lt_one hlam_pos).mpr hlam
    linarith
  -- Pick a counterexample exceeding `C_j * N₀^(2 - 1/lam)`.
  let C_j : ℝ := (j : ℝ) + 1 + (2 / η) ^ (1 / lam)
  have hCj_pos : 0 < C_j := by positivity
  have hfail_j : ∃ (N₀ : ℕ) (G₀ : BipartiteHost N₀),
      ¬HasPrescribedCopy G₀ (mc.piece.piecePower mc.k) mc.flip ∧
      C_j * (N₀ : ℝ) ^ (2 - 1 / lam) < (edgeCount G₀.graph : ℝ) := by
    by_contra hall
    push Not at hall
    apply mc.fails
    refine ⟨C_j, hCj_pos, fun N₀ => ?_⟩
    have hnat : exBipartite N₀ (mc.piece.piecePower mc.k) mc.flip ≤
        Nat.floor (C_j * (N₀ : ℝ) ^ (2 - 1 / lam)) := by
      refine exBipartite_le_of_forall fun G₀ hG₀ => ?_
      exact (Nat.le_floor_iff (by positivity)).mpr (hall N₀ G₀ hG₀)
    exact le_trans (by exact_mod_cast hnat) (Nat.floor_le (by positivity))
  obtain ⟨N₀, G₀, hG₀_free, hG₀_edges⟩ := hfail_j
  -- Pass to a nonempty induced subgraph `G_max` maximizing `e(S) / |S|^(2 - 1/lam)`.
  have hN₀_pos : 0 < N₀ := by
    by_contra h0
    have h0' : N₀ = 0 := by omega
    subst h0'
    rw [edgeCount_eq_zero_of_card_le_one G₀.graph (by simp), Nat.cast_zero] at hG₀_edges
    have : 0 ≤ C_j * ((0 : ℕ) : ℝ) ^ (2 - 1 / lam) := by positivity
    linarith
  let nonempSub : Finset (Finset (Fin N₀)) := Finset.univ.filter Finset.Nonempty
  have hne_sub : nonempSub.Nonempty :=
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨0, hN₀_pos⟩, Finset.mem_univ _⟩⟩⟩
  let ratio : Finset (Fin N₀) → ℝ := fun S =>
    (edgeCount (G₀.graph.induce (S : Set (Fin N₀))) : ℝ) / (S.card : ℝ) ^ (2 - 1 / lam)
  obtain ⟨S_max, hSmax_mem, hSmax_ge⟩ := Finset.exists_max_image nonempSub ratio hne_sub
  have hSmax_ne : S_max.Nonempty := (Finset.mem_filter.mp hSmax_mem).2
  let N : ℕ := S_max.card
  let G_max : BipartiteHost N := G₀.induceFin S_max
  let L : ℕ := edgeCount G_max.graph
  have hN_pos : 0 < N := hSmax_ne.card_pos
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hGmax_free : ¬HasPrescribedCopy G_max (mc.piece.piecePower mc.k) mc.flip := fun hc =>
    hG₀_free (BipartiteGraph.hasPrescribedCopy_of_induceFin hc)
  have hL_ratio : C_j < (L : ℝ) / (N : ℝ) ^ (2 - 1 / lam) := by
    have huniv_mem : Finset.univ ∈ nonempSub :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨0, hN₀_pos⟩, Finset.mem_univ _⟩⟩
    have hge := hSmax_ge Finset.univ huniv_mem
    have hr_univ : ratio Finset.univ = (edgeCount G₀.graph : ℝ) / (N₀ : ℝ) ^ (2 - 1 / lam) := by
      dsimp only [ratio]
      have hedge : edgeCount (G₀.graph.induce ((Finset.univ : Finset (Fin N₀)) : Set (Fin N₀))) =
          edgeCount G₀.graph := by
        rw [edgeCount_induce_eq_card_filter, edgeCount_eq_card_edgeFinset]
        congr 1
        ext e
        simp
      rw [hedge, Finset.card_univ, Fintype.card_fin]
    have hr_max : ratio S_max = (L : ℝ) / (N : ℝ) ^ (2 - 1 / lam) := by
      dsimp only [ratio, L, G_max, N]
      rw [BipartiteGraph.edgeCount_induceFin]
    rw [hr_univ, hr_max] at hge
    have h1 : C_j < (edgeCount G₀.graph : ℝ) / (N₀ : ℝ) ^ (2 - 1 / lam) := by
      rw [lt_div_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN₀_pos) _)]
      exact hG₀_edges
    exact lt_of_lt_of_le h1 hge
  have hL_pos : (0 : ℝ) < (L : ℝ) := by
    have h1 : C_j * (N : ℝ) ^ (2 - 1 / lam) < (L : ℝ) :=
      (lt_div_iff₀ (Real.rpow_pos_of_pos hN_real_pos _)).mp hL_ratio
    exact lt_trans (by positivity) h1
  -- Ratio maximality on `G_max`: for every `T ⊆ Fin N`, `e(G_max[T]) ≤ L * (|T| / N)^(2 - 1/lam)`.
  have hmax_sub : ∀ T : Finset (Fin N),
      (edgeCount (G_max.graph.induce (T : Set (Fin N))) : ℝ) ≤
        (L : ℝ) * ((T.card : ℝ) / (N : ℝ)) ^ (2 - 1 / lam) := by
    intro T
    by_cases hTne : T.Nonempty
    · let eS : S_max ≃ Fin N := Fintype.equivFinOfCardEq (Fintype.card_coe S_max)
      let T₀ : Finset (Fin N₀) := T.image (fun i => (eS.symm i).1)
      have hT₀_inj : Function.Injective (fun i : Fin N => (eS.symm i).1) :=
        Subtype.val_injective.comp eS.symm.injective
      have hT₀_card : T₀.card = T.card := Finset.card_image_of_injective T hT₀_inj
      have hT₀_ne : T₀.Nonempty := hTne.image _
      have hT₀_edges : edgeCount (G_max.graph.induce (T : Set (Fin N))) =
          edgeCount (G₀.graph.induce (T₀ : Set (Fin N₀))) := by
        rw [edgeCount_induce_eq_card_filter, edgeCount_induce_eq_card_filter]
        refine Finset.card_bij (fun e _ => Sym2.map (fun i => (eS.symm i).1) e) ?_ ?_ ?_
        · intro e he
          induction e using Sym2.ind with
          | _ a b =>
            simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
              Sym2.map_mk] at he ⊢
            refine ⟨he.1, fun w hw => ?_⟩
            rcases Sym2.mem_iff.mp hw with rfl | rfl
            · exact Finset.mem_image.mpr ⟨a, he.2 a (Sym2.mem_mk_left _ _), rfl⟩
            · exact Finset.mem_image.mpr ⟨b, he.2 b (Sym2.mem_mk_right _ _), rfl⟩
        · intro e₁ _ e₂ _ h; exact Sym2.map.injective hT₀_inj h
        · intro e he
          induction e using Sym2.ind with
          | _ u v =>
            simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset,
              SimpleGraph.mem_edgeSet] at he
            rcases Finset.mem_image.mp (he.2 u (Sym2.mem_mk_left _ _)) with ⟨a, haT, rfl⟩
            rcases Finset.mem_image.mp (he.2 v (Sym2.mem_mk_right _ _)) with ⟨b, hbT, rfl⟩
            refine ⟨s(a, b), ?_, by simp⟩
            simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
            refine ⟨he.1, fun w hw => ?_⟩
            rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
      have hge := hSmax_ge T₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT₀_ne⟩)
      dsimp only [ratio] at hge
      have hL_eq : edgeCount (G₀.graph.induce (S_max : Set (Fin N₀))) = L :=
        (BipartiteGraph.edgeCount_induceFin G₀ S_max).symm
      rw [← hT₀_edges, hT₀_card, hL_eq] at hge
      change (edgeCount (G_max.graph.induce (T : Set (Fin N))) : ℝ) /
          (T.card : ℝ) ^ (2 - 1 / lam) ≤ (L : ℝ) / (N : ℝ) ^ (2 - 1 / lam) at hge
      have hTpos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hTne.card_pos
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hTpos _)] at hge
      rw [Real.div_rpow (le_of_lt hTpos) (le_of_lt hN_real_pos)]
      have hrw : (L : ℝ) / (N : ℝ) ^ (2 - 1 / lam) * (T.card : ℝ) ^ (2 - 1 / lam) =
          (L : ℝ) * ((T.card : ℝ) ^ (2 - 1 / lam) / (N : ℝ) ^ (2 - 1 / lam)) := by ring
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hTne
      subst hTne
      have h0 : edgeCount (G_max.graph.induce ((∅ : Finset (Fin N)) : Set (Fin N))) = 0 :=
        edgeCount_eq_zero_of_card_le_one _ (by simp)
      rw [h0, Nat.cast_zero]
      positivity
  -- Show `2 / η ≤ N` from `L ≤ N^2` and `C_j < L / N^(2 - 1/lam)`.
  have hN_large : 2 / η ≤ (N : ℝ) := by
    have hL_le_N2 : (L : ℝ) ≤ (N : ℝ) ^ (2 : ℝ) := by
      have hnat : L ≤ N * N := by
        dsimp only [L]
        rw [← G_max.sum_deg_side_eq_edgeCount false]
        calc
          ∑ v ∈ G_max.sideFinset false, G_max.graph.degree v
              ≤ ∑ _v ∈ G_max.sideFinset false, N := by
                refine Finset.sum_le_sum fun v _ => ?_
                rw [← SimpleGraph.card_neighborFinset_eq_degree]
                simpa [Fintype.card_fin] using Finset.card_le_univ (G_max.graph.neighborFinset v)
          _ = (G_max.sideFinset false).card * N := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ N * N := Nat.mul_le_mul_right N (by simpa [Fintype.card_fin] using Finset.card_le_univ (G_max.sideFinset false))
      have hcast : (L : ℝ) ≤ (N : ℝ) * (N : ℝ) := by exact_mod_cast hnat
      simpa [sq] using hcast
    have hNpow : C_j ≤ (N : ℝ) ^ (1 / lam) := by
      have h1 : C_j * (N : ℝ) ^ (2 - 1 / lam) ≤ (N : ℝ) ^ (2 : ℝ) :=
        le_trans (le_of_lt ((lt_div_iff₀ (Real.rpow_pos_of_pos hN_real_pos _)).mp hL_ratio)) hL_le_N2
      have h2 : (N : ℝ) ^ (2 : ℝ) = (N : ℝ) ^ (1 / lam) * (N : ℝ) ^ (2 - 1 / lam) := by
        rw [← Real.rpow_add hN_real_pos]; congr 1; ring
      rw [h2] at h1
      exact le_of_mul_le_mul_right h1 (Real.rpow_pos_of_pos hN_real_pos _)
    have h3 : (2 / η) ^ (1 / lam) ≤ (N : ℝ) ^ (1 / lam) := by
      dsimp only [C_j] at hNpow; linarith
    have h4 := Real.rpow_le_rpow (by positivity) h3 (le_of_lt hlam_pos)
    rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (le_of_lt hN_real_pos),
      one_div_mul_cancel (ne_of_gt hlam_pos), Real.rpow_one, Real.rpow_one] at h4
    exact h4
  -- Step 2: Delete high-degree vertices `A = {v | deg v > 2 L / (η N)}`.
  let A : Finset (Fin N) := Finset.univ.filter (fun v =>
    2 * (L : ℝ) / (η * (N : ℝ)) < (G_max.graph.degree v : ℝ))
  have hA_card : (A.card : ℝ) ≤ η * (N : ℝ) := by
    have hsum_deg : ∑ v ∈ A, (G_max.graph.degree v : ℝ) ≤ 2 * (L : ℝ) := by
      have hnat : ∑ v ∈ A, G_max.graph.degree v ≤ 2 * L := by
        calc
          ∑ v ∈ A, G_max.graph.degree v
              ≤ ∑ v : Fin N, G_max.graph.degree v :=
                Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          _ = 2 * L := by
                dsimp only [L]
                rw [edgeCount_eq_card_edgeFinset]
                exact SimpleGraph.sum_degrees_eq_twice_card_edges G_max.graph
      exact_mod_cast hnat
    have hlow : (A.card : ℝ) * (2 * (L : ℝ) / (η * (N : ℝ))) ≤
        ∑ v ∈ A, (G_max.graph.degree v : ℝ) := by
      calc
        (A.card : ℝ) * (2 * (L : ℝ) / (η * (N : ℝ)))
            = ∑ _v ∈ A, (2 * (L : ℝ) / (η * (N : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ A, (G_max.graph.degree v : ℝ) :=
              Finset.sum_le_sum fun v hv => le_of_lt (Finset.mem_filter.mp hv).2
    have h1 : (A.card : ℝ) * (2 * (L : ℝ) / (η * (N : ℝ))) ≤ 2 * (L : ℝ) := le_trans hlow hsum_deg
    have hpos_coef : 0 < 2 * (L : ℝ) / (η * (N : ℝ)) := by positivity
    have hmul : (A.card : ℝ) * (2 * (L : ℝ) / (η * (N : ℝ))) ≤
        (η * (N : ℝ)) * (2 * (L : ℝ) / (η * (N : ℝ))) := by
      have heq : (η * (N : ℝ)) * (2 * (L : ℝ) / (η * (N : ℝ))) = 2 * (L : ℝ) := by
        field_simp [ne_of_gt hη_pos, ne_of_gt hN_real_pos]
      linarith
    exact le_of_mul_le_mul_right hmul hpos_coef
  let U : Finset (Fin N) := Finset.univ \ A
  let m : ℕ := Nat.floor (η * (N : ℝ))
  have hηN_ge2 : 2 ≤ η * (N : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hN_large (le_of_lt hη_pos)
    have heq : η * (2 / η) = 2 := mul_div_cancel₀ 2 (ne_of_gt hη_pos)
    linarith
  have hm_ge_half : (η / 2) * (N : ℝ) ≤ (m : ℝ) := by
    have hlt : η * (N : ℝ) - 1 < (m : ℝ) := Nat.sub_one_lt_floor (η * (N : ℝ))
    linarith
  have hm_le_ηN : (m : ℝ) ≤ η * (N : ℝ) := Nat.floor_le (by positivity)
  have hU_card_ge_m : m ≤ U.card := by
    have hUcard : U.card + A.card = N := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
      simpa [U] using this
    have hreal : (m : ℝ) + (A.card : ℝ) ≤ (N : ℝ) := by nlinarith
    have hnat : m + A.card ≤ N := by exact_mod_cast hreal
    omega
  have hpow_ne : (U.powersetCard m).Nonempty := by
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hU_card_ge_m
    exact ⟨S, Finset.mem_powersetCard.mpr ⟨hSsub, hScard⟩⟩
  -- Count edges meeting `A` via `U.powersetCard m` averaging.
  let E_A := G_max.graph.edgeFinset.filter (fun e => ∃ v ∈ e, v ∈ A)
  have hEA_le : (E_A.card : ℝ) ≤ (L : ℝ) / 4 := by
    have hper_e : ∀ e ∈ E_A,
        m * (U.powersetCard m).card ≤
          U.card * ((U.powersetCard m).filter (fun S => ∀ w ∈ e, w ∈ A ∪ S)).card := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        rcases (Finset.mem_filter.mp he).2 with ⟨x, hx, hxA⟩
        by_cases huA : u ∈ A
        · by_cases hvA : v ∈ A
          · have hall : (U.powersetCard m).filter (fun S => ∀ w ∈ s(u, v), w ∈ A ∪ S) =
                U.powersetCard m := by
              ext S
              simp only [Finset.mem_filter, and_iff_left_iff_imp]
              intro _ w hw
              rcases Sym2.mem_iff.mp hw with rfl | rfl
              · exact Finset.mem_union_left _ huA
              · exact Finset.mem_union_left _ hvA
            rw [hall]
            exact Nat.mul_le_mul_right _ hU_card_ge_m
          · have hvU : v ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvA⟩
            have heq : (U.powersetCard m).filter (fun S => ∀ w ∈ s(u, v), w ∈ A ∪ S) =
                (U.powersetCard m).filter (fun S => v ∈ S) := by
              ext S
              simp only [Finset.mem_filter, and_congr_right_iff]
              intro _
              constructor
              · intro h
                rcases Finset.mem_union.mp (h v (Sym2.mem_mk_right _ _)) with h1 | h2
                · exact False.elim (hvA h1)
                · exact h2
              · intro hvS w hw
                rcases Sym2.mem_iff.mp hw with rfl | rfl
                · exact Finset.mem_union_left _ huA
                · exact Finset.mem_union_right _ hvS
            rw [heq, card_powersetCard_mem_mul U m hvU]
        · have hvA : v ∈ A := by
            rcases Sym2.mem_iff.mp hx with rfl | rfl
            · exact False.elim (huA hxA)
            · exact hxA
          have huU : u ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huA⟩
          have heq : (U.powersetCard m).filter (fun S => ∀ w ∈ s(u, v), w ∈ A ∪ S) =
              (U.powersetCard m).filter (fun S => u ∈ S) := by
            ext S
            simp only [Finset.mem_filter, and_congr_right_iff]
            intro _
            constructor
            · intro h
              rcases Finset.mem_union.mp (h u (Sym2.mem_mk_left _ _)) with h1 | h2
              · exact False.elim (huA h1)
              · exact h2
            · intro huS w hw
              rcases Sym2.mem_iff.mp hw with rfl | rfl
              · exact Finset.mem_union_right _ huS
              · exact Finset.mem_union_left _ hvA
          rw [heq, card_powersetCard_mem_mul U m huU]
    have hdouble_nat : E_A.card * (m * (U.powersetCard m).card) ≤
        U.card * ∑ S ∈ U.powersetCard m,
          edgeCount (G_max.graph.induce ((A ∪ S : Finset (Fin N)) : Set (Fin N))) := by
      calc
        E_A.card * (m * (U.powersetCard m).card)
            = ∑ _e ∈ E_A, (m * (U.powersetCard m).card) := by
                rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ e ∈ E_A, U.card *
              ((U.powersetCard m).filter (fun S => ∀ w ∈ e, w ∈ A ∪ S)).card :=
                Finset.sum_le_sum hper_e
        _ = U.card * ∑ e ∈ E_A,
              ((U.powersetCard m).filter (fun S => ∀ w ∈ e, w ∈ A ∪ S)).card :=
                (Finset.mul_sum _ _ _).symm
        _ = U.card * ∑ S ∈ U.powersetCard m,
              (E_A.filter (fun e => ∀ w ∈ e, w ∈ A ∪ S)).card := by
                congr 1; simp_rw [Finset.card_filter]; exact Finset.sum_comm
        _ ≤ U.card * ∑ S ∈ U.powersetCard m,
              edgeCount (G_max.graph.induce ((A ∪ S : Finset (Fin N)) : Set (Fin N))) := by
                refine Nat.mul_le_mul_left _ (Finset.sum_le_sum fun S _ => ?_)
                rw [edgeCount_induce_eq_card_filter]
                refine Finset.card_le_card fun e he => ?_
                simp only [E_A, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he ⊢
                exact ⟨he.1.1, he.2⟩
    have hper_S : ∀ S ∈ U.powersetCard m,
        (edgeCount (G_max.graph.induce ((A ∪ S : Finset (Fin N)) : Set (Fin N))) : ℝ) ≤
          (L : ℝ) * (2 * η) ^ (2 - 1 / lam) := by
      intro S hS
      have hScard : S.card = m := (Finset.mem_powersetCard.mp hS).2
      have hAS_le : ((A ∪ S).card : ℝ) ≤ 2 * η * (N : ℝ) := by
        have h1 : (A ∪ S).card ≤ A.card + S.card := Finset.card_union_le A S
        have h1r : ((A ∪ S).card : ℝ) ≤ (A.card : ℝ) + (m : ℝ) := by
          rw [← hScard]; exact_mod_cast h1
        linarith
      have hdiv : ((A ∪ S).card : ℝ) / (N : ℝ) ≤ 2 * η := by
        rw [div_le_iff₀ hN_real_pos]; linarith
      exact le_trans (hmax_sub (A ∪ S)) (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg _) (le_of_lt hN_real_pos))
          hdiv (by linarith)) (le_of_lt hL_pos))
    have hdouble_real : (E_A.card : ℝ) * ((m : ℝ) * ((U.powersetCard m).card : ℝ)) ≤
        (U.card : ℝ) * (((U.powersetCard m).card : ℝ) * ((L : ℝ) * (2 * η) ^ (2 - 1 / lam))) := by
      have hcast : (E_A.card : ℝ) * ((m : ℝ) * ((U.powersetCard m).card : ℝ)) ≤
          (U.card : ℝ) * ∑ S ∈ U.powersetCard m,
            (edgeCount (G_max.graph.induce ((A ∪ S : Finset (Fin N)) : Set (Fin N))) : ℝ) := by
        exact_mod_cast hdouble_nat
      have hsum_le : ∑ S ∈ U.powersetCard m,
            (edgeCount (G_max.graph.induce ((A ∪ S : Finset (Fin N)) : Set (Fin N))) : ℝ) ≤
          ((U.powersetCard m).card : ℝ) * ((L : ℝ) * (2 * η) ^ (2 - 1 / lam)) := by
        calc
          _ ≤ ∑ _S ∈ U.powersetCard m, ((L : ℝ) * (2 * η) ^ (2 - 1 / lam)) :=
                Finset.sum_le_sum hper_S
          _ = ((U.powersetCard m).card : ℝ) * ((L : ℝ) * (2 * η) ^ (2 - 1 / lam)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
      exact le_trans hcast (mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _))
    have hpow_pos : (0 : ℝ) < ((U.powersetCard m).card : ℝ) :=
      Nat.cast_pos.mpr hpow_ne.card_pos
    have hcancel_pow : (E_A.card : ℝ) * (m : ℝ) ≤
        (U.card : ℝ) * ((L : ℝ) * (2 * η) ^ (2 - 1 / lam)) := by
      have hmul : ((E_A.card : ℝ) * (m : ℝ)) * ((U.powersetCard m).card : ℝ) ≤
          ((U.card : ℝ) * ((L : ℝ) * (2 * η) ^ (2 - 1 / lam))) * ((U.powersetCard m).card : ℝ) := by
        linarith
      exact le_of_mul_le_mul_right hmul hpow_pos
    have hU_le_N : (U.card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (show U.card ≤ N by simpa [Fintype.card_fin] using Finset.card_le_univ U)
    have hstep : (E_A.card : ℝ) * ((η / 2) * (N : ℝ)) ≤
        (N : ℝ) * ((L : ℝ) * (2 * η) ^ (2 - 1 / lam)) := by
      calc
        (E_A.card : ℝ) * ((η / 2) * (N : ℝ)) ≤ (E_A.card : ℝ) * (m : ℝ) :=
          mul_le_mul_of_nonneg_left hm_ge_half (Nat.cast_nonneg _)
        _ ≤ (U.card : ℝ) * ((L : ℝ) * (2 * η) ^ (2 - 1 / lam)) := hcancel_pow
        _ ≤ (N : ℝ) * ((L : ℝ) * (2 * η) ^ (2 - 1 / lam)) :=
          mul_le_mul_of_nonneg_right hU_le_N (by positivity)
    have hηN_pos : 0 < (η / 2) * (N : ℝ) := by positivity
    have hfinal : (E_A.card : ℝ) ≤ (2 / η) * (2 * η) ^ (2 - 1 / lam) * (L : ℝ) := by
      have hmul : (E_A.card : ℝ) * ((η / 2) * (N : ℝ)) ≤
          ((2 / η) * (2 * η) ^ (2 - 1 / lam) * (L : ℝ)) * ((η / 2) * (N : ℝ)) := by
        have hrhs : ((2 / η) * (2 * η) ^ (2 - 1 / lam) * (L : ℝ)) * ((η / 2) * (N : ℝ)) =
            (N : ℝ) * ((L : ℝ) * (2 * η) ^ (2 - 1 / lam)) := by
          field_simp [ne_of_gt hη_pos]
        linarith
      exact le_of_mul_le_mul_right hmul hηN_pos
    have : (2 / η) * (2 * η) ^ (2 - 1 / lam) * (L : ℝ) ≤ (1 / 4) * (L : ℝ) :=
      mul_le_mul_of_nonneg_right hη_main (le_of_lt hL_pos)
    linarith
  -- Step 3: Restrict `G_max` to `U` (`G₁`), then peel vertices of degree `< L / (4 N)`.
  let G₁ : SimpleGraph (Fin N) := {
    Adj := fun u v => u ∈ U ∧ v ∈ U ∧ G_max.graph.Adj u v
    symm := ⟨fun _ _ h => ⟨h.2.1, h.1, G_max.graph.symm.symm _ _ h.2.2⟩⟩
    loopless := ⟨fun u h => G_max.graph.loopless.irrefl u h.2.2⟩
  }
  have hG₁_edges : 3 / 4 * (L : ℝ) ≤ (edgeCount G₁ : ℝ) := by
    have hsplit : L = edgeCount G₁ + E_A.card := by
      dsimp only [L]
      rw [edgeCount_eq_card_edgeFinset, edgeCount_eq_card_edgeFinset, ← Finset.card_union_of_disjoint]
      · congr 1
        ext e
        induction e using Sym2.ind with
        | _ u v =>
          simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
            E_A, Finset.mem_filter]
          change G_max.graph.Adj u v ↔
            ((u ∈ U ∧ v ∈ U ∧ G_max.graph.Adj u v) ∨ (G_max.graph.Adj u v ∧ ∃ x ∈ s(u, v), x ∈ A))
          constructor
          · intro h
            by_cases hu : u ∈ A
            · exact Or.inr ⟨h, u, Sym2.mem_mk_left _ _, hu⟩
            · by_cases hv : v ∈ A
              · exact Or.inr ⟨h, v, Sym2.mem_mk_right _ _, hv⟩
              · exact Or.inl ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩,
                  Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩, h⟩
          · rintro (⟨_, _, h⟩ | ⟨h, _⟩) <;> exact h
      · rw [Finset.disjoint_left]
        intro e h1 h2
        induction e using Sym2.ind with
        | _ u v =>
          simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, E_A,
            Finset.mem_filter] at h1 h2
          rcases h2.2 with ⟨x, hx, hxA⟩
          rcases Sym2.mem_iff.mp hx with rfl | rfl
          · exact (Finset.mem_sdiff.mp h1.1).2 hxA
          · exact (Finset.mem_sdiff.mp h1.2.1).2 hxA
    have hcast : (L : ℝ) = (edgeCount G₁ : ℝ) + (E_A.card : ℝ) := by exact_mod_cast hsplit
    linarith
  obtain ⟨S₀, hS₀_edges, hS₀_deg⟩ := exists_peeled_min_degree_subset G₁ ((L : ℝ) / (4 * (N : ℝ)))
  have hS₀_edges_half : (L : ℝ) / 2 ≤ (edgeCount (G₁.induce (S₀ : Set (Fin N))) : ℝ) := by
    have hcard_le : ((Fintype.card (Fin N) - S₀.card : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (show Fintype.card (Fin N) - S₀.card ≤ N by simp)
    have hterm : (L : ℝ) / (4 * (N : ℝ)) * ((Fintype.card (Fin N) - S₀.card : ℕ) : ℝ) ≤
        (L : ℝ) / 4 := by
      calc
        (L : ℝ) / (4 * (N : ℝ)) * ((Fintype.card (Fin N) - S₀.card : ℕ) : ℝ)
            ≤ (L : ℝ) / (4 * (N : ℝ)) * (N : ℝ) :=
              mul_le_mul_of_nonneg_left hcard_le (by positivity)
        _ = (L : ℝ) / 4 := by field_simp [ne_of_gt hN_real_pos]
    linarith
  -- Every vertex of `S₀` must lie in `U` (otherwise its degree in `G₁[S₀]` is `0 < L / (4 N)`!).
  have hS₀_sub_U : S₀ ⊆ U := by
    intro v hvS₀
    by_contra hvnotU
    have hdeg0 : (G₁.induce (S₀ : Set (Fin N))).degree ⟨v, hvS₀⟩ = 0 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      exact hvnotU hw.1
    have hge : (L : ℝ) / (4 * (N : ℝ)) ≤ ((G₁.induce (S₀ : Set (Fin N))).degree ⟨v, hvS₀⟩ : ℝ) := by
      convert hS₀_deg v hvS₀ using 2
      exact degree_congr_fintype _ _ _ _
    rw [hdeg0, Nat.cast_zero] at hge
    have hpos : 0 < (L : ℝ) / (4 * (N : ℝ)) := by positivity
    linarith
  have hS₀_ne : S₀.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    have h0 : edgeCount (G₁.induce ((∅ : Finset (Fin N)) : Set (Fin N))) = 0 :=
      edgeCount_eq_zero_of_card_le_one _ (by simp)
    rw [h0, Nat.cast_zero] at hS₀_edges_half
    linarith
  let n := S₀.card
  let H_host : BipartiteHost n := G_max.induceFin S₀
  have hn_pos : 0 < n := hS₀_ne.card_pos
  have hn_le_N : n ≤ N := by simpa [n, Fintype.card_fin] using Finset.card_le_univ S₀
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn_real_le_N : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn_le_N
  have hG₁_eq_Gmax : G₁.induce (S₀ : Set (Fin N)) = G_max.graph.induce (S₀ : Set (Fin N)) := by
    ext u v
    change (u.1 ∈ U ∧ v.1 ∈ U ∧ G_max.graph.Adj u.1 v.1) ↔ G_max.graph.Adj u.1 v.1
    simp [hS₀_sub_U u.2, hS₀_sub_U v.2]
  have hH_edges_eq : edgeCount H_host.graph = edgeCount (G₁.induce (S₀ : Set (Fin N))) := by
    rw [BipartiteGraph.edgeCount_induceFin, hG₁_eq_Gmax]
  -- Degree bounds in `H_host` with `d := L / N`.
  let d : ℝ := (L : ℝ) / (N : ℝ)
  have hd_pos : 0 < d := div_pos hL_pos hN_real_pos
  let eS₀ : S₀ ≃ Fin n := Fintype.equivFinOfCardEq (Fintype.card_coe S₀)
  have hdeg_eq : ∀ v : Fin n,
      H_host.graph.degree v = (G₁.induce (S₀ : Set (Fin N))).degree (eS₀.symm v) := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun u _ => eS₀.symm u) ?_ ?_ ?_
    · intro u hu
      rw [SimpleGraph.mem_neighborFinset] at hu ⊢
      rw [hG₁_eq_Gmax]
      exact hu
    · intro u₁ _ u₂ _ h; exact eS₀.symm.injective h
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      refine ⟨eS₀ w, ?_, eS₀.symm_apply_apply w⟩
      rw [SimpleGraph.mem_neighborFinset]
      rw [hG₁_eq_Gmax] at hw
      simpa [H_host, BipartiteGraph.induceFin, eS₀] using hw
  have hdeg_bounds : ∀ v : Fin n,
      (1 / 4) * d ≤ (H_host.graph.degree v : ℝ) ∧ (H_host.graph.degree v : ℝ) ≤ (2 / η) * d := by
    intro v
    refine ⟨?_, ?_⟩
    · rw [hdeg_eq v]
      have h1 : (L : ℝ) / (4 * (N : ℝ)) ≤
          ((G₁.induce (S₀ : Set (Fin N))).degree (eS₀.symm v) : ℝ) := by
        convert hS₀_deg (eS₀.symm v).1 (eS₀.symm v).2 using 2
        exact degree_congr_fintype _ _ _ _
      have heq : (1 / 4 : ℝ) * d = (L : ℝ) / (4 * (N : ℝ)) := by dsimp only [d]; ring
      rw [heq]; exact h1
    · have hle_Gmax : H_host.graph.degree v ≤ G_max.graph.degree (eS₀.symm v).1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_le_card_of_injOn (fun u => (eS₀.symm u).1) ?_
          (Subtype.val_injective.comp eS₀.symm.injective).injOn
        intro u hu
        simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hu ⊢
        exact hu
      have hnotA : (eS₀.symm v).1 ∉ A := (Finset.mem_sdiff.mp (hS₀_sub_U (eS₀.symm v).2)).2
      have hle_deg : (G_max.graph.degree (eS₀.symm v).1 : ℝ) ≤ 2 * (L : ℝ) / (η * (N : ℝ)) := by
        by_contra hgt
        push Not at hgt
        exact hnotA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
      have heq : (2 / η) * d = 2 * (L : ℝ) / (η * (N : ℝ)) := by dsimp only [d]; ring
      rw [heq]
      exact le_trans (by exact_mod_cast hle_Gmax) hle_deg
  -- Lower bound `n ≥ (η / 2) * N`.
  have hn_ge_half : (η / 2) * (N : ℝ) ≤ (n : ℝ) := by
    have h1 : (L : ℝ) / 2 ≤ (edgeCount H_host.graph : ℝ) := by rw [hH_edges_eq]; exact hS₀_edges_half
    have h2' : 2 * (edgeCount H_host.graph : ℝ) ≤ (n : ℝ) * ((2 / η) * d) := by
      have hsum : 2 * (edgeCount H_host.graph : ℝ) = ∑ v : Fin n, (H_host.graph.degree v : ℝ) := by
        have hnat : ∑ v : Fin n, H_host.graph.degree v = 2 * edgeCount H_host.graph := by
          rw [edgeCount_eq_card_edgeFinset]
          exact SimpleGraph.sum_degrees_eq_twice_card_edges H_host.graph
        exact_mod_cast hnat.symm
      rw [hsum]
      calc
        ∑ v : Fin n, (H_host.graph.degree v : ℝ)
            ≤ ∑ _v : Fin n, ((2 / η) * d) := Finset.sum_le_sum fun v _ => (hdeg_bounds v).2
        _ = (n : ℝ) * ((2 / η) * d) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmul' : ((η / 2) * (N : ℝ)) * (2 * (L : ℝ) / (η * (N : ℝ))) ≤
        (n : ℝ) * (2 * (L : ℝ) / (η * (N : ℝ))) := by
      have heq : ((η / 2) * (N : ℝ)) * (2 * (L : ℝ) / (η * (N : ℝ))) = (L : ℝ) := by
        field_simp [ne_of_gt hη_pos, ne_of_gt hN_real_pos]
      have heq2 : (2 / η) * d = 2 * (L : ℝ) / (η * (N : ℝ)) := by dsimp only [d]; ring
      rw [heq, ← heq2]
      linarith
    exact le_of_mul_le_mul_right hmul' (by positivity)
  let H_pruned : PrunedHost n := {
    hostG := H_host
    subH := H_host.graph
    subH_le := le_rfl
    d := d
    c_lo := 1 / 4
    c_hi := 2 / η
    c_edge := 1 / 2
    c_G := 2 / η
    n_pos := hn_pos
    d_pos := hd_pos
    c_lo_pos := by norm_num
    c_hi_pos := by positivity
    c_edge_pos := by norm_num
    c_G_pos := by positivity
    edgeCountH_ge := by
      rw [hH_edges_eq]
      have h1 : (1 / 2 : ℝ) * (n : ℝ) * d ≤ (L : ℝ) / 2 := by
        dsimp only [d]
        have : (n : ℝ) * ((L : ℝ) / (N : ℝ)) ≤ (N : ℝ) * ((L : ℝ) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hn_real_le_N (le_of_lt hd_pos)
        rw [mul_div_cancel₀ _ (ne_of_gt hN_real_pos)] at this
        linarith
      linarith
    degH_bounds := fun v _ => by
      refine ⟨?_, ?_⟩
      · convert (hdeg_bounds v).1 using 2
      · convert (hdeg_bounds v).2 using 2
    degG_le := fun v => by
      convert (hdeg_bounds v).2 using 2
  }
  -- Verify subgraph ratio bound for `H_pruned` with constant `1`!
  have hratio_H : ∀ T : Finset (Fin n),
      (edgeCount (H_pruned.hostG.graph.induce (T : Set (Fin n))) : ℝ) ≤
        1 * (n : ℝ) * H_pruned.d * ((T.card : ℝ) / (n : ℝ)) ^ (2 - 1 / lam) := by
    intro T
    by_cases hT0 : T.card = 0
    · have hemp : T = ∅ := Finset.card_eq_zero.mp hT0
      subst hemp
      have h0 : edgeCount (H_pruned.hostG.graph.induce ((∅ : Finset (Fin n)) : Set (Fin n))) = 0 :=
        edgeCount_eq_zero_of_card_le_one _ (by simp)
      rw [h0, Nat.cast_zero]; positivity
    have hTpos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT0)
    let T' : Finset (Fin N) := T.image (fun i => (eS₀.symm i).1)
    have hT'_inj : Function.Injective (fun i : Fin n => (eS₀.symm i).1) :=
      Subtype.val_injective.comp eS₀.symm.injective
    have hT'_card : T'.card = T.card := Finset.card_image_of_injective T hT'_inj
    have hT'_edges : edgeCount (H_pruned.hostG.graph.induce (T : Set (Fin n))) =
        edgeCount (G_max.graph.induce (T' : Set (Fin N))) := by
      rw [edgeCount_induce_eq_card_filter, edgeCount_induce_eq_card_filter]
      refine Finset.card_bij (fun e _ => Sym2.map (fun i => (eS₀.symm i).1) e) ?_ ?_ ?_
      · intro e he
        induction e using Sym2.ind with
        | _ a b =>
          simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
            Sym2.map_mk] at he ⊢
          refine ⟨he.1, fun w hw => ?_⟩
          rcases Sym2.mem_iff.mp hw with rfl | rfl
          · exact Finset.mem_image.mpr ⟨a, he.2 a (Sym2.mem_mk_left _ _), rfl⟩
          · exact Finset.mem_image.mpr ⟨b, he.2 b (Sym2.mem_mk_right _ _), rfl⟩
      · intro e₁ _ e₂ _ h; exact Sym2.map.injective hT'_inj h
      · intro e he
        induction e using Sym2.ind with
        | _ u v =>
          simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset,
            SimpleGraph.mem_edgeSet] at he
          rcases Finset.mem_image.mp (he.2 u (Sym2.mem_mk_left _ _)) with ⟨a, haT, rfl⟩
          rcases Finset.mem_image.mp (he.2 v (Sym2.mem_mk_right _ _)) with ⟨b, hbT, rfl⟩
          refine ⟨s(a, b), ?_, by simp⟩
          simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
          refine ⟨he.1, fun w hw => ?_⟩
          rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
    have h1 := hmax_sub T'
    rw [← hT'_edges, hT'_card] at h1
    -- Compare `L * (|T| / N)^(2 - 1/lam)` to `n * d * (|T| / n)^(2 - 1/lam)`.
    have hcomp : (L : ℝ) * ((T.card : ℝ) / (N : ℝ)) ^ (2 - 1 / lam) ≤
        1 * (n : ℝ) * H_pruned.d * ((T.card : ℝ) / (n : ℝ)) ^ (2 - 1 / lam) := by
      change (L : ℝ) * ((T.card : ℝ) / (N : ℝ)) ^ (2 - 1 / lam) ≤
        1 * (n : ℝ) * ((L : ℝ) / (N : ℝ)) * ((T.card : ℝ) / (n : ℝ)) ^ (2 - 1 / lam)
      rw [Real.div_rpow (le_of_lt hTpos) (le_of_lt hN_real_pos),
        Real.div_rpow (le_of_lt hTpos) (le_of_lt hn_real_pos)]
      have hN_pow : (n : ℝ) ^ (1 - 1 / lam) ≤ (N : ℝ) ^ (1 - 1 / lam) :=
        Real.rpow_le_rpow (le_of_lt hn_real_pos) hn_real_le_N (le_of_lt hexp1)
      have hsplitN : (N : ℝ) ^ (2 - 1 / lam) = (N : ℝ) * (N : ℝ) ^ (1 - 1 / lam) := by
        calc
          (N : ℝ) ^ (2 - 1 / lam) = (N : ℝ) ^ (1 + (1 - 1 / lam)) := by congr 1; ring
          _ = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (1 - 1 / lam) := Real.rpow_add hN_real_pos 1 (1 - 1 / lam)
          _ = (N : ℝ) * (N : ℝ) ^ (1 - 1 / lam) := by rw [Real.rpow_one]
      have hsplitn : (n : ℝ) ^ (2 - 1 / lam) = (n : ℝ) * (n : ℝ) ^ (1 - 1 / lam) := by
        calc
          (n : ℝ) ^ (2 - 1 / lam) = (n : ℝ) ^ (1 + (1 - 1 / lam)) := by congr 1; ring
          _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 - 1 / lam) := Real.rpow_add hn_real_pos 1 (1 - 1 / lam)
          _ = (n : ℝ) * (n : ℝ) ^ (1 - 1 / lam) := by rw [Real.rpow_one]
      rw [hsplitN, hsplitn]
      have hrew1 : (L : ℝ) * ((T.card : ℝ) ^ (2 - 1 / lam) / ((N : ℝ) * (N : ℝ) ^ (1 - 1 / lam))) =
          ((L : ℝ) * (T.card : ℝ) ^ (2 - 1 / lam) / (N : ℝ)) / (N : ℝ) ^ (1 - 1 / lam) := by
        ring
      have hrew2 : 1 * (n : ℝ) * ((L : ℝ) / (N : ℝ)) *
            ((T.card : ℝ) ^ (2 - 1 / lam) / ((n : ℝ) * (n : ℝ) ^ (1 - 1 / lam))) =
          ((L : ℝ) * (T.card : ℝ) ^ (2 - 1 / lam) / (N : ℝ)) / (n : ℝ) ^ (1 - 1 / lam) := by
        field_simp [ne_of_gt hn_real_pos, ne_of_gt hN_real_pos]
      rw [hrew1, hrew2]
      exact div_le_div_of_nonneg_left (by positivity)
        (Real.rpow_pos_of_pos hn_real_pos _) hN_pow
    exact le_trans h1 hcomp
  -- Lower bounds on `d` and `M = n * p^lam`.
  have hd_ge : (j : ℝ) + 1 ≤ H_pruned.d := by
    change (j : ℝ) + 1 ≤ (L : ℝ) / (N : ℝ)
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
    have hN_rpow_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 - 1 / lam) :=
      Real.one_le_rpow hN_ge1 (le_of_lt hexp1)
    have h1 : C_j * (N : ℝ) ^ (2 - 1 / lam) ≤ (L : ℝ) :=
      le_of_lt ((lt_div_iff₀ (Real.rpow_pos_of_pos hN_real_pos _)).mp hL_ratio)
    have hsplit : (N : ℝ) ^ (2 - 1 / lam) = (N : ℝ) * (N : ℝ) ^ (1 - 1 / lam) := by
      calc
        (N : ℝ) ^ (2 - 1 / lam) = (N : ℝ) ^ (1 + (1 - 1 / lam)) := by congr 1; ring
        _ = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (1 - 1 / lam) := Real.rpow_add hN_real_pos 1 (1 - 1 / lam)
        _ = (N : ℝ) * (N : ℝ) ^ (1 - 1 / lam) := by rw [Real.rpow_one]
    rw [hsplit] at h1
    have h2 : C_j * (N : ℝ) ≤ (L : ℝ) := by
      calc
        C_j * (N : ℝ) = (C_j * (N : ℝ)) * 1 := (mul_one _).symm
        _ ≤ (C_j * (N : ℝ)) * (N : ℝ) ^ (1 - 1 / lam) :=
              mul_le_mul_of_nonneg_left hN_rpow_ge1 (mul_nonneg (le_of_lt hCj_pos) (le_of_lt hN_real_pos))
        _ = C_j * ((N : ℝ) * (N : ℝ) ^ (1 - 1 / lam)) := by ring
        _ ≤ (L : ℝ) := h1
    rw [le_div_iff₀ hN_real_pos]
    have hCj_ge : (j : ℝ) + 1 ≤ C_j := by
      dsimp only [C_j]; linarith [Real.rpow_nonneg (show (0 : ℝ) ≤ 2 / η by positivity) (1 / lam)]
    exact le_trans (mul_le_mul_of_nonneg_right hCj_ge (le_of_lt hN_real_pos)) h2
  have hM_ge : (η / 2) * ((j : ℝ) + 1) ^ lam ≤ H_pruned.M lam := by
    unfold PrunedHost.M PrunedHost.p
    change (η / 2) * ((j : ℝ) + 1) ^ lam ≤ (n : ℝ) * (((L : ℝ) / (N : ℝ)) / (n : ℝ)) ^ lam
    have hp_ge : (L : ℝ) / (N : ℝ) ^ 2 ≤ ((L : ℝ) / (N : ℝ)) / (n : ℝ) := by
      rw [div_div, sq]
      exact div_le_div_of_nonneg_left (le_of_lt hL_pos) (mul_pos hN_real_pos hn_real_pos)
        (mul_le_mul_of_nonneg_left hn_real_le_N (le_of_lt hN_real_pos))
    have hpow_ge : ((L : ℝ) / (N : ℝ) ^ 2) ^ lam ≤ (((L : ℝ) / (N : ℝ)) / (n : ℝ)) ^ lam :=
      Real.rpow_le_rpow (by positivity) hp_ge (le_of_lt hlam_pos)
    have hratio_ge : (j : ℝ) + 1 ≤ (L : ℝ) / (N : ℝ) ^ (2 - 1 / lam) := by
      have hCj_ge : (j : ℝ) + 1 ≤ C_j := by
        dsimp only [C_j]
        linarith [Real.rpow_nonneg (show (0 : ℝ) ≤ 2 / η by positivity) (1 / lam)]
      linarith
    have hratio_pow : ((j : ℝ) + 1) ^ lam ≤ ((L : ℝ) / (N : ℝ) ^ (2 - 1 / lam)) ^ lam :=
      Real.rpow_le_rpow (by positivity) hratio_ge (le_of_lt hlam_pos)
    have hident : (N : ℝ) * ((L : ℝ) / (N : ℝ) ^ 2) ^ lam =
        ((L : ℝ) / (N : ℝ) ^ (2 - 1 / lam)) ^ lam := by
      rw [Real.div_rpow (le_of_lt hL_pos) (by positivity),
        Real.div_rpow (le_of_lt hL_pos) (Real.rpow_nonneg (le_of_lt hN_real_pos) _),
        ← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_mul (le_of_lt hN_real_pos),
        ← Real.rpow_mul (le_of_lt hN_real_pos)]
      have hexp_eq : (2 - 1 / lam) * lam = 2 * lam - 1 := by
        field_simp [ne_of_gt hlam_pos]
      rw [hexp_eq, show ((2 : ℕ) : ℝ) * lam = 2 * lam by norm_num]
      have hNsplit : (N : ℝ) ^ (2 * lam) = (N : ℝ) * (N : ℝ) ^ (2 * lam - 1) := by
        calc
          (N : ℝ) ^ (2 * lam) = (N : ℝ) ^ (1 + (2 * lam - 1)) := by congr 1; ring
          _ = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (2 * lam - 1) := Real.rpow_add hN_real_pos 1 (2 * lam - 1)
          _ = (N : ℝ) * (N : ℝ) ^ (2 * lam - 1) := by rw [Real.rpow_one]
      rw [hNsplit]
      field_simp [ne_of_gt hN_real_pos, ne_of_gt (Real.rpow_pos_of_pos hN_real_pos (2 * lam - 1))]
    calc
      (η / 2) * ((j : ℝ) + 1) ^ lam
          ≤ (η / 2) * ((L : ℝ) / (N : ℝ) ^ (2 - 1 / lam)) ^ lam :=
            mul_le_mul_of_nonneg_left hratio_pow (by positivity)
      _ = ((η / 2) * (N : ℝ)) * ((L : ℝ) / (N : ℝ) ^ 2) ^ lam := by rw [← hident]; ring
      _ ≤ (n : ℝ) * (((L : ℝ) / (N : ℝ)) / (n : ℝ)) ^ lam :=
            mul_le_mul hn_ge_half hpow_ge (by positivity) (le_of_lt hn_real_pos)
  exact ⟨n, H_pruned, rfl, fun hc => hGmax_free (BipartiteGraph.hasPrescribedCopy_of_induceFin hc),
    rfl, rfl, rfl, rfl, hratio_H, hd_ge, hM_ge, fun v => by unfold PrunedHost.degG; convert (hdeg_bounds v).1 using 2⟩

/-- §2.2 Pruning theorem (`prune_counterexample_seq`, `powers.tex`, lines 234–251):
from any `MinimalCounterexample lam`, construct a pruned `CounterexampleSeq mc` with `H = G`
(i.e. `(seq.H j).subH = (seq.H j).hostG.graph`), global `G`-degree lower bound
`seq.c_lo_lb * (seq.H j).d ≤ (seq.H j).degG v` for all `v`, uniform constants, ratio-maximizing
subgraph bound, `d_j → ∞`, `p_j → 0`, and `M_j = n_j p_j^λ → ∞`. -/
theorem prune_counterexample_seq {lam : ℝ} (mc : MinimalCounterexample lam) :
    ∃ seq : CounterexampleSeq mc,
      (∀ j, (seq.H j).subH = (seq.H j).hostG.graph) ∧
      (∀ j (v : Fin (seq.n j)), seq.c_lo_lb * (seq.H j).d ≤ ((seq.H j).degG v : ℝ)) := by
  classical
  have hlam : 1 < lam := mc.lam_gt_one
  have hlam_pos : 0 < lam := by linarith
  have hexp1 : 0 < 1 - 1 / lam := by
    have : 1 / lam < 1 := (div_lt_one hlam_pos).mpr hlam
    linarith
  -- Fix explicit small `η = (1/64)^(1 / (1 - 1/lam)) ∈ (0, 1/4)`.
  let η : ℝ := (1 / 64 : ℝ) ^ (1 / (1 - 1 / lam))
  have hη_pos : 0 < η := by positivity
  have hη_rpow : η ^ (1 - 1 / lam) = 1 / 64 := by
    dsimp only [η]
    rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel (ne_of_gt hexp1), Real.rpow_one]
  have hη_lt : η < 1 / 4 := by
    have hexp_gt1 : 1 < 1 / (1 - 1 / lam) := by
      rw [one_lt_div hexp1]
      have : 0 < 1 / lam := div_pos zero_lt_one hlam_pos
      linarith
    have hle : η ≤ (1 / 64 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (le_of_lt hexp_gt1)
    rw [Real.rpow_one] at hle
    linarith
  have hη_main : (2 / η) * (2 * η) ^ (2 - 1 / lam) ≤ 1 / 4 := by
    have h2pow : (2 : ℝ) ^ (2 - 1 / lam) ≤ 4 := by
      calc
        (2 : ℝ) ^ (2 - 1 / lam) ≤ (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (by have : (0 : ℝ) < 1 / lam := div_pos zero_lt_one hlam_pos; linarith)
        _ = 4 := by norm_num
    have hsplit : (2 * η) ^ (2 - 1 / lam) = (2 : ℝ) ^ (2 - 1 / lam) * (η * η ^ (1 - 1 / lam)) := by
      rw [Real.mul_rpow (by norm_num) (le_of_lt hη_pos)]
      congr 1
      calc
        η ^ (2 - 1 / lam) = η ^ (1 + (1 - 1 / lam)) := by congr 1; ring
        _ = η ^ (1 : ℝ) * η ^ (1 - 1 / lam) := Real.rpow_add hη_pos 1 (1 - 1 / lam)
        _ = η * η ^ (1 - 1 / lam) := by rw [Real.rpow_one]
    rw [hsplit, hη_rpow]
    have hcancel : (2 / η) * ((2 : ℝ) ^ (2 - 1 / lam) * (η * (1 / 64))) =
        (2 : ℝ) ^ (2 - 1 / lam) / 32 := by
      field_simp [ne_of_gt hη_pos]
      ring
    rw [hcancel]
    linarith
  choose n_seq H_seq hH_eq hno_copy hclo hchi hcedge hcG hratio hd_ge hM_ge hdegG_lo using
    prune_one_counterexample mc η hη_pos hη_lt hη_main
  -- Verify `p_j → 0` using `kST_of_no_prescribed_copy`!
  have hp_tendsto : Tendsto (fun j => (H_seq j).p) atTop (nhds 0) := by
    let V_pow := ConnectedPiece.PiecePowerVertex mc.piece mc.k
    let s : ℕ := Fintype.card V_pow
    have hs_pos : 1 ≤ s := by
      have hne : Nonempty V_pow := ⟨Sum.inr (⟨0, mc.k_pos⟩, ⟨0, by have := mc.m_ge_two; omega⟩)⟩
      exact Fintype.card_pos_iff.mpr hne
    have hs_real_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
    have hinv_pos : 0 < 1 / (s : ℝ) := div_pos zero_lt_one hs_real_pos
    have hp_le : ∀ j, (H_seq j).p ≤ (4 * (s : ℝ)) * ((n_seq j : ℝ) ^ (-(1 / (s : ℝ)))) := by
      intro j
      have hn_pos : (0 : ℝ) < (n_seq j : ℝ) := Nat.cast_pos.mpr (H_seq j).n_pos
      have hkST := kST_of_no_prescribed_copy (mc.piece.piecePower mc.k) mc.flip hs_pos
        (H_seq j).hostG (hno_copy j)
      have hge := (H_seq j).edgeCountH_ge
      rw [hcedge j, hH_eq j] at hge
      have hge' : (1 / 2 : ℝ) * (n_seq j : ℝ) * (H_seq j).d ≤
          (2 * (s : ℝ)) * (n_seq j : ℝ) ^ (2 - 1 / (s : ℝ)) := le_trans hge hkST
      have hrew : (n_seq j : ℝ) ^ (2 - 1 / (s : ℝ)) =
          (n_seq j : ℝ) ^ 2 * (n_seq j : ℝ) ^ (-(1 / (s : ℝ))) := by
        rw [← Real.rpow_natCast (n_seq j : ℝ) 2, ← Real.rpow_add hn_pos, Nat.cast_ofNat, sub_eq_add_neg]
      rw [hrew] at hge'
      unfold PrunedHost.p
      rw [div_le_iff₀ hn_pos]
      have hmul : (H_seq j).d * (n_seq j : ℝ) ≤
          (4 * (s : ℝ) * (n_seq j : ℝ) ^ (-(1 / (s : ℝ))) * (n_seq j : ℝ)) * (n_seq j : ℝ) := by
        linarith
      exact le_of_mul_le_mul_right hmul hn_pos
    have hd_tend : Tendsto (fun j => (H_seq j).d) atTop atTop :=
      Filter.tendsto_atTop_mono hd_ge
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hn_tend : Tendsto (fun j => (n_seq j : ℝ)) atTop atTop := by
      have hle : ∀ j, (1 / 2 : ℝ) * (H_seq j).d ≤ (n_seq j : ℝ) := by
        intro j
        have he1 := (H_seq j).edgeCountH_ge
        rw [hcedge j] at he1
        have he2 : (edgeCount (H_seq j).subH : ℝ) ≤ (n_seq j : ℝ) * (n_seq j : ℝ) := by
          change ((H_seq j).edgeCountH : ℝ) ≤ (n_seq j : ℝ) * (n_seq j : ℝ)
          have hnat : (H_seq j).edgeCountH ≤ n_seq j * n_seq j := by
            rw [← (H_seq j).sum_degH_side_eq_edgeCountH false]
            calc
              ∑ v ∈ (H_seq j).sideFinset false, (H_seq j).degH v
                  ≤ ∑ _v ∈ (H_seq j).sideFinset false, n_seq j := by
                    refine Finset.sum_le_sum fun v _ => ?_
                    unfold PrunedHost.degH
                    rw [← SimpleGraph.card_neighborFinset_eq_degree]
                    simpa [Fintype.card_fin] using Finset.card_le_univ ((H_seq j).subH.neighborFinset v)
              _ = ((H_seq j).sideFinset false).card * n_seq j := by
                    rw [Finset.sum_const, smul_eq_mul]
              _ ≤ n_seq j * n_seq j :=
                    Nat.mul_le_mul_right _
                      (by simpa [Fintype.card_fin] using Finset.card_le_univ ((H_seq j).sideFinset false))
          exact_mod_cast hnat
        have hn_pos : (0 : ℝ) < (n_seq j : ℝ) := Nat.cast_pos.mpr (H_seq j).n_pos
        have hmul : ((1 / 2 : ℝ) * (H_seq j).d) * (n_seq j : ℝ) ≤ (n_seq j : ℝ) * (n_seq j : ℝ) := by
          linarith
        exact le_of_mul_le_mul_right hmul hn_pos
      exact Filter.tendsto_atTop_mono hle (Filter.Tendsto.const_mul_atTop (by norm_num) hd_tend)
    have hupper : Tendsto (fun j => (4 * (s : ℝ)) * (n_seq j : ℝ) ^ (-(1 / (s : ℝ)))) atTop (nhds 0) := by
      have hr : Tendsto (fun x : ℝ => x ^ (-(1 / (s : ℝ)))) atTop (nhds 0) := by
        rw [Metric.tendsto_atTop]
        intro eps heps
        let B : ℝ := max 1 ((2 / eps) ^ (s : ℝ))
        refine ⟨B, fun x hx => ?_⟩
        have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
        have hxpos : 0 < x := by linarith
        have hxB : (2 / eps) ^ (s : ℝ) ≤ x := le_trans (le_max_right _ _) hx
        rw [Real.dist_eq, sub_zero, abs_of_pos (Real.rpow_pos_of_pos hxpos _),
          Real.rpow_neg (le_of_lt hxpos)]
        have hpow : 2 / eps ≤ x ^ (1 / (s : ℝ)) := by
          calc
            2 / eps = ((2 / eps) ^ (s : ℝ)) ^ (1 / (s : ℝ)) := by
              rw [← Real.rpow_mul (by positivity), mul_one_div_cancel (ne_of_gt hs_real_pos), Real.rpow_one]
            _ ≤ x ^ (1 / (s : ℝ)) := Real.rpow_le_rpow (by positivity) hxB (le_of_lt hinv_pos)
        have hinv_le : (x ^ (1 / (s : ℝ)))⁻¹ ≤ (2 / eps)⁻¹ := inv_anti₀ (by positivity) hpow
        have h2 : (2 / eps)⁻¹ = eps / 2 := by field_simp [ne_of_gt heps]
        linarith
      simpa [mul_zero] using (hr.comp hn_tend).const_mul (4 * (s : ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun j => le_of_lt (H_seq j).p_pos) hp_le
  refine ⟨{
    n := n_seq
    H := H_seq
    no_copy := hno_copy
    c_lo_lb := 1 / 4
    c_hi_ub := 2 / η
    c_edge_lb := 1 / 2
    c_G_ub := 2 / η
    c_lo_lb_pos := by norm_num
    c_hi_ub_pos := by positivity
    c_edge_lb_pos := by norm_num
    c_G_ub_pos := by positivity
    c_lo_ge := fun j => le_of_eq (hclo j).symm
    c_hi_le := fun j => le_of_eq (hchi j)
    c_edge_ge := fun j => le_of_eq (hcedge j).symm
    c_G_le := fun j => le_of_eq (hcG j)
    C_sub := 1
    C_sub_pos := zero_lt_one
    ratio_sub := hratio
    d_tendsto := Filter.tendsto_atTop_mono hd_ge
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    p_tendsto := hp_tendsto
    M_tendsto := by
      have hlin : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have h1 : Tendsto (fun j : ℕ => ((j : ℝ) + 1) ^ lam) atTop atTop := by
        refine Filter.tendsto_atTop_mono (fun j => ?_) hlin
        have hge1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
        calc
          (j : ℝ) + 1 = ((j : ℝ) + 1) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ ((j : ℝ) + 1) ^ lam := Real.rpow_le_rpow_of_exponent_le hge1 (le_of_lt hlam)
      exact Filter.tendsto_atTop_mono hM_ge (Filter.Tendsto.const_mul_atTop (by positivity) h1)
  }, hH_eq, hdegG_lo⟩

/-! ### §2.2 Collision & Distinctness `o(1)` Bounds on Tree Walks and Local Label Kernels -/

section CollisionBounds

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- For `v ≠ origin`, the complement `Finset.univ \ P.downSubtree origin v` is ancestor-closed
from `origin`, contains `P.parent origin v`, and avoids `v`. -/
lemma ConnectedPiece.compl_downSubtree_isAncestorClosed (P : ConnectedPiece I)
    {origin v : I} (hne : v ≠ origin) :
    P.IsAncestorClosed origin (Finset.univ \ P.downSubtree origin v) ∧
    P.parent origin v ∈ Finset.univ \ P.downSubtree origin v ∧
    v ∉ Finset.univ \ P.downSubtree origin v := by
  have horig : origin ∈ Finset.univ \ P.downSubtree origin v := by
    rw [Finset.mem_sdiff, P.mem_downSubtree_iff]
    refine ⟨Finset.mem_univ _, fun hdesc => ?_⟩
    have h0 := P.isDescendant_antisymm hdesc (P.isDescendant_origin origin v)
    exact hne h0
  have hclosed : P.IsAncestorClosed origin (Finset.univ \ P.downSubtree origin v) := by
    refine ⟨horig, fun z hz hz_ne => ?_⟩
    rw [Finset.mem_sdiff, P.mem_downSubtree_iff] at hz ⊢
    refine ⟨Finset.mem_univ _, fun hpar => ?_⟩
    exact hz.2 (P.isDescendant_trans hpar (P.isDescendant_of_isParent (P.isParent_parent origin hz_ne)))
  have hpar : P.parent origin v ∈ Finset.univ \ P.downSubtree origin v := by
    rw [Finset.mem_sdiff, P.mem_downSubtree_iff]
    refine ⟨Finset.mem_univ _, fun hdesc => ?_⟩
    unfold ConnectedPiece.IsDescendant at hdesc
    have hdist := P.dist_parent_add_one origin hne
    omega
  have hv_not : v ∉ Finset.univ \ P.downSubtree origin v := by
    rw [Finset.mem_sdiff]
    intro h; exact h.2 (P.self_mem_downSubtree origin v)
  exact ⟨hclosed, hpar, hv_not⟩

lemma PrunedHost.transP_le_inv_deg {n : ℕ} (H : PrunedHost n) (x y : Fin n) :
    H.transP x y ≤ 1 / (H.c_lo * H.d) := by
  classical
  unfold PrunedHost.transP
  split_ifs with hadj
  · have hx_pos := H.degH_pos_of_adj hadj
    exact one_div_le_one_div_of_le (mul_pos H.c_lo_pos H.d_pos) (H.degH_bounds x hx_pos).1
  · have := H.c_lo_pos; have := H.d_pos; positivity

/-- Last-step hitting bound (`powers.tex`, lines 287–289): for `u ≠ v` and ANY target function
`target : Fin n → Fin n`, `Pr(X_v = target(X_u)) ≤ 1 / (c_lo * d)`. -/
theorem PrunedHost.prob_walkLaw_hit_target_le {n : ℕ} (H : PrunedHost n) (P : ConnectedPiece I)
    (origin : I) (flip : Bool) {u v : I} (huv : u ≠ v) (target : Fin n → Fin n) :
    prob (H.walkLaw P origin flip) (fun x => x v = target (x u)) ≤ 1 / (H.c_lo * H.d) := by
  classical
  have hreroot : H.walkLaw P origin flip = H.walkLaw P u flip := by
    funext x; exact H.walkLaw_reroot P origin u flip x
  rw [hreroot]
  obtain ⟨hS'_ac, hpar_mem, hv_notS'⟩ := P.compl_downSubtree_isAncestorClosed huv.symm
  let S' : Finset I := Finset.univ \ P.downSubtree u v
  let S : Finset I := insert v S'
  have hS_ac : P.IsAncestorClosed u S := by
    refine ⟨Finset.mem_insert_of_mem hS'_ac.1, fun z hz hzne => ?_⟩
    rcases Finset.mem_insert.mp hz with rfl | hzS'
    · exact Finset.mem_insert_of_mem hpar_mem
    · exact Finset.mem_insert_of_mem (hS'_ac.2 z hzS' hzne)
  have hu_S : u ∈ S := hS_ac.1
  have hv_S : v ∈ S := Finset.mem_insert_self v S'
  -- Express probability via marginal on `S`.
  rw [prob_comp_eq_prob_marginal (H.walkLaw P u flip)
    (fun x : I → Fin n => fun z : S => x z.1)
    (fun f : S → Fin n => f ⟨v, hv_S⟩ = target (f ⟨u, hu_S⟩))]
  let extFn : (S' → Fin n) → Fin n → (S → Fin n) := fun x' y z =>
    if hz : z.1 = v then y else x' ⟨z.1, (Finset.mem_insert.mp z.2).resolve_left hz⟩
  let baseX : (S' → Fin n) → (I → Fin n) := fun x' z =>
    if hz : z ∈ S' then x' ⟨z, hz⟩ else ⟨0, H.n_pos⟩
  have hstep : ∀ (x' : S' → Fin n) (y : Fin n),
      marginal (H.walkLaw P u flip) (fun x : I → Fin n => fun z : S => x z.1) (extFn x' y) =
        H.partialWalkWeight P u flip S' (baseX x') * H.transP (x' ⟨P.parent u v, hpar_mem⟩) y := by
    intro x' y
    rw [H.marginal_walkLaw_ancestorClosed P u flip hS_ac (extFn x' y)]
    let extX : I → Fin n := fun z => if hz : z ∈ S then extFn x' y ⟨z, hz⟩ else ⟨0, H.n_pos⟩
    change H.partialWalkWeight P u flip S extX = _
    have hagree : ∀ z ∈ S', extX z = baseX x' z := by
      intro z hzS'
      have hzv : z ≠ v := by intro h; subst h; exact hv_notS' hzS'
      have hzS : z ∈ S := Finset.mem_insert_of_mem hzS'
      simp [extX, baseX, extFn, hzS', hzS, hzv]
    have hxv : extX v = y := by simp [extX, extFn, hv_S]
    have herase : S.erase u = insert v (S'.erase u) := by
      ext z
      simp only [S, Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨hne, rfl | hzS'⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, hzS'⟩
      · rintro (rfl | ⟨hne, hzS'⟩)
        · exact ⟨huv.symm, Or.inl rfl⟩
        · exact ⟨hne, Or.inr hzS'⟩
    have hv_not_er : v ∉ S'.erase u := fun h => hv_notS' (Finset.mem_erase.mp h).2
    unfold PrunedHost.partialWalkWeight
    rw [herase, Finset.prod_insert hv_not_er, hxv, hagree (P.parent u v) hpar_mem,
      hagree u hS'_ac.1]
    have hprod : ∏ z ∈ S'.erase u, H.transP (extX (P.parent u z)) (extX z) =
        ∏ z ∈ S'.erase u, H.transP (baseX x' (P.parent u z)) (baseX x' z) := by
      refine Finset.prod_congr rfl fun z hz => ?_
      rcases Finset.mem_erase.mp hz with ⟨hne, hzS'⟩
      rw [hagree (P.parent u z) (hS'_ac.2 z hzS' hne), hagree z hzS']
    have hpar_val : baseX x' (P.parent u v) = x' ⟨P.parent u v, hpar_mem⟩ := by
      have hpar_mem' : P.parent u v ∈ S' := hpar_mem
      simp [baseX, hpar_mem']
    rw [hprod, hpar_val]
    ring
  -- Sum over `x' : S' → Fin n` (setting `y = target (x' ⟨u, _⟩)`).
  let eSplit : (S' → Fin n) × Fin n ≃ (S → Fin n) := {
    toFun := fun p => extFn p.1 p.2
    invFun := fun f => (fun z => f ⟨z.1, Finset.mem_insert_of_mem z.2⟩, f ⟨v, hv_S⟩)
    left_inv := by
      rintro ⟨x', y⟩
      refine Prod.ext (funext fun ⟨z, hzS'⟩ => ?_) ?_
      · have hzv : z ≠ v := by intro h; subst h; exact hv_notS' hzS'
        simp [extFn, hzv]
      · simp [extFn]
    right_inv := by
      intro f
      funext ⟨z, hzS⟩
      by_cases hzv : z = v
      · subst hzv; simp [extFn]
      · simp [extFn, hzv]
  }
  unfold prob
  rw [← Fintype.sum_equiv eSplit _ _ (fun _ => rfl), Fintype.sum_prod_type]
  have hinner : ∀ x' : S' → Fin n,
      (∑ y : Fin n, if extFn x' y ⟨v, hv_S⟩ = target (extFn x' y ⟨u, hu_S⟩) then
        marginal (H.walkLaw P u flip) (fun x : I → Fin n => fun z : S => x z.1) (extFn x' y) else 0) ≤
      marginal (H.walkLaw P u flip) (fun x : I → Fin n => fun z : S' => x z.1) x' *
        (1 / (H.c_lo * H.d)) := by
    intro x'
    have heq_sum : (∑ y : Fin n, if extFn x' y ⟨v, hv_S⟩ = target (extFn x' y ⟨u, hu_S⟩) then
          marginal (H.walkLaw P u flip) (fun x : I → Fin n => fun z : S => x z.1) (extFn x' y) else 0) =
        marginal (H.walkLaw P u flip) (fun x : I → Fin n => fun z : S => x z.1)
          (extFn x' (target (x' ⟨u, hS'_ac.1⟩))) := by
      have hcond : ∀ y : Fin n,
          (extFn x' y ⟨v, hv_S⟩ = target (extFn x' y ⟨u, hu_S⟩)) ↔
            y = target (x' ⟨u, hS'_ac.1⟩) := by
        intro y
        simp [extFn, huv]
      trans (∑ y : Fin n, if y = target (x' ⟨u, hS'_ac.1⟩) then
          marginal (H.walkLaw P u flip) (fun x : I → Fin n => fun z : S => x z.1) (extFn x' y) else 0)
      · refine Finset.sum_congr rfl fun y _ => ?_
        by_cases h : y = target (x' ⟨u, hS'_ac.1⟩)
        · subst h
          have h2 : extFn x' (target (x' ⟨u, hS'_ac.1⟩)) ⟨v, hv_S⟩ =
              target (extFn x' (target (x' ⟨u, hS'_ac.1⟩)) ⟨u, hu_S⟩) := (hcond _).mpr rfl
          simp [h2]
        · have h2 : extFn x' y ⟨v, hv_S⟩ ≠ target (extFn x' y ⟨u, hu_S⟩) := mt (hcond y).mp h
          simp [h, h2]
      · simp
    rw [heq_sum, hstep x', H.marginal_walkLaw_ancestorClosed P u flip hS'_ac x']
    exact mul_le_mul_of_nonneg_left (H.transP_le_inv_deg _ _)
      (H.partialWalkWeight_nonneg P u flip S' (baseX x'))
  have houter : (∑ x' : S' → Fin n,
        marginal (H.walkLaw P u flip) (fun x : I → Fin n => fun z : S' => x z.1) x' *
          (1 / (H.c_lo * H.d))) = 1 / (H.c_lo * H.d) := by
    rw [← Finset.sum_mul, sum_marginal, (H.walkLaw_isProb P u flip).2, one_mul]
  rw [← houter]
  refine Finset.sum_le_sum fun x' _ => le_trans (le_of_eq ?_) (hinner x')
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : extFn x' y ⟨v, hv_S⟩ = target (extFn x' y ⟨u, hu_S⟩) <;> simp [eSplit, h]

/-- Multi-step escape bound (`powers.tex`, lines 274–275 & 285–287): for `dist(u, v) ≥ 2`,
`H.TwoStepEscapeBound eps`, and ANY target function `target : Fin n → Fin n`,
`Pr(G.Adj (X_v) (target (X_u))) ≤ eps`. -/
theorem PrunedHost.prob_walkLaw_twoStep_adj_target_le {n : ℕ} (H : PrunedHost n)
    (P : ConnectedPiece I) (origin : I) (flip : Bool) {u v : I}
    (hdist : 2 ≤ P.tree.dist u v) {eps : ℝ} (hesc : H.TwoStepEscapeBound eps)
    (target : Fin n → Fin n) :
    prob (H.walkLaw P origin flip) (fun x => H.hostG.graph.Adj (x v) (target (x u))) ≤ eps := by
  classical
  have hreroot : H.walkLaw P origin flip = H.walkLaw P u flip := by
    funext x; exact H.walkLaw_reroot P origin u flip x
  rw [hreroot]
  have huv : u ≠ v := by
    intro h; subst h; rw [SimpleGraph.dist_self] at hdist; omega
  let p₁ := P.parent u v
  have hp₁_dist : P.tree.dist u v = P.tree.dist u p₁ + 1 := P.dist_parent_add_one u huv.symm
  have hp₁_ne_u : p₁ ≠ u := by
    intro h; rw [h, SimpleGraph.dist_self] at hp₁_dist; omega
  have hp₁_ne_v : p₁ ≠ v := P.tree.ne_of_adj (P.parent_adj u huv.symm)
  let p₂ := P.parent u p₁
  obtain ⟨hS2_ac, hp₂_mem, hp₁_notS2⟩ := P.compl_downSubtree_isAncestorClosed hp₁_ne_u
  let S₂ : Finset I := Finset.univ \ P.downSubtree u p₁
  have hv_notS2 : v ∉ S₂ := by
    rw [Finset.mem_sdiff]
    intro h
    exact h.2 ((P.mem_downSubtree_iff u p₁ v).mpr (P.isDescendant_of_isParent (P.isParent_parent u huv.symm)))
  let S₁ : Finset I := insert p₁ S₂
  have hS1_ac : P.IsAncestorClosed u S₁ := by
    refine ⟨Finset.mem_insert_of_mem hS2_ac.1, fun z hz hzne => ?_⟩
    rcases Finset.mem_insert.mp hz with rfl | hz2
    · exact Finset.mem_insert_of_mem hp₂_mem
    · exact Finset.mem_insert_of_mem (hS2_ac.2 z hz2 hzne)
  have hv_notS1 : v ∉ S₁ := by
    rw [Finset.mem_insert]
    rintro (h | h)
    · exact hp₁_ne_v h.symm
    · exact hv_notS2 h
  let S : Finset I := insert v S₁
  have hS_ac : P.IsAncestorClosed u S := by
    refine ⟨Finset.mem_insert_of_mem hS1_ac.1, fun z hz hzne => ?_⟩
    rcases Finset.mem_insert.mp hz with rfl | hz1
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self p₁ S₂)
    · exact Finset.mem_insert_of_mem (hS1_ac.2 z hz1 hzne)
  have hu_S : u ∈ S := hS_ac.1
  have hv_S : v ∈ S := Finset.mem_insert_self v S₁
  rw [prob_comp_eq_prob_marginal (H.walkLaw P u flip)
    (fun x : I → Fin n => fun z : S => x z.1)
    (fun f : S → Fin n => H.hostG.graph.Adj (f ⟨v, hv_S⟩) (target (f ⟨u, hu_S⟩)))]
  let extFn : (S₂ → Fin n) → Fin n → Fin n → (S → Fin n) := fun x₂ y₁ y₂ z =>
    if hz : z.1 = v then y₂
    else if hz1 : z.1 = p₁ then y₁
    else x₂ ⟨z.1, (Finset.mem_insert.mp ((Finset.mem_insert.mp z.2).resolve_left hz)).resolve_left hz1⟩
  let baseX : (S₂ → Fin n) → (I → Fin n) := fun x₂ z =>
    if hz : z ∈ S₂ then x₂ ⟨z, hz⟩ else ⟨0, H.n_pos⟩
  have hstep : ∀ (x₂ : S₂ → Fin n) (y₁ y₂ : Fin n),
      marginal (H.walkLaw P u flip) (fun x : I → Fin n => fun z : S => x z.1) (extFn x₂ y₁ y₂) =
        H.partialWalkWeight P u flip S₂ (baseX x₂) *
          (H.transP (x₂ ⟨p₂, hp₂_mem⟩) y₁ * H.transP y₁ y₂) := by
    intro x₂ y₁ y₂
    rw [H.marginal_walkLaw_ancestorClosed P u flip hS_ac (extFn x₂ y₁ y₂)]
    let extX : I → Fin n := fun z => if hz : z ∈ S then extFn x₂ y₁ y₂ ⟨z, hz⟩ else ⟨0, H.n_pos⟩
    change H.partialWalkWeight P u flip S extX = _
    have hagree : ∀ z ∈ S₂, extX z = baseX x₂ z := by
      intro z hz2
      have hzv : z ≠ v := by intro h; subst h; exact hv_notS2 hz2
      have hzp1 : z ≠ p₁ := by intro h; subst h; exact hp₁_notS2 hz2
      have hzS : z ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz2)
      simp [extX, baseX, extFn, hz2, hzS, hzv, hzp1]
    have hxv : extX v = y₂ := by simp [extX, extFn, hv_S]
    have hxp1 : extX p₁ = y₁ := by
      have hp1S : p₁ ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self p₁ S₂)
      simp [extX, extFn, hp1S, hp₁_ne_v]
    have herase : S.erase u = insert v (insert p₁ (S₂.erase u)) := by
      ext z
      simp only [S, S₁, Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨hne, rfl | rfl | hz2⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨hne, hz2⟩)
      · rintro (rfl | rfl | ⟨hne, hz2⟩)
        · exact ⟨huv.symm, Or.inl rfl⟩
        · exact ⟨hp₁_ne_u, Or.inr (Or.inl rfl)⟩
        · exact ⟨hne, Or.inr (Or.inr hz2)⟩
    have hv_not : v ∉ insert p₁ (S₂.erase u) := by
      rw [Finset.mem_insert]
      rintro (h | h)
      · exact hp₁_ne_v h.symm
      · exact hv_notS2 (Finset.mem_erase.mp h).2
    have hp1_not : p₁ ∉ S₂.erase u := fun h => hp₁_notS2 (Finset.mem_erase.mp h).2
    unfold PrunedHost.partialWalkWeight
    rw [herase, Finset.prod_insert hv_not, Finset.prod_insert hp1_not, hxv, hxp1,
      hagree p₂ hp₂_mem, hagree u hS2_ac.1]
    have hprod : ∏ z ∈ S₂.erase u, H.transP (extX (P.parent u z)) (extX z) =
        ∏ z ∈ S₂.erase u, H.transP (baseX x₂ (P.parent u z)) (baseX x₂ z) := by
      refine Finset.prod_congr rfl fun z hz => ?_
      rcases Finset.mem_erase.mp hz with ⟨hne, hz2⟩
      rw [hagree (P.parent u z) (hS2_ac.2 z hz2 hne), hagree z hz2]
    have hp2_val : baseX x₂ p₂ = x₂ ⟨p₂, hp₂_mem⟩ := by
      have hp₂_mem' : p₂ ∈ S₂ := hp₂_mem
      simp [baseX, hp₂_mem']
    rw [hprod, hp2_val]
    change _ * (H.transP y₁ y₂ * (H.transP (x₂ ⟨p₂, hp₂_mem⟩) y₁ * _)) = _
    ring
  let eSplit : (S₂ → Fin n) × (Fin n × Fin n) ≃ (S → Fin n) := {
    toFun := fun p => extFn p.1 p.2.1 p.2.2
    invFun := fun f =>
      (fun z => f ⟨z.1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem z.2)⟩,
        (f ⟨p₁, Finset.mem_insert_of_mem (Finset.mem_insert_self p₁ S₂)⟩, f ⟨v, hv_S⟩))
    left_inv := by
      rintro ⟨x₂, y₁, y₂⟩
      refine Prod.ext (funext fun ⟨z, hz2⟩ => ?_) (Prod.ext ?_ ?_)
      · have hzv : z ≠ v := by intro h; subst h; exact hv_notS2 hz2
        have hzp1 : z ≠ p₁ := by intro h; subst h; exact hp₁_notS2 hz2
        simp [extFn, hzv, hzp1]
      · simp [extFn, hp₁_ne_v]
      · simp [extFn]
    right_inv := by
      intro f
      funext ⟨z, hzS⟩
      by_cases hzv : z = v
      · subst hzv; simp [extFn]
      · by_cases hzp1 : z = p₁
        · subst hzp1; simp [extFn, hzv]
        · simp [extFn, hzv, hzp1]
  }
  unfold prob
  rw [← Fintype.sum_equiv eSplit _ _ (fun _ => rfl), Fintype.sum_prod_type]
  have hinner : ∀ x₂ : S₂ → Fin n,
      (∑ q : Fin n × Fin n,
        if H.hostG.graph.Adj (extFn x₂ q.1 q.2 ⟨v, hv_S⟩) (target (extFn x₂ q.1 q.2 ⟨u, hu_S⟩)) then
          marginal (H.walkLaw P u flip) (fun x : I → Fin n => fun z : S => x z.1) (extFn x₂ q.1 q.2)
        else 0) ≤
      marginal (H.walkLaw P u flip) (fun x : I → Fin n => fun z : S₂ => x z.1) x₂ * eps := by
    intro x₂
    have hu_eval : ∀ y₁ y₂, extFn x₂ y₁ y₂ ⟨u, hu_S⟩ = x₂ ⟨u, hS2_ac.1⟩ := fun y₁ y₂ => by
      simp [extFn, huv, hp₁_ne_u.symm]
    have hv_eval : ∀ y₁ y₂, extFn x₂ y₁ y₂ ⟨v, hv_S⟩ = y₂ := fun _ _ => by simp [extFn]
    rw [Fintype.sum_prod_type_right]
    have hrew : (∑ y₂ : Fin n, ∑ y₁ : Fin n,
        if H.hostG.graph.Adj (extFn x₂ y₁ y₂ ⟨v, hv_S⟩) (target (extFn x₂ y₁ y₂ ⟨u, hu_S⟩)) then
          marginal (H.walkLaw P u flip) (fun x : I → Fin n => fun z : S => x z.1) (extFn x₂ y₁ y₂)
        else 0) =
        H.partialWalkWeight P u flip S₂ (baseX x₂) *
          H.twoStepToNbrs (x₂ ⟨p₂, hp₂_mem⟩) (target (x₂ ⟨u, hS2_ac.1⟩)) := by
      unfold PrunedHost.twoStepToNbrs PrunedHost.twoStepProb
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y₂ _ => ?_
      simp_rw [hv_eval, hu_eval]
      by_cases hadj : H.hostG.graph.Adj (target (x₂ ⟨u, hS2_ac.1⟩)) y₂
      · have hadj' : H.hostG.graph.Adj y₂ (target (x₂ ⟨u, hS2_ac.1⟩)) := H.hostG.graph.symm.symm _ _ hadj
        simp only [hadj, hadj', ↓reduceIte, hstep x₂, ← Finset.mul_sum]
      · have hadj' : ¬H.hostG.graph.Adj y₂ (target (x₂ ⟨u, hS2_ac.1⟩)) :=
          fun h => hadj (H.hostG.graph.symm.symm _ _ h)
        simp [hadj, hadj']
    rw [hrew, H.marginal_walkLaw_ancestorClosed P u flip hS2_ac x₂]
    by_cases hpos : 0 < H.partialWalkWeight P u flip S₂ (baseX x₂)
    · have hp2_deg : 0 < H.degH (x₂ ⟨p₂, hp₂_mem⟩) := by
        have hp₂_mem' : p₂ ∈ S₂ := hp₂_mem
        have := H.degH_pos_of_partialWalkWeight_pos P u flip hS2_ac hpos p₂ hp₂_mem'
        simpa [baseX, hp₂_mem'] using this
      exact mul_le_mul_of_nonneg_left (hesc _ _ hp2_deg) (le_of_lt hpos)
    · have h0 : H.partialWalkWeight P u flip S₂ (baseX x₂) = 0 :=
        le_antisymm (not_lt.mp hpos) (H.partialWalkWeight_nonneg P u flip S₂ (baseX x₂))
      rw [h0, zero_mul, zero_mul]
  calc
    ∑ x₂ : S₂ → Fin n, ∑ q : Fin n × Fin n,
        (if H.hostG.graph.Adj (extFn x₂ q.1 q.2 ⟨v, hv_S⟩) (target (extFn x₂ q.1 q.2 ⟨u, hu_S⟩)) then
          marginal (H.walkLaw P u flip) (fun x : I → Fin n => fun z : S => x z.1) (extFn x₂ q.1 q.2)
        else 0)
        ≤ ∑ x₂ : S₂ → Fin n,
            marginal (H.walkLaw P u flip) (fun x : I → Fin n => fun z : S₂ => x z.1) x₂ * eps :=
          Finset.sum_le_sum fun x₂ _ => hinner x₂
    _ = (∑ x₂ : S₂ → Fin n,
          marginal (H.walkLaw P u flip) (fun x : I → Fin n => fun z : S₂ => x z.1) x₂) * eps :=
          (Finset.sum_mul _ _ _).symm
    _ = eps := by rw [sum_marginal, (H.walkLaw_isProb P u flip).2, one_mul]

/-- Pairwise distinctness of all walk images `{x z}` and all labels `{f z i}` on `P`. -/
def WalkAndLabelsDistinct {n : ℕ} (P : ConnectedPiece I)
    (x : I → Fin n) (f : ∀ z : I, Fin (P.r z) → Fin n) : Prop :=
  Function.Injective x ∧
  (∀ z : I, Function.Injective (f z)) ∧
  (∀ z₁ z₂ : I, ∀ (i₁ : Fin (P.r z₁)) (i₂ : Fin (P.r z₂)),
    z₁ ≠ z₂ → f z₁ i₁ ≠ f z₂ i₂) ∧
  (∀ z₁ z₂ : I, ∀ i : Fin (P.r z₂), x z₁ ≠ f z₂ i)

/-- Collision bound (`powers.tex`, lines 281–290): under `kernelBind (H.walkLaw P origin flip)
(indepLabelLaw K)` where each `K z x` is supported on `IsNbrList H.hostG.graph x`, the
probability that walk images and labels fail to be pairwise distinct is `O_P(1/d + eps)`. -/
theorem PrunedHost.prob_walk_and_labels_not_distinct_le {n : ℕ} (H : PrunedHost n)
    (P : ConnectedPiece I) (origin : I) (flip : Bool) {eps : ℝ} (heps : 0 ≤ eps)
    (hesc : H.TwoStepEscapeBound eps)
    (K : ∀ z : I, Fin n → (Fin (P.r z) → Fin n) → ℝ)
    (hK_prob : ∀ z x, IsProb (K z x))
    (hK_supp : ∀ z x g, 0 < K z x g → IsNbrList H.hostG.graph x g) :
    let R_tot : ℕ := ∑ z : I, P.r z
    prob (kernelBind (H.walkLaw P origin flip) (indepLabelLaw K))
      (fun ω => ¬WalkAndLabelsDistinct P ω.1 ω.2) ≤
      (((Fintype.card I + R_tot) ^ 2 : ℕ) : ℝ) * (1 / (H.c_lo * H.d) + eps) := by
  classical
  intro R_tot
  let μ := kernelBind (H.walkLaw P origin flip) (indepLabelLaw K)
  have hμ_prob : IsProb μ :=
    (H.walkLaw_isProb P origin flip).kernelBind (fun x => indepLabelLaw_isProb (fun z => hK_prob z (x z)))
  have hinv_nonneg : 0 ≤ 1 / (H.c_lo * H.d) := by
    have := H.c_lo_pos; have := H.d_pos; positivity
  -- Helper: any event depending only on `ω.1` has the same probability under `μ` and `walkLaw`.
  have hproj_walk : ∀ (E : (I → Fin n) → Prop),
      prob μ (fun ω => E ω.1) = prob (H.walkLaw P origin flip) E := by
    intro E
    unfold prob μ kernelBind
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hE : E x
    · simp only [hE, ↓reduceIte, ← Finset.mul_sum,
        (indepLabelLaw_isProb (fun z => hK_prob z (x z))).2, mul_one]
    · simp [hE]
  -- Helper: marginalizing out all `f w` except `f u` leaves `walkLaw(x) * K u (x u) g`.
  have hproj_one : ∀ (u : I) (E : (I → Fin n) → (Fin (P.r u) → Fin n) → Prop),
      prob μ (fun ω => E ω.1 (ω.2 u)) =
        ∑ x : I → Fin n, H.walkLaw P origin flip x *
          ∑ g : Fin (P.r u) → Fin n, if E x g then K u (x u) g else 0 := by
    intro u E
    unfold prob μ kernelBind
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    let splitF : (∀ z : I, Fin (P.r z) → Fin n) ≃
        (Fin (P.r u) → Fin n) × (∀ z : { z : I // z ≠ u }, Fin (P.r z.1) → Fin n) := {
      toFun := fun f => (f u, fun z => f z.1)
      invFun := fun p z => if hz : z = u then hz ▸ p.1 else p.2 ⟨z, hz⟩
      left_inv := by
        intro f; funext z
        by_cases hz : z = u
        · subst hz; simp
        · simp [hz]
      right_inv := by
        rintro ⟨g, f'⟩
        refine Prod.ext (by simp) (funext fun ⟨z, hz⟩ => by simp [hz])
    }
    rw [← Fintype.sum_equiv splitF.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have hfactor : ∀ (g : Fin (P.r u) → Fin n)
        (f' : ∀ z : { z : I // z ≠ u }, Fin (P.r z.1) → Fin n),
        indepLabelLaw K x (splitF.symm (g, f')) =
          K u (x u) g * ∏ z : { z : I // z ≠ u }, K z.1 (x z.1) (f' z) := by
      intro g f'
      unfold indepLabelLaw
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ u)]
      have h1 : splitF.symm (g, f') u = g := by simp [splitF]
      rw [h1]
      congr 1
      refine Finset.prod_bij (fun z hz => (⟨z, (Finset.mem_erase.mp hz).1⟩ : { z : I // z ≠ u }))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun z _ => ⟨z.1, Finset.mem_erase.mpr ⟨z.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
        (fun z hz => ?_)
      have hne : z ≠ u := (Finset.mem_erase.mp hz).1
      simp [splitF, hne]
    simp_rw [show ∀ g f', splitF.symm (g, f') u = g from fun _ _ => by simp [splitF]]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases hE : E x g
    · simp only [hE, ↓reduceIte, hfactor, ← mul_assoc, ← Finset.mul_sum]
      have hprod1 : ∑ f' : (∀ z : { z : I // z ≠ u }, Fin (P.r z.1) → Fin n),
          ∏ z : { z : I // z ≠ u }, K z.1 (x z.1) (f' z) = 1 := by
        rw [← Fintype.prod_sum]
        exact Finset.prod_eq_one fun z _ => (hK_prob z.1 (x z.1)).2
      rw [hprod1, mul_one]
    · simp [hE]
  -- Helper: bounding `prob μ (x v = f u i)` for `v ≠ u` by `1 / (c_lo * d)`.
  have hhit_xv_fu : ∀ (u v : I) (i : Fin (P.r u)), u ≠ v →
      prob μ (fun ω => ω.1 v = ω.2 u i) ≤ 1 / (H.c_lo * H.d) := by
    intro u v i huv
    have hdis : prob μ (fun ω => ω.1 v = ω.2 u i) =
        ∑ a : Fin n, ∑ g : Fin (P.r u) → Fin n, K u a g *
          prob (H.walkLaw P origin flip) (fun x => x u = a ∧ x v = g i) := by
      rw [hproj_one u (fun x g => x v = g i)]
      unfold prob
      have h1 : ∀ x : I → Fin n,
          H.walkLaw P origin flip x * (∑ g : Fin (P.r u) → Fin n, if x v = g i then K u (x u) g else 0) =
          ∑ a : Fin n, ∑ g : Fin (P.r u) → Fin n,
            if x u = a ∧ x v = g i then K u a g * H.walkLaw P origin flip x else 0 := by
        intro x
        rw [Finset.mul_sum]
        trans (∑ a : Fin n, if a = x u then ∑ g : Fin (P.r u) → Fin n,
            if x v = g i then H.walkLaw P origin flip x * K u (x u) g else 0 else 0)
        · simp
        · refine Finset.sum_congr rfl fun a _ => ?_
          by_cases ha : a = x u
          · subst ha
            simp only [↓reduceIte, true_and]
            refine Finset.sum_congr rfl fun g _ => ?_
            by_cases hv : x v = g i <;> simp [hv, mul_comm]
          · have ha' : x u ≠ a := fun h => ha h.symm
            simp [ha, ha']
      trans (∑ x : I → Fin n, ∑ a : Fin n, ∑ g : Fin (P.r u) → Fin n,
          if x u = a ∧ x v = g i then K u a g * H.walkLaw P origin flip x else 0)
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [← h1 x]
        congr 1
        refine Finset.sum_congr rfl fun g _ => ?_
        by_cases h : x v = g i <;> simp [h]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases h : x u = a ∧ x v = g i <;> simp [h]
    rw [hdis]
    -- Wait: `K u a g` depends on `a`, so replace `g i` by the maximizing deterministic `target a`!
    have hex_max : ∀ a : Fin n, ∃ w₀ : Fin n, ∀ w : Fin n,
        prob (H.walkLaw P origin flip) (fun x => x u = a ∧ x v = w) ≤
          prob (H.walkLaw P origin flip) (fun x => x u = a ∧ x v = w₀) := by
      intro a
      have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, H.n_pos⟩, Finset.mem_univ _⟩
      obtain ⟨w₀, _, hw₀⟩ := Finset.exists_max_image Finset.univ
        (fun w => prob (H.walkLaw P origin flip) (fun x => x u = a ∧ x v = w)) hne
      exact ⟨w₀, fun w => hw₀ w (Finset.mem_univ w)⟩
    choose target htarget using hex_max
    calc
      ∑ a : Fin n, ∑ g : Fin (P.r u) → Fin n, K u a g *
          prob (H.walkLaw P origin flip) (fun x => x u = a ∧ x v = g i)
          ≤ ∑ a : Fin n, ∑ g : Fin (P.r u) → Fin n, K u a g *
              prob (H.walkLaw P origin flip) (fun x => x u = a ∧ x v = target a) :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun g _ =>
              mul_le_mul_of_nonneg_left (htarget a (g i)) ((hK_prob u a).1 g)
      _ = ∑ a : Fin n, prob (H.walkLaw P origin flip) (fun x => x u = a ∧ x v = target a) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.sum_mul, (hK_prob u a).2, one_mul]
      _ = prob (H.walkLaw P origin flip) (fun x => x v = target (x u)) := by
            rw [← sum_prob_and_eq (H.walkLaw P origin flip) (fun x => x v = target (x u)) (fun x => x u)]
            refine Finset.sum_congr rfl fun a _ => prob_congr (fun _ => rfl) fun x => by
              constructor
              · rintro ⟨ha, hv⟩; exact ⟨by rwa [ha], ha⟩
              · rintro ⟨hv, ha⟩; exact ⟨ha, by rwa [← ha]⟩
      _ ≤ 1 / (H.c_lo * H.d) := H.prob_walkLaw_hit_target_le P origin flip huv target
  -- Helper: bounding `prob μ (f u i = f v j)` for `u ≠ v` by `eps`.
  have hhit_fu_fv : ∀ (u v : I) (i : Fin (P.r u)) (j : Fin (P.r v)), u ≠ v →
      prob μ (fun ω => ω.2 u i = ω.2 v j) ≤ eps := by
    intro u v i j huv
    by_cases hadj_uv : P.tree.Adj u v
    · -- Adjacent positions have opposite classes, so their neighbours have opposite classes → prob 0!
      have h0 : prob μ (fun ω => ω.2 u i = ω.2 v j) = 0 := by
        unfold prob
        refine Finset.sum_eq_zero fun ω _ => ?_
        split_ifs with heq
        · by_contra hne0
          have hpos : 0 < μ ω := lt_of_le_of_ne (hμ_prob.1 ω) (Ne.symm hne0)
          have hw_pos : 0 < H.walkLaw P origin flip ω.1 := by
            by_contra h0
            have hw0 : H.walkLaw P origin flip ω.1 = 0 :=
              le_antisymm (not_lt.mp h0) (H.walkLaw_nonneg P origin flip ω.1)
            unfold μ kernelBind at hpos; rw [hw0, zero_mul] at hpos; exact lt_irrefl 0 hpos
          have hind_pos : 0 < indepLabelLaw K ω.1 ω.2 := by
            by_contra h0
            have hi0 : indepLabelLaw K ω.1 ω.2 = 0 :=
              le_antisymm (not_lt.mp h0) (indepLabelLaw_nonneg (fun z x g => (hK_prob z x).1 g) _ _)
            unfold μ kernelBind at hpos; rw [hi0, mul_zero] at hpos; exact lt_irrefl 0 hpos
          have hKu_pos : 0 < K u (ω.1 u) (ω.2 u) := by
            by_contra h0
            have h0' : K u (ω.1 u) (ω.2 u) = 0 := le_antisymm (not_lt.mp h0) ((hK_prob u _).1 _)
            have := Finset.prod_eq_zero (f := fun z => K z (ω.1 z) (ω.2 z)) (Finset.mem_univ u) h0'
            unfold indepLabelLaw at hind_pos; linarith
          have hKv_pos : 0 < K v (ω.1 v) (ω.2 v) := by
            by_contra h0
            have h0' : K v (ω.1 v) (ω.2 v) = 0 := le_antisymm (not_lt.mp h0) ((hK_prob v _).1 _)
            have := Finset.prod_eq_zero (f := fun z => K z (ω.1 z) (ω.2 z)) (Finset.mem_univ v) h0'
            unfold indepLabelLaw at hind_pos; linarith
          have hprops := (H.walkLaw_pos_properties P origin flip hw_pos).1
          have hadju := (hK_supp u _ _ hKu_pos).2 i
          have hadjv := (hK_supp v _ _ hKv_pos).2 j
          have hsu := H.hostG.proper hadju
          have hsv := H.hostG.proper hadjv
          have hdiff := P.proper hadj_uv
          have hxu := (hprops u).2
          have hxv := (hprops v).2
          rw [heq] at hsu
          cases flip <;> cases h1 : P.isA u <;> cases h2 : P.isA v <;>
            cases h3 : H.hostG.side (ω.2 v j) <;> simp_all
        · rfl
      rw [h0]; exact heps
    · -- Non-adjacent `u ≠ v` have `dist u v ≥ 2`, and `f u i = f v j` implies `G.Adj (x v) (f u i)`!
      have hdist2 : 2 ≤ P.tree.dist u v := by
        have hne0 : P.tree.dist u v ≠ 0 := by
          rw [ne_eq, P.dist_eq_zero_iff]; exact huv
        have hne1 : P.tree.dist u v ≠ 1 := by
          intro h1
          obtain ⟨w, hw⟩ := (P.isTree.connected u v).exists_walk_length_eq_dist
          rw [h1] at hw
          cases w with
          | nil => simp at hw
          | @cons _ b _ hab rest =>
            simp only [Walk.length_cons] at hw
            have hr0 : rest.length = 0 := by omega
            have hbv : b = v := Walk.eq_of_length_eq_zero hr0
            exact hadj_uv (hbv ▸ hab)
        omega
      have hsub_ev : prob μ (fun ω => ω.2 u i = ω.2 v j) ≤
          prob μ (fun ω => H.hostG.graph.Adj (ω.1 v) (ω.2 u i)) := by
        unfold prob
        refine Finset.sum_le_sum fun ω _ => ?_
        by_cases heq : ω.2 u i = ω.2 v j
        · by_cases hμ0 : μ ω = 0
          · simp [heq, hμ0]
          · have hpos : 0 < μ ω := lt_of_le_of_ne (hμ_prob.1 ω) (Ne.symm hμ0)
            have hind_pos : 0 < indepLabelLaw K ω.1 ω.2 := by
              by_contra h0
              have hi0 : indepLabelLaw K ω.1 ω.2 = 0 :=
                le_antisymm (not_lt.mp h0) (indepLabelLaw_nonneg (fun z x g => (hK_prob z x).1 g) _ _)
              unfold μ kernelBind at hpos; rw [hi0, mul_zero] at hpos; exact lt_irrefl 0 hpos
            have hKv_pos : 0 < K v (ω.1 v) (ω.2 v) := by
              by_contra h0
              have h0' : K v (ω.1 v) (ω.2 v) = 0 := le_antisymm (not_lt.mp h0) ((hK_prob v _).1 _)
              have := Finset.prod_eq_zero (f := fun z => K z (ω.1 z) (ω.2 z)) (Finset.mem_univ v) h0'
              unfold indepLabelLaw at hind_pos; linarith
            have hadjv : H.hostG.graph.Adj (ω.1 v) (ω.2 v j) := (hK_supp v _ _ hKv_pos).2 j
            simp [heq, hadjv]
        · simp only [heq, ↓reduceIte]
          by_cases hadj : H.hostG.graph.Adj (ω.1 v) (ω.2 u i)
          · simp only [hadj, ↓reduceIte]; exact hμ_prob.1 ω
          · simp [hadj]
      refine le_trans hsub_ev ?_
      have hdis : prob μ (fun ω => H.hostG.graph.Adj (ω.1 v) (ω.2 u i)) =
          ∑ a : Fin n, ∑ g : Fin (P.r u) → Fin n, K u a g *
            prob (H.walkLaw P origin flip) (fun x => x u = a ∧ H.hostG.graph.Adj (x v) (g i)) := by
        rw [hproj_one u (fun x g => H.hostG.graph.Adj (x v) (g i))]
        unfold prob
        have h1 : ∀ x : I → Fin n,
            H.walkLaw P origin flip x *
              (∑ g : Fin (P.r u) → Fin n, if H.hostG.graph.Adj (x v) (g i) then K u (x u) g else 0) =
            ∑ a : Fin n, ∑ g : Fin (P.r u) → Fin n,
              if x u = a ∧ H.hostG.graph.Adj (x v) (g i) then K u a g * H.walkLaw P origin flip x else 0 := by
          intro x
          rw [Finset.mul_sum]
          trans (∑ a : Fin n, if a = x u then ∑ g : Fin (P.r u) → Fin n,
              if H.hostG.graph.Adj (x v) (g i) then H.walkLaw P origin flip x * K u (x u) g else 0 else 0)
          · simp
          · refine Finset.sum_congr rfl fun a _ => ?_
            by_cases ha : a = x u
            · subst ha
              simp only [↓reduceIte, true_and]
              refine Finset.sum_congr rfl fun g _ => ?_
              by_cases hv : H.hostG.graph.Adj (x v) (g i) <;> simp [hv, mul_comm]
            · have ha' : x u ≠ a := fun h => ha h.symm
              simp [ha, ha']
        trans (∑ x : I → Fin n, ∑ a : Fin n, ∑ g : Fin (P.r u) → Fin n,
            if x u = a ∧ H.hostG.graph.Adj (x v) (g i) then K u a g * H.walkLaw P origin flip x else 0)
        · exact Finset.sum_congr rfl fun x _ => h1 x
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases h : x u = a ∧ H.hostG.graph.Adj (x v) (g i) <;> simp [h]
      rw [hdis]
      have hex_max : ∀ a : Fin n, ∃ w₀ : Fin n, ∀ w : Fin n,
          prob (H.walkLaw P origin flip) (fun x => x u = a ∧ H.hostG.graph.Adj (x v) w) ≤
            prob (H.walkLaw P origin flip) (fun x => x u = a ∧ H.hostG.graph.Adj (x v) w₀) := by
        intro a
        have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, H.n_pos⟩, Finset.mem_univ _⟩
        obtain ⟨w₀, _, hw₀⟩ := Finset.exists_max_image Finset.univ
          (fun w => prob (H.walkLaw P origin flip) (fun x => x u = a ∧ H.hostG.graph.Adj (x v) w)) hne
        exact ⟨w₀, fun w => hw₀ w (Finset.mem_univ w)⟩
      choose target htarget using hex_max
      calc
        ∑ a : Fin n, ∑ g : Fin (P.r u) → Fin n, K u a g *
            prob (H.walkLaw P origin flip) (fun x => x u = a ∧ H.hostG.graph.Adj (x v) (g i))
            ≤ ∑ a : Fin n, ∑ g : Fin (P.r u) → Fin n, K u a g *
                prob (H.walkLaw P origin flip) (fun x => x u = a ∧ H.hostG.graph.Adj (x v) (target a)) :=
              Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun g _ =>
                mul_le_mul_of_nonneg_left (htarget a (g i)) ((hK_prob u a).1 g)
        _ = ∑ a : Fin n, prob (H.walkLaw P origin flip) (fun x => x u = a ∧ H.hostG.graph.Adj (x v) (target a)) := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [← Finset.sum_mul, (hK_prob u a).2, one_mul]
        _ = prob (H.walkLaw P origin flip) (fun x => H.hostG.graph.Adj (x v) (target (x u))) := by
              rw [← sum_prob_and_eq (H.walkLaw P origin flip)
                (fun x => H.hostG.graph.Adj (x v) (target (x u))) (fun x => x u)]
              refine Finset.sum_congr rfl fun a _ => prob_congr (fun _ => rfl) fun x => by
                constructor
                · rintro ⟨ha, hv⟩; exact ⟨by rwa [ha], ha⟩
                · rintro ⟨hv, ha⟩; exact ⟨ha, by rwa [← ha]⟩
        _ ≤ eps := H.prob_walkLaw_twoStep_adj_target_le P origin flip hdist2 hesc target
  -- Combine all failure pairs via union bound over `V_all := I ⊕ (Σ z : I, Fin (P.r z))`.
  let V_all := I ⊕ (Σ z : I, Fin (P.r z))
  let eval : (I → Fin n) × (∀ z : I, Fin (P.r z) → Fin n) → V_all → Fin n
    | ω, Sum.inl z => ω.1 z
    | ω, Sum.inr ⟨z, i⟩ => ω.2 z i
  have hcard_Vall : Fintype.card V_all = Fintype.card I + R_tot := by
    simp [V_all, R_tot, Fintype.card_sum, Fintype.card_sigma]
  have hcover : ∀ ω, ¬WalkAndLabelsDistinct P ω.1 ω.2 →
      ∃ p ∈ (Finset.univ : Finset (V_all × V_all)), p.1 ≠ p.2 ∧ eval ω p.1 = eval ω p.2 := by
    intro ω hnot
    unfold WalkAndLabelsDistinct at hnot
    push Not at hnot
    by_cases h1 : Function.Injective ω.1
    · by_cases h2 : ∀ z : I, Function.Injective (ω.2 z)
      · by_cases h3 : ∀ z₁ z₂ : I, ∀ (i₁ : Fin (P.r z₁)) (i₂ : Fin (P.r z₂)),
            z₁ ≠ z₂ → ω.2 z₁ i₁ ≠ ω.2 z₂ i₂
        · rcases hnot h1 h2 h3 with ⟨z₁, z₂, i, heq⟩
          exact ⟨(Sum.inl z₁, Sum.inr ⟨z₂, i⟩), Finset.mem_univ _, by simp, heq⟩
        · push Not at h3
          rcases h3 with ⟨z₁, z₂, i₁, i₂, hne, heq⟩
          exact ⟨(Sum.inr ⟨z₁, i₁⟩, Sum.inr ⟨z₂, i₂⟩), Finset.mem_univ _,
            by intro h; injection h with h'; exact hne (congrArg Sigma.fst h'), heq⟩
      · push Not at h2
        rcases h2 with ⟨z, hz⟩
        unfold Function.Injective at hz
        push Not at hz
        rcases hz with ⟨i₁, i₂, heq, hne⟩
        exact ⟨(Sum.inr ⟨z, i₁⟩, Sum.inr ⟨z, i₂⟩), Finset.mem_univ _,
          by intro h; injection h with h'; exact hne (eq_of_heq (Sigma.mk.inj h').2), heq⟩
    · unfold Function.Injective at h1
      push Not at h1
      rcases h1 with ⟨z₁, z₂, heq, hne⟩
      exact ⟨(Sum.inl z₁, Sum.inl z₂), Finset.mem_univ _,
        by intro h; injection h with h'; exact hne h', heq⟩
  have hper_pair : ∀ p : V_all × V_all,
      prob μ (fun ω => p.1 ≠ p.2 ∧ eval ω p.1 = eval ω p.2) ≤ 1 / (H.c_lo * H.d) + eps := by
    rintro ⟨a, b⟩
    by_cases hab : a = b
    · subst hab
      have h0 : prob μ (fun ω => a ≠ a ∧ eval ω a = eval ω a) = 0 := by
        simpa using prob_false μ
      rw [h0]; linarith
    · have hrew : prob μ (fun ω => a ≠ b ∧ eval ω a = eval ω b) =
          prob μ (fun ω => eval ω a = eval ω b) :=
        prob_congr (fun _ => rfl) (fun _ => by simp [hab])
      rw [hrew]
      cases a with
      | inl z₁ =>
        cases b with
        | inl z₂ =>
          have hne : z₁ ≠ z₂ := fun h => hab (congrArg Sum.inl h)
          change prob μ (fun ω => ω.1 z₁ = ω.1 z₂) ≤ _
          rw [hproj_walk (fun x => x z₁ = x z₂)]
          have h1 := H.prob_walkLaw_hit_target_le P origin flip hne.symm id
          have h2 : prob (H.walkLaw P origin flip) (fun x => x z₁ = x z₂) =
              prob (H.walkLaw P origin flip) (fun x => x z₁ = id (x z₂)) := rfl
          linarith
        | inr z₂i =>
          rcases z₂i with ⟨z₂, i⟩
          change prob μ (fun ω => ω.1 z₁ = ω.2 z₂ i) ≤ _
          by_cases h12 : z₁ = z₂
          · subst h12
            have h0 : prob μ (fun ω => ω.1 z₁ = ω.2 z₁ i) = 0 := by
              unfold prob
              refine Finset.sum_eq_zero fun ω _ => ?_
              split_ifs with heq
              · by_contra hne0
                have hpos : 0 < μ ω := lt_of_le_of_ne (hμ_prob.1 ω) (Ne.symm hne0)
                have hind_pos : 0 < indepLabelLaw K ω.1 ω.2 := by
                  by_contra h0
                  have hi0 : indepLabelLaw K ω.1 ω.2 = 0 :=
                    le_antisymm (not_lt.mp h0) (indepLabelLaw_nonneg (fun z x g => (hK_prob z x).1 g) _ _)
                  unfold μ kernelBind at hpos; rw [hi0, mul_zero] at hpos; exact lt_irrefl 0 hpos
                have hKz_pos : 0 < K z₁ (ω.1 z₁) (ω.2 z₁) := by
                  by_contra h0
                  have h0' : K z₁ (ω.1 z₁) (ω.2 z₁) = 0 := le_antisymm (not_lt.mp h0) ((hK_prob z₁ _).1 _)
                  have := Finset.prod_eq_zero (f := fun z => K z (ω.1 z) (ω.2 z)) (Finset.mem_univ z₁) h0'
                  unfold indepLabelLaw at hind_pos; linarith
                exact H.hostG.graph.ne_of_adj ((hK_supp z₁ _ _ hKz_pos).2 i) heq
              · rfl
            rw [h0]; linarith
          · linarith [hhit_xv_fu z₂ z₁ i (Ne.symm h12)]
      | inr z₁i =>
        rcases z₁i with ⟨z₁, i⟩
        cases b with
        | inl z₂ =>
          change prob μ (fun ω => ω.2 z₁ i = ω.1 z₂) ≤ _
          rw [prob_congr (fun _ => rfl) (fun _ => eq_comm)]
          by_cases h12 : z₁ = z₂
          · subst h12
            have h0 : prob μ (fun ω => ω.1 z₁ = ω.2 z₁ i) = 0 := by
              unfold prob
              refine Finset.sum_eq_zero fun ω _ => ?_
              split_ifs with heq
              · by_contra hne0
                have hpos : 0 < μ ω := lt_of_le_of_ne (hμ_prob.1 ω) (Ne.symm hne0)
                have hind_pos : 0 < indepLabelLaw K ω.1 ω.2 := by
                  by_contra h0
                  have hi0 : indepLabelLaw K ω.1 ω.2 = 0 :=
                    le_antisymm (not_lt.mp h0) (indepLabelLaw_nonneg (fun z x g => (hK_prob z x).1 g) _ _)
                  unfold μ kernelBind at hpos; rw [hi0, mul_zero] at hpos; exact lt_irrefl 0 hpos
                have hKz_pos : 0 < K z₁ (ω.1 z₁) (ω.2 z₁) := by
                  by_contra h0
                  have h0' : K z₁ (ω.1 z₁) (ω.2 z₁) = 0 := le_antisymm (not_lt.mp h0) ((hK_prob z₁ _).1 _)
                  have := Finset.prod_eq_zero (f := fun z => K z (ω.1 z) (ω.2 z)) (Finset.mem_univ z₁) h0'
                  unfold indepLabelLaw at hind_pos; linarith
                exact H.hostG.graph.ne_of_adj ((hK_supp z₁ _ _ hKz_pos).2 i) heq
              · rfl
            rw [h0]; linarith
          · linarith [hhit_xv_fu z₁ z₂ i h12]
        | inr z₂j =>
          rcases z₂j with ⟨z₂, j⟩
          change prob μ (fun ω => ω.2 z₁ i = ω.2 z₂ j) ≤ _
          by_cases h12 : z₁ = z₂
          · subst h12
            have hij : i ≠ j := fun h => hab (by subst h; rfl)
            have h0 : prob μ (fun ω => ω.2 z₁ i = ω.2 z₁ j) = 0 := by
              unfold prob
              refine Finset.sum_eq_zero fun ω _ => ?_
              split_ifs with heq
              · by_contra hne0
                have hpos : 0 < μ ω := lt_of_le_of_ne (hμ_prob.1 ω) (Ne.symm hne0)
                have hind_pos : 0 < indepLabelLaw K ω.1 ω.2 := by
                  by_contra h0
                  have hi0 : indepLabelLaw K ω.1 ω.2 = 0 :=
                    le_antisymm (not_lt.mp h0) (indepLabelLaw_nonneg (fun z x g => (hK_prob z x).1 g) _ _)
                  unfold μ kernelBind at hpos; rw [hi0, mul_zero] at hpos; exact lt_irrefl 0 hpos
                have hKz_pos : 0 < K z₁ (ω.1 z₁) (ω.2 z₁) := by
                  by_contra h0
                  have h0' : K z₁ (ω.1 z₁) (ω.2 z₁) = 0 := le_antisymm (not_lt.mp h0) ((hK_prob z₁ _).1 _)
                  have := Finset.prod_eq_zero (f := fun z => K z (ω.1 z) (ω.2 z)) (Finset.mem_univ z₁) h0'
                  unfold indepLabelLaw at hind_pos; linarith
                exact hij ((hK_supp z₁ _ _ hKz_pos).1 heq)
              · rfl
            rw [h0]; linarith
          · linarith [hhit_fu_fv z₁ z₂ i j h12]
  calc
    prob μ (fun ω => ¬WalkAndLabelsDistinct P ω.1 ω.2)
        ≤ prob μ (fun ω => ∃ p ∈ (Finset.univ : Finset (V_all × V_all)),
            p.1 ≠ p.2 ∧ eval ω p.1 = eval ω p.2) := prob_mono hμ_prob.1 hcover
    _ ≤ ∑ p ∈ (Finset.univ : Finset (V_all × V_all)),
          prob μ (fun ω => p.1 ≠ p.2 ∧ eval ω p.1 = eval ω p.2) :=
        prob_exists_finset_le hμ_prob.1 Finset.univ _
    _ ≤ ∑ _p ∈ (Finset.univ : Finset (V_all × V_all)), (1 / (H.c_lo * H.d) + eps) :=
        Finset.sum_le_sum fun p _ => hper_pair p
    _ = ((Fintype.card (V_all × V_all) : ℕ) : ℝ) * (1 / (H.c_lo * H.d) + eps) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (((Fintype.card I + R_tot) ^ 2 : ℕ) : ℝ) * (1 / (H.c_lo * H.d) + eps) := by
        rw [Fintype.card_prod, hcard_Vall, sq]

/-- Along any `CounterexampleSeq`, collisions among walk images and independent local
distinct-neighbour labels have probability `o(1)`. -/
theorem CounterexampleSeq.tendsto_walk_and_labels_not_distinct_zero {lam : ℝ}
    {mc : MinimalCounterexample lam} (seq : CounterexampleSeq mc)
    (origin : Fin mc.m)
    (K : ∀ j (z : Fin mc.m), Fin (seq.n j) → (Fin (mc.piece.r z) → Fin (seq.n j)) → ℝ)
    (hK_prob : ∀ j z x, IsProb (K j z x))
    (hK_supp : ∀ j z x g, 0 < K j z x g → IsNbrList (seq.H j).hostG.graph x g) :
    Tendsto (fun j =>
      prob (kernelBind ((seq.H j).walkLaw mc.piece origin mc.flip) (indepLabelLaw (K j)))
        (fun ω => ¬WalkAndLabelsDistinct mc.piece ω.1 ω.2)) atTop (nhds 0) := by
  let R_tot : ℕ := ∑ z : Fin mc.m, mc.piece.r z
  let C_pair : ℝ := (((Fintype.card (Fin mc.m) + R_tot) ^ 2 : ℕ) : ℝ)
  have hC_pos : 0 < C_pair := by
    have : 0 < Fintype.card (Fin mc.m) := by simp; have := mc.m_ge_two; omega
    dsimp only [C_pair]; positivity
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hesc := seq.twoStepEscapeSeq
  obtain ⟨j₁, hj₁⟩ := hesc (δ / (2 * C_pair)) (by positivity)
  have hd_tend := seq.d_tendsto
  rw [Filter.tendsto_atTop] at hd_tend
  obtain ⟨j₂, hj₂⟩ := Filter.eventually_atTop.mp (hd_tend (2 * C_pair / (seq.c_lo_lb * δ) + 1))
  refine ⟨max j₁ j₂, fun j hj => ?_⟩
  have h1 : j₁ ≤ j := le_trans (le_max_left _ _) hj
  have h2 : j₂ ≤ j := le_trans (le_max_right _ _) hj
  have hμ_prob : IsProb (kernelBind ((seq.H j).walkLaw mc.piece origin mc.flip) (indepLabelLaw (K j))) :=
    ((seq.H j).walkLaw_isProb mc.piece origin mc.flip).kernelBind
      (fun x => indepLabelLaw_isProb (fun z => hK_prob j z (x z)))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (prob_nonneg hμ_prob.1 _)]
  have hbound := (seq.H j).prob_walk_and_labels_not_distinct_le mc.piece origin mc.flip
    (by positivity) (hj₁ j h1) (K j) (hK_prob j) (hK_supp j)
  have hd_big : 2 * C_pair / (seq.c_lo_lb * δ) < (seq.H j).d := by
    have := hj₂ j h2; linarith
  have hinv_lt : 1 / ((seq.H j).c_lo * (seq.H j).d) < δ / (2 * C_pair) := by
    have hcl_ge := seq.c_lo_ge j
    have hcd : seq.c_lo_lb * (2 * C_pair / (seq.c_lo_lb * δ)) < (seq.H j).c_lo * (seq.H j).d := by
      calc
        seq.c_lo_lb * (2 * C_pair / (seq.c_lo_lb * δ))
            < seq.c_lo_lb * (seq.H j).d := mul_lt_mul_of_pos_left hd_big seq.c_lo_lb_pos
        _ ≤ (seq.H j).c_lo * (seq.H j).d := mul_le_mul_of_nonneg_right hcl_ge (le_of_lt (seq.H j).d_pos)
    have hsimp : seq.c_lo_lb * (2 * C_pair / (seq.c_lo_lb * δ)) = 2 * C_pair / δ := by
      field_simp [ne_of_gt seq.c_lo_lb_pos, ne_of_gt hδ]
    rw [hsimp] at hcd
    rw [div_lt_div_iff₀ (mul_pos (seq.H j).c_lo_pos (seq.H j).d_pos) (by positivity)]
    have hmul : 2 * C_pair < δ * ((seq.H j).c_lo * (seq.H j).d) := by
      rw [div_lt_iff₀ hδ] at hcd
      linarith
    linarith
  calc
    prob (kernelBind ((seq.H j).walkLaw mc.piece origin mc.flip) (indepLabelLaw (K j)))
        (fun ω => ¬WalkAndLabelsDistinct mc.piece ω.1 ω.2)
        ≤ C_pair * (1 / ((seq.H j).c_lo * (seq.H j).d) + δ / (2 * C_pair)) := hbound
    _ < C_pair * (δ / (2 * C_pair) + δ / (2 * C_pair)) :=
        mul_lt_mul_of_pos_left (by linarith) hC_pos
    _ = δ := by field_simp [ne_of_gt hC_pos]; ring

end CollisionBounds

/-! ## §2.3 Registration (`lem:reg`, `powers.tex` lines 297–381) -/

/-! ### §2.3A Boundary Cut Edges and Complementary Components of a Connected Subpiece -/

section BoundaryComponents

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Exterior boundary vertices of a subset `U ⊆ I`: vertices outside `U` with a neighbour in `U`. -/
noncomputable def ConnectedPiece.boundaryExt (P : ConnectedPiece I) (U : Finset I) : Finset I := by
  classical exact Finset.univ.filter (fun y => y ∉ U ∧ ∃ u ∈ U, P.tree.Adj u y)

lemma ConnectedPiece.mem_boundaryExt_iff (P : ConnectedPiece I) {U : Finset I} {y : I} :
    y ∈ P.boundaryExt U ↔ y ∉ U ∧ ∃ u ∈ U, P.tree.Adj u y := by
  classical simp [ConnectedPiece.boundaryExt]

/-- Every exterior boundary vertex of a connected subpiece `U` has a unique neighbour in `U`. -/
theorem ConnectedPiece.existsUnique_boundaryNbr (P : ConnectedPiece I) {U : Finset I}
    (hU : P.IsConnectedSub U) {y : I} (hy : y ∈ P.boundaryExt U) :
    ∃! u : I, u ∈ U ∧ P.tree.Adj u y := by
  rcases (P.mem_boundaryExt_iff.mp hy) with ⟨hy_notU, u₀, hu₀U, hu₀y⟩
  refine ⟨u₀, ⟨hu₀U, hu₀y⟩, ?_⟩
  rintro u₁ ⟨hu₁U, hu₁y⟩
  by_contra hne
  -- Build a path in `U` from `u₁` to `u₀`; lifting to `P.tree` and closing through `y` gives a cycle.
  obtain ⟨q_raw⟩ := hU.2 ⟨u₁, hu₁U⟩ ⟨u₀, hu₀U⟩
  let q := q_raw.bypass
  have hq_path : q.IsPath := q_raw.bypass_isPath
  let emb : P.tree.induce (U : Set I) ↪g P.tree := SimpleGraph.Embedding.induce (U : Set I)
  let qP := q.map emb.toHom
  have hqP_path : qP.IsPath := hq_path.map emb.injective
  have hy_not_qP : y ∉ qP.support := by
    intro hmem
    have hmem' : y ∈ (q.map emb.toHom).support := hmem
    rw [Walk.support_map] at hmem'
    rcases List.mem_map.mp hmem' with ⟨w, _, hw⟩
    exact hy_notU (hw ▸ w.2)
  have hcons_path : (Walk.cons (P.tree.symm.symm _ _ hu₁y) qP).IsPath :=
    Walk.IsPath.cons hqP_path hy_not_qP
  -- Also `Walk.cons (y ~ u₀) nil` is a path from `y` to `u₀` of length 1, distinct from `y ~ u₁ ~ ... ~ u₀`!
  have h1_path : (Walk.cons (P.tree.symm.symm _ _ hu₀y) Walk.nil).IsPath := by
    refine Walk.IsPath.cons Walk.IsPath.nil ?_
    simp only [Walk.support_nil, List.mem_singleton]
    exact (P.tree.ne_of_adj hu₀y).symm
  have heq := (P.isTree.existsUnique_path y u₀).unique hcons_path h1_path
  have h1 : (Walk.cons (P.tree.symm.symm _ _ hu₁y) qP).getVert 1 = u₁ :=
    Walk.getVert_zero qP
  have h2 : (Walk.cons (P.tree.symm.symm _ _ hu₀y) Walk.nil).getVert 1 = u₀ := rfl
  exact hne (h1.symm.trans ((congrArg (fun w => w.getVert 1) heq).trans h2))

/-- The unique neighbour in `U` of an exterior boundary vertex `y ∈ P.boundaryExt U`. -/
noncomputable def ConnectedPiece.boundaryNbr (P : ConnectedPiece I) {U : Finset I}
    (hU : P.IsConnectedSub U) (y : P.boundaryExt U) : U :=
  ⟨(P.existsUnique_boundaryNbr hU y.2).exists.choose,
    (P.existsUnique_boundaryNbr hU y.2).exists.choose_spec.1⟩

lemma ConnectedPiece.boundaryNbr_adj (P : ConnectedPiece I) {U : Finset I}
    (hU : P.IsConnectedSub U) (y : P.boundaryExt U) :
    P.tree.Adj (P.boundaryNbr hU y).1 y.1 :=
  (P.existsUnique_boundaryNbr hU y.2).exists.choose_spec.2

lemma ConnectedPiece.eq_boundaryNbr_of_adj (P : ConnectedPiece I) {U : Finset I}
    (hU : P.IsConnectedSub U) (y : P.boundaryExt U) {u : I} (hu : u ∈ U)
    (hadj : P.tree.Adj u y.1) : u = (P.boundaryNbr hU y).1 :=
  (P.existsUnique_boundaryNbr hU y.2).unique ⟨hu, hadj⟩
    ⟨(P.boundaryNbr hU y).2, P.boundaryNbr_adj hU y⟩

/-- Key exit property of a downward subtree across a single edge `u ~ y`:
the ONLY edge leaving `P.downSubtree u y` is `(y, u)`. -/
lemma ConnectedPiece.adj_downSubtree_exit (P : ConnectedPiece I) {u y w z : I}
    (huy : P.tree.Adj u y) (hw : w ∈ P.downSubtree u y) (hwz : P.tree.Adj w z)
    (hz : z ∉ P.downSubtree u y) : w = y ∧ z = u := by
  rw [P.mem_downSubtree_iff] at hw hz
  have hwy_dist : P.tree.dist u w = 1 + P.tree.dist y w := by
    unfold ConnectedPiece.IsDescendant at hw
    rw [P.dist_adj huy] at hw
    omega
  have hw_ne_u : w ≠ u := by
    intro h; subst h; rw [SimpleGraph.dist_self] at hwy_dist; omega
  -- In a tree, `z ~ w` means either `IsParent u z w` or `IsParent u w z`.
  rcases P.isTree.dist_eq_dist_add_one_of_adj u hwz with hpar | hchild
  · -- `z` is the parent of `w` from `u`.
    have hz_par : z = P.parent u w :=
      P.eq_parent_of_isParent ⟨P.tree.symm.symm _ _ hwz, hpar⟩
    by_cases hwy : w = y
    · subst hwy
      exact ⟨rfl, hz_par.trans (P.parent_of_adj_origin huy)⟩
    · -- Since `w` is a child of `z` from `u`, unique path `u → w` is `(u → z) ++ [w]`.
      -- Since `y ≠ w` and `dist u y + dist y w = dist u w`, the unique path `u → w` visits `y` BEFORE `w`, hence inside `u → z`!
      obtain ⟨p_uz, hp_uz, _⟩ := P.isTree.existsUnique_path u z
      have hlen_uz : p_uz.length = P.tree.dist u z := P.path_length_eq_dist p_uz hp_uz
      have hw_not_uz : w ∉ p_uz.support := by
        intro hmem
        have hle1 := SimpleGraph.dist_le (p_uz.takeUntil w hmem)
        have hle2 := Walk.length_takeUntil_le_length p_uz hmem
        omega
      have hcat_path : (p_uz.concat (P.tree.symm.symm _ _ hwz)).IsPath :=
        Walk.IsPath.concat hp_uz hw_not_uz (P.tree.symm.symm _ _ hwz)
      obtain ⟨p_yw, hp_yw, _⟩ := P.isTree.existsUnique_path y w
      have hlen_yw : p_yw.length = P.tree.dist y w := P.path_length_eq_dist p_yw hp_yw
      have hu_not_yw : u ∉ p_yw.support := by
        intro hmem
        have hle1 := SimpleGraph.dist_le (p_yw.dropUntil u hmem)
        have hle2 := Walk.length_dropUntil_le_length p_yw hmem
        omega
      have hcons_path : (Walk.cons huy p_yw).IsPath := Walk.IsPath.cons hp_yw hu_not_yw
      have heq := (P.isTree.existsUnique_path u w).unique hcat_path hcons_path
      have hy_mem_cons : y ∈ (Walk.cons huy p_yw).support := by
        simp [Walk.start_mem_support p_yw]
      rw [← heq, Walk.support_concat, List.mem_append, List.mem_singleton] at hy_mem_cons
      rcases hy_mem_cons with hy_uz | hwy'
      · have h1 : P.tree.dist u y ≤ (p_uz.takeUntil y hy_uz).length :=
          SimpleGraph.dist_le (p_uz.takeUntil y hy_uz)
        have h2 : P.tree.dist y z ≤ (p_uz.dropUntil y hy_uz).length :=
          SimpleGraph.dist_le (p_uz.dropUntil y hy_uz)
        have hsum : (p_uz.takeUntil y hy_uz).length + (p_uz.dropUntil y hy_uz).length = p_uz.length := by
          rw [← Walk.length_append, Walk.take_spec p_uz hy_uz]
        have htri := P.dist_triangle u y z
        exact False.elim (hz (by unfold ConnectedPiece.IsDescendant; omega))
      · exact False.elim (hwy hwy'.symm)
  · -- `z` is a child of `w`, hence a descendant of `y`, contradicting `hz`.
    have hz_desc : P.IsDescendant u y z :=
      P.isDescendant_trans hw (P.isDescendant_of_isParent ⟨hwz, hchild⟩)
    exact False.elim (hz hz_desc)

/-- Complementary component attached at `y ∈ P.boundaryExt U`. -/
noncomputable def ConnectedPiece.compAt (P : ConnectedPiece I) {U : Finset I}
    (hU : P.IsConnectedSub U) (y : P.boundaryExt U) : Finset I :=
  P.downSubtree (P.boundaryNbr hU y).1 y.1

lemma ConnectedPiece.mem_compAt_self (P : ConnectedPiece I) {U : Finset I}
    (hU : P.IsConnectedSub U) (y : P.boundaryExt U) :
    y.1 ∈ P.compAt hU y :=
  P.self_mem_downSubtree _ _

lemma ConnectedPiece.boundaryNbr_notMem_compAt (P : ConnectedPiece I) {U : Finset I}
    (hU : P.IsConnectedSub U) (y : P.boundaryExt U) :
    (P.boundaryNbr hU y).1 ∉ P.compAt hU y := by
  rw [ConnectedPiece.compAt, P.mem_downSubtree_iff]
  intro hdesc
  unfold ConnectedPiece.IsDescendant at hdesc
  have hadj := P.boundaryNbr_adj hU y
  rw [SimpleGraph.dist_self, P.dist_adj hadj] at hdesc
  omega

lemma ConnectedPiece.compAt_card_lt (P : ConnectedPiece I) {U : Finset I}
    (hU : P.IsConnectedSub U) (y : P.boundaryExt U) :
    (P.compAt hU y).card < Fintype.card I := by
  have hss : P.compAt hU y ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_univ _, fun heq => ?_⟩
    exact P.boundaryNbr_notMem_compAt hU y (heq ▸ Finset.mem_univ _)
  simpa [Finset.card_univ] using Finset.card_lt_card hss

/-- Every `downSubtree u y` across an edge `u ~ y` is a connected subpiece. -/
lemma ConnectedPiece.downSubtree_isConnectedSub (P : ConnectedPiece I) {u y : I}
    (huy : P.tree.Adj u y) : P.IsConnectedSub (P.downSubtree u y) := by
  refine ⟨P.downSubtree_nonempty u y, ?_⟩
  have : Nonempty (P.downSubtree u y) := ⟨⟨y, P.self_mem_downSubtree u y⟩⟩
  -- Every `w ∈ downSubtree u y` is reachable from `y` inside `downSubtree u y` by induction on `dist y w`.
  have hreach_y : ∀ (d : ℕ) (w : I) (hw : w ∈ P.downSubtree u y), P.tree.dist y w = d →
      (P.tree.induce (P.downSubtree u y : Set I)).Reachable ⟨y, P.self_mem_downSubtree u y⟩ ⟨w, hw⟩ := by
    intro d
    induction d with
    | zero =>
      intro w hw h0
      have hwy : y = w := (P.dist_eq_zero_iff y w).mp h0
      subst hwy
      exact SimpleGraph.Reachable.refl _
    | succ d ih =>
      intro w hw hdist
      have hne_y : w ≠ y := by
        intro h; subst h; rw [SimpleGraph.dist_self] at hdist; omega
      have hne_u : w ≠ u := by
        intro h
        have hd := (P.mem_downSubtree_iff u y w).mp hw
        rw [h] at hd
        unfold ConnectedPiece.IsDescendant at hd
        rw [SimpleGraph.dist_self, P.dist_adj huy] at hd
        omega
      let p := P.parent u w
      have hpw : P.tree.Adj p w := P.parent_adj u hne_u
      have hp_mem : p ∈ P.downSubtree u y := by
        by_contra hnot
        have hexit := P.adj_downSubtree_exit huy hw (P.tree.symm.symm _ _ hpw) hnot
        exact hne_y hexit.1
      have hp_dist : P.tree.dist y p = d := by
        have hw_desc := (P.mem_downSubtree_iff u y w).mp hw
        have hp_desc := (P.mem_downSubtree_iff u y p).mp hp_mem
        unfold ConnectedPiece.IsDescendant at hw_desc hp_desc
        have hpar_d := P.dist_parent_add_one u hne_u
        dsimp only [p] at hp_desc ⊢
        omega
      exact (ih p hp_mem hp_dist).trans (SimpleGraph.Adj.reachable hpw)
  refine ⟨fun a b => ?_⟩
  exact (hreach_y _ a.1 a.2 rfl).symm.trans (hreach_y _ b.1 b.2 rfl)

lemma ConnectedPiece.compAt_isConnectedSub (P : ConnectedPiece I) {U : Finset I}
    (hU : P.IsConnectedSub U) (y : P.boundaryExt U) :
    P.IsConnectedSub (P.compAt hU y) :=
  P.downSubtree_isConnectedSub (P.boundaryNbr_adj hU y)

lemma ConnectedPiece.disjoint_compAt_left (P : ConnectedPiece I) {U : Finset I}
    (hU : P.IsConnectedSub U) (y : P.boundaryExt U) :
    Disjoint U (P.compAt hU y) := by
  rw [Finset.disjoint_left]
  intro w hwU hwC
  -- Walk in `U` from `w` to `boundaryNbr y`; since `w ∈ compAt y` and `boundaryNbr y ∉ compAt y`,
  -- the walk must exit `compAt y` along an edge `(a, b)` inside `U`, which by `adj_downSubtree_exit` forces `a = y ∈ U`!
  obtain ⟨q⟩ := hU.2 ⟨w, hwU⟩ (P.boundaryNbr hU y)
  have hex : ∀ {a b : U} (p : (P.tree.induce (U : Set I)).Walk a b),
      a.1 ∈ P.compAt hU y → b.1 ∉ P.compAt hU y → ∃ z : U, z.1 = y.1 := by
    intro a b p
    induction p with
    | nil => intro ha hb; exact False.elim (hb ha)
    | @cons a c b hac rest ih =>
      intro ha hb
      by_cases hc : c.1 ∈ P.compAt hU y
      · exact ih hc hb
      · have hexit := P.adj_downSubtree_exit (P.boundaryNbr_adj hU y) ha hac hc
        exact ⟨a, hexit.1⟩
  obtain ⟨z, hz⟩ := hex q hwC (P.boundaryNbr_notMem_compAt hU y)
  exact (P.mem_boundaryExt_iff.mp y.2).1 (hz ▸ z.2)

lemma ConnectedPiece.disjoint_compAt (P : ConnectedPiece I) {U : Finset I}
    (hU : P.IsConnectedSub U) {y₁ y₂ : P.boundaryExt U} (hne : y₁ ≠ y₂) :
    Disjoint (P.compAt hU y₁) (P.compAt hU y₂) := by
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  -- Walk inside `compAt y₁` from `w` to `y₁`; if `y₁ ∉ compAt y₂` we exit `compAt y₂` along `(y₂, u₂)` inside `compAt y₁`,
  -- giving `u₂ ∈ compAt y₁`, contradicting `disjoint_compAt_left`! And if `y₁ ∈ compAt y₂`, edge `(y₁, u₁)` exits `compAt y₂`!
  by_cases hy1 : y₁.1 ∈ P.compAt hU y₂
  · have hu1_not : (P.boundaryNbr hU y₁).1 ∉ P.compAt hU y₂ :=
      Finset.disjoint_left.mp (P.disjoint_compAt_left hU y₂) (P.boundaryNbr hU y₁).2
    have hexit := P.adj_downSubtree_exit (P.boundaryNbr_adj hU y₂) hy1
      (P.tree.symm.symm _ _ (P.boundaryNbr_adj hU y₁)) hu1_not
    exact hne (Subtype.ext hexit.1)
  · obtain ⟨q⟩ := (P.compAt_isConnectedSub hU y₁).2 ⟨w, hw1⟩ ⟨y₁.1, P.mem_compAt_self hU y₁⟩
    have hex : ∀ {a b : P.compAt hU y₁} (p : (P.tree.induce (P.compAt hU y₁ : Set I)).Walk a b),
        a.1 ∈ P.compAt hU y₂ → b.1 ∉ P.compAt hU y₂ →
        ∃ c : P.compAt hU y₁, c.1 = (P.boundaryNbr hU y₂).1 := by
      intro a b p
      induction p with
      | nil => intro ha hb; exact False.elim (hb ha)
      | @cons a c b hac rest ih =>
        intro ha hb
        by_cases hc : c.1 ∈ P.compAt hU y₂
        · exact ih hc hb
        · have hexit := P.adj_downSubtree_exit (P.boundaryNbr_adj hU y₂) ha hac hc
          exact ⟨c, hexit.2⟩
    obtain ⟨c, hc⟩ := hex q hw2 hy1
    exact Finset.disjoint_left.mp (P.disjoint_compAt_left hU y₁) (P.boundaryNbr hU y₂).2 (hc ▸ c.2)

lemma ConnectedPiece.exists_compAt_of_notMem (P : ConnectedPiece I) {U : Finset I}
    (hU : P.IsConnectedSub U) {w : I} (hw : w ∉ U) :
    ∃ y : P.boundaryExt U, w ∈ P.compAt hU y := by
  obtain ⟨u₀, hu₀U⟩ := hU.1
  obtain ⟨p, hp_path, _⟩ := P.isTree.existsUnique_path u₀ w
  -- Walk backwards from `w` along `p` (or induct on `p`) to find the last edge `(u, y)` leaving `U`.
  have hwalk : ∀ {a b : I} (q : P.tree.Walk a b), q.IsPath → a ∈ U → b ∉ U →
      ∃ y : P.boundaryExt U, b ∈ P.compAt hU y := by
    intro a b q
    induction q with
    | nil => intro _ ha hb; exact False.elim (hb ha)
    | @cons a c b hac rest ih =>
      intro hpath ha hb
      by_cases hcU : c ∈ U
      · exact ih hpath.of_cons hcU hb
      · -- `a ∈ U`, `c ∉ U`, `a ~ c`: so `c ∈ boundaryExt U`, `boundaryNbr c = a`, and `b ∈ downSubtree a c`!
        have hc_ext : c ∈ P.boundaryExt U := P.mem_boundaryExt_iff.mpr ⟨hcU, a, ha, hac⟩
        let y : P.boundaryExt U := ⟨c, hc_ext⟩
        have hnbr : (P.boundaryNbr hU y).1 = a := (P.eq_boundaryNbr_of_adj hU y ha hac).symm
        refine ⟨y, ?_⟩
        rw [ConnectedPiece.compAt, hnbr, P.mem_downSubtree_iff]
        change P.tree.dist a c + P.tree.dist c b = P.tree.dist a b
        have hlen1 := P.path_length_eq_dist (Walk.cons hac rest) hpath
        have hlen2 := P.path_length_eq_dist rest hpath.of_cons
        simp only [Walk.length_cons] at hlen1
        rw [P.dist_adj hac]
        omega
  exact hwalk p hp_path hu₀U hw

/-- Some position of `U` has at least two neighbours in `I \ U` (`powers.tex`, Lemma 4). -/
noncomputable def ConnectedPiece.HasTwoExtNbrs (P : ConnectedPiece I) (U : Finset I) : Prop := by
  classical exact ∃ u ∈ U, 2 ≤ ((Finset.univ \ U).filter (fun y => P.tree.Adj u y)).card

lemma ConnectedPiece.ne_univ_of_hasTwoExtNbrs (P : ConnectedPiece I) {U : Finset I}
    (h : P.HasTwoExtNbrs U) : U ≠ Finset.univ := by
  classical
  intro heq
  subst heq
  rcases h with ⟨u, _, hcard⟩
  simp at hcard

lemma ConnectedPiece.boundaryNbr_injective_of_not_hasTwoExtNbrs (P : ConnectedPiece I)
    {U : Finset I} (hU : P.IsConnectedSub U) (hnot : ¬P.HasTwoExtNbrs U) :
    Function.Injective (P.boundaryNbr hU) := by
  classical
  intro y₁ y₂ heq
  by_contra hne
  apply hnot
  let u := (P.boundaryNbr hU y₁).1
  refine ⟨u, (P.boundaryNbr hU y₁).2, ?_⟩
  have h1 : y₁.1 ∈ (Finset.univ \ U).filter (fun y => P.tree.Adj u y) := by
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact ⟨(P.mem_boundaryExt_iff.mp y₁.2).1, P.boundaryNbr_adj hU y₁⟩
  have h2 : y₂.1 ∈ (Finset.univ \ U).filter (fun y => P.tree.Adj u y) := by
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    refine ⟨(P.mem_boundaryExt_iff.mp y₂.2).1, ?_⟩
    have hadj2 := P.boundaryNbr_adj hU y₂
    rwa [← heq] at hadj2
  have hpair : ({y₁.1, y₂.1} : Finset I) ⊆ (Finset.univ \ U).filter (fun y => P.tree.Adj u y) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact h1
    · rw [Finset.mem_singleton.mp hx']; exact h2
  have hne' : y₁.1 ≠ y₂.1 := fun h => hne (Subtype.ext h)
  calc
    2 = ({y₁.1, y₂.1} : Finset I).card := (Finset.card_pair hne').symm
    _ ≤ ((Finset.univ \ U).filter (fun y => P.tree.Adj u y)).card := Finset.card_le_card hpair

lemma ConnectedPiece.not_hasTwoExtNbrs_singleton_of_isPendant (P : ConnectedPiece I)
    {v : I} (hv : P.IsPendant v) : ¬P.HasTwoExtNbrs ({v} : Finset I) := by
  classical
  rintro ⟨u, hu, hcard⟩
  rw [Finset.mem_singleton] at hu
  rcases hu with rfl
  have hsub : ((Finset.univ \ ({u} : Finset I)).filter (fun y => P.tree.Adj u y)) ⊆
      P.tree.neighborFinset u := by
    intro y hy
    rw [SimpleGraph.mem_neighborFinset]
    exact (Finset.mem_filter.mp hy).2
  have hle : ((Finset.univ \ ({u} : Finset I)).filter (fun y => P.tree.Adj u y)).card ≤
      P.tree.degree u := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_le_card hsub
  have hv' : P.tree.degree u ≤ 1 := by
    unfold ConnectedPiece.IsPendant at hv
    convert hv
  omega

end BoundaryComponents

/-! ### §2.3B Realisations, Rich Records, `regLaw`, and the Full-Tree Case -/

section RealisationsAndRegLaw

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A realisation of a connected subpiece `U` in `G` with fixed labels `f` and exterior boundary
values `t` (`powers.tex`, lines 311–312): injective, class-preserving, respecting all interior,
label, and cut edges, and avoiding `f` and `t`. -/
def IsRealisation {n : ℕ} (G : BipartiteHost n) (P : ConnectedPiece I)
    (U : Finset I) (hU : P.IsConnectedSub U) (flip : Bool)
    (f : ∀ z : U, Fin (P.r z.1) → Fin n) (t : P.boundaryExt U → Fin n)
    (φ : U → Fin n) : Prop :=
  Function.Injective φ ∧
  (∀ z : U, G.side (φ z) = xor (P.isA z.1) flip) ∧
  (∀ z₁ z₂ : U, P.tree.Adj z₁.1 z₂.1 → G.graph.Adj (φ z₁) (φ z₂)) ∧
  (∀ (z : U) (i : Fin (P.r z.1)), G.graph.Adj (φ z) (f z i)) ∧
  (∀ y : P.boundaryExt U, G.graph.Adj (φ (P.boundaryNbr hU y)) (t y)) ∧
  (∀ (z₁ z₂ : U) (i : Fin (P.r z₂.1)), φ z₁ ≠ f z₂ i) ∧
  (∀ (z : U) (y : P.boundaryExt U), φ z ≠ t y)

/-- Existence of `R` pairwise interior-disjoint realisations of `U` in `G` with `(f, t)` fixed. -/
def HasDisjointRealisations {n : ℕ} (G : BipartiteHost n) (P : ConnectedPiece I)
    (U : Finset I) (hU : P.IsConnectedSub U) (flip : Bool)
    (f : ∀ z : U, Fin (P.r z.1) → Fin n) (t : P.boundaryExt U → Fin n) (R : ℕ) : Prop :=
  ∃ Φ : Fin R → (U → Fin n),
    (∀ r, IsRealisation G P U hU flip f t (Φ r)) ∧
    (∀ r₁ r₂ : Fin R, r₁ ≠ r₂ → ∀ z₁ z₂ : U, Φ r₁ z₁ ≠ Φ r₂ z₂)

/-- Pairwise distinctness of all labels `f` and exterior boundary values `t`. -/
def DistinctRecord {n : ℕ} (P : ConnectedPiece I) (U : Finset I)
    (f : ∀ z : U, Fin (P.r z.1) → Fin n) (t : P.boundaryExt U → Fin n) : Prop :=
  (∀ z : U, Function.Injective (f z)) ∧
  (∀ z₁ z₂ : U, ∀ (i₁ : Fin (P.r z₁.1)) (i₂ : Fin (P.r z₂.1)), z₁ ≠ z₂ → f z₁ i₁ ≠ f z₂ i₂) ∧
  Function.Injective t ∧
  (∀ (z : U) (i : Fin (P.r z.1)) (y : P.boundaryExt U), f z i ≠ t y)

/-- Pairwise distinctness of interior images `xU`, labels `f`, and exterior boundary values `t`. -/
def DistinctInnerAndExt {n : ℕ} (P : ConnectedPiece I) (U : Finset I)
    (xU : U → Fin n) (f : ∀ z : U, Fin (P.r z.1) → Fin n)
    (t : P.boundaryExt U → Fin n) : Prop :=
  Function.Injective xU ∧
  DistinctRecord P U f t ∧
  (∀ (z₁ z₂ : U) (i : Fin (P.r z₂.1)), xU z₁ ≠ f z₂ i) ∧
  (∀ (z : U) (y : P.boundaryExt U), xU z ≠ t y)

/-- The registration experiment law on `(xU, f, t)`: given inner data `(xU, f) ~ μ_in`,
each exterior boundary vertex `y ∈ P.boundaryExt U` takes an independent fresh `H`-step from
`xU (boundaryNbr y)`. -/
noncomputable def PrunedHost.regLaw {n : ℕ} (H : PrunedHost n) (P : ConnectedPiece I)
    (U : Finset I) (hU : P.IsConnectedSub U)
    (μ_in : ((U → Fin n) × (∀ z : U, Fin (P.r z.1) → Fin n)) → ℝ) :
    ((U → Fin n) × (∀ z : U, Fin (P.r z.1) → Fin n) × (P.boundaryExt U → Fin n)) → ℝ :=
  fun ω => μ_in (ω.1, ω.2.1) *
    ∏ y : P.boundaryExt U, H.transP (ω.1 (P.boundaryNbr hU y)) (ω.2.2 y)

lemma PrunedHost.regLaw_nonneg {n : ℕ} (H : PrunedHost n) (P : ConnectedPiece I)
    (U : Finset I) (hU : P.IsConnectedSub U)
    {μ_in : ((U → Fin n) × (∀ z : U, Fin (P.r z.1) → Fin n)) → ℝ}
    (hμ : ∀ p, 0 ≤ μ_in p)
    (ω : (U → Fin n) × (∀ z : U, Fin (P.r z.1) → Fin n) × (P.boundaryExt U → Fin n)) :
    0 ≤ H.regLaw P U hU μ_in ω :=
  mul_nonneg (hμ _) (Finset.prod_nonneg fun _ _ => H.transP_nonneg _ _)

lemma PrunedHost.regLaw_isProb_of_marg {n : ℕ} (H : PrunedHost n) (P : ConnectedPiece I)
    (U : Finset I) (hU : P.IsConnectedSub U) (flip : Bool)
    {μ_in : ((U → Fin n) × (∀ z : U, Fin (P.r z.1) → Fin n)) → ℝ}
    (hμ_prob : IsProb μ_in) {C_marg : ℝ}
    (hμ_marg : ∀ (u : U) (a : Fin n),
      marginal μ_in (fun p => p.1 u) a ≤ C_marg * H.nuClass (xor (P.isA u.1) flip) a) :
    IsProb (H.regLaw P U hU μ_in) := by
  refine ⟨H.regLaw_nonneg P U hU hμ_prob.1, ?_⟩
  let e : ((U → Fin n) × (∀ z : U, Fin (P.r z.1) → Fin n) × (P.boundaryExt U → Fin n)) ≃
      ((U → Fin n) × (∀ z : U, Fin (P.r z.1) → Fin n)) × (P.boundaryExt U → Fin n) :=
    (Equiv.prodAssoc _ _ _).symm
  rw [← Fintype.sum_equiv e.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
  have hinner : ∀ p : (U → Fin n) × (∀ z : U, Fin (P.r z.1) → Fin n),
      ∑ t : P.boundaryExt U → Fin n, H.regLaw P U hU μ_in (e.symm (p, t)) = μ_in p := by
    intro p
    change ∑ t : P.boundaryExt U → Fin n,
      μ_in p * ∏ y : P.boundaryExt U, H.transP (p.1 (P.boundaryNbr hU y)) (t y) = μ_in p
    rw [← Finset.mul_sum]
    by_cases hp0 : μ_in p = 0
    · rw [hp0, zero_mul]
    · have hp_pos : 0 < μ_in p := lt_of_le_of_ne (hμ_prob.1 p) (Ne.symm hp0)
      have hprod1 : ∑ t : P.boundaryExt U → Fin n,
          ∏ y : P.boundaryExt U, H.transP (p.1 (P.boundaryNbr hU y)) (t y) = 1 := by
        rw [← Fintype.prod_sum (fun (y : P.boundaryExt U) (v : Fin n) =>
          H.transP (p.1 (P.boundaryNbr hU y)) v)]
        refine Finset.prod_eq_one fun y _ => ?_
        have hmarg_pos : 0 < marginal μ_in (fun q => q.1 (P.boundaryNbr hU y)) (p.1 (P.boundaryNbr hU y)) := by
          unfold marginal
          have hterm : μ_in p ≤ ∑ q : (U → Fin n) × (∀ z : U, Fin (P.r z.1) → Fin n),
              if q.1 (P.boundaryNbr hU y) = p.1 (P.boundaryNbr hU y) then μ_in q else 0 := by
            have h1 := Finset.single_le_sum
              (f := fun q : (U → Fin n) × (∀ z : U, Fin (P.r z.1) → Fin n) =>
                if q.1 (P.boundaryNbr hU y) = p.1 (P.boundaryNbr hU y) then μ_in q else 0)
              (fun q _ => by split_ifs; exact hμ_prob.1 q; exact le_rfl) (Finset.mem_univ p)
            simpa using h1
          refine lt_of_lt_of_le hp_pos (le_trans hterm (le_of_eq ?_))
          refine Finset.sum_congr rfl fun q _ => ?_
          by_cases h : q.1 (P.boundaryNbr hU y) = p.1 (P.boundaryNbr hU y) <;> simp [h]
        have hnu_pos : 0 < H.nuClass (xor (P.isA (P.boundaryNbr hU y).1) flip) (p.1 (P.boundaryNbr hU y)) := by
          by_contra h0
          have h0' : H.nuClass (xor (P.isA (P.boundaryNbr hU y).1) flip) (p.1 (P.boundaryNbr hU y)) = 0 :=
            le_antisymm (not_lt.mp h0) (H.nuClass_nonneg _ _)
          have hle := hμ_marg (P.boundaryNbr hU y) (p.1 (P.boundaryNbr hU y))
          rw [h0', mul_zero] at hle
          linarith
        have hdeg_pos : 0 < H.degH (p.1 (P.boundaryNbr hU y)) := by
          by_contra h0
          have h0' : H.degH (p.1 (P.boundaryNbr hU y)) = 0 := by omega
          unfold PrunedHost.nuClass PrunedHost.nu at hnu_pos
          simp [h0'] at hnu_pos
        exact (H.transP_isProb_of_degH_pos hdeg_pos).2
      rw [hprod1, mul_one]
  simp_rw [hinner]
  exact hμ_prob.2

/-- If `U = Finset.univ`, `k` pairwise interior-disjoint realisations with distinct labels `f`
immediately yield a prescribed copy of `P.piecePower k` in `G`. -/
lemma hasPrescribedCopy_of_disjointRealisations_univ {n k : ℕ} (hk_pos : 0 < k)
    (G : BipartiteHost n) (P : ConnectedPiece I) (hU : P.IsConnectedSub Finset.univ) (flip : Bool)
    {f : ∀ z : (Finset.univ : Finset I), Fin (P.r z.1) → Fin n}
    {t : P.boundaryExt Finset.univ → Fin n}
    (hf_inj : ∀ z : (Finset.univ : Finset I), Function.Injective (f z))
    (hf_disj : ∀ z₁ z₂ : (Finset.univ : Finset I),
      ∀ (i₁ : Fin (P.r z₁.1)) (i₂ : Fin (P.r z₂.1)), z₁ ≠ z₂ → f z₁ i₁ ≠ f z₂ i₂)
    {R : ℕ} (hkR : k ≤ R)
    (hR : HasDisjointRealisations G P Finset.univ hU flip f t R) :
    HasPrescribedCopy G (P.piecePower k) flip := by
  rcases hR with ⟨Φ, hΦ_real, hΦ_disj⟩
  let gFun : P.PiecePowerVertex k → Fin n
    | Sum.inl ⟨z, i⟩ => f ⟨z, Finset.mem_univ z⟩ i
    | Sum.inr (a, z) => Φ ⟨a.1, lt_of_lt_of_le a.2 hkR⟩ ⟨z, Finset.mem_univ z⟩
  have hhom : ∀ u v, (P.piecePower k).graph.Adj u v → G.graph.Adj (gFun u) (gFun v) := by
    intro u v hadj
    cases u with
    | inl r₁ =>
      cases v with
      | inl r₂ => exact False.elim hadj
      | inr az =>
        rcases r₁ with ⟨z₁, i₁⟩; rcases az with ⟨a, z₂⟩
        have hz : z₁ = z₂ := hadj
        subst hz
        exact G.graph.symm.symm _ _ ((hΦ_real ⟨a.1, lt_of_lt_of_le a.2 hkR⟩).2.2.2.1 ⟨z₁, Finset.mem_univ _⟩ i₁)
    | inr az =>
      cases v with
      | inl r₂ =>
        rcases az with ⟨a, z₁⟩; rcases r₂ with ⟨z₂, i₂⟩
        have hz : z₁ = z₂ := hadj
        subst hz
        exact (hΦ_real ⟨a.1, lt_of_lt_of_le a.2 hkR⟩).2.2.2.1 ⟨z₁, Finset.mem_univ _⟩ i₂
      | inr bw =>
        rcases az with ⟨a, z₁⟩; rcases bw with ⟨b, z₂⟩
        rcases hadj with ⟨rfl, ht⟩
        exact (hΦ_real ⟨a.1, lt_of_lt_of_le a.2 hkR⟩).2.2.1 ⟨z₁, Finset.mem_univ _⟩ ⟨z₂, Finset.mem_univ _⟩ ht
  have hinj : Function.Injective gFun := by
    intro u v heq
    cases u with
    | inl r₁ =>
      cases v with
      | inl r₂ =>
        rcases r₁ with ⟨z₁, i₁⟩; rcases r₂ with ⟨z₂, i₂⟩
        by_cases hz : z₁ = z₂
        · subst hz
          have hi := hf_inj ⟨z₁, Finset.mem_univ _⟩ heq
          subst hi; rfl
        · exact False.elim (hf_disj ⟨z₁, Finset.mem_univ _⟩ ⟨z₂, Finset.mem_univ _⟩ i₁ i₂
            (fun h => hz (congrArg Subtype.val h)) heq)
      | inr az =>
        rcases r₁ with ⟨z₁, i₁⟩; rcases az with ⟨a, z₂⟩
        exact False.elim ((hΦ_real ⟨a.1, lt_of_lt_of_le a.2 hkR⟩).2.2.2.2.2.1
          ⟨z₂, Finset.mem_univ _⟩ ⟨z₁, Finset.mem_univ _⟩ i₁ heq.symm)
    | inr az =>
      cases v with
      | inl r₂ =>
        rcases az with ⟨a, z₁⟩; rcases r₂ with ⟨z₂, i₂⟩
        exact False.elim ((hΦ_real ⟨a.1, lt_of_lt_of_le a.2 hkR⟩).2.2.2.2.2.1
          ⟨z₁, Finset.mem_univ _⟩ ⟨z₂, Finset.mem_univ _⟩ i₂ heq)
      | inr bw =>
        rcases az with ⟨a, z₁⟩; rcases bw with ⟨b, z₂⟩
        by_cases hab : a = b
        · subst hab
          have hz := congrArg Subtype.val ((hΦ_real ⟨a.1, lt_of_lt_of_le a.2 hkR⟩).1 heq)
          subst hz; rfl
        · have hne : (⟨a.1, lt_of_lt_of_le a.2 hkR⟩ : Fin R) ≠ ⟨b.1, lt_of_lt_of_le b.2 hkR⟩ :=
            fun h => hab (Fin.ext (Fin.mk.inj h))
          exact False.elim (hΦ_disj _ _ hne ⟨z₁, Finset.mem_univ _⟩ ⟨z₂, Finset.mem_univ _⟩ heq)
  have hside : ∀ v, G.side (gFun v) = xor ((P.piecePower k).side v) flip := by
    intro v
    cases v with
    | inl r₁ =>
      rcases r₁ with ⟨z, i⟩
      have hreal := hΦ_real ⟨0, lt_of_lt_of_le hk_pos hkR⟩
      have hadj := hreal.2.2.2.1 ⟨z, Finset.mem_univ _⟩ i
      have hne := G.proper hadj
      have hxz := hreal.2.1 ⟨z, Finset.mem_univ _⟩
      change G.side (f ⟨z, Finset.mem_univ z⟩ i) = xor (!P.isA z) flip
      cases flip <;> cases h1 : P.isA z <;> cases h2 : G.side (f ⟨z, Finset.mem_univ z⟩ i) <;> simp_all
    | inr az =>
      rcases az with ⟨a, z⟩
      exact (hΦ_real ⟨a.1, lt_of_lt_of_le a.2 hkR⟩).2.1 ⟨z, Finset.mem_univ _⟩
  exact ⟨⟨gFun, fun hadj => hhom _ _ hadj⟩, hinj, hside⟩

end RealisationsAndRegLaw

/-! ### §2.3C Component Registers and Maximal Register Unregistered Edge Bound -/

section ComponentRegisters

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Conflict-graph independent `1/2`-marking helper (`powers.tex`, lines 344–347):
if `G_cand` has no edges in `Conf` and every `G_cand`-active vertex has `Conf`-degree `≤ D`,
there exists a `Conf`-independent set `I_ind` spanning at least `2^(-(2 + 2D)) * e(G_cand)` edges. -/
private lemma exists_indep_subset_many_edges {n D : ℕ}
    (G_cand Conf : SimpleGraph (Fin n))
    (hdisj : ∀ u v, G_cand.Adj u v → ¬Conf.Adj u v)
    (hdeg : ∀ v, (∃ w, G_cand.Adj v w) → (by classical exact Conf.degree v) ≤ D) :
    ∃ I_ind : Finset (Fin n),
      (∀ u ∈ I_ind, ∀ v ∈ I_ind, ¬Conf.Adj u v) ∧
      edgeCount G_cand ≤ 2 ^ (2 + 2 * D) * edgeCount (G_cand.induce (I_ind : Set (Fin n))) := by
  classical
  let Keep : (Fin n → Bool) → Finset (Fin n) := fun m =>
    Finset.univ.filter (fun v => m v = true ∧ ∀ w : Fin n, Conf.Adj v w → m w = false)
  have hKeep_indep : ∀ (m : Fin n → Bool) (u v : Fin n), u ∈ Keep m → v ∈ Keep m → ¬Conf.Adj u v := by
    intro m u v hu hv hadj
    have h1 := (Finset.mem_filter.mp hu).2.2 v hadj
    have h2 := (Finset.mem_filter.mp hv).2.1
    rw [h1] at h2; cases h2
  have hper_e : ∀ e ∈ G_cand.edgeFinset,
      2 ^ n ≤ 2 ^ (2 + 2 * D) * (Finset.univ.filter (fun m : Fin n → Bool => ∀ w ∈ e, w ∈ Keep m)).card := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset] at he
      have huv : G_cand.Adj u v := he
      let T_e : Finset (Fin n) := {u, v}
      let F_e : Finset (Fin n) := Conf.neighborFinset u ∪ Conf.neighborFinset v
      have hTF_disj : Disjoint T_e F_e := by
        rw [Finset.disjoint_left]
        intro x hxT hxF
        rcases Finset.mem_union.mp hxF with hxu | hxv
        · rw [SimpleGraph.mem_neighborFinset] at hxu
          rcases Finset.mem_insert.mp hxT with hxu' | hxT'
          · rw [hxu'] at hxu; exact Conf.loopless.irrefl _ hxu
          · rw [Finset.mem_singleton.mp hxT'] at hxu
            exact hdisj u v huv hxu
        · rw [SimpleGraph.mem_neighborFinset] at hxv
          rcases Finset.mem_insert.mp hxT with hxu' | hxT'
          · rw [hxu'] at hxv; exact hdisj u v huv (Conf.symm.symm _ _ hxv)
          · rw [Finset.mem_singleton.mp hxT'] at hxv
            exact Conf.loopless.irrefl _ hxv
      have hdu : Conf.degree u ≤ D := by convert hdeg u ⟨v, huv⟩
      have hdv : Conf.degree v ≤ D := by convert hdeg v ⟨u, G_cand.symm.symm _ _ huv⟩
      have hTF_card : T_e.card + F_e.card ≤ 2 + 2 * D := by
        have h1 : T_e.card ≤ 2 := Finset.card_le_two
        have h2 : F_e.card ≤ (Conf.neighborFinset u).card + (Conf.neighborFinset v).card :=
          Finset.card_union_le _ _
        rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at h2
        omega
      let M_e := Finset.univ.filter (fun m : Fin n → Bool =>
        (∀ x ∈ T_e, m x = true) ∧ (∀ x ∈ F_e, m x = false))
      have hMe_eq : M_e.card * 2 ^ (T_e.card + F_e.card) = 2 ^ n := by
        have h := card_markings_fixing T_e F_e hTF_disj
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
        convert h using 2
        congr 1; ext m; simp [M_e]
      have hMe_sub : M_e ⊆ Finset.univ.filter (fun m : Fin n → Bool => ∀ w ∈ s(u, v), w ∈ Keep m) := by
        intro m hm
        rcases (Finset.mem_filter.mp hm).2 with ⟨hmT, hmF⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hw => ?_⟩
        rcases Sym2.mem_iff.mp hw with hwu | hwv
        · rw [hwu]
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hmT u (Finset.mem_insert_self u _), fun z hcz => ?_⟩
          exact hmF z (Finset.mem_union_left _ ((SimpleGraph.mem_neighborFinset Conf u z).mpr hcz))
        · rw [hwv]
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hmT v (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)), fun z hcz => ?_⟩
          exact hmF z (Finset.mem_union_right _ ((SimpleGraph.mem_neighborFinset Conf v z).mpr hcz))
      calc
        2 ^ n = M_e.card * 2 ^ (T_e.card + F_e.card) := hMe_eq.symm
        _ = 2 ^ (T_e.card + F_e.card) * M_e.card := mul_comm _ _
        _ ≤ 2 ^ (2 + 2 * D) * (Finset.univ.filter (fun m : Fin n → Bool => ∀ w ∈ s(u, v), w ∈ Keep m)).card :=
              Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hTF_card) (Finset.card_le_card hMe_sub)
  have hdouble : edgeCount G_cand * 2 ^ n ≤
      2 ^ (2 + 2 * D) * ∑ m : Fin n → Bool, edgeCount (G_cand.induce (Keep m : Set (Fin n))) := by
    rw [edgeCount_eq_card_edgeFinset]
    calc
      G_cand.edgeFinset.card * 2 ^ n
          = ∑ _e ∈ G_cand.edgeFinset, 2 ^ n := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ e ∈ G_cand.edgeFinset,
            2 ^ (2 + 2 * D) * (Finset.univ.filter (fun m : Fin n → Bool => ∀ w ∈ e, w ∈ Keep m)).card :=
              Finset.sum_le_sum hper_e
      _ = 2 ^ (2 + 2 * D) * ∑ e ∈ G_cand.edgeFinset,
            (Finset.univ.filter (fun m : Fin n → Bool => ∀ w ∈ e, w ∈ Keep m)).card :=
              (Finset.mul_sum _ _ _).symm
      _ = 2 ^ (2 + 2 * D) * ∑ m : Fin n → Bool,
            (G_cand.edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ Keep m)).card := by
              congr 1; simp_rw [Finset.card_filter]; exact Finset.sum_comm
      _ = 2 ^ (2 + 2 * D) * ∑ m : Fin n → Bool, edgeCount (G_cand.induce (Keep m : Set (Fin n))) := by
              congr 1
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [edgeCount_induce_eq_card_filter]
              congr 1; ext e; simp
  have hne : (Finset.univ : Finset (Fin n → Bool)).Nonempty := ⟨fun _ => false, Finset.mem_univ _⟩
  obtain ⟨m₀, _, hm₀_max⟩ := Finset.exists_max_image Finset.univ
    (fun m : Fin n → Bool => edgeCount (G_cand.induce (Keep m : Set (Fin n)))) hne
  have hsum_le : ∑ m : Fin n → Bool, edgeCount (G_cand.induce (Keep m : Set (Fin n))) ≤
      2 ^ n * edgeCount (G_cand.induce (Keep m₀ : Set (Fin n))) := by
    calc
      ∑ m : Fin n → Bool, edgeCount (G_cand.induce (Keep m : Set (Fin n)))
          ≤ ∑ _m : Fin n → Bool, edgeCount (G_cand.induce (Keep m₀ : Set (Fin n))) :=
            Finset.sum_le_sum fun m _ => hm₀_max m (Finset.mem_univ m)
      _ = (Finset.univ : Finset (Fin n → Bool)).card *
            edgeCount (G_cand.induce (Keep m₀ : Set (Fin n))) := by
            rw [Finset.sum_const, smul_eq_mul]
      _ = 2 ^ n * edgeCount (G_cand.induce (Keep m₀ : Set (Fin n))) := by
            rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hmul : edgeCount G_cand * 2 ^ n ≤
      (2 ^ (2 + 2 * D) * edgeCount (G_cand.induce (Keep m₀ : Set (Fin n)))) * 2 ^ n := by
    calc
      edgeCount G_cand * 2 ^ n
          ≤ 2 ^ (2 + 2 * D) * (2 ^ n * edgeCount (G_cand.induce (Keep m₀ : Set (Fin n)))) :=
            le_trans hdouble (Nat.mul_le_mul_left _ hsum_le)
      _ = (2 ^ (2 + 2 * D) * edgeCount (G_cand.induce (Keep m₀ : Set (Fin n)))) * 2 ^ n := by ring
  exact ⟨Keep m₀, fun u hu v hv => hKeep_indep m₀ u v hu hv, Nat.le_of_mul_le_mul_right hmul (by positivity)⟩

/-- A registered group of `K` copies of a connected subpiece `C` in `H.subH` with prescribed
orientation `flip` (`powers.tex`, lines 331–336). Represented as a subtype of vertex maps so
`Fintype` and `DecidableEq` are inherited cleanly. -/
def RegGroup {n : ℕ} (H : PrunedHost n) (P : ConnectedPiece I)
    (C : Finset I) (hC : P.IsConnectedSub C) (K : ℕ) (flip : Bool) : Type _ :=
  { f : (P.restrictSub C hC).PiecePowerVertex K → Fin n //
    (∀ u v, ((P.restrictSub C hC).piecePower K).graph.Adj u v → H.subH.Adj (f u) (f v)) ∧
    Function.Injective f ∧
    ∀ v, H.hostG.side (f v) = xor (((P.restrictSub C hC).piecePower K).side v) flip }

noncomputable instance RegGroup.instFintype {n : ℕ} (H : PrunedHost n) (P : ConnectedPiece I)
    (C : Finset I) (hC : P.IsConnectedSub C) (K : ℕ) (flip : Bool) :
    Fintype (RegGroup H P C hC K flip) := by
  unfold RegGroup
  classical exact inferInstance

/-- Reference root leaf `(y, 0)` of a boundary vertex `y ∈ C` inside `P.restrictSub C hC`. -/
def refRootOf (P : ConnectedPiece I) {C : Finset I} (hC : P.IsConnectedSub C) (y : C) :
    Σ z : C, Fin ((P.restrictSub C hC).r z) :=
  ⟨y, ⟨0, P.r_pos y.1⟩⟩

namespace RegGroup

variable {n : ℕ} {H : PrunedHost n} {P : ConnectedPiece I}
  {C : Finset I} {hC : P.IsConnectedSub C} {K : ℕ} {flip : Bool}

/-- Reference root image `x` of a registered group `g`. -/
def refImg (y : C) (g : RegGroup H P C hC K flip) : Fin n :=
  g.1 (Sum.inl (refRootOf P hC y))

/-- Image of `y` in copy `m : Fin K` of a registered group `g`. -/
def memberY (y : C) (g : RegGroup H P C hC K flip) (m : Fin K) : Fin n :=
  g.1 (Sum.inr (m, y))

/-- Nonreference root images of a registered group `g`. -/
noncomputable def nonrefRoots (y : C) (g : RegGroup H P C hC K flip) : Finset (Fin n) := by
  classical exact (Finset.univ.erase (refRootOf P hC y)).image (fun r => g.1 (Sum.inl r))

/-- Interior vertex set of copy `m : Fin K` of a registered group `g`. -/
noncomputable def memberInterior (g : RegGroup H P C hC K flip) (m : Fin K) : Finset (Fin n) := by
  classical exact Finset.univ.image (fun z : C => g.1 (Sum.inr (m, z)))

/-- The `K` edges of `H.subH` registered by `g` (from `refImg` to `memberY m`). -/
noncomputable def regEdges (y : C) (g : RegGroup H P C hC K flip) : Finset (Sym2 (Fin n)) := by
  classical exact Finset.univ.image (fun m : Fin K => s(g.refImg y, g.memberY y m))

lemma adj_refImg_memberY (y : C) (g : RegGroup H P C hC K flip) (m : Fin K) :
    H.subH.Adj (g.refImg y) (g.memberY y m) :=
  g.2.1 _ _ rfl

lemma side_refImg (y : C) (g : RegGroup H P C hC K flip) :
    H.hostG.side (g.refImg y) = xor (!P.isA y.1) flip :=
  g.2.2.2 (Sum.inl (refRootOf P hC y))

lemma refImg_notMem_nonrefRoots (y : C) (g : RegGroup H P C hC K flip) :
    g.refImg y ∉ g.nonrefRoots y := by
  classical
  unfold nonrefRoots
  rw [Finset.mem_image]
  rintro ⟨r, hr, heq⟩
  have h1 := g.2.2.1 heq
  injection h1 with h2
  exact (Finset.mem_erase.mp hr).1 h2

lemma regEdges_subset (y : C) (g : RegGroup H P C hC K flip) :
    g.regEdges y ⊆ by classical exact H.subH.edgeFinset := by
  classical
  intro e he
  unfold regEdges at he
  rcases Finset.mem_image.mp he with ⟨m, _, rfl⟩
  rw [SimpleGraph.mem_edgeFinset]
  exact g.adj_refImg_memberY y m

lemma card_regEdges (y : C) (g : RegGroup H P C hC K flip) :
    (g.regEdges y).card = K := by
  classical
  unfold regEdges
  rw [Finset.card_image_of_injective]
  · simp
  · intro m₁ m₂ heq
    rcases Sym2.eq_iff.mp heq with ⟨_, hm⟩ | ⟨hbad, _⟩
    · have h1 := g.2.2.1 hm
      injection h1 with h2
      exact congrArg Prod.fst h2
    · exact False.elim (H.subH.ne_of_adj (g.adj_refImg_memberY y m₂) hbad)

lemma card_nonrefRoots_le (y : C) (g : RegGroup H P C hC K flip) :
    (g.nonrefRoots y).card ≤ ∑ z : C, P.r z.1 := by
  classical
  unfold nonrefRoots
  calc
    ((Finset.univ.erase (refRootOf P hC y)).image (fun r => g.1 (Sum.inl r))).card
        ≤ (Finset.univ.erase (refRootOf P hC y)).card := Finset.card_image_le
    _ ≤ (Finset.univ : Finset (Σ z : C, Fin ((P.restrictSub C hC).r z))).card :=
          Finset.card_le_card (Finset.erase_subset _ _)
    _ = ∑ z : C, P.r z.1 := by
          rw [Finset.card_univ, Fintype.card_sigma]
          refine Finset.sum_congr rfl fun _ _ => by dsimp only [ConnectedPiece.restrictSub]; exact Fintype.card_fin _

lemma disjoint_memberInterior (g : RegGroup H P C hC K flip) {m₁ m₂ : Fin K} (hne : m₁ ≠ m₂) :
    Disjoint (g.memberInterior m₁) (g.memberInterior m₂) := by
  classical
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  unfold memberInterior at hv1 hv2
  rcases Finset.mem_image.mp hv1 with ⟨z₁, _, rfl⟩
  rcases Finset.mem_image.mp hv2 with ⟨z₂, _, heq⟩
  have h1 := g.2.2.1 heq
  injection h1 with h2
  exact hne (congrArg Prod.fst h2).symm

lemma card_memberInterior (g : RegGroup H P C hC K flip) (m : Fin K) :
    (g.memberInterior m).card = C.card := by
  classical
  unfold memberInterior
  rw [Finset.card_image_of_injective]
  · simp
  · intro z₁ z₂ heq
    have h1 := g.2.2.1 heq
    injection h1 with h2
    exact congrArg Prod.snd h2

lemma refImg_notMem_memberInterior (y : C) (g : RegGroup H P C hC K flip) (m : Fin K) :
    g.refImg y ∉ g.memberInterior m := by
  classical
  unfold memberInterior
  rw [Finset.mem_image]
  rintro ⟨z, _, heq⟩
  have h1 := g.2.2.1 heq
  cases h1

lemma disjoint_nonrefRoots_memberInterior (y : C) (g : RegGroup H P C hC K flip) (m : Fin K) :
    Disjoint (g.nonrefRoots y) (g.memberInterior m) := by
  classical
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  unfold nonrefRoots at hv1
  unfold memberInterior at hv2
  rcases Finset.mem_image.mp hv1 with ⟨r, _, rfl⟩
  rcases Finset.mem_image.mp hv2 with ⟨z, _, heq⟩
  have h1 := g.2.2.1 heq
  cases h1

lemma mem_regEdges_iff_eq_refImg (y : C) (g : RegGroup H P C hC K flip) {a b : Fin n}
    (ha_side : H.hostG.side a = xor (!P.isA y.1) flip) :
    s(a, b) ∈ g.regEdges y ↔ g.refImg y = a ∧ ∃ m : Fin K, g.memberY y m = b := by
  classical
  unfold regEdges
  rw [Finset.mem_image]
  constructor
  · rintro ⟨m, _, heq⟩
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1, m, h2⟩
    · -- `g.refImg y = b` and `g.memberY y m = a`, impossible by bipartite sides!
      have hside_a : H.hostG.side a = xor (P.isA y.1) flip := by
        rw [← h2]; exact g.2.2.2 (Sum.inr (m, y))
      rw [ha_side] at hside_a
      cases flip <;> cases h : P.isA y.1 <;> simp_all
  · rintro ⟨rfl, m, rfl⟩
    exact ⟨m, Finset.mem_univ m, rfl⟩

end RegGroup

/-- A valid register of groups for component `C` with reference vertex `y ∈ C` and cap `η d`
(`powers.tex`, lines 331–336): registered edge sets are pairwise disjoint, and for every `(x, z)`
at most `η d` registered edges leave `x` in groups using `z` as a nonreference root. -/
def ValidRegister {n : ℕ} (H : PrunedHost n) (P : ConnectedPiece I)
    (C : Finset I) (hC : P.IsConnectedSub C) (y : C) (K : ℕ) (flip : Bool) (η : ℝ)
    (Reg : Finset (RegGroup H P C hC K flip)) : Prop :=
  (∀ g₁ ∈ Reg, ∀ g₂ ∈ Reg, g₁ ≠ g₂ → Disjoint (g₁.regEdges y) (g₂.regEdges y)) ∧
  (∀ x z : Fin n,
    ((by classical exact (Reg.filter (fun g => g.refImg y = x ∧ z ∈ g.nonrefRoots y)).card * K : ℕ) : ℝ) ≤
      η * H.d)

/-- Subgraph of `H.subH` consisting of edges not registered in `Reg`. -/
def unregGraph {n : ℕ} (H : PrunedHost n) (P : ConnectedPiece I)
    (C : Finset I) (hC : P.IsConnectedSub C) (y : C) (K : ℕ) (flip : Bool)
    (Reg : Finset (RegGroup H P C hC K flip)) : SimpleGraph (Fin n) where
  Adj u v := H.subH.Adj u v ∧ ∀ g ∈ Reg, s(u, v) ∉ g.regEdges y
  symm := ⟨fun u v h => ⟨H.subH.symm.symm _ _ h.1, fun g hg hmem => h.2 g hg (by rwa [Sym2.eq_swap])⟩⟩
  loopless := ⟨fun u h => H.subH.loopless.irrefl u h.1⟩

/-- Existence of a maximal valid register for any `η ≥ 0`. -/
lemma exists_maximal_validRegister {n : ℕ} (H : PrunedHost n) (P : ConnectedPiece I)
    (C : Finset I) (hC : P.IsConnectedSub C) (y : C) (K : ℕ) (flip : Bool) {η : ℝ} (hη : 0 ≤ η) :
    ∃ Reg : Finset (RegGroup H P C hC K flip),
      ValidRegister H P C hC y K flip η Reg ∧
      ∀ g ∉ Reg, ¬ValidRegister H P C hC y K flip η (by classical exact insert g Reg) := by
  classical
  let AllValid : Finset (Finset (RegGroup H P C hC K flip)) :=
    Finset.univ.filter (ValidRegister H P C hC y K flip η)
  have hemp : (∅ : Finset (RegGroup H P C hC K flip)) ∈ AllValid := by
    simp only [AllValid, Finset.mem_filter, Finset.mem_univ, true_and, ValidRegister]
    refine ⟨by simp, fun x z => ?_⟩
    simp only [Finset.filter_empty, Finset.card_empty, zero_mul, Nat.cast_zero]
    exact mul_nonneg hη (le_of_lt H.d_pos)
  obtain ⟨Reg, hReg_mem, hReg_max⟩ := Finset.exists_max_image AllValid Finset.card ⟨∅, hemp⟩
  refine ⟨Reg, (Finset.mem_filter.mp hReg_mem).2, fun g hg hval => ?_⟩
  have hins_mem : insert g Reg ∈ AllValid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval⟩
  have hle := hReg_max (insert g Reg) hins_mem
  rw [Finset.card_insert_of_notMem hg] at hle
  omega

/-- Single-host contradiction step for maximal register (`powers.tex`, lines 339–351):
if `unregGraph` has `> ε * e(H)` edges (and `d` is large enough relative to `K, η, ε`), then
there exists a `Conf`-independent subgraph of `unregGraph` with `Ω(n d)` edges containing NO
prescribed copy of `(P.restrictSub C hC).piecePower K`, contradicting `exBipartite` bound once
`M_j` is large! -/
private lemma maximal_register_unreg_edges_le_aux {n : ℕ} (H : PrunedHost n) (P : ConnectedPiece I)
    (C : Finset I) (hC : P.IsConnectedSub C) (y : C) {K : ℕ} (hK : 1 ≤ K) (flip : Bool)
    {η ε lam C_min : ℝ} (hη : 0 < η) (hε : 0 < ε) (hlam : 1 < lam) (hCmin : 0 < C_min)
    (hex : (exBipartite n ((P.restrictSub C hC).piecePower K) flip : ℝ) ≤
      C_min * (n : ℝ) ^ (2 - 1 / lam))
    (Reg : Finset (RegGroup H P C hC K flip))
    (hReg : ValidRegister H P C hC y K flip η Reg)
    (hMax : ∀ g ∉ Reg, ¬ValidRegister H P C hC y K flip η (by classical exact insert g Reg))
    (hd_big1 : 2 * (K : ℝ) / η ≤ H.d)
    (hC_conf_def : ∀ R_tot : ℕ, R_tot = ∑ z : C, P.r z.1 →
      let C_conf : ℝ := 2 * (R_tot : ℝ) * H.c_hi / η
      4 * C_conf / (ε * H.c_edge) ≤ H.d ∧
      let D : ℕ := Nat.floor (8 * C_conf * H.c_hi / (ε * H.c_edge))
      C_min * (2 : ℝ) ^ (2 + 2 * D) / (ε * H.c_edge / 2) < (H.M lam) ^ (1 / lam)) :
    (edgeCount (unregGraph H P C hC y K flip Reg) : ℝ) ≤ ε * (H.edgeCountH : ℝ) := by
  classical
  by_contra hgt
  push Not at hgt
  let R_tot : ℕ := ∑ z : C, P.r z.1
  let C_conf : ℝ := 2 * (R_tot : ℝ) * H.c_hi / η
  have hparams := hC_conf_def R_tot rfl
  have hd_big2 : 4 * C_conf / (ε * H.c_edge) ≤ H.d := hparams.1
  let D : ℕ := Nat.floor (8 * C_conf * H.c_hi / (ε * H.c_edge))
  have hM_big : C_min * (2 : ℝ) ^ (2 + 2 * D) / (ε * H.c_edge / 2) < (H.M lam) ^ (1 / lam) := hparams.2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr H.n_pos
  have hd_pos : 0 < H.d := H.d_pos
  have hce_pos : 0 < H.c_edge := H.c_edge_pos
  have hchi_pos : 0 < H.c_hi := H.c_hi_pos
  have hlam_pos : 0 < lam := by linarith
  -- Step 1: Define `capCount x z` and conflict graph `Conf`.
  let capCount : Fin n → Fin n → ℕ := fun x z =>
    (Reg.filter (fun g => g.refImg y = x ∧ z ∈ g.nonrefRoots y)).card * K
  let Conf : SimpleGraph (Fin n) := {
    Adj := fun u v => u ≠ v ∧ (η * H.d - (K : ℝ) < (capCount u v : ℝ) ∨ η * H.d - (K : ℝ) < (capCount v u : ℝ))
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩
  }
  -- Bound `edgeCount Conf ≤ C_conf * n`.
  have hReg_edges_le : (Reg.card * K : ℝ) ≤ (H.edgeCountH : ℝ) := by
    have hnat : Reg.card * K ≤ H.edgeCountH := by
      unfold PrunedHost.edgeCountH
      rw [edgeCount_eq_card_edgeFinset]
      have hbi : (Reg.biUnion (fun g => g.regEdges y)).card = Reg.card * K := by
        rw [Finset.card_biUnion (fun g₁ hg₁ g₂ hg₂ hne => hReg.1 g₁ hg₁ g₂ hg₂ hne)]
        calc
          ∑ g ∈ Reg, (g.regEdges y).card = ∑ _g ∈ Reg, K :=
            Finset.sum_congr rfl fun g _ => g.card_regEdges y
          _ = Reg.card * K := by rw [Finset.sum_const, smul_eq_mul]
      rw [← hbi]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr fun g _ => g.regEdges_subset y)
    exact_mod_cast hnat
  have hH_edges_ub : (H.edgeCountH : ℝ) ≤ H.c_hi * (n : ℝ) * H.d := by
    have hsum : 2 * (H.edgeCountH : ℝ) = ∑ v : Fin n, (H.degH v : ℝ) := by
      have hnat : ∑ v : Fin n, H.degH v = 2 * H.edgeCountH := by
        unfold PrunedHost.degH PrunedHost.edgeCountH
        rw [edgeCount_eq_card_edgeFinset]
        exact SimpleGraph.sum_degrees_eq_twice_card_edges H.subH
      exact_mod_cast hnat.symm
    have hsum_le : ∑ v : Fin n, (H.degH v : ℝ) ≤ (n : ℝ) * (H.c_hi * H.d) := by
      calc
        ∑ v : Fin n, (H.degH v : ℝ) ≤ ∑ _v : Fin n, (H.c_hi * H.d) := by
              refine Finset.sum_le_sum fun v _ => ?_
              by_cases hv : 0 < H.degH v
              · exact (H.degH_bounds v hv).2
              · have h0 : H.degH v = 0 := by omega
                rw [h0, Nat.cast_zero]; positivity
        _ = (n : ℝ) * (H.c_hi * H.d) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  have hsum_cap : ∑ p : Fin n × Fin n, (capCount p.1 p.2 : ℝ) ≤ (R_tot : ℝ) * (Reg.card * K : ℝ) := by
    have hnat : ∑ p : Fin n × Fin n, capCount p.1 p.2 ≤ R_tot * (Reg.card * K) := by
      rw [Fintype.sum_prod_type]
      calc
        ∑ x : Fin n, ∑ z : Fin n, (Reg.filter (fun g => g.refImg y = x ∧ z ∈ g.nonrefRoots y)).card * K
            = K * ∑ x : Fin n, ∑ z : Fin n, (Reg.filter (fun g => g.refImg y = x ∧ z ∈ g.nonrefRoots y)).card := by
                simp_rw [mul_comm _ K, ← Finset.mul_sum]
        _ = K * ∑ g ∈ Reg, ((Finset.univ : Finset (Fin n)).filter (fun x => g.refImg y = x)).card *
              ((Finset.univ : Finset (Fin n)).filter (fun z => z ∈ g.nonrefRoots y)).card := by
                congr 1
                simp_rw [Finset.card_filter]
                trans (∑ x : Fin n, ∑ g ∈ Reg, ∑ z : Fin n,
                    if g.refImg y = x ∧ z ∈ g.nonrefRoots y then 1 else 0)
                · refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
                · rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun g _ => ?_
                  rw [Finset.sum_mul_sum]
                  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
                  by_cases h1 : g.refImg y = x <;> by_cases h2 : z ∈ g.nonrefRoots y <;> simp [h1, h2]
        _ ≤ K * ∑ _g ∈ Reg, R_tot := by
                refine Nat.mul_le_mul_left K (Finset.sum_le_sum fun g _ => ?_)
                have h1 : ((Finset.univ : Finset (Fin n)).filter (fun x => g.refImg y = x)).card = 1 := by
                  have : (Finset.univ : Finset (Fin n)).filter (fun x => g.refImg y = x) = {g.refImg y} := by
                    ext x; simp [eq_comm]
                  rw [this, Finset.card_singleton]
                have h2 : ((Finset.univ : Finset (Fin n)).filter (fun z => z ∈ g.nonrefRoots y)).card =
                    (g.nonrefRoots y).card := by
                  have : (Finset.univ : Finset (Fin n)).filter (fun z => z ∈ g.nonrefRoots y) =
                      g.nonrefRoots y := by ext z; simp
                  rw [this]
                rw [h1, one_mul, h2]
                exact g.card_nonrefRoots_le y
        _ = R_tot * (Reg.card * K) := by rw [Finset.sum_const, smul_eq_mul]; ring
    exact_mod_cast hnat
  have hConf_edges_le : (edgeCount Conf : ℝ) ≤ C_conf * (n : ℝ) := by
    let P_hi : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => η * H.d / 2 < (capCount p.1 p.2 : ℝ))
    have hK_le : (K : ℝ) ≤ η * H.d / 2 := by
      have h1 := mul_le_mul_of_nonneg_left hd_big1 (le_of_lt hη)
      have heq : η * (2 * (K : ℝ) / η) = 2 * (K : ℝ) := by field_simp [ne_of_gt hη]
      linarith
    have hconf_le_Phi : edgeCount Conf ≤ P_hi.card := by
      rw [edgeCount_eq_card_edgeFinset]
      let toPair : Sym2 (Fin n) → Fin n × Fin n := fun e =>
        if h : ∃ p ∈ P_hi, s(p.1, p.2) = e then h.choose else (⟨0, H.n_pos⟩, ⟨0, H.n_pos⟩)
      refine Finset.card_le_card_of_injOn toPair ?_ ?_
      · intro e he
        simp only [Finset.mem_coe, SimpleGraph.mem_edgeFinset] at he ⊢
        induction e using Sym2.ind with
        | _ u v =>
          rcases he with ⟨_, h1 | h2⟩
          · have hex : ∃ p ∈ P_hi, s(p.1, p.2) = s(u, v) :=
              ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩, rfl⟩
            dsimp only [toPair]
            simp only [hex, ↓reduceDIte]
            exact hex.choose_spec.1
          · have hex : ∃ p ∈ P_hi, s(p.1, p.2) = s(u, v) :=
              ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩, Sym2.eq_swap⟩
            dsimp only [toPair]
            simp only [hex, ↓reduceDIte]
            exact hex.choose_spec.1
      · intro e₁ he₁ e₂ he₂ heq
        simp only [Finset.mem_coe, SimpleGraph.mem_edgeFinset] at he₁ he₂
        have hex1 : ∃ p ∈ P_hi, s(p.1, p.2) = e₁ := by
          induction e₁ using Sym2.ind with
          | _ u v =>
            rcases he₁ with ⟨_, h1 | h2⟩
            · exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩, rfl⟩
            · exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩, Sym2.eq_swap⟩
        have hex2 : ∃ p ∈ P_hi, s(p.1, p.2) = e₂ := by
          induction e₂ using Sym2.ind with
          | _ u v =>
            rcases he₂ with ⟨_, h1 | h2⟩
            · exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩, rfl⟩
            · exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩, Sym2.eq_swap⟩
        dsimp only [toPair] at heq
        simp only [hex1, hex2, ↓reduceDIte] at heq
        rw [← hex1.choose_spec.2, ← hex2.choose_spec.2, heq]
    have hPhi_mul : (P_hi.card : ℝ) * (η * H.d / 2) ≤ (R_tot : ℝ) * (H.c_hi * (n : ℝ) * H.d) := by
      have h1 : (P_hi.card : ℝ) * (η * H.d / 2) ≤ ∑ p ∈ P_hi, (capCount p.1 p.2 : ℝ) := by
        calc
          (P_hi.card : ℝ) * (η * H.d / 2) = ∑ _p ∈ P_hi, (η * H.d / 2) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ p ∈ P_hi, (capCount p.1 p.2 : ℝ) :=
                Finset.sum_le_sum fun p hp => le_of_lt (Finset.mem_filter.mp hp).2
      have h2 : ∑ p ∈ P_hi, (capCount p.1 p.2 : ℝ) ≤ ∑ p : Fin n × Fin n, (capCount p.1 p.2 : ℝ) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
      have h3 : (R_tot : ℝ) * (Reg.card * K : ℝ) ≤ (R_tot : ℝ) * (H.c_hi * (n : ℝ) * H.d) :=
        mul_le_mul_of_nonneg_left (le_trans hReg_edges_le hH_edges_ub) (Nat.cast_nonneg _)
      exact le_trans (le_trans h1 h2) (le_trans hsum_cap h3)
    have hPhi_le : (P_hi.card : ℝ) ≤ C_conf * (n : ℝ) := by
      have hpos : 0 < η * H.d / 2 := by positivity
      have hmul : (P_hi.card : ℝ) * (η * H.d / 2) ≤ (C_conf * (n : ℝ)) * (η * H.d / 2) := by
        have heq : (C_conf * (n : ℝ)) * (η * H.d / 2) = (R_tot : ℝ) * (H.c_hi * (n : ℝ) * H.d) := by
          dsimp only [C_conf]; field_simp [ne_of_gt hη]
        linarith
      exact le_of_mul_le_mul_right hmul hpos
    exact le_trans (by exact_mod_cast hconf_le_Phi) hPhi_le
  -- Step 2: Delete vertices of `Conf`-degree `> D` and delete `Conf`-edges from `unregGraph`.
  let U_g := unregGraph H P C hC y K flip Reg
  let Bad : Finset (Fin n) := Finset.univ.filter (fun v => D < Conf.degree v)
  have hBad_card : (Bad.card : ℝ) * (8 * C_conf * H.c_hi / (ε * H.c_edge)) ≤ 2 * C_conf * (n : ℝ) := by
    have hD_lt : ∀ v ∈ Bad, 8 * C_conf * H.c_hi / (ε * H.c_edge) < (Conf.degree v : ℝ) := by
      intro v hv
      have hnat : D + 1 ≤ Conf.degree v := (Finset.mem_filter.mp hv).2
      have hcast : (D : ℝ) + 1 ≤ (Conf.degree v : ℝ) := by exact_mod_cast hnat
      have hfl : 8 * C_conf * H.c_hi / (ε * H.c_edge) < (D : ℝ) + 1 := Nat.lt_floor_add_one _
      linarith
    have hsum_deg : ∑ v ∈ Bad, (Conf.degree v : ℝ) ≤ 2 * C_conf * (n : ℝ) := by
      have hnat : ∑ v ∈ Bad, Conf.degree v ≤ 2 * edgeCount Conf := by
        calc
          ∑ v ∈ Bad, Conf.degree v ≤ ∑ v : Fin n, Conf.degree v :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          _ = 2 * edgeCount Conf := by
            rw [edgeCount_eq_card_edgeFinset]
            exact SimpleGraph.sum_degrees_eq_twice_card_edges Conf
      have hcast : ∑ v ∈ Bad, (Conf.degree v : ℝ) ≤ 2 * (edgeCount Conf : ℝ) := by exact_mod_cast hnat
      linarith
    calc
      (Bad.card : ℝ) * (8 * C_conf * H.c_hi / (ε * H.c_edge))
          = ∑ _v ∈ Bad, (8 * C_conf * H.c_hi / (ε * H.c_edge)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ Bad, (Conf.degree v : ℝ) := Finset.sum_le_sum fun v hv => le_of_lt (hD_lt v hv)
      _ ≤ 2 * C_conf * (n : ℝ) := hsum_deg
  -- Number of `U_g`-edges incident to `Bad` is at most `|Bad| * c_hi * d ≤ (ε * c_edge / 4) * n * d`.
  let E_bad := U_g.edgeFinset.filter (fun e => ∃ v ∈ e, v ∈ Bad)
  have hEbad_le : (E_bad.card : ℝ) ≤ (ε * H.c_edge / 4) * (n : ℝ) * H.d := by
    have hnat : E_bad.card ≤ ∑ v ∈ Bad, H.degH v := by
      have hsub : E_bad ⊆ Bad.biUnion (fun v => (H.subH.neighborFinset v).image (fun w => s(v, w))) := by
        intro e he
        induction e using Sym2.ind with
        | _ a b =>
          simp only [E_bad, Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
          rcases he.2 with ⟨v, hv, hvB⟩
          rw [Finset.mem_biUnion]
          rcases Sym2.mem_iff.mp hv with hva | hvb
          · rw [hva] at hvB
            refine ⟨a, hvB, Finset.mem_image.mpr ⟨b, ?_, rfl⟩⟩
            exact (SimpleGraph.mem_neighborFinset _ _ _).mpr he.1.1
          · rw [hvb] at hvB
            refine ⟨b, hvB, Finset.mem_image.mpr ⟨a, ?_, Sym2.eq_swap⟩⟩
            exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (H.subH.symm.symm _ _ he.1.1)
      calc
        E_bad.card ≤ (Bad.biUnion (fun v => (H.subH.neighborFinset v).image (fun w => s(v, w)))).card :=
              Finset.card_le_card hsub
        _ ≤ ∑ v ∈ Bad, ((H.subH.neighborFinset v).image (fun w => s(v, w))).card := Finset.card_biUnion_le
        _ ≤ ∑ v ∈ Bad, (H.subH.neighborFinset v).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ = ∑ v ∈ Bad, H.degH v := Finset.sum_congr rfl fun v _ => by
              unfold PrunedHost.degH; rw [SimpleGraph.card_neighborFinset_eq_degree]
    have hcast : (E_bad.card : ℝ) ≤ (Bad.card : ℝ) * (H.c_hi * H.d) := by
      have h1 : (E_bad.card : ℝ) ≤ ∑ v ∈ Bad, (H.degH v : ℝ) := by exact_mod_cast hnat
      have h2 : ∑ v ∈ Bad, (H.degH v : ℝ) ≤ (Bad.card : ℝ) * (H.c_hi * H.d) := by
        calc
          ∑ v ∈ Bad, (H.degH v : ℝ) ≤ ∑ _v ∈ Bad, (H.c_hi * H.d) := by
                refine Finset.sum_le_sum fun v _ => ?_
                by_cases hv : 0 < H.degH v
                · exact (H.degH_bounds v hv).2
                · have h0 : H.degH v = 0 := by omega
                  rw [h0, Nat.cast_zero]; positivity
          _ = (Bad.card : ℝ) * (H.c_hi * H.d) := by rw [Finset.sum_const, nsmul_eq_mul]
      exact le_trans h1 h2
    have hCconf_nonneg : 0 ≤ C_conf := by dsimp only [C_conf]; positivity
    by_cases hCc0 : C_conf = 0
    · -- `R_tot = 0` is impossible since `C` is nonempty and `P.r z ≥ 1`!
      have hRpos : 0 < R_tot := by
        obtain ⟨z₀, hz₀⟩ := hC.1
        have h1 : P.r z₀ ≤ R_tot := Finset.single_le_sum (f := fun z : C => P.r z.1)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨z₀, hz₀⟩)
        have h2 := P.r_pos z₀
        omega
      have hCconf_pos : 0 < C_conf := by dsimp only [C_conf]; positivity
      exact False.elim (ne_of_gt hCconf_pos hCc0)
    · have hCconf_pos : 0 < C_conf := lt_of_le_of_ne hCconf_nonneg (Ne.symm hCc0)
      have hcoef_pos : 0 < 8 * C_conf * H.c_hi / (ε * H.c_edge) := by positivity
      have hBad_le : (Bad.card : ℝ) ≤ (ε * H.c_edge / (4 * H.c_hi)) * (n : ℝ) := by
        have hmul : (Bad.card : ℝ) * (8 * C_conf * H.c_hi / (ε * H.c_edge)) ≤
            ((ε * H.c_edge / (4 * H.c_hi)) * (n : ℝ)) * (8 * C_conf * H.c_hi / (ε * H.c_edge)) := by
          have heq : ((ε * H.c_edge / (4 * H.c_hi)) * (n : ℝ)) * (8 * C_conf * H.c_hi / (ε * H.c_edge)) =
              2 * C_conf * (n : ℝ) := by
            field_simp [ne_of_gt hε, ne_of_gt hce_pos, ne_of_gt hchi_pos]
            ring
          linarith
        exact le_of_mul_le_mul_right hmul hcoef_pos
      calc
        (E_bad.card : ℝ) ≤ (Bad.card : ℝ) * (H.c_hi * H.d) := hcast
        _ ≤ ((ε * H.c_edge / (4 * H.c_hi)) * (n : ℝ)) * (H.c_hi * H.d) :=
              mul_le_mul_of_nonneg_right hBad_le (by positivity)
        _ = (ε * H.c_edge / 4) * (n : ℝ) * H.d := by field_simp [ne_of_gt hchi_pos]
  -- Candidate graph `G_cand`: edges of `U_g` avoiding `Bad` and avoiding `Conf`-edges.
  let G_cand : SimpleGraph (Fin n) := {
    Adj := fun u v => U_g.Adj u v ∧ u ∉ Bad ∧ v ∉ Bad ∧ ¬Conf.Adj u v
    symm := ⟨fun _ _ h => ⟨U_g.symm.symm _ _ h.1, h.2.2.1, h.2.1, fun hc => h.2.2.2 (Conf.symm.symm _ _ hc)⟩⟩
    loopless := ⟨fun u h => U_g.loopless.irrefl u h.1⟩
  }
  have hGcand_edges : (ε * H.c_edge / 2) * (n : ℝ) * H.d ≤ (edgeCount G_cand : ℝ) := by
    have hcov : U_g.edgeFinset ⊆ G_cand.edgeFinset ∪ E_bad ∪ Conf.edgeFinset := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, E_bad,
          Finset.mem_filter] at he ⊢
        by_cases hu : u ∈ Bad
        · exact Or.inl (Or.inr ⟨he, u, Sym2.mem_mk_left _ _, hu⟩)
        · by_cases hv : v ∈ Bad
          · exact Or.inl (Or.inr ⟨he, v, Sym2.mem_mk_right _ _, hv⟩)
          · by_cases hc : Conf.Adj u v
            · exact Or.inr hc
            · exact Or.inl (Or.inl ⟨he, hu, hv, hc⟩)
    have hnat : edgeCount U_g ≤ edgeCount G_cand + E_bad.card + edgeCount Conf := by
      rw [edgeCount_eq_card_edgeFinset, edgeCount_eq_card_edgeFinset, edgeCount_eq_card_edgeFinset]
      exact le_trans (Finset.card_le_card hcov)
        (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have hcast : (edgeCount U_g : ℝ) ≤ (edgeCount G_cand : ℝ) + (E_bad.card : ℝ) + (edgeCount Conf : ℝ) := by
      exact_mod_cast hnat
    have hConf_le_quarter : (edgeCount Conf : ℝ) ≤ (ε * H.c_edge / 4) * (n : ℝ) * H.d := by
      have h1 : C_conf ≤ (ε * H.c_edge / 4) * H.d := by
        have hmul := mul_le_mul_of_nonneg_left hd_big2 (show 0 ≤ ε * H.c_edge / 4 by positivity)
        have heq : (ε * H.c_edge / 4) * (4 * C_conf / (ε * H.c_edge)) = C_conf := by
          field_simp [ne_of_gt hε, ne_of_gt hce_pos]
        linarith
      calc
        (edgeCount Conf : ℝ) ≤ C_conf * (n : ℝ) := hConf_edges_le
        _ ≤ ((ε * H.c_edge / 4) * H.d) * (n : ℝ) := mul_le_mul_of_nonneg_right h1 (le_of_lt hn_pos)
        _ = (ε * H.c_edge / 4) * (n : ℝ) * H.d := by ring
    have hUg_ge : (ε * H.c_edge) * (n : ℝ) * H.d ≤ (edgeCount U_g : ℝ) := by
      have h1 : ε * (H.c_edge * (n : ℝ) * H.d) ≤ ε * (H.edgeCountH : ℝ) :=
        mul_le_mul_of_nonneg_left H.edgeCountH_ge (le_of_lt hε)
      linarith
    linarith
  -- Step 3: Apply independent `1/2`-marking to get a `Conf`-independent subset `I_ind`.
  obtain ⟨I_ind, hI_indep, hI_edges_nat⟩ := exists_indep_subset_many_edges G_cand Conf
    (fun _ _ h => h.2.2.2) (fun v ⟨w, hvw⟩ => by
      have hnotB : v ∉ Bad := hvw.2.1
      have hle : Conf.degree v ≤ D := by
        by_contra hgtD
        push Not at hgtD
        exact hnotB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgtD⟩)
      convert hle)
  let H_ind : BipartiteHost n := {
    graph := {
      Adj := fun u v => u ∈ I_ind ∧ v ∈ I_ind ∧ G_cand.Adj u v
      symm := ⟨fun _ _ h => ⟨h.2.1, h.1, G_cand.symm.symm _ _ h.2.2⟩⟩
      loopless := ⟨fun u h => G_cand.loopless.irrefl u h.2.2⟩
    }
    side := H.hostG.side
    proper := fun _ _ h => H.hostG.proper (H.subH_le h.2.2.1.1)
  }
  have hHind_edges_eq : edgeCount H_ind.graph = edgeCount (G_cand.induce (I_ind : Set (Fin n))) := by
    rw [edgeCount_eq_card_edgeFinset, edgeCount_induce_eq_card_filter]
    congr 1; ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_filter]
      change (u ∈ I_ind ∧ v ∈ I_ind ∧ G_cand.Adj u v) ↔ (G_cand.Adj u v ∧ ∀ w ∈ s(u, v), w ∈ I_ind)
      constructor
      · rintro ⟨hu, hv, hadj⟩
        exact ⟨hadj, fun w hw => by rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption⟩
      · rintro ⟨hadj, hall⟩
        exact ⟨hall u (Sym2.mem_mk_left _ _), hall v (Sym2.mem_mk_right _ _), hadj⟩
  -- Step 4: `H_ind` contains NO prescribed copy of `(P.restrictSub C hC).piecePower K` (by maximality of `Reg`!).
  have hHind_free : ¬HasPrescribedCopy H_ind ((P.restrictSub C hC).piecePower K) flip := by
    rintro ⟨φ, hφ_inj, hφ_side⟩
    let g_new : RegGroup H P C hC K flip := ⟨φ,
      fun _ _ hadj => (φ.map_rel' hadj).2.2.1.1, hφ_inj, hφ_side⟩
    -- Every vertex in the image of `φ` has an incident edge in `H_ind`, hence lies in `I_ind`!
    have hmem_I : ∀ v : (P.restrictSub C hC).PiecePowerVertex K, φ v ∈ I_ind := by
      intro v
      cases v with
      | inl r =>
        rcases r with ⟨z, i⟩
        have hadj : ((P.restrictSub C hC).piecePower K).graph.Adj
            (Sum.inl ⟨z, i⟩) (Sum.inr (⟨0, hK⟩, z)) := rfl
        exact (φ.map_rel' hadj).1
      | inr mz =>
        rcases mz with ⟨m, z⟩
        have hadj : ((P.restrictSub C hC).piecePower K).graph.Adj
            (Sum.inr (m, z)) (Sum.inl ⟨z, ⟨0, P.r_pos z.1⟩⟩) := rfl
        exact (φ.map_rel' hadj).1
    -- All `K` registered edges of `g_new` are in `U_g`, hence disjoint from every `g ∈ Reg`!
    have hdisj_new : ∀ g ∈ Reg, Disjoint (g_new.regEdges y) (g.regEdges y) := by
      intro g hg
      rw [Finset.disjoint_left]
      intro e he1 he2
      unfold RegGroup.regEdges at he1
      rcases Finset.mem_image.mp he1 with ⟨m, _, rfl⟩
      have hadj_Ug : U_g.Adj (g_new.refImg y) (g_new.memberY y m) :=
        (φ.map_rel' (show ((P.restrictSub C hC).piecePower K).graph.Adj
          (Sum.inl (refRootOf P hC y)) (Sum.inr (m, y)) from rfl)).2.2.1
      exact hadj_Ug.2 g hg he2
    have hg_not_mem : g_new ∉ Reg := by
      intro hmem
      have hdisj := hdisj_new g_new hmem
      have hne : (g_new.regEdges y).Nonempty := by
        rw [← Finset.card_pos, g_new.card_regEdges y]; omega
      obtain ⟨e, he⟩ := hne
      exact Finset.disjoint_left.mp hdisj he he
    -- Verify `ValidRegister ... (insert g_new Reg)`, contradicting `hMax`!
    apply hMax g_new hg_not_mem
    refine ⟨?_, ?_⟩
    · intro g₁ hg₁ g₂ hg₂ hne
      rcases Finset.mem_insert.mp hg₁ with rfl | hg₁'
      · rcases Finset.mem_insert.mp hg₂ with rfl | hg₂'
        · exact False.elim (hne rfl)
        · exact hdisj_new g₂ hg₂'
      · rcases Finset.mem_insert.mp hg₂ with rfl | hg₂'
        · exact (hdisj_new g₁ hg₁').symm
        · exact hReg.1 g₁ hg₁' g₂ hg₂' hne
    · intro x z
      by_cases hhit : g_new.refImg y = x ∧ z ∈ g_new.nonrefRoots y
      · -- Both `x` and `z` lie in `I_ind`, so `¬Conf.Adj x z`, hence `capCount x z ≤ η * H.d - K`!
        have hxI : x ∈ I_ind := hhit.1 ▸ hmem_I (Sum.inl (refRootOf P hC y))
        have hzI : z ∈ I_ind := by
          unfold RegGroup.nonrefRoots at hhit
          rcases Finset.mem_image.mp hhit.2 with ⟨r, _, rfl⟩
          exact hmem_I (Sum.inl r)
        have hxz_ne : x ≠ z := fun h => g_new.refImg_notMem_nonrefRoots y (hhit.1 ▸ h ▸ hhit.2)
        have hnotConf : ¬Conf.Adj x z := hI_indep x hxI z hzI
        have hcap_le : (capCount x z : ℝ) ≤ η * H.d - (K : ℝ) := by
          by_contra hgt_cap
          push Not at hgt_cap
          exact hnotConf ⟨hxz_ne, Or.inl hgt_cap⟩
        have hfilt_eq : ((insert g_new Reg).filter (fun g => g.refImg y = x ∧ z ∈ g.nonrefRoots y)).card =
            (Reg.filter (fun g => g.refImg y = x ∧ z ∈ g.nonrefRoots y)).card + 1 := by
          rw [Finset.filter_insert]
          simp only [hhit.1, hhit.2, and_self, ↓reduceIte]
          rw [Finset.card_insert_of_notMem]
          intro h; exact hg_not_mem (Finset.mem_filter.mp h).1
        have hcast : (((insert g_new Reg).filter (fun g => g.refImg y = x ∧ z ∈ g.nonrefRoots y)).card * K : ℕ) =
            capCount x z + K := by
          rw [hfilt_eq, add_mul, one_mul]
        have hcast' : ((by classical exact
            ((insert g_new Reg).filter (fun g => g.refImg y = x ∧ z ∈ g.nonrefRoots y)).card * K : ℕ) : ℝ) =
            (capCount x z : ℝ) + (K : ℝ) := by
          have h1 : (by classical exact
              ((insert g_new Reg).filter (fun g => g.refImg y = x ∧ z ∈ g.nonrefRoots y)).card * K) =
              capCount x z + K := by
            convert hcast using 2
          rw [h1, Nat.cast_add]
        linarith
      · have hfilt_eq : ((insert g_new Reg).filter (fun g => g.refImg y = x ∧ z ∈ g.nonrefRoots y)).card =
            (Reg.filter (fun g => g.refImg y = x ∧ z ∈ g.nonrefRoots y)).card := by
          rw [Finset.filter_insert]
          simp [hhit]
        have hle := hReg.2 x z
        convert hle using 2
        congr 1
  -- Step 5: Combine `edgeCount H_ind.graph ≤ C_min * n^(2 - 1/lam)` with lower bound, contradicting `hM_big`!
  have hHind_ub : (edgeCount H_ind.graph : ℝ) ≤ C_min * (n : ℝ) ^ (2 - 1 / lam) := by
    have h1 : edgeCount H_ind.graph ≤ exBipartite n ((P.restrictSub C hC).piecePower K) flip :=
      edgeCount_le_exBipartite hHind_free
    exact le_trans (by exact_mod_cast h1) hex
  have hlow_ind : (ε * H.c_edge / 2) * (n : ℝ) * H.d ≤
      (2 : ℝ) ^ (2 + 2 * D) * (C_min * (n : ℝ) ^ (2 - 1 / lam)) := by
    have h1 : (edgeCount G_cand : ℝ) ≤ (2 : ℝ) ^ (2 + 2 * D) * (edgeCount H_ind.graph : ℝ) := by
      rw [hHind_edges_eq]; exact_mod_cast hI_edges_nat
    exact le_trans hGcand_edges (le_trans h1 (mul_le_mul_of_nonneg_left hHind_ub (by positivity)))
  -- Rewrite `(H.M lam)^(1/lam) = H.d / n^(1 - 1/lam)`!
  have hM_ident : (H.M lam) ^ (1 / lam) = H.d / (n : ℝ) ^ (1 - 1 / lam) := by
    unfold PrunedHost.M PrunedHost.p
    rw [Real.mul_rpow (le_of_lt hn_pos) (Real.rpow_nonneg (le_of_lt (div_pos hd_pos hn_pos)) _),
      ← Real.rpow_mul (le_of_lt (div_pos hd_pos hn_pos)),
      mul_one_div_cancel (ne_of_gt hlam_pos), Real.rpow_one]
    have hsplit : (n : ℝ) = (n : ℝ) ^ (1 / lam) * (n : ℝ) ^ (1 - 1 / lam) := by
      rw [← Real.rpow_add hn_pos]; simp
    have h1 : (n : ℝ) ^ (1 / lam) * (H.d / (n : ℝ)) =
        (n : ℝ) ^ (1 / lam) * (H.d / ((n : ℝ) ^ (1 / lam) * (n : ℝ) ^ (1 - 1 / lam))) := by
      congr 2
    rw [h1]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hn_pos (1 / lam)),
      ne_of_gt (Real.rpow_pos_of_pos hn_pos (1 - 1 / lam))]
  have hsplit_n : (n : ℝ) ^ (2 - 1 / lam) = (n : ℝ) * (n : ℝ) ^ (1 - 1 / lam) := by
    calc
      (n : ℝ) ^ (2 - 1 / lam) = (n : ℝ) ^ (1 + (1 - 1 / lam)) := by congr 1; ring
      _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 - 1 / lam) := Real.rpow_add hn_pos 1 (1 - 1 / lam)
      _ = (n : ℝ) * (n : ℝ) ^ (1 - 1 / lam) := by rw [Real.rpow_one]
  rw [hsplit_n] at hlow_ind
  have hratio_le : H.d / (n : ℝ) ^ (1 - 1 / lam) ≤ C_min * (2 : ℝ) ^ (2 + 2 * D) / (ε * H.c_edge / 2) := by
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)]
    have hmul : ((ε * H.c_edge / 2) * (n : ℝ)) * H.d ≤
        ((ε * H.c_edge / 2) * (n : ℝ)) *
          (C_min * (2 : ℝ) ^ (2 + 2 * D) / (ε * H.c_edge / 2) * (n : ℝ) ^ (1 - 1 / lam)) := by
      have hrhs : ((ε * H.c_edge / 2) * (n : ℝ)) *
            (C_min * (2 : ℝ) ^ (2 + 2 * D) / (ε * H.c_edge / 2) * (n : ℝ) ^ (1 - 1 / lam)) =
          (2 : ℝ) ^ (2 + 2 * D) * (C_min * ((n : ℝ) * (n : ℝ) ^ (1 - 1 / lam))) := by
        field_simp [ne_of_gt hε, ne_of_gt hce_pos]
      linarith
    exact le_of_mul_le_mul_left hmul (by positivity)
  linarith

/-- Sequence-level maximal register bound (`powers.tex`, lines 339–351): along any
`CounterexampleSeq mc`, for any proper connected subpiece `C` and fixed `K ≥ 1, η > 0, ε > 0`,
for all sufficiently large `j`, EVERY maximal valid register leaves `≤ ε * e(H_j)` edges unregistered. -/
theorem maximal_register_unreg_edges_le {lam : ℝ} {mc : MinimalCounterexample lam}
    (seq : CounterexampleSeq mc)
    {C : Finset (Fin mc.m)} (hC : mc.piece.IsConnectedSub C) (hC_lt : C.card < mc.m)
    (y : C) {K : ℕ} (hK : 1 ≤ K) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ j₀ : ℕ, ∀ j ≥ j₀,
      ∀ Reg : Finset (RegGroup (seq.H j) mc.piece C hC K mc.flip),
        ValidRegister (seq.H j) mc.piece C hC y K mc.flip η Reg →
        (∀ g ∉ Reg, ¬ValidRegister (seq.H j) mc.piece C hC y K mc.flip η (by classical exact insert g Reg)) →
        (edgeCount (unregGraph (seq.H j) mc.piece C hC y K mc.flip Reg) : ℝ) ≤
          ε * ((seq.H j).edgeCountH : ℝ) := by
  obtain ⟨C_min, hCmin_pos, hmin_bound⟩ := mc.minimal C hC hC_lt K mc.flip hK
  let R_tot : ℕ := ∑ z : C, mc.piece.r z.1
  let C_conf_ub : ℝ := 2 * (R_tot : ℝ) * seq.c_hi_ub / η
  let D_ub : ℕ := Nat.floor (8 * C_conf_ub * seq.c_hi_ub / (ε * seq.c_edge_lb))
  have hlam_pos : 0 < lam := by linarith [mc.lam_gt_one]
  -- Thresholds on `d_j` and `M_j`!
  let B_d : ℝ := max (2 * (K : ℝ) / η) (4 * C_conf_ub / (ε * seq.c_edge_lb))
  let B_M : ℝ := (C_min * (2 : ℝ) ^ (2 + 2 * D_ub) / (ε * seq.c_edge_lb / 2) + 1) ^ lam
  have hd_t := Filter.tendsto_atTop.mp seq.d_tendsto B_d
  have hM_t := Filter.tendsto_atTop.mp seq.M_tendsto B_M
  obtain ⟨j₁, hj₁⟩ := Filter.eventually_atTop.mp hd_t
  obtain ⟨j₂, hj₂⟩ := Filter.eventually_atTop.mp hM_t
  refine ⟨max j₁ j₂, fun j hj Reg hReg hMax => ?_⟩
  have hj1 : j₁ ≤ j := le_trans (le_max_left _ _) hj
  have hj2 : j₂ ≤ j := le_trans (le_max_right _ _) hj
  have hd_ge : B_d ≤ (seq.H j).d := hj₁ j hj1
  have hM_ge : B_M ≤ (seq.H j).M lam := hj₂ j hj2
  refine maximal_register_unreg_edges_le_aux (seq.H j) mc.piece C hC y hK mc.flip hη hε
    mc.lam_gt_one hCmin_pos (hmin_bound (seq.n j)) Reg hReg hMax
    (le_trans (le_max_left _ _) hd_ge) ?_
  intro R_tot' hR_eq
  subst hR_eq
  have hchi_le := seq.c_hi_le j
  have hce_ge := seq.c_edge_ge j
  have hce_pos := seq.c_edge_lb_pos
  have hchi_pos := (seq.H j).c_hi_pos
  have hchi_ub_pos := seq.c_hi_ub_pos
  have hce_j_pos := (seq.H j).c_edge_pos
  have hCconf_le : 2 * (R_tot : ℝ) * (seq.H j).c_hi / η ≤ C_conf_ub := by
    dsimp only [C_conf_ub]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hchi_le (by positivity)) (le_of_lt hη)
  have hCconf_ub_nn : 0 ≤ C_conf_ub := by dsimp only [C_conf_ub]; positivity
  refine ⟨?_, ?_⟩
  · have h1 : 4 * (2 * (R_tot : ℝ) * (seq.H j).c_hi / η) / (ε * (seq.H j).c_edge) ≤
        4 * C_conf_ub / (ε * seq.c_edge_lb) := by
      calc
        4 * (2 * (R_tot : ℝ) * (seq.H j).c_hi / η) / (ε * (seq.H j).c_edge)
            ≤ 4 * C_conf_ub / (ε * (seq.H j).c_edge) :=
              div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ ≤ 4 * C_conf_ub / (ε * seq.c_edge_lb) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity)
                (mul_le_mul_of_nonneg_left hce_ge (le_of_lt hε))
    exact le_trans h1 (le_trans (le_max_right _ _) hd_ge)
  · have hD_le : Nat.floor (8 * (2 * (R_tot : ℝ) * (seq.H j).c_hi / η) * (seq.H j).c_hi /
          (ε * (seq.H j).c_edge)) ≤ D_ub := by
      refine Nat.floor_mono ?_
      have hnum : 8 * (2 * (R_tot : ℝ) * (seq.H j).c_hi / η) * (seq.H j).c_hi ≤
          8 * C_conf_ub * seq.c_hi_ub := by
        have h1 : 8 * (2 * (R_tot : ℝ) * (seq.H j).c_hi / η) ≤ 8 * C_conf_ub := by linarith
        exact mul_le_mul h1 hchi_le (le_of_lt hchi_pos) (by positivity)
      calc
        8 * (2 * (R_tot : ℝ) * (seq.H j).c_hi / η) * (seq.H j).c_hi / (ε * (seq.H j).c_edge)
            ≤ 8 * C_conf_ub * seq.c_hi_ub / (ε * (seq.H j).c_edge) :=
              div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ 8 * C_conf_ub * seq.c_hi_ub / (ε * seq.c_edge_lb) :=
              div_le_div_of_nonneg_left (by positivity)
                (by positivity) (mul_le_mul_of_nonneg_left hce_ge (le_of_lt hε))
    have hpow_le : (2 : ℝ) ^ (2 + 2 * Nat.floor (8 * (2 * (R_tot : ℝ) * (seq.H j).c_hi / η) *
        (seq.H j).c_hi / (ε * (seq.H j).c_edge))) ≤ (2 : ℝ) ^ (2 + 2 * D_ub) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hLHS_le : C_min * (2 : ℝ) ^ (2 + 2 * Nat.floor (8 * (2 * (R_tot : ℝ) * (seq.H j).c_hi / η) *
          (seq.H j).c_hi / (ε * (seq.H j).c_edge))) / (ε * (seq.H j).c_edge / 2) ≤
        C_min * (2 : ℝ) ^ (2 + 2 * D_ub) / (ε * seq.c_edge_lb / 2) := by
      calc
        C_min * (2 : ℝ) ^ (2 + 2 * Nat.floor (8 * (2 * (R_tot : ℝ) * (seq.H j).c_hi / η) *
              (seq.H j).c_hi / (ε * (seq.H j).c_edge))) / (ε * (seq.H j).c_edge / 2)
            ≤ C_min * (2 : ℝ) ^ (2 + 2 * D_ub) / (ε * (seq.H j).c_edge / 2) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (le_of_lt hCmin_pos))
                (by positivity)
        _ ≤ C_min * (2 : ℝ) ^ (2 + 2 * D_ub) / (ε * seq.c_edge_lb / 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    have hM_rpow : C_min * (2 : ℝ) ^ (2 + 2 * D_ub) / (ε * seq.c_edge_lb / 2) + 1 ≤
        ((seq.H j).M lam) ^ (1 / lam) := by
      have hBM_nn : 0 ≤ B_M := by dsimp only [B_M]; positivity
      calc
        C_min * (2 : ℝ) ^ (2 + 2 * D_ub) / (ε * seq.c_edge_lb / 2) + 1
            = B_M ^ (1 / lam) := by
              dsimp only [B_M]
              rw [← Real.rpow_mul (by positivity), mul_one_div_cancel (ne_of_gt hlam_pos), Real.rpow_one]
        _ ≤ ((seq.H j).M lam) ^ (1 / lam) :=
              Real.rpow_le_rpow hBM_nn hM_ge (by positivity)
    linarith

end ComponentRegisters

/-! ### §2.3D Clean Exposure, Greedy Tuple Packing, Final Assembly, and Lemma 4 (`lem:reg`) -/

section RegistrationLemma

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Number of tuples `τ : B → Fin K` whose `y`-th coordinate lies in `S ⊆ Fin K`. -/
private lemma card_tuples_mem_coord {B : Type*} [Fintype B] [DecidableEq B]
    (K : ℕ) (y : B) (S : Finset (Fin K)) :
    ((Finset.univ : Finset (B → Fin K)).filter (fun τ => τ y ∈ S)).card =
      S.card * K ^ (Fintype.card B - 1) := by
  classical
  let e : (B → Fin K) ≃ Fin K × ({b : B // b ≠ y} → Fin K) := {
    toFun := fun τ => (τ y, fun b => τ b.1)
    invFun := fun p b => if hb : b = y then p.1 else p.2 ⟨b, hb⟩
    left_inv := by
      intro τ; funext b
      by_cases hb : b = y <;> simp [hb]
    right_inv := by
      rintro ⟨m, τ'⟩
      refine Prod.ext (by simp) (funext fun ⟨b, hb⟩ => by simp [hb])
  }
  have hbij : ((Finset.univ : Finset (B → Fin K)).filter (fun τ => τ y ∈ S)).card =
      (S ×ˢ (Finset.univ : Finset ({b : B // b ≠ y} → Fin K))).card := by
    refine Finset.card_bij (fun τ _ => e τ) ?_ ?_ ?_
    · intro τ hτ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
      exact Finset.mem_product.mpr ⟨hτ, Finset.mem_univ _⟩
    · intro τ₁ _ τ₂ _ h; exact e.injective h
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp1, _⟩
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [e] using hp1
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  have hcard_sub : Fintype.card {b : B // b ≠ y} = Fintype.card B - 1 := by
    have h1 : Fintype.card {b : B // b ≠ y} = (Finset.univ.erase y).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr {
        toFun := fun b => ⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩⟩
        invFun := fun b => ⟨b.1, (Finset.mem_erase.mp b.2).1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
      }
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]
  rw [hcard_sub]

/-- Number of tuples `τ : B → Fin K` whose `y`-th interior contains a fixed vertex `v`,
when the `K` interiors at `y` are pairwise disjoint: at most `K ^ (|B| - 1)`. -/
private lemma card_tuples_hit_vertex_le {B : Type*} [Fintype B] [DecidableEq B] {n K : ℕ}
    (y : B) (int_y : Fin K → Finset (Fin n))
    (hdisj : ∀ m₁ m₂ : Fin K, m₁ ≠ m₂ → Disjoint (int_y m₁) (int_y m₂)) (v : Fin n) :
    ((Finset.univ : Finset (B → Fin K)).filter (fun τ => v ∈ int_y (τ y))).card ≤
      K ^ (Fintype.card B - 1) := by
  classical
  let S : Finset (Fin K) := Finset.univ.filter (fun m => v ∈ int_y m)
  have hS_le : S.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro m₁ hm₁ m₂ hm₂
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj m₁ m₂ hne) (Finset.mem_filter.mp hm₁).2 (Finset.mem_filter.mp hm₂).2
  have heq : ((Finset.univ : Finset (B → Fin K)).filter (fun τ => v ∈ int_y (τ y))) =
      ((Finset.univ : Finset (B → Fin K)).filter (fun τ => τ y ∈ S)) := by
    ext τ; simp [S]
  rw [heq, card_tuples_mem_coord K y S]
  calc
    S.card * K ^ (Fintype.card B - 1) ≤ 1 * K ^ (Fintype.card B - 1) :=
      Nat.mul_le_mul_right _ hS_le
    _ = K ^ (Fintype.card B - 1) := one_mul _

/-- Number of tuples `τ : B → Fin K` whose `y₁`-th and `y₂`-th interiors intersect (`y₁ ≠ y₂`),
when interiors per coordinate are pairwise disjoint and `|int y₁ m| ≤ m_sz`. -/
private lemma card_tuples_pair_collision_le {B : Type*} [Fintype B] [DecidableEq B] {n K m_sz : ℕ}
    {y₁ y₂ : B} (hne : y₁ ≠ y₂)
    (int : B → Fin K → Finset (Fin n))
    (hdisj : ∀ y, ∀ m₁ m₂ : Fin K, m₁ ≠ m₂ → Disjoint (int y m₁) (int y m₂))
    (hcard : ∀ m : Fin K, (int y₁ m).card ≤ m_sz) :
    ((Finset.univ : Finset (B → Fin K)).filter (fun τ => ¬Disjoint (int y₁ (τ y₁)) (int y₂ (τ y₂)))).card ≤
      m_sz * K ^ (Fintype.card B - 1) := by
  classical
  let e : (B → Fin K) ≃ ({b : B // b ≠ y₂} → Fin K) × Fin K := {
    toFun := fun τ => (fun b => τ b.1, τ y₂)
    invFun := fun p b => if hb : b = y₂ then p.2 else p.1 ⟨b, hb⟩
    left_inv := by intro τ; funext b; by_cases hb : b = y₂ <;> simp [hb]
    right_inv := by rintro ⟨τ', m⟩; refine Prod.ext (funext fun ⟨b, hb⟩ => by simp [hb]) (by simp)
  }
  let GoodPair := Finset.univ.filter (fun p : ({b : B // b ≠ y₂} → Fin K) × Fin K =>
    ¬Disjoint (int y₁ (p.1 ⟨y₁, hne⟩)) (int y₂ p.2))
  have hbij : ((Finset.univ : Finset (B → Fin K)).filter
      (fun τ => ¬Disjoint (int y₁ (τ y₁)) (int y₂ (τ y₂)))).card = GoodPair.card := by
    refine Finset.card_bij (fun τ _ => e τ) ?_ ?_ ?_
    · intro τ hτ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, GoodPair, e] at hτ ⊢
      exact hτ
    · intro τ₁ _ τ₂ _ h; exact e.injective h
    · intro p hp
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, GoodPair] at hp ⊢
      simpa [e, hne] using hp
  rw [hbij]
  have hfiber : ∀ τ' : {b : B // b ≠ y₂} → Fin K,
      ((Finset.univ : Finset (Fin K)).filter
        (fun m => ¬Disjoint (int y₁ (τ' ⟨y₁, hne⟩)) (int y₂ m))).card ≤ m_sz := by
    intro τ'
    let A := int y₁ (τ' ⟨y₁, hne⟩)
    let M_hit := (Finset.univ : Finset (Fin K)).filter (fun m => ¬Disjoint A (int y₂ m))
    have hsub : M_hit ⊆ A.biUnion (fun v => (Finset.univ : Finset (Fin K)).filter (fun m => v ∈ int y₂ m)) := by
      intro m hm
      have hnd := (Finset.mem_filter.mp hm).2
      rw [Finset.not_disjoint_iff] at hnd
      rcases hnd with ⟨v, hvA, hv2⟩
      exact Finset.mem_biUnion.mpr ⟨v, hvA, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv2⟩⟩
    calc
      M_hit.card ≤ (A.biUnion (fun v => (Finset.univ : Finset (Fin K)).filter (fun m => v ∈ int y₂ m))).card :=
            Finset.card_le_card hsub
      _ ≤ ∑ v ∈ A, ((Finset.univ : Finset (Fin K)).filter (fun m => v ∈ int y₂ m)).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ A, 1 := by
            refine Finset.sum_le_sum fun v _ => ?_
            rw [Finset.card_le_one]
            intro m₁ hm₁ m₂ hm₂
            by_contra hmne
            exact Finset.disjoint_left.mp (hdisj y₂ m₁ m₂ hmne)
              (Finset.mem_filter.mp hm₁).2 (Finset.mem_filter.mp hm₂).2
      _ = A.card := by simp
      _ ≤ m_sz := hcard _
  have hsum_eq : GoodPair.card = ∑ τ' : {b : B // b ≠ y₂} → Fin K,
      ((Finset.univ : Finset (Fin K)).filter
        (fun m => ¬Disjoint (int y₁ (τ' ⟨y₁, hne⟩)) (int y₂ m))).card := by
    unfold GoodPair
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun τ' _ => ?_
    rw [Finset.card_filter]
  have hcard_sub : Fintype.card ({b : B // b ≠ y₂} → Fin K) = K ^ (Fintype.card B - 1) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    have h1 : Fintype.card {b : B // b ≠ y₂} = (Finset.univ.erase y₂).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr {
        toFun := fun b => ⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩⟩
        invFun := fun b => ⟨b.1, (Finset.mem_erase.mp b.2).1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
      }
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ y₂), Finset.card_univ]
  rw [hsum_eq]
  calc
    ∑ τ' : {b : B // b ≠ y₂} → Fin K,
        ((Finset.univ : Finset (Fin K)).filter
          (fun m => ¬Disjoint (int y₁ (τ' ⟨y₁, hne⟩)) (int y₂ m))).card
        ≤ ∑ _τ' : {b : B // b ≠ y₂} → Fin K, m_sz := Finset.sum_le_sum fun τ' _ => hfiber τ'
    _ = Fintype.card ({b : B // b ≠ y₂} → Fin K) * m_sz := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ = m_sz * K ^ (Fintype.card B - 1) := by rw [hcard_sub, mul_comm]

/-- Greedy packing of `k` pairwise interior-disjoint tuples from `Good ⊆ (B → Fin K)`
(`powers.tex`, lines 374–376). -/
private lemma greedy_disjoint_tuples {B : Type*} [Fintype B] [DecidableEq B] {n K m_sz : ℕ}
    (k : ℕ)
    (int : B → Fin K → Finset (Fin n))
    (hdisj : ∀ y, ∀ m₁ m₂ : Fin K, m₁ ≠ m₂ → Disjoint (int y m₁) (int y m₂))
    (hunion_card : ∀ τ : B → Fin K, (Finset.univ.biUnion (fun y : B => int y (τ y))).card ≤ m_sz)
    (Good : Finset (B → Fin K))
    (hGood_big : (k - 1) * m_sz * Fintype.card B * K ^ (Fintype.card B - 1) < Good.card) :
    ∃ T : Fin k → (B → Fin K),
      (∀ a : Fin k, T a ∈ Good) ∧
      ∀ a₁ a₂ : Fin k, a₁ ≠ a₂ → ∀ y₁ y₂ : B, Disjoint (int y₁ (T a₁ y₁)) (int y₂ (T a₂ y₂)) := by
  classical
  suffices hstep : ∀ r : ℕ, r ≤ k →
      ∃ T : Fin r → (B → Fin K),
        (∀ a : Fin r, T a ∈ Good) ∧
        ∀ a₁ a₂ : Fin r, a₁ ≠ a₂ → ∀ y₁ y₂ : B, Disjoint (int y₁ (T a₁ y₁)) (int y₂ (T a₂ y₂)) by
    exact hstep k le_rfl
  intro r
  induction r with
  | zero =>
    intro _
    exact ⟨fun a => Fin.elim0 a, fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩
  | succ r ih =>
    intro hrk
    obtain ⟨T, hT_good, hT_disj⟩ := ih (Nat.le_of_succ_le hrk)
    let Forb : Finset (Fin n) :=
      Finset.univ.biUnion (fun a : Fin r => Finset.univ.biUnion (fun y : B => int y (T a y)))
    have hForb_card : Forb.card ≤ r * m_sz := by
      calc
        Forb.card ≤ ∑ a : Fin r, (Finset.univ.biUnion (fun y : B => int y (T a y))).card :=
              Finset.card_biUnion_le
        _ ≤ ∑ _a : Fin r, m_sz := Finset.sum_le_sum fun a _ => hunion_card (T a)
        _ = r * m_sz := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    let Hit : Finset (B → Fin K) :=
      Good.filter (fun τ => ∃ v ∈ Forb, ∃ y : B, v ∈ int y (τ y))
    have hHit_le : Hit.card ≤ r * m_sz * Fintype.card B * K ^ (Fintype.card B - 1) := by
      have hsub : Hit ⊆ Forb.biUnion (fun v => Finset.univ.biUnion (fun y : B =>
          (Finset.univ : Finset (B → Fin K)).filter (fun τ => v ∈ int y (τ y)))) := by
        intro τ hτ
        rcases (Finset.mem_filter.mp hτ).2 with ⟨v, hvF, y, hvy⟩
        exact Finset.mem_biUnion.mpr ⟨v, hvF, Finset.mem_biUnion.mpr
          ⟨y, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvy⟩⟩⟩
      calc
        Hit.card ≤ (Forb.biUnion (fun v => Finset.univ.biUnion (fun y : B =>
              (Finset.univ : Finset (B → Fin K)).filter (fun τ => v ∈ int y (τ y))))).card :=
              Finset.card_le_card hsub
        _ ≤ ∑ v ∈ Forb, (Finset.univ.biUnion (fun y : B =>
              (Finset.univ : Finset (B → Fin K)).filter (fun τ => v ∈ int y (τ y)))).card :=
              Finset.card_biUnion_le
        _ ≤ ∑ v ∈ Forb, ∑ y : B,
              ((Finset.univ : Finset (B → Fin K)).filter (fun τ => v ∈ int y (τ y))).card :=
              Finset.sum_le_sum fun v _ => Finset.card_biUnion_le
        _ ≤ ∑ _v ∈ Forb, ∑ _y : B, K ^ (Fintype.card B - 1) :=
              Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun y _ =>
                card_tuples_hit_vertex_le y (int y) (hdisj y) v
        _ = Forb.card * (Fintype.card B * K ^ (Fintype.card B - 1)) := by
              simp [Finset.sum_const, smul_eq_mul]
        _ ≤ (r * m_sz) * (Fintype.card B * K ^ (Fintype.card B - 1)) :=
              Nat.mul_le_mul_right _ hForb_card
        _ = r * m_sz * Fintype.card B * K ^ (Fintype.card B - 1) := by ring
    have hr_le : r ≤ k - 1 := by omega
    have hHit_lt : Hit.card < Good.card := lt_of_le_of_lt hHit_le
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hr_le))) hGood_big)
    have hsdiff_ne : (Good \ Hit).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
      change 0 < Good.card - Hit.card
      omega
    obtain ⟨τ_new, hτ_mem⟩ := hsdiff_ne
    have hτ_good : τ_new ∈ Good := (Finset.mem_sdiff.mp hτ_mem).1
    have hτ_not_hit : τ_new ∉ Hit := (Finset.mem_sdiff.mp hτ_mem).2
    have hτ_disj_Forb : ∀ (a : Fin r) (y₁ y₂ : B), Disjoint (int y₁ (T a y₁)) (int y₂ (τ_new y₂)) := by
      intro a y₁ y₂
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      apply hτ_not_hit
      refine Finset.mem_filter.mpr ⟨hτ_good, v, ?_, y₂, hv2⟩
      exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨y₁, Finset.mem_univ _, hv1⟩⟩
    refine ⟨Fin.snoc T τ_new, ?_, ?_⟩
    · intro a
      refine Fin.lastCases (by simpa using hτ_good) (fun a' => by simpa using hT_good a') a
    · intro a₁ a₂ hne y₁ y₂
      revert hne
      refine Fin.lastCases ?_ (fun a₁' => ?_) a₁
      · refine Fin.lastCases (fun h => False.elim (h rfl)) (fun a₂' _ => ?_) a₂
        simpa using (hτ_disj_Forb a₂' y₂ y₁).symm
      · refine Fin.lastCases (fun _ => ?_) (fun a₂' hne' => ?_) a₂
        · simpa using hτ_disj_Forb a₁' y₁ y₂
        · have hne'' : a₁' ≠ a₂' := fun h => hne' (congrArg Fin.castSucc h)
          simpa using hT_disj a₁' a₂' hne'' y₁ y₂

/-- Assemble a prescribed copy of `P.piecePower k` in `H.hostG` from clean groups `G`,
`k` pairwise interior-disjoint clean member tuples `T`, and `R > |V(P.piecePower k)|` disjoint
realisations of `U` for each tuple (`powers.tex`, lines 376–380). -/
private lemma assemble_piecePower_copy {n k K R : ℕ} (hk_pos : 1 ≤ k)
    (H : PrunedHost n) (P : ConnectedPiece I)
    {U : Finset I} (hU : P.IsConnectedSub U) (flip : Bool)
    (hbNbr_inj : Function.Injective (P.boundaryNbr hU))
    (xU : U → Fin n) (f : ∀ z : U, Fin (P.r z.1) → Fin n)
    (hxU_inj : Function.Injective xU)
    (hf_inj : ∀ z : U, Function.Injective (f z))
    (hf_disj : ∀ z₁ z₂ : U, ∀ (i₁ : Fin (P.r z₁.1)) (i₂ : Fin (P.r z₂.1)), z₁ ≠ z₂ → f z₁ i₁ ≠ f z₂ i₂)
    (hxU_f : ∀ (z₁ z₂ : U) (i : Fin (P.r z₂.1)), xU z₁ ≠ f z₂ i)
    (G : ∀ y : P.boundaryExt U, RegGroup H P (P.compAt hU y) (P.compAt_isConnectedSub hU y) K flip)
    (hG_ref : ∀ y : P.boundaryExt U,
      (G y).refImg ⟨y.1, P.mem_compAt_self hU y⟩ = xU (P.boundaryNbr hU y))
    (hG_nr_f : ∀ (y : P.boundaryExt U) (z : U) (i : Fin (P.r z.1)),
      f z i ∉ (G y).nonrefRoots ⟨y.1, P.mem_compAt_self hU y⟩)
    (hG_nr_ref : ∀ y₁ y₂ : P.boundaryExt U,
      xU (P.boundaryNbr hU y₂) ∉ (G y₁).nonrefRoots ⟨y₁.1, P.mem_compAt_self hU y₁⟩)
    (hG_nr_disj : ∀ y₁ y₂ : P.boundaryExt U, y₁ ≠ y₂ →
      Disjoint ((G y₁).nonrefRoots ⟨y₁.1, P.mem_compAt_self hU y₁⟩)
        ((G y₂).nonrefRoots ⟨y₂.1, P.mem_compAt_self hU y₂⟩))
    (T : Fin k → (P.boundaryExt U → Fin K))
    (hT_int_f : ∀ (a : Fin k) (y : P.boundaryExt U) (z : U) (i : Fin (P.r z.1)),
      f z i ∉ (G y).memberInterior (T a y))
    (hT_int_ref : ∀ (a : Fin k) (y₁ y₂ : P.boundaryExt U),
      xU (P.boundaryNbr hU y₂) ∉ (G y₁).memberInterior (T a y₁))
    (hT_int_nr : ∀ (a : Fin k) (y₁ y₂ : P.boundaryExt U),
      Disjoint ((G y₁).memberInterior (T a y₁))
        ((G y₂).nonrefRoots ⟨y₂.1, P.mem_compAt_self hU y₂⟩))
    (hT_int_same : ∀ (a : Fin k) (y₁ y₂ : P.boundaryExt U), y₁ ≠ y₂ →
      Disjoint ((G y₁).memberInterior (T a y₁)) ((G y₂).memberInterior (T a y₂)))
    (hT_int_diff : ∀ (a₁ a₂ : Fin k), a₁ ≠ a₂ → ∀ y₁ y₂ : P.boundaryExt U,
      Disjoint ((G y₁).memberInterior (T a₁ y₁)) ((G y₂).memberInterior (T a₂ y₂)))
    (hR_big : Fintype.card (P.PiecePowerVertex k) < R)
    (hR_real : ∀ a : Fin k, HasDisjointRealisations H.hostG P U hU flip f
      (fun y => (G y).memberY ⟨y.1, P.mem_compAt_self hU y⟩ (T a y)) R) :
    HasPrescribedCopy H.hostG (P.piecePower k) flip := by
  classical
  -- Step 1: Collect all already-fixed vertices (all roots + all chosen component interiors).
  let allLabels : Finset (Fin n) :=
    Finset.univ.biUnion (fun z : U => Finset.univ.image (fun i : Fin (P.r z.1) => f z i))
  let allRefs : Finset (Fin n) :=
    Finset.univ.image (fun y : P.boundaryExt U => xU (P.boundaryNbr hU y))
  let allNonRefs : Finset (Fin n) :=
    Finset.univ.biUnion (fun y : P.boundaryExt U => (G y).nonrefRoots ⟨y.1, P.mem_compAt_self hU y⟩)
  let allCompInts : Finset (Fin n) :=
    Finset.univ.biUnion (fun a : Fin k => Finset.univ.biUnion (fun y : P.boundaryExt U =>
      (G y).memberInterior (T a y)))
  let BaseForb : Finset (Fin n) := allLabels ∪ allRefs ∪ allNonRefs ∪ allCompInts
  -- Step 2: Bound `BaseForb.card + (k - 1) * U.card ≤ Fintype.card (P.PiecePowerVertex k) < R`.
  have hBaseForb_le : BaseForb.card + (k - 1) * U.card ≤ Fintype.card (P.PiecePowerVertex k) := by
    let compOfNotMem : ∀ w : I, w ∉ U → P.boundaryExt U :=
      fun w hw => (P.exists_compAt_of_notMem hU hw).choose
    have hcomp_mem : ∀ w (hw : w ∉ U), w ∈ P.compAt hU (compOfNotMem w hw) :=
      fun w hw => (P.exists_compAt_of_notMem hU hw).choose_spec
    -- Bound each piece of `BaseForb` directly against `PiecePowerVertex k`!
    have hlbl : allLabels.card ≤ ∑ z ∈ U, P.r z := by
      calc
        allLabels.card ≤ ∑ z : U, (Finset.univ.image (fun i : Fin (P.r z.1) => f z i)).card :=
              Finset.card_biUnion_le
        _ ≤ ∑ z : U, (Finset.univ : Finset (Fin (P.r z.1))).card :=
              Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ = ∑ z ∈ U, P.r z := by
              rw [← Finset.sum_attach U (fun z => P.r z)]
              refine Finset.sum_congr rfl fun z _ => by simp
    have href_nr : (allRefs ∪ allNonRefs).card ≤ ∑ y : P.boundaryExt U, ∑ z ∈ P.compAt hU y, P.r z := by
      have h1 : (allRefs ∪ allNonRefs).card ≤
          (Finset.univ.biUnion (fun y : P.boundaryExt U =>
            Finset.univ.image (fun r : Σ z : P.compAt hU y, Fin (P.r z.1) => (G y).1 (Sum.inl r)))).card := by
        refine Finset.card_le_card fun v hv => ?_
        rw [Finset.mem_biUnion]
        rcases Finset.mem_union.mp hv with hvR | hvN
        · rcases Finset.mem_image.mp hvR with ⟨y, _, rfl⟩
          refine ⟨y, Finset.mem_univ _, Finset.mem_image.mpr
            ⟨refRootOf P (P.compAt_isConnectedSub hU y) ⟨y.1, P.mem_compAt_self hU y⟩,
              Finset.mem_univ _, hG_ref y⟩⟩
        · rcases Finset.mem_biUnion.mp hvN with ⟨y, _, hvy⟩
          unfold RegGroup.nonrefRoots at hvy
          rcases Finset.mem_image.mp hvy with ⟨r, _, rfl⟩
          exact ⟨y, Finset.mem_univ _, Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩⟩
      calc
        (allRefs ∪ allNonRefs).card
            ≤ ∑ y : P.boundaryExt U,
                (Finset.univ.image (fun r : Σ z : P.compAt hU y, Fin (P.r z.1) => (G y).1 (Sum.inl r))).card :=
              le_trans h1 Finset.card_biUnion_le
        _ ≤ ∑ y : P.boundaryExt U, (Finset.univ : Finset (Σ z : P.compAt hU y, Fin (P.r z.1))).card :=
              Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ = ∑ y : P.boundaryExt U, ∑ z ∈ P.compAt hU y, P.r z := by
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.card_univ, Fintype.card_sigma, ← Finset.sum_attach (P.compAt hU y) (fun z => P.r z)]
              refine Finset.sum_congr rfl fun _ _ => by simp
    have hroots_sum : ∑ z ∈ U, P.r z + ∑ y : P.boundaryExt U, ∑ z ∈ P.compAt hU y, P.r z =
        ∑ z : I, P.r z := by
      have hpart_disj : Disjoint U (Finset.univ.biUnion (fun y : P.boundaryExt U => P.compAt hU y)) := by
        rw [Finset.disjoint_biUnion_right]
        exact fun y _ => P.disjoint_compAt_left hU y
      have hpart_univ : U ∪ Finset.univ.biUnion (fun y : P.boundaryExt U => P.compAt hU y) = Finset.univ := by
        ext w; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
        by_cases hw : w ∈ U
        · exact Or.inl hw
        · exact Or.inr (P.exists_compAt_of_notMem hU hw)
      rw [← Finset.sum_biUnion (fun y₁ _ y₂ _ hne => P.disjoint_compAt hU hne),
        ← Finset.sum_union hpart_disj, hpart_univ]
    have hcomp_sum : ∑ y : P.boundaryExt U, (P.compAt hU y).card + U.card = Fintype.card I := by
      have hpart_disj : Disjoint U (Finset.univ.biUnion (fun y : P.boundaryExt U => P.compAt hU y)) := by
        rw [Finset.disjoint_biUnion_right]
        exact fun y _ => P.disjoint_compAt_left hU y
      have hpart_univ : U ∪ Finset.univ.biUnion (fun y : P.boundaryExt U => P.compAt hU y) = Finset.univ := by
        ext w; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
        by_cases hw : w ∈ U
        · exact Or.inl hw
        · exact Or.inr (P.exists_compAt_of_notMem hU hw)
      have hc := congrArg Finset.card hpart_univ
      rw [Finset.card_union_of_disjoint hpart_disj,
        Finset.card_biUnion (fun y₁ _ y₂ _ hne => P.disjoint_compAt hU hne), Finset.card_univ] at hc
      omega
    have hCompInts_le : allCompInts.card ≤ k * ∑ y : P.boundaryExt U, (P.compAt hU y).card := by
      calc
        allCompInts.card ≤ ∑ a : Fin k,
            (Finset.univ.biUnion (fun y : P.boundaryExt U => (G y).memberInterior (T a y))).card :=
              Finset.card_biUnion_le
        _ ≤ ∑ a : Fin k, ∑ y : P.boundaryExt U, ((G y).memberInterior (T a y)).card :=
              Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
        _ = ∑ _a : Fin k, ∑ y : P.boundaryExt U, (P.compAt hU y).card :=
              Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y _ => (G y).card_memberInterior (T a y)
        _ = k * ∑ y : P.boundaryExt U, (P.compAt hU y).card := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hBase_le : BaseForb.card ≤ ∑ z : I, P.r z + k * ∑ y : P.boundaryExt U, (P.compAt hU y).card := by
      have h1 : BaseForb.card ≤ (allLabels ∪ (allRefs ∪ allNonRefs) ∪ allCompInts).card := by
        refine Finset.card_le_card fun v hv => ?_
        simp only [BaseForb, Finset.mem_union] at hv ⊢
        tauto
      have h2 := le_trans (Finset.card_union_le (allLabels ∪ (allRefs ∪ allNonRefs)) allCompInts)
        (Nat.add_le_add_right (Finset.card_union_le allLabels (allRefs ∪ allNonRefs)) _)
      omega
    have hVpow : Fintype.card (P.PiecePowerVertex k) = (∑ z : I, P.r z) + k * Fintype.card I := by
      unfold ConnectedPiece.PiecePowerVertex
      rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
      congr 1
      refine Finset.sum_congr rfl fun z _ => by simp
    rw [hVpow]
    have hU_mul : (k - 1) * U.card ≤ k * U.card := Nat.mul_le_mul_right _ (by omega)
    have hmul_sum : k * ∑ y : P.boundaryExt U, (P.compAt hU y).card + k * U.card = k * Fintype.card I := by
      rw [← mul_add, hcomp_sum]
    omega
  -- Step 3: Greedily pick `Φ : Fin k → (U → Fin n)` avoiding `BaseForb` and all earlier `Φ b(U)`!
  have hex_Φ : ∀ r : ℕ, (hrk : r ≤ k) →
      ∃ Φ : Fin r → (U → Fin n),
        (∀ a : Fin r, IsRealisation H.hostG P U hU flip f
          (fun y => (G y).memberY ⟨y.1, P.mem_compAt_self hU y⟩ (T ⟨a.1, lt_of_lt_of_le a.2 hrk⟩ y)) (Φ a)) ∧
        (∀ a : Fin r, ∀ z : U, Φ a z ∉ BaseForb) ∧
        (∀ a₁ a₂ : Fin r, a₁ ≠ a₂ → ∀ z₁ z₂ : U, Φ a₁ z₁ ≠ Φ a₂ z₂) := by
    intro r
    induction r with
    | zero =>
      intro _
      exact ⟨fun a => Fin.elim0 a, fun a => Fin.elim0 a, fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩
    | succ r ih =>
      intro hrk
      obtain ⟨Φ, hΦ_real, hΦ_forb, hΦ_disj⟩ := ih (Nat.le_of_succ_le hrk)
      let a_cur : Fin k := ⟨r, hrk⟩
      obtain ⟨Ψ, hΨ_real, hΨ_disj⟩ := hR_real a_cur
      let Prev : Finset (Fin n) := Finset.univ.biUnion (fun b : Fin r => Finset.univ.image (Φ b))
      let Forb_r : Finset (Fin n) := BaseForb ∪ Prev
      have hForb_r_lt : Forb_r.card < R := by
        have hPrev : Prev.card ≤ r * U.card := by
          calc
            Prev.card ≤ ∑ b : Fin r, (Finset.univ.image (Φ b)).card := Finset.card_biUnion_le
            _ ≤ ∑ _b : Fin r, U.card := Finset.sum_le_sum fun _ _ =>
                  le_trans Finset.card_image_le (by simp)
            _ = r * U.card := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        have hr_le : r ≤ k - 1 := by omega
        have h1 : Forb_r.card ≤ BaseForb.card + (k - 1) * U.card :=
          le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left (le_trans hPrev (Nat.mul_le_mul_right _ hr_le)) _)
        omega
      -- By pigeonhole, some `i : Fin R` has `∀ z : U, Ψ i z ∉ Forb_r`!
      let HitIdx := (Finset.univ : Finset (Fin R)).filter (fun i => ∃ z : U, Ψ i z ∈ Forb_r)
      have hHitIdx_le : HitIdx.card ≤ Forb_r.card := by
        let pickV : Fin R → Fin n := fun i =>
          if h : ∃ z : U, Ψ i z ∈ Forb_r then Ψ i h.choose else ⟨0, H.n_pos⟩
        refine Finset.card_le_card_of_injOn pickV ?_ ?_
        · intro i hi
          have hex := (Finset.mem_filter.mp hi).2
          simp only [Finset.mem_coe, pickV, hex, ↓reduceDIte]
          exact hex.choose_spec
        · intro i₁ hi₁ i₂ hi₂ heq
          have hex1 := (Finset.mem_filter.mp hi₁).2
          have hex2 := (Finset.mem_filter.mp hi₂).2
          simp only [pickV, hex1, hex2, ↓reduceDIte] at heq
          by_contra hne
          exact hΨ_disj i₁ i₂ hne hex1.choose hex2.choose heq
      have hfree_ne : ((Finset.univ : Finset (Fin R)) \ HitIdx).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
          Finset.card_univ, Fintype.card_fin]
        change 0 < R - HitIdx.card
        omega
      obtain ⟨i₀, hi₀⟩ := hfree_ne
      have hi₀_clean : ∀ z : U, Ψ i₀ z ∉ Forb_r := by
        intro z hz
        exact (Finset.mem_sdiff.mp hi₀).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, hz⟩)
      refine ⟨Fin.snoc Φ (Ψ i₀), ?_, ?_, ?_⟩
      · intro a
        refine Fin.lastCases (by simpa [a_cur] using hΨ_real i₀) (fun b => by simpa using hΦ_real b) a
      · intro a z
        refine Fin.lastCases (fun h => hi₀_clean z (Finset.mem_union_left Prev (by simpa using h)))
          (fun b h => hΦ_forb b z (by simpa using h)) a
      · intro a₁ a₂ hne z₁ z₂
        revert hne
        refine Fin.lastCases ?_ (fun b₁ => ?_) a₁
        · refine Fin.lastCases (fun h => False.elim (h rfl)) (fun b₂ _ => ?_) a₂
          intro heq
          simp only [Fin.snoc_last, Fin.snoc_castSucc] at heq
          exact hi₀_clean z₁ (Finset.mem_union_right BaseForb (Finset.mem_biUnion.mpr
            ⟨b₂, Finset.mem_univ _, Finset.mem_image.mpr ⟨z₂, Finset.mem_univ _, heq.symm⟩⟩))
        · refine Fin.lastCases (fun _ => ?_) (fun b₂ hne' => ?_) a₂
          · intro heq
            simp only [Fin.snoc_last, Fin.snoc_castSucc] at heq
            exact hi₀_clean z₂ (Finset.mem_union_right BaseForb (Finset.mem_biUnion.mpr
              ⟨b₁, Finset.mem_univ _, Finset.mem_image.mpr ⟨z₁, Finset.mem_univ _, heq⟩⟩))
          · have hne'' : b₁ ≠ b₂ := fun h => hne' (congrArg Fin.castSucc h)
            simpa using hΦ_disj b₁ b₂ hne'' z₁ z₂
  obtain ⟨Φ, hΦ_real, hΦ_forb, hΦ_disj⟩ := hex_Φ k le_rfl
  -- Step 4: Define the vertex map `gFun : P.PiecePowerVertex k → Fin n` and verify `HasPrescribedCopy`!
  let compOf : ∀ w : I, w ∉ U → P.boundaryExt U :=
    fun w hw => (P.exists_compAt_of_notMem hU hw).choose
  have hcomp_mem : ∀ w (hw : w ∉ U), w ∈ P.compAt hU (compOf w hw) :=
    fun w hw => (P.exists_compAt_of_notMem hU hw).choose_spec
  have hcomp_uniq : ∀ {w : I} (hw : w ∉ U) (y : P.boundaryExt U), w ∈ P.compAt hU y → y = compOf w hw := by
    intro w hw y hwy
    by_contra hne
    exact Finset.disjoint_left.mp (P.disjoint_compAt hU hne) hwy (hcomp_mem w hw)
  have hG_congr : ∀ {y₁ y₂ : P.boundaryExt U} (hy : y₁ = y₂) {z : I}
      (hz₁ : z ∈ P.compAt hU y₁) (hz₂ : z ∈ P.compAt hU y₂),
      (∀ i, (G y₁).1 (Sum.inl ⟨⟨z, hz₁⟩, i⟩) = (G y₂).1 (Sum.inl ⟨⟨z, hz₂⟩, i⟩)) ∧
      (∀ a, (G y₁).1 (Sum.inr (T a y₁, ⟨z, hz₁⟩)) = (G y₂).1 (Sum.inr (T a y₂, ⟨z, hz₂⟩))) := by
    intro y₁ y₂ hy; subst hy; intro _ _ _; exact ⟨fun _ => rfl, fun _ => rfl⟩
  let gFun : P.PiecePowerVertex k → Fin n
    | Sum.inl ⟨z, i⟩ =>
        if hz : z ∈ U then f ⟨z, hz⟩ i
        else (G (compOf z hz)).1 (Sum.inl ⟨⟨z, hcomp_mem z hz⟩, i⟩)
    | Sum.inr (a, z) =>
        if hz : z ∈ U then Φ a ⟨z, hz⟩
        else (G (compOf z hz)).1 (Sum.inr (T a (compOf z hz), ⟨z, hcomp_mem z hz⟩))
  -- Helper: classify root image outside `U` into either `refImg` or `nonrefRoots`.
  have hroot_mem_refs_or_nr : ∀ {z : I} (hz : z ∉ U) (i : Fin (P.r z)),
      let y := compOf z hz
      (⟨⟨z, hcomp_mem z hz⟩, i⟩ = refRootOf P (P.compAt_isConnectedSub hU y) ⟨y.1, P.mem_compAt_self hU y⟩ ∧
        gFun (Sum.inl ⟨z, i⟩) = xU (P.boundaryNbr hU y)) ∨
      gFun (Sum.inl ⟨z, i⟩) ∈ (G y).nonrefRoots ⟨y.1, P.mem_compAt_self hU y⟩ := by
    intro z hz i y
    let r : Σ w : P.compAt hU y, Fin ((P.restrictSub (P.compAt hU y) (P.compAt_isConnectedSub hU y)).r w) :=
      ⟨⟨z, hcomp_mem z hz⟩, i⟩
    by_cases hr : r = refRootOf P (P.compAt_isConnectedSub hU y) ⟨y.1, P.mem_compAt_self hU y⟩
    · left
      refine ⟨hr, ?_⟩
      simp only [gFun, hz, ↓reduceDIte]
      change (G y).1 (Sum.inl r) = xU (P.boundaryNbr hU y)
      rw [hr]
      exact hG_ref y
    · right
      simp only [gFun, hz, ↓reduceDIte]
      change (G y).1 (Sum.inl r) ∈ (G y).nonrefRoots ⟨y.1, P.mem_compAt_self hU y⟩
      unfold RegGroup.nonrefRoots
      exact Finset.mem_image.mpr ⟨r, Finset.mem_erase.mpr ⟨hr, Finset.mem_univ _⟩, rfl⟩
  -- Helper: every `gFun (Sum.inl _)` and `gFun (Sum.inr (a, z))` (for `z ∉ U`) lies in `BaseForb`.
  have hroot_in_Base : ∀ r : Σ z : I, Fin (P.r z), gFun (Sum.inl r) ∈ BaseForb := by
    rintro ⟨z, i⟩
    by_cases hz : z ∈ U
    · simp only [gFun, hz, ↓reduceDIte]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨⟨z, hz⟩, Finset.mem_univ _, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)))
    · rcases hroot_mem_refs_or_nr hz i with ⟨_, heq⟩ | hnr
      · rw [heq]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨compOf z hz, Finset.mem_univ _, rfl⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨compOf z hz, Finset.mem_univ _, hnr⟩))
  have hcomp_in_Base : ∀ (a : Fin k) {z : I} (hz : z ∉ U), gFun (Sum.inr (a, z)) ∈ BaseForb := by
    intro a z hz
    simp only [gFun, hz, ↓reduceDIte]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨compOf z hz, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨⟨z, hcomp_mem z hz⟩, Finset.mem_univ _, rfl⟩⟩⟩)
  -- Verify homomorphism `hhom`.
  have hhom : ∀ u v, (P.piecePower k).graph.Adj u v → H.hostG.graph.Adj (gFun u) (gFun v) := by
    intro u v hadj
    cases u with
    | inl r₁ =>
      cases v with
      | inl r₂ => exact False.elim hadj
      | inr az =>
        rcases r₁ with ⟨z₁, i₁⟩; rcases az with ⟨a, z₂⟩
        have hz : z₁ = z₂ := hadj
        subst hz
        by_cases hU1 : z₁ ∈ U
        · simp only [gFun, hU1, ↓reduceDIte]
          exact H.hostG.graph.symm.symm _ _ ((hΦ_real a).2.2.2.1 ⟨z₁, hU1⟩ i₁)
        · simp only [gFun, hU1, ↓reduceDIte]
          exact H.subH_le ((G (compOf z₁ hU1)).2.1 _ _ rfl)
    | inr az =>
      cases v with
      | inl r₂ =>
        rcases az with ⟨a, z₁⟩; rcases r₂ with ⟨z₂, i₂⟩
        have hz : z₁ = z₂ := hadj
        subst hz
        by_cases hU1 : z₁ ∈ U
        · simp only [gFun, hU1, ↓reduceDIte]
          exact (hΦ_real a).2.2.2.1 ⟨z₁, hU1⟩ i₂
        · simp only [gFun, hU1, ↓reduceDIte]
          exact H.subH_le ((G (compOf z₁ hU1)).2.1 _ _ rfl)
      | inr bw =>
        rcases az with ⟨a, z₁⟩; rcases bw with ⟨b, z₂⟩
        rcases hadj with ⟨rfl, ht⟩
        by_cases hU1 : z₁ ∈ U
        · by_cases hU2 : z₂ ∈ U
          · simp only [gFun, hU1, hU2, ↓reduceDIte]
            exact (hΦ_real a).2.2.1 ⟨z₁, hU1⟩ ⟨z₂, hU2⟩ ht
          · simp only [gFun, hU1, hU2, ↓reduceDIte]
            have hz₂_ext : z₂ ∈ P.boundaryExt U := P.mem_boundaryExt_iff.mpr ⟨hU2, z₁, hU1, ht⟩
            let y : P.boundaryExt U := ⟨z₂, hz₂_ext⟩
            have hy_eq : compOf z₂ hU2 = y := (hcomp_uniq hU2 y (P.mem_compAt_self hU y)).symm
            have hnbr : (⟨z₁, hU1⟩ : U) = P.boundaryNbr hU y :=
              Subtype.ext (P.eq_boundaryNbr_of_adj hU y hU1 ht)
            have hcut := (hΦ_real a).2.2.2.2.1 y
            rw [← hnbr] at hcut
            have heq_y : (G (compOf z₂ hU2)).1 (Sum.inr (T a (compOf z₂ hU2), ⟨z₂, hcomp_mem z₂ hU2⟩)) =
                (G y).memberY ⟨y.1, P.mem_compAt_self hU y⟩ (T a y) :=
              (hG_congr hy_eq (hcomp_mem z₂ hU2) (P.mem_compAt_self hU y)).2 a
            rwa [heq_y]
        · by_cases hU2 : z₂ ∈ U
          · simp only [gFun, hU1, hU2, ↓reduceDIte]
            have hz₁_ext : z₁ ∈ P.boundaryExt U :=
              P.mem_boundaryExt_iff.mpr ⟨hU1, z₂, hU2, P.tree.symm.symm _ _ ht⟩
            let y : P.boundaryExt U := ⟨z₁, hz₁_ext⟩
            have hy_eq : compOf z₁ hU1 = y := (hcomp_uniq hU1 y (P.mem_compAt_self hU y)).symm
            have hnbr : (⟨z₂, hU2⟩ : U) = P.boundaryNbr hU y :=
              Subtype.ext (P.eq_boundaryNbr_of_adj hU y hU2 (P.tree.symm.symm _ _ ht))
            have hcut := (hΦ_real a).2.2.2.2.1 y
            rw [← hnbr] at hcut
            have heq_y : (G (compOf z₁ hU1)).1 (Sum.inr (T a (compOf z₁ hU1), ⟨z₁, hcomp_mem z₁ hU1⟩)) =
                (G y).memberY ⟨y.1, P.mem_compAt_self hU y⟩ (T a y) :=
              (hG_congr hy_eq (hcomp_mem z₁ hU1) (P.mem_compAt_self hU y)).2 a
            rw [heq_y]
            exact H.hostG.graph.symm.symm _ _ hcut
          · -- Both `z₁, z₂ ∉ U`: by `adj_downSubtree_exit`, they MUST lie in the SAME component `compOf z₁ hU1`!
            simp only [gFun, hU1, hU2, ↓reduceDIte]
            let y₁ := compOf z₁ hU1
            have hz₂_in_y1 : z₂ ∈ P.compAt hU y₁ := by
              by_contra hnot
              have hexit := P.adj_downSubtree_exit (P.boundaryNbr_adj hU y₁) (hcomp_mem z₁ hU1) ht hnot
              exact hU2 (hexit.2 ▸ (P.boundaryNbr hU y₁).2)
            have hy_eq : compOf z₂ hU2 = y₁ := (hcomp_uniq hU2 y₁ hz₂_in_y1).symm
            have hadj_C : ((P.restrictSub (P.compAt hU y₁) (P.compAt_isConnectedSub hU y₁)).piecePower K).graph.Adj
                (Sum.inr (T a y₁, ⟨z₁, hcomp_mem z₁ hU1⟩)) (Sum.inr (T a y₁, ⟨z₂, hz₂_in_y1⟩)) :=
              ⟨rfl, ht⟩
            have hstep := H.subH_le ((G y₁).2.1 _ _ hadj_C)
            have hrw : (G (compOf z₂ hU2)).1 (Sum.inr (T a (compOf z₂ hU2), ⟨z₂, hcomp_mem z₂ hU2⟩)) =
                (G y₁).1 (Sum.inr (T a y₁, ⟨z₂, hz₂_in_y1⟩)) :=
              (hG_congr hy_eq (hcomp_mem z₂ hU2) hz₂_in_y1).2 a
            rwa [hrw]
  -- Verify injectivity `hinj`.
  have hinj : Function.Injective gFun := by
    intro u v heq
    cases u with
    | inl r₁ =>
      cases v with
      | inl r₂ =>
        rcases r₁ with ⟨z₁, i₁⟩; rcases r₂ with ⟨z₂, i₂⟩
        by_cases hU1 : z₁ ∈ U
        · by_cases hU2 : z₂ ∈ U
          · simp only [gFun, hU1, hU2, ↓reduceDIte] at heq
            by_cases hz : z₁ = z₂
            · subst hz; have hi := hf_inj ⟨z₁, hU1⟩ heq; subst hi; rfl
            · exact False.elim (hf_disj ⟨z₁, hU1⟩ ⟨z₂, hU2⟩ i₁ i₂
                (fun h => hz (congrArg Subtype.val h)) heq)
          · exfalso
            rcases hroot_mem_refs_or_nr hU2 i₂ with ⟨_, hr⟩ | hnr
            · simp only [gFun, hU1, ↓reduceDIte] at heq
              exact hxU_f (P.boundaryNbr hU (compOf z₂ hU2)) ⟨z₁, hU1⟩ i₁ (hr.symm.trans heq.symm)
            · simp only [gFun, hU1, ↓reduceDIte] at heq
              exact hG_nr_f (compOf z₂ hU2) ⟨z₁, hU1⟩ i₁ (heq ▸ hnr)
        · by_cases hU2 : z₂ ∈ U
          · exfalso
            rcases hroot_mem_refs_or_nr hU1 i₁ with ⟨_, hr⟩ | hnr
            · simp only [gFun, hU2, ↓reduceDIte] at heq
              exact hxU_f (P.boundaryNbr hU (compOf z₁ hU1)) ⟨z₂, hU2⟩ i₂ (hr.symm.trans heq)
            · simp only [gFun, hU2, ↓reduceDIte] at heq
              exact hG_nr_f (compOf z₁ hU1) ⟨z₂, hU2⟩ i₂ (heq.symm ▸ hnr)
          · -- Both `z₁, z₂ ∉ U`: check if `compOf z₁ = compOf z₂`!
            by_cases hy : compOf z₁ hU1 = compOf z₂ hU2
            · simp only [gFun, hU1, hU2, ↓reduceDIte] at heq
              have hz₂_c1 : z₂ ∈ P.compAt hU (compOf z₁ hU1) := hy ▸ hcomp_mem z₂ hU2
              have heq' : (G (compOf z₁ hU1)).1 (Sum.inl ⟨⟨z₁, hcomp_mem z₁ hU1⟩, i₁⟩) =
                  (G (compOf z₁ hU1)).1 (Sum.inl ⟨⟨z₂, hz₂_c1⟩, i₂⟩) :=
                heq.trans ((hG_congr hy.symm (hcomp_mem z₂ hU2) hz₂_c1).1 i₂)
              have h1 := (G (compOf z₁ hU1)).2.2.1 heq'
              injection h1 with h2
              have hz : z₁ = z₂ := congrArg (fun p => p.1.1) h2
              subst hz
              have hi : i₁ = i₂ := eq_of_heq (Sigma.mk.inj h2).2
              subst hi; rfl
            · exfalso
              rcases hroot_mem_refs_or_nr hU1 i₁ with ⟨_, hr1⟩ | hnr1
              · rcases hroot_mem_refs_or_nr hU2 i₂ with ⟨_, hr2⟩ | hnr2
                · exact hy (hbNbr_inj (hxU_inj (hr1.symm.trans (heq.trans hr2))))
                · exact hG_nr_ref (compOf z₂ hU2) (compOf z₁ hU1) (hr1 ▸ heq ▸ hnr2)
              · rcases hroot_mem_refs_or_nr hU2 i₂ with ⟨_, hr2⟩ | hnr2
                · exact hG_nr_ref (compOf z₁ hU1) (compOf z₂ hU2) (hr2 ▸ heq.symm ▸ hnr1)
                · exact Finset.disjoint_left.mp (hG_nr_disj _ _ hy) hnr1 (heq ▸ hnr2)
      | inr az =>
        rcases r₁ with ⟨z₁, i₁⟩; rcases az with ⟨a, z₂⟩
        exfalso
        by_cases hU2 : z₂ ∈ U
        · simp only [gFun, hU2, ↓reduceDIte] at heq
          exact hΦ_forb a ⟨z₂, hU2⟩ (heq ▸ hroot_in_Base ⟨z₁, i₁⟩)
        · have hz₂_int : gFun (Sum.inr (a, z₂)) ∈ (G (compOf z₂ hU2)).memberInterior (T a (compOf z₂ hU2)) := by
            simp only [gFun, hU2, ↓reduceDIte]
            exact Finset.mem_image.mpr ⟨⟨z₂, hcomp_mem z₂ hU2⟩, Finset.mem_univ _, rfl⟩
          by_cases hU1 : z₁ ∈ U
          · simp only [gFun, hU1, ↓reduceDIte] at heq
            exact hT_int_f a (compOf z₂ hU2) ⟨z₁, hU1⟩ i₁ (heq ▸ hz₂_int)
          · rcases hroot_mem_refs_or_nr hU1 i₁ with ⟨_, hr1⟩ | hnr1
            · exact hT_int_ref a (compOf z₂ hU2) (compOf z₁ hU1) (hr1 ▸ heq ▸ hz₂_int)
            · exact Finset.disjoint_left.mp (hT_int_nr a (compOf z₂ hU2) (compOf z₁ hU1))
                hz₂_int (heq ▸ hnr1)
    | inr az =>
      cases v with
      | inl r₂ =>
        rcases az with ⟨a, z₁⟩; rcases r₂ with ⟨z₂, i₂⟩
        exfalso
        by_cases hU1 : z₁ ∈ U
        · simp only [gFun, hU1, ↓reduceDIte] at heq
          exact hΦ_forb a ⟨z₁, hU1⟩ (heq.symm ▸ hroot_in_Base ⟨z₂, i₂⟩)
        · have hz₁_int : gFun (Sum.inr (a, z₁)) ∈ (G (compOf z₁ hU1)).memberInterior (T a (compOf z₁ hU1)) := by
            simp only [gFun, hU1, ↓reduceDIte]
            exact Finset.mem_image.mpr ⟨⟨z₁, hcomp_mem z₁ hU1⟩, Finset.mem_univ _, rfl⟩
          by_cases hU2 : z₂ ∈ U
          · simp only [gFun, hU2, ↓reduceDIte] at heq
            exact hT_int_f a (compOf z₁ hU1) ⟨z₂, hU2⟩ i₂ (heq.symm ▸ hz₁_int)
          · rcases hroot_mem_refs_or_nr hU2 i₂ with ⟨_, hr2⟩ | hnr2
            · exact hT_int_ref a (compOf z₁ hU1) (compOf z₂ hU2) (hr2 ▸ heq.symm ▸ hz₁_int)
            · exact Finset.disjoint_left.mp (hT_int_nr a (compOf z₁ hU1) (compOf z₂ hU2))
                hz₁_int (heq.symm ▸ hnr2)
      | inr bw =>
        rcases az with ⟨a, z₁⟩; rcases bw with ⟨b, z₂⟩
        by_cases hU1 : z₁ ∈ U
        · by_cases hU2 : z₂ ∈ U
          · simp only [gFun, hU1, hU2, ↓reduceDIte] at heq
            by_cases hab : a = b
            · subst hab
              have hz := congrArg Subtype.val ((hΦ_real a).1 heq)
              subst hz; rfl
            · exact False.elim (hΦ_disj a b hab ⟨z₁, hU1⟩ ⟨z₂, hU2⟩ heq)
          · exfalso
            have h1 := hcomp_in_Base b hU2
            simp only [gFun, hU1, ↓reduceDIte] at heq
            exact hΦ_forb a ⟨z₁, hU1⟩ (heq ▸ h1)
        · by_cases hU2 : z₂ ∈ U
          · exfalso
            have h1 := hcomp_in_Base a hU1
            simp only [gFun, hU2, ↓reduceDIte] at heq
            exact hΦ_forb b ⟨z₂, hU2⟩ (heq.symm ▸ h1)
          · have hz₁_int : gFun (Sum.inr (a, z₁)) ∈ (G (compOf z₁ hU1)).memberInterior (T a (compOf z₁ hU1)) := by
              simp only [gFun, hU1, ↓reduceDIte]
              exact Finset.mem_image.mpr ⟨⟨z₁, hcomp_mem z₁ hU1⟩, Finset.mem_univ _, rfl⟩
            have hz₂_int : gFun (Sum.inr (b, z₂)) ∈ (G (compOf z₂ hU2)).memberInterior (T b (compOf z₂ hU2)) := by
              simp only [gFun, hU2, ↓reduceDIte]
              exact Finset.mem_image.mpr ⟨⟨z₂, hcomp_mem z₂ hU2⟩, Finset.mem_univ _, rfl⟩
            by_cases hab : a = b
            · subst hab
              by_cases hy : compOf z₁ hU1 = compOf z₂ hU2
              · simp only [gFun, hU1, hU2, ↓reduceDIte] at heq
                have hz₂_c1 : z₂ ∈ P.compAt hU (compOf z₁ hU1) := hy ▸ hcomp_mem z₂ hU2
                have heq' : (G (compOf z₁ hU1)).1 (Sum.inr (T a (compOf z₁ hU1), ⟨z₁, hcomp_mem z₁ hU1⟩)) =
                    (G (compOf z₁ hU1)).1 (Sum.inr (T a (compOf z₁ hU1), ⟨z₂, hz₂_c1⟩)) :=
                  heq.trans ((hG_congr hy.symm (hcomp_mem z₂ hU2) hz₂_c1).2 a)
                have h1 := (G (compOf z₁ hU1)).2.2.1 heq'
                injection h1 with h2
                have hz : z₁ = z₂ := congrArg (fun p => p.2.1) h2
                subst hz; rfl
              · exact False.elim (Finset.disjoint_left.mp (hT_int_same a _ _ hy) hz₁_int (heq ▸ hz₂_int))
            · exact False.elim (Finset.disjoint_left.mp (hT_int_diff a b hab _ _) hz₁_int (heq ▸ hz₂_int))
  -- Verify prescribed sides `hside`.
  have hside : ∀ v, H.hostG.side (gFun v) = xor ((P.piecePower k).side v) flip := by
    intro v
    cases v with
    | inl r =>
      rcases r with ⟨z, i⟩
      by_cases hU1 : z ∈ U
      · simp only [gFun, hU1, ↓reduceDIte]
        have hreal := hΦ_real ⟨0, hk_pos⟩
        have hadj := hreal.2.2.2.1 ⟨z, hU1⟩ i
        have hside_f : H.hostG.side (f ⟨z, hU1⟩ i) = !H.hostG.side (Φ ⟨0, hk_pos⟩ ⟨z, hU1⟩) :=
          Bool.eq_not_of_ne (H.hostG.proper hadj).symm
        rw [hside_f, hreal.2.1 ⟨z, hU1⟩]
        change (!(P.isA z ^^ flip)) = ((!P.isA z) ^^ flip)
        cases flip <;> cases P.isA z <;> rfl
      · simp only [gFun, hU1, ↓reduceDIte]
        exact (G (compOf z hU1)).2.2.2 (Sum.inl ⟨⟨z, hcomp_mem z hU1⟩, i⟩)
    | inr az =>
      rcases az with ⟨a, z⟩
      by_cases hU1 : z ∈ U
      · simp only [gFun, hU1, ↓reduceDIte]
        exact (hΦ_real a).2.1 ⟨z, hU1⟩
      · simp only [gFun, hU1, ↓reduceDIte]
        exact (G (compOf z hU1)).2.2.2 (Sum.inr (T a (compOf z hU1), ⟨z, hcomp_mem z hU1⟩))
  exact ⟨⟨gFun, fun hadj => hhom _ _ hadj⟩, hinj, hside⟩

/-- Whether boundary step `(a, b)` at exterior boundary position `y` is registered in `Reg y`. -/
private def RegAt {n K : ℕ} (H : PrunedHost n) (P : ConnectedPiece I) {U : Finset I}
    (hU : P.IsConnectedSub U) (flip : Bool)
    (Reg : ∀ y : P.boundaryExt U,
      Finset (RegGroup H P (P.compAt hU y) (P.compAt_isConnectedSub hU y) K flip))
    (y : P.boundaryExt U) (a b : Fin n) : Prop :=
  ∃ g ∈ Reg y, g.refImg ⟨y.1, P.mem_compAt_self hU y⟩ = a ∧
    ∃ m : Fin K, g.memberY ⟨y.1, P.mem_compAt_self hU y⟩ m = b

/-- Registered groups at `y` whose reference root image equals `a`. -/
private noncomputable def RegAtA {n K : ℕ} (H : PrunedHost n) (P : ConnectedPiece I) {U : Finset I}
    (hU : P.IsConnectedSub U) (flip : Bool)
    (Reg : ∀ y : P.boundaryExt U,
      Finset (RegGroup H P (P.compAt hU y) (P.compAt_isConnectedSub hU y) K flip))
    (y : P.boundaryExt U) (a : Fin n) :
    Finset (RegGroup H P (P.compAt hU y) (P.compAt_isConnectedSub hU y) K flip) := by
  classical exact (Reg y).filter (fun g => g.refImg ⟨y.1, P.mem_compAt_self hU y⟩ = a)

/-- Choice of one registered group at each exterior boundary position `y` consistent with `p.1`. -/
private abbrev RegGType {n K : ℕ} (H : PrunedHost n) (P : ConnectedPiece I) {U : Finset I}
    (hU : P.IsConnectedSub U) (flip : Bool)
    (Reg : ∀ y : P.boundaryExt U,
      Finset (RegGroup H P (P.compAt hU y) (P.compAt_isConnectedSub hU y) K flip))
    (p : (U → Fin n) × (∀ z : U, Fin (P.r z.1) → Fin n)) :=
  ∀ y : P.boundaryExt U, RegAtA H P hU flip Reg y (p.1 (P.boundaryNbr hU y))

/-- Boundary vertex tuple `t : B → Fin n` determined by group tuple `G` and member index tuple `τ`. -/
private noncomputable def regTOf {n K : ℕ} {H : PrunedHost n} {P : ConnectedPiece I} {U : Finset I}
    {hU : P.IsConnectedSub U} {flip : Bool}
    {Reg : ∀ y : P.boundaryExt U,
      Finset (RegGroup H P (P.compAt hU y) (P.compAt_isConnectedSub hU y) K flip)}
    {p : (U → Fin n) × (∀ z : U, Fin (P.r z.1) → Fin n)}
    (G : RegGType H P hU flip Reg p) (τ : P.boundaryExt U → Fin K) : P.boundaryExt U → Fin n :=
  fun y => (G y).1.memberY ⟨y.1, P.mem_compAt_self hU y⟩ (τ y)

/-- Constant `regLaw` weight of `(p, tOf G τ)` (independent of `τ`). -/
private noncomputable def regWeightG {n K : ℕ} (H : PrunedHost n) (P : ConnectedPiece I)
    {U : Finset I} (hU : P.IsConnectedSub U) (flip : Bool)
    (Reg : ∀ y : P.boundaryExt U,
      Finset (RegGroup H P (P.compAt hU y) (P.compAt_isConnectedSub hU y) K flip))
    (μ_in : ((U → Fin n) × (∀ z : U, Fin (P.r z.1) → Fin n)) → ℝ)
    (p : (U → Fin n) × (∀ z : U, Fin (P.r z.1) → Fin n))
    (_G : RegGType H P hU flip Reg p) : ℝ :=
  μ_in p * ∏ y : P.boundaryExt U, (1 / (H.degH (p.1 (P.boundaryNbr hU y)) : ℝ))

/-- Non-reference roots of the chosen groups `G` are disjoint from `p`'s labels, `p`'s boundary
neighbours, and each other. -/
private def RegCleanGroups {n K : ℕ} (H : PrunedHost n) (P : ConnectedPiece I) {U : Finset I}
    (hU : P.IsConnectedSub U) (flip : Bool)
    (Reg : ∀ y : P.boundaryExt U,
      Finset (RegGroup H P (P.compAt hU y) (P.compAt_isConnectedSub hU y) K flip))
    (p : (U → Fin n) × (∀ z : U, Fin (P.r z.1) → Fin n))
    (G : RegGType H P hU flip Reg p) : Prop :=
  (∀ (y : P.boundaryExt U) (z : U) (i : Fin (P.r z.1)),
    p.2 z i ∉ (G y).1.nonrefRoots ⟨y.1, P.mem_compAt_self hU y⟩) ∧
  (∀ y₁ y₂ : P.boundaryExt U,
    p.1 (P.boundaryNbr hU y₂) ∉ (G y₁).1.nonrefRoots ⟨y₁.1, P.mem_compAt_self hU y₁⟩) ∧
  (∀ y₁ y₂ : P.boundaryExt U, y₁ ≠ y₂ →
    Disjoint ((G y₁).1.nonrefRoots ⟨y₁.1, P.mem_compAt_self hU y₁⟩)
      ((G y₂).1.nonrefRoots ⟨y₂.1, P.mem_compAt_self hU y₂⟩))

/-- Member interiors of `(G, τ)` are disjoint from `p`'s labels, `p`'s boundary neighbours,
all non-reference roots of `G`, and each other. -/
private def RegCleanMembers {n K : ℕ} (H : PrunedHost n) (P : ConnectedPiece I) {U : Finset I}
    (hU : P.IsConnectedSub U) (flip : Bool)
    (Reg : ∀ y : P.boundaryExt U,
      Finset (RegGroup H P (P.compAt hU y) (P.compAt_isConnectedSub hU y) K flip))
    (p : (U → Fin n) × (∀ z : U, Fin (P.r z.1) → Fin n))
    (G : RegGType H P hU flip Reg p) (τ : P.boundaryExt U → Fin K) : Prop :=
  (∀ (y : P.boundaryExt U) (z : U) (i : Fin (P.r z.1)),
    p.2 z i ∉ (G y).1.memberInterior (τ y)) ∧
  (∀ y₁ y₂ : P.boundaryExt U,
    p.1 (P.boundaryNbr hU y₂) ∉ (G y₁).1.memberInterior (τ y₁)) ∧
  (∀ y₁ y₂ : P.boundaryExt U,
    Disjoint ((G y₁).1.memberInterior (τ y₁))
      ((G y₂).1.nonrefRoots ⟨y₂.1, P.mem_compAt_self hU y₂⟩)) ∧
  (∀ y₁ y₂ : P.boundaryExt U, y₁ ≠ y₂ →
    Disjoint ((G y₁).1.memberInterior (τ y₁)) ((G y₂).1.memberInterior (τ y₂)))

/-- Positive support of `μ_in` implies positive `H`-degree and prescribed side at every `u : U`. -/
private lemma regLaw_supp_in {n : ℕ} (H : PrunedHost n) (P : ConnectedPiece I) {U : Finset I}
    (flip : Bool)
    {μ_in : ((U → Fin n) × (∀ z : U, Fin (P.r z.1) → Fin n)) → ℝ}
    (hμ_prob : IsProb μ_in) {C_marg : ℝ}
    (hμ_marg : ∀ (u : U) (a : Fin n),
      marginal μ_in (fun p => p.1 u) a ≤ C_marg * H.nuClass (xor (P.isA u.1) flip) a)
    {p : (U → Fin n) × (∀ z : U, Fin (P.r z.1) → Fin n)} (hp : 0 < μ_in p) (u : U) :
    0 < H.degH (p.1 u) ∧ H.hostG.side (p.1 u) = xor (P.isA u.1) flip := by
  classical
  have hmarg_pos : 0 < marginal μ_in (fun q => q.1 u) (p.1 u) := by
    unfold marginal
    have h1 := Finset.single_le_sum
      (f := fun q : (U → Fin n) × (∀ z : U, Fin (P.r z.1) → Fin n) =>
        if q.1 u = p.1 u then μ_in q else 0)
      (fun q _ => by split_ifs; exact hμ_prob.1 q; exact le_rfl) (Finset.mem_univ p)
    simp only [↓reduceIte] at h1
    refine lt_of_lt_of_le hp (le_trans h1 (le_of_eq ?_))
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : q.1 u = p.1 u <;> simp [hq]
  have hnu_pos : 0 < H.nuClass (xor (P.isA u.1) flip) (p.1 u) := by
    by_contra h0
    have h0' : H.nuClass (xor (P.isA u.1) flip) (p.1 u) = 0 :=
      le_antisymm (not_lt.mp h0) (H.nuClass_nonneg _ _)
    have hle := hμ_marg u (p.1 u)
    rw [h0', mul_zero] at hle
    linarith
  unfold PrunedHost.nuClass PrunedHost.nu at hnu_pos
  split_ifs at hnu_pos with hside
  · refine ⟨?_, hside⟩
    by_contra h0
    have h0' : H.degH (p.1 u) = 0 := by omega
    simp [h0'] at hnu_pos
  · exact False.elim (lt_irrefl 0 hnu_pos)

/-- Uniqueness of registered group and member index for a given boundary edge `(a, b)`. -/
private lemma regAt_unique {n K : ℕ} {H : PrunedHost n} {P : ConnectedPiece I} {U : Finset I}
    {hU : P.IsConnectedSub U} {flip : Bool} {η : ℝ}
    {Reg : ∀ y : P.boundaryExt U,
      Finset (RegGroup H P (P.compAt hU y) (P.compAt_isConnectedSub hU y) K flip)}
    (hReg_val : ∀ y, ValidRegister H P (P.compAt hU y) (P.compAt_isConnectedSub hU y)
      ⟨y.1, P.mem_compAt_self hU y⟩ K flip η (Reg y))
    (y : P.boundaryExt U) (a b : Fin n)
    {g₁ g₂ : RegGroup H P (P.compAt hU y) (P.compAt_isConnectedSub hU y) K flip}
    (hg₁ : g₁ ∈ Reg y) (hr1 : g₁.refImg ⟨y.1, P.mem_compAt_self hU y⟩ = a)
    {m₁ : Fin K} (hm1 : g₁.memberY ⟨y.1, P.mem_compAt_self hU y⟩ m₁ = b)
    (hg₂ : g₂ ∈ Reg y) (hr2 : g₂.refImg ⟨y.1, P.mem_compAt_self hU y⟩ = a)
    {m₂ : Fin K} (hm2 : g₂.memberY ⟨y.1, P.mem_compAt_self hU y⟩ m₂ = b) :
    g₁ = g₂ ∧ m₁ = m₂ := by
  classical
  have hge : g₁ = g₂ := by
    by_contra hne
    have hdisj := (hReg_val y).1 g₁ hg₁ g₂ hg₂ hne
    have he1 : s(a, b) ∈ g₁.regEdges ⟨y.1, P.mem_compAt_self hU y⟩ :=
      Finset.mem_image.mpr ⟨m₁, Finset.mem_univ _, by rw [hr1, hm1]⟩
    have he2 : s(a, b) ∈ g₂.regEdges ⟨y.1, P.mem_compAt_self hU y⟩ :=
      Finset.mem_image.mpr ⟨m₂, Finset.mem_univ _, by rw [hr2, hm2]⟩
    exact Finset.disjoint_left.mp hdisj he1 he2
  subst hge
  refine ⟨rfl, ?_⟩
  have h1 := g₁.2.2.1 (hm1.trans hm2.symm)
  injection h1 with h2
  exact congrArg Prod.fst h2

/-- Bound 1 in Lemma 4: total `regLaw` probability that some boundary step is unregistered
is at most `δ / 4`. -/
private lemma regLaw_unreg_bound {n K : ℕ} (H : PrunedHost n) (P : ConnectedPiece I) {U : Finset I}
    (hU : P.IsConnectedSub U) (flip : Bool)
    (Reg : ∀ y : P.boundaryExt U,
      Finset (RegGroup H P (P.compAt hU y) (P.compAt_isConnectedSub hU y) K flip))
    (μ_in : ((U → Fin n) × (∀ z : U, Fin (P.r z.1) → Fin n)) → ℝ)
    (hμ_prob : IsProb μ_in) {C_marg δ ε_unreg : ℝ} (hC_marg : 0 < C_marg)
    (hμ_marg : ∀ (u : U) (a : Fin n),
      marginal μ_in (fun p => p.1 u) a ≤ C_marg * H.nuClass (xor (P.isA u.1) flip) a)
    (hh_pos : 1 ≤ Fintype.card (P.boundaryExt U))
    (hεu_eq : ε_unreg = δ / (4 * (Fintype.card (P.boundaryExt U) : ℝ) * C_marg))
    (hReg_unreg : ∀ y : P.boundaryExt U,
      (edgeCount (unregGraph H P (P.compAt hU y) (P.compAt_isConnectedSub hU y)
        ⟨y.1, P.mem_compAt_self hU y⟩ K flip (Reg y)) : ℝ) ≤ ε_unreg * (H.edgeCountH : ℝ)) :
    prob (H.regLaw P U hU μ_in)
      (fun ω => ¬∀ y : P.boundaryExt U, RegAt H P hU flip Reg y (ω.1 (P.boundaryNbr hU y)) (ω.2.2 y)) ≤
      δ / 4 := by
  classical
  let B := P.boundaryExt U
  let h : ℕ := Fintype.card B
  have hh_real_pos : (0 : ℝ) < (h : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le zero_lt_one hh_pos)
  let μ := H.regLaw P U hU μ_in
  have hμ_isProb : IsProb μ := H.regLaw_isProb_of_marg P U hU flip hμ_prob hμ_marg
  have hside_nbr : ∀ y : B, xor (P.isA (P.boundaryNbr hU y).1) flip = xor (!P.isA y.1) flip := by
    intro y
    rw [Bool.eq_not_of_ne (P.proper (P.boundaryNbr_adj hU y))]
  have hper_y : ∀ y : B,
      prob μ (fun ω => ¬RegAt H P hU flip Reg y (ω.1 (P.boundaryNbr hU y)) (ω.2.2 y)) ≤
        δ / (4 * (h : ℝ)) := by
    intro y
    let u_y := P.boundaryNbr hU y
    have hmarg_y : prob μ (fun ω => ¬RegAt H P hU flip Reg y (ω.1 u_y) (ω.2.2 y)) =
        ∑ a : Fin n, marginal μ_in (fun p => p.1 u_y) a *
          ∑ v : Fin n, if ¬RegAt H P hU flip Reg y a v then H.transP a v else 0 := by
      unfold prob μ PrunedHost.regLaw
      let e : ((U → Fin n) × (∀ z : U, Fin (P.r z.1) → Fin n) × (B → Fin n)) ≃
          ((U → Fin n) × (∀ z : U, Fin (P.r z.1) → Fin n)) × (Fin n × ({b : B // b ≠ y} → Fin n)) := {
        toFun := fun ω => ((ω.1, ω.2.1), (ω.2.2 y, fun b => ω.2.2 b.1))
        invFun := fun q => (q.1.1, q.1.2, fun b => if hb : b = y then q.2.1 else q.2.2 ⟨b, hb⟩)
        left_inv := by
          intro ω; refine Prod.ext rfl (Prod.ext rfl (funext fun b => ?_))
          by_cases hb : b = y <;> simp [hb]
        right_inv := by
          rintro ⟨p, v, t'⟩
          refine Prod.ext rfl (Prod.ext (by simp) (funext fun ⟨b, hb⟩ => by simp [hb]))
      }
      rw [← Fintype.sum_equiv e.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
      have hinner : ∀ p : (U → Fin n) × (∀ z : U, Fin (P.r z.1) → Fin n),
          (∑ q : Fin n × ({b : B // b ≠ y} → Fin n),
            if ¬RegAt H P hU flip Reg y (p.1 u_y) q.1 then
              μ_in p * ∏ b : B, H.transP (p.1 (P.boundaryNbr hU b))
                (if hb : b = y then q.1 else q.2 ⟨b, hb⟩)
            else 0) =
          μ_in p * ∑ v : Fin n, if ¬RegAt H P hU flip Reg y (p.1 u_y) v then H.transP (p.1 u_y) v else 0 := by
        intro p
        by_cases hp0 : μ_in p = 0
        · simp [hp0]
        · have hp_pos : 0 < μ_in p := lt_of_le_of_ne (hμ_prob.1 p) (Ne.symm hp0)
          rw [Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          by_cases hr : RegAt H P hU flip Reg y (p.1 u_y) v
          · simp [hr]
          · simp only [hr, not_false_eq_true, ↓reduceIte]
            have hfac : ∀ t' : {b : B // b ≠ y} → Fin n,
                μ_in p * ∏ b : B, H.transP (p.1 (P.boundaryNbr hU b))
                  (if hb : b = y then v else t' ⟨b, hb⟩) =
                (μ_in p * H.transP (p.1 u_y) v) *
                  ∏ b : {b : B // b ≠ y}, H.transP (p.1 (P.boundaryNbr hU b.1)) (t' b) := by
              intro t'
              rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ y)]
              simp only [↓reduceDIte, u_y]
              rw [mul_assoc]
              congr 2
              refine Finset.prod_bij (fun b hb => (⟨b, (Finset.mem_erase.mp hb).1⟩ : {b : B // b ≠ y}))
                (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => congrArg Subtype.val h)
                (fun b _ => ⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
                (fun b hb => by have hne := (Finset.mem_erase.mp hb).1; simp [hne])
            rw [Finset.sum_congr rfl (fun t' _ => hfac t'), ← Finset.mul_sum]
            have hprod1 : ∑ t' : {b : B // b ≠ y} → Fin n,
                ∏ b : {b : B // b ≠ y}, H.transP (p.1 (P.boundaryNbr hU b.1)) (t' b) = 1 := by
              rw [← Fintype.prod_sum (fun (b : {b : B // b ≠ y}) (w : Fin n) =>
                H.transP (p.1 (P.boundaryNbr hU b.1)) w)]
              exact Finset.prod_eq_one fun b _ =>
                (H.transP_isProb_of_degH_pos
                  (regLaw_supp_in H P flip hμ_prob hμ_marg hp_pos (P.boundaryNbr hU b.1)).1).2
            rw [hprod1, mul_one]
      trans (∑ p : (U → Fin n) × (∀ z : U, Fin (P.r z.1) → Fin n),
          μ_in p * ∑ v : Fin n, if ¬RegAt H P hU flip Reg y (p.1 u_y) v then H.transP (p.1 u_y) v else 0)
      · refine Finset.sum_congr rfl fun p _ => ?_
        rw [← hinner p, Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun t' _ => ?_
        simp only [e, Equiv.coe_fn_symm_mk, ↓reduceDIte, Prod.mk.eta]
        by_cases h : RegAt H P hU flip Reg y (p.1 u_y) v <;> simp [h, B]
      · trans (∑ p : (U → Fin n) × (∀ z : U, Fin (P.r z.1) → Fin n), ∑ a : Fin n,
            if p.1 u_y = a then
              μ_in p * ∑ v : Fin n, if ¬RegAt H P hU flip Reg y a v then H.transP a v else 0
            else 0)
        · refine Finset.sum_congr rfl fun p _ => by simp
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          unfold marginal
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => ?_
          by_cases hpa : p.1 u_y = a <;> simp [hpa]
    have hstep : ∑ a : Fin n, marginal μ_in (fun p => p.1 u_y) a *
          (∑ v : Fin n, if ¬RegAt H P hU flip Reg y a v then H.transP a v else 0) ≤
        C_marg * ((edgeCount (unregGraph H P (P.compAt hU y) (P.compAt_isConnectedSub hU y)
          ⟨y.1, P.mem_compAt_self hU y⟩ K flip (Reg y)) : ℝ) / (H.edgeCountH : ℝ)) := by
      have h1 : ∑ a : Fin n, marginal μ_in (fun p => p.1 u_y) a *
            (∑ v : Fin n, if ¬RegAt H P hU flip Reg y a v then H.transP a v else 0) ≤
          C_marg * ∑ a : Fin n, ∑ v : Fin n,
            if ¬RegAt H P hU flip Reg y a v then H.nuClass (xor (P.isA u_y.1) flip) a * H.transP a v else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun a _ => ?_
        have hrew : C_marg * H.nuClass (xor (P.isA u_y.1) flip) a *
              (∑ v : Fin n, if ¬RegAt H P hU flip Reg y a v then H.transP a v else 0) =
            C_marg * ∑ v : Fin n,
              (if ¬RegAt H P hU flip Reg y a v then H.nuClass (xor (P.isA u_y.1) flip) a * H.transP a v else 0) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
        rw [← hrew]
        exact mul_le_mul_of_nonneg_right (hμ_marg u_y a)
          (Finset.sum_nonneg fun v _ => by split_ifs; exact le_rfl; exact H.transP_nonneg _ _)
      let Unreg := unregGraph H P (P.compAt hU y) (P.compAt_isConnectedSub hU y)
        ⟨y.1, P.mem_compAt_self hU y⟩ K flip (Reg y)
      let BadPairs : Finset (Fin n × Fin n) := Finset.univ.filter (fun p =>
        H.hostG.side p.1 = xor (P.isA u_y.1) flip ∧ H.subH.Adj p.1 p.2 ∧ ¬RegAt H P hU flip Reg y p.1 p.2)
      have hBad_card : BadPairs.card ≤ edgeCount Unreg := by
        rw [edgeCount_eq_card_edgeFinset]
        refine Finset.card_le_card_of_injOn (fun p => s(p.1, p.2)) ?_ ?_
        · intro p hp
          rcases (Finset.mem_filter.mp hp).2 with ⟨hside, hadj, hnotreg⟩
          simp only [Finset.mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
          refine ⟨hadj, fun g hg hmem => hnotreg ?_⟩
          have hside' : H.hostG.side p.1 = xor (!P.isA y.1) flip := hside.trans (hside_nbr y)
          rcases (g.mem_regEdges_iff_eq_refImg ⟨y.1, P.mem_compAt_self hU y⟩ hside').mp hmem with ⟨href, m, hm⟩
          exact ⟨g, hg, href, m, hm⟩
        · intro p₁ hp₁ p₂ hp₂ heq
          rcases (Finset.mem_filter.mp hp₁).2 with ⟨hs1, hadj1, _⟩
          rcases (Finset.mem_filter.mp hp₂).2 with ⟨hs2, hadj2, _⟩
          rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Prod.ext h1 h2
          · exfalso
            have hne := H.hostG.proper (H.subH_le hadj2)
            rw [hs2, ← h1, hs1] at hne
            exact hne rfl
      have hsum_pair : (∑ a : Fin n, ∑ v : Fin n,
            if ¬RegAt H P hU flip Reg y a v then H.nuClass (xor (P.isA u_y.1) flip) a * H.transP a v else 0) =
          (BadPairs.card : ℝ) / (H.edgeCountH : ℝ) := by
        rw [← Fintype.sum_prod_type (f := fun p : Fin n × Fin n =>
          if ¬RegAt H P hU flip Reg y p.1 p.2 then
            H.nuClass (xor (P.isA u_y.1) flip) p.1 * H.transP p.1 p.2 else 0)]
        trans (∑ p : Fin n × Fin n, if p ∈ BadPairs then 1 / (H.edgeCountH : ℝ) else 0)
        · refine Finset.sum_congr rfl fun p _ => ?_
          by_cases hreg : RegAt H P hU flip Reg y p.1 p.2
          · have hnot : p ∉ BadPairs := fun h => (Finset.mem_filter.mp h).2.2.2 hreg
            simp [hreg, hnot]
          · by_cases hs : H.hostG.side p.1 = xor (P.isA u_y.1) flip
            · by_cases hadj : H.subH.Adj p.1 p.2
              · have hmem : p ∈ BadPairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, hadj, hreg⟩
                simp only [hreg, hmem, not_false_eq_true, ↓reduceIte]
                unfold PrunedHost.nuClass PrunedHost.nu PrunedHost.transP
                simp only [hs, hadj, ↓reduceIte]
                have hdeg_pos : (0 : ℝ) < (H.degH p.1 : ℝ) := Nat.cast_pos.mpr (H.degH_pos_of_adj hadj)
                field_simp [ne_of_gt hdeg_pos]
              · have hnot : p ∉ BadPairs := fun h => hadj (Finset.mem_filter.mp h).2.2.1
                simp only [hreg, hnot, not_false_eq_true, ↓reduceIte]
                have hp0 : H.transP p.1 p.2 = 0 := by simp [PrunedHost.transP, hadj]
                rw [hp0, mul_zero]
            · have hnot : p ∉ BadPairs := fun h => hs (Finset.mem_filter.mp h).2.1
              simp only [hreg, hnot, not_false_eq_true, ↓reduceIte]
              have hn0 : H.nuClass (xor (P.isA u_y.1) flip) p.1 = 0 := by simp [PrunedHost.nuClass, hs]
              rw [hn0, zero_mul]
        · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.sum_const, nsmul_eq_mul, mul_one_div]
      rw [hsum_pair] at h1
      have hdiv_le : (BadPairs.card : ℝ) / (H.edgeCountH : ℝ) ≤
          (edgeCount Unreg : ℝ) / (H.edgeCountH : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hBad_card) (Nat.cast_nonneg _)
      exact le_trans h1 (mul_le_mul_of_nonneg_left hdiv_le (le_of_lt hC_marg))
    have hdiv_unreg : (edgeCount (unregGraph H P (P.compAt hU y) (P.compAt_isConnectedSub hU y)
          ⟨y.1, P.mem_compAt_self hU y⟩ K flip (Reg y)) : ℝ) / (H.edgeCountH : ℝ) ≤ ε_unreg := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr H.edgeCountH_pos)]
      exact hReg_unreg y
    calc
      prob μ (fun ω => ¬RegAt H P hU flip Reg y (ω.1 u_y) (ω.2.2 y))
          = ∑ a : Fin n, marginal μ_in (fun p => p.1 u_y) a *
              ∑ v : Fin n, if ¬RegAt H P hU flip Reg y a v then H.transP a v else 0 := hmarg_y
      _ ≤ C_marg * ε_unreg := le_trans hstep (mul_le_mul_of_nonneg_left hdiv_unreg (le_of_lt hC_marg))
      _ = δ / (4 * (h : ℝ)) := by
            rw [hεu_eq]; dsimp only [h, B]
            field_simp [ne_of_gt hC_marg, ne_of_gt hh_real_pos]
  have hcov : prob μ (fun ω => ¬∀ y : B, RegAt H P hU flip Reg y (ω.1 (P.boundaryNbr hU y)) (ω.2.2 y)) ≤
      ∑ y : B, prob μ (fun ω => ¬RegAt H P hU flip Reg y (ω.1 (P.boundaryNbr hU y)) (ω.2.2 y)) := by
    refine le_trans (prob_mono hμ_isProb.1 fun ω hnot => ?_) (prob_exists_finset_le hμ_isProb.1 Finset.univ _)
    push Not at hnot
    rcases hnot with ⟨y, hy⟩
    exact ⟨y, Finset.mem_univ _, hy⟩
  calc
    prob μ (fun ω => ¬∀ y : B, RegAt H P hU flip Reg y (ω.1 (P.boundaryNbr hU y)) (ω.2.2 y))
        ≤ ∑ _y : B, (δ / (4 * (h : ℝ))) := le_trans hcov (Finset.sum_le_sum fun y _ => hper_y y)
    _ = (h : ℝ) * (δ / (4 * (h : ℝ))) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = δ / 4 := by field_simp [ne_of_gt hh_real_pos]

/-- Single-coordinate conflict-cap probability bound for any fixed forbidden vertex set `Forb`. -/
private lemma regLaw_cap_step {n K : ℕ} (H : PrunedHost n) (P : ConnectedPiece I) {U : Finset I}
    (hU : P.IsConnectedSub U) (flip : Bool) {η c_lo_lb : ℝ} (hc_lo_pos : 0 < c_lo_lb)
    (hc_lo_le : c_lo_lb ≤ H.c_lo)
    (Reg : ∀ y : P.boundaryExt U,
      Finset (RegGroup H P (P.compAt hU y) (P.compAt_isConnectedSub hU y) K flip))
    (hReg_val : ∀ y, ValidRegister H P (P.compAt hU y) (P.compAt_isConnectedSub hU y)
      ⟨y.1, P.mem_compAt_self hU y⟩ K flip η (Reg y))
    (y : P.boundaryExt U) (a : Fin n) (Forb : Finset (Fin n)) :
    (∑ v : Fin n, if ∃ g ∈ Reg y, g.refImg ⟨y.1, P.mem_compAt_self hU y⟩ = a ∧
        (∃ m : Fin K, g.memberY ⟨y.1, P.mem_compAt_self hU y⟩ m = v) ∧
        ¬Disjoint (g.nonrefRoots ⟨y.1, P.mem_compAt_self hU y⟩) Forb
      then H.transP a v else 0) ≤ (Forb.card : ℝ) * (η / c_lo_lb) := by
  classical
  let HitV : Finset (Fin n) := Finset.univ.filter (fun v =>
    ∃ g ∈ Reg y, g.refImg ⟨y.1, P.mem_compAt_self hU y⟩ = a ∧
      (∃ m : Fin K, g.memberY ⟨y.1, P.mem_compAt_self hU y⟩ m = v) ∧
      ¬Disjoint (g.nonrefRoots ⟨y.1, P.mem_compAt_self hU y⟩) Forb)
  have hHitV_card : (HitV.card : ℝ) ≤ (Forb.card : ℝ) * (η * H.d) := by
    have hsub : HitV ⊆ Forb.biUnion (fun z =>
        ((Reg y).filter (fun g => g.refImg ⟨y.1, P.mem_compAt_self hU y⟩ = a ∧
          z ∈ g.nonrefRoots ⟨y.1, P.mem_compAt_self hU y⟩)).biUnion (fun g =>
            Finset.univ.image (fun m : Fin K => g.memberY ⟨y.1, P.mem_compAt_self hU y⟩ m))) := by
      intro v hv
      rcases (Finset.mem_filter.mp hv).2 with ⟨g, hg, hra, ⟨m, hmv⟩, hnd⟩
      rw [Finset.not_disjoint_iff] at hnd
      rcases hnd with ⟨z, hzG, hzF⟩
      exact Finset.mem_biUnion.mpr ⟨z, hzF, Finset.mem_biUnion.mpr
        ⟨g, Finset.mem_filter.mpr ⟨hg, hra, hzG⟩, Finset.mem_image.mpr ⟨m, Finset.mem_univ _, hmv⟩⟩⟩
    have hnat : HitV.card ≤ ∑ z ∈ Forb,
        ((Reg y).filter (fun g => g.refImg ⟨y.1, P.mem_compAt_self hU y⟩ = a ∧
          z ∈ g.nonrefRoots ⟨y.1, P.mem_compAt_self hU y⟩)).card * K := by
      calc
        HitV.card ≤ (Forb.biUnion (fun z =>
              ((Reg y).filter (fun g => g.refImg ⟨y.1, P.mem_compAt_self hU y⟩ = a ∧
                z ∈ g.nonrefRoots ⟨y.1, P.mem_compAt_self hU y⟩)).biUnion (fun g =>
                  Finset.univ.image (fun m : Fin K => g.memberY ⟨y.1, P.mem_compAt_self hU y⟩ m)))).card :=
              Finset.card_le_card hsub
        _ ≤ ∑ z ∈ Forb,
              (((Reg y).filter (fun g => g.refImg ⟨y.1, P.mem_compAt_self hU y⟩ = a ∧
                z ∈ g.nonrefRoots ⟨y.1, P.mem_compAt_self hU y⟩)).biUnion (fun g =>
                  Finset.univ.image (fun m : Fin K => g.memberY ⟨y.1, P.mem_compAt_self hU y⟩ m))).card :=
              Finset.card_biUnion_le
        _ ≤ ∑ z ∈ Forb, ∑ g ∈ (Reg y).filter (fun g => g.refImg ⟨y.1, P.mem_compAt_self hU y⟩ = a ∧
                z ∈ g.nonrefRoots ⟨y.1, P.mem_compAt_self hU y⟩),
              (Finset.univ.image (fun m : Fin K => g.memberY ⟨y.1, P.mem_compAt_self hU y⟩ m)).card :=
              Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
        _ ≤ ∑ z ∈ Forb, ∑ _g ∈ (Reg y).filter (fun g => g.refImg ⟨y.1, P.mem_compAt_self hU y⟩ = a ∧
                z ∈ g.nonrefRoots ⟨y.1, P.mem_compAt_self hU y⟩), K :=
              Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
                le_trans Finset.card_image_le (by simp)
        _ = ∑ z ∈ Forb, ((Reg y).filter (fun g => g.refImg ⟨y.1, P.mem_compAt_self hU y⟩ = a ∧
                z ∈ g.nonrefRoots ⟨y.1, P.mem_compAt_self hU y⟩)).card * K :=
              Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_const, smul_eq_mul]
    have hcast : (HitV.card : ℝ) ≤ ∑ z ∈ Forb,
        (((Reg y).filter (fun g => g.refImg ⟨y.1, P.mem_compAt_self hU y⟩ = a ∧
          z ∈ g.nonrefRoots ⟨y.1, P.mem_compAt_self hU y⟩)).card * K : ℝ) := by exact_mod_cast hnat
    calc
      (HitV.card : ℝ) ≤ ∑ _z ∈ Forb, (η * H.d) := le_trans hcast (Finset.sum_le_sum fun z _ => by
          have h2 := (hReg_val y).2 a z
          push_cast at h2; exact h2)
      _ = (Forb.card : ℝ) * (η * H.d) := by rw [Finset.sum_const, nsmul_eq_mul]
  have htrans_le : ∀ v : Fin n, H.transP a v ≤ 1 / (c_lo_lb * H.d) := fun v =>
    le_trans (H.transP_le_inv_deg a v)
      (one_div_le_one_div_of_le (mul_pos hc_lo_pos H.d_pos)
        (mul_le_mul_of_nonneg_right hc_lo_le (le_of_lt H.d_pos)))
  calc
    (∑ v : Fin n, if ∃ g ∈ Reg y, g.refImg ⟨y.1, P.mem_compAt_self hU y⟩ = a ∧
          (∃ m : Fin K, g.memberY ⟨y.1, P.mem_compAt_self hU y⟩ m = v) ∧
          ¬Disjoint (g.nonrefRoots ⟨y.1, P.mem_compAt_self hU y⟩) Forb
        then H.transP a v else 0)
        ≤ ∑ v : Fin n, if v ∈ HitV then 1 / (c_lo_lb * H.d) else 0 := by
          refine Finset.sum_le_sum fun v _ => ?_
          by_cases hv : v ∈ HitV
          · have hv' := (Finset.mem_filter.mp hv).2
            simp only [hv, hv', ↓reduceIte]; exact htrans_le v
          · have hv' : ¬(∃ g ∈ Reg y, g.refImg ⟨y.1, P.mem_compAt_self hU y⟩ = a ∧
                (∃ m : Fin K, g.memberY ⟨y.1, P.mem_compAt_self hU y⟩ m = v) ∧
                ¬Disjoint (g.nonrefRoots ⟨y.1, P.mem_compAt_self hU y⟩) Forb) :=
              fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            simp [hv, hv']
    _ = (HitV.card : ℝ) * (1 / (c_lo_lb * H.d)) := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((Forb.card : ℝ) * (η * H.d)) * (1 / (c_lo_lb * H.d)) :=
          mul_le_mul_of_nonneg_right hHitV_card (by have := H.d_pos; positivity)
    _ = (Forb.card : ℝ) * (η / c_lo_lb) := by field_simp [ne_of_gt hc_lo_pos, ne_of_gt H.d_pos]

/-- Injectivity of `(G, τ) ↦ regTOf G τ` and equality with `regWeightG`. -/
private lemma regTOf_injective {n K : ℕ} {H : PrunedHost n} {P : ConnectedPiece I} {U : Finset I}
    {hU : P.IsConnectedSub U} {flip : Bool} {η : ℝ}
    {Reg : ∀ y : P.boundaryExt U,
      Finset (RegGroup H P (P.compAt hU y) (P.compAt_isConnectedSub hU y) K flip)}
    (hReg_val : ∀ y, ValidRegister H P (P.compAt hU y) (P.compAt_isConnectedSub hU y)
      ⟨y.1, P.mem_compAt_self hU y⟩ K flip η (Reg y))
    (p : (U → Fin n) × (∀ z : U, Fin (P.r z.1) → Fin n)) :
    Function.Injective (fun q : RegGType H P hU flip Reg p × (P.boundaryExt U → Fin K) =>
      regTOf q.1 q.2) := by
  classical
  rintro ⟨G₁, τ₁⟩ ⟨G₂, τ₂⟩ heq
  have hcoord : ∀ y : P.boundaryExt U, G₁ y = G₂ y ∧ τ₁ y = τ₂ y := by
    intro y
    have hy_eq : regTOf G₁ τ₁ y = regTOf G₂ τ₂ y := congrFun heq y
    have h1 := Finset.mem_filter.mp (G₁ y).2
    have h2 := Finset.mem_filter.mp (G₂ y).2
    obtain ⟨hg, hm⟩ := regAt_unique hReg_val y (p.1 (P.boundaryNbr hU y)) (regTOf G₁ τ₁ y)
      h1.1 h1.2 rfl h2.1 h2.2 hy_eq.symm
    exact ⟨Subtype.ext hg, hm⟩
  exact Prod.ext (funext fun y => (hcoord y).1) (funext fun y => (hcoord y).2)

private lemma regTOf_surjective {n K : ℕ} {H : PrunedHost n} {P : ConnectedPiece I} {U : Finset I}
    {hU : P.IsConnectedSub U} {flip : Bool}
    {Reg : ∀ y : P.boundaryExt U,
      Finset (RegGroup H P (P.compAt hU y) (P.compAt_isConnectedSub hU y) K flip)}
    (p : (U → Fin n) × (∀ z : U, Fin (P.r z.1) → Fin n)) (t : P.boundaryExt U → Fin n)
    (hreg : ∀ y : P.boundaryExt U, RegAt H P hU flip Reg y (p.1 (P.boundaryNbr hU y)) (t y)) :
    ∃ (G : RegGType H P hU flip Reg p) (τ : P.boundaryExt U → Fin K), regTOf G τ = t := by
  classical
  have hex : ∀ y : P.boundaryExt U, ∃ g : RegAtA H P hU flip Reg y (p.1 (P.boundaryNbr hU y)),
      ∃ m : Fin K, g.1.memberY ⟨y.1, P.mem_compAt_self hU y⟩ m = t y := by
    intro y
    rcases hreg y with ⟨g, hg, href, m, hm⟩
    exact ⟨⟨g, Finset.mem_filter.mpr ⟨hg, href⟩⟩, m, hm⟩
  choose G τ hGτ using hex
  exact ⟨G, τ, funext hGτ⟩

private lemma regLaw_eq_regWeightG {n K : ℕ} (H : PrunedHost n) (P : ConnectedPiece I) {U : Finset I}
    (hU : P.IsConnectedSub U) (flip : Bool)
    (Reg : ∀ y : P.boundaryExt U,
      Finset (RegGroup H P (P.compAt hU y) (P.compAt_isConnectedSub hU y) K flip))
    (μ_in : ((U → Fin n) × (∀ z : U, Fin (P.r z.1) → Fin n)) → ℝ)
    (p : (U → Fin n) × (∀ z : U, Fin (P.r z.1) → Fin n))
    (G : RegGType H P hU flip Reg p) (τ : P.boundaryExt U → Fin K) :
    H.regLaw P U hU μ_in (p.1, p.2, regTOf G τ) = regWeightG H P hU flip Reg μ_in p G := by
  classical
  unfold PrunedHost.regLaw regWeightG
  congr 1
  refine Finset.prod_congr rfl fun y _ => ?_
  have href : (G y).1.refImg ⟨y.1, P.mem_compAt_self hU y⟩ = p.1 (P.boundaryNbr hU y) :=
    (Finset.mem_filter.mp (G y).2).2
  have hadj : H.subH.Adj (p.1 (P.boundaryNbr hU y)) (regTOf G τ y) :=
    href ▸ (G y).1.adj_refImg_memberY ⟨y.1, P.mem_compAt_self hU y⟩ (τ y)
  unfold PrunedHost.transP
  simp [hadj]

open scoped Classical in
/-- Bound 2 in Lemma 4: total weight of group tuples failing `RegCleanGroups` is at most `δ / 4`. -/
private lemma regLaw_cleanGroups_bound {n K : ℕ} (H : PrunedHost n) (P : ConnectedPiece I)
    {U : Finset I} (hU : P.IsConnectedSub U) (flip : Bool)
    {η c_lo_lb δ : ℝ} (hη_pos : 0 < η) (hc_lo_pos : 0 < c_lo_lb) (hc_lo_le : c_lo_lb ≤ H.c_lo)
    (Reg : ∀ y : P.boundaryExt U,
      Finset (RegGroup H P (P.compAt hU y) (P.compAt_isConnectedSub hU y) K flip))
    (hReg_val : ∀ y, ValidRegister H P (P.compAt hU y) (P.compAt_isConnectedSub hU y)
      ⟨y.1, P.mem_compAt_self hU y⟩ K flip η (Reg y))
    (μ_in : ((U → Fin n) × (∀ z : U, Fin (P.r z.1) → Fin n)) → ℝ)
    (hμ_prob : IsProb μ_in) {C_marg : ℝ}
    (hμ_marg : ∀ (u : U) (a : Fin n),
      marginal μ_in (fun p => p.1 u) a ≤ C_marg * H.nuClass (xor (P.isA u.1) flip) a)
    (hη_bound :
      ((Fintype.card (P.boundaryExt U) : ℝ) * (((∑ z : I, P.r z : ℕ) : ℝ) + (Fintype.card (P.boundaryExt U) : ℝ)) +
        (Fintype.card (P.boundaryExt U) : ℝ) ^ 2 * ((∑ z : I, P.r z : ℕ) : ℝ)) * (η / c_lo_lb) ≤ δ / 4) :
    (∑ p : (U → Fin n) × (∀ z : U, Fin (P.r z.1) → Fin n),
      ∑ G : RegGType H P hU flip Reg p,
        if ¬RegCleanGroups H P hU flip Reg p G then
          ∑ _τ : P.boundaryExt U → Fin K, regWeightG H P hU flip Reg μ_in p G
        else 0) ≤ δ / 4 := by
  classical
  let B := P.boundaryExt U
  let h : ℕ := Fintype.card B
  let R_tot : ℕ := ∑ z : I, P.r z
  have hper_p : ∀ p : (U → Fin n) × (∀ z : U, Fin (P.r z.1) → Fin n),
      (∑ G : RegGType H P hU flip Reg p,
        if ¬RegCleanGroups H P hU flip Reg p G then
          ∑ _τ : B → Fin K, regWeightG H P hU flip Reg μ_in p G
        else 0) ≤
        μ_in p * (((h : ℝ) * ((R_tot : ℝ) + (h : ℝ)) + (h : ℝ) ^ 2 * (R_tot : ℝ)) * (η / c_lo_lb)) := by
    intro p
    by_cases hp0 : μ_in p = 0
    · have h0 : ∀ G : RegGType H P hU flip Reg p, regWeightG H P hU flip Reg μ_in p G = 0 :=
        fun G => by simp [regWeightG, hp0]
      simp [hp0, h0]
    have hp_pos : 0 < μ_in p := lt_of_le_of_ne (hμ_prob.1 p) (Ne.symm hp0)
    let F_in : Finset (Fin n) :=
      (Finset.univ.biUnion (fun z : U => Finset.univ.image (fun i : Fin (P.r z.1) => p.2 z i))) ∪
      (Finset.univ.image (fun y : B => p.1 (P.boundaryNbr hU y)))
    have hFin_card : F_in.card ≤ R_tot + h := by
      have h1 : (Finset.univ.biUnion (fun z : U =>
          Finset.univ.image (fun i : Fin (P.r z.1) => p.2 z i))).card ≤ R_tot := by
        calc
          _ ≤ ∑ z : U, (Finset.univ.image (fun i : Fin (P.r z.1) => p.2 z i)).card := Finset.card_biUnion_le
          _ ≤ ∑ z : U, P.r z.1 := Finset.sum_le_sum fun _ _ => le_trans Finset.card_image_le (by simp)
          _ = ∑ z ∈ U, P.r z := Finset.sum_attach U (fun z => P.r z)
          _ ≤ ∑ z : I, P.r z := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      have h2 : (Finset.univ.image (fun y : B => p.1 (P.boundaryNbr hU y))).card ≤ h :=
        le_trans Finset.card_image_le (by simp [h])
      exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add h1 h2)
    let Bad1 (y : B) (t : B → Fin n) : Prop :=
      ∃ g ∈ Reg y, g.refImg ⟨y.1, P.mem_compAt_self hU y⟩ = p.1 (P.boundaryNbr hU y) ∧
        (∃ m : Fin K, g.memberY ⟨y.1, P.mem_compAt_self hU y⟩ m = t y) ∧
        ¬Disjoint (g.nonrefRoots ⟨y.1, P.mem_compAt_self hU y⟩) F_in
    let Bad2 (y₁ y₂ : B) (t : B → Fin n) : Prop :=
      ∃ g₁ ∈ Reg y₁, g₁.refImg ⟨y₁.1, P.mem_compAt_self hU y₁⟩ = p.1 (P.boundaryNbr hU y₁) ∧
        (∃ m₁ : Fin K, g₁.memberY ⟨y₁.1, P.mem_compAt_self hU y₁⟩ m₁ = t y₁) ∧
      ∃ g₂ ∈ Reg y₂, g₂.refImg ⟨y₂.1, P.mem_compAt_self hU y₂⟩ = p.1 (P.boundaryNbr hU y₂) ∧
        (∃ m₂ : Fin K, g₂.memberY ⟨y₂.1, P.mem_compAt_self hU y₂⟩ m₂ = t y₂) ∧
        ¬Disjoint (g₁.nonrefRoots ⟨y₁.1, P.mem_compAt_self hU y₁⟩)
          (g₂.nonrefRoots ⟨y₂.1, P.mem_compAt_self hU y₂⟩)
    have hcov_G : ∀ (G : RegGType H P hU flip Reg p) (τ : B → Fin K), ¬RegCleanGroups H P hU flip Reg p G →
        (∃ y : B, Bad1 y (regTOf G τ)) ∨ (∃ y₁ y₂ : B, y₁ ≠ y₂ ∧ Bad2 y₁ y₂ (regTOf G τ)) := by
      intro G τ hnc
      by_cases h1 : ∀ (y : B) (z : U) (i : Fin (P.r z.1)),
          p.2 z i ∉ (G y).1.nonrefRoots ⟨y.1, P.mem_compAt_self hU y⟩
      · by_cases h2 : ∀ y₁ y₂ : B,
            p.1 (P.boundaryNbr hU y₂) ∉ (G y₁).1.nonrefRoots ⟨y₁.1, P.mem_compAt_self hU y₁⟩
        · right
          have h3 : ¬∀ y₁ y₂ : B, y₁ ≠ y₂ →
              Disjoint ((G y₁).1.nonrefRoots ⟨y₁.1, P.mem_compAt_self hU y₁⟩)
                ((G y₂).1.nonrefRoots ⟨y₂.1, P.mem_compAt_self hU y₂⟩) :=
            fun h3 => hnc ⟨h1, h2, h3⟩
          push Not at h3
          rcases h3 with ⟨y₁, y₂, hne, hnd⟩
          have hg1 := Finset.mem_filter.mp (G y₁).2
          have hg2 := Finset.mem_filter.mp (G y₂).2
          exact ⟨y₁, y₂, hne, (G y₁).1, hg1.1, hg1.2, ⟨τ y₁, rfl⟩,
            (G y₂).1, hg2.1, hg2.2, ⟨τ y₂, rfl⟩, hnd⟩
        · left
          push Not at h2
          rcases h2 with ⟨y₁, y₂, hmem⟩
          have hg1 := Finset.mem_filter.mp (G y₁).2
          refine ⟨y₁, (G y₁).1, hg1.1, hg1.2, ⟨τ y₁, rfl⟩, ?_⟩
          rw [Finset.not_disjoint_iff]
          exact ⟨p.1 (P.boundaryNbr hU y₂), hmem,
            Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y₂, Finset.mem_univ _, rfl⟩)⟩
      · left
        push Not at h1
        rcases h1 with ⟨y, z, i, hmem⟩
        have hg := Finset.mem_filter.mp (G y).2
        refine ⟨y, (G y).1, hg.1, hg.2, ⟨τ y, rfl⟩, ?_⟩
        rw [Finset.not_disjoint_iff]
        exact ⟨p.2 z i, hmem, Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨z, Finset.mem_univ _, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)⟩
    let ν_t : (B → Fin n) → ℝ := fun t => ∏ y : B, H.transP (p.1 (P.boundaryNbr hU y)) (t y)
    have hν_isProb : IsProb ν_t := by
      refine ⟨fun t => Finset.prod_nonneg fun _ _ => H.transP_nonneg _ _, ?_⟩
      unfold ν_t
      rw [← Fintype.prod_sum (fun (y : B) (v : Fin n) => H.transP (p.1 (P.boundaryNbr hU y)) v)]
      exact Finset.prod_eq_one fun y _ =>
        (H.transP_isProb_of_degH_pos
          (regLaw_supp_in H P flip hμ_prob hμ_marg hp_pos (P.boundaryNbr hU y)).1).2
    have hsum_le_prob :
        (∑ G : RegGType H P hU flip Reg p,
          if ¬RegCleanGroups H P hU flip Reg p G then
            ∑ _τ : B → Fin K, regWeightG H P hU flip Reg μ_in p G
          else 0) ≤
          μ_in p * prob ν_t (fun t => (∃ y : B, Bad1 y t) ∨ (∃ y₁ y₂ : B, y₁ ≠ y₂ ∧ Bad2 y₁ y₂ t)) := by
      let BadPairsG := (Finset.univ : Finset (RegGType H P hU flip Reg p × (B → Fin K))).filter
        (fun q => ¬RegCleanGroups H P hU flip Reg p q.1)
      have hLHS_eq : (∑ G : RegGType H P hU flip Reg p,
            if ¬RegCleanGroups H P hU flip Reg p G then
              ∑ _τ : B → Fin K, regWeightG H P hU flip Reg μ_in p G
            else 0) =
          ∑ q ∈ BadPairsG, μ_in p * ν_t (regTOf q.1 q.2) := by
        unfold BadPairsG
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun G _ => ?_
        by_cases hnc : ¬RegCleanGroups H P hU flip Reg p G
        · simp only [hnc]
          refine Finset.sum_congr rfl fun τ _ => (regLaw_eq_regWeightG H P hU flip Reg μ_in p G τ).symm
        · simp [hnc]
      rw [hLHS_eq, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hp_pos)
      rw [prob_eq_sum_filter]
      have h1 : ∑ q ∈ BadPairsG, ν_t (regTOf q.1 q.2) =
          ∑ t ∈ BadPairsG.image (fun q => regTOf q.1 q.2), ν_t t :=
        (Finset.sum_image (fun q₁ _ q₂ _ h => regTOf_injective hReg_val p h)).symm
      rw [h1]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) (fun t _ _ => hν_isProb.1 t)
      rcases Finset.mem_image.mp ht with ⟨⟨G, τ⟩, hq, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcov_G G τ (Finset.mem_filter.mp hq).2⟩
    have hBad1_le : ∀ y : B, prob ν_t (Bad1 y) ≤ ((R_tot : ℝ) + (h : ℝ)) * (η / c_lo_lb) := by
      intro y
      let e1 : (B → Fin n) ≃ Fin n × ({b : B // b ≠ y} → Fin n) := {
        toFun := fun t => (t y, fun b => t b.1)
        invFun := fun q b => if hb : b = y then q.1 else q.2 ⟨b, hb⟩
        left_inv := by intro t; funext b; by_cases hb : b = y <;> simp [hb]
        right_inv := by rintro ⟨v, t'⟩; refine Prod.ext (by simp) (funext fun ⟨b, hb⟩ => by simp [hb])
      }
      have hmarg1 : prob ν_t (Bad1 y) =
          ∑ v : Fin n, if ∃ g ∈ Reg y, g.refImg ⟨y.1, P.mem_compAt_self hU y⟩ = p.1 (P.boundaryNbr hU y) ∧
              (∃ m : Fin K, g.memberY ⟨y.1, P.mem_compAt_self hU y⟩ m = v) ∧
              ¬Disjoint (g.nonrefRoots ⟨y.1, P.mem_compAt_self hU y⟩) F_in
            then H.transP (p.1 (P.boundaryNbr hU y)) v else 0 := by
        unfold prob
        rw [← Fintype.sum_equiv e1.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hcond_eq : ∀ t' : {b : B // b ≠ y} → Fin n,
            Bad1 y (e1.symm (v, t')) ↔
              ∃ g ∈ Reg y, g.refImg ⟨y.1, P.mem_compAt_self hU y⟩ = p.1 (P.boundaryNbr hU y) ∧
                (∃ m : Fin K, g.memberY ⟨y.1, P.mem_compAt_self hU y⟩ m = v) ∧
                ¬Disjoint (g.nonrefRoots ⟨y.1, P.mem_compAt_self hU y⟩) F_in := by
          intro t'; simp [Bad1, e1]
        by_cases hv : ∃ g ∈ Reg y, g.refImg ⟨y.1, P.mem_compAt_self hU y⟩ = p.1 (P.boundaryNbr hU y) ∧
            (∃ m : Fin K, g.memberY ⟨y.1, P.mem_compAt_self hU y⟩ m = v) ∧
            ¬Disjoint (g.nonrefRoots ⟨y.1, P.mem_compAt_self hU y⟩) F_in
        · simp only [hv, ↓reduceIte]
          trans (∑ t' : {b : B // b ≠ y} → Fin n,
              H.transP (p.1 (P.boundaryNbr hU y)) v *
                ∏ b : {b : B // b ≠ y}, H.transP (p.1 (P.boundaryNbr hU b.1)) (t' b))
          · refine Finset.sum_congr rfl fun t' _ => ?_
            simp only [(hcond_eq t').mpr hv, ↓reduceIte]
            unfold ν_t
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ y)]
            simp only [e1, Equiv.coe_fn_symm_mk, ↓reduceDIte]
            congr 1
            refine Finset.prod_bij (fun b hb => (⟨b, (Finset.mem_erase.mp hb).1⟩ : {b : B // b ≠ y}))
              (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun b _ => ⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
              (fun b hb => by have hne := (Finset.mem_erase.mp hb).1; simp [hne])
          · rw [← Finset.mul_sum]
            have hprod1 : ∑ t' : {b : B // b ≠ y} → Fin n,
                ∏ b : {b : B // b ≠ y}, H.transP (p.1 (P.boundaryNbr hU b.1)) (t' b) = 1 := by
              rw [← Fintype.prod_sum (fun (b : {b : B // b ≠ y}) (w : Fin n) =>
                H.transP (p.1 (P.boundaryNbr hU b.1)) w)]
              exact Finset.prod_eq_one fun b _ =>
                (H.transP_isProb_of_degH_pos
                  (regLaw_supp_in H P flip hμ_prob hμ_marg hp_pos (P.boundaryNbr hU b.1)).1).2
            rw [hprod1, mul_one]
        · simp only [hv, ↓reduceIte]
          refine Finset.sum_eq_zero fun t' _ => ?_
          have hnb : ¬Bad1 y (e1.symm (v, t')) := fun h => hv ((hcond_eq t').mp h)
          simp [hnb]
      rw [hmarg1]
      have hstep := regLaw_cap_step H P hU flip hc_lo_pos hc_lo_le Reg hReg_val y
        (p.1 (P.boundaryNbr hU y)) F_in
      have hcast : (F_in.card : ℝ) ≤ (R_tot : ℝ) + (h : ℝ) := by exact_mod_cast hFin_card
      exact le_trans hstep (mul_le_mul_of_nonneg_right hcast (by positivity))
    have hBad2_le : ∀ y₁ y₂ : B, y₁ ≠ y₂ → prob ν_t (Bad2 y₁ y₂) ≤ (R_tot : ℝ) * (η / c_lo_lb) := by
      intro y₁ y₂ hne
      let e2 : (B → Fin n) ≃ (Fin n × Fin n) × ({b : B // b ≠ y₁ ∧ b ≠ y₂} → Fin n) := {
        toFun := fun t => ((t y₁, t y₂), fun b => t b.1)
        invFun := fun q b => if h1 : b = y₁ then q.1.1 else if h2 : b = y₂ then q.1.2 else q.2 ⟨b, h1, h2⟩
        left_inv := by
          intro t; funext b
          by_cases h1 : b = y₁
          · simp [h1]
          · by_cases h2 : b = y₂ <;> simp [h1, h2, hne.symm]
        right_inv := by
          rintro ⟨⟨v₁, v₂⟩, t'⟩
          refine Prod.ext (Prod.ext (by simp) (by simp [hne.symm]))
            (funext fun ⟨b, hb1, hb2⟩ => by simp [hb1, hb2])
      }
      have hmarg2 : prob ν_t (Bad2 y₁ y₂) =
          ∑ v₁ : Fin n, H.transP (p.1 (P.boundaryNbr hU y₁)) v₁ *
            ∑ v₂ : Fin n,
              if ∃ g₁ ∈ Reg y₁, g₁.refImg ⟨y₁.1, P.mem_compAt_self hU y₁⟩ = p.1 (P.boundaryNbr hU y₁) ∧
                  (∃ m₁ : Fin K, g₁.memberY ⟨y₁.1, P.mem_compAt_self hU y₁⟩ m₁ = v₁) ∧
                ∃ g₂ ∈ Reg y₂, g₂.refImg ⟨y₂.1, P.mem_compAt_self hU y₂⟩ = p.1 (P.boundaryNbr hU y₂) ∧
                  (∃ m₂ : Fin K, g₂.memberY ⟨y₂.1, P.mem_compAt_self hU y₂⟩ m₂ = v₂) ∧
                  ¬Disjoint (g₁.nonrefRoots ⟨y₁.1, P.mem_compAt_self hU y₁⟩)
                    (g₂.nonrefRoots ⟨y₂.1, P.mem_compAt_self hU y₂⟩)
              then H.transP (p.1 (P.boundaryNbr hU y₂)) v₂ else 0 := by
        unfold prob
        rw [← Fintype.sum_equiv e2.symm _ _ (fun _ => rfl), Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun v₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v₂ _ => ?_
        have hcond_eq : ∀ t' : {b : B // b ≠ y₁ ∧ b ≠ y₂} → Fin n,
            Bad2 y₁ y₂ (e2.symm ((v₁, v₂), t')) ↔
              ∃ g₁ ∈ Reg y₁, g₁.refImg ⟨y₁.1, P.mem_compAt_self hU y₁⟩ = p.1 (P.boundaryNbr hU y₁) ∧
                (∃ m₁ : Fin K, g₁.memberY ⟨y₁.1, P.mem_compAt_self hU y₁⟩ m₁ = v₁) ∧
              ∃ g₂ ∈ Reg y₂, g₂.refImg ⟨y₂.1, P.mem_compAt_self hU y₂⟩ = p.1 (P.boundaryNbr hU y₂) ∧
                (∃ m₂ : Fin K, g₂.memberY ⟨y₂.1, P.mem_compAt_self hU y₂⟩ m₂ = v₂) ∧
                ¬Disjoint (g₁.nonrefRoots ⟨y₁.1, P.mem_compAt_self hU y₁⟩)
                  (g₂.nonrefRoots ⟨y₂.1, P.mem_compAt_self hU y₂⟩) := by
          intro t'; simp [Bad2, e2, hne.symm]
        by_cases hv : ∃ g₁ ∈ Reg y₁, g₁.refImg ⟨y₁.1, P.mem_compAt_self hU y₁⟩ = p.1 (P.boundaryNbr hU y₁) ∧
              (∃ m₁ : Fin K, g₁.memberY ⟨y₁.1, P.mem_compAt_self hU y₁⟩ m₁ = v₁) ∧
            ∃ g₂ ∈ Reg y₂, g₂.refImg ⟨y₂.1, P.mem_compAt_self hU y₂⟩ = p.1 (P.boundaryNbr hU y₂) ∧
              (∃ m₂ : Fin K, g₂.memberY ⟨y₂.1, P.mem_compAt_self hU y₂⟩ m₂ = v₂) ∧
              ¬Disjoint (g₁.nonrefRoots ⟨y₁.1, P.mem_compAt_self hU y₁⟩)
                (g₂.nonrefRoots ⟨y₂.1, P.mem_compAt_self hU y₂⟩)
        · simp only [hv, ↓reduceIte]
          trans (∑ t' : {b : B // b ≠ y₁ ∧ b ≠ y₂} → Fin n,
              (H.transP (p.1 (P.boundaryNbr hU y₁)) v₁ * H.transP (p.1 (P.boundaryNbr hU y₂)) v₂) *
                ∏ b : {b : B // b ≠ y₁ ∧ b ≠ y₂}, H.transP (p.1 (P.boundaryNbr hU b.1)) (t' b))
          · refine Finset.sum_congr rfl fun t' _ => ?_
            simp only [(hcond_eq t').mpr hv, ↓reduceIte]
            unfold ν_t
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ y₁),
              ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ y₂⟩)]
            simp only [e2, Equiv.coe_fn_symm_mk, ↓reduceDIte, hne.symm]
            rw [← mul_assoc]
            congr 1
            refine Finset.prod_bij
              (fun b hb => (⟨b, (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1,
                (Finset.mem_erase.mp hb).1⟩ : {b : B // b ≠ y₁ ∧ b ≠ y₂}))
              (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun b _ => ⟨b.1, Finset.mem_erase.mpr ⟨b.2.2, Finset.mem_erase.mpr ⟨b.2.1, Finset.mem_univ _⟩⟩,
                Subtype.ext rfl⟩)
              (fun b hb => by
                have h2 := (Finset.mem_erase.mp hb).1
                have h1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
                simp [h1, h2])
          · rw [← Finset.mul_sum]
            have hprod1 : ∑ t' : {b : B // b ≠ y₁ ∧ b ≠ y₂} → Fin n,
                ∏ b : {b : B // b ≠ y₁ ∧ b ≠ y₂}, H.transP (p.1 (P.boundaryNbr hU b.1)) (t' b) = 1 := by
              rw [← Fintype.prod_sum (fun (b : {b : B // b ≠ y₁ ∧ b ≠ y₂}) (w : Fin n) =>
                H.transP (p.1 (P.boundaryNbr hU b.1)) w)]
              exact Finset.prod_eq_one fun b _ =>
                (H.transP_isProb_of_degH_pos
                  (regLaw_supp_in H P flip hμ_prob hμ_marg hp_pos (P.boundaryNbr hU b.1)).1).2
            rw [hprod1, mul_one]
        · simp only [hv, ↓reduceIte, mul_zero]
          refine Finset.sum_eq_zero fun t' _ => ?_
          have hnb : ¬Bad2 y₁ y₂ (e2.symm ((v₁, v₂), t')) := fun h => hv ((hcond_eq t').mp h)
          simp [hnb]
      rw [hmarg2]
      have hinner_v1 : ∀ v₁ : Fin n,
          (∑ v₂ : Fin n,
            if ∃ g₁ ∈ Reg y₁, g₁.refImg ⟨y₁.1, P.mem_compAt_self hU y₁⟩ = p.1 (P.boundaryNbr hU y₁) ∧
                (∃ m₁ : Fin K, g₁.memberY ⟨y₁.1, P.mem_compAt_self hU y₁⟩ m₁ = v₁) ∧
              ∃ g₂ ∈ Reg y₂, g₂.refImg ⟨y₂.1, P.mem_compAt_self hU y₂⟩ = p.1 (P.boundaryNbr hU y₂) ∧
                (∃ m₂ : Fin K, g₂.memberY ⟨y₂.1, P.mem_compAt_self hU y₂⟩ m₂ = v₂) ∧
                ¬Disjoint (g₁.nonrefRoots ⟨y₁.1, P.mem_compAt_self hU y₁⟩)
                  (g₂.nonrefRoots ⟨y₂.1, P.mem_compAt_self hU y₂⟩)
            then H.transP (p.1 (P.boundaryNbr hU y₂)) v₂ else 0) ≤ (R_tot : ℝ) * (η / c_lo_lb) := by
        intro v₁
        by_cases hex1 : RegAt H P hU flip Reg y₁ (p.1 (P.boundaryNbr hU y₁)) v₁
        · rcases hex1 with ⟨g₁, hg₁, hr1, m₁, hm1⟩
          let F1 := g₁.nonrefRoots ⟨y₁.1, P.mem_compAt_self hU y₁⟩
          have hF1_le : F1.card ≤ R_tot := by
            calc
              F1.card ≤ ∑ z : P.compAt hU y₁, P.r z.1 := g₁.card_nonrefRoots_le _
              _ = ∑ z ∈ P.compAt hU y₁, P.r z := Finset.sum_attach (P.compAt hU y₁) (fun z => P.r z)
              _ ≤ ∑ z : I, P.r z := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          have hle_cap : (∑ v₂ : Fin n,
                if ∃ g₁' ∈ Reg y₁, g₁'.refImg ⟨y₁.1, P.mem_compAt_self hU y₁⟩ = p.1 (P.boundaryNbr hU y₁) ∧
                    (∃ m₁' : Fin K, g₁'.memberY ⟨y₁.1, P.mem_compAt_self hU y₁⟩ m₁' = v₁) ∧
                  ∃ g₂ ∈ Reg y₂, g₂.refImg ⟨y₂.1, P.mem_compAt_self hU y₂⟩ = p.1 (P.boundaryNbr hU y₂) ∧
                    (∃ m₂ : Fin K, g₂.memberY ⟨y₂.1, P.mem_compAt_self hU y₂⟩ m₂ = v₂) ∧
                    ¬Disjoint (g₁'.nonrefRoots ⟨y₁.1, P.mem_compAt_self hU y₁⟩)
                      (g₂.nonrefRoots ⟨y₂.1, P.mem_compAt_self hU y₂⟩)
                then H.transP (p.1 (P.boundaryNbr hU y₂)) v₂ else 0) ≤
              ∑ v₂ : Fin n,
                if ∃ g₂ ∈ Reg y₂, g₂.refImg ⟨y₂.1, P.mem_compAt_self hU y₂⟩ = p.1 (P.boundaryNbr hU y₂) ∧
                  (∃ m₂ : Fin K, g₂.memberY ⟨y₂.1, P.mem_compAt_self hU y₂⟩ m₂ = v₂) ∧
                  ¬Disjoint (g₂.nonrefRoots ⟨y₂.1, P.mem_compAt_self hU y₂⟩) F1
                then H.transP (p.1 (P.boundaryNbr hU y₂)) v₂ else 0 := by
            refine Finset.sum_le_sum fun v₂ _ => ?_
            split_ifs with hL hR
            · exact le_rfl
            · exfalso
              rcases hL with ⟨g₁', hg₁', hr1', ⟨m₁', hm1'⟩, g₂, hg₂, hr2, hm2, hnd⟩
              have hg_eq := (regAt_unique hReg_val y₁ (p.1 (P.boundaryNbr hU y₁)) v₁
                hg₁' hr1' hm1' hg₁ hr1 hm1).1
              subst hg_eq
              exact hR ⟨g₂, hg₂, hr2, hm2, fun hd => hnd hd.symm⟩
            · exact H.transP_nonneg _ _
            · exact le_rfl
          have hstep := regLaw_cap_step H P hU flip hc_lo_pos hc_lo_le Reg hReg_val y₂
            (p.1 (P.boundaryNbr hU y₂)) F1
          exact le_trans (le_trans hle_cap hstep)
            (mul_le_mul_of_nonneg_right (by exact_mod_cast hF1_le) (by positivity))
        · have h0 : (∑ v₂ : Fin n,
              if ∃ g₁ ∈ Reg y₁, g₁.refImg ⟨y₁.1, P.mem_compAt_self hU y₁⟩ = p.1 (P.boundaryNbr hU y₁) ∧
                  (∃ m₁ : Fin K, g₁.memberY ⟨y₁.1, P.mem_compAt_self hU y₁⟩ m₁ = v₁) ∧
                ∃ g₂ ∈ Reg y₂, g₂.refImg ⟨y₂.1, P.mem_compAt_self hU y₂⟩ = p.1 (P.boundaryNbr hU y₂) ∧
                  (∃ m₂ : Fin K, g₂.memberY ⟨y₂.1, P.mem_compAt_self hU y₂⟩ m₂ = v₂) ∧
                  ¬Disjoint (g₁.nonrefRoots ⟨y₁.1, P.mem_compAt_self hU y₁⟩)
                    (g₂.nonrefRoots ⟨y₂.1, P.mem_compAt_self hU y₂⟩)
              then H.transP (p.1 (P.boundaryNbr hU y₂)) v₂ else 0) = 0 := by
            refine Finset.sum_eq_zero fun v₂ _ => ?_
            have hnot : ¬(∃ g₁ ∈ Reg y₁, g₁.refImg ⟨y₁.1, P.mem_compAt_self hU y₁⟩ = p.1 (P.boundaryNbr hU y₁) ∧
                  (∃ m₁ : Fin K, g₁.memberY ⟨y₁.1, P.mem_compAt_self hU y₁⟩ m₁ = v₁) ∧
                ∃ g₂ ∈ Reg y₂, g₂.refImg ⟨y₂.1, P.mem_compAt_self hU y₂⟩ = p.1 (P.boundaryNbr hU y₂) ∧
                  (∃ m₂ : Fin K, g₂.memberY ⟨y₂.1, P.mem_compAt_self hU y₂⟩ m₂ = v₂) ∧
                  ¬Disjoint (g₁.nonrefRoots ⟨y₁.1, P.mem_compAt_self hU y₁⟩)
                    (g₂.nonrefRoots ⟨y₂.1, P.mem_compAt_self hU y₂⟩)) := by
              rintro ⟨g₁, hg₁, hr1, hm1, _⟩
              exact hex1 ⟨g₁, hg₁, hr1, hm1⟩
            simp [hnot]
          rw [h0]; positivity
      calc
        ∑ v₁ : Fin n, H.transP (p.1 (P.boundaryNbr hU y₁)) v₁ * (∑ v₂ : Fin n, _)
            ≤ ∑ v₁ : Fin n, H.transP (p.1 (P.boundaryNbr hU y₁)) v₁ * ((R_tot : ℝ) * (η / c_lo_lb)) :=
              Finset.sum_le_sum fun v₁ _ => mul_le_mul_of_nonneg_left (hinner_v1 v₁) (H.transP_nonneg _ _)
        _ = (∑ v₁ : Fin n, H.transP (p.1 (P.boundaryNbr hU y₁)) v₁) * ((R_tot : ℝ) * (η / c_lo_lb)) :=
              (Finset.sum_mul _ _ _).symm
        _ = (R_tot : ℝ) * (η / c_lo_lb) := by
              rw [(H.transP_isProb_of_degH_pos
                (regLaw_supp_in H P flip hμ_prob hμ_marg hp_pos (P.boundaryNbr hU y₁)).1).2, one_mul]
    have hunion_prob : prob ν_t (fun t => (∃ y : B, Bad1 y t) ∨ (∃ y₁ y₂ : B, y₁ ≠ y₂ ∧ Bad2 y₁ y₂ t)) ≤
        ((h : ℝ) * ((R_tot : ℝ) + (h : ℝ)) + (h : ℝ) ^ 2 * (R_tot : ℝ)) * (η / c_lo_lb) := by
      have h1 := prob_or_le hν_isProb.1 (fun t => ∃ y : B, Bad1 y t)
        (fun t => ∃ y₁ y₂ : B, y₁ ≠ y₂ ∧ Bad2 y₁ y₂ t)
      have h2 : prob ν_t (fun t => ∃ y : B, Bad1 y t) ≤
          (h : ℝ) * (((R_tot : ℝ) + (h : ℝ)) * (η / c_lo_lb)) := by
        calc
          prob ν_t (fun t => ∃ y : B, Bad1 y t)
              ≤ ∑ y : B, prob ν_t (Bad1 y) := by
                refine le_trans (prob_mono hν_isProb.1 fun t ⟨y, hy⟩ => ⟨y, Finset.mem_univ _, hy⟩)
                  (prob_exists_finset_le hν_isProb.1 Finset.univ _)
          _ ≤ ∑ _y : B, (((R_tot : ℝ) + (h : ℝ)) * (η / c_lo_lb)) :=
                Finset.sum_le_sum fun y _ => hBad1_le y
          _ = (h : ℝ) * (((R_tot : ℝ) + (h : ℝ)) * (η / c_lo_lb)) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have h3 : prob ν_t (fun t => ∃ y₁ y₂ : B, y₁ ≠ y₂ ∧ Bad2 y₁ y₂ t) ≤
          ((h : ℝ) ^ 2) * ((R_tot : ℝ) * (η / c_lo_lb)) := by
        calc
          prob ν_t (fun t => ∃ y₁ y₂ : B, y₁ ≠ y₂ ∧ Bad2 y₁ y₂ t)
              ≤ ∑ q : B × B, prob ν_t (fun t => q.1 ≠ q.2 ∧ Bad2 q.1 q.2 t) := by
                refine le_trans (prob_mono hν_isProb.1 fun t ⟨y₁, y₂, hne, hb⟩ =>
                    ⟨(y₁, y₂), Finset.mem_univ _, hne, hb⟩)
                  (prob_exists_finset_le hν_isProb.1 Finset.univ _)
          _ ≤ ∑ _q : B × B, ((R_tot : ℝ) * (η / c_lo_lb)) := by
                refine Finset.sum_le_sum fun ⟨y₁, y₂⟩ _ => ?_
                by_cases hne : y₁ = y₂
                · subst hne
                  have h0 : prob ν_t (fun t => y₁ ≠ y₁ ∧ Bad2 y₁ y₁ t) = 0 := by simpa using prob_false ν_t
                  rw [h0]; positivity
                · exact le_trans (prob_mono hν_isProb.1 fun _ h => h.2) (hBad2_le y₁ y₂ hne)
          _ = ((Fintype.card (B × B) : ℕ) : ℝ) * ((R_tot : ℝ) * (η / c_lo_lb)) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ = ((h : ℝ) ^ 2) * ((R_tot : ℝ) * (η / c_lo_lb)) := by
                rw [Fintype.card_prod, Nat.cast_mul, sq]
      linarith
    exact le_trans hsum_le_prob (mul_le_mul_of_nonneg_left hunion_prob (le_of_lt hp_pos))
  calc
    (∑ p : (U → Fin n) × (∀ z : U, Fin (P.r z.1) → Fin n),
        ∑ G : RegGType H P hU flip Reg p,
          if ¬RegCleanGroups H P hU flip Reg p G then
            ∑ _τ : B → Fin K, regWeightG H P hU flip Reg μ_in p G
          else 0)
        ≤ ∑ p : (U → Fin n) × (∀ z : U, Fin (P.r z.1) → Fin n),
            μ_in p * (((h : ℝ) * ((R_tot : ℝ) + (h : ℝ)) + (h : ℝ) ^ 2 * (R_tot : ℝ)) * (η / c_lo_lb)) :=
          Finset.sum_le_sum fun p _ => hper_p p
    _ = (∑ p, μ_in p) *
          (((h : ℝ) * ((R_tot : ℝ) + (h : ℝ)) + (h : ℝ) ^ 2 * (R_tot : ℝ)) * (η / c_lo_lb)) :=
          (Finset.sum_mul _ _ _).symm
    _ = ((h : ℝ) * ((R_tot : ℝ) + (h : ℝ)) + (h : ℝ) ^ 2 * (R_tot : ℝ)) * (η / c_lo_lb) := by
          rw [hμ_prob.2, one_mul]
    _ ≤ δ / 4 := hη_bound

/-- Total weight `∑_p ∑_G weightG p G * K^h ≤ 1`. -/
private lemma regLaw_total_weight_le {n K : ℕ} (H : PrunedHost n) (P : ConnectedPiece I)
    {U : Finset I} (hU : P.IsConnectedSub U) (flip : Bool) {η : ℝ}
    (Reg : ∀ y : P.boundaryExt U,
      Finset (RegGroup H P (P.compAt hU y) (P.compAt_isConnectedSub hU y) K flip))
    (hReg_val : ∀ y, ValidRegister H P (P.compAt hU y) (P.compAt_isConnectedSub hU y)
      ⟨y.1, P.mem_compAt_self hU y⟩ K flip η (Reg y))
    (μ_in : ((U → Fin n) × (∀ z : U, Fin (P.r z.1) → Fin n)) → ℝ)
    (hμ_prob : IsProb μ_in) {C_marg : ℝ}
    (hμ_marg : ∀ (u : U) (a : Fin n),
      marginal μ_in (fun p => p.1 u) a ≤ C_marg * H.nuClass (xor (P.isA u.1) flip) a) :
    (∑ p : (U → Fin n) × (∀ z : U, Fin (P.r z.1) → Fin n),
      ∑ G : RegGType H P hU flip Reg p,
        regWeightG H P hU flip Reg μ_in p G * (K : ℝ) ^ (Fintype.card (P.boundaryExt U))) ≤ 1 := by
  classical
  let B := P.boundaryExt U
  let h : ℕ := Fintype.card B
  let μ := H.regLaw P U hU μ_in
  have hμ_isProb : IsProb μ := H.regLaw_isProb_of_marg P U hU flip hμ_prob hμ_marg
  have hper_p : ∀ p : (U → Fin n) × (∀ z : U, Fin (P.r z.1) → Fin n),
      (∑ G : RegGType H P hU flip Reg p, regWeightG H P hU flip Reg μ_in p G * (K : ℝ) ^ h) ≤ μ_in p := by
    intro p
    by_cases hp0 : μ_in p = 0
    · have h0 : ∀ G : RegGType H P hU flip Reg p, regWeightG H P hU flip Reg μ_in p G = 0 :=
        fun G => by simp [regWeightG, hp0]
      simp [hp0, h0]
    have hp_pos : 0 < μ_in p := lt_of_le_of_ne (hμ_prob.1 p) (Ne.symm hp0)
    have h1 : (∑ G : RegGType H P hU flip Reg p, regWeightG H P hU flip Reg μ_in p G * (K : ℝ) ^ h) =
        ∑ q : RegGType H P hU flip Reg p × (B → Fin K), μ (p.1, p.2, regTOf q.1 q.2) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun G _ => ?_
      calc
        regWeightG H P hU flip Reg μ_in p G * (K : ℝ) ^ h
            = ((Fintype.card (B → Fin K) : ℕ) : ℝ) * regWeightG H P hU flip Reg μ_in p G := by
              rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, mul_comm]
        _ = ∑ _τ : B → Fin K, regWeightG H P hU flip Reg μ_in p G := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = ∑ τ : B → Fin K, μ (p.1, p.2, regTOf G τ) :=
              Finset.sum_congr rfl fun τ _ => (regLaw_eq_regWeightG H P hU flip Reg μ_in p G τ).symm
    rw [h1]
    have h2 : (∑ q : RegGType H P hU flip Reg p × (B → Fin K), μ (p.1, p.2, regTOf q.1 q.2)) =
        ∑ t ∈ (Finset.univ : Finset (RegGType H P hU flip Reg p × (B → Fin K))).image
            (fun q => regTOf q.1 q.2), μ (p.1, p.2, t) :=
      (Finset.sum_image (f := fun t => μ (p.1, p.2, t))
        (fun q₁ _ q₂ _ heq => regTOf_injective hReg_val p heq)).symm
    rw [h2]
    calc
      ∑ t ∈ (Finset.univ : Finset (RegGType H P hU flip Reg p × (B → Fin K))).image
            (fun q => regTOf q.1 q.2), μ (p.1, p.2, t)
          ≤ ∑ t : B → Fin n, μ (p.1, p.2, t) :=
            Finset.sum_le_univ_sum_of_nonneg fun t => hμ_isProb.1 (p.1, p.2, t)
      _ = μ_in p := by
            unfold μ PrunedHost.regLaw
            dsimp only
            rw [← Finset.mul_sum, ← Fintype.prod_sum (fun (y : B) (v : Fin n) =>
              H.transP (p.1 (P.boundaryNbr hU y)) v)]
            have hprod1 : ∏ y : B, ∑ v : Fin n, H.transP (p.1 (P.boundaryNbr hU y)) v = 1 :=
              Finset.prod_eq_one fun y _ =>
                (H.transP_isProb_of_degH_pos
                  (regLaw_supp_in H P flip hμ_prob hμ_marg hp_pos (P.boundaryNbr hU y)).1).2
            rw [hprod1, mul_one]
  calc
    ∑ p, ∑ G : RegGType H P hU flip Reg p, regWeightG H P hU flip Reg μ_in p G * (K : ℝ) ^ h
        ≤ ∑ p, μ_in p := Finset.sum_le_sum fun p _ => hper_p p
    _ = 1 := hμ_prob.2

open scoped Classical in
/-- Bound 3 in Lemma 4: for every `(p, G)`, at most `(h * B_fix + h^2 * |I|) * K^(h-1)` tuples `τ`
fail `RegCleanMembers`, so total weight of `¬RegCleanMembers` is at most `δ / 4`. -/
private lemma regLaw_cleanMembers_bound {n K : ℕ} (H : PrunedHost n) (P : ConnectedPiece I)
    {U : Finset I} (hU : P.IsConnectedSub U) (flip : Bool) {η δ : ℝ}
    (hK_pos : 1 ≤ K) (hh_pos : 1 ≤ Fintype.card (P.boundaryExt U)) (hδ_pos : 0 < δ)
    (Reg : ∀ y : P.boundaryExt U,
      Finset (RegGroup H P (P.compAt hU y) (P.compAt_isConnectedSub hU y) K flip))
    (hReg_val : ∀ y, ValidRegister H P (P.compAt hU y) (P.compAt_isConnectedSub hU y)
      ⟨y.1, P.mem_compAt_self hU y⟩ K flip η (Reg y))
    (μ_in : ((U → Fin n) × (∀ z : U, Fin (P.r z.1) → Fin n)) → ℝ)
    (hμ_prob : IsProb μ_in) {C_marg : ℝ}
    (hμ_marg : ∀ (u : U) (a : Fin n),
      marginal μ_in (fun p => p.1 u) a ≤ C_marg * H.nuClass (xor (P.isA u.1) flip) a)
    (hK_clean :
      let h := Fintype.card (P.boundaryExt U)
      let R_tot := ∑ z : I, P.r z
      let B_fix := R_tot + h + h * R_tot
      (((h * B_fix + h ^ 2 * Fintype.card I : ℕ) : ℝ) / (K : ℝ)) ≤ δ / 4) :
    (∑ p : (U → Fin n) × (∀ z : U, Fin (P.r z.1) → Fin n),
      ∑ G : RegGType H P hU flip Reg p,
        ∑ τ : P.boundaryExt U → Fin K,
          if ¬RegCleanMembers H P hU flip Reg p G τ then
            regWeightG H P hU flip Reg μ_in p G
          else 0) ≤ δ / 4 := by
  classical
  let B := P.boundaryExt U
  let h : ℕ := Fintype.card B
  let R_tot : ℕ := ∑ z : I, P.r z
  let B_fix : ℕ := R_tot + h + h * R_tot
  have hK_real_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hBadMembers_card : ∀ (p : (U → Fin n) × (∀ z : U, Fin (P.r z.1) → Fin n))
      (G : RegGType H P hU flip Reg p),
      ((Finset.univ : Finset (B → Fin K)).filter (fun τ => ¬RegCleanMembers H P hU flip Reg p G τ)).card ≤
        (h * B_fix + h ^ 2 * Fintype.card I) * K ^ (h - 1) := by
    intro p G
    let Fixed : Finset (Fin n) :=
      (Finset.univ.biUnion (fun z : U => Finset.univ.image (fun i : Fin (P.r z.1) => p.2 z i))) ∪
      (Finset.univ.image (fun y : B => p.1 (P.boundaryNbr hU y))) ∪
      (Finset.univ.biUnion (fun y : B => (G y).1.nonrefRoots ⟨y.1, P.mem_compAt_self hU y⟩))
    have hFixed_card : Fixed.card ≤ B_fix := by
      have h1 : (Finset.univ.biUnion (fun z : U =>
          Finset.univ.image (fun i : Fin (P.r z.1) => p.2 z i))).card ≤ R_tot := by
        calc
          _ ≤ ∑ z : U, (Finset.univ.image (fun i : Fin (P.r z.1) => p.2 z i)).card := Finset.card_biUnion_le
          _ ≤ ∑ z : U, P.r z.1 := Finset.sum_le_sum fun _ _ => le_trans Finset.card_image_le (by simp)
          _ = ∑ z ∈ U, P.r z := Finset.sum_attach U (fun z => P.r z)
          _ ≤ R_tot := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      have h2 : (Finset.univ.image (fun y : B => p.1 (P.boundaryNbr hU y))).card ≤ h :=
        le_trans Finset.card_image_le (by simp [h])
      have h3 : (Finset.univ.biUnion (fun y : B =>
          (G y).1.nonrefRoots ⟨y.1, P.mem_compAt_self hU y⟩)).card ≤ h * R_tot := by
        calc
          _ ≤ ∑ y : B, ((G y).1.nonrefRoots ⟨y.1, P.mem_compAt_self hU y⟩).card := Finset.card_biUnion_le
          _ ≤ ∑ _y : B, R_tot := Finset.sum_le_sum fun y _ => by
                calc
                  ((G y).1.nonrefRoots ⟨y.1, P.mem_compAt_self hU y⟩).card
                      ≤ ∑ z : P.compAt hU y, P.r z.1 := (G y).1.card_nonrefRoots_le _
                  _ = ∑ z ∈ P.compAt hU y, P.r z := Finset.sum_attach (P.compAt hU y) (fun z => P.r z)
                  _ ≤ R_tot := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          _ = h * R_tot := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      exact le_trans (Finset.card_union_le _ _)
        (Nat.add_le_add (le_trans (Finset.card_union_le _ _) (Nat.add_le_add h1 h2)) h3)
    let BadF := Finset.univ.biUnion (fun y : B => Fixed.biUnion (fun v =>
      (Finset.univ : Finset (B → Fin K)).filter (fun τ => v ∈ (G y).1.memberInterior (τ y))))
    let BadP := (Finset.univ : Finset (B × B)).biUnion (fun q =>
      if q.1 ≠ q.2 then
        (Finset.univ : Finset (B → Fin K)).filter (fun τ =>
          ¬Disjoint ((G q.1).1.memberInterior (τ q.1)) ((G q.2).1.memberInterior (τ q.2)))
      else ∅)
    have hsub : ((Finset.univ : Finset (B → Fin K)).filter
        (fun τ => ¬RegCleanMembers H P hU flip Reg p G τ)) ⊆ BadF ∪ BadP := by
      intro τ hτ
      have hnc := (Finset.mem_filter.mp hτ).2
      rw [Finset.mem_union]
      by_cases h1 : ∀ (y : B) (z : U) (i : Fin (P.r z.1)), p.2 z i ∉ (G y).1.memberInterior (τ y)
      · by_cases h2 : ∀ y₁ y₂ : B, p.1 (P.boundaryNbr hU y₂) ∉ (G y₁).1.memberInterior (τ y₁)
        · by_cases h3 : ∀ y₁ y₂ : B, Disjoint ((G y₁).1.memberInterior (τ y₁))
              ((G y₂).1.nonrefRoots ⟨y₂.1, P.mem_compAt_self hU y₂⟩)
          · right
            have h4 : ¬∀ y₁ y₂ : B, y₁ ≠ y₂ →
                Disjoint ((G y₁).1.memberInterior (τ y₁)) ((G y₂).1.memberInterior (τ y₂)) :=
              fun h4 => hnc ⟨h1, h2, h3, h4⟩
            push Not at h4
            rcases h4 with ⟨y₁, y₂, hne, hnd⟩
            exact Finset.mem_biUnion.mpr ⟨(y₁, y₂), Finset.mem_univ _, by
              dsimp only
              split_ifs
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd⟩⟩
          · left
            push Not at h3
            rcases h3 with ⟨y₁, y₂, hnd⟩
            rw [Finset.not_disjoint_iff] at hnd
            rcases hnd with ⟨v, hv1, hv2⟩
            exact Finset.mem_biUnion.mpr ⟨y₁, Finset.mem_univ _, Finset.mem_biUnion.mpr
              ⟨v, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y₂, Finset.mem_univ _, hv2⟩),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1⟩⟩⟩
        · left
          push Not at h2
          rcases h2 with ⟨y₁, y₂, hmem⟩
          exact Finset.mem_biUnion.mpr ⟨y₁, Finset.mem_univ _, Finset.mem_biUnion.mpr
            ⟨p.1 (P.boundaryNbr hU y₂),
              Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y₂, Finset.mem_univ _, rfl⟩)),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩⟩⟩
      · left
        push Not at h1
        rcases h1 with ⟨y, z, i, hmem⟩
        exact Finset.mem_biUnion.mpr ⟨y, Finset.mem_univ _, Finset.mem_biUnion.mpr
          ⟨p.2 z i, Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_biUnion.mpr ⟨z, Finset.mem_univ _, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩⟩⟩
    have hBadF_le : BadF.card ≤ h * B_fix * K ^ (h - 1) := by
      calc
        BadF.card ≤ ∑ y : B, (Fixed.biUnion (fun v =>
              (Finset.univ : Finset (B → Fin K)).filter (fun τ => v ∈ (G y).1.memberInterior (τ y)))).card :=
              Finset.card_biUnion_le
        _ ≤ ∑ y : B, ∑ v ∈ Fixed,
              ((Finset.univ : Finset (B → Fin K)).filter (fun τ => v ∈ (G y).1.memberInterior (τ y))).card :=
              Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
        _ ≤ ∑ _y : B, ∑ _v ∈ Fixed, K ^ (h - 1) :=
              Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun v _ =>
                card_tuples_hit_vertex_le y (fun m => (G y).1.memberInterior m)
                  (fun m₁ m₂ hne => (G y).1.disjoint_memberInterior hne) v
        _ = h * (Fixed.card * K ^ (h - 1)) := by simp [Finset.sum_const, smul_eq_mul, h]
        _ ≤ h * (B_fix * K ^ (h - 1)) := Nat.mul_le_mul_left h (Nat.mul_le_mul_right _ hFixed_card)
        _ = h * B_fix * K ^ (h - 1) := by ring
    have hBadP_le : BadP.card ≤ h ^ 2 * Fintype.card I * K ^ (h - 1) := by
      calc
        BadP.card ≤ ∑ q : B × B, (if q.1 ≠ q.2 then
              (Finset.univ : Finset (B → Fin K)).filter (fun τ =>
                ¬Disjoint ((G q.1).1.memberInterior (τ q.1)) ((G q.2).1.memberInterior (τ q.2)))
            else ∅).card := Finset.card_biUnion_le
        _ ≤ ∑ _q : B × B, (Fintype.card I * K ^ (h - 1)) := by
              refine Finset.sum_le_sum fun ⟨y₁, y₂⟩ _ => ?_
              dsimp only
              split_ifs with hne
              · exact card_tuples_pair_collision_le (m_sz := Fintype.card I) hne
                  (fun y m => (G y).1.memberInterior m)
                  (fun y m₁ m₂ hm => (G y).1.disjoint_memberInterior hm)
                  (fun m => by
                    rw [(G y₁).1.card_memberInterior m]
                    exact le_of_lt (P.compAt_card_lt hU y₁))
              · simp
        _ = Fintype.card (B × B) * (Fintype.card I * K ^ (h - 1)) := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ = h ^ 2 * Fintype.card I * K ^ (h - 1) := by rw [Fintype.card_prod, sq]; ring
    calc
      ((Finset.univ : Finset (B → Fin K)).filter (fun τ => ¬RegCleanMembers H P hU flip Reg p G τ)).card
          ≤ BadF.card + BadP.card := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      _ ≤ h * B_fix * K ^ (h - 1) + h ^ 2 * Fintype.card I * K ^ (h - 1) := Nat.add_le_add hBadF_le hBadP_le
      _ = (h * B_fix + h ^ 2 * Fintype.card I) * K ^ (h - 1) := by ring
  have hweight_nonneg : ∀ p (G : RegGType H P hU flip Reg p), 0 ≤ regWeightG H P hU flip Reg μ_in p G :=
    fun p G => mul_nonneg (hμ_prob.1 p) (Finset.prod_nonneg fun _ _ => by positivity)
  have hKpow : (K : ℝ) ^ (h - 1) * (K : ℝ) = (K : ℝ) ^ h := by
    rw [← pow_succ, Nat.sub_add_cancel hh_pos]
  have hper : ∀ p (G : RegGType H P hU flip Reg p),
      (∑ τ : B → Fin K, if ¬RegCleanMembers H P hU flip Reg p G τ then
          regWeightG H P hU flip Reg μ_in p G else 0) ≤
        (δ / 4) * (regWeightG H P hU flip Reg μ_in p G * (K : ℝ) ^ h) := by
    intro p G
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard_r : (((Finset.univ : Finset (B → Fin K)).filter
        (fun τ => ¬RegCleanMembers H P hU flip Reg p G τ)).card : ℝ) ≤ (δ / 4) * (K : ℝ) ^ h := by
      have h1 : (((Finset.univ : Finset (B → Fin K)).filter
          (fun τ => ¬RegCleanMembers H P hU flip Reg p G τ)).card : ℝ) ≤
          ((h * B_fix + h ^ 2 * Fintype.card I : ℕ) : ℝ) * (K : ℝ) ^ (h - 1) := by
        exact_mod_cast hBadMembers_card p G
      have h2 : ((h * B_fix + h ^ 2 * Fintype.card I : ℕ) : ℝ) ≤ (δ / 4) * (K : ℝ) :=
        (div_le_iff₀ hK_real_pos).mp hK_clean
      calc
        (((Finset.univ : Finset (B → Fin K)).filter
            (fun τ => ¬RegCleanMembers H P hU flip Reg p G τ)).card : ℝ)
            ≤ ((δ / 4) * (K : ℝ)) * (K : ℝ) ^ (h - 1) :=
              le_trans h1 (mul_le_mul_of_nonneg_right h2 (by positivity))
        _ = (δ / 4) * ((K : ℝ) ^ (h - 1) * (K : ℝ)) := by ring
        _ = (δ / 4) * (K : ℝ) ^ h := by rw [hKpow]
    calc
      (((Finset.univ : Finset (B → Fin K)).filter
          (fun τ => ¬RegCleanMembers H P hU flip Reg p G τ)).card : ℝ) * regWeightG H P hU flip Reg μ_in p G
          ≤ ((δ / 4) * (K : ℝ) ^ h) * regWeightG H P hU flip Reg μ_in p G :=
            mul_le_mul_of_nonneg_right hcard_r (hweight_nonneg p G)
      _ = (δ / 4) * (regWeightG H P hU flip Reg μ_in p G * (K : ℝ) ^ h) := by ring
  have htot := regLaw_total_weight_le H P hU flip Reg hReg_val μ_in hμ_prob hμ_marg
  calc
    ∑ p, ∑ G : RegGType H P hU flip Reg p, ∑ τ : B → Fin K,
        (if ¬RegCleanMembers H P hU flip Reg p G τ then regWeightG H P hU flip Reg μ_in p G else 0)
        ≤ ∑ p, ∑ G : RegGType H P hU flip Reg p,
            (δ / 4) * (regWeightG H P hU flip Reg μ_in p G * (K : ℝ) ^ h) :=
          Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun G _ => hper p G
    _ = (δ / 4) * ∑ p, ∑ G : RegGType H P hU flip Reg p,
          regWeightG H P hU flip Reg μ_in p G * (K : ℝ) ^ h := by simp_rw [← Finset.mul_sum]
    _ ≤ (δ / 4) * 1 := mul_le_mul_of_nonneg_left htot (by positivity)
    _ = δ / 4 := mul_one _

open scoped Classical in
/-- Combine the three loss bounds (`≤ δ / 4` each) against rich mass `≥ 2δ` to extract a single
clean `(p, G)` with at least `δ * K^h` clean rich member tuples `τ`. -/
private lemma regLaw_exists_clean_rich_pG {n K R_val : ℕ} (H : PrunedHost n) (P : ConnectedPiece I)
    {U : Finset I} (hU : P.IsConnectedSub U) (flip : Bool) {η δ : ℝ} (hδ_pos : 0 < δ)
    (Reg : ∀ y : P.boundaryExt U,
      Finset (RegGroup H P (P.compAt hU y) (P.compAt_isConnectedSub hU y) K flip))
    (hReg_val : ∀ y, ValidRegister H P (P.compAt hU y) (P.compAt_isConnectedSub hU y)
      ⟨y.1, P.mem_compAt_self hU y⟩ K flip η (Reg y))
    (μ_in : ((U → Fin n) × (∀ z : U, Fin (P.r z.1) → Fin n)) → ℝ)
    (hμ_prob : IsProb μ_in) {C_marg : ℝ}
    (hμ_marg : ∀ (u : U) (a : Fin n),
      marginal μ_in (fun p => p.1 u) a ≤ C_marg * H.nuClass (xor (P.isA u.1) flip) a)
    (hpos : 2 * δ ≤ prob (H.regLaw P U hU μ_in)
      (fun ω => DistinctInnerAndExt P U ω.1 ω.2.1 ω.2.2 ∧
        HasDisjointRealisations H.hostG P U hU flip ω.2.1 ω.2.2 R_val))
    (hBound_unreg : prob (H.regLaw P U hU μ_in)
      (fun ω => ¬∀ y : P.boundaryExt U,
        RegAt H P hU flip Reg y (ω.1 (P.boundaryNbr hU y)) (ω.2.2 y)) ≤ δ / 4)
    (hBound_groups :
      (∑ p : (U → Fin n) × (∀ z : U, Fin (P.r z.1) → Fin n),
        ∑ G : RegGType H P hU flip Reg p,
          if ¬RegCleanGroups H P hU flip Reg p G then
            ∑ _τ : P.boundaryExt U → Fin K, regWeightG H P hU flip Reg μ_in p G
          else 0) ≤ δ / 4)
    (hBound_members :
      (∑ p : (U → Fin n) × (∀ z : U, Fin (P.r z.1) → Fin n),
        ∑ G : RegGType H P hU flip Reg p,
          ∑ τ : P.boundaryExt U → Fin K,
            if ¬RegCleanMembers H P hU flip Reg p G τ then
              regWeightG H P hU flip Reg μ_in p G
            else 0) ≤ δ / 4) :
    ∃ (p : (U → Fin n) × (∀ z : U, Fin (P.r z.1) → Fin n)) (G : RegGType H P hU flip Reg p),
      RegCleanGroups H P hU flip Reg p G ∧
      δ * (K : ℝ) ^ (Fintype.card (P.boundaryExt U)) ≤
        (((Finset.univ : Finset (P.boundaryExt U → Fin K)).filter (fun τ =>
          RegCleanMembers H P hU flip Reg p G τ ∧
          DistinctInnerAndExt P U p.1 p.2 (regTOf G τ) ∧
          HasDisjointRealisations H.hostG P U hU flip p.2 (regTOf G τ) R_val)).card : ℝ) := by
  classical
  let B := P.boundaryExt U
  let h : ℕ := Fintype.card B
  let μ := H.regLaw P U hU μ_in
  have hμ_isProb : IsProb μ := H.regLaw_isProb_of_marg P U hU flip hμ_prob hμ_marg
  let RichEv (p : (U → Fin n) × (∀ z : U, Fin (P.r z.1) → Fin n)) (t : B → Fin n) : Prop :=
    DistinctInnerAndExt P U p.1 p.2 t ∧ HasDisjointRealisations H.hostG P U hU flip p.2 t R_val
  have hweight_nonneg : ∀ p (G : RegGType H P hU flip Reg p), 0 ≤ regWeightG H P hU flip Reg μ_in p G :=
    fun p G => mul_nonneg (hμ_prob.1 p) (Finset.prod_nonneg fun _ _ => by positivity)
  have htot := regLaw_total_weight_le H P hU flip Reg hReg_val μ_in hμ_prob hμ_marg
  have hCleanRich_ge : δ ≤
      ∑ p : (U → Fin n) × (∀ z : U, Fin (P.r z.1) → Fin n),
        ∑ G : RegGType H P hU flip Reg p, if RegCleanGroups H P hU flip Reg p G then
          ∑ τ : B → Fin K, if RegCleanMembers H P hU flip Reg p G τ ∧ RichEv p (regTOf G τ) then
            regWeightG H P hU flip Reg μ_in p G else 0
        else 0 := by
    have hreg_rich : prob μ (fun ω => RichEv (ω.1, ω.2.1) ω.2.2 ∧
          ∀ y : B, RegAt H P hU flip Reg y (ω.1 (P.boundaryNbr hU y)) (ω.2.2 y)) ≥ 2 * δ - δ / 4 := by
      have h1 := prob_mono hμ_isProb.1 (E := fun ω => RichEv (ω.1, ω.2.1) ω.2.2)
        (F := fun ω => (RichEv (ω.1, ω.2.1) ω.2.2 ∧
            ∀ y : B, RegAt H P hU flip Reg y (ω.1 (P.boundaryNbr hU y)) (ω.2.2 y)) ∨
          ¬∀ y : B, RegAt H P hU flip Reg y (ω.1 (P.boundaryNbr hU y)) (ω.2.2 y))
        (fun ω h => by
          by_cases hr : ∀ y : B, RegAt H P hU flip Reg y (ω.1 (P.boundaryNbr hU y)) (ω.2.2 y)
          · exact Or.inl ⟨h, hr⟩
          · exact Or.inr hr)
      have h2 := prob_or_le hμ_isProb.1
        (fun ω => RichEv (ω.1, ω.2.1) ω.2.2 ∧
          ∀ y : B, RegAt H P hU flip Reg y (ω.1 (P.boundaryNbr hU y)) (ω.2.2 y))
        (fun ω => ¬∀ y : B, RegAt H P hU flip Reg y (ω.1 (P.boundaryNbr hU y)) (ω.2.2 y))
      linarith
    have hrew_reg : prob μ (fun ω => RichEv (ω.1, ω.2.1) ω.2.2 ∧
          ∀ y : B, RegAt H P hU flip Reg y (ω.1 (P.boundaryNbr hU y)) (ω.2.2 y)) =
        ∑ p : (U → Fin n) × (∀ z : U, Fin (P.r z.1) → Fin n),
          ∑ G : RegGType H P hU flip Reg p, ∑ τ : B → Fin K,
            if RichEv p (regTOf G τ) then regWeightG H P hU flip Reg μ_in p G else 0 := by
      unfold prob
      let eP : ((U → Fin n) × (∀ z : U, Fin (P.r z.1) → Fin n) × (B → Fin n)) ≃
          ((U → Fin n) × (∀ z : U, Fin (P.r z.1) → Fin n)) × (B → Fin n) :=
        (Equiv.prodAssoc _ _ _).symm
      rw [← Fintype.sum_equiv eP.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp0 : μ_in p = 0
      · have h0L : ∀ t : B → Fin n, μ (p.1, p.2, t) = 0 := fun t => by simp [μ, PrunedHost.regLaw, hp0]
        have h0R : ∀ G : RegGType H P hU flip Reg p, regWeightG H P hU flip Reg μ_in p G = 0 :=
          fun G => by simp [regWeightG, hp0]
        simp [eP, h0L, h0R]
      rw [← Fintype.sum_prod_type (f := fun q : RegGType H P hU flip Reg p × (B → Fin K) =>
        if RichEv p (regTOf q.1 q.2) then regWeightG H P hU flip Reg μ_in p q.1 else 0)]
      have hLHS_f : (∑ t : B → Fin n,
            if RichEv p t ∧ ∀ y : B, RegAt H P hU flip Reg y (p.1 (P.boundaryNbr hU y)) (t y) then
              μ (p.1, p.2, t) else 0) =
          ∑ t ∈ (Finset.univ : Finset (B → Fin n)).filter
              (fun t => RichEv p t ∧ ∀ y : B, RegAt H P hU flip Reg y (p.1 (P.boundaryNbr hU y)) (t y)),
              μ (p.1, p.2, t) := by rw [Finset.sum_filter]
      have hRHS_f : (∑ q : RegGType H P hU flip Reg p × (B → Fin K),
            if RichEv p (regTOf q.1 q.2) then regWeightG H P hU flip Reg μ_in p q.1 else 0) =
          ∑ q ∈ (Finset.univ : Finset (RegGType H P hU flip Reg p × (B → Fin K))).filter
              (fun q => RichEv p (regTOf q.1 q.2)),
              μ (p.1, p.2, regTOf q.1 q.2) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun q _ => ?_
        split_ifs
        · exact (regLaw_eq_regWeightG H P hU flip Reg μ_in p q.1 q.2).symm
        · rfl
      trans (∑ t : B → Fin n,
          if RichEv p t ∧ ∀ y : B, RegAt H P hU flip Reg y (p.1 (P.boundaryNbr hU y)) (t y) then
            μ (p.1, p.2, t) else 0)
      · refine Finset.sum_congr rfl fun t _ => ?_
        by_cases h : RichEv p t ∧ ∀ y : B, RegAt H P hU flip Reg y (p.1 (P.boundaryNbr hU y)) (t y) <;>
          simp [h, eP]
      rw [hLHS_f, hRHS_f]
      symm
      refine Finset.sum_bij (fun q _ => regTOf q.1 q.2) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro q hq
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2, fun y => ?_⟩
        have hgy := Finset.mem_filter.mp (q.1 y).2
        exact ⟨(q.1 y).1, hgy.1, hgy.2, q.2 y, rfl⟩
      · intro q₁ _ q₂ _ h; exact regTOf_injective hReg_val p h
      · intro t ht
        rcases (Finset.mem_filter.mp ht).2 with ⟨hrich, hreg⟩
        obtain ⟨G, τ, hGτ⟩ := regTOf_surjective p t hreg
        exact ⟨(G, τ), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hGτ.symm ▸ hrich⟩, hGτ⟩
    rw [hrew_reg] at hreg_rich
    have hsplit_sum :
        (∑ p : (U → Fin n) × (∀ z : U, Fin (P.r z.1) → Fin n),
          ∑ G : RegGType H P hU flip Reg p, ∑ τ : B → Fin K,
            if RichEv p (regTOf G τ) then regWeightG H P hU flip Reg μ_in p G else 0) ≤
        (∑ p : (U → Fin n) × (∀ z : U, Fin (P.r z.1) → Fin n),
          ∑ G : RegGType H P hU flip Reg p, if RegCleanGroups H P hU flip Reg p G then
            ∑ τ : B → Fin K, if RegCleanMembers H P hU flip Reg p G τ ∧ RichEv p (regTOf G τ) then
              regWeightG H P hU flip Reg μ_in p G else 0
          else 0) +
        (∑ p : (U → Fin n) × (∀ z : U, Fin (P.r z.1) → Fin n),
          ∑ G : RegGType H P hU flip Reg p, if ¬RegCleanGroups H P hU flip Reg p G then
            ∑ _τ : B → Fin K, regWeightG H P hU flip Reg μ_in p G else 0) +
        (∑ p : (U → Fin n) × (∀ z : U, Fin (P.r z.1) → Fin n),
          ∑ G : RegGType H P hU flip Reg p, ∑ τ : B → Fin K,
            if ¬RegCleanMembers H P hU flip Reg p G τ then
              regWeightG H P hU flip Reg μ_in p G else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun G _ => ?_
      by_cases hcg : RegCleanGroups H P hU flip Reg p G
      · simp only [hcg, ↓reduceIte, not_true_eq_false, add_zero]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun τ _ => ?_
        by_cases hcm : RegCleanMembers H P hU flip Reg p G τ <;> by_cases hr : RichEv p (regTOf G τ) <;>
          simp [hcm, hr, hweight_nonneg p G]
      · simp only [hcg, ↓reduceIte, not_false_eq_true, zero_add]
        have h1 : (∑ τ : B → Fin K, if RichEv p (regTOf G τ) then regWeightG H P hU flip Reg μ_in p G else 0) ≤
            ∑ _τ : B → Fin K, regWeightG H P hU flip Reg μ_in p G :=
          Finset.sum_le_sum fun τ _ => by split_ifs; exact le_rfl; exact hweight_nonneg p G
        have h2 : 0 ≤ ∑ τ : B → Fin K,
            if ¬RegCleanMembers H P hU flip Reg p G τ then regWeightG H P hU flip Reg μ_in p G else 0 :=
          Finset.sum_nonneg fun τ _ => by split_ifs; exact le_rfl; exact hweight_nonneg p G
        linarith
    linarith
  by_contra hnone
  push Not at hnone
  have hle_sum : (∑ p : (U → Fin n) × (∀ z : U, Fin (P.r z.1) → Fin n),
        ∑ G : RegGType H P hU flip Reg p, if RegCleanGroups H P hU flip Reg p G then
          ∑ τ : B → Fin K, if RegCleanMembers H P hU flip Reg p G τ ∧ RichEv p (regTOf G τ) then
            regWeightG H P hU flip Reg μ_in p G else 0
        else 0) ≤
      ∑ p : (U → Fin n) × (∀ z : U, Fin (P.r z.1) → Fin n),
        ∑ G : RegGType H P hU flip Reg p,
          if RegCleanGroups H P hU flip Reg p G then
            (((Finset.univ : Finset (B → Fin K)).filter
              (fun τ => RegCleanMembers H P hU flip Reg p G τ ∧ RichEv p (regTOf G τ))).card : ℝ) *
              regWeightG H P hU flip Reg μ_in p G
          else 0 := by
    refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun G _ => ?_
    split_ifs
    · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    · exact le_rfl
  by_cases hall0 : ∀ p (G : RegGType H P hU flip Reg p),
      RegCleanGroups H P hU flip Reg p G → regWeightG H P hU flip Reg μ_in p G = 0
  · have h0 : (∑ p : (U → Fin n) × (∀ z : U, Fin (P.r z.1) → Fin n),
        ∑ G : RegGType H P hU flip Reg p, if RegCleanGroups H P hU flip Reg p G then
          ∑ τ : B → Fin K, if RegCleanMembers H P hU flip Reg p G τ ∧ RichEv p (regTOf G τ) then
            regWeightG H P hU flip Reg μ_in p G else 0
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun G _ => ?_
      split_ifs with hcg
      · simp [hall0 p G hcg]
      · rfl
    linarith
  · push Not at hall0
    rcases hall0 with ⟨p₀, G₀, hcg0, hwne0⟩
    have hwpos0 : 0 < regWeightG H P hU flip Reg μ_in p₀ G₀ :=
      lt_of_le_of_ne (hweight_nonneg p₀ G₀) (Ne.symm hwne0)
    have hstrict : (∑ p : (U → Fin n) × (∀ z : U, Fin (P.r z.1) → Fin n),
          ∑ G : RegGType H P hU flip Reg p, if RegCleanGroups H P hU flip Reg p G then
            (((Finset.univ : Finset (B → Fin K)).filter
              (fun τ => RegCleanMembers H P hU flip Reg p G τ ∧ RichEv p (regTOf G τ))).card : ℝ) *
              regWeightG H P hU flip Reg μ_in p G
          else 0) <
        ∑ p : (U → Fin n) × (∀ z : U, Fin (P.r z.1) → Fin n),
          ∑ G : RegGType H P hU flip Reg p, δ * (regWeightG H P hU flip Reg μ_in p G * (K : ℝ) ^ h) := by
      refine Finset.sum_lt_sum (fun p _ => Finset.sum_le_sum fun G _ => ?_) ⟨p₀, Finset.mem_univ _, ?_⟩
      · split_ifs with hcg
        · have hlt_c := hnone p G hcg
          calc
            (((Finset.univ : Finset (B → Fin K)).filter
                (fun τ => RegCleanMembers H P hU flip Reg p G τ ∧ RichEv p (regTOf G τ))).card : ℝ) *
                regWeightG H P hU flip Reg μ_in p G
                ≤ (δ * (K : ℝ) ^ h) * regWeightG H P hU flip Reg μ_in p G :=
                  mul_le_mul_of_nonneg_right (le_of_lt hlt_c) (hweight_nonneg p G)
            _ = δ * (regWeightG H P hU flip Reg μ_in p G * (K : ℝ) ^ h) := by ring
        · exact mul_nonneg (le_of_lt hδ_pos) (mul_nonneg (hweight_nonneg p G) (by positivity))
      · refine Finset.sum_lt_sum (fun G _ => ?_) ⟨G₀, Finset.mem_univ _, ?_⟩
        · split_ifs with hcg
          · have hlt_c := hnone p₀ G hcg
            calc
              (((Finset.univ : Finset (B → Fin K)).filter
                  (fun τ => RegCleanMembers H P hU flip Reg p₀ G τ ∧ RichEv p₀ (regTOf G τ))).card : ℝ) *
                  regWeightG H P hU flip Reg μ_in p₀ G
                  ≤ (δ * (K : ℝ) ^ h) * regWeightG H P hU flip Reg μ_in p₀ G :=
                    mul_le_mul_of_nonneg_right (le_of_lt hlt_c) (hweight_nonneg p₀ G)
              _ = δ * (regWeightG H P hU flip Reg μ_in p₀ G * (K : ℝ) ^ h) := by ring
          · exact mul_nonneg (le_of_lt hδ_pos) (mul_nonneg (hweight_nonneg p₀ G) (by positivity))
        · simp only [hcg0, ↓reduceIte]
          have hlt_c := hnone p₀ G₀ hcg0
          calc
            (((Finset.univ : Finset (B → Fin K)).filter
                (fun τ => RegCleanMembers H P hU flip Reg p₀ G₀ τ ∧ RichEv p₀ (regTOf G₀ τ))).card : ℝ) *
                regWeightG H P hU flip Reg μ_in p₀ G₀
                < (δ * (K : ℝ) ^ h) * regWeightG H P hU flip Reg μ_in p₀ G₀ :=
                  mul_lt_mul_of_pos_right hlt_c hwpos0
            _ = δ * (regWeightG H P hU flip Reg μ_in p₀ G₀ * (K : ℝ) ^ h) := by ring
    have hrhs : (∑ p : (U → Fin n) × (∀ z : U, Fin (P.r z.1) → Fin n),
          ∑ G : RegGType H P hU flip Reg p, δ * (regWeightG H P hU flip Reg μ_in p G * (K : ℝ) ^ h)) ≤ δ := by
      simp_rw [← Finset.mul_sum]
      calc
        δ * ∑ p, ∑ G : RegGType H P hU flip Reg p,
            regWeightG H P hU flip Reg μ_in p G * (K : ℝ) ^ h ≤ δ * 1 :=
          mul_le_mul_of_nonneg_left htot (le_of_lt hδ_pos)
        _ = δ := mul_one _
    linarith

/-- **Lemma 4 (Registration, `lem:reg`, `powers.tex` lines 318–381):**
Along a `CounterexampleSeq mc`, if on a connected subpiece `U` (with inner law `μ_in` whose
vertex marginals are bounded by `C_marg * ν_class` and fresh independent `H`-steps on the
boundary cut edges) rich records with distinct interior images, labels, and exterior values occur
with uniformly positive probability `≥ ε₀` and packing size `R j → ∞`, then some position of `U`
has at least two neighbours in `I \ U` (and in particular `U ≠ Finset.univ`). -/
theorem lemma_registration {lam : ℝ} {mc : MinimalCounterexample lam}
    (seq : CounterexampleSeq mc)
    {U : Finset (Fin mc.m)} (hU : mc.piece.IsConnectedSub U)
    (μ_in : ∀ j, ((U → Fin (seq.n j)) × (∀ z : U, Fin (mc.piece.r z.1) → Fin (seq.n j))) → ℝ)
    (hμ_prob : ∀ j, IsProb (μ_in j))
    {C_marg : ℝ} (hC_marg : 0 < C_marg)
    (hμ_marg : ∀ j (u : U) (a : Fin (seq.n j)),
      marginal (μ_in j) (fun p => p.1 u) a ≤
        C_marg * (seq.H j).nuClass (xor (mc.piece.isA u.1) mc.flip) a)
    {R : ℕ → ℕ} (hR_tend : Tendsto R atTop atTop)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hpos : ∀ j, ε₀ ≤ prob ((seq.H j).regLaw mc.piece U hU (μ_in j))
      (fun ω => DistinctInnerAndExt mc.piece U ω.1 ω.2.1 ω.2.2 ∧
        HasDisjointRealisations (seq.H j).hostG mc.piece U hU mc.flip ω.2.1 ω.2.2 (R j))) :
    mc.piece.HasTwoExtNbrs U := by
  classical
  by_contra hnot_two
  let P := mc.piece
  -- Case 1: `U = Finset.univ` is impossible directly by `hasPrescribedCopy_of_disjointRealisations_univ`.
  by_cases hU_univ : U = Finset.univ
  · subst hU_univ
    obtain ⟨j₀, hj₀⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hR_tend mc.k)
    have hpos_j := hpos j₀
    have hex : ∃ ω : (↥(Finset.univ : Finset (Fin mc.m)) → Fin (seq.n j₀)) ×
        (∀ z : ↥(Finset.univ : Finset (Fin mc.m)), Fin (mc.piece.r z.1) → Fin (seq.n j₀)) ×
        (↥(mc.piece.boundaryExt Finset.univ) → Fin (seq.n j₀)),
        DistinctInnerAndExt mc.piece Finset.univ ω.1 ω.2.1 ω.2.2 ∧
        HasDisjointRealisations (seq.H j₀).hostG mc.piece Finset.univ hU mc.flip ω.2.1 ω.2.2 (R j₀) := by
      by_contra hnone
      push Not at hnone
      have h0 : prob ((seq.H j₀).regLaw mc.piece Finset.univ hU (μ_in j₀))
          (fun ω => DistinctInnerAndExt mc.piece Finset.univ ω.1 ω.2.1 ω.2.2 ∧
            HasDisjointRealisations (seq.H j₀).hostG mc.piece Finset.univ hU mc.flip ω.2.1 ω.2.2 (R j₀)) = 0 := by
        unfold prob
        refine Finset.sum_eq_zero fun ω _ => ?_
        have hnf : ¬(DistinctInnerAndExt mc.piece Finset.univ ω.1 ω.2.1 ω.2.2 ∧
            HasDisjointRealisations (seq.H j₀).hostG mc.piece Finset.univ hU mc.flip ω.2.1 ω.2.2 (R j₀)) :=
          fun h => hnone ω h.1 h.2
        simp [hnf]
      linarith
    rcases hex with ⟨ω, hdist, hreal⟩
    exact seq.no_copy j₀ (hasPrescribedCopy_of_disjointRealisations_univ mc.k_pos
      (seq.H j₀).hostG mc.piece hU mc.flip hdist.2.1.1 hdist.2.1.2.1 (hj₀ j₀ le_rfl) hreal)
  -- Case 2: `U ≠ Finset.univ` and `¬P.HasTwoExtNbrs U`.
  have hbNbr_inj : Function.Injective (P.boundaryNbr hU) :=
    P.boundaryNbr_injective_of_not_hasTwoExtNbrs hU hnot_two
  let B := P.boundaryExt U
  let h : ℕ := Fintype.card B
  have hh_pos : 1 ≤ h := by
    have hex_out : ∃ w : Fin mc.m, w ∉ U := by
      by_contra hall; push Not at hall
      apply hU_univ; ext w; simp [hall w]
    obtain ⟨w, hw⟩ := hex_out
    obtain ⟨y, _⟩ := P.exists_compAt_of_notMem hU hw
    exact Fintype.card_pos_iff.mpr ⟨y⟩
  have hh_real_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
  let R_tot : ℕ := ∑ z : Fin mc.m, P.r z
  let δ : ℝ := ε₀ / 2
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  let B_fix : ℕ := R_tot + h + h * R_tot
  let denom_η : ℝ := (h : ℝ) * ((R_tot : ℝ) + (h : ℝ)) + (h : ℝ) ^ 2 * (R_tot : ℝ) + 1
  have hdenom_η_pos : 0 < denom_η := by dsimp only [denom_η]; positivity
  let η : ℝ := (δ / 4) * seq.c_lo_lb / denom_η
  have hη_pos : 0 < η := by dsimp only [η]; have := seq.c_lo_lb_pos; positivity
  have hη_bound : ((h : ℝ) * ((R_tot : ℝ) + (h : ℝ)) + (h : ℝ) ^ 2 * (R_tot : ℝ)) * (η / seq.c_lo_lb) ≤ δ / 4 := by
    have h1 : (h : ℝ) * ((R_tot : ℝ) + (h : ℝ)) + (h : ℝ) ^ 2 * (R_tot : ℝ) ≤ denom_η := by
      dsimp only [denom_η]; linarith
    have h2 : η / seq.c_lo_lb = (δ / 4) / denom_η := by
      dsimp only [η]; field_simp [ne_of_gt seq.c_lo_lb_pos, ne_of_gt hdenom_η_pos]
    rw [h2]
    calc
      ((h : ℝ) * ((R_tot : ℝ) + (h : ℝ)) + (h : ℝ) ^ 2 * (R_tot : ℝ)) * ((δ / 4) / denom_η)
          ≤ denom_η * ((δ / 4) / denom_η) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = δ / 4 := mul_div_cancel₀ _ (ne_of_gt hdenom_η_pos)
  let K : ℕ := max 1 (max (Nat.ceil (4 * ((h * B_fix + h ^ 2 * mc.m : ℕ) : ℝ) / δ))
    (Nat.floor ((((mc.k - 1) * mc.m * h : ℕ) : ℝ) / δ) + 1))
  have hK_pos : 1 ≤ K := le_max_left _ _
  have hK_real_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hK_clean : (((h * B_fix + h ^ 2 * mc.m : ℕ) : ℝ) / (K : ℝ)) ≤ δ / 4 := by
    have h1 : 4 * ((h * B_fix + h ^ 2 * mc.m : ℕ) : ℝ) / δ ≤ (K : ℝ) := by
      have hnat : Nat.ceil (4 * ((h * B_fix + h ^ 2 * mc.m : ℕ) : ℝ) / δ) ≤ K :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast hnat)
    rw [div_le_iff₀ hK_real_pos]
    have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt (show 0 < δ / 4 by positivity))
    have heq : (δ / 4) * (4 * ((h * B_fix + h ^ 2 * mc.m : ℕ) : ℝ) / δ) =
        ((h * B_fix + h ^ 2 * mc.m : ℕ) : ℝ) := by field_simp [ne_of_gt hδ_pos]
    linarith
  have hK_greedy : (((mc.k - 1) * mc.m * h : ℕ) : ℝ) < δ * (K : ℝ) := by
    have h1 : (((mc.k - 1) * mc.m * h : ℕ) : ℝ) / δ < (K : ℝ) := by
      have hnat : Nat.floor ((((mc.k - 1) * mc.m * h : ℕ) : ℝ) / δ) + 1 ≤ K :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      have hcast : (Nat.floor ((((mc.k - 1) * mc.m * h : ℕ) : ℝ) / δ) : ℝ) + 1 ≤ (K : ℝ) := by
        exact_mod_cast hnat
      exact lt_of_lt_of_le (Nat.lt_floor_add_one _) hcast
    have hmul := mul_lt_mul_of_pos_left h1 hδ_pos
    rwa [mul_div_cancel₀ _ (ne_of_gt hδ_pos)] at hmul
  let ε_unreg : ℝ := δ / (4 * (h : ℝ) * C_marg)
  have hεu_pos : 0 < ε_unreg := by dsimp only [ε_unreg]; positivity
  have hex_j0 : ∀ y : B, ∃ j₀ : ℕ, ∀ j ≥ j₀,
      ∀ Reg : Finset (RegGroup (seq.H j) P (P.compAt hU y) (P.compAt_isConnectedSub hU y) K mc.flip),
        ValidRegister (seq.H j) P (P.compAt hU y) (P.compAt_isConnectedSub hU y)
          ⟨y.1, P.mem_compAt_self hU y⟩ K mc.flip η Reg →
        (∀ g ∉ Reg, ¬ValidRegister (seq.H j) P (P.compAt hU y) (P.compAt_isConnectedSub hU y)
          ⟨y.1, P.mem_compAt_self hU y⟩ K mc.flip η (by classical exact insert g Reg)) →
        (edgeCount (unregGraph (seq.H j) P (P.compAt hU y) (P.compAt_isConnectedSub hU y)
          ⟨y.1, P.mem_compAt_self hU y⟩ K mc.flip Reg) : ℝ) ≤ ε_unreg * ((seq.H j).edgeCountH : ℝ) := by
    intro y
    have hClt : (P.compAt hU y).card < mc.m := by
      simpa [Fintype.card_fin] using P.compAt_card_lt hU y
    exact maximal_register_unreg_edges_le seq (P.compAt_isConnectedSub hU y) hClt
      ⟨y.1, P.mem_compAt_self hU y⟩ hK_pos hη_pos hεu_pos
  choose j0_y hj0_y using hex_j0
  obtain ⟨j_R, hj_R⟩ := Filter.eventually_atTop.mp
    (Filter.tendsto_atTop.mp hR_tend (Fintype.card (P.PiecePowerVertex mc.k) + 1))
  let j : ℕ := max j_R (Finset.univ.sup j0_y)
  have hj_R_le : Fintype.card (P.PiecePowerVertex mc.k) < R j := by
    have := hj_R j (le_max_left _ _); omega
  let H := seq.H j
  let n := seq.n j
  have hReg_ex : ∀ y : B, ∃ Reg : Finset (RegGroup H P (P.compAt hU y) (P.compAt_isConnectedSub hU y) K mc.flip),
      ValidRegister H P (P.compAt hU y) (P.compAt_isConnectedSub hU y)
        ⟨y.1, P.mem_compAt_self hU y⟩ K mc.flip η Reg ∧
      (edgeCount (unregGraph H P (P.compAt hU y) (P.compAt_isConnectedSub hU y)
        ⟨y.1, P.mem_compAt_self hU y⟩ K mc.flip Reg) : ℝ) ≤ ε_unreg * (H.edgeCountH : ℝ) := by
    intro y
    obtain ⟨Reg, hval, hmax⟩ := exists_maximal_validRegister H P (P.compAt hU y)
      (P.compAt_isConnectedSub hU y) ⟨y.1, P.mem_compAt_self hU y⟩ K mc.flip (le_of_lt hη_pos)
    refine ⟨Reg, hval, hj0_y y j (le_trans (Finset.le_sup (f := j0_y) (Finset.mem_univ y)) (le_max_right _ _))
      Reg hval hmax⟩
  choose Reg hReg_val hReg_unreg using hReg_ex
  have hBound_unreg := regLaw_unreg_bound H P hU mc.flip Reg (μ_in j) (hμ_prob j) hC_marg (hμ_marg j)
    hh_pos rfl hReg_unreg
  have hBound_groups := regLaw_cleanGroups_bound H P hU mc.flip hη_pos seq.c_lo_lb_pos (seq.c_lo_ge j)
    Reg hReg_val (μ_in j) (hμ_prob j) (hμ_marg j) hη_bound
  have hBound_members := regLaw_cleanMembers_bound H P hU mc.flip hK_pos hh_pos hδ_pos
    Reg hReg_val (μ_in j) (hμ_prob j) (hμ_marg j) (by
      simpa only [Fintype.card_fin] using hK_clean)
  have hpos_2δ : 2 * δ ≤ prob (H.regLaw P U hU (μ_in j))
      (fun ω => DistinctInnerAndExt P U ω.1 ω.2.1 ω.2.2 ∧
        HasDisjointRealisations H.hostG P U hU mc.flip ω.2.1 ω.2.2 (R j)) := by
    have h2δ : 2 * δ = ε₀ := by dsimp only [δ]; ring
    rw [h2δ]; exact hpos j
  obtain ⟨p, G, hCleanG, hGood_ge⟩ := regLaw_exists_clean_rich_pG H P hU mc.flip hδ_pos
    Reg hReg_val (μ_in j) (hμ_prob j) (hμ_marg j) hpos_2δ hBound_unreg hBound_groups hBound_members
  let Good : Finset (B → Fin K) := Finset.univ.filter (fun τ =>
    RegCleanMembers H P hU mc.flip Reg p G τ ∧
    DistinctInnerAndExt P U p.1 p.2 (regTOf G τ) ∧
    HasDisjointRealisations H.hostG P U hU mc.flip p.2 (regTOf G τ) (R j))
  have hGood_big : (mc.k - 1) * mc.m * h * K ^ (h - 1) < Good.card := by
    have hKpow : (K : ℝ) ^ (h - 1) * (K : ℝ) = (K : ℝ) ^ h := by
      rw [← pow_succ, Nat.sub_add_cancel hh_pos]
    have hreal : (((mc.k - 1) * mc.m * h * K ^ (h - 1) : ℕ) : ℝ) < (Good.card : ℝ) := by
      calc
        (((mc.k - 1) * mc.m * h * K ^ (h - 1) : ℕ) : ℝ)
            = (((mc.k - 1) * mc.m * h : ℕ) : ℝ) * (K : ℝ) ^ (h - 1) := by push_cast; ring
        _ < (δ * (K : ℝ)) * (K : ℝ) ^ (h - 1) := mul_lt_mul_of_pos_right hK_greedy (by positivity)
        _ = δ * ((K : ℝ) ^ (h - 1) * (K : ℝ)) := by ring
        _ = δ * (K : ℝ) ^ h := by rw [hKpow]
        _ ≤ (Good.card : ℝ) := hGood_ge
    exact_mod_cast hreal
  obtain ⟨T, hT_good, hT_disj⟩ := greedy_disjoint_tuples (B := B) (n := n) (K := K) (m_sz := mc.m)
    mc.k (fun y m => (G y).1.memberInterior m)
    (fun y m₁ m₂ hm => (G y).1.disjoint_memberInterior hm)
    (fun τ => by
      calc
        (Finset.univ.biUnion (fun y : B => (G y).1.memberInterior (τ y))).card
            ≤ ∑ y : B, ((G y).1.memberInterior (τ y)).card := Finset.card_biUnion_le
        _ = ∑ y : B, (P.compAt hU y).card := Finset.sum_congr rfl fun y _ => (G y).1.card_memberInterior (τ y)
        _ = (Finset.univ.biUnion (fun y : B => P.compAt hU y)).card :=
              (Finset.card_biUnion (fun y₁ _ y₂ _ hne => P.disjoint_compAt hU hne)).symm
        _ ≤ mc.m := by
              have hcard := Finset.card_le_univ (Finset.univ.biUnion (fun y : B => P.compAt hU y))
              simpa only [Fintype.card_fin] using hcard)
    Good hGood_big
  have hT0 := (Finset.mem_filter.mp (hT_good ⟨0, mc.k_pos⟩)).2.2.1
  have hcopy : HasPrescribedCopy H.hostG (P.piecePower mc.k) mc.flip :=
    assemble_piecePower_copy mc.k_pos H P hU mc.flip hbNbr_inj p.1 p.2
      hT0.1 hT0.2.1.1 hT0.2.1.2.1 hT0.2.2.1
      (fun y => (G y).1)
      (fun y => (Finset.mem_filter.mp (G y).2).2)
      hCleanG.1 hCleanG.2.1 hCleanG.2.2
      T
      (fun a => (Finset.mem_filter.mp (hT_good a)).2.1.1)
      (fun a => (Finset.mem_filter.mp (hT_good a)).2.1.2.1)
      (fun a => (Finset.mem_filter.mp (hT_good a)).2.1.2.2.1)
      (fun a => (Finset.mem_filter.mp (hT_good a)).2.1.2.2.2)
      hT_disj hj_R_le
      (fun a => (Finset.mem_filter.mp (hT_good a)).2.2.2)
  exact seq.no_copy j hcopy

/-- Wrapper for `lemma_registration` on an arbitrary `ProbSeq S` whose marginal on
`(X_U, F_U, T_U)` equals `regLaw` (`powers.tex`, lines 366–369). -/
theorem lemma_registration_of_probSeq {lam : ℝ} {mc : MinimalCounterexample lam}
    (seq : CounterexampleSeq mc)
    {U : Finset (Fin mc.m)} (hU : mc.piece.IsConnectedSub U)
    (S : ProbSeq)
    (X_U : ∀ j, S.Ω j → (U → Fin (seq.n j)))
    (F_U : ∀ j, S.Ω j → (∀ z : U, Fin (mc.piece.r z.1) → Fin (seq.n j)))
    (T_U : ∀ j, S.Ω j → (mc.piece.boundaryExt U → Fin (seq.n j)))
    (μ_in : ∀ j, ((U → Fin (seq.n j)) × (∀ z : U, Fin (mc.piece.r z.1) → Fin (seq.n j))) → ℝ)
    (hμ_prob : ∀ j, IsProb (μ_in j))
    {C_marg : ℝ} (hC_marg : 0 < C_marg)
    (hμ_marg : ∀ j (u : U) (a : Fin (seq.n j)),
      marginal (μ_in j) (fun p => p.1 u) a ≤
        C_marg * (seq.H j).nuClass (xor (mc.piece.isA u.1) mc.flip) a)
    (hmarg : ∀ j, marginal (S.law j) (fun a => (X_U j a, F_U j a, T_U j a)) =
      (seq.H j).regLaw mc.piece U hU (μ_in j))
    {R : ℕ → ℕ} (hR_tend : Tendsto R atTop atTop)
    {E : ∀ j, S.Ω j → Prop} (hE_pos : PositiveEvent S E)
    (hE_imp : ∀ j a, E j a →
      DistinctInnerAndExt mc.piece U (X_U j a) (F_U j a) (T_U j a) ∧
      HasDisjointRealisations (seq.H j).hostG mc.piece U hU mc.flip (F_U j a) (T_U j a) (R j)) :
    mc.piece.HasTwoExtNbrs U := by
  rcases hE_pos with ⟨ε₀, hε₀, hE_ge⟩
  refine lemma_registration seq hU μ_in hμ_prob hC_marg hμ_marg hR_tend hε₀ (fun j => ?_)
  have h1 : ε₀ ≤ prob (S.law j) (fun a =>
      DistinctInnerAndExt mc.piece U (X_U j a) (F_U j a) (T_U j a) ∧
      HasDisjointRealisations (seq.H j).hostG mc.piece U hU mc.flip (F_U j a) (T_U j a) (R j)) :=
    le_trans (hE_ge j) (prob_mono (S.isProb j).1 (hE_imp j))
  rw [prob_comp_eq_prob_marginal (S.law j) (fun a => (X_U j a, F_U j a, T_U j a))
    (fun ω => DistinctInnerAndExt mc.piece U ω.1 ω.2.1 ω.2.2 ∧
      HasDisjointRealisations (seq.H j).hostG mc.piece U hU mc.flip ω.2.1 ω.2.2 (R j)),
    hmarg j] at h1
  exact h1

end RegistrationLemma

/-! ## §2.4 Prediction and Packing (`sec:predict`, `powers.tex` lines 383–409) -/

section PredictionAndPacking

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Convenience helper: if walk images `xU`, labels `f`, and boundary values `t` are pairwise
distinct, `xU` has prescribed classes and respects `P`-edges, `f` respects `G`-adjacency, and
`t` respects `G`-cut edges, then `xU` is an `IsRealisation`. -/
lemma isRealisation_of_distinct_adj {n : ℕ} (G : BipartiteHost n) (P : ConnectedPiece I)
    (U : Finset I) (hU : P.IsConnectedSub U) (flip : Bool)
    {xU : U → Fin n} {f : ∀ z : U, Fin (P.r z.1) → Fin n} {t : P.boundaryExt U → Fin n}
    (hdist : DistinctInnerAndExt P U xU f t)
    (hside : ∀ z : U, G.side (xU z) = xor (P.isA z.1) flip)
    (hU_adj : ∀ z₁ z₂ : U, P.tree.Adj z₁.1 z₂.1 → G.graph.Adj (xU z₁) (xU z₂))
    (hf_adj : ∀ (z : U) (i : Fin (P.r z.1)), G.graph.Adj (xU z) (f z i))
    (ht_adj : ∀ y : P.boundaryExt U, G.graph.Adj (xU (P.boundaryNbr hU y)) (t y)) :
    IsRealisation G P U hU flip f t xU :=
  ⟨hdist.1, hside, hU_adj, hf_adj, ht_adj, hdist.2.2.1, hdist.2.2.2⟩

/-- Single-record greedy packing (`powers.tex`, lines 399–404): if record `w = (f, t)` has
conditional `E`-mass `≥ c₀ > 0` and every coordinate `z ∈ U` has conditional atom `≤ δ`,
then `U` admits `R` pairwise interior-disjoint realisations whenever `R * |U|^2 * δ ≤ c₀`. -/
private lemma greedy_realisations_of_small_atoms {Ω : Type*} [Fintype Ω] {n : ℕ}
    {law : Ω → ℝ} (hprob : IsProb law)
    (G : BipartiteHost n) (P : ConnectedPiece I) {U : Finset I} (hU : P.IsConnectedSub U)
    (flip : Bool) (E : Ω → Prop)
    (X_U : Ω → (U → Fin n))
    (F_U : Ω → (∀ z : U, Fin (P.r z.1) → Fin n))
    (T_U : Ω → (P.boundaryExt U → Fin n))
    {f : ∀ z : U, Fin (P.r z.1) → Fin n} {t : P.boundaryExt U → Fin n}
    {c₀ δ : ℝ} (hc₀_pos : 0 < c₀) (hδ_pos : 0 < δ) {R : ℕ}
    (hR_le : (R : ℝ) * ((U.card : ℝ) ^ 2) * δ ≤ c₀)
    (hcond : c₀ ≤ condProb law E (fun a => (F_U a, T_U a)) (f, t))
    (hatom : ∀ z : U, maxCondAtom law E (fun a => X_U a z) (fun a => (F_U a, T_U a)) (f, t) ≤ δ)
    (hreal : ∀ a, E a → (F_U a, T_U a) = (f, t) → IsRealisation G P U hU flip f t (X_U a)) :
    HasDisjointRealisations G P U hU flip f t R := by
  classical
  let W : Ω → (∀ z : U, Fin (P.r z.1) → Fin n) × (P.boundaryExt U → Fin n) := fun a => (F_U a, T_U a)
  have hmarg_pos : 0 < marginal law W (f, t) := by
    by_contra h0
    have h0' : marginal law W (f, t) = 0 := le_antisymm (not_lt.mp h0) (marginal_nonneg hprob.1 W (f, t))
    have hc0 : condProb law E W (f, t) = 0 := by unfold condProb; rw [h0', div_zero]
    linarith
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU.1.card_pos
  suffices hstep : ∀ r : ℕ, r ≤ R →
      ∃ Φ : Fin r → (U → Fin n),
        (∀ i : Fin r, IsRealisation G P U hU flip f t (Φ i)) ∧
        ∀ i₁ i₂ : Fin r, i₁ ≠ i₂ → ∀ z₁ z₂ : U, Φ i₁ z₁ ≠ Φ i₂ z₂ by
    exact hstep R le_rfl
  intro r
  induction r with
  | zero =>
    intro _
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ r ih =>
    intro hrR
    obtain ⟨Φ, hΦ_real, hΦ_disj⟩ := ih (Nat.le_of_succ_le hrR)
    let Forb : Finset (Fin n) := Finset.univ.biUnion (fun i : Fin r => Finset.univ.image (Φ i))
    have hForb_card : Forb.card ≤ r * U.card := by
      calc
        Forb.card ≤ ∑ i : Fin r, (Finset.univ.image (Φ i)).card := Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin r, U.card := Finset.sum_le_sum fun _ _ => le_trans Finset.card_image_le (by simp)
        _ = r * U.card := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hex_next : ∃ a : Ω, E a ∧ W a = (f, t) ∧ ∀ z : U, X_U a z ∉ Forb := by
      by_contra hnone
      push Not at hnone
      have hcov : prob law (fun a => E a ∧ W a = (f, t)) ≤
          ∑ z : U, ∑ v ∈ Forb, prob law (fun a => (E a ∧ X_U a z = v) ∧ W a = (f, t)) := by
        have h1 : prob law (fun a => E a ∧ W a = (f, t)) ≤
            prob law (fun a => ∃ p ∈ ((Finset.univ : Finset U) ×ˢ Forb),
              (E a ∧ X_U a p.1 = p.2) ∧ W a = (f, t)) := by
          refine prob_mono hprob.1 fun a ⟨hE, hW⟩ => ?_
          rcases hnone a hE hW with ⟨z, hzF⟩
          exact ⟨(z, X_U a z), Finset.mem_product.mpr ⟨Finset.mem_univ _, hzF⟩, ⟨hE, rfl⟩, hW⟩
        calc
          prob law (fun a => E a ∧ W a = (f, t))
              ≤ ∑ p ∈ ((Finset.univ : Finset U) ×ˢ Forb),
                  prob law (fun a => (E a ∧ X_U a p.1 = p.2) ∧ W a = (f, t)) :=
                le_trans h1 (prob_exists_finset_le hprob.1 _ _)
          _ = ∑ z : U, ∑ v ∈ Forb, prob law (fun a => (E a ∧ X_U a z = v) ∧ W a = (f, t)) :=
                Finset.sum_product _ _ _
      have hLHS : marginal law W (f, t) * c₀ ≤ prob law (fun a => E a ∧ W a = (f, t)) := by
        rw [← marginal_mul_condProb hprob.1 E W (f, t)]
        exact mul_le_mul_of_nonneg_left hcond (le_of_lt hmarg_pos)
      have hRHS : (∑ z : U, ∑ v ∈ Forb, prob law (fun a => (E a ∧ X_U a z = v) ∧ W a = (f, t))) ≤
          marginal law W (f, t) * ((r : ℝ) * ((U.card : ℝ) ^ 2) * δ) := by
        calc
          ∑ z : U, ∑ v ∈ Forb, prob law (fun a => (E a ∧ X_U a z = v) ∧ W a = (f, t))
              = ∑ z : U, ∑ v ∈ Forb, marginal law W (f, t) * condAtom law E (fun a => X_U a z) W (f, t) v := by
                refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun v _ => ?_
                exact (marginal_mul_condProb hprob.1 (fun a => E a ∧ X_U a z = v) W (f, t)).symm
          _ ≤ ∑ _z : U, ∑ _v ∈ Forb, marginal law W (f, t) * δ :=
                Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun v _ =>
                  mul_le_mul_of_nonneg_left
                    (le_trans (condAtom_le_maxCondAtom law E (fun a => X_U a z) W (f, t) v) (hatom z))
                    (le_of_lt hmarg_pos)
          _ = marginal law W (f, t) * ((U.card : ℝ) * (Forb.card : ℝ) * δ) := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
                ring
          _ ≤ marginal law W (f, t) * ((r : ℝ) * ((U.card : ℝ) ^ 2) * δ) := by
                have hFcast : (Forb.card : ℝ) ≤ (r : ℝ) * (U.card : ℝ) := by exact_mod_cast hForb_card
                have hmul1 : (U.card : ℝ) * (Forb.card : ℝ) * δ ≤ (r : ℝ) * ((U.card : ℝ) ^ 2) * δ := by
                  have : (U.card : ℝ) * (Forb.card : ℝ) ≤ (U.card : ℝ) * ((r : ℝ) * (U.card : ℝ)) :=
                    mul_le_mul_of_nonneg_left hFcast (le_of_lt hU_pos)
                  have h2 := mul_le_mul_of_nonneg_right this (le_of_lt hδ_pos)
                  linarith [show (U.card : ℝ) * ((r : ℝ) * (U.card : ℝ)) * δ = (r : ℝ) * ((U.card : ℝ) ^ 2) * δ by ring]
                exact mul_le_mul_of_nonneg_left hmul1 (le_of_lt hmarg_pos)
      have hr_lt : (r : ℝ) < (R : ℝ) := by exact_mod_cast (show r < R by omega)
      have hstrict : (r : ℝ) * ((U.card : ℝ) ^ 2) * δ < c₀ := by
        have h1 : (r : ℝ) * (((U.card : ℝ) ^ 2) * δ) < (R : ℝ) * (((U.card : ℝ) ^ 2) * δ) :=
          mul_lt_mul_of_pos_right hr_lt (by positivity)
        linarith
      have hstrict2 : marginal law W (f, t) * ((r : ℝ) * ((U.card : ℝ) ^ 2) * δ) <
          marginal law W (f, t) * c₀ :=
        mul_lt_mul_of_pos_left hstrict hmarg_pos
      linarith
    obtain ⟨a₀, ha₀E, ha₀W, ha₀_clean⟩ := hex_next
    refine ⟨Fin.snoc Φ (X_U a₀), ?_, ?_⟩
    · intro i
      refine Fin.lastCases (by simpa using hreal a₀ ha₀E ha₀W) (fun b => by simpa using hΦ_real b) i
    · intro i₁ i₂ hne z₁ z₂
      revert hne
      refine Fin.lastCases ?_ (fun b₁ => ?_) i₁
      · refine Fin.lastCases (fun h => False.elim (h rfl)) (fun b₂ _ => ?_) i₂
        intro heq
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at heq
        exact ha₀_clean z₁ (Finset.mem_biUnion.mpr ⟨b₂, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨z₂, Finset.mem_univ _, heq.symm⟩⟩)
      · refine Fin.lastCases (fun _ => ?_) (fun b₂ hne' => ?_) i₂
        · intro heq
          simp only [Fin.snoc_last, Fin.snoc_castSucc] at heq
          exact ha₀_clean z₂ (Finset.mem_biUnion.mpr ⟨b₁, Finset.mem_univ _,
            Finset.mem_image.mpr ⟨z₁, Finset.mem_univ _, heq⟩⟩)
        · have hne'' : b₁ ≠ b₂ := fun h => hne' (congrArg Fin.castSucc h)
          simpa using hΦ_disj b₁ b₂ hne'' z₁ z₂

/-- **Section 2.4 Prediction & Packing (`sec:predict`, `powers.tex` lines 396–406):**
If on a positive event `E` (whose `(X_U, F_U, T_U)` marginal is `regLaw`) the interior images,
labels, and exterior values are distinct and form a valid realisation of `U`, and EVERY position
`z ∈ U` is `IsDiffuse` given `(F_U, T_U)` on `E`, then some position of `U` has at least two
neighbours in `I \ U` (and in particular `U ≠ Finset.univ`). -/
theorem registration_of_diffuse_component {lam : ℝ} {mc : MinimalCounterexample lam}
    (seq : CounterexampleSeq mc)
    {U : Finset (Fin mc.m)} (hU : mc.piece.IsConnectedSub U)
    (S : ProbSeq)
    (X_U : ∀ j, S.Ω j → (U → Fin (seq.n j)))
    (F_U : ∀ j, S.Ω j → (∀ z : U, Fin (mc.piece.r z.1) → Fin (seq.n j)))
    (T_U : ∀ j, S.Ω j → (mc.piece.boundaryExt U → Fin (seq.n j)))
    (μ_in : ∀ j, ((U → Fin (seq.n j)) × (∀ z : U, Fin (mc.piece.r z.1) → Fin (seq.n j))) → ℝ)
    (hμ_prob : ∀ j, IsProb (μ_in j))
    {C_marg : ℝ} (hC_marg : 0 < C_marg)
    (hμ_marg : ∀ j (u : U) (a : Fin (seq.n j)),
      marginal (μ_in j) (fun p => p.1 u) a ≤
        C_marg * (seq.H j).nuClass (xor (mc.piece.isA u.1) mc.flip) a)
    (hmarg : ∀ j, marginal (S.law j) (fun a => (X_U j a, F_U j a, T_U j a)) =
      (seq.H j).regLaw mc.piece U hU (μ_in j))
    {E : ∀ j, S.Ω j → Prop} (hE_pos : PositiveEvent S E)
    (hE_dist : ∀ j a, E j a → DistinctInnerAndExt mc.piece U (X_U j a) (F_U j a) (T_U j a))
    (hE_real : ∀ j a, E j a → IsRealisation (seq.H j).hostG mc.piece U hU mc.flip (F_U j a) (T_U j a) (X_U j a))
    (hE_diff : ∀ z : U, IsDiffuse S E (fun j a => X_U j a z) (fun j a => (F_U j a, T_U j a))) :
    mc.piece.HasTwoExtNbrs U := by
  classical
  rcases hE_pos with ⟨ε, hε_pos, hE_ge⟩
  -- Step 1: Uniform vanishing atom threshold `δ_z j → 0` for each `z : U`.
  have hUnif : ∀ z : U, ∃ δ : ℕ → ℝ, (∀ j, 0 < δ j) ∧ Tendsto δ atTop (nhds 0) ∧
      Tendsto (fun j => prob (S.law j)
        (fun a => δ j ≤ maxCondAtom (S.law j) (E j) (fun b => X_U j b z)
          (fun b => (F_U j b, T_U j b)) (F_U j a, T_U j a))) atTop (nhds 0) :=
    fun z => (hE_diff z).uniform_atom_bound
  choose δ_z hδz_pos hδz_zero hδz_prob using hUnif
  have hU_univ_ne : (Finset.univ : Finset U).Nonempty := ⟨⟨hU.1.choose, hU.1.choose_spec⟩, Finset.mem_univ _⟩
  let δ : ℕ → ℝ := fun j => (Finset.univ : Finset U).sup' hU_univ_ne (fun z => δ_z z j)
  have hδ_pos : ∀ j, 0 < δ j := fun j => by
    obtain ⟨z₀, hz₀⟩ := hU_univ_ne
    exact lt_of_lt_of_le (hδz_pos z₀ j) (Finset.le_sup' (fun z => δ_z z j) hz₀)
  have hδ_zero : Tendsto δ atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    have hex : ∀ z : U, ∃ j₀ : ℕ, ∀ j ≥ j₀, δ_z z j < η := by
      intro z
      obtain ⟨j₀, hj₀⟩ := Metric.tendsto_atTop.mp (hδz_zero z) η hη
      refine ⟨j₀, fun j hj => ?_⟩
      have hd := hj₀ j hj
      rw [Real.dist_eq, sub_zero, abs_of_pos (hδz_pos z j)] at hd
      exact hd
    choose jz hjz using hex
    refine ⟨Finset.univ.sup jz, fun j hj => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (hδ_pos j)]
    dsimp only [δ]
    rw [Finset.sup'_lt_iff]
    intro z _
    exact hjz z j (le_trans (Finset.le_sup (f := jz) (Finset.mem_univ z)) hj)
  -- Step 2: Find `j₀` after which total mass of `∃ z : U, δ j ≤ maxCondAtom z` is at most `ε / 4`.
  have hBadAtom_zero : Tendsto (fun j => prob (S.law j)
      (fun a => ∃ z : U, δ j ≤ maxCondAtom (S.law j) (E j) (fun b => X_U j b z)
        (fun b => (F_U j b, T_U j b)) (F_U j a, T_U j a))) atTop (nhds 0) := by
    have hupper : Tendsto (fun j => ∑ z : U, prob (S.law j)
        (fun a => δ_z z j ≤ maxCondAtom (S.law j) (E j) (fun b => X_U j b z)
          (fun b => (F_U j b, T_U j b)) (F_U j a, T_U j a))) atTop (nhds 0) := by
      simpa using tendsto_finsetSum (Finset.univ : Finset U) fun z _ => hδz_prob z
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun j => prob_nonneg (S.isProb j).1 _) (fun j => ?_)
    refine le_trans (le_trans (prob_mono (S.isProb j).1 fun a ⟨z, hz⟩ => ?_)
      (prob_exists_finset_le (S.isProb j).1 Finset.univ _)) (Finset.sum_le_sum fun z _ => le_rfl)
    exact ⟨z, Finset.mem_univ _, le_trans (Finset.le_sup' (fun w => δ_z w j) (Finset.mem_univ z)) hz⟩
  obtain ⟨j₀, hj₀⟩ := Metric.tendsto_atTop.mp hBadAtom_zero (ε / 4) (by positivity)
  -- Step 3: Shift the sequence by `j₀` (`φ j := j + j₀`), define `R j := ⌊(ε/4) / (|U|^2 * δ (j + j₀))⌋`,
  -- and apply `lemma_registration_of_probSeq`!
  let φ : ℕ → ℕ := fun j => j + j₀
  have hφ_mono : StrictMono φ := fun a b h => Nat.add_lt_add_right h j₀
  let R : ℕ → ℕ := fun j => Nat.floor ((ε / 4) / (((U.card : ℝ) ^ 2) * δ (φ j)))
  have hR_tend : Tendsto R atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro M
    have hU_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU.1.card_pos
    let thresh : ℝ := (ε / 4) / (((U.card : ℝ) ^ 2) * ((M : ℝ) + 1))
    have hthresh_pos : 0 < thresh := by dsimp only [thresh]; positivity
    obtain ⟨j₁, hj₁⟩ := Metric.tendsto_atTop.mp (hδ_zero.comp hφ_mono.tendsto_atTop) thresh hthresh_pos
    refine Filter.eventually_atTop.mpr ⟨j₁, fun j hj => ?_⟩
    have hd := hj₁ j hj
    simp only [Function.comp_def, Real.dist_eq, sub_zero, abs_of_pos (hδ_pos (φ j))] at hd
    have hdiv : ((M : ℝ) + 1) ≤ (ε / 4) / (((U.card : ℝ) ^ 2) * δ (φ j)) := by
      rw [le_div_iff₀ (by have := hδ_pos (φ j); positivity)]
      have hmul := mul_le_mul_of_nonneg_left (le_of_lt hd)
        (show 0 ≤ ((M : ℝ) + 1) * ((U.card : ℝ) ^ 2) by positivity)
      have heq : ((M : ℝ) + 1) * ((U.card : ℝ) ^ 2) * thresh = ε / 4 := by
        dsimp only [thresh]; field_simp [ne_of_gt hU_pos, ne_of_gt (show (0 : ℝ) < (M : ℝ) + 1 by positivity)]
      linarith
    exact Nat.le_floor (by linarith)
  let E_good : ∀ j, S.Ω (φ j) → Prop := fun j a =>
    E (φ j) a ∧
    ε / 4 ≤ condProb (S.law (φ j)) (E (φ j)) (fun b => (F_U (φ j) b, T_U (φ j) b)) (F_U (φ j) a, T_U (φ j) a) ∧
    ∀ z : U, maxCondAtom (S.law (φ j)) (E (φ j)) (fun b => X_U (φ j) b z)
      (fun b => (F_U (φ j) b, T_U (φ j) b)) (F_U (φ j) a, T_U (φ j) a) ≤ δ (φ j)
  have hEgood_pos : PositiveEvent (S.subseq φ) E_good := by
    refine ⟨ε / 2, by positivity, fun j => ?_⟩
    have hlow := prune_low_cond_mass_loss (S.isProb (φ j)).1 (E (φ j))
      (fun b => (F_U (φ j) b, T_U (φ j) b)) (show 0 ≤ ε / 4 by positivity)
    rw [(S.isProb (φ j)).2, mul_one] at hlow
    have hatom_bad : prob (S.law (φ j))
        (fun a => ∃ z : U, δ (φ j) ≤ maxCondAtom (S.law (φ j)) (E (φ j)) (fun b => X_U (φ j) b z)
          (fun b => (F_U (φ j) b, T_U (φ j) b)) (F_U (φ j) a, T_U (φ j) a)) ≤ ε / 4 := by
      have hd := hj₀ (φ j) (Nat.le_add_left j₀ j)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (prob_nonneg (S.isProb (φ j)).1 _)] at hd
      exact le_of_lt hd
    have hcov : prob (S.law (φ j)) (E (φ j)) ≤
        prob (S.law (φ j)) (E_good j) +
        prob (S.law (φ j)) (fun a => E (φ j) a ∧
          condProb (S.law (φ j)) (E (φ j)) (fun b => (F_U (φ j) b, T_U (φ j) b)) (F_U (φ j) a, T_U (φ j) a) < ε / 4) +
        prob (S.law (φ j)) (fun a => ∃ z : U, δ (φ j) ≤ maxCondAtom (S.law (φ j)) (E (φ j))
          (fun b => X_U (φ j) b z) (fun b => (F_U (φ j) b, T_U (φ j) b)) (F_U (φ j) a, T_U (φ j) a)) := by
      have h1 := prob_mono (S.isProb (φ j)).1 (E := E (φ j))
        (F := fun a => (E_good j a ∨ (E (φ j) a ∧
          condProb (S.law (φ j)) (E (φ j)) (fun b => (F_U (φ j) b, T_U (φ j) b)) (F_U (φ j) a, T_U (φ j) a) < ε / 4)) ∨
          (∃ z : U, δ (φ j) ≤ maxCondAtom (S.law (φ j)) (E (φ j)) (fun b => X_U (φ j) b z)
            (fun b => (F_U (φ j) b, T_U (φ j) b)) (F_U (φ j) a, T_U (φ j) a)))
        (fun a hE => by
          by_cases h1 : condProb (S.law (φ j)) (E (φ j)) (fun b => (F_U (φ j) b, T_U (φ j) b))
              (F_U (φ j) a, T_U (φ j) a) < ε / 4
          · exact Or.inl (Or.inr ⟨hE, h1⟩)
          · by_cases h2 : ∀ z : U, maxCondAtom (S.law (φ j)) (E (φ j)) (fun b => X_U (φ j) b z)
                (fun b => (F_U (φ j) b, T_U (φ j) b)) (F_U (φ j) a, T_U (φ j) a) ≤ δ (φ j)
            · exact Or.inl (Or.inl ⟨hE, not_lt.mp h1, h2⟩)
            · push Not at h2
              rcases h2 with ⟨z, hz⟩
              exact Or.inr ⟨z, le_of_lt hz⟩)
      have h2 := prob_or_le (S.isProb (φ j)).1
        (fun a => E_good j a ∨ (E (φ j) a ∧
          condProb (S.law (φ j)) (E (φ j)) (fun b => (F_U (φ j) b, T_U (φ j) b)) (F_U (φ j) a, T_U (φ j) a) < ε / 4))
        (fun a => ∃ z : U, δ (φ j) ≤ maxCondAtom (S.law (φ j)) (E (φ j)) (fun b => X_U (φ j) b z)
          (fun b => (F_U (φ j) b, T_U (φ j) b)) (F_U (φ j) a, T_U (φ j) a))
      have h3 := prob_or_le (S.isProb (φ j)).1 (E_good j)
        (fun a => E (φ j) a ∧
          condProb (S.law (φ j)) (E (φ j)) (fun b => (F_U (φ j) b, T_U (φ j) b)) (F_U (φ j) a, T_U (φ j) a) < ε / 4)
      linarith
    have hEj := hE_ge (φ j)
    change ε / 2 ≤ prob (S.law (φ j)) (E_good j)
    linarith
  refine lemma_registration_of_probSeq (seq.subseq hφ_mono) hU (S.subseq φ)
    (fun j => X_U (φ j)) (fun j => F_U (φ j)) (fun j => T_U (φ j))
    (fun j => μ_in (φ j)) (fun j => hμ_prob (φ j)) hC_marg (fun j => hμ_marg (φ j))
    (fun j => hmarg (φ j)) hR_tend hEgood_pos (fun j a ha => ?_)
  refine ⟨hE_dist (φ j) a ha.1, ?_⟩
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU.1.card_pos
  have hR_le : (R j : ℝ) * ((U.card : ℝ) ^ 2) * δ (φ j) ≤ ε / 4 := by
    have hfl : (R j : ℝ) ≤ (ε / 4) / (((U.card : ℝ) ^ 2) * δ (φ j)) :=
      Nat.floor_le (by have := hδ_pos (φ j); positivity)
    have hmul := mul_le_mul_of_nonneg_right hfl (show 0 ≤ ((U.card : ℝ) ^ 2) * δ (φ j) by
      have := hδ_pos (φ j); positivity)
    rw [div_mul_cancel₀ _ (ne_of_gt (by have := hδ_pos (φ j); positivity))] at hmul
    linarith
  exact greedy_realisations_of_small_atoms (S.isProb (φ j)) (seq.H (φ j)).hostG mc.piece hU mc.flip
    (E (φ j)) (X_U (φ j)) (F_U (φ j)) (T_U (φ j)) (by positivity) (hδ_pos (φ j)) hR_le
    ha.2.1 ha.2.2 (fun b hb hW => by
      have hF : F_U (φ j) b = F_U (φ j) a := congrArg Prod.fst hW
      have hT : T_U (φ j) b = T_U (φ j) a := congrArg Prod.snd hW
      rw [← hF, ← hT]
      exact hE_real (φ j) b hb)

/-- Immediate corollary of `registration_of_diffuse_component`: `U ≠ Finset.univ`. -/
theorem ne_univ_of_diffuse_component {lam : ℝ} {mc : MinimalCounterexample lam}
    (seq : CounterexampleSeq mc)
    {U : Finset (Fin mc.m)} (hU : mc.piece.IsConnectedSub U)
    (S : ProbSeq)
    (X_U : ∀ j, S.Ω j → (U → Fin (seq.n j)))
    (F_U : ∀ j, S.Ω j → (∀ z : U, Fin (mc.piece.r z.1) → Fin (seq.n j)))
    (T_U : ∀ j, S.Ω j → (mc.piece.boundaryExt U → Fin (seq.n j)))
    (μ_in : ∀ j, ((U → Fin (seq.n j)) × (∀ z : U, Fin (mc.piece.r z.1) → Fin (seq.n j))) → ℝ)
    (hμ_prob : ∀ j, IsProb (μ_in j))
    {C_marg : ℝ} (hC_marg : 0 < C_marg)
    (hμ_marg : ∀ j (u : U) (a : Fin (seq.n j)),
      marginal (μ_in j) (fun p => p.1 u) a ≤
        C_marg * (seq.H j).nuClass (xor (mc.piece.isA u.1) mc.flip) a)
    (hmarg : ∀ j, marginal (S.law j) (fun a => (X_U j a, F_U j a, T_U j a)) =
      (seq.H j).regLaw mc.piece U hU (μ_in j))
    {E : ∀ j, S.Ω j → Prop} (hE_pos : PositiveEvent S E)
    (hE_dist : ∀ j a, E j a → DistinctInnerAndExt mc.piece U (X_U j a) (F_U j a) (T_U j a))
    (hE_real : ∀ j a, E j a → IsRealisation (seq.H j).hostG mc.piece U hU mc.flip (F_U j a) (T_U j a) (X_U j a))
    (hE_diff : ∀ z : U, IsDiffuse S E (fun j a => X_U j a z) (fun j a => (F_U j a, T_U j a))) :
    U ≠ Finset.univ :=
  mc.piece.ne_univ_of_hasTwoExtNbrs
    (registration_of_diffuse_component seq hU S X_U F_U T_U μ_in hμ_prob hC_marg hμ_marg hmarg
      hE_pos hE_dist hE_real hE_diff)

end PredictionAndPacking

/-! ## §2.5 Pendant Test (`eq:pendant`, `powers.tex` lines 411–438) -/

section PendantTest

/-- Common neighbours `N_G(f ∪ {y})` of an `r`-list `f` and an additional vertex `y` in `G`. -/
noncomputable def pendantCommonNbrs {n r : ℕ} (G : SimpleGraph (Fin n))
    (f : Fin r → Fin n) (y : Fin n) : Finset (Fin n) := by
  classical exact Finset.univ.filter (fun x => (∀ i : Fin r, G.Adj x (f i)) ∧ G.Adj x y)

lemma mem_pendantCommonNbrs_iff {n r : ℕ} (G : SimpleGraph (Fin n))
    (f : Fin r → Fin n) (y x : Fin n) :
    x ∈ pendantCommonNbrs G f y ↔ (∀ i : Fin r, G.Adj x (f i)) ∧ G.Adj x y := by
  classical simp [pendantCommonNbrs]

private lemma prob_add_not {α : Type*} [Fintype α] (p : α → ℝ) (E : α → Prop) :
    prob p E + prob p (fun a => ¬E a) = ∑ a : α, p a := by
  classical
  unfold prob
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => by by_cases h : E a <;> simp [h]

/-- Joint law of `(X, f, Y)` in the pendant test (`powers.tex`, lines 413–417):
`X ~ ν_b`, `f ~ K X`, and `Y ~ P(X, ·)` independently. -/
noncomputable def pendantLaw {n r : ℕ} (H : PrunedHost n) (b : Bool)
    (K : Fin n → (Fin r → Fin n) → ℝ) :
    (Fin n × (Fin r → Fin n) × Fin n) → ℝ :=
  fun ω => H.nuClass b ω.1 * K ω.1 ω.2.1 * H.transP ω.1 ω.2.2

lemma pendantLaw_isProb {n r : ℕ} (H : PrunedHost n) (b : Bool)
    {K : Fin n → (Fin r → Fin n) → ℝ} (hK : ∀ x, IsProb (K x)) :
    IsProb (pendantLaw H b K) := by
  refine ⟨fun ω => mul_nonneg (mul_nonneg (H.nuClass_nonneg b ω.1) ((hK ω.1).1 ω.2.1))
    (H.transP_nonneg ω.1 ω.2.2), ?_⟩
  unfold pendantLaw
  rw [Fintype.sum_prod_type]
  have h1 : ∀ x : Fin n,
      (∑ q : (Fin r → Fin n) × Fin n, H.nuClass b x * K x q.1 * H.transP x q.2) = H.nuClass b x := by
    intro x
    rw [Fintype.sum_prod_type]
    by_cases hx0 : H.nuClass b x = 0
    · simp [hx0]
    · have hx_pos : 0 < H.nuClass b x := lt_of_le_of_ne (H.nuClass_nonneg b x) (Ne.symm hx0)
      have hx_deg : 0 < H.degH x := by
        by_contra h0
        have h0' : H.degH x = 0 := by omega
        unfold PrunedHost.nuClass PrunedHost.nu at hx_pos
        simp [h0'] at hx_pos
      have hinner : ∀ f : Fin r → Fin n,
          ∑ y : Fin n, H.nuClass b x * K x f * H.transP x y = H.nuClass b x * K x f := by
        intro f
        rw [← Finset.mul_sum, (H.transP_isProb_of_degH_pos hx_deg).2, mul_one]
      simp_rw [hinner, ← Finset.mul_sum, (hK x).2, mul_one]
  simp_rw [h1]
  exact (H.nuClass_isProb b).2

/-- Sequence of pendant-test probability spaces for a fixed pendant vertex `v` and kernels `K j`. -/
noncomputable def pendantProbSeq {lam : ℝ} {mc : MinimalCounterexample lam}
    (seq : CounterexampleSeq mc) (v : Fin mc.m)
    (K : ∀ j, Fin (seq.n j) → (Fin (mc.piece.r v) → Fin (seq.n j)) → ℝ)
    (hK_prob : ∀ j x, IsProb (K j x)) : ProbSeq where
  Ω := fun j => Fin (seq.n j) × (Fin (mc.piece.r v) → Fin (seq.n j)) × Fin (seq.n j)
  law := fun j => pendantLaw (seq.H j) (xor (mc.piece.isA v) mc.flip) (K j)
  isProb := fun j => pendantLaw_isProb (seq.H j) _ (hK_prob j)

/-- **Section 2.5 Pendant Test (`eq:pendant`, `powers.tex` lines 413–427):**
At any pendant position `v` of `mc.piece`, for ANY local distinct-`G`-neighbour kernel `K` and
independent fresh `H`-step `Y`, the common-neighbour count `|N_G(f ∪ {Y})|` is bounded by a
constant `C_0` outside arbitrarily small fixed probability loss. -/
theorem pendant_common_nbrs_bounded {lam : ℝ} {mc : MinimalCounterexample lam}
    (seq : CounterexampleSeq mc) {v : Fin mc.m} (hv : mc.piece.IsPendant v)
    (K : ∀ j, Fin (seq.n j) → (Fin (mc.piece.r v) → Fin (seq.n j)) → ℝ)
    (hK_prob : ∀ j x, IsProb (K j x))
    (hK_supp : ∀ j x f, 0 < (seq.H j).degH x → 0 < K j x f → IsNbrList (seq.H j).hostG.graph x f) :
    ArbitrarilySmallLoss (pendantProbSeq seq v K hK_prob) (fun _ _ => True)
      (fun j ω => ((pendantCommonNbrs (seq.H j).hostG.graph ω.2.1 ω.2.2).card : ℝ))
      (fun _ _ => (1 : ℝ)) := by
  classical
  by_contra hnot
  obtain ⟨η₀, φ, hη₀_pos, hφ_mono, hfail⟩ := not_arbitrarilySmallLoss_exists_subseq hnot
  -- Since `mc.m ≥ 2` and `mc.piece` is a tree, `v` has a UNIQUE neighbour `y₀ ≠ v` (`boundaryExt {v} = {y₀}`)!
  let U : Finset (Fin mc.m) := {v}
  have hU : mc.piece.IsConnectedSub U := mc.piece.singleton_isConnectedSub v
  have hex_nbr : ∃ y₀ : Fin mc.m, y₀ ≠ v ∧ mc.piece.tree.Adj v y₀ := by
    have hother : ∃ w : Fin mc.m, w ≠ v := by
      have hm2 : 2 ≤ Fintype.card (Fin mc.m) := by simp [mc.m_ge_two]
      obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card (Fin mc.m))
      by_cases hav : a = v
      · exact ⟨b, hav ▸ hab.symm⟩
      · exact ⟨a, hav⟩
    obtain ⟨w, hwv⟩ := hother
    obtain ⟨p, hp_path, _⟩ := mc.piece.isTree.existsUnique_path v w
    cases p with
    | nil => exact False.elim (hwv rfl)
    | @cons _ y₀ _ hvy _ => exact ⟨y₀, (mc.piece.tree.ne_of_adj hvy).symm, hvy⟩
  obtain ⟨y₀, hy₀_ne, hy₀_adj⟩ := hex_nbr
  have hB_eq : mc.piece.boundaryExt U = {y₀} := by
    ext y
    simp only [U, mc.piece.mem_boundaryExt_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hyv, u, huU, huy⟩
      subst u
      have hdeg_le : mc.piece.tree.degree v ≤ 1 := by
        unfold ConnectedPiece.IsPendant at hv; convert hv
      have h1 : y₀ ∈ mc.piece.tree.neighborFinset v := (SimpleGraph.mem_neighborFinset _ _ _).mpr hy₀_adj
      have h2 : y ∈ mc.piece.tree.neighborFinset v := (SimpleGraph.mem_neighborFinset _ _ _).mpr huy
      have hcard1 : (mc.piece.tree.neighborFinset v).card ≤ 1 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg_le
      exact Finset.card_le_one.mp hcard1 y h2 y₀ h1
    · rintro rfl
      exact ⟨hy₀_ne, v, rfl, hy₀_adj⟩
  have hy₀_mem : y₀ ∈ mc.piece.boundaryExt U := hB_eq ▸ Finset.mem_singleton_self y₀
  -- Find `j₀` so that for all `j ≥ j₀`, `(mc.piece.r v) / (c_lo * d (φ j)) ≤ η₀ / 2`!
  have hd_tend_φ : Tendsto (fun j => (seq.H (φ j)).d) atTop atTop :=
    seq.d_tendsto.comp hφ_mono.tendsto_atTop
  obtain ⟨j₀, hj₀⟩ := Filter.eventually_atTop.mp
    (Filter.tendsto_atTop.mp hd_tend_φ (2 * (mc.piece.r v : ℝ) / (seq.c_lo_lb * η₀) + 1))
  let ψ : ℕ → ℕ := fun j => φ (j + j₀)
  have hψ_mono : StrictMono ψ := fun a b h => hφ_mono (Nat.add_lt_add_right h j₀)
  -- Equivalence between singleton-U types and `(Fin n, Fin r → Fin n)`!
  let eInner : ∀ j, ((U → Fin (seq.n (ψ j))) × (∀ z : U, Fin (mc.piece.r z.1) → Fin (seq.n (ψ j)))) ≃
      Fin (seq.n (ψ j)) × (Fin (mc.piece.r v) → Fin (seq.n (ψ j))) := fun j => {
    toFun := fun p => (p.1 ⟨v, Finset.mem_singleton_self v⟩, p.2 ⟨v, Finset.mem_singleton_self v⟩)
    invFun := fun q => (fun _ => q.1, fun ⟨z, hz⟩ => (Finset.mem_singleton.mp hz) ▸ q.2)
    left_inv := by
      rintro ⟨xU, fU⟩
      refine Prod.ext (funext fun ⟨z, hz⟩ => ?_) (funext fun ⟨z, hz⟩ => ?_)
      · rcases Finset.mem_singleton.mp hz with rfl; rfl
      · rcases Finset.mem_singleton.mp hz with rfl; rfl
    right_inv := by rintro ⟨x, f⟩; rfl
  }
  let μ_in : ∀ j, ((U → Fin (seq.n (ψ j))) × (∀ z : U, Fin (mc.piece.r z.1) → Fin (seq.n (ψ j)))) → ℝ :=
    fun j p => (seq.H (ψ j)).nuClass (xor (mc.piece.isA v) mc.flip) (eInner j p).1 *
      K (ψ j) (eInner j p).1 (eInner j p).2
  have hμ_prob : ∀ j, IsProb (μ_in j) := fun j => by
    refine ⟨fun p => mul_nonneg ((seq.H (ψ j)).nuClass_nonneg _ _) ((hK_prob (ψ j) _).1 _), ?_⟩
    rw [← Fintype.sum_equiv (eInner j).symm _ _ (fun _ => rfl)]
    simp only [μ_in, Equiv.apply_symm_apply]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, fun x => (hK_prob (ψ j) x).2, mul_one]
    exact ((seq.H (ψ j)).nuClass_isProb _).2
  have hμ_marg : ∀ j (u : U) (a : Fin (seq.n (ψ j))),
      marginal (μ_in j) (fun p => p.1 u) a ≤
        1 * (seq.H (ψ j)).nuClass (xor (mc.piece.isA u.1) mc.flip) a := by
    intro j ⟨u, hu⟩ a
    have huv : u = v := Finset.mem_singleton.mp hu
    subst u
    rw [one_mul]
    unfold marginal
    rw [← Fintype.sum_equiv (eInner j).symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have hrew : (∑ x : Fin (seq.n (ψ j)), ∑ f : Fin (mc.piece.r v) → Fin (seq.n (ψ j)),
          if ((eInner j).symm (x, f)).1 ⟨v, Finset.mem_singleton_self v⟩ = a then
            μ_in j ((eInner j).symm (x, f)) else 0) =
        (seq.H (ψ j)).nuClass (xor (mc.piece.isA v) mc.flip) a := by
      trans (∑ x : Fin (seq.n (ψ j)), if x = a then
          (seq.H (ψ j)).nuClass (xor (mc.piece.isA v) mc.flip) x else 0)
      · refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hxa : x = a
        · subst hxa
          have h1 : ∀ f : Fin (mc.piece.r v) → Fin (seq.n (ψ j)),
              ((eInner j).symm (x, f)).1 ⟨v, Finset.mem_singleton_self v⟩ = x := fun _ => rfl
          simp_rw [h1]
          simp only [↓reduceIte, μ_in, Equiv.apply_symm_apply, ← Finset.mul_sum, (hK_prob (ψ j) x).2, mul_one]
        · have h1 : ∀ f : Fin (mc.piece.r v) → Fin (seq.n (ψ j)),
              ((eInner j).symm (x, f)).1 ⟨v, Finset.mem_singleton_self v⟩ = x := fun _ => rfl
          simp_rw [h1]
          simp [hxa]
      · simp
    refine le_of_eq (Eq.trans ?_ hrew)
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun f _ => ?_
    by_cases h : ((eInner j).symm (x, f)).1 ⟨v, Finset.mem_singleton_self v⟩ = a <;> simp [h]
  -- Transport `pendantLaw` to `(seq.H (ψ j)).regLaw mc.piece U hU (μ_in j)`!
  let S_sub := (pendantProbSeq seq v K hK_prob).subseq ψ
  let X_U : ∀ j, S_sub.Ω j → (U → Fin (seq.n (ψ j))) := fun _ ω _ => ω.1
  let F_U : ∀ j, S_sub.Ω j → (∀ z : U, Fin (mc.piece.r z.1) → Fin (seq.n (ψ j))) :=
    fun _ ω ⟨z, hz⟩ => (Finset.mem_singleton.mp hz) ▸ ω.2.1
  let T_U : ∀ j, S_sub.Ω j → (mc.piece.boundaryExt U → Fin (seq.n (ψ j))) := fun _ ω _ => ω.2.2
  have hmarg_eq : ∀ j, marginal (S_sub.law j) (fun ω => (X_U j ω, F_U j ω, T_U j ω)) =
      (seq.H (ψ j)).regLaw mc.piece U hU (μ_in j) := by
    intro j
    funext ⟨xU, fU, tU⟩
    let ω₀ : S_sub.Ω j := (xU ⟨v, Finset.mem_singleton_self v⟩, fU ⟨v, Finset.mem_singleton_self v⟩,
      tU ⟨y₀, hy₀_mem⟩)
    have hiff : ∀ ω : S_sub.Ω j, (X_U j ω, F_U j ω, T_U j ω) = (xU, fU, tU) ↔ ω = ω₀ := by
      intro ω
      constructor
      · intro heq
        have h1 := congrFun (congrArg Prod.fst heq) ⟨v, Finset.mem_singleton_self v⟩
        have h2 := congrFun (congrArg (fun p => p.2.1) heq) ⟨v, Finset.mem_singleton_self v⟩
        have h3 := congrFun (congrArg (fun p => p.2.2) heq) ⟨y₀, hy₀_mem⟩
        exact Prod.ext h1 (Prod.ext h2 h3)
      · rintro rfl
        refine Prod.ext (funext fun ⟨z, hz⟩ => ?_) (Prod.ext (funext fun ⟨z, hz⟩ => ?_) (funext fun ⟨y, hy⟩ => ?_))
        · rcases Finset.mem_singleton.mp hz with rfl; rfl
        · rcases Finset.mem_singleton.mp hz with rfl; rfl
        · have hy' : y = y₀ := Finset.mem_singleton.mp (hB_eq ▸ hy)
          subst hy'; rfl
    unfold marginal
    dsimp only
    trans (S_sub.law j ω₀)
    · trans (∑ ω : S_sub.Ω j, if ω = ω₀ then S_sub.law j ω else 0)
      · refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases h : ω = ω₀
        · subst h
          have h' : (X_U j ω₀, F_U j ω₀, T_U j ω₀) = (xU, fU, tU) := (hiff ω₀).mpr rfl
          simp [h']
        · have h' : (X_U j ω, F_U j ω, T_U j ω) ≠ (xU, fU, tU) := mt (hiff ω).mp h
          simp [h, h']
      · simp
    change (seq.H (ψ j)).nuClass (xor (mc.piece.isA v) mc.flip) (xU ⟨v, Finset.mem_singleton_self v⟩) *
        K (ψ j) (xU ⟨v, Finset.mem_singleton_self v⟩) (fU ⟨v, Finset.mem_singleton_self v⟩) *
        (seq.H (ψ j)).transP (xU ⟨v, Finset.mem_singleton_self v⟩) (tU ⟨y₀, hy₀_mem⟩) =
      μ_in j (xU, fU) * ∏ y : mc.piece.boundaryExt U,
        (seq.H (ψ j)).transP (xU (mc.piece.boundaryNbr hU y)) (tU y)
    have hprod_single : ∏ y : mc.piece.boundaryExt U,
        (seq.H (ψ j)).transP (xU (mc.piece.boundaryNbr hU y)) (tU y) =
        (seq.H (ψ j)).transP (xU ⟨v, Finset.mem_singleton_self v⟩) (tU ⟨y₀, hy₀_mem⟩) := by
      have huniv : (Finset.univ : Finset (mc.piece.boundaryExt U)) = {⟨y₀, hy₀_mem⟩} := by
        ext ⟨y, hy⟩
        simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
        exact Finset.mem_singleton.mp (hB_eq ▸ hy)
      rw [huniv, Finset.prod_singleton]
      congr 2
      exact Subtype.ext (Finset.mem_singleton.mp (mc.piece.boundaryNbr hU ⟨y₀, hy₀_mem⟩).2)
    rw [hprod_single]
    rfl
  -- Define good event on `S_sub`: positive support + `y ∉ range f` + `(j + j₀) + 1 < |pendantCommonNbrs|`.
  let E_good : ∀ j, S_sub.Ω j → Prop := fun j ω =>
    0 < S_sub.law j ω ∧
    (∀ i : Fin (mc.piece.r v), ω.2.1 i ≠ ω.2.2) ∧
    (((j + j₀ : ℕ) : ℝ) + 1) < ((pendantCommonNbrs (seq.H (ψ j)).hostG.graph ω.2.1 ω.2.2).card : ℝ)
  have hEgood_pos : PositiveEvent S_sub E_good := by
    refine ⟨η₀ / 2, by positivity, fun j => ?_⟩
    have hfail_j : η₀ ≤ prob (S_sub.law j) (fun ω =>
        (((j + j₀ : ℕ) : ℝ) + 1) < ((pendantCommonNbrs (seq.H (ψ j)).hostG.graph ω.2.1 ω.2.2).card : ℝ)) := by
      refine le_trans (hfail (j + j₀)) (le_of_eq (prob_congr (fun _ => rfl) fun ω => ?_))
      simp [ψ]
    have hhit_le : prob (S_sub.law j) (fun ω => ∃ i : Fin (mc.piece.r v), ω.2.1 i = ω.2.2) ≤ η₀ / 2 := by
      have hper_i : ∀ i : Fin (mc.piece.r v),
          prob (S_sub.law j) (fun ω => ω.2.1 i = ω.2.2) ≤ 1 / (seq.c_lo_lb * (seq.H (ψ j)).d) := by
        intro i
        unfold prob
        trans (∑ ω : Fin (seq.n (ψ j)) × (Fin (mc.piece.r v) → Fin (seq.n (ψ j))) × Fin (seq.n (ψ j)),
            if ω.2.1 i = ω.2.2 then
              pendantLaw (seq.H (ψ j)) (xor (mc.piece.isA v) mc.flip) (K (ψ j)) ω
            else 0)
        · exact le_of_eq (Finset.sum_congr rfl fun ω _ => by
            by_cases h : ω.2.1 i = ω.2.2 <;> simp [h, S_sub, ProbSeq.subseq, pendantProbSeq])
        rw [Fintype.sum_prod_type]
        calc
          ∑ x : Fin (seq.n (ψ j)), ∑ q : (Fin (mc.piece.r v) → Fin (seq.n (ψ j))) × Fin (seq.n (ψ j)),
              (if q.1 i = q.2 then (seq.H (ψ j)).nuClass (xor (mc.piece.isA v) mc.flip) x *
                K (ψ j) x q.1 * (seq.H (ψ j)).transP x q.2 else 0)
              = ∑ x : Fin (seq.n (ψ j)), (seq.H (ψ j)).nuClass (xor (mc.piece.isA v) mc.flip) x *
                  ∑ f : Fin (mc.piece.r v) → Fin (seq.n (ψ j)),
                    K (ψ j) x f * (seq.H (ψ j)).transP x (f i) := by
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [Fintype.sum_prod_type, Finset.mul_sum]
                refine Finset.sum_congr rfl fun f _ => ?_
                have hinner : (∑ y : Fin (seq.n (ψ j)),
                    if f i = y then (seq.H (ψ j)).nuClass (xor (mc.piece.isA v) mc.flip) x *
                      K (ψ j) x f * (seq.H (ψ j)).transP x y else 0) =
                    (seq.H (ψ j)).nuClass (xor (mc.piece.isA v) mc.flip) x *
                      (K (ψ j) x f * (seq.H (ψ j)).transP x (f i)) := by
                  trans (∑ y : Fin (seq.n (ψ j)),
                      if y = f i then (seq.H (ψ j)).nuClass (xor (mc.piece.isA v) mc.flip) x *
                        K (ψ j) x f * (seq.H (ψ j)).transP x y else 0)
                  · refine Finset.sum_congr rfl fun y _ => by by_cases h : y = f i <;> simp [h, eq_comm]
                  · simp [mul_assoc]
                exact hinner
          _ ≤ ∑ x : Fin (seq.n (ψ j)), (seq.H (ψ j)).nuClass (xor (mc.piece.isA v) mc.flip) x *
                (1 / (seq.c_lo_lb * (seq.H (ψ j)).d)) := by
                refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ ((seq.H (ψ j)).nuClass_nonneg _ _)
                calc
                  ∑ f : Fin (mc.piece.r v) → Fin (seq.n (ψ j)), K (ψ j) x f * (seq.H (ψ j)).transP x (f i)
                      ≤ ∑ f : Fin (mc.piece.r v) → Fin (seq.n (ψ j)),
                          K (ψ j) x f * (1 / (seq.c_lo_lb * (seq.H (ψ j)).d)) :=
                        Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left
                          (le_trans ((seq.H (ψ j)).transP_le_inv_deg _ _)
                            (one_div_le_one_div_of_le (mul_pos seq.c_lo_lb_pos (seq.H (ψ j)).d_pos)
                              (mul_le_mul_of_nonneg_right (seq.c_lo_ge (ψ j)) (le_of_lt (seq.H (ψ j)).d_pos))))
                          ((hK_prob (ψ j) x).1 f)
                  _ = 1 / (seq.c_lo_lb * (seq.H (ψ j)).d) := by
                        rw [← Finset.sum_mul, (hK_prob (ψ j) x).2, one_mul]
          _ = 1 / (seq.c_lo_lb * (seq.H (ψ j)).d) := by
                rw [← Finset.sum_mul, ((seq.H (ψ j)).nuClass_isProb _).2, one_mul]
      have hunion : prob (S_sub.law j) (fun ω => ∃ i : Fin (mc.piece.r v), ω.2.1 i = ω.2.2) ≤
          (mc.piece.r v : ℝ) / (seq.c_lo_lb * (seq.H (ψ j)).d) := by
        calc
          prob (S_sub.law j) (fun ω => ∃ i : Fin (mc.piece.r v), ω.2.1 i = ω.2.2)
              ≤ ∑ i : Fin (mc.piece.r v), prob (S_sub.law j) (fun ω => ω.2.1 i = ω.2.2) :=
                le_trans (prob_mono (S_sub.isProb j).1 fun ω h => by
                    rcases h with ⟨i, hi⟩; exact ⟨i, Finset.mem_univ _, hi⟩)
                  (prob_exists_finset_le (S_sub.isProb j).1 Finset.univ _)
          _ ≤ ∑ _i : Fin (mc.piece.r v), (1 / (seq.c_lo_lb * (seq.H (ψ j)).d)) :=
                Finset.sum_le_sum fun i _ => hper_i i
          _ = (mc.piece.r v : ℝ) / (seq.c_lo_lb * (seq.H (ψ j)).d) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
      have hd_big : 2 * (mc.piece.r v : ℝ) / (seq.c_lo_lb * η₀) < (seq.H (ψ j)).d := by
        have := hj₀ (j + j₀) (Nat.le_add_left j₀ j); linarith
      have hdiv_le : (mc.piece.r v : ℝ) / (seq.c_lo_lb * (seq.H (ψ j)).d) ≤ η₀ / 2 := by
        rw [div_le_iff₀ (mul_pos seq.c_lo_lb_pos (seq.H (ψ j)).d_pos)]
        have hmul := mul_le_mul_of_nonneg_left (le_of_lt hd_big)
          (show 0 ≤ seq.c_lo_lb * (η₀ / 2) by have := seq.c_lo_lb_pos; positivity)
        have heq : seq.c_lo_lb * (η₀ / 2) * (2 * (mc.piece.r v : ℝ) / (seq.c_lo_lb * η₀)) = (mc.piece.r v : ℝ) := by
          field_simp [ne_of_gt seq.c_lo_lb_pos, ne_of_gt hη₀_pos]
        linarith
      exact le_trans hunion hdiv_le
    have h0_eq : prob (S_sub.law j) (fun ω =>
        (((j + j₀ : ℕ) : ℝ) + 1) < ((pendantCommonNbrs (seq.H (ψ j)).hostG.graph ω.2.1 ω.2.2).card : ℝ)) =
        prob (S_sub.law j) (fun ω => 0 < S_sub.law j ω ∧
          (((j + j₀ : ℕ) : ℝ) + 1) < ((pendantCommonNbrs (seq.H (ψ j)).hostG.graph ω.2.1 ω.2.2).card : ℝ)) := by
      unfold prob
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases hp : S_sub.law j ω = 0
      · simp [hp]
      · have hpos : 0 < S_sub.law j ω := lt_of_le_of_ne ((S_sub.isProb j).1 ω) (Ne.symm hp)
        simp [hpos]
    rw [h0_eq] at hfail_j
    have hcov : prob (S_sub.law j) (fun ω => 0 < S_sub.law j ω ∧
          (((j + j₀ : ℕ) : ℝ) + 1) < ((pendantCommonNbrs (seq.H (ψ j)).hostG.graph ω.2.1 ω.2.2).card : ℝ)) ≤
        prob (S_sub.law j) (E_good j) +
        prob (S_sub.law j) (fun ω => ∃ i : Fin (mc.piece.r v), ω.2.1 i = ω.2.2) := by
      have h1 := prob_mono (S_sub.isProb j).1
        (E := fun ω => 0 < S_sub.law j ω ∧
          (((j + j₀ : ℕ) : ℝ) + 1) < ((pendantCommonNbrs (seq.H (ψ j)).hostG.graph ω.2.1 ω.2.2).card : ℝ))
        (F := fun ω => E_good j ω ∨ ∃ i : Fin (mc.piece.r v), ω.2.1 i = ω.2.2)
        (fun ω ⟨hp, hbig⟩ => by
          by_cases hne : ∀ i : Fin (mc.piece.r v), ω.2.1 i ≠ ω.2.2
          · exact Or.inl ⟨hp, hne, hbig⟩
          · push Not at hne; exact Or.inr hne)
      exact le_trans h1 (prob_or_le (S_sub.isProb j).1 _ _)
    linarith
  -- Apply `lemma_registration_of_probSeq` with `R j := j + j₀ + 1`, contradicting `¬HasTwoExtNbrs {v}`!
  have htwo : mc.piece.HasTwoExtNbrs U := by
    refine lemma_registration_of_probSeq (seq.subseq hψ_mono) hU S_sub X_U F_U T_U
      μ_in hμ_prob zero_lt_one hμ_marg hmarg_eq (R := fun j => j + j₀ + 1)
      (Filter.tendsto_atTop_mono (fun j => Nat.le_add_right j (j₀ + 1)) tendsto_id)
      hEgood_pos (fun j ω hω => ?_)
    rcases hω with ⟨hpos, hf_ne_y, hcard_big⟩
    -- Extract positive factors from `0 < pendantLaw ... ω`.
    have hnu_pos : 0 < (seq.H (ψ j)).nuClass (xor (mc.piece.isA v) mc.flip) ω.1 := by
      by_contra h0
      have h0' : (seq.H (ψ j)).nuClass (xor (mc.piece.isA v) mc.flip) ω.1 = 0 :=
        le_antisymm (not_lt.mp h0) ((seq.H (ψ j)).nuClass_nonneg _ _)
      change 0 < (seq.H (ψ j)).nuClass (xor (mc.piece.isA v) mc.flip) ω.1 * K (ψ j) ω.1 ω.2.1 *
        (seq.H (ψ j)).transP ω.1 ω.2.2 at hpos
      rw [h0', zero_mul, zero_mul] at hpos; exact lt_irrefl 0 hpos
    have hK_pos : 0 < K (ψ j) ω.1 ω.2.1 := by
      by_contra h0
      have h0' : K (ψ j) ω.1 ω.2.1 = 0 := le_antisymm (not_lt.mp h0) ((hK_prob (ψ j) ω.1).1 _)
      change 0 < (seq.H (ψ j)).nuClass (xor (mc.piece.isA v) mc.flip) ω.1 * K (ψ j) ω.1 ω.2.1 *
        (seq.H (ψ j)).transP ω.1 ω.2.2 at hpos
      rw [h0', mul_zero, zero_mul] at hpos; exact lt_irrefl 0 hpos
    have hP_pos : 0 < (seq.H (ψ j)).transP ω.1 ω.2.2 := by
      by_contra h0
      have h0' : (seq.H (ψ j)).transP ω.1 ω.2.2 = 0 :=
        le_antisymm (not_lt.mp h0) ((seq.H (ψ j)).transP_nonneg _ _)
      change 0 < (seq.H (ψ j)).nuClass (xor (mc.piece.isA v) mc.flip) ω.1 * K (ψ j) ω.1 ω.2.1 *
        (seq.H (ψ j)).transP ω.1 ω.2.2 at hpos
      rw [h0', mul_zero] at hpos; exact lt_irrefl 0 hpos
    have hx_deg : 0 < (seq.H (ψ j)).degH ω.1 := by
      by_contra h0
      have h0' : (seq.H (ψ j)).degH ω.1 = 0 := by omega
      unfold PrunedHost.nuClass PrunedHost.nu at hnu_pos
      simp [h0'] at hnu_pos
    have hnbrList := hK_supp (ψ j) ω.1 ω.2.1 hx_deg hK_pos
    have hxy_adj : (seq.H (ψ j)).hostG.graph.Adj ω.1 ω.2.2 := by
      apply (seq.H (ψ j)).subH_le
      by_contra hnot
      have h0 : (seq.H (ψ j)).transP ω.1 ω.2.2 = 0 := by simp [PrunedHost.transP, hnot]
      linarith
    have hx_side : (seq.H (ψ j)).hostG.side ω.1 = xor (mc.piece.isA v) mc.flip := by
      unfold PrunedHost.nuClass at hnu_pos
      split_ifs at hnu_pos with hs
      · exact hs
      · exact False.elim (lt_irrefl 0 hnu_pos)
    have hy_side : (seq.H (ψ j)).hostG.side ω.2.2 = !xor (mc.piece.isA v) mc.flip := by
      have hne := (seq.H (ψ j)).hostG.proper hxy_adj
      rw [hx_side] at hne
      exact Bool.eq_not_of_ne hne.symm
    refine ⟨?_, ?_⟩
    · -- `DistinctInnerAndExt`:
      refine ⟨fun a b _ => Subtype.ext ((Finset.mem_singleton.mp a.2).trans (Finset.mem_singleton.mp b.2).symm),
        ⟨fun z => by rcases z with ⟨z, hz⟩; rcases Finset.mem_singleton.mp hz with rfl; exact hnbrList.1,
         fun a b _ _ hne => False.elim (hne (Subtype.ext ((Finset.mem_singleton.mp a.2).trans
           (Finset.mem_singleton.mp b.2).symm))),
         fun a b _ => Subtype.ext ((Finset.mem_singleton.mp (by rw [← hB_eq]; exact a.2)).trans
           (Finset.mem_singleton.mp (by rw [← hB_eq]; exact b.2)).symm),
         fun z i _ => by rcases z with ⟨z, hz⟩; rcases Finset.mem_singleton.mp hz with rfl; exact hf_ne_y i⟩,
        fun _ z i => by rcases z with ⟨z, hz⟩; rcases Finset.mem_singleton.mp hz with rfl; exact (seq.H (ψ j)).hostG.graph.ne_of_adj (hnbrList.2 i),
        fun _ _ => (seq.H (ψ j)).hostG.graph.ne_of_adj hxy_adj⟩
    · -- `HasDisjointRealisations ... (j + j₀ + 1)` from `pendantCommonNbrs`:
      have hcard_ge : j + j₀ + 1 ≤ (pendantCommonNbrs (seq.H (ψ j)).hostG.graph ω.2.1 ω.2.2).card := by
        have hlt : ((j + j₀ + 1 : ℕ) : ℝ) < ((pendantCommonNbrs (seq.H (ψ j)).hostG.graph ω.2.1 ω.2.2).card : ℝ) := by
          push_cast at hcard_big ⊢; exact hcard_big
        have hnat : j + j₀ + 1 < (pendantCommonNbrs (seq.H (ψ j)).hostG.graph ω.2.1 ω.2.2).card := by exact_mod_cast hlt
        omega
      obtain ⟨S_c, hSc_sub, hSc_card⟩ := Finset.exists_subset_card_eq hcard_ge
      let eSc : Fin (j + j₀ + 1) ≃ S_c := (Fintype.equivFinOfCardEq (by simp [hSc_card])).symm
      refine ⟨fun r _ => (eSc r).1, fun r => ?_, fun r₁ r₂ hne _ _ heq =>
        hne (eSc.injective (Subtype.ext heq))⟩
      have hx'_mem := (mem_pendantCommonNbrs_iff _ _ _ _).mp (hSc_sub (eSc r).2)
      have hx'_side : (seq.H (ψ j)).hostG.side (eSc r).1 = xor (mc.piece.isA v) mc.flip := by
        have hne := (seq.H (ψ j)).hostG.proper hx'_mem.2
        rw [hy_side] at hne
        simpa using Bool.eq_not_of_ne hne
      refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ _ => Subtype.ext ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm),
        fun ⟨z, hz⟩ => by rcases Finset.mem_singleton.mp hz with rfl; exact hx'_side,
        fun ⟨a, ha⟩ ⟨b, hb⟩ hadj => by
          rcases Finset.mem_singleton.mp ha with rfl; rcases Finset.mem_singleton.mp hb with rfl
          exact False.elim (mc.piece.tree.loopless.irrefl _ hadj),
        fun ⟨z, hz⟩ i => by rcases Finset.mem_singleton.mp hz with rfl; exact hx'_mem.1 i,
        fun _ => hx'_mem.2,
        fun _ ⟨z, hz⟩ i => by rcases Finset.mem_singleton.mp hz with rfl; exact (seq.H (ψ j)).hostG.graph.ne_of_adj (hx'_mem.1 i),
        fun _ _ => (seq.H (ψ j)).hostG.graph.ne_of_adj hx'_mem.2⟩
  exact mc.piece.not_hasTwoExtNbrs_singleton_of_isPendant hv htwo

/-- Ordinary star kernel on `r` independent `H`-steps from `x`. -/
noncomputable def ordinaryStarKernel {n : ℕ} (H : PrunedHost n) (r : ℕ)
    (x : Fin n) (f : Fin r → Fin n) : ℝ :=
  ∏ i : Fin r, H.transP x (f i)

/-- Joint law of an ordinary star `(X, f, Y)` of `r + 1` independent `H`-steps from `X ~ ν_b`. -/
noncomputable def ordinaryStarProbSeq {lam : ℝ} {mc : MinimalCounterexample lam}
    (seq : CounterexampleSeq mc) (v : Fin mc.m) : ProbSeq where
  Ω := fun j => Fin (seq.n j) × (Fin (mc.piece.r v) → Fin (seq.n j)) × Fin (seq.n j)
  law := fun j ω => (seq.H j).nuClass (xor (mc.piece.isA v) mc.flip) ω.1 *
    ordinaryStarKernel (seq.H j) (mc.piece.r v) ω.1 ω.2.1 * (seq.H j).transP ω.1 ω.2.2
  isProb := fun j => by
    refine ⟨fun ω => mul_nonneg (mul_nonneg ((seq.H j).nuClass_nonneg _ _)
      (Finset.prod_nonneg fun _ _ => (seq.H j).transP_nonneg _ _)) ((seq.H j).transP_nonneg _ _), ?_⟩
    rw [Fintype.sum_prod_type]
    have h1 : ∀ x : Fin (seq.n j),
        (∑ q : (Fin (mc.piece.r v) → Fin (seq.n j)) × Fin (seq.n j),
          (seq.H j).nuClass (xor (mc.piece.isA v) mc.flip) x *
            ordinaryStarKernel (seq.H j) (mc.piece.r v) x q.1 * (seq.H j).transP x q.2) =
        (seq.H j).nuClass (xor (mc.piece.isA v) mc.flip) x := by
      intro x
      by_cases hx0 : (seq.H j).nuClass (xor (mc.piece.isA v) mc.flip) x = 0
      · simp [hx0]
      · have hx_pos : 0 < (seq.H j).nuClass (xor (mc.piece.isA v) mc.flip) x :=
          lt_of_le_of_ne ((seq.H j).nuClass_nonneg _ _) (Ne.symm hx0)
        have hx_deg : 0 < (seq.H j).degH x := by
          by_contra h0; have h0' : (seq.H j).degH x = 0 := by omega
          unfold PrunedHost.nuClass PrunedHost.nu at hx_pos; simp [h0'] at hx_pos
        rw [Fintype.sum_prod_type]
        have hinner : ∀ f : Fin (mc.piece.r v) → Fin (seq.n j),
            (∑ y : Fin (seq.n j), (seq.H j).nuClass (xor (mc.piece.isA v) mc.flip) x *
              ordinaryStarKernel (seq.H j) (mc.piece.r v) x f * (seq.H j).transP x y) =
            (seq.H j).nuClass (xor (mc.piece.isA v) mc.flip) x *
              ordinaryStarKernel (seq.H j) (mc.piece.r v) x f := fun f => by
          rw [← Finset.mul_sum, ((seq.H j).transP_isProb_of_degH_pos hx_deg).2, mul_one]
        simp_rw [hinner, ← Finset.mul_sum]
        have hprod1 : ∑ f : Fin (mc.piece.r v) → Fin (seq.n j),
            ordinaryStarKernel (seq.H j) (mc.piece.r v) x f = 1 := by
          unfold ordinaryStarKernel
          rw [← Fintype.prod_sum (fun (_ : Fin (mc.piece.r v)) (w : Fin (seq.n j)) => (seq.H j).transP x w)]
          exact Finset.prod_eq_one fun _ _ => ((seq.H j).transP_isProb_of_degH_pos hx_deg).2
        rw [hprod1, mul_one]
    simp_rw [h1]
    exact ((seq.H j).nuClass_isProb _).2

/-- **Section 2.5 Ordinary-Star Corollary (`powers.tex` lines 429–437):**
At any pendant position `v`, an ordinary star of `r_v + 1` independent `H`-steps from `X ~ ν_class`
satisfies `|N_G(f ∪ {Y})| ≤ C_0` outside arbitrarily small fixed probability loss. -/
theorem pendant_ordinary_star_bounded {lam : ℝ} {mc : MinimalCounterexample lam}
    (seq : CounterexampleSeq mc) {v : Fin mc.m} (hv : mc.piece.IsPendant v) :
    ArbitrarilySmallLoss (ordinaryStarProbSeq seq v) (fun _ _ => True)
      (fun j ω => ((pendantCommonNbrs (seq.H j).hostG.graph ω.2.1 ω.2.2).card : ℝ))
      (fun _ _ => (1 : ℝ)) := by
  classical
  -- Shift past `c_lo * d ≥ r_v` so every positive-degree vertex has at least one distinct `r_v`-neighbour list!
  let r := mc.piece.r v
  obtain ⟨j_d, hj_d⟩ := Filter.eventually_atTop.mp
    (Filter.tendsto_atTop.mp seq.d_tendsto ((r : ℝ) / seq.c_lo_lb + 1))
  let φ : ℕ → ℕ := fun j => j + j_d
  have hφ_mono : StrictMono φ := fun a b h => Nat.add_lt_add_right h j_d
  -- Build a distinct-neighbour kernel `K j` matching `ordinaryStarKernel` on injective lists,
  -- redirecting repetition mass onto a fixed distinct `H`-neighbour list at `x` (when `degH x > 0`).
  have hex_list : ∀ j (x : Fin (seq.n (φ j))), 0 < (seq.H (φ j)).degH x →
      ∃ g : Fin r → Fin (seq.n (φ j)), IsNbrList (seq.H (φ j)).hostG.graph x g := by
    intro j x hx
    have hdeg_ge : (r : ℝ) ≤ ((seq.H (φ j)).degH x : ℝ) := by
      have h1 := ((seq.H (φ j)).degH_bounds x hx).1
      have h2 := seq.c_lo_ge (φ j)
      have h3 := hj_d (φ j) (Nat.le_add_left j_d j)
      have h4 : (r : ℝ) / seq.c_lo_lb ≤ (seq.H (φ j)).d := by linarith
      have h5 : (r : ℝ) ≤ seq.c_lo_lb * (seq.H (φ j)).d := by
        have hmul := mul_le_mul_of_nonneg_left h4 (le_of_lt seq.c_lo_lb_pos)
        rwa [mul_div_cancel₀ _ (ne_of_gt seq.c_lo_lb_pos)] at hmul
      have h6 : seq.c_lo_lb * (seq.H (φ j)).d ≤ (seq.H (φ j)).c_lo * (seq.H (φ j)).d :=
        mul_le_mul_of_nonneg_right h2 (le_of_lt (seq.H (φ j)).d_pos)
      unfold PrunedHost.degH
      linarith
    have hdeg_nat : r ≤ ((seq.H (φ j)).subH.neighborFinset x).card := by
      have hnat : r ≤ (seq.H (φ j)).degH x := by exact_mod_cast hdeg_ge
      unfold PrunedHost.degH at hnat
      rwa [SimpleGraph.card_neighborFinset_eq_degree]
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hdeg_nat
    let eS : Fin r ≃ S := (Fintype.equivFinOfCardEq (by simp [hS_card])).symm
    refine ⟨fun i => (eS i).1, fun i₁ i₂ heq => eS.injective (Subtype.ext heq), fun i => ?_⟩
    exact (seq.H (φ j)).subH_le ((SimpleGraph.mem_neighborFinset _ _ _).mp (hS_sub (eS i).2))
  let K : ∀ j, Fin (seq.n (φ j)) → (Fin r → Fin (seq.n (φ j))) → ℝ := fun j x f =>
    if hx : 0 < (seq.H (φ j)).degH x then
      let g₀ := (hex_list j x hx).choose
      let p_rep := prob (ordinaryStarKernel (seq.H (φ j)) r x) (fun g => ¬Function.Injective g)
      (if Function.Injective f then ordinaryStarKernel (seq.H (φ j)) r x f else 0) +
        (if f = g₀ then p_rep else 0)
    else
      if f = (fun _ => ⟨0, (seq.H (φ j)).n_pos⟩) then 1 else 0
  have hord_isProb : ∀ j (x : Fin (seq.n (φ j))), 0 < (seq.H (φ j)).degH x →
      IsProb (ordinaryStarKernel (seq.H (φ j)) r x) := by
    intro j x hx
    refine ⟨fun f => Finset.prod_nonneg fun _ _ => (seq.H (φ j)).transP_nonneg _ _, ?_⟩
    unfold ordinaryStarKernel
    rw [← Fintype.prod_sum (fun (_ : Fin r) (w : Fin (seq.n (φ j))) => (seq.H (φ j)).transP x w)]
    exact Finset.prod_eq_one fun _ _ => ((seq.H (φ j)).transP_isProb_of_degH_pos hx).2
  have hK_prob : ∀ j x, IsProb (K j x) := by
    intro j x
    by_cases hx : 0 < (seq.H (φ j)).degH x
    · refine ⟨fun f => ?_, ?_⟩
      · simp only [K, hx, ↓reduceDIte]
        have h1 : 0 ≤ if Function.Injective f then ordinaryStarKernel (seq.H (φ j)) r x f else 0 := by
          split_ifs; exact (hord_isProb j x hx).1 f; exact le_rfl
        have h2 : 0 ≤ if f = (hex_list j x hx).choose then
            prob (ordinaryStarKernel (seq.H (φ j)) r x) (fun g => ¬Function.Injective g) else 0 := by
          split_ifs; exact prob_nonneg (hord_isProb j x hx).1 _; exact le_rfl
        linarith
      · simp only [K, hx, ↓reduceDIte, Finset.sum_add_distrib]
        have hsum2 : (∑ f : Fin r → Fin (seq.n (φ j)),
            if f = (hex_list j x hx).choose then
              prob (ordinaryStarKernel (seq.H (φ j)) r x) (fun g => ¬Function.Injective g)
            else 0) =
            prob (ordinaryStarKernel (seq.H (φ j)) r x) (fun g => ¬Function.Injective g) := by
          simp
        rw [hsum2]
        have hsum1 : (∑ f : Fin r → Fin (seq.n (φ j)),
            if Function.Injective f then ordinaryStarKernel (seq.H (φ j)) r x f else 0) =
            prob (ordinaryStarKernel (seq.H (φ j)) r x) Function.Injective := by
          unfold prob
          refine Finset.sum_congr rfl fun f _ => by by_cases h : Function.Injective f <;> simp [h]
        rw [hsum1, prob_add_not, (hord_isProb j x hx).2]
    · refine ⟨fun f => by simp only [K, hx, ↓reduceDIte]; split_ifs <;> positivity, ?_⟩
      simp only [K, hx, ↓reduceDIte, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hK_supp : ∀ j x f, 0 < (seq.H (φ j)).degH x → 0 < K j x f →
      IsNbrList (seq.H (φ j)).hostG.graph x f := by
    intro j x f hx hpos
    simp only [K, hx, ↓reduceDIte] at hpos
    by_cases hfg : f = (hex_list j x hx).choose
    · rw [hfg]; exact (hex_list j x hx).choose_spec
    · simp only [hfg, ↓reduceIte, add_zero] at hpos
      by_cases hinj : Function.Injective f
      · simp only [hinj, ↓reduceIte] at hpos
        refine ⟨hinj, fun i => ?_⟩
        apply (seq.H (φ j)).subH_le
        by_contra hnot
        have h0 : (seq.H (φ j)).transP x (f i) = 0 := by simp [PrunedHost.transP, hnot]
        have hp0 : ordinaryStarKernel (seq.H (φ j)) r x f = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) h0
        linarith
      · simp [hinj] at hpos
  -- Bound the repetition probability under `ordinaryStarKernel` at any `x` with `degH x > 0`.
  have hrep_le : ∀ j (x : Fin (seq.n (φ j))), 0 < (seq.H (φ j)).degH x →
      prob (ordinaryStarKernel (seq.H (φ j)) r x) (fun f => ¬Function.Injective f) ≤
        ((r : ℝ) ^ 2) / (seq.c_lo_lb * (seq.H (φ j)).d) := by
    intro j x hx
    let H := seq.H (φ j)
    let n := seq.n (φ j)
    have hpair : ∀ i₁ i₂ : Fin r, i₁ ≠ i₂ →
        prob (ordinaryStarKernel H r x) (fun f => f i₁ = f i₂) ≤ 1 / (seq.c_lo_lb * H.d) := by
      intro i₁ i₂ hne
      let e2 : (Fin r → Fin n) ≃ (Fin n × Fin n) × ({i : Fin r // i ≠ i₁ ∧ i ≠ i₂} → Fin n) := {
        toFun := fun f => ((f i₁, f i₂), fun i => f i.1)
        invFun := fun q i => if h1 : i = i₁ then q.1.1 else if h2 : i = i₂ then q.1.2 else q.2 ⟨i, h1, h2⟩
        left_inv := by
          intro f; funext i
          by_cases h1 : i = i₁
          · simp [h1]
          · by_cases h2 : i = i₂ <;> simp [h1, h2, hne.symm]
        right_inv := by
          rintro ⟨⟨v₁, v₂⟩, f'⟩
          refine Prod.ext (Prod.ext (by simp) (by simp [hne.symm]))
            (funext fun ⟨i, h1, h2⟩ => by simp [h1, h2])
      }
      have hmarg : prob (ordinaryStarKernel H r x) (fun f => f i₁ = f i₂) =
          ∑ v : Fin n, H.transP x v * H.transP x v := by
        unfold prob
        rw [← Fintype.sum_equiv e2.symm _ _ (fun _ => rfl), Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun v₁ _ => ?_
        trans (∑ v₂ : Fin n, if v₁ = v₂ then H.transP x v₁ * H.transP x v₂ else 0)
        · refine Finset.sum_congr rfl fun v₂ _ => ?_
          by_cases hv : v₁ = v₂
          · subst hv
            simp only [e2, Equiv.coe_fn_symm_mk, ↓reduceDIte, hne.symm, ↓reduceIte]
            have hfac : ∀ f' : {i : Fin r // i ≠ i₁ ∧ i ≠ i₂} → Fin n,
                ordinaryStarKernel H r x (fun i => if h1 : i = i₁ then v₁ else if h2 : i = i₂ then v₁ else f' ⟨i, h1, h2⟩) =
                  (H.transP x v₁ * H.transP x v₁) *
                    ∏ i : {i : Fin r // i ≠ i₁ ∧ i ≠ i₂}, H.transP x (f' i) := by
              intro f'
              unfold ordinaryStarKernel
              rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₁),
                ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩)]
              simp only [↓reduceDIte, hne.symm]
              rw [← mul_assoc]
              congr 1
              refine Finset.prod_bij
                (fun i hi => (⟨i, (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1,
                  (Finset.mem_erase.mp hi).1⟩ : {i : Fin r // i ≠ i₁ ∧ i ≠ i₂}))
                (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
                (fun i _ => ⟨i.1, Finset.mem_erase.mpr ⟨i.2.2, Finset.mem_erase.mpr ⟨i.2.1, Finset.mem_univ _⟩⟩,
                  Subtype.ext rfl⟩)
                (fun i hi => by
                  have h2 := (Finset.mem_erase.mp hi).1
                  have h1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
                  simp [h1, h2])
            simp_rw [hfac, ← Finset.mul_sum]
            have hprod1 : ∑ f' : {i : Fin r // i ≠ i₁ ∧ i ≠ i₂} → Fin n,
                ∏ i : {i : Fin r // i ≠ i₁ ∧ i ≠ i₂}, H.transP x (f' i) = 1 := by
              rw [← Fintype.prod_sum (fun (_ : {i : Fin r // i ≠ i₁ ∧ i ≠ i₂}) (w : Fin n) => H.transP x w)]
              exact Finset.prod_eq_one fun _ _ => (H.transP_isProb_of_degH_pos hx).2
            rw [hprod1, mul_one]
          · simp only [e2, Equiv.coe_fn_symm_mk, ↓reduceDIte, hne.symm, hv, ↓reduceIte, Finset.sum_const_zero]
        · trans (∑ v₂ : Fin n, if v₂ = v₁ then H.transP x v₁ * H.transP x v₂ else 0)
          · refine Finset.sum_congr rfl fun v₂ _ => by
              by_cases h : v₂ = v₁
              · subst h; simp
              · simp [h, Ne.symm h]
          · simp
      rw [hmarg]
      calc
        ∑ v : Fin n, H.transP x v * H.transP x v
            ≤ ∑ v : Fin n, H.transP x v * (1 / (seq.c_lo_lb * H.d)) :=
              Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
                (le_trans (H.transP_le_inv_deg x v)
                  (one_div_le_one_div_of_le (mul_pos seq.c_lo_lb_pos H.d_pos)
                    (mul_le_mul_of_nonneg_right (seq.c_lo_ge (φ j)) (le_of_lt H.d_pos))))
                (H.transP_nonneg x v)
        _ = (∑ v : Fin n, H.transP x v) * (1 / (seq.c_lo_lb * H.d)) := (Finset.sum_mul _ _ _).symm
        _ = 1 / (seq.c_lo_lb * H.d) := by rw [(H.transP_isProb_of_degH_pos hx).2, one_mul]
    have hcov : prob (ordinaryStarKernel H r x) (fun f => ¬Function.Injective f) ≤
        ∑ q : Fin r × Fin r, prob (ordinaryStarKernel H r x) (fun f => q.1 ≠ q.2 ∧ f q.1 = f q.2) := by
      refine le_trans (prob_mono (hord_isProb j x hx).1 fun f hni => ?_)
        (prob_exists_finset_le (hord_isProb j x hx).1 Finset.univ _)
      unfold Function.Injective at hni
      push Not at hni
      rcases hni with ⟨i₁, i₂, heq, hne⟩
      exact ⟨(i₁, i₂), Finset.mem_univ _, hne, heq⟩
    calc
      prob (ordinaryStarKernel H r x) (fun f => ¬Function.Injective f)
          ≤ ∑ _q : Fin r × Fin r, (1 / (seq.c_lo_lb * H.d)) := le_trans hcov (Finset.sum_le_sum fun ⟨i₁, i₂⟩ _ => by
            by_cases hne : i₁ = i₂
            · subst hne
              have h0 : prob (ordinaryStarKernel H r x) (fun f => i₁ ≠ i₁ ∧ f i₁ = f i₁) = 0 := by
                simpa using prob_false (ordinaryStarKernel H r x)
              rw [h0]; have := seq.c_lo_lb_pos; have := H.d_pos; positivity
            · exact le_trans (prob_mono (hord_isProb j x hx).1 fun _ h => h.2) (hpair i₁ i₂ hne))
      _ = ((Fintype.card (Fin r × Fin r) : ℕ) : ℝ) * (1 / (seq.c_lo_lb * H.d)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ((r : ℝ) ^ 2) / (seq.c_lo_lb * H.d) := by
            rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, sq, mul_one_div]
  -- Apply `pendant_common_nbrs_bounded` to `K` on `seq.subseq hφ_mono`!
  have hpendant := pendant_common_nbrs_bounded (seq.subseq hφ_mono) hv K hK_prob hK_supp
  intro η hη
  obtain ⟨C, hC_pos, j₁, hj₁⟩ := hpendant (η / 2) (by positivity)
  obtain ⟨j₂, hj₂⟩ := Filter.eventually_atTop.mp
    (Filter.tendsto_atTop.mp (seq.d_tendsto.comp hφ_mono.tendsto_atTop)
      (2 * ((r : ℝ) ^ 2) / (seq.c_lo_lb * η) + 1))
  refine ⟨C, hC_pos, max j₁ j₂ + j_d, fun j hj => ?_⟩
  let j' : ℕ := j - j_d
  have hj_eq : φ j' = j := Nat.sub_add_cancel (le_trans (Nat.le_add_left j_d _) hj)
  have hj'_ge1 : j₁ ≤ j' := le_trans (le_max_left _ _) (Nat.le_sub_of_add_le hj)
  have hj'_ge2 : j₂ ≤ j' := le_trans (le_max_right _ _) (Nat.le_sub_of_add_le hj)
  rw [← hj_eq]
  let S_ord := ordinaryStarProbSeq seq v
  let S_pen := pendantProbSeq (seq.subseq hφ_mono) v K hK_prob
  have hpen_j' : prob (S_pen.law j')
      (fun ω => True ∧ ¬(((pendantCommonNbrs (seq.H (φ j')).hostG.graph ω.2.1 ω.2.2).card : ℝ) ≤ C * 1)) ≤ η / 2 :=
    hj₁ j' hj'_ge1
  have hord_le_pen_inj : prob (S_ord.law (φ j'))
      (fun ω => (True ∧ ¬(((pendantCommonNbrs (seq.H (φ j')).hostG.graph ω.2.1 ω.2.2).card : ℝ) ≤ C * 1)) ∧
        Function.Injective ω.2.1) ≤
      prob (S_pen.law j')
      (fun ω => True ∧ ¬(((pendantCommonNbrs (seq.H (φ j')).hostG.graph ω.2.1 ω.2.2).card : ℝ) ≤ C * 1)) := by
    unfold prob
    refine Finset.sum_le_sum fun ω _ => ?_
    split_ifs with hL hR
    · rcases hL with ⟨_, hinj⟩
      change (seq.H (φ j')).nuClass (xor (mc.piece.isA v) mc.flip) ω.1 *
          ordinaryStarKernel (seq.H (φ j')) r ω.1 ω.2.1 * (seq.H (φ j')).transP ω.1 ω.2.2 ≤
        (seq.H (φ j')).nuClass (xor (mc.piece.isA v) mc.flip) ω.1 *
          K j' ω.1 ω.2.1 * (seq.H (φ j')).transP ω.1 ω.2.2
      by_cases hx : 0 < (seq.H (φ j')).degH ω.1
      · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ ((seq.H (φ j')).nuClass_nonneg _ _))
          ((seq.H (φ j')).transP_nonneg _ _)
        simp only [K, hx, ↓reduceDIte, hinj, ↓reduceIte]
        have hnn : 0 ≤ if ω.2.1 = (hex_list j' ω.1 hx).choose then
            prob (ordinaryStarKernel (seq.H (φ j')) r ω.1) (fun g => ¬Function.Injective g) else 0 := by
          split_ifs; exact prob_nonneg (hord_isProb j' ω.1 hx).1 _; exact le_rfl
        linarith
      · have hdeg0 : (seq.H (φ j')).degH ω.1 = 0 := by omega
        have hnu0 : (seq.H (φ j')).nuClass (xor (mc.piece.isA v) mc.flip) ω.1 = 0 := by
          unfold PrunedHost.nuClass PrunedHost.nu; simp [hdeg0]
        simp [hnu0]
    · exact False.elim (hR hL.1)
    · exact (S_pen.isProb j').1 ω
    · exact le_rfl
  have hord_rep_le : prob (S_ord.law (φ j')) (fun ω => ¬Function.Injective ω.2.1) ≤ η / 2 := by
    have hsum_x : prob (S_ord.law (φ j')) (fun ω => ¬Function.Injective ω.2.1) =
        ∑ x : Fin (seq.n (φ j')), (seq.H (φ j')).nuClass (xor (mc.piece.isA v) mc.flip) x *
          prob (ordinaryStarKernel (seq.H (φ j')) r x) (fun f => ¬Function.Injective f) := by
      unfold prob
      trans (∑ ω : Fin (seq.n (φ j')) × (Fin r → Fin (seq.n (φ j'))) × Fin (seq.n (φ j')),
        if ¬Function.Injective ω.2.1 then
          (seq.H (φ j')).nuClass (xor (mc.piece.isA v) mc.flip) ω.1 *
            ordinaryStarKernel (seq.H (φ j')) r ω.1 ω.2.1 * (seq.H (φ j')).transP ω.1 ω.2.2
        else 0)
      · refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases h : Function.Injective ω.2.1 <;> simp [h, S_ord, ordinaryStarProbSeq, r]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      by_cases hx : 0 < (seq.H (φ j')).degH x
      · refine Finset.sum_congr rfl fun f _ => ?_
        by_cases hf : Function.Injective f
        · simp [hf]
        · simp only [hf, not_false_eq_true, ↓reduceIte, ← Finset.mul_sum,
            ((seq.H (φ j')).transP_isProb_of_degH_pos hx).2, mul_one]
      · have hdeg0 : (seq.H (φ j')).degH x = 0 := by omega
        have hnu0 : (seq.H (φ j')).nuClass (xor (mc.piece.isA v) mc.flip) x = 0 := by
          unfold PrunedHost.nuClass PrunedHost.nu; simp [hdeg0]
        simp [hnu0]
    rw [hsum_x]
    have hle1 : (∑ x : Fin (seq.n (φ j')), (seq.H (φ j')).nuClass (xor (mc.piece.isA v) mc.flip) x *
          prob (ordinaryStarKernel (seq.H (φ j')) r x) (fun f => ¬Function.Injective f)) ≤
        ((r : ℝ) ^ 2) / (seq.c_lo_lb * (seq.H (φ j')).d) := by
      calc
        ∑ x : Fin (seq.n (φ j')), (seq.H (φ j')).nuClass (xor (mc.piece.isA v) mc.flip) x *
              prob (ordinaryStarKernel (seq.H (φ j')) r x) (fun f => ¬Function.Injective f)
            ≤ ∑ x : Fin (seq.n (φ j')), (seq.H (φ j')).nuClass (xor (mc.piece.isA v) mc.flip) x *
                (((r : ℝ) ^ 2) / (seq.c_lo_lb * (seq.H (φ j')).d)) := by
              refine Finset.sum_le_sum fun x _ => ?_
              by_cases hx : 0 < (seq.H (φ j')).degH x
              · exact mul_le_mul_of_nonneg_left (hrep_le j' x hx) ((seq.H (φ j')).nuClass_nonneg _ _)
              · have hdeg0 : (seq.H (φ j')).degH x = 0 := by omega
                have hnu0 : (seq.H (φ j')).nuClass (xor (mc.piece.isA v) mc.flip) x = 0 := by
                  unfold PrunedHost.nuClass PrunedHost.nu; simp [hdeg0]
                simp [hnu0]
        _ = (∑ x : Fin (seq.n (φ j')), (seq.H (φ j')).nuClass (xor (mc.piece.isA v) mc.flip) x) *
              (((r : ℝ) ^ 2) / (seq.c_lo_lb * (seq.H (φ j')).d)) := (Finset.sum_mul _ _ _).symm
        _ = ((r : ℝ) ^ 2) / (seq.c_lo_lb * (seq.H (φ j')).d) := by
              rw [((seq.H (φ j')).nuClass_isProb _).2, one_mul]
    have hd_big : 2 * ((r : ℝ) ^ 2) / (seq.c_lo_lb * η) < (seq.H (φ j')).d := by
      have := hj₂ j' hj'_ge2; dsimp only [Function.comp_def] at this; linarith
    have hle2 : ((r : ℝ) ^ 2) / (seq.c_lo_lb * (seq.H (φ j')).d) ≤ η / 2 := by
      rw [div_le_iff₀ (mul_pos seq.c_lo_lb_pos (seq.H (φ j')).d_pos)]
      have hmul := mul_le_mul_of_nonneg_left (le_of_lt hd_big)
        (show 0 ≤ seq.c_lo_lb * (η / 2) by have := seq.c_lo_lb_pos; positivity)
      have heq : seq.c_lo_lb * (η / 2) * (2 * ((r : ℝ) ^ 2) / (seq.c_lo_lb * η)) = ((r : ℝ) ^ 2) := by
        field_simp [ne_of_gt seq.c_lo_lb_pos, ne_of_gt hη]
      linarith
    exact le_trans hle1 hle2
  have hcov := prob_mono (S_ord.isProb (φ j')).1
    (E := fun ω => True ∧ ¬(((pendantCommonNbrs (seq.H (φ j')).hostG.graph ω.2.1 ω.2.2).card : ℝ) ≤ C * 1))
    (F := fun ω =>
      ((True ∧ ¬(((pendantCommonNbrs (seq.H (φ j')).hostG.graph ω.2.1 ω.2.2).card : ℝ) ≤ C * 1)) ∧
        Function.Injective ω.2.1) ∨ ¬Function.Injective ω.2.1)
    (fun ω h => by by_cases hi : Function.Injective ω.2.1; exact Or.inl ⟨h, hi⟩; exact Or.inr hi)
  have hor := prob_or_le (S_ord.isProb (φ j')).1
    (fun ω => (True ∧ ¬(((pendantCommonNbrs (seq.H (φ j')).hostG.graph ω.2.1 ω.2.2).card : ℝ) ≤ C * 1)) ∧
      Function.Injective ω.2.1)
    (fun ω => ¬Function.Injective ω.2.1)
  linarith

/-- **Section 2.5 Pendant Root Count (`powers.tex` lines 429–435):**
Every pendant position `v` of a `MinimalCounterexample lam` has exact root count `r_v = ⌊λ⌋`. -/
theorem pendant_roots_eq_floor {lam : ℝ} {mc : MinimalCounterexample lam}
    {v : Fin mc.m} (hv : mc.piece.IsPendant v) :
    mc.piece.r v = Nat.floor lam := by
  classical
  let r := mc.piece.r v
  have hlam_pos : 0 < lam := lt_trans zero_lt_one mc.lam_gt_one
  have hr_le : r ≤ Nat.floor lam :=
    (Nat.le_floor_iff (le_of_lt hlam_pos)).mpr (mc.piece.r_le_lam_of_bal mc.bal v)
  by_contra hne
  have hr_lt : r < Nat.floor lam := lt_of_le_of_ne hr_le hne
  have hr1_le_lam : (r : ℝ) + 1 ≤ lam := by
    have hnat : r + 1 ≤ Nat.floor lam := by omega
    have hcast : (r : ℝ) + 1 ≤ (Nat.floor lam : ℝ) := by exact_mod_cast hnat
    exact le_trans hcast (Nat.floor_le (le_of_lt hlam_pos))
  obtain ⟨seq, _, _⟩ := prune_counterexample_seq mc
  have hstar := pendant_ordinary_star_bounded seq hv
  obtain ⟨C₀, hC₀_pos, j₀, hj₀⟩ := hstar (1 / 2) (by positivity)
  -- For every `j`, bound `prob (ordinaryStarProbSeq seq v) (|pendantCommonNbrs| ≤ C₀) ≤ C₁ / (n * p^(r+1))`.
  let C₁ : ℝ := C₀ / (seq.c_edge_lb * seq.c_lo_lb ^ r)
  have hC₁_pos : 0 < C₁ := by
    dsimp only [C₁]; have := seq.c_edge_lb_pos; have := seq.c_lo_lb_pos; positivity
  have hsmall_le : ∀ j, prob ((ordinaryStarProbSeq seq v).law j)
      (fun ω => ((pendantCommonNbrs (seq.H j).hostG.graph ω.2.1 ω.2.2).card : ℝ) ≤ C₀) ≤
      C₁ / ((seq.n j : ℝ) * (seq.H j).p ^ (r + 1)) := by
    intro j
    let H := seq.H j
    let n := seq.n j
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr H.n_pos
    have hd_pos : 0 < H.d := H.d_pos
    have hwt_le : ∀ (x : Fin n) (f : Fin r → Fin n) (y : Fin n),
        (ordinaryStarProbSeq seq v).law j (x, f, y) ≤
          if x ∈ pendantCommonNbrs H.hostG.graph f y then
            1 / (seq.c_edge_lb * seq.c_lo_lb ^ r * (n : ℝ) * H.d ^ (r + 1))
          else 0 := by
      intro x f y
      change H.nuClass (xor (mc.piece.isA v) mc.flip) x * ordinaryStarKernel H r x f * H.transP x y ≤ _
      by_cases hpos : 0 < H.nuClass (xor (mc.piece.isA v) mc.flip) x *
          ordinaryStarKernel H r x f * H.transP x y
      · have hnu_pos : 0 < H.nuClass (xor (mc.piece.isA v) mc.flip) x := by
          by_contra h0
          have h0' : H.nuClass (xor (mc.piece.isA v) mc.flip) x = 0 :=
            le_antisymm (not_lt.mp h0) (H.nuClass_nonneg _ _)
          rw [h0', zero_mul, zero_mul] at hpos; exact lt_irrefl 0 hpos
        have hP_pos : 0 < H.transP x y := by
          by_contra h0
          have h0' : H.transP x y = 0 := le_antisymm (not_lt.mp h0) (H.transP_nonneg _ _)
          rw [h0', mul_zero] at hpos; exact lt_irrefl 0 hpos
        have hK_pos : 0 < ordinaryStarKernel H r x f := by
          by_contra h0
          have h0' : ordinaryStarKernel H r x f = 0 :=
            le_antisymm (not_lt.mp h0) (Finset.prod_nonneg fun _ _ => H.transP_nonneg _ _)
          rw [h0', mul_zero, zero_mul] at hpos; exact lt_irrefl 0 hpos
        have hxy_adj : H.subH.Adj x y := by
          by_contra hnot; have h0 : H.transP x y = 0 := by simp [PrunedHost.transP, hnot]
          linarith
        have hxf_adj : ∀ i : Fin r, H.subH.Adj x (f i) := fun i => by
          by_contra hnot
          have h0 : H.transP x (f i) = 0 := by simp [PrunedHost.transP, hnot]
          have hp0 : ordinaryStarKernel H r x f = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0
          linarith
        have hx_mem : x ∈ pendantCommonNbrs H.hostG.graph f y :=
          (mem_pendantCommonNbrs_iff _ _ _ _).mpr ⟨fun i => H.subH_le (hxf_adj i), H.subH_le hxy_adj⟩
        simp only [hx_mem, ↓reduceIte]
        have hnuP_eq : H.nuClass (xor (mc.piece.isA v) mc.flip) x * H.transP x y = 1 / (H.edgeCountH : ℝ) := by
          have hs : H.hostG.side x = xor (mc.piece.isA v) mc.flip := by
            unfold PrunedHost.nuClass at hnu_pos
            split_ifs at hnu_pos with hs
            · exact hs
            · exact False.elim (lt_irrefl 0 hnu_pos)
          unfold PrunedHost.nuClass PrunedHost.nu PrunedHost.transP
          simp only [hs, hxy_adj, ↓reduceIte]
          have hdeg_pos : (0 : ℝ) < (H.degH x : ℝ) := Nat.cast_pos.mpr (H.degH_pos_of_adj hxy_adj)
          field_simp [ne_of_gt hdeg_pos]
        have hnuP_le : H.nuClass (xor (mc.piece.isA v) mc.flip) x * H.transP x y ≤
            1 / (seq.c_edge_lb * (n : ℝ) * H.d) := by
          rw [hnuP_eq]
          have he_ge : seq.c_edge_lb * (n : ℝ) * H.d ≤ (H.edgeCountH : ℝ) := by
            have h1 := H.edgeCountH_ge
            have h2 := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (seq.c_edge_ge j) (le_of_lt hn_pos)) (le_of_lt hd_pos)
            exact le_trans h2 h1
          exact one_div_le_one_div_of_le (by have := seq.c_edge_lb_pos; positivity) he_ge
        have hK_le : ordinaryStarKernel H r x f ≤ (1 / (seq.c_lo_lb * H.d)) ^ r := by
          unfold ordinaryStarKernel
          have hpow : ∀ s : Finset (Fin r),
              (∏ i ∈ s, H.transP x (f i)) ≤ (1 / (seq.c_lo_lb * H.d)) ^ s.card := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | @insert a s ha ih =>
              have hcard : (insert a s).card = s.card + 1 := by simp [ha]
              rw [Finset.prod_insert ha, hcard, pow_succ']
              exact mul_le_mul
                (le_trans (H.transP_le_inv_deg x (f a))
                  (one_div_le_one_div_of_le (mul_pos seq.c_lo_lb_pos hd_pos)
                    (mul_le_mul_of_nonneg_right (seq.c_lo_ge j) (le_of_lt hd_pos))))
                ih (Finset.prod_nonneg fun _ _ => H.transP_nonneg _ _)
                (by have := seq.c_lo_lb_pos; positivity)
          simpa only [Finset.card_univ, Fintype.card_fin] using hpow Finset.univ
        calc
          H.nuClass (xor (mc.piece.isA v) mc.flip) x * ordinaryStarKernel H r x f * H.transP x y
              = (H.nuClass (xor (mc.piece.isA v) mc.flip) x * H.transP x y) * ordinaryStarKernel H r x f := by ring
          _ ≤ (1 / (seq.c_edge_lb * (n : ℝ) * H.d)) * (1 / (seq.c_lo_lb * H.d)) ^ r :=
                mul_le_mul hnuP_le hK_le (le_of_lt hK_pos) (by have := seq.c_edge_lb_pos; positivity)
          _ = 1 / (seq.c_edge_lb * seq.c_lo_lb ^ r * (n : ℝ) * H.d ^ (r + 1)) := by
                rw [one_div_pow, mul_pow, pow_succ]; ring
      · have h0 : H.nuClass (xor (mc.piece.isA v) mc.flip) x * ordinaryStarKernel H r x f * H.transP x y = 0 :=
          le_antisymm (not_lt.mp hpos) ((ordinaryStarProbSeq seq v).isProb j |>.1 (x, f, y))
        rw [h0]
        have := seq.c_edge_lb_pos; have := seq.c_lo_lb_pos
        split_ifs <;> positivity
    unfold prob
    trans (∑ ω : Fin n × (Fin r → Fin n) × Fin n,
        if ((pendantCommonNbrs H.hostG.graph ω.2.1 ω.2.2).card : ℝ) ≤ C₀ then
          (ordinaryStarProbSeq seq v).law j ω else 0)
    · refine le_of_eq (Finset.sum_congr rfl fun ω _ => ?_)
      by_cases h : ((pendantCommonNbrs (seq.H j).hostG.graph ω.2.1 ω.2.2).card : ℝ) ≤ C₀ <;> simp [h, H]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    calc
      ∑ q : (Fin r → Fin n) × Fin n, ∑ x : Fin n,
            (if ((pendantCommonNbrs H.hostG.graph q.1 q.2).card : ℝ) ≤ C₀ then
              (ordinaryStarProbSeq seq v).law j (x, q.1, q.2) else 0)
          ≤ ∑ _q : (Fin r → Fin n) × Fin n,
              (C₀ / (seq.c_edge_lb * seq.c_lo_lb ^ r * (n : ℝ) * H.d ^ (r + 1))) := by
            refine Finset.sum_le_sum fun ⟨f, y⟩ _ => ?_
            by_cases hc : ((pendantCommonNbrs H.hostG.graph f y).card : ℝ) ≤ C₀
            · simp only [hc, ↓reduceIte]
              calc
                ∑ x : Fin n, (ordinaryStarProbSeq seq v).law j (x, f, y)
                    ≤ ∑ x : Fin n, if x ∈ pendantCommonNbrs H.hostG.graph f y then
                        1 / (seq.c_edge_lb * seq.c_lo_lb ^ r * (n : ℝ) * H.d ^ (r + 1)) else 0 :=
                      Finset.sum_le_sum fun x _ => hwt_le x f y
                _ = ((pendantCommonNbrs H.hostG.graph f y).card : ℝ) *
                      (1 / (seq.c_edge_lb * seq.c_lo_lb ^ r * (n : ℝ) * H.d ^ (r + 1))) := by
                      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
                        Finset.sum_const, nsmul_eq_mul]
                _ ≤ C₀ * (1 / (seq.c_edge_lb * seq.c_lo_lb ^ r * (n : ℝ) * H.d ^ (r + 1))) :=
                      mul_le_mul_of_nonneg_right hc (by have := seq.c_edge_lb_pos; have := seq.c_lo_lb_pos; positivity)
                _ = C₀ / (seq.c_edge_lb * seq.c_lo_lb ^ r * (n : ℝ) * H.d ^ (r + 1)) := by ring
            · simp only [hc, ↓reduceIte, Finset.sum_const_zero]
              have := seq.c_edge_lb_pos; have := seq.c_lo_lb_pos; positivity
      _ = ((Fintype.card ((Fin r → Fin n) × Fin n) : ℕ) : ℝ) *
            (C₀ / (seq.c_edge_lb * seq.c_lo_lb ^ r * (n : ℝ) * H.d ^ (r + 1))) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ((n : ℝ) ^ (r + 1)) * (C₀ / (seq.c_edge_lb * seq.c_lo_lb ^ r * (n : ℝ) * H.d ^ (r + 1))) := by
            rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
              Nat.cast_mul, Nat.cast_pow]; ring
      _ = C₁ / ((n : ℝ) * H.p ^ (r + 1)) := by
            dsimp only [C₁, PrunedHost.p]
            rw [div_pow]
            have hce := ne_of_gt seq.c_edge_lb_pos
            have hcl : seq.c_lo_lb ^ r ≠ 0 := pow_ne_zero r (ne_of_gt seq.c_lo_lb_pos)
            have hn0 := ne_of_gt hn_pos
            have hd0 := ne_of_gt hd_pos
            field_simp [hce, hcl, hn0, hd0]
            rfl
  -- For large `j`, `p j ≤ 1` (hence `M_j ≤ n_j * p_j^(r+1)`) and `M_j > 2 * C₁`, contradicting `1/2 ≤ C₁ / M_j`!
  obtain ⟨j_p, hj_p⟩ := Metric.tendsto_atTop.mp seq.p_tendsto 1 zero_lt_one
  obtain ⟨j_M, hj_M⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp seq.M_tendsto (2 * C₁ + 1))
  let j : ℕ := max j₀ (max j_p j_M)
  have hfail_le : prob ((ordinaryStarProbSeq seq v).law j)
      (fun ω => ¬(((pendantCommonNbrs (seq.H j).hostG.graph ω.2.1 ω.2.2).card : ℝ) ≤ C₀)) ≤ 1 / 2 := by
    have h1 := hj₀ j (le_max_left _ _)
    simpa only [true_and, mul_one] using h1
  have hge_half : 1 / 2 ≤ prob ((ordinaryStarProbSeq seq v).law j)
      (fun ω => ((pendantCommonNbrs (seq.H j).hostG.graph ω.2.1 ω.2.2).card : ℝ) ≤ C₀) := by
    have hadd := prob_add_not ((ordinaryStarProbSeq seq v).law j)
      (fun ω => ((pendantCommonNbrs (seq.H j).hostG.graph ω.2.1 ω.2.2).card : ℝ) ≤ C₀)
    rw [((ordinaryStarProbSeq seq v).isProb j).2] at hadd
    linarith
  have hp_le1 : (seq.H j).p ≤ 1 := by
    have h1 := hj_p j (le_trans (le_max_left _ _) (le_max_right _ _))
    rw [Real.dist_eq, sub_zero, abs_of_pos (seq.H j).p_pos] at h1
    exact le_of_lt h1
  have hM_le_np : (seq.H j).M lam ≤ (seq.n j : ℝ) * (seq.H j).p ^ (r + 1) := by
    unfold PrunedHost.M
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    calc
      (seq.H j).p ^ lam ≤ (seq.H j).p ^ ((r : ℝ) + 1) :=
        Real.rpow_le_rpow_of_exponent_ge (seq.H j).p_pos hp_le1 hr1_le_lam
      _ = (seq.H j).p ^ (r + 1) := by norm_cast
  have hM_big : 2 * C₁ < (seq.H j).M lam := by
    have := hj_M j (le_trans (le_max_right _ _) (le_max_right _ _)); linarith
  have hlt_half : C₁ / ((seq.n j : ℝ) * (seq.H j).p ^ (r + 1)) < 1 / 2 := by
    have hnp_pos : 0 < (seq.n j : ℝ) * (seq.H j).p ^ (r + 1) := by
      have : (0 : ℝ) < (seq.n j : ℝ) := Nat.cast_pos.mpr (seq.H j).n_pos
      have := (seq.H j).p_pos
      positivity
    rw [div_lt_iff₀ hnp_pos]
    linarith
  have hsmall := hsmall_le j
  linarith

end PendantTest

end BalancedTreePowers
