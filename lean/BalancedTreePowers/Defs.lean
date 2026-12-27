import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Powers of Balanced Rooted Trees

Faithful Lean 4 formalization of the graph-theoretic definitions from Section 1 of
*One root neighbour suffices for powers of balanced trees* (`powers.tex`):

* Finite simple graphs on `Fin n` and non-induced copies (`HasCopy`).
* Bipartite host graphs with explicit 2-colorings (`BipartiteGraph`, `BipartiteHost`)
  and prescribed-orientation copies (`HasPrescribedCopy`).
* Extremal numbers `ex` and `exBipartite`, together with the half-edge bipartite reduction
  `ex_le_two_mul_exBipartite`.
* Rooted trees (`RootedTree`), edge counts `eCount` (`e_U`) and `meetCount`, density `ρ`,
  maximum density `λ_*`, balance (`IsBalanced`), the equivalence
  `isBalanced_iff_maxDensity_eq_density`, and the one-root-neighbour condition
  (`EveryNonRootHasRootNeighbour`).
* Rooted tree powers `T_R^k` (`RootedTree.treePower`) with canonical 2-coloring inherited
  from `T`, and uniqueness of tree 2-colorings up to complementation.
* Exact target theorem specifications (`TheoremOneStmt`, `TheoremTwoStmt`,
  `CorollaryThreeIntStmt`, `CorollaryThreeConditionalStmt`).
-/

namespace BalancedTreePowers

open Finset SimpleGraph

/-! ### Finite Simple Graphs and Edge Counts -/

/-- Number of edges in a finite simple graph `G`. -/
noncomputable def edgeCount {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical exact G.edgeFinset.card

lemma edgeCount_eq_card_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] : edgeCount G = G.edgeFinset.card := by
  classical
  unfold edgeCount
  congr 1
  ext e
  simp

lemma edgeCount_bot {V : Type*} [Fintype V] : edgeCount (⊥ : SimpleGraph V) = 0 := by
  classical
  rw [edgeCount_eq_card_edgeFinset]
  simp

lemma edgeCount_mono {V : Type*} [Fintype V] {G H : SimpleGraph V} (h : G ≤ H) :
    edgeCount G ≤ edgeCount H := by
  classical
  rw [edgeCount_eq_card_edgeFinset, edgeCount_eq_card_edgeFinset]
  exact Finset.card_le_card (SimpleGraph.edgeFinset_mono h)

lemma edgeCount_le_card_sym2 {V : Type*} [Fintype V] (G : SimpleGraph V) :
    edgeCount G ≤ Fintype.card (Sym2 V) := by
  classical
  rw [edgeCount_eq_card_edgeFinset]
  exact Finset.card_le_univ _

lemma edgeCount_eq_zero_of_card_le_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hV : Fintype.card V ≤ 1) : edgeCount G = 0 := by
  classical
  rw [edgeCount_eq_card_edgeFinset, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro e he
  rw [SimpleGraph.mem_edgeFinset] at he
  induction e using Sym2.ind with
  | _ u v =>
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hV
    exact G.ne_of_adj he (Subsingleton.elim u v)

lemma edgeCount_of_isTree {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) :
    edgeCount T + 1 = Fintype.card V := by
  classical
  rw [edgeCount_eq_card_edgeFinset]
  exact hT.card_edgeFinset

/-! ### Non-induced Copies and Bipartite Hosts -/

/-- `G` contains a (not necessarily induced) copy of `F`: an injective graph homomorphism
`F →g G`. -/
def HasCopy {V W : Type*} (G : SimpleGraph W) (F : SimpleGraph V) : Prop :=
  ∃ f : F →g G, Function.Injective f

lemma HasCopy.mono {V W : Type*} {G₁ G₂ : SimpleGraph W} {F : SimpleGraph V}
    (h : G₁ ≤ G₂) (hc : HasCopy G₁ F) : HasCopy G₂ F := by
  rcases hc with ⟨f, hf⟩
  exact ⟨⟨f, fun hadj => h (f.map_rel' hadj)⟩, hf⟩

lemma HasCopy.trans {U V W : Type*} {G : SimpleGraph W} {H : SimpleGraph V}
    {F : SimpleGraph U} (h1 : HasCopy G H) (h2 : HasCopy H F) : HasCopy G F := by
  rcases h1 with ⟨f, hf⟩
  rcases h2 with ⟨g, hg⟩
  exact ⟨f.comp g, hf.comp hg⟩

/-- A simple graph equipped with an explicit proper `Bool`-valued 2-coloring. -/
structure BipartiteGraph (V : Type*) where
  graph : SimpleGraph V
  side : V → Bool
  proper : ∀ ⦃u v : V⦄, graph.Adj u v → side u ≠ side v

/-- A bipartite host graph on `Fin n` vertices. -/
abbrev BipartiteHost (n : ℕ) := BipartiteGraph (Fin n)

/-- `H` contains a prescribed copy of a 2-colored graph `F` with orientation `flip : Bool`:
an injective graph homomorphism sending every vertex `v` to side `xor (F.side v) flip` of `H`. -/
def HasPrescribedCopy {V W : Type*} (H : BipartiteGraph W) (F : BipartiteGraph V)
    (flip : Bool) : Prop :=
  ∃ f : F.graph →g H.graph, Function.Injective f ∧ ∀ v : V, H.side (f v) = xor (F.side v) flip

lemma HasPrescribedCopy.hasCopy {V W : Type*} {H : BipartiteGraph W} {F : BipartiteGraph V}
    {flip : Bool} (hc : HasPrescribedCopy H F flip) : HasCopy H.graph F.graph := by
  rcases hc with ⟨f, hf, _⟩
  exact ⟨f, hf⟩

lemma HasPrescribedCopy.mono {V W : Type*} {H₁ H₂ : BipartiteGraph W} {F : BipartiteGraph V}
    {flip : Bool} (hsub : H₁.graph ≤ H₂.graph) (hside : H₁.side = H₂.side)
    (hc : HasPrescribedCopy H₁ F flip) : HasPrescribedCopy H₂ F flip := by
  rcases hc with ⟨f, hf, hcol⟩
  refine ⟨⟨f, fun hadj => hsub (f.map_rel' hadj)⟩, hf, ?_⟩
  intro v
  rw [← hside]
  exact hcol v

/-- Restricting a simple graph `G` to edges crossing a 2-coloring `c : V → Bool`. -/
def cutSubgraph {V : Type*} (G : SimpleGraph V) (c : V → Bool) : BipartiteGraph V where
  graph := {
    Adj := fun u v => G.Adj u v ∧ c u ≠ c v
    symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨G.symm.symm _ _ h1, h2.symm⟩⟩
    loopless := ⟨fun u ⟨h1, _⟩ => G.loopless.irrefl u h1⟩
  }
  side := c
  proper := fun _ _ ⟨_, h2⟩ => h2

lemma cutSubgraph_le {V : Type*} (G : SimpleGraph V) (c : V → Bool) :
    (cutSubgraph G c).graph ≤ G :=
  fun _ _ h => h.1

/-- Every finite simple graph `G` has a bipartite spanning subgraph retaining at least half of
its edges (standard max-cut / probabilistic averaging argument). -/
theorem exists_bipartite_subgraph_half_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    ∃ H : BipartiteGraph V, H.graph ≤ G ∧ edgeCount G ≤ 2 * edgeCount H.graph := by
  classical
  let cutSet : (V → Bool) → Finset (Sym2 V) :=
    fun c => G.edgeFinset.filter (fun e => Sym2.lift ⟨fun u v => c u ≠ c v,
      fun u v => propext ne_comm⟩ e)
  have hcut_eq : ∀ c : V → Bool, edgeCount (cutSubgraph G c).graph = (cutSet c).card := by
    intro c
    rw [edgeCount_eq_card_edgeFinset]
    congr 1
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [cutSet, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet, Sym2.lift_mk]
      rfl
  have hfiber : ∀ e ∈ G.edgeFinset,
      2 * (Finset.univ.filter (fun c : V → Bool => e ∈ cutSet c)).card =
        Fintype.card (V → Bool) := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he)
      let flipU : (V → Bool) → (V → Bool) := fun c w => if w = u then !(c w) else c w
      let S := Finset.univ.filter (fun c : V → Bool => s(u, v) ∈ cutSet c)
      let T := Finset.univ.filter (fun c : V → Bool => s(u, v) ∉ cutSet c)
      have hcard_eq : S.card = T.card := by
        refine Finset.card_bij (fun c _ => flipU c) ?_ ?_ ?_
        · intro c hc
          simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and, cutSet, he,
            Sym2.lift_mk] at hc ⊢
          simp only [flipU, ↓reduceIte, huv.symm]
          cases hcu : c u <;> cases hcv : c v <;> simp_all
        · intro c₁ _ c₂ _ hfeq
          funext w
          have hw := congrFun hfeq w
          by_cases hwu : w = u
          · subst hwu
            simp only [flipU, ↓reduceIte] at hw
            cases hc₁ : c₁ w <;> cases hc₂ : c₂ w <;> simp_all
          · simpa [flipU, hwu] using hw
        · intro c hc
          refine ⟨flipU c, ?_, ?_⟩
          · simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and, cutSet, he,
              Sym2.lift_mk] at hc ⊢
            simp only [flipU, ↓reduceIte, huv.symm]
            cases hcu : c u <;> cases hcv : c v <;> simp_all
          · funext w
            by_cases hwu : w = u
            · subst hwu; simp [flipU]
            · simp [flipU, hwu]
      have hadd := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (V → Bool))) (p := fun c => s(u, v) ∈ cutSet c)
      rw [Finset.card_univ] at hadd
      change S.card + T.card = Fintype.card (V → Bool) at hadd
      change 2 * S.card = Fintype.card (V → Bool)
      omega
  have hsum : 2 * ∑ c : V → Bool, (cutSet c).card =
      Fintype.card (V → Bool) * G.edgeFinset.card := by
    calc
      2 * ∑ c : V → Bool, (cutSet c).card
          = 2 * ∑ c : V → Bool, ∑ e ∈ G.edgeFinset, if e ∈ cutSet c then 1 else 0 := by
              congr 1
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [Finset.sum_boole, Nat.cast_id]
              congr 1
              ext e
              simp [cutSet]
      _ = ∑ e ∈ G.edgeFinset, 2 * (Finset.univ.filter (fun c : V → Bool => e ∈ cutSet c)).card := by
              rw [Finset.sum_comm, Finset.mul_sum]
              refine Finset.sum_congr rfl fun e _ => ?_
              congr 1
              rw [Finset.sum_boole, Nat.cast_id]
      _ = ∑ _e ∈ G.edgeFinset, Fintype.card (V → Bool) :=
              Finset.sum_congr rfl hfiber
      _ = Fintype.card (V → Bool) * G.edgeFinset.card := by
              rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hne : (Finset.univ : Finset (V → Bool)).Nonempty := ⟨fun _ => false, Finset.mem_univ _⟩
  obtain ⟨c₀, _, hc₀⟩ := Finset.exists_max_image Finset.univ (fun c => (cutSet c).card) hne
  have hle_sum : ∑ c : V → Bool, (cutSet c).card ≤ Fintype.card (V → Bool) * (cutSet c₀).card := by
    calc
      ∑ c : V → Bool, (cutSet c).card
          ≤ ∑ _c : V → Bool, (cutSet c₀).card :=
            Finset.sum_le_sum fun c _ => hc₀ c (Finset.mem_univ c)
      _ = Fintype.card (V → Bool) * (cutSet c₀).card := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hpos : 0 < Fintype.card (V → Bool) := Fintype.card_pos_iff.mpr ⟨fun _ => false⟩
  have hbound : G.edgeFinset.card ≤ 2 * (cutSet c₀).card := by
    have hmul : Fintype.card (V → Bool) * G.edgeFinset.card ≤
        Fintype.card (V → Bool) * (2 * (cutSet c₀).card) := by
      calc
        Fintype.card (V → Bool) * G.edgeFinset.card
            = 2 * ∑ c : V → Bool, (cutSet c).card := hsum.symm
        _ ≤ 2 * (Fintype.card (V → Bool) * (cutSet c₀).card) := Nat.mul_le_mul_left 2 hle_sum
        _ = Fintype.card (V → Bool) * (2 * (cutSet c₀).card) := by ring
    exact Nat.le_of_mul_le_mul_left hmul hpos
  refine ⟨cutSubgraph G c₀, cutSubgraph_le G c₀, ?_⟩
  rw [edgeCount_eq_card_edgeFinset, hcut_eq]
  exact hbound

/-! ### Extremal Numbers -/

/-- Extremal number `ex(n, F)`: maximum number of edges in a simple graph on `Fin n`
containing no (not necessarily induced) copy of `F`. -/
noncomputable def ex {V : Type*} (n : ℕ) (F : SimpleGraph V) : ℕ :=
  sSup { m : ℕ | ∃ G : SimpleGraph (Fin n), ¬HasCopy G F ∧ edgeCount G = m }

/-- Prescribed bipartite extremal number: maximum number of edges in a bipartite host on
`Fin n` containing no prescribed copy of `F` with class orientation `flip`. -/
noncomputable def exBipartite {V : Type*} (n : ℕ) (F : BipartiteGraph V) (flip : Bool) : ℕ :=
  sSup { m : ℕ | ∃ H : BipartiteHost n, ¬HasPrescribedCopy H F flip ∧ edgeCount H.graph = m }

lemma ex_bddAbove {V : Type*} (n : ℕ) (F : SimpleGraph V) :
    BddAbove { m : ℕ | ∃ G : SimpleGraph (Fin n), ¬HasCopy G F ∧ edgeCount G = m } := by
  refine ⟨Fintype.card (Sym2 (Fin n)), ?_⟩
  rintro m ⟨G, _, rfl⟩
  exact edgeCount_le_card_sym2 G

lemma exBipartite_bddAbove {V : Type*} (n : ℕ) (F : BipartiteGraph V) (flip : Bool) :
    BddAbove { m : ℕ | ∃ H : BipartiteHost n, ¬HasPrescribedCopy H F flip ∧ edgeCount H.graph = m } := by
  refine ⟨Fintype.card (Sym2 (Fin n)), ?_⟩
  rintro m ⟨H, _, rfl⟩
  exact edgeCount_le_card_sym2 H.graph

lemma edgeCount_le_ex {V : Type*} {n : ℕ} {G : SimpleGraph (Fin n)} {F : SimpleGraph V}
    (h : ¬HasCopy G F) : edgeCount G ≤ ex n F :=
  le_csSup (ex_bddAbove n F) ⟨G, h, rfl⟩

lemma ex_le_of_forall {V : Type*} {n M : ℕ} {F : SimpleGraph V}
    (h : ∀ G : SimpleGraph (Fin n), ¬HasCopy G F → edgeCount G ≤ M) :
    ex n F ≤ M := by
  unfold ex
  by_cases hne : ({ m : ℕ | ∃ G : SimpleGraph (Fin n), ¬HasCopy G F ∧ edgeCount G = m }).Nonempty
  · refine csSup_le hne ?_
    rintro m ⟨G, hG, rfl⟩
    exact h G hG
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
    exact Nat.zero_le M

lemma edgeCount_le_exBipartite {V : Type*} {n : ℕ} {H : BipartiteHost n}
    {F : BipartiteGraph V} {flip : Bool} (h : ¬HasPrescribedCopy H F flip) :
    edgeCount H.graph ≤ exBipartite n F flip :=
  le_csSup (exBipartite_bddAbove n F flip) ⟨H, h, rfl⟩

lemma exBipartite_le_of_forall {V : Type*} {n M : ℕ} {F : BipartiteGraph V} {flip : Bool}
    (h : ∀ H : BipartiteHost n, ¬HasPrescribedCopy H F flip → edgeCount H.graph ≤ M) :
    exBipartite n F flip ≤ M := by
  unfold exBipartite
  by_cases hne : ({ m : ℕ | ∃ H : BipartiteHost n,
      ¬HasPrescribedCopy H F flip ∧ edgeCount H.graph = m }).Nonempty
  · refine csSup_le hne ?_
    rintro m ⟨H, hH, rfl⟩
    exact h H hH
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
    exact Nat.zero_le M

lemma ex_mono_of_hasCopy {V₁ V₂ : Type*} {n : ℕ} {F₁ : SimpleGraph V₁} {F₂ : SimpleGraph V₂}
    (hcopy : HasCopy F₂ F₁) : ex n F₁ ≤ ex n F₂ := by
  refine ex_le_of_forall fun G hG => ?_
  exact edgeCount_le_ex (fun h2 => hG (h2.trans hcopy))

/-- Ordinary extremal numbers are bounded by twice the prescribed bipartite extremal numbers
for either class orientation (`powers.tex`, Section 2.1). -/
theorem ex_le_two_mul_exBipartite {V : Type*} (n : ℕ) (F : BipartiteGraph V) (flip : Bool) :
    ex n F.graph ≤ 2 * exBipartite n F flip := by
  refine ex_le_of_forall fun G hG => ?_
  obtain ⟨H, hle, hhalf⟩ := exists_bipartite_subgraph_half_edges G
  have hH : ¬HasPrescribedCopy H F flip :=
    fun hc => hG (hc.hasCopy.mono hle)
  exact le_trans hhalf (Nat.mul_le_mul_left 2 (edgeCount_le_exBipartite hH))

lemma ex_zero {V : Type*} (F : SimpleGraph V) : ex 0 F = 0 :=
  Nat.eq_zero_of_le_zero <| ex_le_of_forall fun G _ =>
    le_of_eq (edgeCount_eq_zero_of_card_le_one G (by simp))

lemma exBipartite_zero {V : Type*} (F : BipartiteGraph V) (flip : Bool) :
    exBipartite 0 F flip = 0 :=
  Nat.eq_zero_of_le_zero <| exBipartite_le_of_forall fun H _ =>
    le_of_eq (edgeCount_eq_zero_of_card_le_one H.graph (by simp))

/-! ### Rooted Trees, Density, Balance, and Maximum Density -/

/-- A finite rooted tree `(T, R)` with nonempty independent root set `R` and nonempty
interior `I = V(T) \ R` (`powers.tex`, Section 1). -/
structure RootedTree (V : Type*) [Fintype V] [DecidableEq V] where
  tree : SimpleGraph V
  isTree : tree.IsTree
  roots : Finset V
  roots_nonempty : roots.Nonempty
  roots_indep : ∀ ⦃r₁ r₂ : V⦄, r₁ ∈ roots → r₂ ∈ roots → ¬tree.Adj r₁ r₂
  interior_nonempty : (Finset.univ \ roots).Nonempty

namespace RootedTree

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The interior (non-root) vertices `I = V(T) \ R`. -/
def interior (T : RootedTree V) : Finset V :=
  Finset.univ \ T.roots

lemma mem_interior_iff (T : RootedTree V) {v : V} : v ∈ T.interior ↔ v ∉ T.roots := by
  simp [interior]

lemma disjoint_roots_interior (T : RootedTree V) : Disjoint T.roots T.interior := by
  rw [Finset.disjoint_left]
  intro v hv hvi
  exact (T.mem_interior_iff.mp hvi) hv

lemma roots_union_interior (T : RootedTree V) : T.roots ∪ T.interior = Finset.univ := by
  ext v
  simp [interior]

lemma card_roots_add_card_interior (T : RootedTree V) :
    T.roots.card + T.interior.card = Fintype.card V := by
  rw [← Finset.card_union_of_disjoint T.disjoint_roots_interior,
    T.roots_union_interior, Finset.card_univ]

lemma card_roots_pos (T : RootedTree V) : 0 < T.roots.card :=
  Finset.Nonempty.card_pos T.roots_nonempty

lemma card_interior_pos (T : RootedTree V) : 0 < T.interior.card :=
  Finset.Nonempty.card_pos T.interior_nonempty

lemma card_interior_le_edgeCount (T : RootedTree V) : T.interior.card ≤ edgeCount T.tree := by
  have h1 := edgeCount_of_isTree T.isTree
  have h2 := T.card_roots_add_card_interior
  have h3 := T.card_roots_pos
  omega

/-- Every non-root vertex has at least one neighbour in the root set `R`. -/
def EveryNonRootHasRootNeighbour (T : RootedTree V) : Prop :=
  ∀ v ∈ T.interior, ∃ r ∈ T.roots, T.tree.Adj v r

/-- Edges of `T` that meet `U` (have at least one endpoint in `U`). -/
noncomputable def edgesMeeting (T : RootedTree V) (U : Finset V) : Finset (Sym2 V) := by
  classical exact T.tree.edgeFinset.filter (fun e => ∃ v ∈ U, v ∈ e)

/-- Number of edges of `T` meeting `U`. -/
noncomputable def meetCount (T : RootedTree V) (U : Finset V) : ℕ :=
  (T.edgesMeeting U).card

/-- Edges of `T` with both endpoints in `U` or one endpoint in `U` and one in `R`
(`e_U` in `powers.tex`, Section 1.1). -/
noncomputable def edgesOn (T : RootedTree V) (U : Finset V) : Finset (Sym2 V) := by
  classical
  exact T.tree.edgeFinset.filter (fun e =>
    (∀ v ∈ e, v ∈ U) ∨ (∃ u ∈ U, ∃ r ∈ T.roots, e = s(u, r)))

/-- `e_U`: number of edges with both ends in `U` plus edges between `U` and `R`. -/
noncomputable def eCount (T : RootedTree V) (U : Finset V) : ℕ :=
  (T.edgesOn U).card

lemma mem_edgesMeeting_iff (T : RootedTree V) (U : Finset V) (e : Sym2 V) :
    e ∈ T.edgesMeeting U ↔ e ∈ T.tree.edgeSet ∧ ∃ v ∈ U, v ∈ e := by
  classical
  simp [edgesMeeting, SimpleGraph.mem_edgeFinset]

lemma mem_edgesOn_iff_subset_union_roots (T : RootedTree V) (U : Finset V) (e : Sym2 V) :
    e ∈ T.edgesOn U ↔ e ∈ T.tree.edgeSet ∧ ∀ v ∈ e, v ∈ U ∪ T.roots := by
  classical
  simp only [edgesOn, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
  constructor
  · rintro ⟨he, h1 | ⟨u, hu, r, hr, rfl⟩⟩
    · exact ⟨he, fun v hv => Finset.mem_union_left _ (h1 v hv)⟩
    · refine ⟨he, fun v hv => ?_⟩
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact Finset.mem_union_left _ hu
      · exact Finset.mem_union_right _ hr
  · rintro ⟨he, hall⟩
    refine ⟨he, ?_⟩
    induction e using Sym2.ind with
    | _ x y =>
      have hx : x ∈ U ∪ T.roots := hall x (Sym2.mem_mk_left x y)
      have hy : y ∈ U ∪ T.roots := hall y (Sym2.mem_mk_right x y)
      rcases Finset.mem_union.mp hx with hxU | hxR <;>
        rcases Finset.mem_union.mp hy with hyU | hyR
      · left
        intro v hv
        rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption
      · right
        exact ⟨x, hxU, y, hyR, rfl⟩
      · right
        exact ⟨y, hyU, x, hxR, Sym2.eq_swap⟩
      · exfalso
        exact T.roots_indep hxR hyR he

lemma disjoint_edgesOn_edgesMeeting_sdiff (T : RootedTree V) (U : Finset V) :
    Disjoint (T.edgesOn U) (T.edgesMeeting (T.interior \ U)) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  rw [T.mem_edgesOn_iff_subset_union_roots U] at he1
  rw [T.mem_edgesMeeting_iff] at he2
  rcases he2.2 with ⟨v, hv, hve⟩
  have hv1 := he1.2 v hve
  rw [Finset.mem_sdiff, T.mem_interior_iff] at hv
  rcases Finset.mem_union.mp hv1 with hvU | hvR
  · exact hv.2 hvU
  · exact hv.1 hvR

lemma edgesOn_union_edgesMeeting_sdiff (T : RootedTree V) (U : Finset V)
    [Fintype T.tree.edgeSet] :
    T.edgesOn U ∪ T.edgesMeeting (T.interior \ U) = T.tree.edgeFinset := by
  ext e
  simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset,
    T.mem_edgesOn_iff_subset_union_roots U, T.mem_edgesMeeting_iff]
  constructor
  · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
  · intro he
    by_cases hall : ∀ v ∈ e, v ∈ U ∨ v ∈ T.roots
    · exact Or.inl ⟨he, hall⟩
    · push Not at hall
      rcases hall with ⟨v, hve, hvnotU, hvnotR⟩
      exact Or.inr ⟨he, v, Finset.mem_sdiff.mpr ⟨T.mem_interior_iff.mpr hvnotR, hvnotU⟩, hve⟩

/-- Fundamental complement identity: `e_U + #(edges meeting I \ U) = e(T)` for `U ⊆ I`. -/
lemma eCount_add_meetCount_sdiff (T : RootedTree V) (U : Finset V) :
    T.eCount U + T.meetCount (T.interior \ U) = edgeCount T.tree := by
  classical
  rw [eCount, meetCount, edgeCount_eq_card_edgeFinset,
    ← Finset.card_union_of_disjoint (T.disjoint_edgesOn_edgesMeeting_sdiff U),
    T.edgesOn_union_edgesMeeting_sdiff U]

lemma eCount_interior (T : RootedTree V) : T.eCount T.interior = edgeCount T.tree := by
  have h := T.eCount_add_meetCount_sdiff T.interior
  rw [Finset.sdiff_self] at h
  have hm : T.meetCount ∅ = 0 := by
    classical
    simp [meetCount, edgesMeeting]
  omega

lemma eCount_empty (T : RootedTree V) : T.eCount ∅ = 0 := by
  classical
  rw [eCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro e he
  simp only [edgesOn, Finset.mem_filter, Finset.notMem_empty, false_and, exists_false,
    or_false] at he
  induction e using Sym2.ind with
  | _ u v => exact he.2 u (Sym2.mem_mk_left u v)

/-- Density `ρ = e(T) / |I|`. -/
noncomputable def density (T : RootedTree V) : ℝ :=
  (edgeCount T.tree : ℝ) / (T.interior.card : ℝ)

lemma one_le_density (T : RootedTree V) : 1 ≤ T.density := by
  unfold density
  have hpos : (0 : ℝ) < (T.interior.card : ℝ) := Nat.cast_pos.mpr T.card_interior_pos
  rw [one_le_div hpos]
  exact_mod_cast T.card_interior_le_edgeCount

lemma density_pos (T : RootedTree V) : 0 < T.density :=
  lt_of_lt_of_le zero_lt_one T.one_le_density

/-- The pair `(T, R)` is balanced if every `U ⊆ I` meets at least `ρ |U|` edges. -/
def IsBalanced (T : RootedTree V) : Prop :=
  ∀ U ⊆ T.interior, T.density * (U.card : ℝ) ≤ (T.meetCount U : ℝ)

/-- Nonempty subsets of the interior `I`. -/
def nonemptyInteriorSubsets (T : RootedTree V) : Finset (Finset V) :=
  T.interior.powerset.filter Finset.Nonempty

lemma interior_mem_nonemptyInteriorSubsets (T : RootedTree V) :
    T.interior ∈ T.nonemptyInteriorSubsets :=
  Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Subset.rfl, T.interior_nonempty⟩

lemma nonemptyInteriorSubsets_nonempty (T : RootedTree V) :
    T.nonemptyInteriorSubsets.Nonempty :=
  ⟨T.interior, T.interior_mem_nonemptyInteriorSubsets⟩

/-- Maximum density `λ_* = max_{∅ ≠ U ⊆ I} e_U / |U|` (`powers.tex`, Section 1.1). -/
noncomputable def maxDensity (T : RootedTree V) : ℝ :=
  T.nonemptyInteriorSubsets.sup' T.nonemptyInteriorSubsets_nonempty
    (fun U => (T.eCount U : ℝ) / (U.card : ℝ))

lemma le_maxDensity (T : RootedTree V) {U : Finset V} (hU : U ⊆ T.interior)
    (hne : U.Nonempty) : (T.eCount U : ℝ) / (U.card : ℝ) ≤ T.maxDensity :=
  Finset.le_sup' (fun W => (T.eCount W : ℝ) / (W.card : ℝ))
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hU, hne⟩)

lemma maxDensity_le_iff (T : RootedTree V) {x : ℝ} :
    T.maxDensity ≤ x ↔ ∀ U ⊆ T.interior, U.Nonempty → (T.eCount U : ℝ) / (U.card : ℝ) ≤ x := by
  unfold maxDensity
  rw [Finset.sup'_le_iff]
  constructor
  · intro h U hU hne
    exact h U (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hU, hne⟩)
  · intro h U hU
    rw [nonemptyInteriorSubsets, Finset.mem_filter, Finset.mem_powerset] at hU
    exact h U hU.1 hU.2

lemma exists_eq_maxDensity (T : RootedTree V) :
    ∃ U ⊆ T.interior, U.Nonempty ∧ T.maxDensity = (T.eCount U : ℝ) / (U.card : ℝ) := by
  obtain ⟨U, hU, hmax⟩ := Finset.exists_mem_eq_sup' T.nonemptyInteriorSubsets_nonempty
    (fun W => (T.eCount W : ℝ) / (W.card : ℝ))
  rw [nonemptyInteriorSubsets, Finset.mem_filter, Finset.mem_powerset] at hU
  exact ⟨U, hU.1, hU.2, hmax⟩

lemma density_le_maxDensity (T : RootedTree V) : T.density ≤ T.maxDensity := by
  have h := T.le_maxDensity Subset.rfl T.interior_nonempty
  rwa [T.eCount_interior] at h

lemma one_le_maxDensity (T : RootedTree V) : 1 ≤ T.maxDensity :=
  le_trans T.one_le_density T.density_le_maxDensity

lemma maxDensity_pos (T : RootedTree V) : 0 < T.maxDensity :=
  lt_of_lt_of_le zero_lt_one T.one_le_maxDensity

/-- Taking complements shows that balance is equivalent to `λ_* = ρ`
(`powers.tex`, Section 1.1). -/
theorem isBalanced_iff_maxDensity_eq_density (T : RootedTree V) :
    T.IsBalanced ↔ T.maxDensity = T.density := by
  have hIpos : (0 : ℝ) < (T.interior.card : ℝ) := Nat.cast_pos.mpr T.card_interior_pos
  have hle_iff : T.maxDensity ≤ T.density ↔ T.IsBalanced := by
    rw [T.maxDensity_le_iff]
    constructor
    · intro h W hW
      set U := T.interior \ W with hUdef
      have hUsub : U ⊆ T.interior := Finset.sdiff_subset
      have hW_eq : T.interior \ U = W := Finset.sdiff_sdiff_eq_self hW
      have hcard_add : (U.card : ℝ) + (W.card : ℝ) = (T.interior.card : ℝ) := by
        exact_mod_cast Finset.card_sdiff_add_card_eq_card hW
      have hedge_add : (T.eCount U : ℝ) + (T.meetCount W : ℝ) = (edgeCount T.tree : ℝ) := by
        have hcomp := T.eCount_add_meetCount_sdiff U
        rw [hW_eq] at hcomp
        exact_mod_cast hcomp
      by_cases hUne : U.Nonempty
      · have hUpos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hUne.card_pos
        have hle := h U hUsub hUne
        rw [div_le_iff₀ hUpos] at hle
        have hmul : T.density * (T.interior.card : ℝ) = (edgeCount T.tree : ℝ) := by
          unfold density
          field_simp [ne_of_gt hIpos]
        nlinarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hUne
        have hW_eq_I : W = T.interior := by
          rw [← hW_eq, hUne, Finset.sdiff_empty]
        subst hW_eq_I
        have hU0 : T.eCount ∅ = 0 := T.eCount_empty
        rw [hUne, hU0, Nat.cast_zero, zero_add] at hedge_add
        have hmul : T.density * (T.interior.card : ℝ) = (edgeCount T.tree : ℝ) := by
          unfold density
          field_simp [ne_of_gt hIpos]
        linarith
    · intro hbal U hU hne
      have hUpos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
      rw [div_le_iff₀ hUpos]
      set W := T.interior \ U
      have hWsub : W ⊆ T.interior := Finset.sdiff_subset
      have hcard_add : (W.card : ℝ) + (U.card : ℝ) = (T.interior.card : ℝ) := by
        exact_mod_cast Finset.card_sdiff_add_card_eq_card hU
      have hedge_add : (T.eCount U : ℝ) + (T.meetCount W : ℝ) = (edgeCount T.tree : ℝ) := by
        exact_mod_cast T.eCount_add_meetCount_sdiff U
      have hbalW := hbal W hWsub
      have hmul : T.density * (T.interior.card : ℝ) = (edgeCount T.tree : ℝ) := by
        unfold density
        field_simp [ne_of_gt hIpos]
      nlinarith
  constructor
  · intro hbal
    exact le_antisymm (hle_iff.mpr hbal) T.density_le_maxDensity
  · intro heq
    exact hle_iff.mp (le_of_eq heq)

/-! ### Canonical 2-Coloring of Trees and Rooted Tree Powers `T_R^k` -/

/-- Any two proper `Bool`-colorings of a connected graph either agree everywhere or are
exact Boolean complements. In particular, a tree has a unique bipartition up to swapping
the two classes. -/
theorem two_coloring_unique_of_connected {W : Type*} {G : SimpleGraph W} (hG : G.Connected)
    {c₁ c₂ : W → Bool} (h₁ : ∀ ⦃u v⦄, G.Adj u v → c₁ u ≠ c₁ v)
    (h₂ : ∀ ⦃u v⦄, G.Adj u v → c₂ u ≠ c₂ v) :
    (∀ v, c₁ v = c₂ v) ∨ (∀ v, c₁ v = !(c₂ v)) := by
  obtain ⟨u₀⟩ := hG.nonempty
  have hwalk : ∀ {a b : W} (p : G.Walk a b),
      (c₁ a = c₂ a → c₁ b = c₂ b) ∧ (c₁ a = !(c₂ a) → c₁ b = !(c₂ b)) := by
    intro a b p
    induction p with
    | nil => exact ⟨id, id⟩
    | @cons x y z hxy _ ih =>
      have h1 := h₁ hxy
      have h2 := h₂ hxy
      constructor
      · intro heq
        apply ih.1
        cases hc1x : c₁ x <;> cases hc2x : c₂ x <;> cases hc1y : c₁ y <;> cases hc2y : c₂ y <;>
          simp_all
      · intro hne
        apply ih.2
        cases hc1x : c₁ x <;> cases hc2x : c₂ x <;> cases hc1y : c₁ y <;> cases hc2y : c₂ y <;>
          simp_all
  cases h0 : c₁ u₀ <;> cases h0' : c₂ u₀
  · left; intro v; exact (hwalk (hG u₀ v).some).1 (by rw [h0, h0'])
  · right; intro v; exact (hwalk (hG u₀ v).some).2 (by rw [h0, h0']; rfl)
  · right; intro v; exact (hwalk (hG u₀ v).some).2 (by rw [h0, h0']; rfl)
  · left; intro v; exact (hwalk (hG u₀ v).some).1 (by rw [h0, h0'])

/-- A fixed root vertex used to anchor the canonical 2-coloring of `T`. -/
noncomputable def baseRoot (T : RootedTree V) : V :=
  T.roots_nonempty.choose

lemma baseRoot_mem_roots (T : RootedTree V) : T.baseRoot ∈ T.roots :=
  T.roots_nonempty.choose_spec

/-- Canonical proper 2-coloring of `T` given by distance parity from `T.baseRoot`. -/
noncomputable def canonicalSide (T : RootedTree V) (v : V) : Bool :=
  decide (T.tree.dist T.baseRoot v % 2 = 0)

lemma canonicalSide_proper (T : RootedTree V) {u v : V} (hadj : T.tree.Adj u v) :
    T.canonicalSide u ≠ T.canonicalSide v := by
  unfold canonicalSide
  intro heq
  rw [decide_eq_decide] at heq
  rcases T.isTree.dist_eq_dist_add_one_of_adj T.baseRoot hadj with h | h <;>
    · rw [h] at heq; omega

/-- `T` viewed as a 2-colored bipartite graph with its canonical 2-coloring. -/
noncomputable def asBipartite (T : RootedTree V) : BipartiteGraph V where
  graph := T.tree
  side := T.canonicalSide
  proper := fun _ _ hadj => T.canonicalSide_proper hadj

/-- Vertex type of the `k`-th rooted power `T_R^k`: shared roots `Sum.inl r` together with
`k` disjoint copies `Sum.inr (i, u)` of the interior `I`. -/
abbrev TreePowerVertex (T : RootedTree V) (k : ℕ) :=
  { v : V // v ∈ T.roots } ⊕ (Fin k × { v : V // v ∈ T.interior })

/-- Projection from `T_R^k` back to the base tree `T`. -/
def treePowerProj (T : RootedTree V) (k : ℕ) : TreePowerVertex T k → V
  | Sum.inl r => r.1
  | Sum.inr (_, u) => u.1

/-- Underlying simple graph of the `k`-th rooted power `T_R^k`: `k` copies of `T` identifying
corresponding roots in `R` and disjoint on `I`. -/
def treePowerGraph (T : RootedTree V) (k : ℕ) : SimpleGraph (TreePowerVertex T k) where
  Adj a b := match a, b with
    | Sum.inl _, Sum.inl _ => False
    | Sum.inl r, Sum.inr (_, u) => T.tree.Adj r.1 u.1
    | Sum.inr (_, u), Sum.inl r => T.tree.Adj u.1 r.1
    | Sum.inr (i, u), Sum.inr (j, v) => i = j ∧ T.tree.Adj u.1 v.1
  symm := ⟨by
    rintro (r₁ | ⟨i, u⟩) (r₂ | ⟨j, v⟩) h
    · exact h
    · exact T.tree.symm.symm _ _ h
    · exact T.tree.symm.symm _ _ h
    · exact ⟨h.1.symm, T.tree.symm.symm _ _ h.2⟩⟩
  loopless := ⟨by
    rintro (r | ⟨i, u⟩) h
    · exact h
    · exact T.tree.loopless.irrefl u.1 h.2⟩

lemma treePowerGraph_adj_proj (T : RootedTree V) (k : ℕ)
    {a b : TreePowerVertex T k} (hadj : (treePowerGraph T k).Adj a b) :
    T.tree.Adj (treePowerProj T k a) (treePowerProj T k b) := by
  cases a with
  | inl r₁ =>
    cases b with
    | inl r₂ => exact False.elim hadj
    | inr iu => exact hadj
  | inr iu =>
    cases b with
    | inl r₂ => exact hadj
    | inr jv => exact hadj.2

/-- The `k`-th rooted power `T_R^k` equipped with the canonical 2-coloring inherited from `T`
(identical class assignment across all `k` copies). -/
noncomputable def treePower (T : RootedTree V) (k : ℕ) :
    BipartiteGraph (TreePowerVertex T k) where
  graph := treePowerGraph T k
  side := fun x => T.canonicalSide (treePowerProj T k x)
  proper := fun _ _ hadj => T.canonicalSide_proper (T.treePowerGraph_adj_proj k hadj)

/-- Canonical embedding of the `i`-th copy of `T` into `T_R^k`. -/
def copyHom (T : RootedTree V) (k : ℕ) (i : Fin k) : T.tree →g treePowerGraph T k where
  toFun v :=
    if hv : v ∈ T.roots then Sum.inl ⟨v, hv⟩
    else Sum.inr (i, ⟨v, T.mem_interior_iff.mpr hv⟩)
  map_rel' := by
    intro u v hadj
    by_cases hu : u ∈ T.roots <;> by_cases hv : v ∈ T.roots
    · exact False.elim (T.roots_indep hu hv hadj)
    · simpa [hu, hv, treePowerGraph] using hadj
    · simpa [hu, hv, treePowerGraph] using hadj
    · simpa [hu, hv, treePowerGraph] using hadj

lemma copyHom_proj (T : RootedTree V) (k : ℕ) (i : Fin k) (v : V) :
    treePowerProj T k (T.copyHom k i v) = v := by
  by_cases hv : v ∈ T.roots <;> simp [copyHom, treePowerProj, hv]

lemma copyHom_injective (T : RootedTree V) (k : ℕ) (i : Fin k) :
    Function.Injective (T.copyHom k i) := by
  intro u v h
  have := congrArg (treePowerProj T k) h
  simpa [copyHom_proj] using this

lemma copyHom_side (T : RootedTree V) (k : ℕ) (i : Fin k) (v : V) :
    (T.treePower k).side (T.copyHom k i v) = T.canonicalSide v := by
  simp [treePower, copyHom_proj]

lemma copyHom_eq_iff (T : RootedTree V) (k : ℕ) {i j : Fin k} (hij : i ≠ j) (u v : V) :
    T.copyHom k i u = T.copyHom k j v ↔ u = v ∧ u ∈ T.roots := by
  by_cases hu : u ∈ T.roots <;> by_cases hv : v ∈ T.roots
  · simp [copyHom, hu, hv]
  · simp [copyHom, hu, hv]
    intro h
    subst h
    exact hv hu
  · simp [copyHom, hu, hv]
  · simp [copyHom, hu, hv, hij]

end RootedTree

/-! ### Target Theorem Specifications (`powers.tex`, Section 1)

Exact statements of Theorem 1, Theorem 2, and Corollary 3 (both the unconditional integer
`λ_* = q ≥ 2` case via Alon–Rónyai–Szabó norm graphs and the general `λ_*` case
parameterized explicitly by `BukhConlonLowerBound`).
-/

/-- Explicit hypothesis for the Bukh–Conlon lower bound (JEMS 2018, Lemma 1.2) on powers of
balanced rooted trees with density `ρ > 1`. -/
def BukhConlonLowerBound : Prop :=
  ∀ (m : ℕ) (S : RootedTree (Fin m)),
    S.IsBalanced → 1 < S.density →
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      c * (n : ℝ) ^ (2 - 1 / S.density) ≤ (ex n (S.treePower k).graph : ℝ)

/-- Specification of Theorem 1 (`thm:one`): if `(T, R)` is balanced and each non-root has a
root neighbour, then `ex(n, T_R^k) = O_{T,k}(n^{2 - 1/ρ})`, including in bipartite hosts with
either prescribed correspondence of the two classes. -/
def TheoremOneStmt : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : RootedTree V) (k : ℕ),
    1 ≤ k → T.IsBalanced → T.EveryNonRootHasRootNeighbour →
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (ex n (T.treePower k).graph : ℝ) ≤ C * (n : ℝ) ^ (2 - 1 / T.density)) ∧
    (∀ flip : Bool, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (exBipartite n (T.treePower k) flip : ℝ) ≤ C * (n : ℝ) ^ (2 - 1 / T.density))

/-- Specification of Theorem 2 (`thm:max`): if each non-root has a root neighbour, then
`ex(n, T_R^k) = O_{T,k}(n^{2 - 1/λ_*})`, including in bipartite hosts with either prescribed
correspondence of the two classes. -/
def TheoremTwoStmt : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : RootedTree V) (k : ℕ),
    1 ≤ k → T.EveryNonRootHasRootNeighbour →
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (ex n (T.treePower k).graph : ℝ) ≤ C * (n : ℝ) ^ (2 - 1 / T.maxDensity)) ∧
    (∀ flip : Bool, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (exBipartite n (T.treePower k) flip : ℝ) ≤ C * (n : ℝ) ^ (2 - 1 / T.maxDensity))

/-- Specification of Corollary 3 (`cor:sharp`), unconditional integer case: if every non-root
has a root neighbour and `λ_* = q` for an integer `q ≥ 2`, then
`ex(n, T_R^k) = Θ_{T,k}(n^{2 - 1/q})` for every `k > (q - 1)!`. -/
def CorollaryThreeIntStmt : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : RootedTree V) (q k : ℕ),
    T.EveryNonRootHasRootNeighbour →
    2 ≤ q → T.maxDensity = (q : ℝ) → Nat.factorial (q - 1) < k →
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (ex n (T.treePower k).graph : ℝ) ≤ C * (n : ℝ) ^ (2 - 1 / T.maxDensity)) ∧
    (∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      c * (n : ℝ) ^ (2 - 1 / T.maxDensity) ≤ (ex n (T.treePower k).graph : ℝ))

/-- Specification of Corollary 3 (`cor:sharp`), general case conclusion: if every non-root
has a root neighbour, then `ex(n, T_R^k) = Θ_{T,k}(n^{2 - 1/λ_*})` for all sufficiently
large fixed `k`. -/
def CorollaryThreeStmt : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : RootedTree V),
    T.EveryNonRootHasRootNeighbour →
    ∃ k₀ : ℕ, ∀ k ≥ k₀,
      (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
        (ex n (T.treePower k).graph : ℝ) ≤ C * (n : ℝ) ^ (2 - 1 / T.maxDensity)) ∧
      (∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
        c * (n : ℝ) ^ (2 - 1 / T.maxDensity) ≤ (ex n (T.treePower k).graph : ℝ))

/-- Specification of Corollary 3 (`cor:sharp`), conditional on `BukhConlonLowerBound`. -/
def CorollaryThreeConditionalStmt : Prop :=
  BukhConlonLowerBound → CorollaryThreeStmt

/-- Theorem 2 immediately implies Theorem 1 via `isBalanced_iff_maxDensity_eq_density`. -/
theorem theorem_one_of_theorem_two (h2 : TheoremTwoStmt) : TheoremOneStmt := by
  intro V _ _ T k hk hbal hnbr
  have heq : T.maxDensity = T.density := (T.isBalanced_iff_maxDensity_eq_density).mp hbal
  simpa [heq] using h2 T k hk hnbr

end BalancedTreePowers
