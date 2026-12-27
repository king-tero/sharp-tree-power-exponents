import BalancedTreePowers.Defs
import BalancedTreePowers.Prob
import BalancedTreePowers.Numerical
import BalancedTreePowers.Walk
import BalancedTreePowers.SimplexFlow
import BalancedTreePowers.NormGraph
import BalancedTreePowers.Setup
import BalancedTreePowers.LowDensity
import BalancedTreePowers.Scores
import BalancedTreePowers.Comparison
import BalancedTreePowers.Induction
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Option

/-!
# Main Assembly: Theorems 1 & 2 and Corollary 3 (`powers.tex`)

End-to-end `TCB-0` assembly of *One root neighbour suffices for powers of balanced trees*
(`powers.tex`), wiring all 11 verified core modules (`Defs`, `Prob`, `Numerical`, `Walk`,
`SimplexFlow`, `NormGraph`, `Setup`, `LowDensity`, `Scores`, `Comparison`, `Induction`):

* `no_minimal_counterexample_q_eq_2`: rules out minimal counterexamples for `2 ≤ λ < 3`
  via `Setup` + `Scores.ordered_host_and_pendant_in_A` + `Scores.contradiction_q_eq_2`.
* `no_minimal_counterexample_q_ge_3_of_mc`: rules out minimal counterexamples for `3 ≤ λ`
  via `Setup` + `Scores` + `Comparison.lemma_comparison` + `Induction.no_minimal_counterexample_q_ge_3`.
* `no_minimal_counterexample`: rules out minimal counterexamples for every `λ > 1`
  (combining `LowDensity.no_minimal_counterexample_low_density`, `q = 2`, and `q ≥ 3`).
* `theorem_two : TheoremTwoStmt` (Theorem 2 / `thm:max`, unconditional).
* `theorem_one : TheoremOneStmt` (Theorem 1 / `thm:one`, unconditional).
* `corollary_three_int : CorollaryThreeIntStmt` (Corollary 3 / `cor:sharp`, unconditional
  integer `λ_* = q ≥ 2`, `k > (q - 1)!`, using `NormGraph.exists_K_free_graph_dense`).
* `corollary_three_conditional : CorollaryThreeConditionalStmt` (Corollary 3 / `cor:sharp`,
  general `λ_*`, unconditional at `λ_* = 1` via matchings and conditional on
  `BukhConlonLowerBound` for `λ_* > 1`).
-/

namespace BalancedTreePowers

open Finset Filter SimpleGraph

/-! ## Section 1: Reusable Bridges Between `Setup`, `Scores`, `Comparison`, and `Induction` -/

section Bridges

/-- Conditionally flip the class assignment `isA` of a `ConnectedPiece` by `b : Bool`
(`tree`, `isTree`, `r`, `r_pos` remain definitionally identical). -/
def ConnectedPiece.flipABIf {I : Type*} [Fintype I] [DecidableEq I]
    (P : ConnectedPiece I) (b : Bool) : ConnectedPiece I where
  tree := P.tree
  isTree := P.isTree
  r := P.r
  r_pos := P.r_pos
  isA := fun z => xor (P.isA z) b
  proper := fun _ _ h => by
    have hne := P.proper h
    cases hu : P.isA _ <;> cases hv : P.isA _ <;> cases b <;> simp_all

lemma ConnectedPiece.flipABIf_hostSide {I : Type*} [Fintype I] [DecidableEq I]
    (P : ConnectedPiece I) (flip b : Bool) (z : I) :
    xor ((P.flipABIf b).isA z) (xor flip b) = xor (P.isA z) flip := by
  dsimp only [ConnectedPiece.flipABIf]
  cases P.isA z <;> cases flip <;> cases b <;> rfl

lemma ConnectedPiece.flipABIf_walkLaw {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (H : PrunedHost n) (P : ConnectedPiece I) (origin : I) (flip b : Bool) (x : I → Fin n) :
    H.walkLaw (P.flipABIf b) origin (xor flip b) x = H.walkLaw P origin flip x := by
  unfold PrunedHost.walkLaw
  rw [P.flipABIf_hostSide flip b origin]
  rfl

lemma ConnectedPiece.flipABIf_isValidKernels {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
    (H : PrunedHost n) (P : ConnectedPiece I) (flip b : Bool) (K : LabelKernels P n) :
    IsValidKernels H (P.flipABIf b) (xor flip b) K ↔ IsValidKernels H P flip K := by
  unfold IsValidKernels ConnectedPiece.hostSide
  simp only [P.flipABIf_hostSide flip b]
  exact Iff.rfl

lemma ConnectedPiece.flipABIf_jointExpLaw {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
    (H : PrunedHost n) (P : ConnectedPiece I) (origin : I) (flip b : Bool) (K : LabelKernels P n) :
    jointExpLaw H (P.flipABIf b) origin (xor flip b) K = jointExpLaw H P origin flip K := by
  funext ω
  unfold jointExpLaw kernelBind
  rw [P.flipABIf_walkLaw H origin flip b ω.1]
  rfl

/-- Rewrap a `PrunedHost n` with uniform upper degree constants `c_hi'`, `c_G'` without changing
the underlying graph, subgraph, `d`, `c_lo`, `c_edge`, `nu`, `nuClass`, `transP`, or `walkLaw`. -/
def PrunedHost.rewrapUpper {n : ℕ} (H : PrunedHost n) {c_hi' c_G' : ℝ}
    (hc_hi' : 0 < c_hi') (hc_G' : 0 < c_G')
    (hdegH_ub : ∀ v : Fin n, 0 < H.degH v → (H.degH v : ℝ) ≤ c_hi' * H.d)
    (hdegG_ub : ∀ v : Fin n, (H.degG v : ℝ) ≤ c_G' * H.d) : PrunedHost n where
  hostG := H.hostG
  subH := H.subH
  subH_le := H.subH_le
  d := H.d
  c_lo := H.c_lo
  c_hi := c_hi'
  c_edge := H.c_edge
  c_G := c_G'
  n_pos := H.n_pos
  d_pos := H.d_pos
  c_lo_pos := H.c_lo_pos
  c_hi_pos := hc_hi'
  c_edge_pos := H.c_edge_pos
  c_G_pos := hc_G'
  edgeCountH_ge := H.edgeCountH_ge
  degH_bounds := fun v hv => ⟨(H.degH_bounds v hv).1, hdegH_ub v hv⟩
  degG_le := hdegG_ub

/-- Transport a `ScoreSystem H q` across `PrunedHost.rewrapUpper` (all fields are definitionally
identical since `hostG` and `d` are unchanged). -/
def ScoreSystem.rewrapUpper {n q : ℕ} {H : PrunedHost n} (S : ScoreSystem H q)
    {c_hi' c_G' : ℝ} (hc_hi' : 0 < c_hi') (hc_G' : 0 < c_G')
    (hdegH_ub : ∀ v : Fin n, 0 < H.degH v → (H.degH v : ℝ) ≤ c_hi' * H.d)
    (hdegG_ub : ∀ v : Fin n, (H.degG v : ℝ) ≤ c_G' * H.d) :
    ScoreSystem (H.rewrapUpper hc_hi' hc_G' hdegH_ub hdegG_ub) q where
  q_ge_two := S.q_ge_two
  mu := S.mu
  mu_isProb := S.mu_isProb
  mu_support := S.mu_support
  c_unif := S.c_unif
  c_unif_pos := S.c_unif_pos
  W_lower := S.W_lower
  eq_delta := S.eq_delta

lemma PrunedHost.rewrapUpper_nuClass {n : ℕ} (H : PrunedHost n) {c_hi' c_G' : ℝ}
    (hc_hi' : 0 < c_hi') (hc_G' : 0 < c_G')
    (hdegH_ub : ∀ v : Fin n, 0 < H.degH v → (H.degH v : ℝ) ≤ c_hi' * H.d)
    (hdegG_ub : ∀ v : Fin n, (H.degG v : ℝ) ≤ c_G' * H.d) :
    (H.rewrapUpper hc_hi' hc_G' hdegH_ub hdegG_ub).nuClass = H.nuClass := rfl

lemma PrunedHost.rewrapUpper_transP {n : ℕ} (H : PrunedHost n) {c_hi' c_G' : ℝ}
    (hc_hi' : 0 < c_hi') (hc_G' : 0 < c_G')
    (hdegH_ub : ∀ v : Fin n, 0 < H.degH v → (H.degH v : ℝ) ≤ c_hi' * H.d)
    (hdegG_ub : ∀ v : Fin n, (H.degG v : ℝ) ≤ c_G' * H.d) :
    (H.rewrapUpper hc_hi' hc_G' hdegH_ub hdegG_ub).transP = H.transP := rfl

lemma PrunedHost.rewrapUpper_walkLaw {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (H : PrunedHost n) {c_hi' c_G' : ℝ}
    (hc_hi' : 0 < c_hi') (hc_G' : 0 < c_G')
    (hdegH_ub : ∀ v : Fin n, 0 < H.degH v → (H.degH v : ℝ) ≤ c_hi' * H.d)
    (hdegG_ub : ∀ v : Fin n, (H.degG v : ℝ) ≤ c_G' * H.d)
    (P : ConnectedPiece I) (origin : I) (flip : Bool) :
    (H.rewrapUpper hc_hi' hc_G' hdegH_ub hdegG_ub).walkLaw P origin flip =
      H.walkLaw P origin flip := rfl

/-- Build a `CounterexampleSeq mc` from any sequence of spanning subgraphs `H k` sharing
`hostG` and `d` with a subsequence of `seq`, with uniform lower bounds `c_lo_min, c_edge_min`. -/
def counterexampleSeq_of_subHost {lam : ℝ} {mc : MinimalCounterexample lam}
    (seq : CounterexampleSeq mc) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (H : ∀ k, PrunedHost (seq.n (φ k)))
    (hG : ∀ k, (H k).hostG = (seq.H (φ k)).hostG)
    (hd : ∀ k, (H k).d = (seq.H (φ k)).d)
    {c_lo_min c_edge_min : ℝ} (hc_lo_min : 0 < c_lo_min) (hc_edge_min : 0 < c_edge_min)
    (hclo : ∀ k, c_lo_min ≤ (H k).c_lo) (hcedge : ∀ k, c_edge_min ≤ (H k).c_edge) :
    CounterexampleSeq mc :=
  let hdegG_ub : ∀ k (v : Fin (seq.n (φ k))), ((H k).degG v : ℝ) ≤ seq.c_G_ub * (H k).d := by
    intro k v
    have h1 : ((H k).degG v : ℝ) = ((seq.H (φ k)).degG v : ℝ) := by
      unfold PrunedHost.degG; rw [hG k]
    rw [h1, hd k]
    exact le_trans ((seq.H (φ k)).degG_le v)
      (mul_le_mul_of_nonneg_right (seq.c_G_le (φ k)) (le_of_lt (seq.H (φ k)).d_pos))
  let hdegH_ub : ∀ k (v : Fin (seq.n (φ k))), 0 < (H k).degH v →
      ((H k).degH v : ℝ) ≤ seq.c_G_ub * (H k).d := by
    intro k v _
    have hle : (H k).degH v ≤ (H k).degG v := by
      classical
      unfold PrunedHost.degH PrunedHost.degG
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_le_card fun w hw =>
        (SimpleGraph.mem_neighborFinset _ _ _).mpr ((H k).subH_le ((SimpleGraph.mem_neighborFinset _ _ _).mp hw))
    exact le_trans (by exact_mod_cast hle) (hdegG_ub k v)
  let Hw : ∀ k, PrunedHost (seq.n (φ k)) := fun k =>
    (H k).rewrapUpper seq.c_G_ub_pos seq.c_G_ub_pos (hdegH_ub k) (hdegG_ub k)
  { n := fun k => seq.n (φ k)
    H := Hw
    no_copy := fun k => by
      change ¬HasPrescribedCopy (H k).hostG (mc.piece.piecePower mc.k) mc.flip
      rw [hG k]; exact seq.no_copy (φ k)
    c_lo_lb := c_lo_min
    c_hi_ub := seq.c_G_ub
    c_edge_lb := c_edge_min
    c_G_ub := seq.c_G_ub
    c_lo_lb_pos := hc_lo_min
    c_hi_ub_pos := seq.c_G_ub_pos
    c_edge_lb_pos := hc_edge_min
    c_G_ub_pos := seq.c_G_ub_pos
    c_lo_ge := fun k => hclo k
    c_hi_le := fun _ => le_rfl
    c_edge_ge := fun k => hcedge k
    c_G_le := fun _ => le_rfl
    C_sub := seq.C_sub
    C_sub_pos := seq.C_sub_pos
    ratio_sub := fun k T => by
      change (edgeCount ((H k).hostG.graph.induce (T : Set (Fin (seq.n (φ k))))) : ℝ) ≤
        seq.C_sub * (seq.n (φ k) : ℝ) * (H k).d * ((T.card : ℝ) / (seq.n (φ k) : ℝ)) ^ (2 - 1 / lam)
      rw [hG k, hd k]; exact seq.ratio_sub (φ k) T
    d_tendsto := (seq.d_tendsto.comp hφ.tendsto_atTop).congr fun k => (hd k).symm
    p_tendsto := (seq.p_tendsto.comp hφ.tendsto_atTop).congr fun k => by
      dsimp only [Function.comp_def]; unfold PrunedHost.p; change _ = (H k).d / _; rw [hd k]
    M_tendsto := (seq.M_tendsto.comp hφ.tendsto_atTop).congr fun k => by
      dsimp only [Function.comp_def]; unfold PrunedHost.M PrunedHost.p
      change _ = _ * ((H k).d / _) ^ lam; rw [hd k] }

/-- Equivalence between `WalkAndLabelsDistinct` (`Setup.lean`) and `AllDistinct` (`Induction.lean`). -/
lemma walkAndLabelsDistinct_iff_allDistinct {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
    (P : ConnectedPiece I) (x : I → Fin n) (f : ∀ z : I, Fin (P.r z) → Fin n) :
    WalkAndLabelsDistinct P x f ↔ AllDistinct x f := by
  unfold WalkAndLabelsDistinct AllDistinct
  constructor
  · rintro ⟨hx, hfinj, hcross, hxl⟩
    refine ⟨hx, fun z₁ z₂ i₁ i₂ heq => ?_, hxl⟩
    by_cases hz : z₁ = z₂
    · subst hz
      exact ⟨rfl, heq_of_eq (hfinj z₁ heq)⟩
    · exact False.elim (hcross z₁ z₂ i₁ i₂ hz heq)
  · rintro ⟨hx, hlbl, hxl⟩
    refine ⟨hx, fun z i₁ i₂ heq => eq_of_heq (hlbl z z i₁ i₂ heq).2,
      fun z₁ z₂ i₁ i₂ hne heq => hne (hlbl z₁ z₂ i₁ i₂ heq).1, hxl⟩

/-- Every `AllDistinct` outcome on `I` induces `DistinctInnerAndExt` on any `U ⊆ I`. -/
lemma distinctInnerAndExt_of_allDistinct {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
    (P : ConnectedPiece I) (U : Finset I) {x : I → Fin n} {f : AllLabels P n}
    (hd : AllDistinct x f) :
    DistinctInnerAndExt P U (fun z : U => x z.1) (fun z : U => f z.1)
      (fun y : P.boundaryExt U => x y.1) := by
  rcases hd with ⟨hx, hlbl, hxl⟩
  refine ⟨fun z₁ z₂ h => Subtype.ext (hx h),
    ⟨fun z i₁ i₂ h => eq_of_heq (hlbl z.1 z.1 i₁ i₂ h).2,
     fun z₁ z₂ i₁ i₂ hne h => hne (Subtype.ext (hlbl z₁.1 z₂.1 i₁ i₂ h).1),
     fun y₁ y₂ h => Subtype.ext (hx h),
     fun z i y h => (hxl y.1 z.1 i) h.symm⟩,
    fun z₁ z₂ i => hxl z₁.1 z₂.1 i,
    fun z y h => (P.mem_boundaryExt_iff.mp y.2).1 ((hx h) ▸ z.2)⟩

/-- Equality of the three exterior-boundary finset definitions across `Setup`, `Scores`,
and `Induction`. -/
lemma boundaryExt_eq_extNbrs {I : Type*} [Fintype I] [DecidableEq I]
    (P : ConnectedPiece I) (U : Finset I) :
    P.boundaryExt U = extNbrs P U := by
  classical
  ext w
  simp [ConnectedPiece.boundaryExt, extNbrs]

lemma boundaryExt_eq_extBoundary {I : Type} [Fintype I] [DecidableEq I]
    (P : ConnectedPiece I) (U : Finset I) :
    P.boundaryExt U = extBoundary P U := by
  classical
  ext w
  simp [ConnectedPiece.boundaryExt, extBoundary]

/-- Equivalence between `HasTwoExtNbrs` (`Setup.lean`), `(neighborFinset x \ U).card ≥ 2`
(`Scores.lean`), and `(P.nbrs x \ U).card ≥ 2` (`Induction.lean`). -/
lemma hasTwoExtNbrs_iff_card_nbrs_sdiff {I : Type} [Fintype I] [DecidableEq I]
    (P : ConnectedPiece I) (U : Finset I) :
    P.HasTwoExtNbrs U ↔ ∃ x ∈ U, 2 ≤ (P.nbrs x \ U).card := by
  classical
  unfold ConnectedPiece.HasTwoExtNbrs
  refine exists_congr fun x => and_congr Iff.rfl ?_
  have heq : (Finset.univ \ U).filter (fun y => P.tree.Adj x y) = P.nbrs x \ U := by
    ext y
    simp [ConnectedPiece.mem_nbrs_iff, and_comm]
  rw [heq]

lemma hasTwoExtNbrs_iff_card_neighborFinset_sdiff {I : Type} [Fintype I] [DecidableEq I]
    (P : ConnectedPiece I) (U : Finset I) :
    P.HasTwoExtNbrs U ↔ ∃ x ∈ U, 2 ≤ ((by classical exact P.tree.neighborFinset x) \ U).card := by
  classical
  rw [hasTwoExtNbrs_iff_card_nbrs_sdiff]
  refine exists_congr fun x => and_congr Iff.rfl ?_
  have heq : P.nbrs x = (by classical exact P.tree.neighborFinset x) := by
    ext y
    rw [P.mem_nbrs_iff]
    simp [SimpleGraph.mem_neighborFinset]
  rw [heq]

/-- Inner law `μ_in` on `(xU, fU)` for a connected subpiece `U` with valid independent label
kernels `K`: stationary walk on `P.restrictSub U hU` followed by `∏ z ∈ U, K z (x z) (f z)`. -/
noncomputable def innerWalkLabelLaw {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
    (H : PrunedHost n) (P : ConnectedPiece I) (flip : Bool)
    (U : Finset I) (hU : P.IsConnectedSub U) (K : LabelKernels P n)
    (p : (U → Fin n) × (∀ z : U, Fin (P.r z.1) → Fin n)) : ℝ :=
  H.walkLaw (P.restrictSub U hU) ⟨hU.1.choose, hU.1.choose_spec⟩ flip p.1 *
    ∏ z : U, K z.1 (p.1 z) (p.2 z)

lemma innerWalkLabelLaw_isProb {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
    (H : PrunedHost n) (P : ConnectedPiece I) (flip : Bool)
    (U : Finset I) (hU : P.IsConnectedSub U) {K : LabelKernels P n}
    (hK : IsValidKernels H P flip K) :
    IsProb (innerWalkLabelLaw H P flip U hU K) := by
  let u₀ : U := ⟨hU.1.choose, hU.1.choose_spec⟩
  refine ⟨fun p => mul_nonneg (H.walkLaw_nonneg (P.restrictSub U hU) u₀ flip p.1)
    (Finset.prod_nonneg fun z _ => hK.1 z.1 (p.1 z) (p.2 z)), ?_⟩
  unfold innerWalkLabelLaw
  rw [Fintype.sum_prod_type]
  have hrow : ∀ xU : U → Fin n,
      (∑ fU : (∀ z : U, Fin (P.r z.1) → Fin n),
        H.walkLaw (P.restrictSub U hU) u₀ flip xU * ∏ z : U, K z.1 (xU z) (fU z)) =
      H.walkLaw (P.restrictSub U hU) u₀ flip xU := by
    intro xU
    rw [← Finset.mul_sum]
    rcases lt_or_eq_of_le (H.walkLaw_nonneg (P.restrictSub U hU) u₀ flip xU) with hpos | h0
    · have hprop := (H.walkLaw_pos_properties (P.restrictSub U hU) u₀ flip hpos).1
      rw [← Fintype.prod_sum (fun (z : U) (g : Fin (P.r z.1) → Fin n) => K z.1 (xU z) g)]
      have h1 : ∏ z : U, ∑ g, K z.1 (xU z) g = 1 :=
        Finset.prod_eq_one fun z _ => (hK.2 z.1 (xU z) (hprop z).1 (hprop z).2).1.2
      rw [h1, mul_one]
    · rw [← h0, zero_mul]
  change (∑ xU : U → Fin n, ∑ fU : (∀ z : U, Fin (P.r z.1) → Fin n),
      H.walkLaw (P.restrictSub U hU) u₀ flip xU * ∏ z : U, K z.1 (xU z) (fU z)) = 1
  rw [Finset.sum_congr rfl fun xU _ => hrow xU]
  exact (H.walkLaw_isProb (P.restrictSub U hU) u₀ flip).2

lemma innerWalkLabelLaw_marginal {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
    (H : PrunedHost n) (P : ConnectedPiece I) (flip : Bool)
    (U : Finset I) (hU : P.IsConnectedSub U) {K : LabelKernels P n}
    (hK : IsValidKernels H P flip K) (u : U) (a : Fin n) :
    marginal (innerWalkLabelLaw H P flip U hU K) (fun p => p.1 u) a =
      H.nuClass (xor (P.isA u.1) flip) a := by
  classical
  let u₀ : U := ⟨hU.1.choose, hU.1.choose_spec⟩
  unfold marginal innerWalkLabelLaw
  rw [Fintype.sum_prod_type]
  have hrow : ∀ xU : U → Fin n,
      (∑ fU : (∀ z : U, Fin (P.r z.1) → Fin n),
        if xU u = a then
          H.walkLaw (P.restrictSub U hU) u₀ flip xU * ∏ z : U, K z.1 (xU z) (fU z)
        else 0) =
      if xU u = a then H.walkLaw (P.restrictSub U hU) u₀ flip xU else 0 := by
    intro xU
    by_cases hxa : xU u = a
    · simp only [hxa, ↓reduceIte, ← Finset.mul_sum]
      rcases lt_or_eq_of_le (H.walkLaw_nonneg (P.restrictSub U hU) u₀ flip xU) with hpos | h0
      · have hprop := (H.walkLaw_pos_properties (P.restrictSub U hU) u₀ flip hpos).1
        rw [← Fintype.prod_sum (fun (z : U) (g : Fin (P.r z.1) → Fin n) => K z.1 (xU z) g)]
        have h1 : ∏ z : U, ∑ g, K z.1 (xU z) g = 1 :=
          Finset.prod_eq_one fun z _ => (hK.2 z.1 (xU z) (hprop z).1 (hprop z).2).1.2
        rw [h1, mul_one]
      · rw [← h0, zero_mul]
    · simp [hxa]
  trans (∑ xU : U → Fin n, if xU u = a then H.walkLaw (P.restrictSub U hU) u₀ flip xU else 0)
  · refine Finset.sum_congr rfl fun xU _ => ?_
    refine (Finset.sum_congr rfl fun fU _ => ?_).trans (hrow xU)
    dsimp only
    by_cases h : xU u = a
    · exact (ite_eq_left h).trans (ite_eq_left h).symm
    · exact (ite_eq_right h).trans (ite_eq_right h).symm
  have hmarg := congrFun (H.walkLaw_marginal (P.restrictSub U hU) u₀ u flip) a
  unfold marginal at hmarg
  change _ = H.nuClass (xor (P.isA u.1) flip) a at hmarg
  rw [← hmarg]
  refine Finset.sum_congr rfl fun xU _ => by by_cases h : xU u = a <;> simp [h]

/-- Exact `regLaw` marginal of `jointExpLaw H P origin flip K` on `(X_U, F_U, X_{∂U})` for
any connected subset `U ⊆ I` and any valid independent label kernels `K`. -/
theorem marginal_jointExpLaw_eq_regLaw {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
    (H : PrunedHost n) (P : ConnectedPiece I) (origin : I) (flip : Bool)
    (U : Finset I) (hU : P.IsConnectedSub U) {K : LabelKernels P n}
    (hK : IsValidKernels H P flip K) :
    marginal (jointExpLaw H P origin flip K)
      (fun ω => (fun z : U => ω.1 z.1, fun z : U => ω.2 z.1, fun y : P.boundaryExt U => ω.1 y.1)) =
      H.regLaw P U hU (innerWalkLabelLaw H P flip U hU K) := by
  classical
  let u₀ : U := ⟨hU.1.choose, hU.1.choose_spec⟩
  funext ⟨xU, fU, tU⟩
  -- Step 1: Reroot `jointExpLaw` at `u₀.1` and marginalize out labels `f z` for `z ∉ U`.
  have hreroot : jointExpLaw H P origin flip K = jointExpLaw H P u₀.1 flip K := by
    funext ω; exact jointExpLaw_reroot H P origin u₀.1 flip K ω
  rw [hreroot]
  let eF : AllLabels P n ≃ (∀ z : U, Fin (P.r z.1) → Fin n) × (∀ z : ↥(Finset.univ \ U), Fin (P.r z.1) → Fin n) := {
    toFun := fun f => (fun z => f z.1, fun z => f z.1)
    invFun := fun p z =>
      if hz : z ∈ U then p.1 ⟨z, hz⟩ else p.2 ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz⟩⟩
    left_inv := fun f => by funext z; by_cases hz : z ∈ U <;> simp [hz]
    right_inv := fun p => Prod.ext
      (funext fun ⟨z, hz⟩ => by simp [hz])
      (funext fun ⟨z, hz⟩ => by have hnot : z ∉ U := (Finset.mem_sdiff.mp hz).2; simp [hnot])
  }
  have hstep1 : marginal (jointExpLaw H P u₀.1 flip K)
      (fun ω => (fun z : U => ω.1 z.1, fun z : U => ω.2 z.1, fun y : P.boundaryExt U => ω.1 y.1))
      (xU, fU, tU) =
      (∑ x : I → Fin n,
        if (fun z : U => x z.1) = xU ∧ (fun y : P.boundaryExt U => x y.1) = tU then
          H.walkLaw P u₀.1 flip x else 0) * ∏ z : U, K z.1 (xU z) (fU z) := by
    rw [Finset.sum_mul]
    unfold marginal jointExpLaw kernelBind
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hxt : (fun z : U => x z.1) = xU ∧ (fun y : P.boundaryExt U => x y.1) = tU
    · rw [ite_eq_left hxt]
      rw [← Fintype.sum_equiv eF.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
      rw [Finset.sum_eq_single_of_mem fU (Finset.mem_univ fU)]
      · have hprod_split : ∀ fOut : (∀ z : ↥(Finset.univ \ U), Fin (P.r z.1) → Fin n),
            indepLabelLaw K x (eF.symm (fU, fOut)) =
              (∏ z : U, K z.1 (xU z) (fU z)) *
              (∏ z : ↥(Finset.univ \ U), K z.1 (x z.1) (fOut z)) := by
          intro fOut
          unfold indepLabelLaw
          have hsplit_fn : ∀ g : I → ℝ,
              ∏ z : I, g z = (∏ z ∈ U, g z) * ∏ z ∈ Finset.univ \ U, g z := fun g => by
            rw [← Finset.prod_union (Finset.disjoint_sdiff : Disjoint U (Finset.univ \ U))]
            congr 1; ext z; simp
          rw [hsplit_fn (fun z => K z (x z) (eF.symm (fU, fOut) z))]
          congr 1
          · rw [← Finset.prod_attach U]
            refine Finset.prod_congr rfl fun z _ => ?_
            have hx_eq : x z.1 = xU z := congrFun hxt.1 z
            simp [eF, z.2, hx_eq]
          · rw [← Finset.prod_attach (Finset.univ \ U)]
            refine Finset.prod_congr rfl fun z _ => ?_
            have hnot : z.1 ∉ U := (Finset.mem_sdiff.mp z.2).2
            simp [eF, hnot]
        trans (∑ fOut : (∀ z : ↥(Finset.univ \ U), Fin (P.r z.1) → Fin n),
            (H.walkLaw P u₀.1 flip x * ∏ z : U, K z.1 (xU z) (fU z)) *
              ∏ z : ↥(Finset.univ \ U), K z.1 (x z.1) (fOut z))
        · refine Finset.sum_congr rfl fun fOut _ => ?_
          have hfeq : (fun z : U => (eF.symm (fU, fOut)) z.1) = fU := by
            funext z; simp [eF, z.2]
          have htr : ((fun z : U => x z.1), (fun z : U => (eF.symm (fU, fOut)) z.1),
              (fun y : P.boundaryExt U => x y.1)) = (xU, fU, tU) :=
            Prod.ext hxt.1 (Prod.ext hfeq hxt.2)
          exact ((ite_eq_left htr).trans (by rw [hprod_split fOut]; ring))
        rw [← Finset.mul_sum]
        rcases lt_or_eq_of_le (H.walkLaw_nonneg P u₀.1 flip x) with hpos | h0
        · have hprop := (H.walkLaw_pos_properties P u₀.1 flip hpos).1
          rw [← Fintype.prod_sum (fun (z : ↥(Finset.univ \ U)) (g : Fin (P.r z.1) → Fin n) => K z.1 (x z.1) g)]
          have h1 : ∏ z : ↥(Finset.univ \ U), ∑ g, K z.1 (x z.1) g = 1 :=
            Finset.prod_eq_one fun z _ => (hK.2 z.1 (x z.1) (hprop z.1).1 (hprop z.1).2).1.2
          rw [h1, mul_one]
        · rw [← h0, zero_mul, zero_mul]
      · intro fU' _ hfne
        refine Finset.sum_eq_zero fun fOut _ => ?_
        have hfeq : (fun z : U => (eF.symm (fU', fOut)) z.1) = fU' := by
          funext z; simp [eF, z.2]
        have hne : ((fun z : U => x z.1), (fun z : U => (eF.symm (fU', fOut)) z.1),
            (fun y : P.boundaryExt U => x y.1)) ≠ (xU, fU, tU) := by
          intro h
          have h2 : fU' = fU := hfeq ▸ congrArg (fun q => q.2.1) h
          exact hfne h2
        rw [ite_eq_right hne]
    · simp only [hxt, ↓reduceIte, zero_mul]
      refine Finset.sum_eq_zero fun f _ => ?_
      have hne : ((fun z : U => x z.1), (fun z : U => f z.1),
          (fun y : P.boundaryExt U => x y.1)) ≠ (xU, fU, tU) := by
        intro h
        exact hxt ⟨congrArg Prod.fst h, congrArg (fun q => q.2.2) h⟩
      rw [ite_eq_right hne]
  rw [hstep1]
  -- Step 2: Evaluate the walk marginal on `S := U ∪ P.boundaryExt U` via `marginal_walkLaw_ancestorClosed`.
  let S : Finset I := U ∪ P.boundaryExt U
  have ⟨hS_anc, hpar_y⟩ := P.union_boundaryExt_isAncestorClosed hU u₀.2
  let xS : S → Fin n := fun z =>
    if hzU : z.1 ∈ U then xU ⟨z.1, hzU⟩
    else tU ⟨z.1, (Finset.mem_union.mp z.2).resolve_left hzU⟩
  have hS_match : (∑ x : I → Fin n,
      if (fun z : U => x z.1) = xU ∧ (fun y : P.boundaryExt U => x y.1) = tU then
        H.walkLaw P u₀.1 flip x else 0) =
      marginal (H.walkLaw P u₀.1 flip) (fun x : I → Fin n => fun z : S => x z.1) xS := by
    unfold marginal
    refine Finset.sum_congr rfl fun x _ => ?_
    have hiff : ((fun z : U => x z.1) = xU ∧ (fun y : P.boundaryExt U => x y.1) = tU) ↔
        (fun z : S => x z.1) = xS := by
      constructor
      · rintro ⟨hx1, hx2⟩
        funext ⟨z, hz⟩
        by_cases hzU : z ∈ U
        · simp only [xS, hzU, ↓reduceDIte]; exact congrFun hx1 ⟨z, hzU⟩
        · simp only [xS, hzU, ↓reduceDIte]; exact congrFun hx2 ⟨z, (Finset.mem_union.mp hz).resolve_left hzU⟩
      · intro hxS
        refine ⟨funext fun ⟨z, hzU⟩ => ?_, funext fun ⟨y, hyB⟩ => ?_⟩
        · have h := congrFun hxS ⟨z, Finset.mem_union_left _ hzU⟩
          simpa [xS, hzU] using h
        · have hy_notU : y ∉ U := (P.mem_boundaryExt_iff.mp hyB).1
          have h := congrFun hxS ⟨y, Finset.mem_union_right _ hyB⟩
          simpa [xS, hy_notU] using h
    by_cases h1 : (fun z : U => x z.1) = xU ∧ (fun y : P.boundaryExt U => x y.1) = tU
    · simp [h1, hiff.mp h1]
    · simp [h1, mt hiff.mpr h1]
  rw [hS_match, H.marginal_walkLaw_ancestorClosed P u₀.1 flip hS_anc xS]
  unfold PrunedHost.partialWalkWeight PrunedHost.regLaw innerWalkLabelLaw PrunedHost.walkLaw
  dsimp only
  let extX : I → Fin n := fun z => if hz : z ∈ S then xS ⟨z, hz⟩ else ⟨0, H.n_pos⟩
  have hextU : ∀ z : U, extX z.1 = xU z := fun z => by
    have hzS : z.1 ∈ S := Finset.mem_union_left _ z.2
    simp [extX, xS, hzS, z.2]
  have hextB : ∀ y : P.boundaryExt U, extX y.1 = tU y := fun y => by
    have hyS : y.1 ∈ S := Finset.mem_union_right _ y.2
    have hy_notU : y.1 ∉ U := (P.mem_boundaryExt_iff.mp y.2).1
    simp [extX, xS, hyS, hy_notU]
  have hS_er : S.erase u₀.1 = U.erase u₀.1 ∪ P.boundaryExt U := by
    ext z
    simp only [S, Finset.mem_erase, Finset.mem_union]
    constructor
    · rintro ⟨hne, hU' | hB'⟩
      · exact Or.inl ⟨hne, hU'⟩
      · exact Or.inr hB'
    · rintro (⟨hne, hU'⟩ | hB')
      · exact ⟨hne, Or.inl hU'⟩
      · exact ⟨fun h => (P.mem_boundaryExt_iff.mp hB').1 (h ▸ u₀.2), Or.inr hB'⟩
  have hdisj_UB : Disjoint (U.erase u₀.1) (P.boundaryExt U) := by
    rw [Finset.disjoint_left]
    intro z hzU hzB
    exact (P.mem_boundaryExt_iff.mp hzB).1 (Finset.mem_erase.mp hzU).2
  change (H.nuClass (xor (P.isA u₀.1) flip) (extX u₀.1) *
      ∏ z ∈ S.erase u₀.1, H.transP (extX (P.parent u₀.1 z)) (extX z)) *
    ∏ z : U, K z.1 (xU z) (fU z) = _
  rw [hS_er, Finset.prod_union hdisj_UB, hextU u₀]
  have htop_eq : P.topVert u₀.1 hU = u₀ := Subtype.ext (P.topVert_eq_of_mem hU u₀.2)
  have hprodU : ∏ z ∈ U.erase u₀.1, H.transP (extX (P.parent u₀.1 z)) (extX z) =
      ∏ z ∈ Finset.univ.erase u₀, H.transP (xU ((P.restrictSub U hU).parent u₀ z)) (xU z) := by
    refine Finset.prod_bij (fun z hz => (⟨z, (Finset.mem_erase.mp hz).2⟩ : U))
      (fun z hz => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hz).1 (congrArg Subtype.val h),
        Finset.mem_univ _⟩)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun z hz => ⟨z.1, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hz).1 (Subtype.ext h), z.2⟩,
        Subtype.ext rfl⟩)
      (fun z hz => ?_)
    have hzU : z ∈ U := (Finset.mem_erase.mp hz).2
    have hzne : (⟨z, hzU⟩ : U) ≠ P.topVert u₀.1 hU := by
      rw [htop_eq]
      exact fun h => (Finset.mem_erase.mp hz).1 (congrArg Subtype.val h)
    have hpar_eq : ((P.restrictSub U hU).parent u₀ ⟨z, hzU⟩).1 = P.parent u₀.1 z := by
      have h1 := P.restrictSub_parent_eq u₀.1 hU hzne
      rwa [htop_eq] at h1
    rw [hextU ⟨z, hzU⟩, ← hpar_eq, hextU ((P.restrictSub U hU).parent u₀ ⟨z, hzU⟩)]
  have hprodB : ∏ z ∈ P.boundaryExt U, H.transP (extX (P.parent u₀.1 z)) (extX z) =
      ∏ y : P.boundaryExt U, H.transP (xU (P.boundaryNbr hU y)) (tU y) := by
    rw [← Finset.prod_attach (P.boundaryExt U)]
    refine Finset.prod_congr rfl fun y _ => ?_
    rw [hpar_y y, hextU (P.boundaryNbr hU y), hextB y]
  rw [hprodU, hprodB]
  change (H.nuClass (xor (P.isA u₀.1) flip) (xU u₀) *
      ((∏ z ∈ Finset.univ.erase u₀, H.transP (xU ((P.restrictSub U hU).parent u₀ z)) (xU z)) *
        ∏ y : P.boundaryExt U, H.transP (xU (P.boundaryNbr hU y)) (tU y))) *
    ∏ z : U, K z.1 (xU z) (fU z) =
    (H.nuClass (xor (P.isA u₀.1) flip) (xU u₀) *
        ∏ z ∈ Finset.univ.erase u₀, H.transP (xU ((P.restrictSub U hU).parent u₀ z)) (xU z)) *
      (∏ z : U, K z.1 (xU z) (fU z)) *
    ∏ y : P.boundaryExt U, H.transP (xU (P.boundaryNbr hU y)) (tU y)
  ring

/-- Master registration bridge: given any `CounterexampleSeq mc` and any `ProbSeq` projecting via
`π` onto `jointExpLaw K` (with valid kernels `K`), every connected component `V` on which all
positions are `IsDiffuse` given `(F_V, X_{∂V})` on a positive `AllDistinct` event has a fork
`x ∈ V` with at least two neighbours outside `V`. -/
theorem registration_of_jointExpLaw_diffuse {lam : ℝ} {mc : MinimalCounterexample lam}
    (seq : CounterexampleSeq mc) (origin : Fin mc.m)
    (K : ∀ j, LabelKernels mc.piece (seq.n j))
    (hK : ∀ j, IsValidKernels (seq.H j) mc.piece mc.flip (K j))
    (Ω : ProbSeq)
    (π : ∀ j, Ω.Ω j → (Fin mc.m → Fin (seq.n j)) × AllLabels mc.piece (seq.n j))
    (hmarg : ∀ j, marginal (Ω.law j) (π j) =
      jointExpLaw (seq.H j) mc.piece origin mc.flip (K j))
    {V : Finset (Fin mc.m)} (hV : mc.piece.IsConnectedSub V)
    {E : ∀ j, Ω.Ω j → Prop} (hE_pos : PositiveEvent Ω E)
    (hE_dist : ∀ j ω, E j ω → AllDistinct (π j ω).1 (π j ω).2)
    (hE_diff : ∀ z : V, IsDiffuse Ω E (fun j ω => (π j ω).1 z.1)
      (fun j ω => (fun w : V => (π j ω).2 w.1, fun y : mc.piece.boundaryExt V => (π j ω).1 y.1))) :
    mc.piece.HasTwoExtNbrs V := by
  -- Restrict `E` to `E_pos := E ∧ 0 < jointExpLaw (π ω)` (same probability!).
  let E' : ∀ j, Ω.Ω j → Prop := fun j ω =>
    E j ω ∧ 0 < jointExpLaw (seq.H j) mc.piece origin mc.flip (K j) (π j ω)
  have hE'_prob : ∀ j, prob (Ω.law j) (E' j) = prob (Ω.law j) (E j) := by
    intro j
    have hzero : prob (Ω.law j) (fun ω => E j ω ∧ ¬(0 < jointExpLaw (seq.H j) mc.piece origin mc.flip (K j) (π j ω))) = 0 := by
      have hle : prob (Ω.law j) (fun ω => E j ω ∧ ¬(0 < jointExpLaw (seq.H j) mc.piece origin mc.flip (K j) (π j ω))) ≤
          prob (Ω.law j) (fun ω => jointExpLaw (seq.H j) mc.piece origin mc.flip (K j) (π j ω) = 0) :=
        prob_mono (Ω.isProb j).1 fun ω ⟨_, hnot⟩ =>
          le_antisymm (not_lt.mp hnot)
            ((jointExpLaw_isProb (seq.H j) mc.piece origin mc.flip (hK j)).1 (π j ω))
      have hcomp : prob (Ω.law j) (fun ω => jointExpLaw (seq.H j) mc.piece origin mc.flip (K j) (π j ω) = 0) =
          prob (jointExpLaw (seq.H j) mc.piece origin mc.flip (K j))
            (fun y => jointExpLaw (seq.H j) mc.piece origin mc.flip (K j) y = 0) := by
        rw [prob_comp_eq_prob_marginal (Ω.law j) (π j)
          (fun y => jointExpLaw (seq.H j) mc.piece origin mc.flip (K j) y = 0), hmarg j]
      have h0 : prob (jointExpLaw (seq.H j) mc.piece origin mc.flip (K j))
          (fun y => jointExpLaw (seq.H j) mc.piece origin mc.flip (K j) y = 0) = 0 := by
        classical
        unfold prob
        refine Finset.sum_eq_zero fun y _ => by split_ifs with h <;> simp [h]
      have hnn := prob_nonneg (Ω.isProb j).1
        (fun ω => E j ω ∧ ¬(0 < jointExpLaw (seq.H j) mc.piece origin mc.flip (K j) (π j ω)))
      linarith
    have hadd := prob_add_prob_and_not (Ω.law j) (E j)
      (fun ω => 0 < jointExpLaw (seq.H j) mc.piece origin mc.flip (K j) (π j ω))
    linarith
  have hE'_pos : PositiveEvent Ω E' := by
    rcases hE_pos with ⟨ε, hε, hge⟩
    exact ⟨ε, hε, fun j => by rw [hE'_prob j]; exact hge j⟩
  have hE'_diff : ∀ z : V, IsDiffuse Ω E' (fun j ω => (π j ω).1 z.1)
      (fun j ω => (fun w : V => (π j ω).2 w.1, fun y : mc.piece.boundaryExt V => (π j ω).1 y.1)) :=
    fun z => (hE_diff z).mono_event fun _ _ h => h.1
  let projV : ∀ j, ((Fin mc.m → Fin (seq.n j)) × AllLabels mc.piece (seq.n j)) →
      (V → Fin (seq.n j)) × (∀ z : V, Fin (mc.piece.r z.1) → Fin (seq.n j)) ×
      (mc.piece.boundaryExt V → Fin (seq.n j)) :=
    fun _ p => (fun z : V => p.1 z.1, fun z : V => p.2 z.1, fun y : mc.piece.boundaryExt V => p.1 y.1)
  have hmargV : ∀ j,
      marginal (Ω.law j) (fun ω => projV j (π j ω)) =
        (seq.H j).regLaw mc.piece V hV (innerWalkLabelLaw (seq.H j) mc.piece mc.flip V hV (K j)) := by
    intro j
    funext q
    rw [marginal_comp_eq_sum (Ω.law j) (π j) (projV j) q, hmarg j,
      ← marginal_jointExpLaw_eq_regLaw (seq.H j) mc.piece origin mc.flip V hV (hK j)]
    classical
    unfold marginal
    refine Finset.sum_congr rfl fun p _ => by
      dsimp only [projV]
      by_cases h : (fun z : V => p.1 z.1, fun z : V => p.2 z.1, fun y : mc.piece.boundaryExt V => p.1 y.1) = q <;>
        simp [h]
  refine registration_of_diffuse_component seq hV Ω
    (fun j ω z => (π j ω).1 z.1) (fun j ω z => (π j ω).2 z.1) (fun j ω y => (π j ω).1 y.1)
    (fun j => innerWalkLabelLaw (seq.H j) mc.piece mc.flip V hV (K j))
    (fun j => innerWalkLabelLaw_isProb (seq.H j) mc.piece mc.flip V hV (hK j))
    zero_lt_one
    (fun j u a => by rw [one_mul]; exact le_of_eq (innerWalkLabelLaw_marginal (seq.H j) mc.piece mc.flip V hV (hK j) u a))
    hmargV hE'_pos
    (fun j ω hω => distinctInnerAndExt_of_allDistinct mc.piece V (hE_dist j ω hω.1))
    (fun j ω hω => ?_) hE'_diff
  have hpos_j := hω.2
  unfold jointExpLaw kernelBind at hpos_j
  have hwalk_pos : 0 < (seq.H j).walkLaw mc.piece origin mc.flip (π j ω).1 := by
    by_contra h0
    have heq0 : (seq.H j).walkLaw mc.piece origin mc.flip (π j ω).1 = 0 :=
      le_antisymm (not_lt.mp h0) ((seq.H j).walkLaw_nonneg _ _ _ _)
    rw [heq0, zero_mul] at hpos_j; exact lt_irrefl 0 hpos_j
  have hlbl_pos : 0 < indepLabelLaw (K j) (π j ω).1 (π j ω).2 := by
    by_contra h0
    have heq0 : indepLabelLaw (K j) (π j ω).1 (π j ω).2 = 0 :=
      le_antisymm (not_lt.mp h0) (indepLabelLaw_nonneg (hK j).1 _ _)
    rw [heq0, mul_zero] at hpos_j; exact lt_irrefl 0 hpos_j
  have hwalk_prop := (seq.H j).walkLaw_pos_properties mc.piece origin mc.flip hwalk_pos
  refine isRealisation_of_distinct_adj (seq.H j).hostG mc.piece V hV mc.flip
    (distinctInnerAndExt_of_allDistinct mc.piece V (hE_dist j ω hω.1))
    (fun z => (hwalk_prop.1 z.1).2)
    (fun z₁ z₂ hadj => (seq.H j).subH_le (hwalk_prop.2 z₁.1 z₂.1 hadj))
    (fun z i => ?_)
    (fun y => (seq.H j).subH_le (hwalk_prop.2 _ y.1 (mc.piece.boundaryNbr_adj hV y)))
  have hKz_pos : 0 < K j z.1 ((π j ω).1 z.1) ((π j ω).2 z.1) := by
    by_contra h0
    have heq0 : K j z.1 ((π j ω).1 z.1) ((π j ω).2 z.1) = 0 :=
      le_antisymm (not_lt.mp h0) ((hK j).1 z.1 _ _)
    have hp0 : indepLabelLaw (K j) (π j ω).1 (π j ω).2 = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ z.1) heq0
    linarith
  exact (hK j).2 z.1 ((π j ω).1 z.1) (hwalk_prop.1 z.1).1 (hwalk_prop.1 z.1).2 |>.2 _ hKz_pos i

/-- General collision bound: along a `CounterexampleSeq mc` with global `G`-degree lower bound
`2 * q ≤ c_G_lo * d`, ANY valid `LabelKernels K` whose same-position repetition probability
is `≤ C_self / d` has `prob (jointExpLaw K) (¬AllDistinct) → 0`. -/
theorem tendsto_not_allDistinct_of_self_coll {lam : ℝ} {mc : MinimalCounterexample lam}
    (seq : CounterexampleSeq mc) (origin : Fin mc.m)
    {c_G_lo : ℝ} (hc_G_lo : 0 < c_G_lo)
    (hdegG_lo : ∀ j (v : Fin (seq.n j)), c_G_lo * (seq.H j).d ≤ ((seq.H j).degG v : ℝ))
    (K : ∀ j, LabelKernels mc.piece (seq.n j))
    (hK_valid : ∀ j, IsValidKernels (seq.H j) mc.piece mc.flip (K j))
    {C_self : ℝ} (_hC_self : 0 ≤ C_self)
    (hself : ∀ j z (x : Fin (seq.n j)), 0 < (seq.H j).degH x →
      (seq.H j).hostG.side x = mc.piece.hostSide mc.flip z →
      prob (K j z x) (fun f => ¬Function.Injective f) ≤ C_self / (seq.H j).d) :
    Tendsto (fun j =>
      prob (jointExpLaw (seq.H j) mc.piece origin mc.flip (K j)) (fun ω => ¬AllDistinct ω.1 ω.2))
      atTop (nhds 0) := by
  classical
  let r_max : ℕ := Finset.univ.sup mc.piece.r
  obtain ⟨j_d, hj_d⟩ := Filter.eventually_atTop.mp
    (Filter.tendsto_atTop.mp seq.d_tendsto ((r_max : ℝ) / c_G_lo + 1))
  let φ : ℕ → ℕ := fun j => j + j_d
  have hφ_mono : StrictMono φ := fun a b h => Nat.add_lt_add_right h j_d
  -- At every `j ≥ j_d`, every vertex `x` has `degG x ≥ r z`, so an injective `G`-neighbour list exists!
  have hex_list : ∀ j (z : Fin mc.m) (x : Fin (seq.n (φ j))),
      ∃ g : Fin (mc.piece.r z) → Fin (seq.n (φ j)), IsNbrList (seq.H (φ j)).hostG.graph x g := by
    intro j z x
    have hdeg_ge : (mc.piece.r z : ℝ) ≤ ((seq.H (φ j)).degG x : ℝ) := by
      have hrz : (mc.piece.r z : ℝ) ≤ (r_max : ℝ) := by
        exact_mod_cast (Finset.le_sup (f := mc.piece.r) (Finset.mem_univ z))
      have hd1 := hj_d (φ j) (Nat.le_add_left j_d j)
      have hmul : (r_max : ℝ) ≤ c_G_lo * (seq.H (φ j)).d := by
        have h1 : (r_max : ℝ) / c_G_lo ≤ (seq.H (φ j)).d := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hc_G_lo)
        rwa [mul_div_cancel₀ _ (ne_of_gt hc_G_lo)] at h2
      exact le_trans hrz (le_trans hmul (hdegG_lo (φ j) x))
    have hdeg_nat : mc.piece.r z ≤ ((seq.H (φ j)).hostG.graph.neighborFinset x).card := by
      have hnat : mc.piece.r z ≤ (seq.H (φ j)).degG x := by exact_mod_cast hdeg_ge
      unfold PrunedHost.degG at hnat
      rwa [SimpleGraph.card_neighborFinset_eq_degree]
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hdeg_nat
    let eS : Fin (mc.piece.r z) ≃ S := (Fintype.equivFinOfCardEq (by simp [hS_card])).symm
    refine ⟨fun i => (eS i).1, fun i₁ i₂ heq => eS.injective (Subtype.ext heq), fun i => ?_⟩
    exact (SimpleGraph.mem_neighborFinset _ _ _).mp (hS_sub (eS i).2)
  -- Redirect non-injective mass of `K` onto the fixed injective list `g₀` to get `K_inj`.
  let K_inj : ∀ j (z : Fin mc.m), Fin (seq.n (φ j)) →
      (Fin (mc.piece.r z) → Fin (seq.n (φ j))) → ℝ := fun j z x f =>
    if hx : 0 < (seq.H (φ j)).degH x ∧ (seq.H (φ j)).hostG.side x = mc.piece.hostSide mc.flip z then
      let g₀ := (hex_list j z x).choose
      let p_rep := prob (K (φ j) z x) (fun g => ¬Function.Injective g)
      (if Function.Injective f then K (φ j) z x f else 0) + (if f = g₀ then p_rep else 0)
    else
      if f = (hex_list j z x).choose then 1 else 0
  have hKinj_prob : ∀ j z x, IsProb (K_inj j z x) := by
    intro j z x
    by_cases hx : 0 < (seq.H (φ j)).degH x ∧ (seq.H (φ j)).hostG.side x = mc.piece.hostSide mc.flip z
    · have hKp := ((hK_valid (φ j)).2 z x hx.1 hx.2).1
      refine ⟨fun f => ?_, ?_⟩
      · dsimp only [K_inj]
        rw [dite_eq_left hx]
        have h1 : 0 ≤ if Function.Injective f then K (φ j) z x f else 0 := by
          split_ifs; exact hKp.1 f; exact le_rfl
        have h2 : 0 ≤ if f = (hex_list j z x).choose then
            prob (K (φ j) z x) (fun g => ¬Function.Injective g) else 0 := by
          split_ifs; exact prob_nonneg hKp.1 _; exact le_rfl
        linarith
      · dsimp only [K_inj]
        simp_rw [dite_eq_left hx]
        rw [Finset.sum_add_distrib]
        have hsum2 : (∑ f : Fin (mc.piece.r z) → Fin (seq.n (φ j)),
            if f = (hex_list j z x).choose then
              prob (K (φ j) z x) (fun g => ¬Function.Injective g) else 0) =
            prob (K (φ j) z x) (fun g => ¬Function.Injective g) := by simp
        rw [hsum2]
        have hsum1 : (∑ f : Fin (mc.piece.r z) → Fin (seq.n (φ j)),
            if Function.Injective f then K (φ j) z x f else 0) =
            prob (K (φ j) z x) Function.Injective := by
          unfold prob
          refine Finset.sum_congr rfl fun f _ => by by_cases h : Function.Injective f <;> simp [h]
        rw [hsum1]
        have hadd := prob_add_prob_and_not (K (φ j) z x) (fun _ => True) Function.Injective
        have ht1 : prob (K (φ j) z x) (fun f => True ∧ Function.Injective f) =
            prob (K (φ j) z x) Function.Injective := prob_congr (fun _ => rfl) fun _ => by simp
        have ht2 : prob (K (φ j) z x) (fun f => True ∧ ¬Function.Injective f) =
            prob (K (φ j) z x) (fun f => ¬Function.Injective f) :=
          prob_congr (fun _ => rfl) fun _ => by simp
        rw [ht1, ht2, prob_true, hKp.2] at hadd
        exact hadd
    · refine ⟨fun f => by dsimp only [K_inj]; rw [dite_eq_right hx]; split_ifs <;> positivity, ?_⟩
      dsimp only [K_inj]
      simp_rw [dite_eq_right hx]
      simp
  have hKinj_supp : ∀ j z x g, 0 < K_inj j z x g → IsNbrList (seq.H (φ j)).hostG.graph x g := by
    intro j z x g hg
    by_cases hx : 0 < (seq.H (φ j)).degH x ∧ (seq.H (φ j)).hostG.side x = mc.piece.hostSide mc.flip z
    · dsimp only [K_inj] at hg
      rw [dite_eq_left hx] at hg
      by_cases hgg : g = (hex_list j z x).choose
      · rw [hgg]; exact (hex_list j z x).choose_spec
      · simp only [hgg, ↓reduceIte, add_zero] at hg
        by_cases hinj : Function.Injective g
        · simp only [hinj, ↓reduceIte] at hg
          exact ⟨hinj, ((hK_valid (φ j)).2 z x hx.1 hx.2).2 g hg⟩
        · simp [hinj] at hg
    · dsimp only [K_inj] at hg
      rw [dite_eq_right hx] at hg
      by_cases hgg : g = (hex_list j z x).choose
      · rw [hgg]; exact (hex_list j z x).choose_spec
      · simp [hgg] at hg
  have hdom : ∀ j z (x : Fin (seq.n (φ j))) (f : Fin (mc.piece.r z) → Fin (seq.n (φ j))),
      0 < (seq.H (φ j)).degH x →
      (seq.H (φ j)).hostG.side x = mc.piece.hostSide mc.flip z →
      Function.Injective f → K (φ j) z x f ≤ K_inj j z x f := by
    intro j z x f hxdeg hxside hinj
    have hx : 0 < (seq.H (φ j)).degH x ∧ (seq.H (φ j)).hostG.side x = mc.piece.hostSide mc.flip z :=
      ⟨hxdeg, hxside⟩
    dsimp only [K_inj]
    rw [dite_eq_left hx, ite_eq_left hinj]
    have hnn : 0 ≤ if f = (hex_list j z x).choose then
        prob (K (φ j) z x) (fun g => ¬Function.Injective g) else 0 := by
      split_ifs; exact prob_nonneg ((hK_valid (φ j)).1 z x) _; exact le_rfl
    linarith
  have htend_inj : Tendsto (fun j =>
      prob (kernelBind ((seq.H (φ j)).walkLaw mc.piece origin mc.flip) (indepLabelLaw (K_inj j)))
        (fun ω => ¬WalkAndLabelsDistinct mc.piece ω.1 ω.2)) atTop (nhds 0) :=
    (seq.subseq hφ_mono).tendsto_walk_and_labels_not_distinct_zero origin K_inj hKinj_prob hKinj_supp
  -- Now bound `prob (jointExpLaw (φ j)) (¬AllDistinct) ≤ prob (K_inj) (¬WalkAndLabelsDistinct) + mc.m * C_self / d`.
  have hbound_shift : ∀ j,
      prob (jointExpLaw (seq.H (φ j)) mc.piece origin mc.flip (K (φ j))) (fun ω => ¬AllDistinct ω.1 ω.2) ≤
        prob (kernelBind ((seq.H (φ j)).walkLaw mc.piece origin mc.flip) (indepLabelLaw (K_inj j)))
          (fun ω => ¬WalkAndLabelsDistinct mc.piece ω.1 ω.2) +
        (mc.m : ℝ) * (C_self / (seq.H (φ j)).d) := by
    intro j
    let law := jointExpLaw (seq.H (φ j)) mc.piece origin mc.flip (K (φ j))
    have hlaw_p := jointExpLaw_isProb (seq.H (φ j)) mc.piece origin mc.flip (hK_valid (φ j))
    have hsplit : prob law (fun ω => ¬AllDistinct ω.1 ω.2) ≤
        prob law (fun ω => ¬AllDistinct ω.1 ω.2 ∧ ∀ z, Function.Injective (ω.2 z)) +
        prob law (fun ω => ∃ z : Fin mc.m, ¬Function.Injective (ω.2 z)) := by
      refine le_trans (prob_mono hlaw_p.1 fun ω h => ?_) (prob_or_le hlaw_p.1 _ _)
      by_cases hall : ∀ z, Function.Injective (ω.2 z)
      · exact Or.inl ⟨h, hall⟩
      · push Not at hall; exact Or.inr hall
    have h1 : prob law (fun ω => ¬AllDistinct ω.1 ω.2 ∧ ∀ z, Function.Injective (ω.2 z)) ≤
        prob (kernelBind ((seq.H (φ j)).walkLaw mc.piece origin mc.flip) (indepLabelLaw (K_inj j)))
          (fun ω => ¬WalkAndLabelsDistinct mc.piece ω.1 ω.2) := by
      unfold prob
      refine Finset.sum_le_sum fun ω _ => ?_
      by_cases hL : ¬AllDistinct ω.1 ω.2 ∧ ∀ z, Function.Injective (ω.2 z)
      · have hR : ¬WalkAndLabelsDistinct mc.piece ω.1 ω.2 := by
          rw [walkAndLabelsDistinct_iff_allDistinct]; exact hL.1
        rw [ite_eq_left hL, ite_eq_left hR]
        unfold law jointExpLaw kernelBind
        rcases lt_or_eq_of_le ((seq.H (φ j)).walkLaw_nonneg mc.piece origin mc.flip ω.1) with hwp | hw0
        · have hprop := ((seq.H (φ j)).walkLaw_pos_properties mc.piece origin mc.flip hwp).1
          refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hwp)
          unfold indepLabelLaw
          exact finset_prod_le_prod Finset.univ
            (fun z _ => (hK_valid (φ j)).1 z (ω.1 z) (ω.2 z))
            (fun z _ => hdom j z (ω.1 z) (ω.2 z) (hprop z).1 (hprop z).2 (hL.2 z))
        · rw [← hw0, zero_mul, zero_mul]
      · rw [ite_eq_right hL]
        by_cases hR : ¬WalkAndLabelsDistinct mc.piece ω.1 ω.2
        · rw [ite_eq_left hR]
          exact mul_nonneg ((seq.H (φ j)).walkLaw_nonneg _ _ _ _)
            (indepLabelLaw_nonneg (fun z x g => (hKinj_prob j z x).1 g) _ _)
        · rw [ite_eq_right hR]
    have h2 : prob law (fun ω => ∃ z : Fin mc.m, ¬Function.Injective (ω.2 z)) ≤
        (mc.m : ℝ) * (C_self / (seq.H (φ j)).d) := by
      have hunion := prob_exists_finset_le hlaw_p.1 (Finset.univ : Finset (Fin mc.m))
        (fun z ω => ¬Function.Injective (ω.2 z))
      have hconv : prob law (fun ω => ∃ z : Fin mc.m, ¬Function.Injective (ω.2 z)) =
          prob law (fun ω => ∃ z ∈ (Finset.univ : Finset (Fin mc.m)), ¬Function.Injective (ω.2 z)) :=
        prob_congr (fun _ => rfl) fun _ => by simp
      rw [hconv]
      refine le_trans hunion ?_
      calc
        ∑ z : Fin mc.m, prob law (fun ω => ¬Function.Injective (ω.2 z))
            ≤ ∑ _z : Fin mc.m, (C_self / (seq.H (φ j)).d) := by
              refine Finset.sum_le_sum fun z _ => ?_
              unfold prob law jointExpLaw kernelBind
              rw [Fintype.sum_prod_type]
              have hrow : ∀ x : Fin mc.m → Fin (seq.n (φ j)),
                  (∑ f : AllLabels mc.piece (seq.n (φ j)),
                    if ¬Function.Injective (f z) then
                      (seq.H (φ j)).walkLaw mc.piece origin mc.flip x * indepLabelLaw (K (φ j)) x f
                    else 0) ≤
                  (seq.H (φ j)).walkLaw mc.piece origin mc.flip x * (C_self / (seq.H (φ j)).d) := by
                intro x
                rcases lt_or_eq_of_le ((seq.H (φ j)).walkLaw_nonneg mc.piece origin mc.flip x) with hwp | hw0
                · have hprop := ((seq.H (φ j)).walkLaw_pos_properties mc.piece origin mc.flip hwp).1
                  let eZ : AllLabels mc.piece (seq.n (φ j)) ≃
                      (Fin (mc.piece.r z) → Fin (seq.n (φ j))) ×
                      (∀ w : ↥(Finset.univ.erase z), Fin (mc.piece.r w.1) → Fin (seq.n (φ j))) := {
                    toFun := fun f => (f z, fun w => f w.1)
                    invFun := fun p w => if hw : w = z then hw ▸ p.1 else p.2 ⟨w, Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩⟩
                    left_inv := fun f => by
                      funext w
                      by_cases hw : w = z
                      · subst hw; simp
                      · simp [hw]
                    right_inv := fun p => Prod.ext (by simp) (funext fun ⟨w, hw⟩ => by
                      have hne : w ≠ z := (Finset.mem_erase.mp hw).1; simp [hne])
                  }
                  have hsum_eq : (∑ f : AllLabels mc.piece (seq.n (φ j)),
                      if ¬Function.Injective (f z) then
                        (seq.H (φ j)).walkLaw mc.piece origin mc.flip x * indepLabelLaw (K (φ j)) x f
                      else 0) =
                      (seq.H (φ j)).walkLaw mc.piece origin mc.flip x *
                        prob (K (φ j) z (x z)) (fun g => ¬Function.Injective g) := by
                    rw [← Fintype.sum_equiv eZ.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
                    unfold prob
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun g _ => ?_
                    by_cases hg : ¬Function.Injective g
                    · have hfac : ∀ fRest, indepLabelLaw (K (φ j)) x (eZ.symm (g, fRest)) =
                          K (φ j) z (x z) g * ∏ w : ↥(Finset.univ.erase z), K (φ j) w.1 (x w.1) (fRest w) := by
                        intro fRest
                        unfold indepLabelLaw
                        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ z)]
                        congr 1
                        · simp [eZ]
                        · rw [← Finset.prod_attach (Finset.univ.erase z)]
                          refine Finset.prod_congr rfl fun w _ => ?_
                          have hne : w.1 ≠ z := (Finset.mem_erase.mp w.2).1
                          simp [eZ, hne]
                      have hcond : ∀ fRest,
                          (if ¬Function.Injective (eZ.symm (g, fRest) z) then
                            (seq.H (φ j)).walkLaw mc.piece origin mc.flip x * indepLabelLaw (K (φ j)) x (eZ.symm (g, fRest))
                          else 0) =
                          ((seq.H (φ j)).walkLaw mc.piece origin mc.flip x * K (φ j) z (x z) g) *
                            ∏ w : ↥(Finset.univ.erase z), K (φ j) w.1 (x w.1) (fRest w) := by
                        intro fRest
                        have hgz : eZ.symm (g, fRest) z = g := by simp [eZ]
                        rw [hgz, ite_eq_left hg, hfac fRest]
                        ring
                      simp_rw [hcond, ← Finset.mul_sum]
                      rw [← Fintype.prod_sum (fun (w : ↥(Finset.univ.erase z)) (gw : Fin (mc.piece.r w.1) → Fin (seq.n (φ j))) =>
                        K (φ j) w.1 (x w.1) gw)]
                      have h1 : ∏ w : ↥(Finset.univ.erase z), ∑ gw, K (φ j) w.1 (x w.1) gw = 1 :=
                        Finset.prod_eq_one fun w _ => ((hK_valid (φ j)).2 w.1 (x w.1) (hprop w.1).1 (hprop w.1).2).1.2
                      rw [h1, mul_one, ite_eq_left hg]
                    · rw [ite_eq_right hg, mul_zero]
                      refine Finset.sum_eq_zero fun fRest _ => ?_
                      have hgz : eZ.symm (g, fRest) z = g := by simp [eZ]
                      rw [hgz, ite_eq_right hg]
                  rw [hsum_eq]
                  exact mul_le_mul_of_nonneg_left (hself (φ j) z (x z) (hprop z).1 (hprop z).2) (le_of_lt hwp)
                · rw [← hw0, zero_mul]
                  simp
              calc
                _ = ∑ x : Fin mc.m → Fin (seq.n (φ j)),
                      ∑ f : AllLabels mc.piece (seq.n (φ j)),
                        if ¬Function.Injective (f z) then
                          (seq.H (φ j)).walkLaw mc.piece origin mc.flip x * indepLabelLaw (K (φ j)) x f
                        else 0 := Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun f _ => by
                          dsimp only
                          by_cases h : ¬Function.Injective (f z)
                          · exact (ite_eq_left h).trans (ite_eq_left h).symm
                          · exact (ite_eq_right h).trans (ite_eq_right h).symm
                _ ≤ ∑ x, (seq.H (φ j)).walkLaw mc.piece origin mc.flip x * (C_self / (seq.H (φ j)).d) :=
                      Finset.sum_le_sum fun x _ => hrow x
                _ = (∑ x, (seq.H (φ j)).walkLaw mc.piece origin mc.flip x) * (C_self / (seq.H (φ j)).d) :=
                      (Finset.sum_mul _ _ _).symm
                _ = C_self / (seq.H (φ j)).d := by
                      rw [((seq.H (φ j)).walkLaw_isProb mc.piece origin mc.flip).2, one_mul]
        _ = (mc.m : ℝ) * (C_self / (seq.H (φ j)).d) := by simp
    linarith
  have htend_d : Tendsto (fun j => (mc.m : ℝ) * (C_self / (seq.H (φ j)).d)) atTop (nhds 0) := by
    have hinv : Tendsto (fun j => ((seq.H (φ j)).d)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (seq.d_tendsto.comp hφ_mono.tendsto_atTop)
    have hmul : Tendsto (fun j => ((mc.m : ℝ) * C_self) * ((seq.H (φ j)).d)⁻¹) atTop (nhds 0) := by
      simpa using hinv.const_mul ((mc.m : ℝ) * C_self)
    refine hmul.congr fun j => ?_
    ring
  have htend_shift : Tendsto (fun j =>
      prob (jointExpLaw (seq.H (φ j)) mc.piece origin mc.flip (K (φ j))) (fun ω => ¬AllDistinct ω.1 ω.2))
      atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using htend_inj.add htend_d)
      (fun j => prob_nonneg (jointExpLaw_isProb _ _ _ _ (hK_valid (φ j))).1 _) hbound_shift
  rw [Metric.tendsto_atTop] at htend_shift ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := htend_shift ε hε
  refine ⟨N + j_d, fun j hj => ?_⟩
  have hsub : φ (j - j_d) = j := Nat.sub_add_cancel (le_trans (Nat.le_add_left j_d N) hj)
  have hge : N ≤ j - j_d := Nat.le_sub_of_add_le hj
  have hres := hN (j - j_d) hge
  rwa [hsub] at hres

/-- Prove `DiffuseComponentHasFork` (`Scores.lean`) on any `CounterexampleSeq mc` with global
`G`-degree lower bound. -/
theorem diffuseComponentHasFork_of_seq {lam : ℝ} {mc : MinimalCounterexample lam}
    (seq : CounterexampleSeq mc) {c_G_lo : ℝ} (hc_G_lo : 0 < c_G_lo)
    (hdegG_lo : ∀ j (v : Fin (seq.n j)), c_G_lo * (seq.H j).d ≤ ((seq.H j).degG v : ℝ)) :
    DiffuseComponentHasFork mc.piece mc.flip seq.H := by
  classical
  intro φ hφ H hG hd hsub c_lo_min c_edge_min hc_lo_min hc_edge_min hclo hcedge
    origin L _ _ hK_inj E hE V hV hdiff
  let seq' := counterexampleSeq_of_subHost seq hφ H hG hd hc_lo_min hc_edge_min hclo hcedge
  have hdegG_lo' : ∀ k (v : Fin (seq'.n k)), c_G_lo * (seq'.H k).d ≤ ((seq'.H k).degG v : ℝ) := by
    intro k v
    change c_G_lo * (H k).d ≤ ((H k).degG v : ℝ)
    have h1 : ((H k).degG v : ℝ) = ((seq.H (φ k)).degG v : ℝ) := by
      unfold PrunedHost.degG; rw [hG k]
    rw [h1, hd k]
    exact hdegG_lo (φ k) v
  have hK_valid : ∀ k, IsValidKernels (seq'.H k) mc.piece mc.flip (L k).K := fun k =>
    ⟨(L k).K_nonneg, fun z v hd_v hs_v =>
      ⟨(L k).K_isProb z v hd_v hs_v, fun g hg => (L k).K_nbrs z v g hg⟩⟩
  have hself : ∀ k z (x : Fin (seq'.n k)), 0 < (seq'.H k).degH x →
      (seq'.H k).hostG.side x = mc.piece.hostSide mc.flip z →
      prob ((L k).K z x) (fun f => ¬Function.Injective f) ≤ 0 / (seq'.H k).d := by
    intro k z x _ _
    have h0 : prob ((L k).K z x) (fun f => ¬Function.Injective f) = 0 := by
      unfold prob
      refine Finset.sum_eq_zero fun f _ => ?_
      by_cases hni : ¬Function.Injective f
      · rw [ite_eq_left hni]
        by_contra hne
        have hpos : 0 < (L k).K z x f := lt_of_le_of_ne ((L k).K_nonneg z x f) (Ne.symm hne)
        exact hni (hK_inj k z x f hpos)
      · simp [hni]
    rw [h0, zero_div]
  have hcoll := tendsto_not_allDistinct_of_self_coll seq' origin hc_G_lo hdegG_lo'
    (fun k => (L k).K) hK_valid le_rfl hself
  -- Shift past where collision mass ≤ ε / 2 so `E ∧ AllDistinct` stays positive!
  rcases hE with ⟨ε, hε, hE_ge⟩
  obtain ⟨k₀, hk₀⟩ := Metric.tendsto_atTop.mp hcoll (ε / 2) (by positivity)
  let ψ : ℕ → ℕ := fun k => k + k₀
  have hψ_mono : StrictMono ψ := fun a b h => Nat.add_lt_add_right h k₀
  let S_orig := walkLabelProbSeq H mc.piece origin mc.flip L
  have hlaw_eq : ∀ k ω, S_orig.law k ω = jointExpLaw (seq'.H k) mc.piece origin mc.flip (L k).K ω :=
    fun _ _ => rfl
  let E_dist : ∀ k, S_orig.Ω (ψ k) → Prop := fun k ω => E (ψ k) ω ∧ AllDistinct ω.1 ω.2
  have hEdist_pos : PositiveEvent (S_orig.subseq ψ) E_dist := by
    refine ⟨ε / 2, by positivity, fun k => ?_⟩
    have hadd := prob_add_prob_and_not (S_orig.law (ψ k)) (E (ψ k)) (fun ω => AllDistinct ω.1 ω.2)
    have hbad_le : prob (S_orig.law (ψ k)) (fun ω => E (ψ k) ω ∧ ¬AllDistinct ω.1 ω.2) ≤ ε / 2 := by
      have h1 := prob_and_le_right (S_orig.isProb (ψ k)).1 (E (ψ k)) (fun ω => ¬AllDistinct ω.1 ω.2)
      have h2 := hk₀ (ψ k) (Nat.le_add_left k₀ k)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (prob_nonneg (jointExpLaw_isProb _ _ _ _ (hK_valid (ψ k))).1 _)] at h2
      have h3 : prob (S_orig.law (ψ k)) (fun ω => ¬AllDistinct ω.1 ω.2) =
          prob (jointExpLaw (seq'.H (ψ k)) mc.piece origin mc.flip (L (ψ k)).K) (fun ω => ¬AllDistinct ω.1 ω.2) :=
        prob_congr (hlaw_eq (ψ k)) (fun _ => Iff.rfl)
      linarith
    have hEk := hE_ge (ψ k)
    change ε / 2 ≤ prob (S_orig.law (ψ k)) (E_dist k)
    linarith
  have hreg := registration_of_jointExpLaw_diffuse (seq'.subseq hψ_mono) origin
    (fun k => (L (ψ k)).K) (fun k => hK_valid (ψ k)) (S_orig.subseq ψ)
    (fun _ ω => ω)
    (fun k => by
      funext ω
      unfold marginal
      let ω' : (S_orig.subseq ψ).Ω k := ω
      rw [Finset.sum_eq_single ω']
      · exact (ite_eq_left rfl).trans (hlaw_eq (ψ k) ω')
      · intro a _ hne; exact ite_eq_right hne
      · intro h; exact False.elim (h (Finset.mem_univ _)))
    hV hEdist_pos (fun _ _ h => h.2)
    (fun z => ((hdiff z.1 z.2).subseq hψ_mono).mono_event (fun _ _ h => h.1) |>.of_factor fun k => by
      let hbeq := boundaryExt_eq_extNbrs mc.piece V
      refine ⟨fun rec => (rec.1, fun y => rec.2 ⟨y.1, hbeq ▸ y.2⟩), fun ω _ => ?_⟩
      rfl)
  exact (hasTwoExtNbrs_iff_card_neighborFinset_sdiff mc.piece V).mp hreg

/-- Bridge from `Setup.pendant_common_nbrs_bounded` and `Setup.pendant_ordinary_star_bounded`
to `Scores.PendantStarBound` (for any `q` and host side `sideA` containing a pendant). -/
theorem pendantStarBound_of_seq {lam : ℝ} {mc : MinimalCounterexample lam}
    (seq : CounterexampleSeq mc) {q : ℕ} (hq : q = Nat.floor lam) (sideA : Bool)
    (hpA : ∃ v : Fin mc.m, mc.piece.IsPendant v ∧ xor (mc.piece.isA v) mc.flip = sideA) :
    PendantStarBound seq.H q sideA := by
  classical
  rcases hpA with ⟨v, hv_pend, hv_side⟩
  have hrv : mc.piece.r v = q := hq ▸ pendant_roots_eq_floor hv_pend
  have hmem_cn : ∀ (n m : ℕ) (G : SimpleGraph (Fin n)) (f : Fin m → Fin n) (x : Fin n),
      x ∈ commonNbrs G f ↔ ∀ i : Fin m, G.Adj x (f i) := by
    intro n m G f x; unfold commonNbrs; simp
  have hsnoc_nbrs : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (f : Fin q → Fin n) (y : Fin n),
      commonNbrs G (snocTuple f y) = pendantCommonNbrs G f y := by
    intro n G f y
    ext x
    rw [hmem_cn]
    simp only [pendantCommonNbrs, Finset.mem_filter, Finset.mem_univ, true_and, snocTuple]
    constructor
    · intro h
      refine ⟨fun i => ?_, ?_⟩
      · have h1 := h ⟨i.1, by omega⟩
        simp only [i.2, ↓reduceDIte] at h1; exact h1
      · have h1 := h ⟨q, by omega⟩
        have hn : ¬(q < q) := by omega
        simp only [hn, ↓reduceDIte] at h1; exact h1
    · rintro ⟨hf, hy⟩ i
      split_ifs with hi
      · exact hf ⟨i.1, hi⟩
      · exact hy
  constructor
  · -- Part 1: any `q`-list kernel `K` + one ordinary step `Y`.
    intro K hK_prob hK_supp η hη
    -- Shift past `c_lo_lb * d ≥ q` so every positive-`degH` vertex has a distinct `G`-neighbour list.
    obtain ⟨j_d, hj_d⟩ := Filter.eventually_atTop.mp
      (Filter.tendsto_atTop.mp seq.d_tendsto ((q : ℝ) / seq.c_lo_lb + 1))
    let φ : ℕ → ℕ := fun j => j + j_d
    have hφ_mono : StrictMono φ := fun a b h => Nat.add_lt_add_right h j_d
    have hex_list : ∀ j (x : Fin (seq.n (φ j))), 0 < (seq.H (φ j)).degH x →
        ∃ g : Fin (mc.piece.r v) → Fin (seq.n (φ j)), IsNbrList (seq.H (φ j)).hostG.graph x g := by
      intro j x hx
      have hdeg_ge : (mc.piece.r v : ℝ) ≤ ((seq.H (φ j)).degH x : ℝ) := by
        have h1 := ((seq.H (φ j)).degH_bounds x hx).1
        have h2 := seq.c_lo_ge (φ j)
        have h3 := hj_d (φ j) (Nat.le_add_left j_d j)
        have h4 : (q : ℝ) / seq.c_lo_lb ≤ (seq.H (φ j)).d := by linarith
        have h5 : (q : ℝ) ≤ seq.c_lo_lb * (seq.H (φ j)).d := by
          have hmul := mul_le_mul_of_nonneg_left h4 (le_of_lt seq.c_lo_lb_pos)
          rwa [mul_div_cancel₀ _ (ne_of_gt seq.c_lo_lb_pos)] at hmul
        have h6 : seq.c_lo_lb * (seq.H (φ j)).d ≤ (seq.H (φ j)).c_lo * (seq.H (φ j)).d :=
          mul_le_mul_of_nonneg_right h2 (le_of_lt (seq.H (φ j)).d_pos)
        rw [hrv]
        unfold PrunedHost.degH
        linarith
      have hdeg_nat : mc.piece.r v ≤ ((seq.H (φ j)).subH.neighborFinset x).card := by
        have hnat : mc.piece.r v ≤ (seq.H (φ j)).degH x := by exact_mod_cast hdeg_ge
        unfold PrunedHost.degH at hnat
        rwa [SimpleGraph.card_neighborFinset_eq_degree]
      obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hdeg_nat
      let eS : Fin (mc.piece.r v) ≃ S := (Fintype.equivFinOfCardEq (by simp [hS_card])).symm
      refine ⟨fun i => (eS i).1, fun i₁ i₂ heq => eS.injective (Subtype.ext heq), fun i => ?_⟩
      exact (seq.H (φ j)).subH_le ((SimpleGraph.mem_neighborFinset _ _ _).mp (hS_sub (eS i).2))
    let K' : ∀ j, Fin (seq.n (φ j)) → (Fin (mc.piece.r v) → Fin (seq.n (φ j))) → ℝ := fun j x f =>
      if hx : 0 < (seq.H (φ j)).degH x then
        if (seq.H (φ j)).hostG.side x = sideA then
          K (φ j) x (f ∘ finCongr hrv.symm)
        else
          if f = (hex_list j x hx).choose then 1 else 0
      else
        if f = (fun _ => ⟨0, (seq.H (φ j)).n_pos⟩) then 1 else 0
    have hK'_prob : ∀ j x, IsProb (K' j x) := by
      intro j x
      by_cases hx : 0 < (seq.H (φ j)).degH x
      · by_cases hs : (seq.H (φ j)).hostG.side x = sideA
        · have hp := hK_prob (φ j) x hx hs
          refine ⟨fun f => by simp only [K', hx, hs, ↓reduceDIte, ↓reduceIte]; exact hp.1 _, ?_⟩
          simp only [K', hx, hs, ↓reduceDIte, ↓reduceIte]
          rw [Fintype.sum_equiv (Equiv.arrowCongr (finCongr hrv) (Equiv.refl (Fin (seq.n (φ j)))))
            (fun f => K (φ j) x (f ∘ finCongr hrv.symm)) (K (φ j) x) (fun _ => rfl)]
          exact hp.2
        · refine ⟨fun f => by simp only [K', hx, hs, ↓reduceDIte, ↓reduceIte]; split_ifs <;> positivity, ?_⟩
          simp only [K', hx, hs, ↓reduceDIte, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      · refine ⟨fun f => by simp only [K', hx, ↓reduceDIte]; split_ifs <;> positivity, ?_⟩
        simp only [K', hx, ↓reduceDIte, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hK'_supp : ∀ j x f, 0 < (seq.H (φ j)).degH x → 0 < K' j x f →
        IsNbrList (seq.H (φ j)).hostG.graph x f := by
      intro j x f hx hf
      by_cases hs : (seq.H (φ j)).hostG.side x = sideA
      · simp only [K', hx, hs, ↓reduceDIte, ↓reduceIte] at hf
        have h1 := hK_supp (φ j) x (f ∘ finCongr hrv.symm) hf
        refine ⟨fun i₁ i₂ heq => ?_, fun i => ?_⟩
        · have := h1.1 (a₁ := finCongr hrv i₁) (a₂ := finCongr hrv i₂) (by simpa using heq)
          exact (finCongr hrv).injective this
        · simpa using h1.2 (finCongr hrv i)
      · simp only [K', hx, hs, ↓reduceDIte, ↓reduceIte] at hf
        by_cases hfg : f = (hex_list j x hx).choose
        · rw [hfg]; exact (hex_list j x hx).choose_spec
        · simp [hfg] at hf
    obtain ⟨C, hC_pos, N, hN⟩ :=
      pendant_common_nbrs_bounded (seq.subseq hφ_mono) hv_pend K' hK'_prob hK'_supp η hη
    refine ⟨Nat.ceil C, N + j_d, fun k hk => ?_⟩
    let j : ℕ := k - j_d
    have hφj : φ j = k := Nat.sub_add_cancel (le_trans (Nat.le_add_left j_d N) hk)
    have hjN : N ≤ j := Nat.le_sub_of_add_le hk
    have hbound : prob ((pendantProbSeq (seq.subseq hφ_mono) v K' hK'_prob).law j)
        (fun ω => True ∧ ¬(((pendantCommonNbrs (seq.H (φ j)).hostG.graph ω.2.1 ω.2.2).card : ℝ) ≤ C * 1)) ≤ η :=
      hN j hjN
    -- Rewrite `prob` under the `finCongr hrv` tuple bijection and `hφj`.
    have heq_prob :
        prob (pendantStarLaw (seq.H (φ j)) sideA (K (φ j)))
          (fun p => Nat.ceil C < (commonNbrs (seq.H (φ j)).hostG.graph (snocTuple p.2.1 p.2.2)).card) ≤
        prob ((pendantProbSeq (seq.subseq hφ_mono) v K' hK'_prob).law j)
          (fun ω => True ∧ ¬(((pendantCommonNbrs (seq.H (φ j)).hostG.graph ω.2.1 ω.2.2).card : ℝ) ≤ C * 1)) := by
      let e : (Fin (seq.n (φ j)) × (Fin q → Fin (seq.n (φ j))) × Fin (seq.n (φ j))) ≃
          (Fin (seq.n (φ j)) × (Fin (mc.piece.r v) → Fin (seq.n (φ j))) × Fin (seq.n (φ j))) :=
        Equiv.prodCongr (Equiv.refl _)
          (Equiv.prodCongr (Equiv.arrowCongr (finCongr hrv.symm) (Equiv.refl _)) (Equiv.refl _))
      unfold prob
      rw [Fintype.sum_equiv e _
        (fun ω =>
          if Nat.ceil C < (commonNbrs (seq.H (φ j)).hostG.graph
              (snocTuple (ω.2.1 ∘ finCongr hrv.symm) ω.2.2)).card then
            pendantStarLaw (seq.H (φ j)) sideA (K (φ j)) (ω.1, ω.2.1 ∘ finCongr hrv.symm, ω.2.2)
          else 0)
        (fun ⟨x, f, y⟩ => by
          have he1 : (e (x, f, y)).2.1 ∘ finCongr hrv.symm = f := by funext i; simp [e]
          have he0 : (e (x, f, y)).1 = x := rfl
          have he2 : (e (x, f, y)).2.2 = y := rfl
          dsimp only
          rw [he0, he1, he2]
          by_cases h : Nat.ceil C < (commonNbrs (seq.H (φ j)).hostG.graph (snocTuple f y)).card
          · rw [ite_eq_left h, ite_eq_left h]
          · rw [ite_eq_right h, ite_eq_right h])]
      refine Finset.sum_le_sum fun ω _ => ?_
      have hlaw : pendantStarLaw (seq.H (φ j)) sideA (K (φ j))
            (ω.1, ω.2.1 ∘ finCongr hrv.symm, ω.2.2) =
          (pendantProbSeq (seq.subseq hφ_mono) v K' hK'_prob).law j ω := by
        change (seq.H (φ j)).nuClass sideA ω.1 * K (φ j) ω.1 (ω.2.1 ∘ finCongr hrv.symm) *
            (seq.H (φ j)).transP ω.1 ω.2.2 =
          (seq.H (φ j)).nuClass (xor (mc.piece.isA v) mc.flip) ω.1 * K' j ω.1 ω.2.1 *
            (seq.H (φ j)).transP ω.1 ω.2.2
        rw [hv_side]
        by_cases hnu : (seq.H (φ j)).nuClass sideA ω.1 = 0
        · simp [hnu]
        · have hnu_pos : 0 < (seq.H (φ j)).nuClass sideA ω.1 :=
            lt_of_le_of_ne ((seq.H (φ j)).nuClass_nonneg _ _) (Ne.symm hnu)
          have hx_deg : 0 < (seq.H (φ j)).degH ω.1 := by
            by_contra h0; have h0' : (seq.H (φ j)).degH ω.1 = 0 := by omega
            unfold PrunedHost.nuClass PrunedHost.nu at hnu_pos; simp [h0'] at hnu_pos
          have hx_side : (seq.H (φ j)).hostG.side ω.1 = sideA := by
            unfold PrunedHost.nuClass at hnu_pos
            split_ifs at hnu_pos with hs
            · exact hs
            · exact False.elim (lt_irrefl 0 hnu_pos)
          simp only [K', hx_deg, hx_side, ↓reduceDIte, ↓reduceIte]
      have hcard_eq : (commonNbrs (seq.H (φ j)).hostG.graph
            (snocTuple (ω.2.1 ∘ finCongr hrv.symm) ω.2.2)).card =
          (pendantCommonNbrs (seq.H (φ j)).hostG.graph ω.2.1 ω.2.2).card := by
        rw [hsnoc_nbrs]
        congr 1
        ext x
        simp only [pendantCommonNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
        refine and_congr ⟨fun h i => by simpa using h (finCongr hrv i),
          fun h i => h (finCongr hrv.symm i)⟩ Iff.rfl
      rw [hlaw, hcard_eq]
      by_cases h1 : Nat.ceil C < (pendantCommonNbrs (seq.H (φ j)).hostG.graph ω.2.1 ω.2.2).card
      · have h2 : True ∧ ¬(((pendantCommonNbrs (seq.H (φ j)).hostG.graph ω.2.1 ω.2.2).card : ℝ) ≤ C * 1) := by
          refine ⟨trivial, not_le.mpr ?_⟩
          rw [mul_one]
          have hlt : (Nat.ceil C : ℝ) < ((pendantCommonNbrs (seq.H (φ j)).hostG.graph ω.2.1 ω.2.2).card : ℝ) := by
            exact_mod_cast h1
          exact lt_of_le_of_lt (Nat.le_ceil C) hlt
        rw [ite_eq_left h1, ite_eq_left h2]
      · rw [ite_eq_right h1]
        split_ifs
        · exact ((pendantProbSeq (seq.subseq hφ_mono) v K' hK'_prob).isProb j).1 ω
        · exact le_rfl
    have hfin := le_trans heq_prob hbound
    rwa [hφj] at hfin
  · -- Part 2: ordinary `(q + 1)`-star `f` in `H`.
    intro η hη
    obtain ⟨C, hC_pos, k₀, hk₀⟩ := pendant_ordinary_star_bounded seq hv_pend η hη
    refine ⟨Nat.ceil C, k₀, fun k hk => ?_⟩
    have hbound : prob ((ordinaryStarProbSeq seq v).law k)
        (fun ω => True ∧ ¬(((pendantCommonNbrs (seq.H k).hostG.graph ω.2.1 ω.2.2).card : ℝ) ≤ C * 1)) ≤ η :=
      hk₀ k hk
    let e : (Fin (seq.n k) × (Fin (q + 1) → Fin (seq.n k))) ≃
        (Fin (seq.n k) × (Fin (mc.piece.r v) → Fin (seq.n k)) × Fin (seq.n k)) := {
      toFun := fun p => (p.1, fun i => p.2 ⟨i.1, by omega⟩, p.2 ⟨q, Nat.lt_succ_self q⟩)
      invFun := fun ω => (ω.1, fun i => if hi : i.1 < q then ω.2.1 ⟨i.1, by omega⟩ else ω.2.2)
      left_inv := fun ⟨x, f⟩ => by
        refine Prod.ext rfl (funext fun i => ?_)
        dsimp only
        by_cases hi : i.1 < q
        · simp only [hi, ↓reduceDIte]
        · have hiq : i = ⟨q, Nat.lt_succ_self q⟩ := Fin.ext (by have := i.2; dsimp; omega)
          rw [dite_eq_right hi, hiq]
      right_inv := fun ⟨x, f, y⟩ => by
        refine Prod.ext rfl (Prod.ext (funext fun i => ?_) ?_)
        · have hi : i.1 < q := by omega
          simp only [hi, ↓reduceDIte]
        · have hn : ¬(q < q) := by omega
          simp only [hn, ↓reduceDIte]
    }
    refine le_trans ?_ hbound
    unfold prob
    rw [Fintype.sum_equiv e _
      (fun ω =>
        if Nat.ceil C < (commonNbrs (seq.H k).hostG.graph (e.symm ω).2).card then
          ordinaryStarLaw (seq.H k) sideA (m := q + 1) (e.symm ω)
        else 0)
      (fun p => by
        dsimp only
        rw [e.symm_apply_apply p]
        by_cases h : Nat.ceil C < (commonNbrs (seq.H k).hostG.graph p.2).card
        · rw [ite_eq_left h, ite_eq_left h]
        · rw [ite_eq_right h, ite_eq_right h])]
    refine Finset.sum_le_sum fun ω _ => ?_
    have hlaw : ordinaryStarLaw (seq.H k) sideA (m := q + 1) (e.symm ω) =
        (ordinaryStarProbSeq seq v).law k ω := by
      change (seq.H k).nuClass sideA ω.1 * (∏ i : Fin (q + 1), (seq.H k).transP ω.1 ((e.symm ω).2 i)) =
        (seq.H k).nuClass (xor (mc.piece.isA v) mc.flip) ω.1 *
          ordinaryStarKernel (seq.H k) (mc.piece.r v) ω.1 ω.2.1 * (seq.H k).transP ω.1 ω.2.2
      rw [hv_side, Fin.prod_univ_castSucc]
      have hlast : (e.symm ω).2 (Fin.last q) = ω.2.2 := by
        simp [e]
      have hinit : ∏ i : Fin q, (seq.H k).transP ω.1 ((e.symm ω).2 i.castSucc) =
          ordinaryStarKernel (seq.H k) (mc.piece.r v) ω.1 ω.2.1 := by
        unfold ordinaryStarKernel
        refine Fintype.prod_equiv (finCongr hrv.symm) _ _ fun i => ?_
        have hi : i.1 < q := i.2
        simp only [e, Equiv.coe_fn_symm_mk, Fin.val_castSucc, hi, ↓reduceDIte]
        congr 1
      rw [hlast, hinit, mul_assoc]
    have hcard_eq : (commonNbrs (seq.H k).hostG.graph (e.symm ω).2).card =
        (pendantCommonNbrs (seq.H k).hostG.graph ω.2.1 ω.2.2).card := by
      congr 1
      ext x
      rw [hmem_cn]
      simp only [pendantCommonNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        refine ⟨fun i => ?_, ?_⟩
        · have hi : i.1 < q := by omega
          have h1 := h ⟨i.1, by omega⟩
          simpa [e, hi] using h1
        · have hn : ¬(q < q) := by omega
          have h1 := h ⟨q, Nat.lt_succ_self q⟩
          simpa [e, hn] using h1
      · rintro ⟨hf, hy⟩ i
        by_cases hi : i.1 < q
        · simpa [e, hi] using hf ⟨i.1, by omega⟩
        · simpa [e, hi] using hy
    rw [hlaw, hcard_eq]
    by_cases h1 : Nat.ceil C < (pendantCommonNbrs (seq.H k).hostG.graph ω.2.1 ω.2.2).card
    · have h2 : True ∧ ¬(((pendantCommonNbrs (seq.H k).hostG.graph ω.2.1 ω.2.2).card : ℝ) ≤ C * 1) := by
        refine ⟨trivial, not_le.mpr ?_⟩
        rw [mul_one]
        have hlt : (Nat.ceil C : ℝ) < ((pendantCommonNbrs (seq.H k).hostG.graph ω.2.1 ω.2.2).card : ℝ) := by
          exact_mod_cast h1
        exact lt_of_le_of_lt (Nat.le_ceil C) hlt
      rw [ite_eq_left h1, ite_eq_left h2]
    · rw [ite_eq_right h1]
      split_ifs
      · exact ((ordinaryStarProbSeq seq v).isProb k).1 ω
      · exact le_rfl

/-- `commonNbrs G (Fin.snoc f y) = commonNbrs G (snocTuple f y)` pointwise. -/
lemma commonNbrs_finSnoc_eq_snocTuple {n q : ℕ} (G : SimpleGraph (Fin n))
    (f : Fin q → Fin n) (y : Fin n) :
    commonNbrs G (Fin.snoc f y) = commonNbrs G (snocTuple f y) := by
  ext x
  unfold commonNbrs
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine forall_congr' fun i => ?_
  have heq : Fin.snoc (α := fun _ => Fin n) f y i = snocTuple f y i := by
    unfold snocTuple
    by_cases hi : i.1 < q
    · have hcast : i = Fin.castSucc ⟨i.1, hi⟩ := Fin.ext rfl
      rw [hcast, Fin.snoc_castSucc]
      simp [hi]
    · have hlast : i = Fin.last q := Fin.ext (by simp only [Fin.val_last]; have := i.2; omega)
      rw [hlast, Fin.snoc_last]
      simp
  rw [heq]

/-- Shift any `CounterexampleSeq mc` with global `G`-degree lower bound past `2 * q ≤ c_G_lo * d`
and `p ≤ 1`, and construct uniform `ScoreSystem`s on the shifted sequence. -/
theorem buildScoreSystem_seq {lam : ℝ} {mc : MinimalCounterexample lam}
    (seq : CounterexampleSeq mc) {q : ℕ} (hq : 2 ≤ q)
    {c_G_lo : ℝ} (hc_G_lo : 0 < c_G_lo)
    (hdegG_lo : ∀ j (v : Fin (seq.n j)), c_G_lo * (seq.H j).d ≤ ((seq.H j).degG v : ℝ)) :
    ∃ (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ k, (seq.H (φ k)).p ≤ 1) ∧
      (∀ k (v : Fin (seq.n (φ k))), c_G_lo * (seq.H (φ k)).d ≤ ((seq.H (φ k)).degG v : ℝ)) ∧
      ∃ (S : ∀ k, ScoreSystem (seq.H (φ k)) q),
        ∀ k, scoreUnifConst c_G_lo q ≤ (S k).c_unif := by
  obtain ⟨j_d, hj_d⟩ := Filter.eventually_atTop.mp
    (Filter.tendsto_atTop.mp seq.d_tendsto (2 * (q : ℝ) / c_G_lo + 1))
  obtain ⟨j_p, hj_p⟩ := Metric.tendsto_atTop.mp seq.p_tendsto 1 zero_lt_one
  let j₀ : ℕ := max j_d j_p
  let φ : ℕ → ℕ := fun k => k + j₀
  have hφ : StrictMono φ := fun a b h => Nat.add_lt_add_right h j₀
  have hd_large : ∀ k, 2 * (q : ℝ) ≤ c_G_lo * (seq.H (φ k)).d := by
    intro k
    have hge : j_d ≤ φ k := le_trans (le_max_left j_d j_p) (Nat.le_add_left j₀ k)
    have h1 := hj_d (φ k) hge
    have h2 : 2 * (q : ℝ) / c_G_lo ≤ (seq.H (φ k)).d := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt hc_G_lo)
    rwa [mul_div_cancel₀ _ (ne_of_gt hc_G_lo)] at h3
  have hp1 : ∀ k, (seq.H (φ k)).p ≤ 1 := by
    intro k
    have hge : j_p ≤ φ k := le_trans (le_max_right j_d j_p) (Nat.le_add_left j₀ k)
    have h1 := hj_p (φ k) hge
    rw [Real.dist_eq, sub_zero, abs_of_pos (seq.H (φ k)).p_pos] at h1
    exact le_of_lt h1
  refine ⟨φ, hφ, hp1, fun k v => hdegG_lo (φ k) v,
    fun k => buildScoreSystem (seq.H (φ k)) q hq hc_G_lo (hdegG_lo (φ k)) (hd_large k),
    fun _ => le_rfl⟩

end Bridges

/-! ## Section 2: Density `2 ≤ λ < 3` (`q = 2`) Contradiction (§3.3) -/

section DensityTwo

/-- Rules out any minimal counterexample for `2 ≤ λ < 3` (`q = 2`, `powers.tex`, Section 3.3). -/
theorem no_minimal_counterexample_q_eq_2 (lam : ℝ) (hlam_ge : 2 ≤ lam) (hlam_lt : lam < 3) :
    IsEmpty (MinimalCounterexample lam) := by
  refine ⟨fun mc => ?_⟩
  have hq : Nat.floor lam = 2 := by
    rw [Nat.floor_eq_iff (by linarith)]
    norm_num
    exact ⟨hlam_ge, hlam_lt⟩
  obtain ⟨seq0, _, hdegG_lo0⟩ := prune_counterexample_seq mc
  obtain ⟨φ, hφ, hp1, hdegG_lo, S, hc_unif⟩ :=
    buildScoreSystem_seq seq0 (q := 2) le_rfl seq0.c_lo_lb_pos hdegG_lo0
  let seq := seq0.subseq hφ
  let origin : Fin mc.m := ⟨0, by have := mc.m_ge_two; omega⟩
  have hr_le : ∀ z : Fin mc.m, mc.piece.r z ≤ 2 := fun z =>
    hq ▸ mc.piece.r_le_floor_of_bal mc.bal z
  have hpendant_q : ∀ z : Fin mc.m, mc.piece.IsPendant z → mc.piece.r z = 2 := fun z hz =>
    hq ▸ pendant_roots_eq_floor hz
  have hreg : DiffuseComponentHasFork mc.piece mc.flip seq.H :=
    diffuseComponentHasFork_of_seq seq seq0.c_lo_lb_pos hdegG_lo
  have hpendant_star : ∀ (sideA : Bool),
      (∃ z : Fin mc.m, mc.piece.IsPendant z ∧ xor (mc.piece.isA z) mc.flip = sideA) →
      ∀ (ψ : ℕ → ℕ), StrictMono ψ →
      ∀ (H' : ∀ k, PrunedHost (seq.n (ψ k))),
        (∀ k, (H' k).hostG = (seq.H (ψ k)).hostG) →
        (∀ k, (H' k).d = (seq.H (ψ k)).d) →
        (∀ k, (H' k).subH ≤ (seq.H (ψ k)).subH) →
        ∀ (c_lo' c_edge' : ℝ), 0 < c_lo' → 0 < c_edge' →
        (∀ k, c_lo' ≤ (H' k).c_lo) → (∀ k, c_edge' ≤ (H' k).c_edge) →
        PendantStarBound H' 2 sideA := by
    intro sideA hpA ψ hψ H' hG' hd' _ c_lo' c_edge' hc_lo' hc_edge' hclo' hcedge'
    let seq' := counterexampleSeq_of_subHost seq hψ H' hG' hd' hc_lo' hc_edge' hclo' hcedge'
    exact pendantStarBound_of_seq seq' hq.symm sideA hpA
  exact contradiction_q_eq_2 seq.H S mc.piece origin mc.flip mc.bal hr_le hpendant_q hreg
    hpendant_star seq.c_lo_lb_pos seq.c_edge_lb_pos (scoreUnifConst_pos seq0.c_lo_lb_pos 2)
    seq.c_lo_ge seq.c_hi_le seq.c_edge_ge hc_unif hp1 seq.M_tendsto

end DensityTwo

/-! ## Section 3: Density `3 ≤ λ` (`q ≥ 3`) Contradiction (§§4–8) -/

section DensityGeThree

/-- When `sideA = !flip`, `xor (P.isA z) flip = sideA ↔ P.isA z = true`. -/
lemma xor_eq_not_iff (a flip : Bool) : xor a flip = !flip ↔ a = true := by
  cases a <;> cases flip <;> decide

/-- When `sideA = !flip`, `mainLabelScheme`'s kernel equals `stdLabelKernel` pointwise. -/
lemma mainLabelScheme_K_eq_stdLabelKernel {I : Type} [Fintype I] [DecidableEq I] {n q : ℕ}
    (H : PrunedHost n) (S : ScoreSystem H q) (P : ConnectedPiece I) (flip : Bool)
    (hr_le : ∀ z : I, P.r z ≤ q) (z : I) (x : Fin n) (f : Fin (P.r z) → Fin n) :
    (mainLabelScheme H S P flip (!flip) hr_le).K z x f = stdLabelKernel H S P z x f := by
  unfold mainLabelScheme stdLabelKernel
  dsimp only
  cases hA : P.isA z
  · have hnotA : ¬(xor false flip = !flip) := by cases flip <;> decide
    rw [dite_eq_right hnotA]
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold mainB_restKernel stdTailKernel firstLabel tailLabel
    by_cases h2 : P.r z ≤ 2
    · have hnot3 : ¬(3 ≤ P.r z) := by omega
      simp only [h2, hnot3, ↓reduceIte]
    · have h3 : 3 ≤ P.r z := by omega
      simp only [h2, h3, ↓reduceIte]
  · have hisA : xor true flip = !flip := by cases flip <;> decide
    rw [dite_eq_left hisA]
    simp only [↓reduceIte]
    by_cases hq : P.r z = q
    · rw [dite_eq_left hq, dite_eq_left hq]
      have hcast := conditionedListKernel_cast S hq x f
      rw [hcast]
      congr 1
    · rw [dite_eq_right hq, dite_eq_right hq]

/-- When `sideA = !flip`, `downBranchLaw` (`Scores.lean`) equals `downBranchRemLaw` (`Induction.lean`)
pointwise. -/
lemma downBranchLaw_eq_downBranchRemLaw {I : Type} [Fintype I] [DecidableEq I] {n q : ℕ}
    (H : PrunedHost n) (S : ScoreSystem H q) (P : ConnectedPiece I) (origin : I) (flip : Bool)
    (hr_le : ∀ z : I, P.r z ≤ q) (z : I) (v : Fin n) (o : DownRem P origin z n) :
    downBranchLaw H S P origin flip (!flip) hr_le z v o =
      downBranchRemLaw H S P origin z v o := by
  classical
  let Dz := P.downSubtree origin z
  unfold downBranchLaw downBranchRemLaw
  have htail : mainB_restKernel H S (P.r z) v o.1 = stdTailKernel H S P z v o.1 := by
    unfold mainB_restKernel stdTailKernel
    by_cases h2 : P.r z ≤ 2
    · have hnot3 : ¬(3 ≤ P.r z) := by omega
      simp only [h2, hnot3, ↓reduceIte]
    · have h3 : 3 ≤ P.r z := by omega
      simp only [h2, h3, ↓reduceIte]
  rw [htail]
  -- Rewrite each `subtreeK` factor by collapsing the `∑ Y` sum.
  have hsubK : ∀ c : P.children origin z,
      subtreeK H P origin (stdLabelKernel H S P) c.1 v
        (fun w => o.2 ⟨w.1, Finset.mem_erase.mpr ⟨by
          intro h0
          have hw2 := w.2
          rw [h0] at hw2
          exact P.self_notMem_biUnion_children_downSubtree origin z
            (Finset.mem_biUnion.mpr ⟨c.1, c.2, hw2⟩),
          (P.downSubtree_child_ssubset c.2).subset w.2⟩⟩) =
      ∑ xC : P.downSubtree origin c.1 → Fin n,
        (H.transP v (xC ⟨c.1, P.self_mem_downSubtree origin c.1⟩) *
          ∏ w : (P.downSubtree origin c.1).erase c.1,
            H.transP (xC ⟨P.parent origin w.1, P.parent_mem_downSubtree_of_mem_erase origin c.1 w.2⟩)
              (xC ⟨w.1, Finset.mem_of_mem_erase w.2⟩)) *
        (∏ w : P.downSubtree origin c.1,
          stdLabelKernel H S P w.1 (xC w) (o.2 ⟨w.1, Finset.mem_erase.mpr ⟨by
            intro h0
            have hw2 := w.2
            rw [h0] at hw2
            exact P.self_notMem_biUnion_children_downSubtree origin z
              (Finset.mem_biUnion.mpr ⟨c.1, c.2, hw2⟩),
            (P.downSubtree_child_ssubset c.2).subset w.2⟩⟩)) := by
    intro c
    unfold subtreeK subtreeL
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun xC _ => ?_
    rw [Finset.sum_eq_single (xC ⟨c.1, P.self_mem_downSubtree origin c.1⟩)]
    · simp only [↓reduceIte]; ring
    · intro Y _ hne
      have hne' : xC ⟨c.1, P.self_mem_downSubtree origin c.1⟩ ≠ Y := hne.symm
      simp [hne']
    · intro h; exact False.elim (h (Finset.mem_univ _))
  simp_rw [hsubK]
  rw [Fintype.prod_sum]
  -- Bijection `(Dz.erase z → Fin n) ≃ (∀ c : P.children origin z, P.downSubtree origin c.1 → Fin n)`.
  let eX : (↥(Dz.erase z) → Fin n) ≃
      (∀ c : P.children origin z, P.downSubtree origin c.1 → Fin n) := {
    toFun := fun xD c w => xD ⟨w.1, Finset.mem_erase.mpr ⟨by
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
    left_inv := fun xD => by funext ⟨w, hw⟩; rfl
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
      exact hdep _ c hsub _ _
  }
  rw [Fintype.sum_equiv eX _ _ fun xD => ?_]
  have her_biUnion : Dz.erase z = (P.children origin z).biUnion (P.downSubtree origin) := by
    dsimp only [Dz]
    rw [P.downSubtree_eq_insert_biUnion_children origin z,
      Finset.erase_insert (P.self_notMem_biUnion_children_downSubtree origin z)]
  have hpw_disj : Set.PairwiseDisjoint (P.children origin z : Set I) (P.downSubtree origin) :=
    fun c₁ hc₁ c₂ hc₂ hne => P.downSubtree_disjoint_children hc₁ hc₂ hne
  let extX : I → Fin n := fun w =>
    if w = z then v else if h2 : w ∈ Dz.erase z then xD ⟨w, h2⟩ else v
  -- Split both the transition product and the label product over `c ∈ P.children origin z`.
  have htrans_prod :
      (∏ w ∈ Dz.erase z, H.transP (extX (P.parent origin w)) (extX w)) =
      ∏ c : P.children origin z,
        (H.transP v (eX xD c ⟨c.1, P.self_mem_downSubtree origin c.1⟩) *
          ∏ w : (P.downSubtree origin c.1).erase c.1,
            H.transP (eX xD c ⟨P.parent origin w.1, P.parent_mem_downSubtree_of_mem_erase origin c.1 w.2⟩)
              (eX xD c ⟨w.1, Finset.mem_of_mem_erase w.2⟩)) := by
    conv_lhs => rw [her_biUnion, Finset.prod_biUnion hpw_disj]
    rw [← Finset.prod_attach (P.children origin z)]
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [← Finset.mul_prod_erase (P.downSubtree origin c.1) _ (P.self_mem_downSubtree origin c.1)]
    congr 1
    · have hc_par : P.parent origin c.1 = z :=
        (P.eq_parent_of_isParent ((P.mem_children_iff origin z c.1).mp c.2)).symm
      have hc_ne : c.1 ≠ z := by
        intro h0
        have hmem : z ∈ P.downSubtree origin c.1 := (fun a ha (h : a = z) => h ▸ ha) c.1 (P.self_mem_downSubtree origin c.1) h0
        exact P.self_notMem_biUnion_children_downSubtree origin z
          (Finset.mem_biUnion.mpr ⟨c.1, c.2, hmem⟩)
      have hc_er : c.1 ∈ Dz.erase z :=
        Finset.mem_erase.mpr ⟨hc_ne, (P.downSubtree_child_ssubset c.2).subset (P.self_mem_downSubtree origin c.1)⟩
      have hcDz : c.1 ∈ Dz := Finset.mem_of_mem_erase hc_er
      have h1 : extX (P.parent origin c.1) = v := by simp [extX, hc_par]
      have h2 : extX c.1 = eX xD c ⟨c.1, P.self_mem_downSubtree origin c.1⟩ := by
        simp [extX, hc_ne, hcDz, eX]
      rw [h1, h2]
    · rw [← Finset.prod_attach ((P.downSubtree origin c.1).erase c.1)]
      refine Finset.prod_congr rfl fun w _ => ?_
      have hwD : w.1 ∈ P.downSubtree origin c.1 := Finset.mem_of_mem_erase w.2
      have hpD : P.parent origin w.1 ∈ P.downSubtree origin c.1 :=
        P.parent_mem_downSubtree_of_mem_erase origin c.1 w.2
      have hw_ne : w.1 ≠ z := by
        intro h0
        have hmem : z ∈ P.downSubtree origin c.1 := (fun a ha (h : a = z) => h ▸ ha) w.1 hwD h0
        exact P.self_notMem_biUnion_children_downSubtree origin z (Finset.mem_biUnion.mpr ⟨c.1, c.2, hmem⟩)
      have hp_ne : P.parent origin w.1 ≠ z := by
        intro h0
        have hmem : z ∈ P.downSubtree origin c.1 := (fun a ha (h : a = z) => h ▸ ha) (P.parent origin w.1) hpD h0
        exact P.self_notMem_biUnion_children_downSubtree origin z (Finset.mem_biUnion.mpr ⟨c.1, c.2, hmem⟩)
      have hwDz : w.1 ∈ Dz := (P.downSubtree_child_ssubset c.2).subset hwD
      have hpDz : P.parent origin w.1 ∈ Dz := (P.downSubtree_child_ssubset c.2).subset hpD
      simp [extX, hw_ne, hp_ne, hwDz, hpDz, eX]
  have hlbl_prod :
      (∏ w : ↥(Dz.erase z), (mainLabelScheme H S P flip (!flip) hr_le).K w.1 (xD w) (o.2 w)) =
      ∏ c : P.children origin z,
        ∏ w : P.downSubtree origin c.1,
          stdLabelKernel H S P w.1 (eX xD c w) (o.2 ⟨w.1, Finset.mem_erase.mpr ⟨by
            intro h0
            have hw2 := w.2
            rw [h0] at hw2
            exact P.self_notMem_biUnion_children_downSubtree origin z
              (Finset.mem_biUnion.mpr ⟨c.1, c.2, hw2⟩),
            (P.downSubtree_child_ssubset c.2).subset w.2⟩⟩) := by
    have hK_eq : ∀ w : ↥(Dz.erase z),
        (mainLabelScheme H S P flip (!flip) hr_le).K w.1 (xD w) (o.2 w) =
        stdLabelKernel H S P w.1 (xD w) (o.2 w) :=
      fun w => mainLabelScheme_K_eq_stdLabelKernel H S P flip hr_le w.1 (xD w) (o.2 w)
    simp_rw [hK_eq]
    have hprod_to_finset :
        (∏ w : ↥(Dz.erase z), stdLabelKernel H S P w.1 (xD w) (o.2 w)) =
        ∏ w ∈ (P.children origin z).biUnion (P.downSubtree origin),
          if hw : w ∈ Dz.erase z then stdLabelKernel H S P w (xD ⟨w, hw⟩) (o.2 ⟨w, hw⟩) else 1 := by
      rw [← her_biUnion, ← Finset.prod_attach (Dz.erase z)]
      refine Finset.prod_congr rfl fun w _ => by simp [w.2]
    rw [hprod_to_finset, Finset.prod_biUnion hpw_disj, ← Finset.prod_attach (P.children origin z)]
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [← Finset.prod_attach (P.downSubtree origin c.1)]
    refine Finset.prod_congr rfl fun w _ => ?_
    have hw_ne : w.1 ≠ z := by
      intro h0
      have hmem : z ∈ P.downSubtree origin c.1 := (fun a ha (h : a = z) => h ▸ ha) w.1 w.2 h0
      exact P.self_notMem_biUnion_children_downSubtree origin z (Finset.mem_biUnion.mpr ⟨c.1, c.2, hmem⟩)
    have hw_er : w.1 ∈ Dz.erase z :=
      Finset.mem_erase.mpr ⟨hw_ne, (P.downSubtree_child_ssubset c.2).subset w.2⟩
    simp [hw_er, eX]
  rw [htrans_prod, hlbl_prod, ← Finset.prod_mul_distrib]

/-- Self-collision bound for `m` independent ordinary `H`-steps from `x`:
`Pr(¬Injective f) ≤ (m^2 / c_lo) / d`. -/
lemma prob_not_injective_prod_transP {n m : ℕ} (H : PrunedHost n) {x : Fin n}
    (hx : 0 < H.degH x) :
    prob (fun f : Fin m → Fin n => ∏ i : Fin m, H.transP x (f i))
      (fun f => ¬Function.Injective f) ≤ ((m * m : ℕ) : ℝ) / H.c_lo / H.d := by
  classical
  let law : (Fin m → Fin n) → ℝ := fun f => ∏ i : Fin m, H.transP x (f i)
  have hlaw_p : IsProb law := ⟨fun _ => Finset.prod_nonneg fun _ _ => H.transP_nonneg _ _, by
    unfold law; rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun _ _ => (H.transP_isProb_of_degH_pos hx).2⟩
  have hsub : prob law (fun f => ¬Function.Injective f) ≤
      prob law (fun f => ∃ p ∈ (Finset.univ : Finset (Fin m × Fin m)), p.1 ≠ p.2 ∧ f p.1 = f p.2) := by
    refine prob_mono hlaw_p.1 fun f hf => ?_
    unfold Function.Injective at hf
    push Not at hf
    rcases hf with ⟨i₁, i₂, heq, hne⟩
    exact ⟨(i₁, i₂), Finset.mem_univ _, hne, heq⟩
  refine le_trans hsub (le_trans (prob_exists_finset_le hlaw_p.1 _ _) ?_)
  have hpair : ∀ p : Fin m × Fin m,
      prob law (fun f => p.1 ≠ p.2 ∧ f p.1 = f p.2) ≤ (H.c_lo * H.d)⁻¹ := by
    rintro ⟨i₁, i₂⟩
    by_cases hne : i₁ = i₂
    · subst hne
      have h0 : prob law (fun f => i₁ ≠ i₁ ∧ f i₁ = f i₁) = 0 := by
        unfold prob; exact Finset.sum_eq_zero fun _ _ => by simp
      rw [h0]
      exact inv_nonneg.mpr (mul_nonneg (le_of_lt H.c_lo_pos) (le_of_lt H.d_pos))
    · have hEq : prob law (fun f => i₁ ≠ i₂ ∧ f i₁ = f i₂) =
          ∑ v : Fin n, H.transP x v * H.transP x v := by
        let S2 : Finset (Fin m) := {i₁, i₂}
        let e2 : (Fin m → Fin n) ≃ (Fin n × Fin n) × (↥(Finset.univ \ S2) → Fin n) := {
          toFun := fun f => ((f i₁, f i₂), fun j => f j.1)
          invFun := fun q j =>
            if h1 : j = i₁ then q.1.1
            else if h2 : j = i₂ then q.1.2
            else q.2 ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, by simp [S2, h1, h2]⟩⟩
          left_inv := fun f => by
            funext j
            by_cases h1 : j = i₁
            · subst h1; simp
            · by_cases h2 : j = i₂
              · subst h2; simp [h1]
              · simp [h1, h2]
          right_inv := fun ⟨⟨a, b⟩, r⟩ => by
            refine Prod.ext (Prod.ext (by simp) (by simp [Ne.symm hne])) (funext fun ⟨j, hj⟩ => ?_)
            have hnot : j ∉ S2 := (Finset.mem_sdiff.mp hj).2
            have h1 : j ≠ i₁ := fun h => hnot (by simp [S2, h])
            have h2 : j ≠ i₂ := fun h => hnot (by simp [S2, h])
            simp [h1, h2]
        }
        unfold prob
        rw [← Fintype.sum_equiv e2.symm _ _ (fun _ => rfl), Fintype.sum_prod_type, Fintype.sum_prod_type]
        have hfac : ∀ a b : Fin n, ∀ r : ↥(Finset.univ \ S2) → Fin n,
            law (e2.symm ((a, b), r)) =
              (H.transP x a * H.transP x b) * ∏ j : ↥(Finset.univ \ S2), H.transP x (r j) := by
          intro a b r
          unfold law
          have hsplit_s2 : ∀ g : Fin m → ℝ,
              ∏ i : Fin m, g i = (∏ i ∈ S2, g i) * ∏ i ∈ Finset.univ \ S2, g i := fun g => by
            rw [← Finset.prod_union Finset.disjoint_sdiff]
            congr 1; ext i; simp
          rw [hsplit_s2 (fun i => H.transP x (e2.symm ((a, b), r) i))]
          congr 1
          · rw [Finset.prod_pair hne]
            simp [e2, Ne.symm hne]
          · rw [← Finset.prod_attach (Finset.univ \ S2)]
            refine Finset.prod_congr rfl fun j _ => ?_
            have hnot : j.1 ∉ S2 := (Finset.mem_sdiff.mp j.2).2
            have h1 : j.1 ≠ i₁ := fun h => hnot (by simp [S2, h])
            have h2 : j.1 ≠ i₂ := fun h => hnot (by simp [S2, h])
            simp [e2, h1, h2]
        have hinner : ∀ a : Fin n,
            (∑ b : Fin n, ∑ r : ↥(Finset.univ \ S2) → Fin n,
              if i₁ ≠ i₂ ∧ e2.symm ((a, b), r) i₁ = e2.symm ((a, b), r) i₂ then
                law (e2.symm ((a, b), r)) else 0) =
            H.transP x a * H.transP x a := by
          intro a
          rw [Finset.sum_eq_single a]
          · have h1 : ∀ r, (if i₁ ≠ i₂ ∧ e2.symm ((a, a), r) i₁ = e2.symm ((a, a), r) i₂ then
                law (e2.symm ((a, a), r)) else 0) =
                (H.transP x a * H.transP x a) * ∏ j : ↥(Finset.univ \ S2), H.transP x (r j) := by
              intro r
              have hi1 : e2.symm ((a, a), r) i₁ = a := by simp [e2]
              have hi2 : e2.symm ((a, a), r) i₂ = a := by simp [e2, Ne.symm hne]
              simp only [hne, hi1, hi2, and_self, ne_eq, not_false_eq_true, ↓reduceIte, hfac a a r]
            simp_rw [h1, ← Finset.mul_sum]
            rw [← Fintype.prod_sum (fun (_ : ↥(Finset.univ \ S2)) (v : Fin n) => H.transP x v)]
            have hprod1 : ∏ _j : ↥(Finset.univ \ S2), ∑ v : Fin n, H.transP x v = 1 :=
              Finset.prod_eq_one fun _ _ => (H.transP_isProb_of_degH_pos hx).2
            rw [hprod1, mul_one]
          · intro b _ hba
            refine Finset.sum_eq_zero fun r _ => ?_
            have hi1 : e2.symm ((a, b), r) i₁ = a := by simp [e2]
            have hi2 : e2.symm ((a, b), r) i₂ = b := by simp [e2, Ne.symm hne]
            have hab : a ≠ b := hba.symm
            simp [hi1, hi2, hab]
          · intro h; exact False.elim (h (Finset.mem_univ a))
        exact Finset.sum_congr rfl fun a _ =>
          (Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun r _ => by
            dsimp only; by_cases h : i₁ ≠ i₂ ∧ e2.symm ((a, b), r) i₁ = e2.symm ((a, b), r) i₂ <;>
              simp [h]).trans (hinner a)
      rw [hEq]
      calc
        ∑ v : Fin n, H.transP x v * H.transP x v
            ≤ ∑ v : Fin n, H.transP x v * (H.c_lo * H.d)⁻¹ :=
              Finset.sum_le_sum fun v _ =>
                mul_le_mul_of_nonneg_left (transP_le_inv_c_lo_mul_d H x v) (H.transP_nonneg x v)
        _ = (∑ v : Fin n, H.transP x v) * (H.c_lo * H.d)⁻¹ := (Finset.sum_mul _ _ _).symm
        _ = (H.c_lo * H.d)⁻¹ := by rw [(H.transP_isProb_of_degH_pos hx).2, one_mul]
  calc
    ∑ p : Fin m × Fin m, prob law (fun f => p.1 ≠ p.2 ∧ f p.1 = f p.2)
        ≤ ∑ _p : Fin m × Fin m, (H.c_lo * H.d)⁻¹ := Finset.sum_le_sum fun p _ => hpair p
    _ = ((m * m : ℕ) : ℝ) * (H.c_lo * H.d)⁻¹ := by
          simp [Fintype.card_prod, Fintype.card_fin]
    _ = ((m * m : ℕ) : ℝ) / H.c_lo / H.d := by
          rw [mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

/-- Self-collision bound for `stdLabelKernel`: `Pr(¬Injective f) ≤ (q^2 / c_lo) / d`. -/
lemma prob_not_injective_stdLabelKernel {I : Type} [Fintype I] [DecidableEq I] {n q : ℕ}
    (H : PrunedHost n) (S : ScoreSystem H q) (P : ConnectedPiece I)
    (hr : ∀ z, P.r z ≤ q) (z : I) {x : Fin n} (hx : 0 < H.degH x) :
    prob (stdLabelKernel H S P z x) (fun f => ¬Function.Injective f) ≤
      ((q * q : ℕ) : ℝ) / H.c_lo / H.d := by
  classical
  have hq2_ge : ((P.r z * P.r z : ℕ) : ℝ) ≤ ((q * q : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul (hr z) (hr z)
  have hden_pos : 0 < H.c_lo * H.d := mul_pos H.c_lo_pos H.d_pos
  unfold stdLabelKernel
  cases hA : P.isA z
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold stdTailKernel
    by_cases h2 : P.r z ≤ 2
    · simp only [h2, ↓reduceIte]
      have hlaw_eq : (fun f : Fin (P.r z) → Fin n =>
          H.transP x (firstLabel P z f) * ∏ i : Fin (P.r z - 1), H.transP x (tailLabel P z f i)) =
          (fun f : Fin (P.r z) → Fin n => ∏ i : Fin (P.r z), H.transP x (f i)) := by
        funext f
        have h0 : (⟨0, P.r_pos z⟩ : Fin (P.r z)) ∈ (Finset.univ : Finset (Fin (P.r z))) :=
          Finset.mem_univ _
        rw [← Finset.mul_prod_erase Finset.univ (fun i : Fin (P.r z) => H.transP x (f i)) h0]
        congr 1
        refine Finset.prod_bij (fun (i : Fin (P.r z - 1)) _ => (⟨i.1 + 1, by omega⟩ : Fin (P.r z)))
          (fun i _ => Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega,
            Finset.mem_univ _⟩)
          (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun j hj => by
            have hj0 : j.1 ≠ 0 := fun h0' => (Finset.mem_erase.mp hj).1 (Fin.ext h0')
            refine ⟨⟨j.1 - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
          (fun _ _ => rfl)
      rw [hlaw_eq]
      refine le_trans (prob_not_injective_prod_transP H hx) ?_
      exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hq2_ge (le_of_lt H.c_lo_pos))
        (le_of_lt H.d_pos)
    · simp only [h2, ↓reduceIte]
      have hge2 : 2 ≤ P.r z - 1 := by omega
      have hleq : P.r z - 1 ≤ q := by have := hr z; omega
      let eHT := splitFirstLabelEquiv P z n
      have hbound : prob (fun f : Fin (P.r z) → Fin n =>
            H.transP x (firstLabel P z f) * S.conditionedListKernel (P.r z - 1) x (tailLabel P z f))
          (fun f => ¬Function.Injective f) ≤
          ((P.r z - 1 : ℕ) : ℝ) * (H.c_lo * H.d)⁻¹ := by
        unfold prob
        rw [Fintype.sum_equiv eHT _
          (fun p => if ¬Function.Injective (eHT.symm p) then
            H.transP x p.1 * S.conditionedListKernel (P.r z - 1) x p.2 else 0)
          (fun f => by
            rw [eHT.symm_apply_apply f]
            by_cases h : ¬Function.Injective f <;> simp [h, eHT, splitFirstLabelEquiv]),
          Fintype.sum_prod_type, Finset.sum_comm]
        have hrow : ∀ t : Fin (P.r z - 1) → Fin n,
            (∑ g : Fin n, if ¬Function.Injective (eHT.symm (g, t)) then
              H.transP x g * S.conditionedListKernel (P.r z - 1) x t else 0) ≤
            S.conditionedListKernel (P.r z - 1) x t * (((P.r z - 1 : ℕ) : ℝ) * (H.c_lo * H.d)⁻¹) := by
          intro t
          rcases lt_or_eq_of_le ((S.conditionedListKernel_isProb hge2 hleq x).1 t) with htp | ht0
          · have ht_inj := (S.conditionedListKernel_support hge2 hleq x htp).1
            have hle_sum : (∑ g : Fin n, if ¬Function.Injective (eHT.symm (g, t)) then
                H.transP x g * S.conditionedListKernel (P.r z - 1) x t else 0) ≤
                S.conditionedListKernel (P.r z - 1) x t *
                  prob (H.transP x) (fun g => ∃ i ∈ (Finset.univ : Finset (Fin (P.r z - 1))), g = t i) := by
              unfold prob
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun g _ => ?_
              by_cases hni : ¬Function.Injective (eHT.symm (g, t))
              · have hex : ∃ i ∈ (Finset.univ : Finset (Fin (P.r z - 1))), g = t i := by
                  by_contra hnot
                  push Not at hnot
                  apply hni
                  intro i₁ i₂ heq
                  by_cases h1 : i₁.1 = 0 <;> by_cases h2' : i₂.1 = 0
                  · exact Fin.ext (h1.trans h2'.symm)
                  · have hv1 : eHT.symm (g, t) i₁ = g := by simp [eHT, splitFirstLabelEquiv, h1]
                    have hv2 : eHT.symm (g, t) i₂ = t ⟨i₂.1 - 1, by omega⟩ := by
                      simp [eHT, splitFirstLabelEquiv, h2']
                    rw [hv1, hv2] at heq
                    exact False.elim (hnot ⟨i₂.1 - 1, by omega⟩ (Finset.mem_univ _) heq)
                  · have hv1 : eHT.symm (g, t) i₁ = t ⟨i₁.1 - 1, by omega⟩ := by
                      simp [eHT, splitFirstLabelEquiv, h1]
                    have hv2 : eHT.symm (g, t) i₂ = g := by simp [eHT, splitFirstLabelEquiv, h2']
                    rw [hv1, hv2] at heq
                    exact False.elim (hnot ⟨i₁.1 - 1, by omega⟩ (Finset.mem_univ _) heq.symm)
                  · have hv1 : eHT.symm (g, t) i₁ = t ⟨i₁.1 - 1, by omega⟩ := by
                      simp [eHT, splitFirstLabelEquiv, h1]
                    have hv2 : eHT.symm (g, t) i₂ = t ⟨i₂.1 - 1, by omega⟩ := by
                      simp [eHT, splitFirstLabelEquiv, h2']
                    rw [hv1, hv2] at heq
                    have hsub := congrArg Fin.val (ht_inj heq)
                    dsimp at hsub
                    exact Fin.ext (by omega)
                rw [ite_eq_left hni, ite_eq_left hex, mul_comm]
              · rw [ite_eq_right hni]
                by_cases hex : ∃ i ∈ (Finset.univ : Finset (Fin (P.r z - 1))), g = t i
                · rw [ite_eq_left hex]
                  exact mul_nonneg (le_of_lt htp) (H.transP_nonneg x g)
                · rw [ite_eq_right hex, mul_zero]
            have hprob_le : prob (H.transP x) (fun g => ∃ i ∈ (Finset.univ : Finset (Fin (P.r z - 1))), g = t i) ≤
                ((P.r z - 1 : ℕ) : ℝ) * (H.c_lo * H.d)⁻¹ := by
              refine le_trans (prob_exists_finset_le (H.transP_isProb_of_degH_pos hx).1 _ _) ?_
              calc
                ∑ i : Fin (P.r z - 1), prob (H.transP x) (fun g => g = t i)
                    = ∑ i : Fin (P.r z - 1), H.transP x (t i) := by
                      refine Finset.sum_congr rfl fun i _ => ?_
                      unfold prob
                      dsimp only
                      rw [Finset.sum_eq_single (t i)]
                      · exact ite_eq_left rfl
                      · intro a _ hne; exact ite_eq_right hne
                      · intro h; exact False.elim (h (Finset.mem_univ _))
                _ ≤ ∑ _i : Fin (P.r z - 1), (H.c_lo * H.d)⁻¹ :=
                      Finset.sum_le_sum fun i _ => transP_le_inv_c_lo_mul_d H x (t i)
                _ = ((P.r z - 1 : ℕ) : ℝ) * (H.c_lo * H.d)⁻¹ := by simp
            exact le_trans hle_sum (mul_le_mul_of_nonneg_left hprob_le (le_of_lt htp))
          · rw [← ht0, zero_mul]
            have h0 : (∑ g : Fin n, if ¬Function.Injective (eHT.symm (g, t)) then
                H.transP x g * 0 else 0) = 0 := by simp
            exact le_of_eq h0
        calc
          ∑ t, ∑ g, (if ¬Function.Injective (eHT.symm (g, t)) then
              H.transP x g * S.conditionedListKernel (P.r z - 1) x t else 0)
              ≤ ∑ t, S.conditionedListKernel (P.r z - 1) x t *
                  (((P.r z - 1 : ℕ) : ℝ) * (H.c_lo * H.d)⁻¹) :=
                Finset.sum_le_sum fun t _ => hrow t
          _ = (∑ t, S.conditionedListKernel (P.r z - 1) x t) *
                (((P.r z - 1 : ℕ) : ℝ) * (H.c_lo * H.d)⁻¹) := (Finset.sum_mul _ _ _).symm
          _ = ((P.r z - 1 : ℕ) : ℝ) * (H.c_lo * H.d)⁻¹ := by
                rw [(S.conditionedListKernel_isProb hge2 hleq x).2, one_mul]
      refine le_trans hbound ?_
      have hle_num : ((P.r z - 1 : ℕ) : ℝ) ≤ ((q * q : ℕ) : ℝ) := by
        have h1 : P.r z - 1 ≤ q := by have := hr z; omega
        have h2 : q ≤ q * q := Nat.le_mul_self q
        exact_mod_cast le_trans h1 h2
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← mul_inv]
      exact mul_le_mul_of_nonneg_right hle_num (inv_nonneg.mpr (le_of_lt hden_pos))
  · simp only [↓reduceIte]
    by_cases hq : P.r z = q
    · simp only [hq, ↓reduceDIte]
      have h0 : prob (fun f : Fin (P.r z) → Fin n =>
          S.conditionedListKernel q x (f ∘ finCongr hq.symm)) (fun f => ¬Function.Injective f) = 0 := by
        unfold prob
        refine Finset.sum_eq_zero fun f _ => ?_
        by_cases hni : ¬Function.Injective f
        · rw [ite_eq_left hni]
          by_contra hne
          have hpos : 0 < S.conditionedListKernel q x (f ∘ finCongr hq.symm) :=
            lt_of_le_of_ne ((S.conditionedListKernel_isProb S.q_ge_two le_rfl x).1 _) (Ne.symm hne)
          have hinj := (S.conditionedListKernel_support S.q_ge_two le_rfl x hpos).1
          apply hni
          intro i₁ i₂ heq
          have := hinj (a₁ := finCongr hq i₁) (a₂ := finCongr hq i₂) (by simpa using heq)
          exact (finCongr hq).injective this
        · simp [hni]
      rw [h0]
      have hlo : 0 < H.c_lo := H.c_lo_pos
      have hd : 0 < H.d := H.d_pos
      positivity
    · simp only [hq, ↓reduceDIte]
      refine le_trans (prob_not_injective_prod_transP H hx) ?_
      exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hq2_ge (le_of_lt H.c_lo_pos))
        (le_of_lt H.d_pos)

/-- Self-collision bound for `modLabelKernels`: `Pr(¬Injective f) ≤ (q^2 / c_lo) / d`. -/
lemma prob_not_injective_modLabelKernels {I : Type} [Fintype I] [DecidableEq I] {n q : ℕ}
    (H : PrunedHost n) (S : ScoreSystem H q) (P : ConnectedPiece I)
    (hr : ∀ z, P.r z ≤ q) (y : I) (hy : P.r y = 2) (z : I) {x : Fin n} (hx : 0 < H.degH x) :
    prob (modLabelKernels H S P y hy z x) (fun f => ¬Function.Injective f) ≤
      ((q * q : ℕ) : ℝ) / H.c_lo / H.d := by
  classical
  unfold modLabelKernels
  by_cases hzy : z = y
  · subst hzy
    simp only [Function.update_self]
    have h0 : prob (condPairKernel H S P z hy x) (fun f => ¬Function.Injective f) = 0 := by
      unfold prob
      refine Finset.sum_eq_zero fun f _ => ?_
      by_cases hni : ¬Function.Injective f
      · rw [ite_eq_left hni]
        by_contra hne
        have hpos : 0 < condPairKernel H S P z hy x f :=
          lt_of_le_of_ne ((condPairKernel_isProb H S P z hy x).1 f) (Ne.symm hne)
        have hinj := (S.conditionedListKernel_support le_rfl S.q_ge_two x hpos).1
        apply hni
        intro i₁ i₂ heq
        have := hinj (a₁ := finCongr hy i₁) (a₂ := finCongr hy i₂) (by simpa using heq)
        exact (finCongr hy).injective this
      · simp [hni]
    rw [h0]
    have hlo : 0 < H.c_lo := H.c_lo_pos
    have hd : 0 < H.d := H.d_pos
    positivity
  · simp only [Function.update_of_ne hzy]
    exact prob_not_injective_stdLabelKernel H S P hr z hx

/-- Bridge from `Comparison.lemma_comparison` to `InductionInputs.lemma_comparison`. -/
theorem comparison_bridge (ctx : InductionContext)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (Ω : ProbSeq.{0}) (r0 m k_d k_u : ℕ) (bX : Bool)
    (hm_pos : 1 ≤ m) (hrm_le : r0 + m ≤ ctx.q) (_hku_le : k_u ≤ 1)
    (RemD : Fin k_d → ℕ → Type) [∀ i j, Fintype (RemD i j)]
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
    (E : ∀ j, Ω.Ω j → Prop)
    (hLd_prob : ∀ i j v, 0 < (ctx.H (φ j)).degH v → (ctx.H (φ j)).hostG.side v = !bX → IsProb (L_d i j v))
    (hLu_prob : ∀ i j v, 0 < (ctx.H (φ j)).degH v → (ctx.H (φ j)).hostG.side v = !bX → IsProb (L_u i j v))
    (hmarg : ∀ (j : ℕ) (x : Fin (ctx.n (φ j))) (d : Fin r0 → Fin (ctx.n (φ j)))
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
          (ctx.H (φ j)).transP (vu i) (gu i) * L_u i j (vu i) (ou i)))
    (_hE_pos : PositiveEvent Ω E)
    (hE_prop : ∀ j ω, E j ω →
      1 ≤ tau_val j ω ∧
      Function.Injective (Sum.elim (D_dir j ω) (Y_sel j ω)) ∧
      (ctx.S (φ j)).DeltaScore (X j ω) ≤ tau_val j ω ∧
      (∀ i : Fin k_d,
        (ctx.S (φ j)).DeltaScore (g_d i j ω) ≤ tau_val j ω ∧
        (ctx.S (φ j)).DeltaScore (g_d i j ω) ≤ (ctx.S (φ j)).DeltaScore (X j ω) ∧
        branchLogSlope (ctx.H (φ j)) (ctx.S (φ j)) (!bX) (L_d i j) (o_d i j ω) (X j ω) -
          rankXi ctx.lam ≤
        branchLogSlope (ctx.H (φ j)) (ctx.S (φ j)) (!bX) (L_d i j) (o_d i j ω) (g_d i j ω)) ∧
      (∀ i : Fin k_u, (ctx.S (φ j)).DeltaScore (g_u i j ω) ≤ tau_val j ω))
    (hdiff_d : ∀ i : Fin k_d, IsDiffuse Ω E (v_d i)
      (fun j ω => ((D_dir j ω, (fun l => (g_d l j ω, o_d l j ω)),
        (fun l => (g_u l j ω, o_u l j ω))), Y_sel j ω)))
    (hdiff_u : ∀ i : Fin k_u, IsDiffuse Ω E (v_u i)
      (fun j ω => ((D_dir j ω, (fun l => (g_d l j ω, o_d l j ω)),
        (fun l => (g_u l j ω, o_u l j ω))), Y_sel j ω))) :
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
            ∏ i : Fin m, (ctx.H (φ j)).nuClass (!bX) (Y_sel j ω i)) := by
  classical
  -- Step 1: Every `Ω.Ω j` is nonempty (since `∑ law = 1`), giving fallback values in `RemD`, `RemU`.
  have hΩ_ne : ∀ j, Nonempty (Ω.Ω j) := fun j => by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 := (Ω.isProb j).2
    simp at h0
  let ω0 : ∀ j, Ω.Ω j := fun j => (hΩ_ne j).some
  -- Extend `L_d i j v` and `L_u i j v` off `{v | 0 < degH v ∧ side v = !bX}` by point masses.
  let L_d' : ∀ j (i : Fin k_d), Fin (ctx.n (φ j)) → RemD i j → ℝ := fun j i v o =>
    if 0 < (ctx.H (φ j)).degH v ∧ (ctx.H (φ j)).hostG.side v = !bX then L_d i j v o
    else if o = o_d i j (ω0 j) then 1 else 0
  let L_u' : ∀ j (i : Fin k_u), Fin (ctx.n (φ j)) → RemU i j → ℝ := fun j i v o =>
    if 0 < (ctx.H (φ j)).degH v ∧ (ctx.H (φ j)).hostG.side v = !bX then L_u i j v o
    else if o = o_u i j (ω0 j) then 1 else 0
  have hLd'_prob : ∀ j i v, IsProb (L_d' j i v) := by
    intro j i v
    by_cases hv : 0 < (ctx.H (φ j)).degH v ∧ (ctx.H (φ j)).hostG.side v = !bX
    · refine ⟨fun o => by simp only [L_d', hv, and_self, ↓reduceIte]; exact (hLd_prob i j v hv.1 hv.2).1 o, ?_⟩
      simp only [L_d', hv, and_self, ↓reduceIte]
      exact (hLd_prob i j v hv.1 hv.2).2
    · refine ⟨fun o => by simp only [L_d', hv, ↓reduceIte]; split_ifs <;> positivity, ?_⟩
      simp only [L_d', hv, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hLu'_prob : ∀ j i v, IsProb (L_u' j i v) := by
    intro j i v
    by_cases hv : 0 < (ctx.H (φ j)).degH v ∧ (ctx.H (φ j)).hostG.side v = !bX
    · refine ⟨fun o => by simp only [L_u', hv, and_self, ↓reduceIte]; exact (hLu_prob i j v hv.1 hv.2).1 o, ?_⟩
      simp only [L_u', hv, and_self, ↓reduceIte]
      exact (hLu_prob i j v hv.1 hv.2).2
    · refine ⟨fun o => by simp only [L_u', hv, ↓reduceIte]; split_ifs <;> positivity, ?_⟩
      simp only [L_u', hv, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  let t : ℕ := ctx.q - r0
  let cfg : ∀ j, ComparisonCfg (ctx.n (φ j)) ctx.q r0 m t k_d k_u := fun j => {
    H := ctx.H (φ j)
    S := ctx.S (φ j)
    b_X := bX
    hr_t := by omega
    hm_pos := hm_pos
    hm_le_t := by omega
    β_d := fun i => RemD i j
    L_d := L_d' j
    hL_d := hLd'_prob j
    β_u := fun i => RemU i j
    L_u := L_u' j
    hL_u := hLu'_prob j
  }
  -- Step 2: Check `hmarg_cfg` by rearranging the marginal tuple and noting `L_d' = L_d` on positive support.
  let O_fn : ∀ j, Ω.Ω j → ObsRec (cfg j) := fun j ω =>
    ((D_dir j ω, (fun i => (g_d i j ω, o_d i j ω)), (fun i => (g_u i j ω, o_u i j ω))), Y_sel j ω)
  have hmarg_cfg : ∀ j,
      marginal (Ω.law j) (fun ω => (X j ω, (fun i => v_d i j ω), (fun i => v_u i j ω), O_fn j ω)) =
        margJointLaw (cfg j) := by
    intro j
    funext ⟨x, vd, vu, ⟨⟨d, gdod, guou⟩, y⟩⟩
    have hiff : ∀ ω : Ω.Ω j,
        (X j ω, (fun i => v_d i j ω), (fun i => v_u i j ω), O_fn j ω) =
          (x, vd, vu, ((d, gdod, guou), y)) ↔
        (X j ω, D_dir j ω, Y_sel j ω,
          (fun i => (v_d i j ω, g_d i j ω, o_d i j ω)),
          (fun i => (v_u i j ω, g_u i j ω, o_u i j ω))) =
        (x, d, y, (fun i => (vd i, (gdod i).1, (gdod i).2)),
          (fun i => (vu i, (guou i).1, (guou i).2))) := by
      intro ω
      constructor
      · intro h
        have hx := congrArg Prod.fst h
        have hvd := congrArg (fun p => p.2.1) h
        have hvu := congrArg (fun p => p.2.2.1) h
        have hd := congrArg (fun p => p.2.2.2.1.1) h
        have hgd := congrArg (fun p => p.2.2.2.1.2.1) h
        have hgu := congrArg (fun p => p.2.2.2.1.2.2) h
        have hy := congrArg (fun p => p.2.2.2.2) h
        refine Prod.ext hx (Prod.ext hd (Prod.ext hy (Prod.ext ?_ ?_)))
        · funext i
          have h1 := congrFun hvd i
          have h2 := congrFun hgd i
          exact Prod.ext h1 (Prod.ext (congrArg Prod.fst h2) (congrArg Prod.snd h2))
        · funext i
          have h1 := congrFun hvu i
          have h2 := congrFun hgu i
          exact Prod.ext h1 (Prod.ext (congrArg Prod.fst h2) (congrArg Prod.snd h2))
      · intro h
        have hx := congrArg Prod.fst h
        have hd := congrArg (fun p => p.2.1) h
        have hy := congrArg (fun p => p.2.2.1) h
        have hD := congrArg (fun p => p.2.2.2.1) h
        have hU := congrArg (fun p => p.2.2.2.2) h
        refine Prod.ext hx (Prod.ext (funext fun i => congrArg Prod.fst (congrFun hD i))
          (Prod.ext (funext fun i => congrArg Prod.fst (congrFun hU i))
            (Prod.ext (Prod.ext hd (Prod.ext
              (funext fun i => Prod.ext (congrArg (fun q => q.2.1) (congrFun hD i))
                (congrArg (fun q => q.2.2) (congrFun hD i)))
              (funext fun i => Prod.ext (congrArg (fun q => q.2.1) (congrFun hU i))
                (congrArg (fun q => q.2.2) (congrFun hU i))))) hy)))
    have hmeq : marginal (Ω.law j)
          (fun ω => (X j ω, (fun i => v_d i j ω), (fun i => v_u i j ω), O_fn j ω))
          (x, vd, vu, ((d, gdod, guou), y)) =
        marginal (Ω.law j)
          (fun ω => (X j ω, D_dir j ω, Y_sel j ω,
            (fun i => (v_d i j ω, g_d i j ω, o_d i j ω)),
            (fun i => (v_u i j ω, g_u i j ω, o_u i j ω))))
          (x, d, y, (fun i => (vd i, (gdod i).1, (gdod i).2)),
            (fun i => (vu i, (guou i).1, (guou i).2))) := by
      unfold marginal
      refine Finset.sum_congr rfl fun ω _ => by simp [hiff ω]
    rw [hmeq, hmarg j x d y vd (fun i => (gdod i).1) (fun i => (gdod i).2)
      vu (fun i => (guou i).1) (fun i => (guou i).2)]
    unfold margJointLaw margOmegaWeight
    dsimp only [cfg]
    by_cases hnu : (ctx.H (φ j)).nuClass bX x = 0
    · simp [hnu]
    · have hnu_pos : 0 < (ctx.H (φ j)).nuClass bX x :=
        lt_of_le_of_ne ((ctx.H (φ j)).nuClass_nonneg bX x) (Ne.symm hnu)
      have hx_side : (ctx.H (φ j)).hostG.side x = bX := by
        unfold PrunedHost.nuClass at hnu_pos
        split_ifs at hnu_pos with hs
        · exact hs
        · exact False.elim (lt_irrefl 0 hnu_pos)
      have hD_eq : (∏ i : Fin k_d, (ctx.H (φ j)).transP x (vd i) *
            (ctx.H (φ j)).transP (vd i) (gdod i).1 * L_d i j (vd i) (gdod i).2) =
          ∏ i : Fin k_d, (ctx.H (φ j)).transP x (vd i) *
            (ctx.H (φ j)).transP (vd i) (gdod i).1 * L_d' j i (vd i) (gdod i).2 := by
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases ht : (ctx.H (φ j)).transP x (vd i) = 0
        · simp [ht]
        · have htp : 0 < (ctx.H (φ j)).transP x (vd i) :=
            lt_of_le_of_ne ((ctx.H (φ j)).transP_nonneg _ _) (Ne.symm ht)
          have hadj := (ctx.H (φ j)).adj_of_transP_pos htp
          have hdeg : 0 < (ctx.H (φ j)).degH (vd i) :=
            (ctx.H (φ j)).degH_pos_of_adj ((ctx.H (φ j)).subH.symm.symm _ _ hadj)
          have hside : (ctx.H (φ j)).hostG.side (vd i) = !bX :=
            Bool.eq_not_of_ne ((hx_side ▸ (ctx.H (φ j)).hostG.proper ((ctx.H (φ j)).subH_le hadj)).symm)
          simp only [L_d', hdeg, hside, and_self, ↓reduceIte]
      have hU_eq : (∏ i : Fin k_u, (ctx.H (φ j)).transP x (vu i) *
            (ctx.H (φ j)).transP (vu i) (guou i).1 * L_u i j (vu i) (guou i).2) =
          ∏ i : Fin k_u, (ctx.H (φ j)).transP x (vu i) *
            (ctx.H (φ j)).transP (vu i) (guou i).1 * L_u' j i (vu i) (guou i).2 := by
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases ht : (ctx.H (φ j)).transP x (vu i) = 0
        · simp [ht]
        · have htp : 0 < (ctx.H (φ j)).transP x (vu i) :=
            lt_of_le_of_ne ((ctx.H (φ j)).transP_nonneg _ _) (Ne.symm ht)
          have hadj := (ctx.H (φ j)).adj_of_transP_pos htp
          have hdeg : 0 < (ctx.H (φ j)).degH (vu i) :=
            (ctx.H (φ j)).degH_pos_of_adj ((ctx.H (φ j)).subH.symm.symm _ _ hadj)
          have hside : (ctx.H (φ j)).hostG.side (vu i) = !bX :=
            Bool.eq_not_of_ne ((hx_side ▸ (ctx.H (φ j)).hostG.proper ((ctx.H (φ j)).subH_le hadj)).symm)
          simp only [L_u', hdeg, hside, and_self, ↓reduceIte]
      rw [hD_eq, hU_eq]
      ring
  -- Step 3: Restrict `E` to `E' := E ∧ 0 < margJointLaw (state ω)` (zero probability loss!),
  -- so `X j ω` and `g_d i j ω` lie on side `bX` and `branchLogSlope` with `L_d'` agrees with `L_d`!
  let stateFn : ∀ j, Ω.Ω j → MargState (cfg j) := fun j ω =>
    (X j ω, (fun i => v_d i j ω), (fun i => v_u i j ω), O_fn j ω)
  let E' : ∀ j, Ω.Ω j → Prop := fun j ω => E j ω ∧ 0 < margJointLaw (cfg j) (stateFn j ω)
  have hE'_loss : ∀ j, prob (Ω.law j) (fun ω => E j ω ∧ ¬E' j ω) = 0 := by
    intro j
    have hle : prob (Ω.law j) (fun ω => E j ω ∧ ¬E' j ω) ≤
        prob (Ω.law j) (fun ω => margJointLaw (cfg j) (stateFn j ω) = 0) :=
      prob_mono (Ω.isProb j).1 fun ω ⟨hEω, hnot⟩ =>
        le_antisymm (not_lt.mp fun hp => hnot ⟨hEω, hp⟩) (margJointLaw_nonneg (cfg j) (stateFn j ω))
    have hcomp : prob (Ω.law j) (fun ω => margJointLaw (cfg j) (stateFn j ω) = 0) =
        prob (margJointLaw (cfg j)) (fun st => margJointLaw (cfg j) st = 0) := by
      rw [prob_comp_eq_prob_marginal (Ω.law j) (stateFn j) (fun st => margJointLaw (cfg j) st = 0),
        hmarg_cfg j]
    have h0 : prob (margJointLaw (cfg j)) (fun st => margJointLaw (cfg j) st = 0) = 0 := by
      unfold prob
      refine Finset.sum_eq_zero fun st _ => by split_ifs with h <;> simp [h]
    have hnn := prob_nonneg (Ω.isProb j).1 (fun ω => E j ω ∧ ¬E' j ω)
    linarith
  -- Show `branchLogSlope ... (L_d' j i) ... u = branchLogSlope ... (L_d i j) ... u` whenever `side u = bX`.
  have hslope_eq : ∀ j (i : Fin k_d) (o : RemD i j) (u : Fin (ctx.n (φ j))),
      (ctx.H (φ j)).hostG.side u = bX →
      branchLogSlope (ctx.H (φ j)) (ctx.S (φ j)) (!bX) (L_d' j i) o u =
        branchLogSlope (ctx.H (φ j)) (ctx.S (φ j)) (!bX) (L_d i j) o u := by
    intro j i o u hu
    unfold branchLogSlope branchSmoothRatio branchLikRatio branchSigma1
    have hnum : (∑ v : Fin (ctx.n (φ j)), (ctx.H (φ j)).transP u v * L_d' j i v o) =
        ∑ v : Fin (ctx.n (φ j)), (ctx.H (φ j)).transP u v * L_d i j v o := by
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases ht : (ctx.H (φ j)).transP u v = 0
      · simp [ht]
      · have htp : 0 < (ctx.H (φ j)).transP u v :=
          lt_of_le_of_ne ((ctx.H (φ j)).transP_nonneg _ _) (Ne.symm ht)
        have hadj := (ctx.H (φ j)).adj_of_transP_pos htp
        have hdeg : 0 < (ctx.H (φ j)).degH v :=
          (ctx.H (φ j)).degH_pos_of_adj ((ctx.H (φ j)).subH.symm.symm _ _ hadj)
        have hside : (ctx.H (φ j)).hostG.side v = !bX :=
          Bool.eq_not_of_ne ((hu ▸ (ctx.H (φ j)).hostG.proper ((ctx.H (φ j)).subH_le hadj)).symm)
        simp only [L_d', hdeg, hside, and_self, ↓reduceIte]
    have hden : (∑ v : Fin (ctx.n (φ j)), (ctx.H (φ j)).nuClass (!bX) v * L_d' j i v o) =
        ∑ v : Fin (ctx.n (φ j)), (ctx.H (φ j)).nuClass (!bX) v * L_d i j v o := by
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hnu : (ctx.H (φ j)).nuClass (!bX) v = 0
      · simp [hnu]
      · have hnu_pos : 0 < (ctx.H (φ j)).nuClass (!bX) v :=
          lt_of_le_of_ne ((ctx.H (φ j)).nuClass_nonneg _ _) (Ne.symm hnu)
        have hdeg : 0 < (ctx.H (φ j)).degH v := by
          by_contra h0; have h0' : (ctx.H (φ j)).degH v = 0 := by omega
          unfold PrunedHost.nuClass PrunedHost.nu at hnu_pos; simp [h0'] at hnu_pos
        have hside : (ctx.H (φ j)).hostG.side v = !bX := by
          unfold PrunedHost.nuClass at hnu_pos
          split_ifs at hnu_pos with hs
          · exact hs
          · exact False.elim (lt_irrefl 0 hnu_pos)
        simp only [L_d', hdeg, hside, and_self, ↓reduceIte]
    rw [hnum, hden]
  -- Step 4: Verify `hnp2` (`n * p^2 ≥ 1` eventually, since `3 ≤ λ`, `p → 0`, `M = n p^λ → ∞`).
  have hnp2 : m < t → ∃ c_np2 : ℝ, 0 < c_np2 ∧ ∃ j_np : ℕ,
      ∀ j ≥ j_np, c_np2 ≤ (ctx.n (φ j) : ℝ) * (cfg j).H.p ^ 2 := by
    intro _
    obtain ⟨j_p, hj_p⟩ := Metric.tendsto_atTop.mp (ctx.p_tendsto_zero.comp hφ.tendsto_atTop) 1 zero_lt_one
    obtain ⟨j_M, hj_M⟩ := Filter.eventually_atTop.mp
      (Filter.tendsto_atTop.mp (ctx.M_tendsto_atTop.comp hφ.tendsto_atTop) 1)
    refine ⟨1, zero_lt_one, max j_p j_M, fun j hj => ?_⟩
    have hp_lt : (ctx.H (φ j)).p < 1 := by
      have h1 := hj_p j (le_trans (le_max_left _ _) hj)
      dsimp only [Function.comp_def] at h1
      rw [Real.dist_eq, sub_zero, abs_of_pos (ctx.H (φ j)).p_pos] at h1
      exact h1
    have hM_ge : 1 ≤ (ctx.H (φ j)).M ctx.lam := hj_M j (le_trans (le_max_right _ _) hj)
    have hpow : (ctx.H (φ j)).p ^ ctx.lam ≤ (ctx.H (φ j)).p ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (ctx.H (φ j)).p_pos (le_of_lt hp_lt)
        (by linarith [ctx.three_le_lam])
    rw [Real.rpow_two] at hpow
    unfold PrunedHost.M at hM_ge
    exact le_trans hM_ge (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _))
  have hξ_nn : 0 ≤ rankXi ctx.lam := le_of_lt (by
    unfold rankXi
    exact xi_pos ctx.three_le_q (epsOfLam_mem_Ioc ctx.lam_nonneg).2)
  -- Step 5: Apply `Comparison.lemma_comparison` on `E'`.
  have hcomp := lemma_comparison cfg ctx.c_lo_min_pos ctx.c_hi_max_pos ctx.c_edge_min_pos
    (fun j => ctx.c_lo_le (φ j)) (fun j => ctx.c_hi_le (φ j)) (fun j => ctx.c_edge_le (φ j))
    hnp2 hξ_nn Ω X (fun j ω i => v_d i j ω) (fun j ω i => v_u i j ω) O_fn hmarg_cfg E' tau_val
    (fun j ω hω => by
      have hinj := (hE_prop j ω hω.1).2.1
      refine ⟨fun i₁ i₂ heq => ?_, fun i₁ i₂ heq => ?_, fun i₁ i₂ heq => ?_⟩
      · have h := hinj (a₁ := Sum.inl i₁) (a₂ := Sum.inl i₂) (by simpa using heq)
        exact Sum.inl.inj h
      · have h := hinj (a₁ := Sum.inr i₁) (a₂ := Sum.inr i₂) (by simpa using heq)
        exact Sum.inr.inj h
      · have h := hinj (a₁ := Sum.inl i₁) (a₂ := Sum.inr i₂) (by simpa using heq)
        exact nomatch h)
    (fun j ω hω => (hE_prop j ω hω.1).2.2.1)
    (fun j ω hω i => by
      have hpos := hω.2
      unfold margJointLaw margOmegaWeight at hpos
      have hnu_pos : 0 < (ctx.H (φ j)).nuClass bX (X j ω) := by
        by_contra h0
        have h0' : (ctx.H (φ j)).nuClass bX (X j ω) = 0 :=
          le_antisymm (not_lt.mp h0) ((ctx.H (φ j)).nuClass_nonneg _ _)
        dsimp only [O_fn, stateFn, cfg] at hpos
        simp [h0'] at hpos
      have hx_side : (ctx.H (φ j)).hostG.side (X j ω) = bX := by
        unfold PrunedHost.nuClass at hnu_pos
        split_ifs at hnu_pos with hs
        · exact hs
        · exact False.elim (lt_irrefl 0 hnu_pos)
      have hdi_pos : 0 < (ctx.H (φ j)).transP (X j ω) (v_d i j ω) *
          (ctx.H (φ j)).transP (v_d i j ω) (g_d i j ω) * L_d' j i (v_d i j ω) (o_d i j ω) := by
        by_contra h0
        have h0' : (ctx.H (φ j)).transP (X j ω) (v_d i j ω) *
            (ctx.H (φ j)).transP (v_d i j ω) (g_d i j ω) * L_d' j i (v_d i j ω) (o_d i j ω) = 0 :=
          le_antisymm (not_lt.mp h0) (mul_nonneg (mul_nonneg ((ctx.H (φ j)).transP_nonneg _ _)
            ((ctx.H (φ j)).transP_nonneg _ _)) ((hLd'_prob j i _).1 _))
        have hp0 : ∏ l : Fin k_d, (ctx.H (φ j)).transP (X j ω) (v_d l j ω) *
            (ctx.H (φ j)).transP (v_d l j ω) (g_d l j ω) * L_d' j l (v_d l j ω) (o_d l j ω) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) h0'
        dsimp only [O_fn, stateFn, cfg] at hpos
        rw [hp0] at hpos
        simp at hpos
      have ht1 : 0 < (ctx.H (φ j)).transP (X j ω) (v_d i j ω) := by
        by_contra h0
        have h0' : (ctx.H (φ j)).transP (X j ω) (v_d i j ω) = 0 :=
          le_antisymm (not_lt.mp h0) ((ctx.H (φ j)).transP_nonneg _ _)
        rw [h0', zero_mul, zero_mul] at hdi_pos; exact lt_irrefl 0 hdi_pos
      have ht2 : 0 < (ctx.H (φ j)).transP (v_d i j ω) (g_d i j ω) := by
        by_contra h0
        have h0' : (ctx.H (φ j)).transP (v_d i j ω) (g_d i j ω) = 0 :=
          le_antisymm (not_lt.mp h0) ((ctx.H (φ j)).transP_nonneg _ _)
        rw [h0', mul_zero, zero_mul] at hdi_pos; exact lt_irrefl 0 hdi_pos
      have hvd_side : (ctx.H (φ j)).hostG.side (v_d i j ω) = !bX :=
        Bool.eq_not_of_ne ((hx_side ▸ (ctx.H (φ j)).hostG.proper
          ((ctx.H (φ j)).subH_le ((ctx.H (φ j)).adj_of_transP_pos ht1))).symm)
      have hgd_side : (ctx.H (φ j)).hostG.side (g_d i j ω) = bX := by
        have hne := (ctx.H (φ j)).hostG.proper ((ctx.H (φ j)).subH_le ((ctx.H (φ j)).adj_of_transP_pos ht2))
        rw [hvd_side] at hne
        simpa using Bool.eq_not_of_ne hne.symm
      have hi := (hE_prop j ω hω.1).2.2.2.1 i
      refine ⟨hi.2.1, ?_⟩
      change branchLogSlope (ctx.H (φ j)) (ctx.S (φ j)) (!bX) (L_d' j i) (o_d i j ω) (X j ω) -
          rankXi ctx.lam ≤
        branchLogSlope (ctx.H (φ j)) (ctx.S (φ j)) (!bX) (L_d' j i) (o_d i j ω) (g_d i j ω)
      rw [hslope_eq j i (o_d i j ω) (X j ω) hx_side, hslope_eq j i (o_d i j ω) (g_d i j ω) hgd_side]
      exact hi.2.2)
    (fun j ω hω i => (hE_prop j ω hω.1).2.2.2.2 i)
    (fun i => (hdiff_d i).mono_event fun _ _ h => h.1)
    (fun i => (hdiff_u i).mono_event fun _ _ h => h.1)
  rcases hcomp with ⟨hmu_prob, hmu_eq, hloss_E'⟩
  refine ⟨fun j => muComp (cfg j), hmu_prob, fun hmt => ?_, ?_⟩
  · refine ⟨fun i j => downwardCompLaw (cfg j).H (!(cfg j).b_X) ((cfg j).L_d i),
      fun i j => upwardCompLaw (cfg j).H (!(cfg j).b_X) ((cfg j).L_u i),
      fun i j => downwardCompLaw_isProb (cfg j).H (!(cfg j).b_X) ((cfg j).hL_d i),
      fun i j => upwardCompLaw_isProb (cfg j).H (!(cfg j).b_X) ((cfg j).hL_u i),
      fun j ω_obs => by dsimp only; rw [hmu_eq hmt j]; rfl⟩
  · intro η hη
    obtain ⟨C, hC_pos, j₀, hj₀⟩ := hloss_E' η hη
    refine ⟨C, hC_pos, j₀, fun j hj => ?_⟩
    have hbound : prob (Ω.law j) (fun ω => E' j ω ∧
        ¬(marginal (Ω.law j) (O_fn j) (O_fn j ω) ≤
          C * ((tau_val j ω) ^ (comparisonKappa ctx.q (gamma ctx.q + rankXi ctx.lam) m t k_d k_u) *
              (muComp (cfg j) (O_fn j ω).1 *
                ∏ i : Fin m, (cfg j).H.nuClass (!(cfg j).b_X) ((O_fn j ω).2 i))))) ≤ η :=
      hj₀ j hj
    have hκ_eq : comparisonKappa ctx.q (gamma ctx.q + rankXi ctx.lam) m t k_d k_u =
        ((m : ℝ) / ((ctx.q - r0 : ℕ) : ℝ)) *
          (1 + rankAlpha ctx.lam * (k_d : ℝ) + 2 * gamma ctx.q * (k_u : ℝ)) := by
      unfold comparisonKappa rankAlpha alpha rankXi InductionContext.q t
      rfl
    have hsplit : prob (Ω.law j) (fun ω => E j ω ∧
          ¬(marginal (Ω.law j) (O_fn j) (O_fn j ω) ≤
            C * ((tau_val j ω) ^ (((m : ℝ) / ((ctx.q - r0 : ℕ) : ℝ)) *
                  (1 + rankAlpha ctx.lam * (k_d : ℝ) + 2 * gamma ctx.q * (k_u : ℝ))) *
                muComp (cfg j) (D_dir j ω, (fun l => (g_d l j ω, o_d l j ω)),
                  (fun l => (g_u l j ω, o_u l j ω))) *
                ∏ i : Fin m, (ctx.H (φ j)).nuClass (!bX) (Y_sel j ω i)))) ≤
        prob (Ω.law j) (fun ω => E j ω ∧ ¬E' j ω) +
        prob (Ω.law j) (fun ω => E' j ω ∧
          ¬(marginal (Ω.law j) (O_fn j) (O_fn j ω) ≤
            C * ((tau_val j ω) ^ (comparisonKappa ctx.q (gamma ctx.q + rankXi ctx.lam) m t k_d k_u) *
                (muComp (cfg j) (O_fn j ω).1 *
                  ∏ i : Fin m, (cfg j).H.nuClass (!(cfg j).b_X) ((O_fn j ω).2 i))))) := by
      refine le_trans (prob_mono (Ω.isProb j).1 fun ω ⟨hEω, hnot⟩ => ?_) (prob_or_le (Ω.isProb j).1 _ _)
      by_cases hE'ω : E' j ω
      · refine Or.inr ⟨hE'ω, ?_⟩
        rw [hκ_eq]
        dsimp only [O_fn, cfg]
        intro hle
        apply hnot
        linarith [show C * ((tau_val j ω) ^ (((m : ℝ) / ((ctx.q - r0 : ℕ) : ℝ)) *
            (1 + rankAlpha ctx.lam * (k_d : ℝ) + 2 * gamma ctx.q * (k_u : ℝ))) *
            (muComp (cfg j) (D_dir j ω, (fun l => (g_d l j ω, o_d l j ω)),
              (fun l => (g_u l j ω, o_u l j ω))) *
            ∏ i : Fin m, (ctx.H (φ j)).nuClass (!bX) (Y_sel j ω i))) =
          C * ((tau_val j ω) ^ (((m : ℝ) / ((ctx.q - r0 : ℕ) : ℝ)) *
            (1 + rankAlpha ctx.lam * (k_d : ℝ) + 2 * gamma ctx.q * (k_u : ℝ))) *
            muComp (cfg j) (D_dir j ω, (fun l => (g_d l j ω, o_d l j ω)),
              (fun l => (g_u l j ω, o_u l j ω))) *
            ∏ i : Fin m, (ctx.H (φ j)).nuClass (!bX) (Y_sel j ω i)) by ring]
      · exact Or.inl ⟨hEω, hE'ω⟩
    rw [hE'_loss j, zero_add] at hsplit
    exact le_trans hsplit hbound

/-- Rules out any minimal counterexample `mc` for `3 ≤ λ` (`q = ⌊λ⌋ ≥ 3`, `powers.tex`, §§4–8). -/
theorem no_minimal_counterexample_q_ge_3_of_mc {lam : ℝ} (hlam_ge : 3 ≤ lam)
    (mc : MinimalCounterexample lam) : False := by
  classical
  let q : ℕ := Nat.floor lam
  have hq3 : 3 ≤ q := (Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast hlam_ge)
  have hq2 : 2 ≤ q := by omega
  -- Step 1: Prune `mc` and build uniform score systems on a shifted subsequence `seq1`.
  obtain ⟨seq0, _, hdegG_lo0⟩ := prune_counterexample_seq mc
  obtain ⟨φ₁, hφ₁, hp1, hdegG_lo1, S1, hc_unif1⟩ :=
    buildScoreSystem_seq seq0 (q := q) hq2 seq0.c_lo_lb_pos hdegG_lo0
  let seq1 := seq0.subseq hφ₁
  let origin : Fin mc.m := ⟨0, by have := mc.m_ge_two; omega⟩
  have hr_le : ∀ z : Fin mc.m, mc.piece.r z ≤ q := fun z => mc.piece.r_le_floor_of_bal mc.bal z
  have hpendant_q : ∀ z : Fin mc.m, mc.piece.IsPendant z → mc.piece.r z = q := fun _ hz =>
    pendant_roots_eq_floor hz
  have hreg1 : DiffuseComponentHasFork mc.piece mc.flip seq1.H :=
    diffuseComponentHasFork_of_seq seq1 seq0.c_lo_lb_pos hdegG_lo1
  -- Step 2: Order edges (`eq:ordered`) and extract `sideA` containing a pendant.
  obtain ⟨sideA, φ₂, H_ord, S_ord, hφ₂, hpA, hG_ord, hd_ord, _, hclo_ord, hcedge_ord,
      _, hunif_ord, hord, _⟩ :=
    ordered_host_and_pendant_in_A seq1.H S1 mc.piece origin mc.flip mc.bal hr_le hpendant_q
      hreg1 seq1.c_lo_lb_pos seq1.c_edge_lb_pos (scoreUnifConst_pos seq0.c_lo_lb_pos q)
      seq1.c_lo_ge seq1.c_hi_le seq1.c_edge_ge hc_unif1 hp1 seq1.M_tendsto
  -- Wrap `H_ord` into a `CounterexampleSeq mc` (`seq_ord`) and transport `S_ord` to `seq_ord.H`.
  let seq_ord := counterexampleSeq_of_subHost seq1 hφ₂ H_ord hG_ord hd_ord
    (by linarith [seq1.c_edge_lb_pos]) (by linarith [seq1.c_edge_lb_pos]) hclo_ord hcedge_ord
  let S_ord_w : ∀ k, ScoreSystem (seq_ord.H k) q := fun k => {
    q_ge_two := (S_ord k).q_ge_two
    mu := (S_ord k).mu
    mu_isProb := (S_ord k).mu_isProb
    mu_support := (S_ord k).mu_support
    c_unif := (S_ord k).c_unif
    c_unif_pos := (S_ord k).c_unif_pos
    W_lower := (S_ord k).W_lower
    eq_delta := (S_ord k).eq_delta
  }
  have hord_w : ∀ k, IsOrderedHost (seq_ord.H k) (S_ord_w k) sideA := fun k => hord k
  have hdegG_lo_ord : ∀ k (v : Fin (seq_ord.n k)),
      seq0.c_lo_lb * (seq_ord.H k).d ≤ ((seq_ord.H k).degG v : ℝ) := by
    intro k v
    change seq0.c_lo_lb * (H_ord k).d ≤ ((H_ord k).degG v : ℝ)
    have h1 : ((H_ord k).degG v : ℝ) = ((seq1.H (φ₂ k)).degG v : ℝ) := by
      unfold PrunedHost.degG; rw [hG_ord k]
    rw [h1, hd_ord k]
    exact hdegG_lo1 (φ₂ k) v
  -- Step 3: Normalize `isA` so that class `A` (`P.isA z = true`) corresponds to host side `sideA = !flip`.
  let b_flip : Bool := xor (!mc.flip) sideA
  let P : ConnectedPiece (Fin mc.m) := mc.piece.flipABIf b_flip
  let flip : Bool := xor mc.flip b_flip
  have hhostA_eq : (!flip) = sideA := by
    dsimp only [flip, b_flip]
    cases mc.flip <;> cases sideA <;> decide
  have hisA_iff : ∀ z : Fin mc.m, P.isA z = true ↔ xor (mc.piece.isA z) mc.flip = sideA := by
    intro z
    rw [← hhostA_eq, ← mc.piece.flipABIf_hostSide mc.flip b_flip z]
    exact (xor_eq_not_iff (P.isA z) flip).symm
  -- Build `ctx : InductionContext`.
  let ctx : InductionContext := {
    I := Fin mc.m
    P := P
    origin := origin
    flip := flip
    lam := lam
    q_ge_three := hq3
    hbal := mc.bal
    pendant_roots := hpendant_q
    exists_pendant_A := by
      rcases hpA with ⟨v, hv_pend, hv_side⟩
      exact ⟨v, hv_pend, (hisA_iff v).mpr hv_side⟩
    n := seq_ord.n
    H := seq_ord.H
    S := S_ord_w
    c_lo_min := seq_ord.c_lo_lb
    c_hi_max := seq_ord.c_hi_ub
    c_edge_min := seq_ord.c_edge_lb
    c_G_max := seq_ord.c_G_ub
    c_unif_min := scoreUnifConst seq0.c_lo_lb q
    c_lo_min_pos := seq_ord.c_lo_lb_pos
    c_hi_max_pos := seq_ord.c_hi_ub_pos
    c_edge_min_pos := seq_ord.c_edge_lb_pos
    c_G_max_pos := seq_ord.c_G_ub_pos
    c_unif_min_pos := scoreUnifConst_pos seq0.c_lo_lb_pos q
    c_lo_le := seq_ord.c_lo_ge
    c_hi_le := seq_ord.c_hi_le
    c_edge_le := seq_ord.c_edge_ge
    c_G_le := seq_ord.c_G_le
    c_unif_le := hunif_ord
    p_tendsto_zero := seq_ord.p_tendsto
    M_tendsto_atTop := seq_ord.M_tendsto
  }
  -- Step 4: Pick a `B`-vertex `z₀ : Fin mc.m` (`P.isA z₀ = false`), which exists since `mc.m ≥ 2`.
  have hex_B : ∃ z₀ : Fin mc.m, P.isA z₀ = false := by
    let v1 : Fin mc.m := ⟨1, by have := mc.m_ge_two; omega⟩
    have hv1_ne : origin ≠ v1 := by
      intro h; have := congrArg Fin.val h; dsimp [v1, origin] at this; omega
    obtain ⟨p, _, _⟩ := P.isTree.existsUnique_path origin v1
    have hstep : ∀ u : Fin mc.m, origin ≠ u → P.tree.Walk origin u → ∃ w : Fin mc.m, P.tree.Adj origin w := by
      intro u hne q_walk
      cases q_walk with
      | nil => exact False.elim (hne rfl)
      | @cons _ w _ hadj _ => exact ⟨w, hadj⟩
    rcases hstep v1 hv1_ne p with ⟨w, hadj⟩
    have hne := P.proper hadj
    cases h1 : P.isA origin
    · exact ⟨origin, h1⟩
    · cases h2 : P.isA w
      · exact ⟨w, h2⟩
      · exact False.elim (hne (h1.trans h2.symm))
  obtain ⟨z₀, hz₀B⟩ := hex_B
  have hz₀_side : xor (P.isA z₀) flip ≠ !flip := by
    intro h
    have ht := (xor_eq_not_iff (P.isA z₀) flip).mp h
    rw [hz₀B] at ht
    exact Bool.false_ne_true ht
  -- Step 5: Verify `PendantStarBound` on `seq_ord` and `sideA = ctx.hostA`.
  have hpStar := pendantStarBound_of_seq seq_ord rfl sideA hpA
  -- Step 6: Build `inp : InductionInputs ctx`!
  have hCself_nn : 0 ≤ ((q * q : ℕ) : ℝ) / seq_ord.c_lo_lb := by
    have := seq_ord.c_lo_lb_pos; positivity
  have hξ_pos : 0 < rankXi lam := by
    unfold rankXi
    exact xi_pos hq3 (epsOfLam_mem_Ioc (by linarith)).2
  -- Show `ctx.stdExpLaw j = walkLabelLaw (seq_ord.H j) P origin flip (mainLabelScheme ...)` pointwise!
  have hstd_eq_main : ∀ j ω,
      ctx.stdExpLaw j ω =
        walkLabelLaw (seq_ord.H j) P origin flip
          (mainLabelScheme (seq_ord.H j) (S_ord_w j) P flip (!flip) hr_le) ω := by
    intro j ω
    unfold InductionContext.stdExpLaw jointExpLaw walkLabelLaw kernelBind indepLabelLaw
    congr 1
    refine Finset.prod_congr rfl fun z _ => ?_
    exact (mainLabelScheme_K_eq_stdLabelKernel (seq_ord.H j) (S_ord_w j) P flip hr_le z (ω.1 z) (ω.2 z)).symm
  let inp : InductionInputs ctx := {
    distinct_std := by
      have hK_valid : ∀ j, IsValidKernels (seq_ord.H j) mc.piece mc.flip
          (stdLabelKernel (seq_ord.H j) (S_ord_w j) P) := fun j =>
        (mc.piece.flipABIf_isValidKernels (seq_ord.H j) mc.flip b_flip _).mp
          (stdLabelKernel_isValid (seq_ord.H j) (S_ord_w j) P flip hr_le)
      have htend := tendsto_not_allDistinct_of_self_coll seq_ord origin seq0.c_lo_lb_pos hdegG_lo_ord
        (fun j => stdLabelKernel (seq_ord.H j) (S_ord_w j) P) hK_valid hCself_nn
        (fun j z x hx _ => by
          refine le_trans (prob_not_injective_stdLabelKernel (seq_ord.H j) (S_ord_w j) P hr_le z hx) ?_
          exact div_le_div_of_nonneg_right
            (div_le_div_of_nonneg_left (Nat.cast_nonneg _) seq_ord.c_lo_lb_pos (seq_ord.c_lo_ge j))
            (le_of_lt (seq_ord.H j).d_pos))
      refine htend.congr fun j => prob_congr (fun ω => ?_) (fun _ => Iff.rfl)
      exact (congrFun (mc.piece.flipABIf_jointExpLaw (seq_ord.H j) origin mc.flip b_flip _) ω).symm
    distinct_mod := fun y hy => by
      have hK_valid : ∀ j, IsValidKernels (seq_ord.H j) mc.piece mc.flip
          (modLabelKernels (seq_ord.H j) (S_ord_w j) P y hy) := fun j =>
        (mc.piece.flipABIf_isValidKernels (seq_ord.H j) mc.flip b_flip _).mp
          (modLabelKernels_isValid (seq_ord.H j) (S_ord_w j) P flip hr_le y hy)
      have htend := tendsto_not_allDistinct_of_self_coll seq_ord origin seq0.c_lo_lb_pos hdegG_lo_ord
        (fun j => modLabelKernels (seq_ord.H j) (S_ord_w j) P y hy) hK_valid hCself_nn
        (fun j z x hx _ => by
          refine le_trans (prob_not_injective_modLabelKernels (seq_ord.H j) (S_ord_w j) P hr_le y hy z hx) ?_
          exact div_le_div_of_nonneg_right
            (div_le_div_of_nonneg_left (Nat.cast_nonneg _) seq_ord.c_lo_lb_pos (seq_ord.c_lo_ge j))
            (le_of_lt (seq_ord.H j).d_pos))
      refine htend.congr fun j => prob_congr (fun ω => ?_) (fun _ => Iff.rfl)
      exact (congrFun (mc.piece.flipABIf_jointExpLaw (seq_ord.H j) origin mc.flip b_flip _) ω).symm
    registration_diffuse := fun φ hφ K hK Ω π hmarg V hV E hE_pos hE_dist hE_diff => by
      have hK' : ∀ j, IsValidKernels (seq_ord.H (φ j)) mc.piece mc.flip (K j) := fun j =>
        (mc.piece.flipABIf_isValidKernels (seq_ord.H (φ j)) mc.flip b_flip (K j)).mp (hK j)
      have hmarg' : ∀ j, marginal (Ω.law j) (π j) =
          jointExpLaw (seq_ord.H (φ j)) mc.piece origin mc.flip (K j) := fun j => by
        rw [hmarg j]
        exact mc.piece.flipABIf_jointExpLaw (seq_ord.H (φ j)) origin mc.flip b_flip (K j)
      have hreg := registration_of_jointExpLaw_diffuse (seq_ord.subseq hφ) origin K hK' Ω π hmarg'
        hV hE_pos hE_dist (fun z => (hE_diff z.1 z.2).of_factor fun j => by
          let hbeq := boundaryExt_eq_extBoundary mc.piece V
          exact ⟨fun rec => (rec.1, fun y => rec.2 ⟨y.1, hbeq ▸ y.2⟩), fun _ _ => rfl⟩)
      exact (hasTwoExtNbrs_iff_card_nbrs_sdiff mc.piece V).mp hreg
    pendant_cond_q_step := fun η hη => by
      obtain ⟨C₀, j₀, hj₀⟩ := hpStar.1 (fun k a => (S_ord_w k).conditionedListKernel q a)
        (fun k a _ _ => (S_ord_w k).conditionedListKernel_isProb hq2 le_rfl a)
        (fun k a f hf => (S_ord_w k).conditionedListKernel_support hq2 le_rfl a hf) η hη
      refine ⟨C₀, j₀, fun j hj => ?_⟩
      refine le_trans (le_of_eq ?_) (hj₀ j hj)
      refine prob_congr (fun t => ?_) (fun t => ?_)
      · change (seq_ord.H j).nuClass (!flip) t.1 * (S_ord_w j).conditionedListKernel q t.1 t.2.1 *
            (seq_ord.H j).transP t.1 t.2.2 =
          (seq_ord.H j).nuClass sideA t.1 * (S_ord_w j).conditionedListKernel q t.1 t.2.1 *
            (seq_ord.H j).transP t.1 t.2.2
        rw [hhostA_eq]
      · change C₀ < (commonNbrs (seq_ord.H j).hostG.graph (Fin.snoc t.2.1 t.2.2)).card ↔
          C₀ < (commonNbrs (seq_ord.H j).hostG.graph (snocTuple t.2.1 t.2.2)).card
        rw [commonNbrs_finSnoc_eq_snocTuple]
    pendant_ord_star := fun η hη => by
      obtain ⟨C₀, j₀, hj₀⟩ := hpStar.2 η hη
      refine ⟨C₀, j₀, fun j hj => ?_⟩
      refine le_trans (le_of_eq ?_) (hj₀ j hj)
      refine prob_congr (fun t => ?_) (fun _ => Iff.rfl)
      change (seq_ord.H j).nuClass (!flip) t.1 * ∏ i : Fin (q + 1), (seq_ord.H j).transP t.1 (t.2 i) =
        (seq_ord.H j).nuClass sideA t.1 * ∏ i : Fin (q + 1), (seq_ord.H j).transP t.1 (t.2 i)
      rw [hhostA_eq]
    lemma_posterior := fun φ _ Ω β _ X Y Z E hstep hdiff =>
      lemma_posterior (fun j => seq_ord.H (φ j)) (fun j => S_ord_w (φ j))
        seq_ord.c_lo_lb_pos (fun j => seq_ord.c_lo_ge (φ j)) Ω E X Z Y hstep hdiff
    tau := fun j => rankTau (seq_ord.H j) (S_ord_w j) z₀
    rankSortEvent := fun j =>
      SortedRankEvent (seq_ord.H j) (S_ord_w j) P origin z₀ flip (!flip) hr_le (rankXi lam)
    rankSort_positive := by
      have hpos := lemma_sort_first_labels_positive_event seq_ord.H S_ord_w P origin z₀
        flip (!flip) hz₀_side hr_le (fun k => by rw [hhostA_eq]; exact hord_w k) (rankXi lam)
      rcases hpos with ⟨ε, hε, hge⟩
      refine ⟨ε, hε, fun j => ?_⟩
      have heq := prob_congr (hstd_eq_main j)
        (E := SortedRankEvent (seq_ord.H j) (S_ord_w j) P origin z₀ flip (!flip) hr_le (rankXi lam))
        (fun _ => Iff.rfl)
      exact heq.symm ▸ hge j
    tau_bounds := fun _ _ h => h.1.2.1
    rank_A_high := fun _ _ h z hzA hrz =>
      h.1.2.2.1 z ((xor_eq_not_iff (P.isA z) flip).mpr hzA) hrz
    rank_A_low := fun _ _ h z hzA hrz =>
      h.1.2.2.2.1 z ((xor_eq_not_iff (P.isA z) flip).mpr hzA) hrz
    rank_B_S := fun _ _ h z hzB =>
      (h.1.2.2.2.2 z (fun h' => by
        have ht := (xor_eq_not_iff (P.isA z) flip).mp h'
        rw [hzB] at ht; exact Bool.false_ne_true ht)).1
    sort_first_label_tau := fun _ _ h z hzB =>
      h.2.1 z (fun h' => by
        have ht := (xor_eq_not_iff (P.isA z) flip).mp h'
        rw [hzB] at ht; exact Bool.false_ne_true ht)
    sort_downward_branch := fun j ω h z hzB hzo hru => by
      have hz_side : xor (P.isA z) flip ≠ !flip := fun h' => by
        have ht := (xor_eq_not_iff (P.isA z) flip).mp h'
        rw [hzB] at ht; exact Bool.false_ne_true ht
      have h1 := h.2.2 z hz_side hzo hru
      have h2 := h.slope_dist_le hξ_pos hz_side hzo hru
      have hside_eq : P.hostSide flip z = !(!flip) := by
        unfold ConnectedPiece.hostSide
        rw [hzB]
        cases flip <;> decide
      have hlaw_eq : downBranchLaw (seq_ord.H j) (S_ord_w j) P origin flip (!flip) hr_le z =
          downBranchRemLaw (seq_ord.H j) (S_ord_w j) P origin z := by
        funext v o
        exact downBranchLaw_eq_downBranchRemLaw (seq_ord.H j) (S_ord_w j) P origin flip hr_le z v o
      refine ⟨h1.1, ?_⟩
      change branchLogSlope (seq_ord.H j) (S_ord_w j) (P.hostSide flip z)
            (downBranchRemLaw (seq_ord.H j) (S_ord_w j) P origin z)
            (downObsOf P origin z ω.2) (ω.1 (P.parent origin z)) - rankXi lam ≤
          branchLogSlope (seq_ord.H j) (S_ord_w j) (P.hostSide flip z)
            (downBranchRemLaw (seq_ord.H j) (S_ord_w j) P origin z)
            (downObsOf P origin z ω.2) (ω.2 z ⟨0, P.r_pos z⟩)
      rw [hside_eq, ← hlaw_eq]
      have habs := abs_le.mp h2
      linarith
    lemma_comparison := fun φ hφ Ω r0 m k_d k_u bX hm hrm hku RemD _ RemU _
        X D_dir Y_sel v_d g_d o_d L_d v_u g_u o_u L_u tau_val E
        hLd hLu hmarg hE_pos hE_prop hdiff_d hdiff_u =>
      comparison_bridge ctx φ hφ Ω r0 m k_d k_u bX hm hrm hku RemD RemU
        X D_dir Y_sel v_d g_d o_d L_d v_u g_u o_u L_u tau_val E
        hLd hLu hmarg hE_pos hE_prop hdiff_d hdiff_u
  }
  exact no_minimal_counterexample_q_ge_3 ctx inp

/-- Rules out any minimal counterexample for `3 ≤ λ`. -/
theorem no_minimal_counterexample_q_ge_3_all (lam : ℝ) (hlam_ge : 3 ≤ lam) :
    IsEmpty (MinimalCounterexample lam) :=
  ⟨fun mc => no_minimal_counterexample_q_ge_3_of_mc hlam_ge mc⟩

end DensityGeThree

/-! ## Section 4: Master Contradiction, Theorem 2 (`thm:max`), and Theorem 1 (`thm:one`) -/

section MainTheorems

/-- No minimal counterexample exists for any `λ > 1`, combining:
- `1 < λ < 2`: `LowDensity.no_minimal_counterexample_low_density` (Appendix A);
- `2 ≤ λ < 3`: `no_minimal_counterexample_q_eq_2` (§3.3);
- `3 ≤ λ`: `no_minimal_counterexample_q_ge_3_all` (§§4–8). -/
theorem no_minimal_counterexample (lam : ℝ) (hlam : 1 < lam) :
    IsEmpty (MinimalCounterexample lam) := by
  by_cases h2 : lam < 2
  · exact no_minimal_counterexample_low_density lam hlam h2
  · by_cases h3 : lam < 3
    · exact no_minimal_counterexample_q_eq_2 lam (not_lt.mp h2) h3
    · exact no_minimal_counterexample_q_ge_3_all lam (not_lt.mp h3)

/-- **Theorem 2 (`thm:max`, `powers.tex`):**
For every finite rooted tree `(T, R)` in which every non-root vertex has a root neighbour and
every `k ≥ 1`, `ex(n, T_R^k) = O_{T,k}(n^{2 - 1/λ_*})`, including in bipartite hosts with
either prescribed correspondence of the two classes. -/
theorem theorem_two : TheoremTwoStmt :=
  theoremTwoStmt_of_no_minimalCounterexample no_minimal_counterexample

/-- **Theorem 1 (`thm:one`, `powers.tex`):**
For every balanced finite rooted tree `(T, R)` in which every non-root vertex has a root
neighbour and every `k ≥ 1`, `ex(n, T_R^k) = O_{T,k}(n^{2 - 1/ρ})`, including in bipartite
hosts with either prescribed correspondence of the two classes. -/
theorem theorem_one : TheoremOneStmt :=
  theorem_one_of_theorem_two theorem_two

end MainTheorems

/-! ## Section 5: Corollary 3 (`cor:sharp`) — Integer Case (Unconditional) & General Case -/

section CorollaryThree

/-- A minimum-cardinality maximizer `U ⊆ T.interior` of `e_U / |U|` induces a connected subtree
of `T` (`powers.tex`, Section 1.1). -/
theorem exists_connected_maxDensity_maximizer {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedTree V) :
    ∃ U ⊆ T.interior, U.Nonempty ∧
      (T.tree.induce (U : Set V)).IsTree ∧
      (T.eCount U : ℝ) / (U.card : ℝ) = T.maxDensity := by
  classical
  let M_set : Finset (Finset V) :=
    T.nonemptyInteriorSubsets.filter (fun W => (T.eCount W : ℝ) / (W.card : ℝ) = T.maxDensity)
  have hM_ne : M_set.Nonempty := by
    obtain ⟨W, hW_sub, hW_ne, hW_eq⟩ := T.exists_eq_maxDensity
    exact ⟨W, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hW_sub, hW_ne⟩,
      hW_eq.symm⟩⟩
  obtain ⟨U, hUM, hUmin⟩ := Finset.exists_min_image M_set Finset.card hM_ne
  rcases Finset.mem_filter.mp hUM with ⟨hU_ni, hU_dens⟩
  rcases Finset.mem_filter.mp hU_ni with ⟨hU_pow, hU_ne⟩
  have hU_sub : U ⊆ T.interior := Finset.mem_powerset.mp hU_pow
  have hconn : (T.tree.induce (U : Set V)).Connected := by
    have ⟨u₀, hu₀⟩ := hU_ne
    have hnonempty : Nonempty (U : Set V) := ⟨⟨u₀, hu₀⟩⟩
    refine ⟨fun a b => ?_⟩
    -- Prove every vertex in `U` is reachable from `⟨u₀, hu₀⟩` in `T[U]`.
    suffices hall : ∀ v : (U : Set V), (T.tree.induce (U : Set V)).Reachable ⟨u₀, hu₀⟩ v by
      exact (hall a).symm.trans (hall b)
    let U₁ : Finset V := U.filter (fun v =>
      ∃ hv : v ∈ U, (T.tree.induce (U : Set V)).Reachable ⟨u₀, hu₀⟩ ⟨v, hv⟩)
    let U₂ : Finset V := U \ U₁
    have hU₁_sub : U₁ ⊆ U := Finset.filter_subset _ U
    have hU₁_ne : U₁.Nonempty := ⟨u₀, Finset.mem_filter.mpr ⟨hu₀, hu₀, SimpleGraph.Reachable.refl _⟩⟩
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨v₀, hv₀_unreach⟩
    have hv₀_not : v₀.1 ∉ U₁ := by
      intro hmem
      rcases (Finset.mem_filter.mp hmem).2 with ⟨_, hr⟩
      exact hv₀_unreach hr
    have hU₂_ne : U₂.Nonempty := ⟨v₀.1, Finset.mem_sdiff.mpr ⟨v₀.2, hv₀_not⟩⟩
    have hU₂_sub : U₂ ⊆ U := Finset.sdiff_subset
    have hdisj_U : Disjoint U₁ U₂ := Finset.disjoint_sdiff
    have hunion_U : U₁ ∪ U₂ = U := Finset.union_sdiff_of_subset hU₁_sub
    have hno_cross : ∀ x ∈ U₁, ∀ y ∈ U₂, ¬T.tree.Adj x y := by
      intro x hx y hy hadj
      have hxU : x ∈ U := hU₁_sub hx
      have hyU : y ∈ U := hU₂_sub hy
      rcases (Finset.mem_filter.mp hx).2 with ⟨_, hx_reach⟩
      have hxy : (T.tree.induce (U : Set V)).Adj ⟨x, hxU⟩ ⟨y, hyU⟩ := hadj
      have hy_reach : (T.tree.induce (U : Set V)).Reachable ⟨u₀, hu₀⟩ ⟨y, hyU⟩ :=
        hx_reach.trans hxy.reachable
      have hy1 : y ∈ U₁ := Finset.mem_filter.mpr ⟨hyU, hyU, hy_reach⟩
      exact (Finset.mem_sdiff.mp hy).2 hy1
    -- `T.edgesOn U` splits disjointly into `T.edgesOn U₁ ∪ T.edgesOn U₂`!
    have hdisj_E : Disjoint (T.edgesOn U₁) (T.edgesOn U₂) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      have h1 := (T.mem_edgesOn_iff_subset_union_roots U₁ e).mp he1
      have h2 := (T.mem_edgesOn_iff_subset_union_roots U₂ e).mp he2
      induction e using Sym2.ind with
      | _ x y =>
        have hx1 := h1.2 x (Sym2.mem_mk_left x y)
        have hy1 := h1.2 y (Sym2.mem_mk_right x y)
        have hx2 := h2.2 x (Sym2.mem_mk_left x y)
        have hy2 := h2.2 y (Sym2.mem_mk_right x y)
        have hxR : x ∈ T.roots := by
          rcases Finset.mem_union.mp hx1 with hxU1 | hxR
          · rcases Finset.mem_union.mp hx2 with hxU2 | hxR
            · exact False.elim (Finset.disjoint_left.mp hdisj_U hxU1 hxU2)
            · exact hxR
          · exact hxR
        have hyR : y ∈ T.roots := by
          rcases Finset.mem_union.mp hy1 with hyU1 | hyR
          · rcases Finset.mem_union.mp hy2 with hyU2 | hyR
            · exact False.elim (Finset.disjoint_left.mp hdisj_U hyU1 hyU2)
            · exact hyR
          · exact hyR
        exact T.roots_indep hxR hyR h1.1
    have hunion_E : T.edgesOn U = T.edgesOn U₁ ∪ T.edgesOn U₂ := by
      ext e
      rw [Finset.mem_union, T.mem_edgesOn_iff_subset_union_roots U,
        T.mem_edgesOn_iff_subset_union_roots U₁, T.mem_edgesOn_iff_subset_union_roots U₂]
      constructor
      · rintro ⟨he, hsub⟩
        induction e using Sym2.ind with
        | _ x y =>
          have hx := hsub x (Sym2.mem_mk_left x y)
          have hy := hsub y (Sym2.mem_mk_right x y)
          rcases Finset.mem_union.mp hx with hxU | hxR <;>
            rcases Finset.mem_union.mp hy with hyU | hyR
          · rcases Finset.mem_union.mp (hunion_U ▸ hxU) with hx1 | hx2 <;>
              rcases Finset.mem_union.mp (hunion_U ▸ hyU) with hy1 | hy2
            · refine Or.inl ⟨he, fun v hv => ?_⟩
              rcases Sym2.mem_iff.mp hv with rfl | rfl
              · exact Finset.mem_union_left _ hx1
              · exact Finset.mem_union_left _ hy1
            · exact False.elim (hno_cross x hx1 y hy2 he)
            · exact False.elim (hno_cross y hy1 x hx2 (T.tree.symm.symm _ _ he))
            · refine Or.inr ⟨he, fun v hv => ?_⟩
              rcases Sym2.mem_iff.mp hv with rfl | rfl
              · exact Finset.mem_union_left _ hx2
              · exact Finset.mem_union_left _ hy2
          · rcases Finset.mem_union.mp (hunion_U ▸ hxU) with hx1 | hx2
            · refine Or.inl ⟨he, fun v hv => ?_⟩
              rcases Sym2.mem_iff.mp hv with rfl | rfl
              · exact Finset.mem_union_left _ hx1
              · exact Finset.mem_union_right _ hyR
            · refine Or.inr ⟨he, fun v hv => ?_⟩
              rcases Sym2.mem_iff.mp hv with rfl | rfl
              · exact Finset.mem_union_left _ hx2
              · exact Finset.mem_union_right _ hyR
          · rcases Finset.mem_union.mp (hunion_U ▸ hyU) with hy1 | hy2
            · refine Or.inl ⟨he, fun v hv => ?_⟩
              rcases Sym2.mem_iff.mp hv with rfl | rfl
              · exact Finset.mem_union_right _ hxR
              · exact Finset.mem_union_left _ hy1
            · refine Or.inr ⟨he, fun v hv => ?_⟩
              rcases Sym2.mem_iff.mp hv with rfl | rfl
              · exact Finset.mem_union_right _ hxR
              · exact Finset.mem_union_left _ hy2
          · exact False.elim (T.roots_indep hxR hyR he)
      · rintro (⟨he, hsub⟩ | ⟨he, hsub⟩)
        · refine ⟨he, fun v hv => ?_⟩
          rcases Finset.mem_union.mp (hsub v hv) with h1 | hR
          · exact Finset.mem_union_left _ (hU₁_sub h1)
          · exact Finset.mem_union_right _ hR
        · refine ⟨he, fun v hv => ?_⟩
          rcases Finset.mem_union.mp (hsub v hv) with h2 | hR
          · exact Finset.mem_union_left _ (hU₂_sub h2)
          · exact Finset.mem_union_right _ hR
    have hcard_add : U₁.card + U₂.card = U.card := by
      rw [← Finset.card_union_of_disjoint hdisj_U, hunion_U]
    have hedge_add : T.eCount U₁ + T.eCount U₂ = T.eCount U := by
      rw [RootedTree.eCount, RootedTree.eCount, RootedTree.eCount, hunion_E,
        Finset.card_union_of_disjoint hdisj_E]
    have hlt1 : (T.eCount U₁ : ℝ) < T.maxDensity * (U₁.card : ℝ) := by
      have hpos1 : (0 : ℝ) < (U₁.card : ℝ) := Nat.cast_pos.mpr hU₁_ne.card_pos
      have hle1 : (T.eCount U₁ : ℝ) / (U₁.card : ℝ) ≤ T.maxDensity :=
        T.le_maxDensity (hU₁_sub.trans hU_sub) hU₁_ne
      have hne1 : (T.eCount U₁ : ℝ) / (U₁.card : ℝ) ≠ T.maxDensity := by
        intro heq
        have hmem1 : U₁ ∈ M_set := Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hU₁_sub.trans hU_sub), hU₁_ne⟩, heq⟩
        have hmin1 := hUmin U₁ hmem1
        have h2pos := hU₂_ne.card_pos
        omega
      exact (div_lt_iff₀ hpos1).mp (lt_of_le_of_ne hle1 hne1)
    have hlt2 : (T.eCount U₂ : ℝ) < T.maxDensity * (U₂.card : ℝ) := by
      have hpos2 : (0 : ℝ) < (U₂.card : ℝ) := Nat.cast_pos.mpr hU₂_ne.card_pos
      have hle2 : (T.eCount U₂ : ℝ) / (U₂.card : ℝ) ≤ T.maxDensity :=
        T.le_maxDensity (hU₂_sub.trans hU_sub) hU₂_ne
      have hne2 : (T.eCount U₂ : ℝ) / (U₂.card : ℝ) ≠ T.maxDensity := by
        intro heq
        have hmem2 : U₂ ∈ M_set := Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hU₂_sub.trans hU_sub), hU₂_ne⟩, heq⟩
        have hmin2 := hUmin U₂ hmem2
        have h1pos := hU₁_ne.card_pos
        omega
      exact (div_lt_iff₀ hpos2).mp (lt_of_le_of_ne hle2 hne2)
    have hUpos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU_ne.card_pos
    have hUeq : (T.eCount U : ℝ) = T.maxDensity * (U.card : ℝ) := (div_eq_iff (ne_of_gt hUpos)).mp hU_dens
    have hcard_r : (U₁.card : ℝ) + (U₂.card : ℝ) = (U.card : ℝ) := by exact_mod_cast hcard_add
    have hedge_r : (T.eCount U₁ : ℝ) + (T.eCount U₂ : ℝ) = (T.eCount U : ℝ) := by exact_mod_cast hedge_add
    nlinarith
  have htree : (T.tree.induce (U : Set V)).IsTree := by
    refine ⟨hconn, fun u p hp => ?_⟩
    let emb : T.tree.induce (U : Set V) ↪g T.tree := SimpleGraph.Embedding.induce (U : Set V)
    exact T.isTree.isAcyclic (p.map emb.toHom) (hp.map emb.injective)
  exact ⟨U, hU_sub, hU_ne, htree, hU_dens⟩

/-- **Corollary 3 (`cor:sharp`, `powers.tex`), unconditional integer case:**
If every non-root has a root neighbour and `λ_* = q` for an integer `q ≥ 2`, then
`ex(n, T_R^k) = Θ_{T,k}(n^{2 - 1/q})` for every `k > (q - 1)!`, using Theorem 2 for the upper
bound and Alon–Rónyai–Szabó projective norm graphs (`NormGraph.exists_K_free_graph_dense`) for
the matching lower bound. -/
theorem corollary_three_int : CorollaryThreeIntStmt := by
  classical
  intro V _ _ T q k hnbr hq hmax hk
  have hk_pos : 1 ≤ k := by have := Nat.factorial_pos (q - 1); omega
  refine ⟨(theorem_two T k hk_pos hnbr).1, ?_⟩
  -- Step 1: Extract a connected maximizer `U ⊆ T.interior` and find `u₀ ∈ U` with `≥ q` root neighbours.
  obtain ⟨U, hU_sub, hU_ne, hU_tree, hU_dens⟩ := exists_connected_maxDensity_maximizer T
  have hU_eCount : T.eCount U = q * U.card := by
    have hpos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU_ne.card_pos
    have hreal : (T.eCount U : ℝ) = (q : ℝ) * (U.card : ℝ) := by
      rw [hmax] at hU_dens
      exact (div_eq_iff (ne_of_gt hpos)).mp hU_dens
    exact_mod_cast hreal
  let E_int := T.tree.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ U)
  let E_root := T.tree.edgeFinset.filter (fun e => ∃ u ∈ U, ∃ r ∈ T.roots, e = s(u, r))
  have hdisj : Disjoint E_int E_root := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    rcases (Finset.mem_filter.mp h2).2 with ⟨u, _, r, hr, rfl⟩
    have hrU := (Finset.mem_filter.mp h1).2 r (Sym2.mem_mk_right _ _)
    exact (T.mem_interior_iff.mp (hU_sub hrU)) hr
  have hunion : T.edgesOn U = E_int ∪ E_root := by
    ext e
    simp only [RootedTree.edgesOn, E_int, E_root, Finset.mem_union, Finset.mem_filter]
    tauto
  have hEint_card : E_int.card + 1 = U.card := by
    have h1 := edgeCount_of_isTree hU_tree
    rw [edgeCount_induce_eq_card_filter] at h1
    have h2 : Fintype.card (U : Set V) = U.card := Fintype.card_coe U
    rw [h2] at h1
    convert h1 using 2
  have hEroot_card : E_root.card = ∑ u ∈ U, (T.roots.filter (fun r => T.tree.Adj u r)).card := by
    have hbiU : E_root = U.biUnion (fun u =>
        (T.roots.filter (fun r => T.tree.Adj u r)).image (fun r => s(u, r))) := by
      ext e
      simp only [E_root, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image,
        SimpleGraph.mem_edgeFinset]
      constructor
      · rintro ⟨he, u, huU, r, hr, rfl⟩
        exact ⟨u, huU, r, ⟨hr, he⟩, rfl⟩
      · rintro ⟨u, huU, r, ⟨hr, hadj⟩, rfl⟩
        exact ⟨hadj, u, huU, r, hr, rfl⟩
    have hpw : Set.PairwiseDisjoint (U : Set V) (fun u =>
        (T.roots.filter (fun r => T.tree.Adj u r)).image (fun r => s(u, r))) := by
      intro u₁ hu₁ u₂ hu₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e h1 h2
      rcases Finset.mem_image.mp h1 with ⟨r₁, hr₁, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨r₂, hr₂, heq⟩
      rcases Sym2.eq_iff.mp heq with ⟨hu, _⟩ | ⟨hur, _⟩
      · exact hne hu.symm
      · exact (T.mem_interior_iff.mp (hU_sub hu₂)) (hur ▸ (Finset.mem_filter.mp hr₁).1)
    rw [hbiU, Finset.card_biUnion hpw]
    refine Finset.sum_congr rfl fun u _ => Finset.card_image_of_injective _ fun r₁ r₂ heq => ?_
    rcases Sym2.eq_iff.mp heq with ⟨_, hr⟩ | ⟨h1, h2⟩
    · exact hr
    · exact h2.trans h1
  have hsum_gt : (q - 1) * U.card < ∑ u ∈ U, (T.roots.filter (fun r => T.tree.Adj u r)).card := by
    have htot : T.eCount U = E_int.card + E_root.card := by
      rw [RootedTree.eCount, hunion, Finset.card_union_of_disjoint hdisj]
    have hU1 : 1 ≤ U.card := hU_ne.card_pos
    have hmul : q * U.card = (q - 1) * U.card + U.card := by
      have : q = (q - 1) + 1 := by omega
      conv_lhs => rw [this]
      rw [Nat.add_mul, one_mul]
    omega
  have hex_u0 : ∃ u₀ ∈ U, q ≤ (T.roots.filter (fun r => T.tree.Adj u₀ r)).card := by
    by_contra hnot
    push Not at hnot
    have hle : ∑ u ∈ U, (T.roots.filter (fun r => T.tree.Adj u r)).card ≤ ∑ _u ∈ U, (q - 1) :=
      Finset.sum_le_sum fun u hu => by have := hnot u hu; omega
    simp only [Finset.sum_const, smul_eq_mul] at hle
    rw [mul_comm] at hle
    omega
  obtain ⟨u₀, hu₀U, hq_le⟩ := hex_u0
  -- Step 2: Embed `K_{q, k}` into `(T.treePower k).graph`.
  obtain ⟨R₀, hR₀_sub, hR₀_card⟩ := Finset.exists_subset_card_eq hq_le
  let eR : Fin q ≃ R₀ := (Fintype.equivFinOfCardEq (by simp [hR₀_card])).symm
  have hcopy_K : HasCopy (T.treePower k).graph (completeBipartiteGraph (Fin q) (Fin k)) := by
    refine ⟨{
      toFun := fun v => match v with
        | Sum.inl i => Sum.inl ⟨(eR i).1, (Finset.mem_filter.mp (hR₀_sub (eR i).2)).1⟩
        | Sum.inr j => Sum.inr (j, ⟨u₀, hU_sub hu₀U⟩)
      map_rel' := by
        rintro (i₁ | j₁) (i₂ | j₂) hadj
        · simp [completeBipartiteGraph] at hadj
        · exact T.tree.symm.symm _ _ (Finset.mem_filter.mp (hR₀_sub (eR i₁).2)).2
        · exact (Finset.mem_filter.mp (hR₀_sub (eR i₂).2)).2
        · simp [completeBipartiteGraph] at hadj
    }, ?_⟩
    rintro (i₁ | j₁) (i₂ | j₂) heq
    · have h1 := congrArg Subtype.val (Sum.inl.inj heq)
      exact congrArg Sum.inl (eR.injective (Subtype.ext h1))
    · exact nomatch heq
    · exact nomatch heq
    · exact congrArg Sum.inr (congrArg Prod.fst (Sum.inr.inj heq))
  -- Step 3: Apply Alon–Rónyai–Szabó (`NormGraph.exists_K_free_graph_dense`).
  obtain ⟨c, hc_pos, n₀, hn₀⟩ := exists_K_free_graph_dense hq
  refine ⟨c, hc_pos, n₀, fun n hn => ?_⟩
  obtain ⟨G, _, hG_free, hG_edges⟩ := hn₀ n hn
  have hG_noT : ¬HasCopy G (T.treePower k).graph := fun hc =>
    hG_free k hk (hc.trans hcopy_K)
  have hle_ex : (edgeCount G : ℝ) ≤ (ex n (T.treePower k).graph : ℝ) := by
    exact_mod_cast edgeCount_le_ex hG_noT
  rw [hmax]
  have hedge_eq : (G.edgeFinset.card : ℝ) = (edgeCount G : ℝ) := by
    rw [edgeCount_eq_card_edgeFinset]
  exact le_trans (hG_edges) (hedge_eq ▸ hle_ex)

/-- Disjoint-edge matching graph on `Fin n`: pairs `(2k, 2k+1)` for `2k + 1 < n`.
Every vertex has degree `≤ 1` and `edgeCount ≥ ⌊n/2⌋`. -/
def matchingGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj a b := (a.1 % 2 = 0 ∧ b.1 = a.1 + 1) ∨ (b.1 % 2 = 0 ∧ a.1 = b.1 + 1)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun a h => by rcases h with ⟨_, h1⟩ | ⟨_, h1⟩ <;> omega⟩

lemma matchingGraph_unique_nbr {n : ℕ} {a b₁ b₂ : Fin n}
    (h1 : (matchingGraph n).Adj a b₁) (h2 : (matchingGraph n).Adj a b₂) : b₁ = b₂ := by
  rcases h1 with ⟨ha1, hb1⟩ | ⟨hb1, ha1⟩ <;> rcases h2 with ⟨ha2, hb2⟩ | ⟨hb2, ha2⟩ <;>
    exact Fin.ext (by omega)

lemma matchingGraph_edgeCount_ge (n : ℕ) : n / 2 ≤ edgeCount (matchingGraph n) := by
  classical
  rw [edgeCount_eq_card_edgeFinset]
  let f : Fin (n / 2) → Sym2 (Fin n) := fun i =>
    s(⟨2 * i.1, by omega⟩, ⟨2 * i.1 + 1, by omega⟩)
  have hf_mem : ∀ i : Fin (n / 2), f i ∈ (matchingGraph n).edgeFinset := by
    intro i
    rw [SimpleGraph.mem_edgeFinset]
    exact Or.inl ⟨by dsimp; omega, by dsimp⟩
  have hf_inj : Function.Injective f := by
    intro i j heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · have := congrArg Fin.val h1; dsimp at this; exact Fin.ext (by omega)
    · have := congrArg Fin.val h1; dsimp at this; omega
  have hsub : (Finset.univ.image f) ⊆ (matchingGraph n).edgeFinset := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    exact hf_mem i
  calc
    n / 2 = (Finset.univ : Finset (Fin (n / 2))).card := by simp
    _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
    _ ≤ (matchingGraph n).edgeFinset.card := Finset.card_le_card hsub

/-- **Corollary 3 (`cor:sharp`, `powers.tex`), general case (conditional on `BukhConlonLowerBound`):**
For every finite rooted tree `(T, R)` in which every non-root has a root neighbour, there is `k₀`
such that `ex(n, T_R^k) = Θ_{T,k}(n^{2 - 1/λ_*})` for all `k ≥ k₀` (unconditional at `λ_* = 1`
via matchings; conditional on `BukhConlonLowerBound` for `λ_* > 1` via a balanced induced subtree
on a connected maximizer `U ∪ R_U`). -/
theorem corollary_three_conditional : CorollaryThreeConditionalStmt := by
  classical
  intro hBC V _ _ T hnbr
  rcases eq_or_lt_of_le T.one_le_maxDensity with h1 | hgt1
  · -- Case `λ_* = 1`: unconditional lower bound from `matchingGraph n` for every `k ≥ 2`!
    refine ⟨2, fun k hk => ⟨(theorem_two T k (by omega) hnbr).1, ?_⟩⟩
    refine ⟨1 / 4, by norm_num, 2, fun n hn => ?_⟩
    have hno_copy : ¬HasCopy (matchingGraph n) (T.treePower k).graph := by
      rintro ⟨φ, hφ⟩
      obtain ⟨u, huI⟩ := T.interior_nonempty
      obtain ⟨r, hrR, hadj⟩ := hnbr u huI
      let vR : RootedTree.TreePowerVertex T k := Sum.inl ⟨r, hrR⟩
      let v0 : RootedTree.TreePowerVertex T k := Sum.inr (⟨0, by omega⟩, ⟨u, huI⟩)
      let v1 : RootedTree.TreePowerVertex T k := Sum.inr (⟨1, by omega⟩, ⟨u, huI⟩)
      have ha0 : (T.treePower k).graph.Adj vR v0 := T.tree.symm.symm _ _ hadj
      have ha1 : (T.treePower k).graph.Adj vR v1 := T.tree.symm.symm _ _ hadj
      have heq_img := matchingGraph_unique_nbr (φ.map_rel' ha0) (φ.map_rel' ha1)
      have heq_v := hφ heq_img
      have h01 : (⟨0, by omega⟩ : Fin k) = ⟨1, by omega⟩ :=
        congrArg Prod.fst (Sum.inr.inj heq_v)
      have := congrArg Fin.val h01
      norm_num at this
    have hexp : (2 : ℝ) - 1 / T.maxDensity = 1 := by rw [← h1]; norm_num
    rw [hexp, Real.rpow_one]
    have hle1 : (1 / 4 : ℝ) * (n : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by
      have hnat : n ≤ 4 * (n / 2) := by omega
      have hr : (n : ℝ) ≤ 4 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hle2 : ((n / 2 : ℕ) : ℝ) ≤ (edgeCount (matchingGraph n) : ℝ) := by
      exact_mod_cast matchingGraph_edgeCount_ge n
    have hle3 : (edgeCount (matchingGraph n) : ℝ) ≤ (ex n (T.treePower k).graph : ℝ) := by
      exact_mod_cast edgeCount_le_ex hno_copy
    linarith
  · -- Case `λ_* > 1`: build balanced induced `RootedTree` `S` on `W = U ∪ R_U` (`Fin W.card`)!
    obtain ⟨U, hU_sub, hU_ne, hU_tree, hU_dens⟩ := exists_connected_maxDensity_maximizer T
    let R_U : Finset V := T.roots.filter (fun r => ∃ u ∈ U, T.tree.Adj r u)
    let W : Finset V := U ∪ R_U
    have hRU_sub : R_U ⊆ T.roots := Finset.filter_subset _ T.roots
    have hdisj_UR : Disjoint U R_U := by
      rw [Finset.disjoint_left]
      intro x hxU hxR
      exact (T.mem_interior_iff.mp (hU_sub hxU)) (hRU_sub hxR)
    have hRU_ne : R_U.Nonempty := by
      obtain ⟨u, huU⟩ := hU_ne
      obtain ⟨r, hrR, hadj⟩ := hnbr u (hU_sub huU)
      exact ⟨r, Finset.mem_filter.mpr ⟨hrR, u, huU, T.tree.symm.symm _ _ hadj⟩⟩
    have hW_tree : (T.tree.induce (W : Set V)).IsTree := by
      refine ⟨?_, fun u p hp => ?_⟩
      · obtain ⟨u₀, hu₀U⟩ := hU_ne
        have hnonempty : Nonempty (W : Set V) := ⟨⟨u₀, Finset.mem_union_left _ hu₀U⟩⟩
        refine ⟨fun a b => ?_⟩
        -- Prove reachability of any `x : (W : Set V)` from `u₀` directly!
        have hreach_all : ∀ x : (W : Set V),
            (T.tree.induce (W : Set V)).Reachable ⟨u₀, Finset.mem_union_left _ hu₀U⟩ x := by
          intro ⟨x, hxW⟩
          have hlift : ∀ {a b : (U : Set V)},
              (T.tree.induce (U : Set V)).Reachable a b →
              (T.tree.induce (W : Set V)).Reachable ⟨a.1, Finset.mem_union_left _ a.2⟩
                ⟨b.1, Finset.mem_union_left _ b.2⟩ := by
            intro a b hr
            obtain ⟨p⟩ := hr
            induction p with
            | nil => exact SimpleGraph.Reachable.refl _
            | @cons v₁ v₂ v₃ h12 _ ih =>
              have h12' : (T.tree.induce (W : Set V)).Adj ⟨v₁.1, Finset.mem_union_left _ v₁.2⟩
                  ⟨v₂.1, Finset.mem_union_left _ v₂.2⟩ := h12
              exact h12'.reachable.trans ih
          rcases Finset.mem_union.mp hxW with hxU | hxR
          · exact hlift (hU_tree.connected ⟨u₀, hu₀U⟩ ⟨x, hxU⟩)
          · obtain ⟨u, huU, hadj⟩ := (Finset.mem_filter.mp hxR).2
            have hadj' : (T.tree.induce (W : Set V)).Adj ⟨u, Finset.mem_union_left _ huU⟩ ⟨x, hxW⟩ :=
              T.tree.symm.symm _ _ hadj
            exact (hlift (hU_tree.connected ⟨u₀, hu₀U⟩ ⟨u, huU⟩)).trans hadj'.reachable
        exact (hreach_all a).symm.trans (hreach_all b)
      · let emb : T.tree.induce (W : Set V) ↪g T.tree := SimpleGraph.Embedding.induce (W : Set V)
        exact T.isTree.isAcyclic (p.map emb.toHom) (hp.map emb.injective)
    -- Transport `(T.tree.induce W, R_U)` along `eW : W ≃ Fin W.card` to get `S : RootedTree (Fin W.card)`.
    let eW : (W : Set V) ≃ Fin W.card := Fintype.equivFinOfCardEq (Fintype.card_coe W)
    let isoW : SimpleGraph.comap eW.symm (T.tree.induce (W : Set V)) ≃g T.tree.induce (W : Set V) :=
      { toEquiv := eW.symm
        map_rel_iff' := Iff.rfl }
    let R_S : Finset (Fin W.card) := Finset.univ.filter (fun i => (eW.symm i).1 ∈ R_U)
    have hRS_ne : R_S.Nonempty := by
      obtain ⟨r, hrR⟩ := hRU_ne
      refine ⟨eW ⟨r, Finset.mem_union_right _ hrR⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      simp [hrR]
    have hRS_indep : ∀ u ∈ R_S, ∀ v ∈ R_S, ¬(SimpleGraph.comap eW.symm (T.tree.induce (W : Set V))).Adj u v := by
      intro u hu v hv hadj
      exact T.roots_indep (hRU_sub (Finset.mem_filter.mp hu).2) (hRU_sub (Finset.mem_filter.mp hv).2) hadj
    have hS_int_ne : (Finset.univ \ R_S).Nonempty := by
      obtain ⟨u, huU⟩ := hU_ne
      refine ⟨eW ⟨u, Finset.mem_union_left _ huU⟩,
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩⟩
      have h2 := (Finset.mem_filter.mp hmem).2
      simp only [Equiv.symm_apply_apply] at h2
      exact Finset.disjoint_left.mp hdisj_UR huU h2
    let S : RootedTree (Fin W.card) := {
      tree := SimpleGraph.comap eW.symm (T.tree.induce (W : Set V))
      isTree := by
        refine ⟨?_, fun u p hp => ?_⟩
        · have hne : Nonempty (Fin W.card) := ⟨eW ⟨hU_ne.choose, Finset.mem_union_left _ hU_ne.choose_spec⟩⟩
          refine ⟨fun a b => ?_⟩
          obtain ⟨q⟩ := hW_tree.connected (eW.symm a) (eW.symm b)
          have hq' : (SimpleGraph.comap eW.symm (T.tree.induce (W : Set V))).Walk
              (eW (eW.symm a)) (eW (eW.symm b)) := q.map isoW.symm.toHom
          rw [eW.apply_symm_apply a, eW.apply_symm_apply b] at hq'
          exact ⟨hq'⟩
        · exact hW_tree.isAcyclic (p.map isoW.toHom) (hp.map isoW.injective)
      roots := R_S
      roots_nonempty := hRS_ne
      roots_indep := fun _ _ hu hv => hRS_indep _ hu _ hv
      interior_nonempty := hS_int_ne
    }
    -- Relate `S.eCount A` to `T.eCount (A.image (fun i => (eW.symm i).1))` for every `A ⊆ S.interior`.
    have hval_inj : Function.Injective (fun i : Fin W.card => (eW.symm i).1) :=
      Subtype.val_injective.comp eW.symm.injective
    have hSint_mem : ∀ i : Fin W.card, i ∈ S.interior ↔ (eW.symm i).1 ∈ U := by
      intro i
      rw [RootedTree.mem_interior_iff]
      change i ∉ R_S ↔ (eW.symm i).1 ∈ U
      simp only [R_S, Finset.mem_filter, Finset.mem_univ, true_and]
      have hiW := (eW.symm i).2
      rcases Finset.mem_union.mp hiW with hiU | hiR
      · exact ⟨fun _ => hiU, fun _ hR => Finset.disjoint_left.mp hdisj_UR hiU hR⟩
      · exact ⟨fun hnot => False.elim (hnot hiR), fun hU => False.elim (Finset.disjoint_left.mp hdisj_UR hU hiR)⟩
    have hSeCount : ∀ A ⊆ S.interior,
        S.eCount A = T.eCount (A.image (fun i => (eW.symm i).1)) := by
      intro A hA
      let A' : Finset V := A.image (fun i => (eW.symm i).1)
      have hA'_sub : A' ⊆ U := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, hiA, rfl⟩
        exact (hSint_mem i).mp (hA hiA)
      let fEdge : Sym2 (Fin W.card) → Sym2 V := Sym2.map (fun i => (eW.symm i).1)
      have hf_inj : Function.Injective fEdge := Sym2.map.injective hval_inj
      have himg : (S.edgesOn A).image fEdge = T.edgesOn A' := by
        ext e
        rw [Finset.mem_image, T.mem_edgesOn_iff_subset_union_roots A']
        constructor
        · rintro ⟨eS, heS, rfl⟩
          rw [S.mem_edgesOn_iff_subset_union_roots A] at heS
          induction eS using Sym2.ind with
          | _ i j =>
            refine ⟨heS.1, fun v hv => ?_⟩
            rcases Sym2.mem_map.mp hv with ⟨k, hk, rfl⟩
            rcases Finset.mem_union.mp (heS.2 k hk) with hkA | hkR
            · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, hkA, rfl⟩)
            · exact Finset.mem_union_right _ (hRU_sub (Finset.mem_filter.mp hkR).2)
        · rintro ⟨he, hsub⟩
          induction e using Sym2.ind with
          | _ x y =>
            have hx := hsub x (Sym2.mem_mk_left x y)
            have hy := hsub y (Sym2.mem_mk_right x y)
            have hxW : x ∈ W := by
              rcases Finset.mem_union.mp hx with hxA' | hxR
              · exact Finset.mem_union_left _ (hA'_sub hxA')
              · rcases Finset.mem_union.mp hy with hyA' | hyR
                · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxR, y, hA'_sub hyA', he⟩)
                · exact False.elim (T.roots_indep hxR hyR he)
            have hyW : y ∈ W := by
              rcases Finset.mem_union.mp hy with hyA' | hyR
              · exact Finset.mem_union_left _ (hA'_sub hyA')
              · rcases Finset.mem_union.mp hx with hxA' | hxR
                · exact Finset.mem_union_right _
                    (Finset.mem_filter.mpr ⟨hyR, x, hA'_sub hxA', T.tree.symm.symm _ _ he⟩)
                · exact False.elim (T.roots_indep hxR hyR he)
            let i : Fin W.card := eW ⟨x, hxW⟩
            let j : Fin W.card := eW ⟨y, hyW⟩
            refine ⟨s(i, j), ?_, by simp [fEdge, i, j]⟩
            rw [S.mem_edgesOn_iff_subset_union_roots A]
            refine ⟨by simpa [S, i, j] using he, fun k hk => ?_⟩
            rcases Sym2.mem_iff.mp hk with rfl | rfl
            · rcases Finset.mem_union.mp hx with hxA' | hxR
              · rcases Finset.mem_image.mp hxA' with ⟨i', hi'A, hi'eq⟩
                have hii' : i = i' := by
                  apply eW.symm.injective
                  apply Subtype.ext
                  simpa [i] using hi'eq.symm
                exact Finset.mem_union_left _ (hii' ▸ hi'A)
              · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
                have hyA' : y ∈ A' := by
                  rcases Finset.mem_union.mp hy with hyA' | hyR
                  · exact hyA'
                  · exact False.elim (T.roots_indep hxR hyR he)
                have hxRU : x ∈ R_U := Finset.mem_filter.mpr ⟨hxR, y, hA'_sub hyA', he⟩
                simpa [i] using hxRU
            · rcases Finset.mem_union.mp hy with hyA' | hyR
              · rcases Finset.mem_image.mp hyA' with ⟨j', hj'A, hj'eq⟩
                have hjj' : j = j' := by
                  apply eW.symm.injective
                  apply Subtype.ext
                  simpa [j] using hj'eq.symm
                exact Finset.mem_union_left _ (hjj' ▸ hj'A)
              · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
                have hxA' : x ∈ A' := by
                  rcases Finset.mem_union.mp hx with hxA' | hxR
                  · exact hxA'
                  · exact False.elim (T.roots_indep hxR hyR he)
                have hyRU : y ∈ R_U := Finset.mem_filter.mpr ⟨hyR, x, hA'_sub hxA', T.tree.symm.symm _ _ he⟩
                simpa [j] using hyRU
      rw [RootedTree.eCount, RootedTree.eCount, ← himg, Finset.card_image_of_injective _ hf_inj]
    have hSint_img : S.interior.image (fun i => (eW.symm i).1) = U := by
      ext x
      rw [Finset.mem_image]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact (hSint_mem i).mp hi
      · intro hxU
        refine ⟨eW ⟨x, Finset.mem_union_left _ hxU⟩, ?_, by simp⟩
        rw [hSint_mem]; simp [hxU]
    have hSint_card : S.interior.card = U.card := by
      rw [← hSint_img, Finset.card_image_of_injective _ hval_inj]
    have hS_dens : S.density = T.maxDensity := by
      unfold RootedTree.density
      rw [← S.eCount_interior, hSeCount S.interior Subset.rfl, hSint_img, hSint_card, hU_dens]
    have hS_bal : S.IsBalanced := by
      rw [S.isBalanced_iff_maxDensity_eq_density]
      refine le_antisymm ?_ S.density_le_maxDensity
      rw [S.maxDensity_le_iff]
      intro A hA hAne
      rw [hSeCount A hA, hS_dens]
      have hcardA : (A.image (fun i => (eW.symm i).1)).card = A.card :=
        Finset.card_image_of_injective _ hval_inj
      rw [← hcardA]
      refine T.le_maxDensity (fun x hx => ?_) (hAne.image _)
      rcases Finset.mem_image.mp hx with ⟨i, hiA, rfl⟩
      exact hU_sub ((hSint_mem i).mp (hA hiA))
    -- Embed `(S.treePower k).graph` into `(T.treePower k).graph` for every `k`.
    have hcopy_S : ∀ k : ℕ, HasCopy (T.treePower k).graph (S.treePower k).graph := by
      intro k
      refine ⟨{
        toFun := fun v => match v with
          | Sum.inl r => Sum.inl ⟨(eW.symm r.1).1, hRU_sub (Finset.mem_filter.mp r.2).2⟩
          | Sum.inr (j, u) => Sum.inr (j, ⟨(eW.symm u.1).1, hU_sub ((hSint_mem u.1).mp u.2)⟩)
        map_rel' := by
          rintro (r₁ | ⟨j₁, u₁⟩) (r₂ | ⟨j₂, u₂⟩) hadj
          · exact hadj
          · exact hadj
          · exact hadj
          · exact hadj
      }, ?_⟩
      rintro (r₁ | ⟨j₁, u₁⟩) (r₂ | ⟨j₂, u₂⟩) heq
      · have h1 := congrArg Subtype.val (Sum.inl.inj heq)
        exact congrArg Sum.inl (Subtype.ext (eW.symm.injective (Subtype.ext h1)))
      · exact nomatch heq
      · exact nomatch heq
      · have hp := Sum.inr.inj heq
        have hj : j₁ = j₂ := congrArg Prod.fst hp
        have hu_val : (eW.symm u₁.1).1 = (eW.symm u₂.1).1 :=
          congrArg (fun p : Fin k × { v : V // v ∈ T.interior } => p.2.1) hp
        have hu : u₁ = u₂ := Subtype.ext (eW.symm.injective (Subtype.ext hu_val))
        subst hj; subst hu; rfl
    obtain ⟨k₀', hk₀'⟩ := hBC W.card S hS_bal (hS_dens ▸ hgt1)
    refine ⟨max 1 k₀', fun k hk => ⟨(theorem_two T k (le_trans (le_max_left _ _) hk) hnbr).1, ?_⟩⟩
    obtain ⟨c, hc_pos, n₀, hn₀⟩ := hk₀' k (le_trans (le_max_right _ _) hk)
    refine ⟨c, hc_pos, n₀, fun n hn => ?_⟩
    have h1 := hn₀ n hn
    rw [hS_dens] at h1
    have h2 : (ex n (S.treePower k).graph : ℝ) ≤ (ex n (T.treePower k).graph : ℝ) := by
      exact_mod_cast ex_mono_of_hasCopy (hcopy_S k)
    exact le_trans h1 h2

end CorollaryThree

end BalancedTreePowers
