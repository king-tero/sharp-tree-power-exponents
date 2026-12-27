import BalancedTreePowers.Defs
import BalancedTreePowers.Prob
import BalancedTreePowers.Numerical
import BalancedTreePowers.Walk
import BalancedTreePowers.SimplexFlow
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Score Systems, Posterior Bound, Tree-Walk Forking, Edge Ordering, and Rank Sorting

Formalization of Sections 3.1–3.3 and Sections 4–4.1 of *One root neighbour suffices for
powers of balanced trees* (`powers.tex`):

1. **Section 3.1 (`buildScoreSystem`):** Constructing `ScoreSystem H q` on any `PrunedHost`
   with minimum `G`-degree `≥ c_G_lo * d ≥ 2 * q` from `SimplexFlow.exists_mixed_coverage_law`,
   plus subgraph transport `ScoreSystem.transport`.
2. **Section 3.1 (`lemma_posterior`, Lemma 5 / `eq:posterior`):** If `Y` is an ordinary
   `transP`-step from `X` given `(X, Z)` and `X` is diffuse given `(Z, Y)` on `E`, then
   `n * θ(Y) ≲ S(Y)` on `E` outside arbitrarily small fixed loss.
3. **Section 3.2 (`whole_walk_bound`, `no_full_walk_predictor`, `exists_deepest_diffuse_fork`,
   `one_side_bound`, `eq:whole`, `eq:one`):** Independent label schemes on stationary tree
   walks, whole-walk bound, maximal jointly predicted sets along subsequences, deepest diffuse
   component fork finder, and single-side contradiction.
4. **Section 3.3 (`two_step_monotone_positive_event`, `pruneEdgeSubgraph`,
   `ordered_host_and_pendant_in_A`, `contradiction_q_eq_2`, `eq:ordered`):** Two-step score
   monotonicity, edge-fraction pruning, ordering `Δ(X_A) ≤ S(X_B)` with a pendant in `A`,
   and the complete `q = 2` (`2 ≤ λ < 3`) contradiction.
5. **Sections 4–4.1 (`mainLabelScheme`, `lemma_rank`, `lemma_sort_first_labels`, Lemma 6 /
   `eq:sort`):** The Section 4 label laws for `q ≥ 3`, common threshold `τ ∈ [1, p⁻¹]` with
   positive rank-interval mass and `B_z(X_z) ≥ τ^{b_z}`, and bottom-up sorting of first
   ordinary labels at `B`-positions.
-/

namespace BalancedTreePowers

open Finset Filter SimpleGraph

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : 0 ≤ g a := le_trans hfa (hfg a (Finset.mem_insert_self a s))
    have hps : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      hps hga

/-! ## Section 1: ScoreSystem Construction (§3.1) -/

/-- Explicit uniform lower-bound constant `(1/2) * (min 1 (c_G_lo / 2)) ^ q` for
`buildScoreSystem`, depending only on `c_G_lo` and `q` (independent of `n` and `d`). -/
noncomputable def scoreUnifConst (c_G_lo : ℝ) (q : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (min (1 : ℝ) (c_G_lo / 2)) ^ q

lemma scoreUnifConst_pos {c_G_lo : ℝ} (hc : 0 < c_G_lo) (q : ℕ) :
    0 < scoreUnifConst c_G_lo q := by
  unfold scoreUnifConst
  have hm : 0 < min (1 : ℝ) (c_G_lo / 2) := lt_min zero_lt_one (by linarith)
  positivity

private lemma descFactorial_cast_ge_pow {m j : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (hm : ∀ i < j, a ≤ (m : ℝ) - (i : ℝ)) :
    a ^ j ≤ (m.descFactorial j : ℝ) := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Nat.descFactorial_succ, Nat.cast_mul]
    have hkm : k ≤ m := by
      have hk : a ≤ (m : ℝ) - (k : ℝ) := hm k (Nat.lt_succ_self k)
      have hkr : (k : ℝ) ≤ (m : ℝ) := by linarith
      exact_mod_cast hkr
    have hstep : a ≤ ((m - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub hkm]
      exact hm k (Nat.lt_succ_self k)
    have hih : a ^ k ≤ (m.descFactorial k : ℝ) :=
      ih fun i hi => hm i (Nat.lt_trans hi (Nat.lt_succ_self k))
    exact mul_le_mul hstep hih (pow_nonneg ha k) (Nat.cast_nonneg _)

/-- Transport a `ScoreSystem` to another `PrunedHost` sharing the same ambient bipartite
graph `hostG` and degree scale `d` (e.g., after pruning to a subgraph `H' ⊆ H`). -/
def ScoreSystem.transport {n q : ℕ} {H H' : PrunedHost n} (S : ScoreSystem H q)
    (hG : H'.hostG = H.hostG) (hd : H'.d = H.d) : ScoreSystem H' q where
  q_ge_two := S.q_ge_two
  mu := S.mu
  mu_isProb := S.mu_isProb
  mu_support := by
    intro b j hj2 hjq f hf
    rw [hG]
    exact S.mu_support b j hj2 hjq f hf
  c_unif := S.c_unif
  c_unif_pos := S.c_unif_pos
  W_lower := by
    intro j hj2 hjq x
    have hp : H'.p = H.p := by unfold PrunedHost.p; rw [hd]
    rw [hG, hp]
    exact S.W_lower j hj2 hjq x
  eq_delta := by
    intro j hj2 hjq f hf
    have hp : H'.p = H.p := by unfold PrunedHost.p; rw [hd]
    rw [hG, hp]
    exact S.eq_delta j hj2 hjq f hf

lemma ScoreSystem.transport_WScore {n q : ℕ} {H H' : PrunedHost n} (S : ScoreSystem H q)
    (hG : H'.hostG = H.hostG) (hd : H'.d = H.d) (j : ℕ) (x : Fin n) :
    (S.transport hG hd).WScore j x = S.WScore j x := by
  unfold ScoreSystem.WScore ScoreSystem.transport
  simp [hG]

lemma ScoreSystem.transport_DScore {n q : ℕ} {H H' : PrunedHost n} (S : ScoreSystem H q)
    (hG : H'.hostG = H.hostG) (hd : H'.d = H.d) (j : ℕ) (x : Fin n) :
    (S.transport hG hd).DScore j x = S.DScore j x := by
  have hp : H'.p = H.p := by unfold PrunedHost.p; rw [hd]
  unfold ScoreSystem.DScore
  rw [S.transport_WScore hG hd j x, hp]

lemma ScoreSystem.transport_DeltaScore {n q : ℕ} {H H' : PrunedHost n} (S : ScoreSystem H q)
    (hG : H'.hostG = H.hostG) (hd : H'.d = H.d) (x : Fin n) :
    (S.transport hG hd).DeltaScore x = S.DeltaScore x :=
  S.transport_DScore hG hd q x

lemma ScoreSystem.transport_SScore {n q : ℕ} {H H' : PrunedHost n} (S : ScoreSystem H q)
    (hG : H'.hostG = H.hostG) (hd : H'.d = H.d) (x : Fin n) :
    (S.transport hG hd).SScore x = S.SScore x := by
  have hp : H'.p = H.p := by unfold PrunedHost.p; rw [hd]
  unfold ScoreSystem.SScore
  rw [hp]
  congr 1
  have hfn : (fun j => ((S.transport hG hd).DScore j x) ^ (1 / ((j : ℝ) - 1))) =
      (fun j => (S.DScore j x) ^ (1 / ((j : ℝ) - 1))) := by
    funext j
    rw [S.transport_DScore hG hd j x]
  rw [hfn]

lemma ScoreSystem.transport_TScore {n q : ℕ} {H H' : PrunedHost n} (S : ScoreSystem H q)
    (hG : H'.hostG = H.hostG) (hd : H'.d = H.d) (x : Fin n) :
    (S.transport hG hd).TScore x = S.TScore x := by
  unfold ScoreSystem.TScore
  rw [S.transport_DeltaScore hG hd x]

/-- Construction of a single class/length mixed log-coverage distribution on `Fin j → Fin n`. -/
private lemma exists_class_list_law {n : ℕ} (H : PrunedHost n) (b : Bool) (j q : ℕ)
    (hj2 : 2 ≤ j) (hjq : j ≤ q)
    {c_G_lo : ℝ} (hc_G_lo : 0 < c_G_lo)
    (hdegG_lo : ∀ v : Fin n, c_G_lo * H.d ≤ (H.degG v : ℝ))
    (hd_large : 2 * (q : ℝ) ≤ c_G_lo * H.d) :
    ∃ μ : (Fin j → Fin n) → ℝ,
      IsProb μ ∧
      (∀ f, 0 < μ f → Function.Injective f ∧ ∀ i : Fin j, H.hostG.side (f i) = !b) ∧
      (∀ x : Fin n, H.hostG.side x = b →
        scoreUnifConst c_G_lo q * H.p ^ j ≤ listCoverage H.hostG.graph μ x) ∧
      (∀ f : Fin j → Fin n, Function.Injective f →
        (∀ i : Fin j, H.hostG.side (f i) = !b) →
        ∑ x ∈ commonNbrs H.hostG.graph f,
          (1 : ℝ) / max 1 (listCoverage H.hostG.graph μ x / H.p ^ j) ≤
            2 * (n : ℝ) * H.p ^ j) := by
  classical
  let C := { x : Fin n // H.hostG.side x = b }
  let L := { f : Fin j → Fin n // Function.Injective f ∧ ∀ i : Fin j, H.hostG.side (f i) = !b }
  let cov : C → L → Prop := fun x f => ∀ i : Fin j, H.hostG.graph.Adj x.1 (f.1 i)
  have hC_ne : Nonempty C := by
    have hsum : ∑ v ∈ H.sideFinset b, H.degH v = H.edgeCountH :=
      H.sum_degH_side_eq_edgeCountH b
    have hpos : 0 < ∑ v ∈ H.sideFinset b, H.degH v := hsum.symm ▸ H.edgeCountH_pos
    have hne : (H.sideFinset b).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      simp [hemp] at hpos
    rcases hne with ⟨v, hv⟩
    exact ⟨⟨v, (Finset.mem_filter.mp hv).2⟩⟩
  have hdeg_ge_j : ∀ x : Fin n, j ≤ H.degG x := by
    intro x
    have h1 : (j : ℝ) ≤ (q : ℝ) := by exact_mod_cast hjq
    have h2 : (q : ℝ) ≤ c_G_lo * H.d := by
      have : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      linarith
    have h3 : (j : ℝ) ≤ (H.degG x : ℝ) := le_trans (le_trans h1 h2) (hdegG_lo x)
    exact_mod_cast h3
  have hcard_cov : ∀ x : C, (Finset.univ.filter (cov x)).card = (H.degG x.1).descFactorial j := by
    intro x
    let Nbr := { y : Fin n // H.hostG.graph.Adj x.1 y }
    let e : { f : L // cov x f } ≃ (Fin j ↪ Nbr) := {
      toFun := fun f =>
        ⟨fun i => ⟨f.1.1 i, f.2 i⟩, fun i₁ i₂ h => f.1.2.1 (congrArg Subtype.val h)⟩
      invFun := fun g =>
        ⟨⟨fun i => (g i).1,
          fun i₁ i₂ h => g.injective (Subtype.ext h),
          fun i => by
            have hne := H.hostG.proper (g i).2
            rw [x.2] at hne
            exact Bool.eq_not_of_ne hne.symm⟩,
         fun i => (g i).2⟩
      left_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
      right_inv := fun _ => by ext i; rfl
    }
    have h1 : (Finset.univ.filter (cov x)).card = Fintype.card { f : L // cov x f } := by
      rw [Fintype.card_subtype]
    have h2 : Fintype.card Nbr = H.degG x.1 := by
      unfold PrunedHost.degG
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      rw [Fintype.card_subtype]
      congr 1
      ext y
      simp [SimpleGraph.mem_neighborFinset]
    rw [h1, Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_fin, h2]
  have hcov_ex : ∀ x : C, ∃ f : L, cov x f := by
    intro x
    have hpos : 0 < (Finset.univ.filter (cov x)).card := by
      rw [hcard_cov x]
      exact Nat.descFactorial_pos.mpr (hdeg_ge_j x.1)
    rcases Finset.card_pos.mp hpos with ⟨f, hf⟩
    exact ⟨f, (Finset.mem_filter.mp hf).2⟩
  have hL_ne : Nonempty L := by
    rcases hC_ne with ⟨x₀⟩
    rcases hcov_ex x₀ with ⟨f₀, _⟩
    exact ⟨f₀⟩
  obtain ⟨μ_sub, hμ_nn, hμ_sum, hμ_unif, _, hμ_opt⟩ :=
    exists_mixed_coverage_law cov hcov_ex H.p H.p_pos j
  let μ : (Fin j → Fin n) → ℝ := fun f =>
    if h : Function.Injective f ∧ ∀ i : Fin j, H.hostG.side (f i) = !b then
      μ_sub ⟨f, h⟩
    else 0
  have hsum_L : ∀ (g : (Fin j → Fin n) → ℝ),
      (∀ f, ¬(Function.Injective f ∧ ∀ i : Fin j, H.hostG.side (f i) = !b) → g f = 0) →
      ∑ f : Fin j → Fin n, g f = ∑ f : L, g f.1 := by
    intro g hg
    rw [← Finset.sum_subtype (Finset.univ.filter fun f : Fin j → Fin n =>
        Function.Injective f ∧ ∀ i : Fin j, H.hostG.side (f i) = !b)
      (p := fun f => Function.Injective f ∧ ∀ i : Fin j, H.hostG.side (f i) = !b)
      (by intro f; simp)]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hf : Function.Injective f ∧ ∀ i : Fin j, H.hostG.side (f i) = !b
    · simp [hf]
    · simp [hf, hg f hf]
  have hμ_prob : IsProb μ := by
    refine ⟨fun f => ?_, ?_⟩
    · dsimp only [μ]
      split_ifs with h
      · exact hμ_nn ⟨f, h⟩
      · exact le_rfl
    · rw [hsum_L μ (fun f hf => by simp [μ, hf])]
      have heq : ∀ f : L, μ f.1 = μ_sub f := fun f => by simp [μ, f.2]
      simp_rw [heq]
      exact hμ_sum
  have hμ_supp : ∀ f, 0 < μ f → Function.Injective f ∧ ∀ i : Fin j, H.hostG.side (f i) = !b := by
    intro f hf
    by_contra hnot
    simp only [μ, hnot, ↓reduceDIte] at hf
    exact lt_irrefl 0 hf
  have hcov_eq : ∀ x : C, listCoverage H.hostG.graph μ x.1 = coverage cov μ_sub x := by
    intro x
    unfold listCoverage coverage
    rw [prob_eq_sum_filter, Finset.sum_filter,
      hsum_L (fun f => if ∀ i : Fin j, H.hostG.graph.Adj x.1 (f i) then μ f else 0)
        (fun f hf => by simp [μ, hf]), Finset.sum_filter]
    refine Finset.sum_congr rfl fun f _ => ?_
    have heq : μ f.1 = μ_sub f := by simp [μ, f.2]
    by_cases h : cov x f <;> simp [cov, heq, h] at h ⊢
  have hL_card_le : (Fintype.card L : ℝ) ≤ (n : ℝ) ^ j := by
    have hnat : Fintype.card L ≤ n ^ j := by
      calc Fintype.card L ≤ Fintype.card (Fin j → Fin n) := Fintype.card_subtype_le _
        _ = n ^ j := by simp
    exact_mod_cast hnat
  have hL_card_pos : (0 : ℝ) < (Fintype.card L : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hW_lower : ∀ x : Fin n, H.hostG.side x = b →
      scoreUnifConst c_G_lo q * H.p ^ j ≤ listCoverage H.hostG.graph μ x := by
    intro x hx
    let xc : C := ⟨x, hx⟩
    rw [show listCoverage H.hostG.graph μ x = coverage cov μ_sub xc from hcov_eq xc]
    have hdesc : ((c_G_lo / 2) * H.d) ^ j ≤ ((H.degG x).descFactorial j : ℝ) := by
      have hd_pos := H.d_pos
      refine descFactorial_cast_ge_pow (by positivity) fun i hi => ?_
      have hiq : (i : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show i ≤ q by omega)
      have hdg := hdegG_lo x
      linarith
    have hunif_val : coverage cov (uniformDist L) xc =
        ((H.degG x).descFactorial j : ℝ) / (Fintype.card L : ℝ) := by
      unfold coverage uniformDist
      rw [Finset.sum_const, nsmul_eq_mul, hcard_cov xc, div_eq_mul_inv]
    have hdiv : ((c_G_lo / 2) * H.d) ^ j / (n : ℝ) ^ j ≤ coverage cov (uniformDist L) xc := by
      rw [hunif_val]
      have hn_pos : (0 : ℝ) < (n : ℝ) ^ j := pow_pos (Nat.cast_pos.mpr H.n_pos) j
      calc ((c_G_lo / 2) * H.d) ^ j / (n : ℝ) ^ j
          ≤ ((H.degG x).descFactorial j : ℝ) / (n : ℝ) ^ j :=
            div_le_div_of_nonneg_right hdesc hn_pos.le
        _ ≤ ((H.degG x).descFactorial j : ℝ) / (Fintype.card L : ℝ) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) hL_card_pos hL_card_le
    have hpow_eq : ((c_G_lo / 2) * H.d) ^ j / (n : ℝ) ^ j = (c_G_lo / 2) ^ j * H.p ^ j := by
      unfold PrunedHost.p
      rw [mul_pow, div_pow]
      ring
    have hm_le : (min (1 : ℝ) (c_G_lo / 2)) ^ q ≤ (c_G_lo / 2) ^ j := by
      have hm_nn : 0 ≤ min (1 : ℝ) (c_G_lo / 2) := le_min zero_le_one (by linarith)
      have hm_le1 : min (1 : ℝ) (c_G_lo / 2) ≤ 1 := min_le_left _ _
      have hpow_anti : (min (1 : ℝ) (c_G_lo / 2)) ^ q ≤ (min (1 : ℝ) (c_G_lo / 2)) ^ j :=
        pow_le_pow_of_le_one hm_nn hm_le1 hjq
      exact le_trans hpow_anti (pow_le_pow_left₀ hm_nn (min_le_right _ _) j)
    have h1 : scoreUnifConst c_G_lo q * H.p ^ j ≤ coverage cov (uniformDist L) xc / 2 := by
      unfold scoreUnifConst
      have hpj_nn : 0 ≤ H.p ^ j := pow_nonneg H.p_pos.le j
      have h2 : (min (1 : ℝ) (c_G_lo / 2)) ^ q * H.p ^ j ≤ coverage cov (uniformDist L) xc := by
        calc (min (1 : ℝ) (c_G_lo / 2)) ^ q * H.p ^ j
            ≤ (c_G_lo / 2) ^ j * H.p ^ j := mul_le_mul_of_nonneg_right hm_le hpj_nn
          _ = ((c_G_lo / 2) * H.d) ^ j / (n : ℝ) ^ j := hpow_eq.symm
          _ ≤ coverage cov (uniformDist L) xc := hdiv
      linarith
    exact le_trans h1 (hμ_unif xc)
  have heq_delta : ∀ f : Fin j → Fin n, Function.Injective f →
      (∀ i : Fin j, H.hostG.side (f i) = !b) →
      ∑ x ∈ commonNbrs H.hostG.graph f,
        (1 : ℝ) / max 1 (listCoverage H.hostG.graph μ x / H.p ^ j) ≤
          2 * (n : ℝ) * H.p ^ j := by
    intro f hfinj hfside
    let fL : L := ⟨f, hfinj, hfside⟩
    have hmem_side : ∀ x ∈ commonNbrs H.hostG.graph f, H.hostG.side x = b := by
      intro x hx
      have hadj : H.hostG.graph.Adj x (f ⟨0, by omega⟩) :=
        (Finset.mem_filter.mp hx).2 ⟨0, by omega⟩
      have hne := H.hostG.proper hadj
      rw [hfside ⟨0, by omega⟩] at hne
      cases hb : b <;> cases hs : H.hostG.side x <;> simp_all
    have hsum_eq :
        ∑ x ∈ commonNbrs H.hostG.graph f,
          (1 : ℝ) / max 1 (listCoverage H.hostG.graph μ x / H.p ^ j) =
        ∑ x ∈ Finset.univ.filter (fun x : C => cov x fL),
          (max (1 : ℝ) (coverage cov μ_sub x / H.p ^ j))⁻¹ := by
      refine Finset.sum_bij (fun x hx => (⟨x, hmem_side x hx⟩ : C)) ?_ ?_ ?_ ?_
      · intro x hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
      · intro x₁ _ x₂ _ h
        exact congrArg Subtype.val h
      · intro x hx
        refine ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩, rfl⟩
      · intro x hx
        rw [one_div, hcov_eq ⟨x, hmem_side x hx⟩]
    rw [hsum_eq]
    have hC_le_n : (Fintype.card C : ℝ) ≤ (n : ℝ) := by
      have hnat : Fintype.card C ≤ n := by
        calc Fintype.card C ≤ Fintype.card (Fin n) := Fintype.card_subtype_le _
          _ = n := Fintype.card_fin n
      exact_mod_cast hnat
    have hopt := hμ_opt fL
    have hpj_nn : 0 ≤ H.p ^ j := pow_nonneg H.p_pos.le j
    calc ∑ x ∈ Finset.univ.filter (fun x : C => cov x fL),
            (max (1 : ℝ) (coverage cov μ_sub x / H.p ^ j))⁻¹
        ≤ 2 * (Fintype.card C : ℝ) * H.p ^ j := hopt
      _ ≤ 2 * (n : ℝ) * H.p ^ j := by nlinarith
  exact ⟨μ, hμ_prob, hμ_supp, hW_lower, heq_delta⟩

/-- Construct `ScoreSystem H q` on any `PrunedHost H` with `2 ≤ q` and minimum `G`-degree
at least `c_G_lo * d ≥ 2 * q` (`powers.tex`, Section 3.1, `eq:delta`). -/
noncomputable def buildScoreSystem {n : ℕ} (H : PrunedHost n) (q : ℕ) (hq : 2 ≤ q)
    {c_G_lo : ℝ} (hc_G_lo : 0 < c_G_lo)
    (hdegG_lo : ∀ v : Fin n, c_G_lo * H.d ≤ (H.degG v : ℝ))
    (hd_large : 2 * (q : ℝ) ≤ c_G_lo * H.d) : ScoreSystem H q := by
  classical
  let muFn : Bool → (j : ℕ) → (Fin j → Fin n) → ℝ := fun b j =>
    if h : 2 ≤ j ∧ j ≤ q then
      (exists_class_list_law H b j q h.1 h.2 hc_G_lo hdegG_lo hd_large).choose
    else fun _ => 0
  refine {
    q_ge_two := hq
    mu := muFn
    mu_isProb := fun b j hj2 hjq => by
      have h : 2 ≤ j ∧ j ≤ q := ⟨hj2, hjq⟩
      simp only [muFn, h, and_self, ↓reduceDIte]
      exact (exists_class_list_law H b j q hj2 hjq hc_G_lo hdegG_lo hd_large).choose_spec.1
    mu_support := fun b j hj2 hjq => by
      have h : 2 ≤ j ∧ j ≤ q := ⟨hj2, hjq⟩
      simp only [muFn, h, and_self, ↓reduceDIte]
      exact (exists_class_list_law H b j q hj2 hjq hc_G_lo hdegG_lo hd_large).choose_spec.2.1
    c_unif := scoreUnifConst c_G_lo q
    c_unif_pos := scoreUnifConst_pos hc_G_lo q
    W_lower := fun j hj2 hjq x => by
      have h : 2 ≤ j ∧ j ≤ q := ⟨hj2, hjq⟩
      simp only [muFn, h, and_self, ↓reduceDIte]
      exact (exists_class_list_law H (H.hostG.side x) j q hj2 hjq hc_G_lo hdegG_lo hd_large
        ).choose_spec.2.2.1 x rfl
    eq_delta := fun j hj2 hjq f hfinj => by
      have h : 2 ≤ j ∧ j ≤ q := ⟨hj2, hjq⟩
      by_cases hsame : ∃ b : Bool, ∀ i : Fin j, H.hostG.side (f i) = !b
      · rcases hsame with ⟨b, hb⟩
        have hside_x : ∀ x ∈ commonNbrs H.hostG.graph f, H.hostG.side x = b := by
          intro x hx
          have hadj : H.hostG.graph.Adj x (f ⟨0, by omega⟩) :=
            (Finset.mem_filter.mp hx).2 ⟨0, by omega⟩
          have hne := H.hostG.proper hadj
          rw [hb ⟨0, by omega⟩] at hne
          cases hb' : b <;> cases hs : H.hostG.side x <;> simp_all
        have hrew :
            ∑ x ∈ commonNbrs H.hostG.graph f,
              (1 : ℝ) / max 1 (listCoverage H.hostG.graph (muFn (H.hostG.side x) j) x / H.p ^ j) =
            ∑ x ∈ commonNbrs H.hostG.graph f,
              (1 : ℝ) / max 1 (listCoverage H.hostG.graph (muFn b j) x / H.p ^ j) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [hside_x x hx]
        rw [hrew]
        simp only [muFn, h, and_self, ↓reduceDIte]
        exact (exists_class_list_law H b j q hj2 hjq hc_G_lo hdegG_lo hd_large
          ).choose_spec.2.2.2 f hfinj hb
      · have hemp : commonNbrs H.hostG.graph f = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro x hx
          apply hsame
          refine ⟨H.hostG.side x, fun i => ?_⟩
          have hadj : H.hostG.graph.Adj x (f i) := (Finset.mem_filter.mp hx).2 i
          have hne := H.hostG.proper hadj
          cases hsx : H.hostG.side x <;> cases hsf : H.hostG.side (f i) <;> simp_all
        rw [hemp, Finset.sum_empty]
        have hpj_nn : 0 ≤ H.p ^ j := pow_nonneg H.p_pos.le j
        positivity
  }

lemma buildScoreSystem_c_unif {n : ℕ} (H : PrunedHost n) (q : ℕ) (hq : 2 ≤ q)
    {c_G_lo : ℝ} (hc_G_lo : 0 < c_G_lo)
    (hdegG_lo : ∀ v : Fin n, c_G_lo * H.d ≤ (H.degG v : ℝ))
    (hd_large : 2 * (q : ℝ) ≤ c_G_lo * H.d) :
    (buildScoreSystem H q hq hc_G_lo hdegG_lo hd_large).c_unif = scoreUnifConst c_G_lo q := rfl

/-! ## Section 2: Lemma 5 (`lem:post`, An Observed Neighbour, `eq:posterior`) -/

/-- Conditional distribution `θ(z, y) = Pr(Y = y | Z = z)` under `law`. -/
noncomputable def condLaw {α β γ : Type*} [Fintype α] (law : α → ℝ)
    (Y : α → γ) (Z : α → β) (z : β) (y : γ) : ℝ :=
  condProb law (fun a => Y a = y) Z z

/-- Given `(X, Z)`, the variable `Y` is an ordinary `transP`-step from `X` in `H`
(`powers.tex`, Lemma 5). -/
def IsOrdinaryStep {α ζ : Type*} [Fintype α] {n : ℕ} (H : PrunedHost n)
    (law : α → ℝ) (X : α → Fin n) (Z : α → ζ) (Y : α → Fin n) : Prop :=
  ∀ x z b,
    marginal law (fun a => (X a, Z a, Y a)) (x, z, b) =
      marginal law (fun a => (X a, Z a)) (x, z) * H.transP x b

lemma transP_le_inv_c_lo_mul_d {n : ℕ} (H : PrunedHost n) (x b : Fin n) :
    H.transP x b ≤ (H.c_lo * H.d)⁻¹ := by
  classical
  unfold PrunedHost.transP
  split_ifs with hadj
  · have hx_pos : 0 < H.degH x := H.degH_pos_of_adj hadj
    have hlo : H.c_lo * H.d ≤ (H.degH x : ℝ) := (H.degH_bounds x hx_pos).1
    rw [one_div]
    exact inv_anti₀ (mul_pos H.c_lo_pos H.d_pos) hlo
  · have hpos : 0 < H.c_lo * H.d := mul_pos H.c_lo_pos H.d_pos
    exact inv_nonneg.mpr hpos.le

/-- Trivial upper bound `n * θ(z, b) ≤ c_lo⁻¹ * p⁻¹` for an ordinary step `Y` from `X`. -/
lemma ordinaryStep_condLaw_le {α ζ : Type*} [Fintype α] {n : ℕ}
    {H : PrunedHost n} {law : α → ℝ} (hlaw : ∀ a, 0 ≤ law a)
    {X : α → Fin n} {Z : α → ζ} {Y : α → Fin n}
    (hstep : IsOrdinaryStep H law X Z Y) (z : ζ) (b : Fin n) :
    (n : ℝ) * condLaw law Y Z z b ≤ H.c_lo⁻¹ * H.p⁻¹ := by
  classical
  have hnum : prob law (fun a => Y a = b ∧ Z a = z) ≤
      (H.c_lo * H.d)⁻¹ * marginal law Z z := by
    have hsplit : prob law (fun a => Y a = b ∧ Z a = z) =
        ∑ x : Fin n, marginal law (fun a => (X a, Z a, Y a)) (x, z, b) := by
      rw [← sum_prob_and_eq law (fun a => Y a = b ∧ Z a = z) X]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [marginal_eq_prob]
      refine prob_congr (fun _ => rfl) fun a => ?_
      simp [and_comm, and_left_comm]
    have hsplitZ : ∑ x : Fin n, marginal law (fun a => (X a, Z a)) (x, z) = marginal law Z z := by
      rw [marginal_eq_prob, ← sum_prob_and_eq law (fun a => Z a = z) X]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [marginal_eq_prob]
      refine prob_congr (fun _ => rfl) fun a => ?_
      simp [and_comm]
    rw [hsplit]
    calc ∑ x : Fin n, marginal law (fun a => (X a, Z a, Y a)) (x, z, b)
        = ∑ x : Fin n, marginal law (fun a => (X a, Z a)) (x, z) * H.transP x b := by
            refine Finset.sum_congr rfl fun x _ => hstep x z b
      _ ≤ ∑ x : Fin n, marginal law (fun a => (X a, Z a)) (x, z) * (H.c_lo * H.d)⁻¹ := by
            refine Finset.sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_left (transP_le_inv_c_lo_mul_d H x b)
                (marginal_nonneg hlaw _ _)
      _ = (H.c_lo * H.d)⁻¹ * ∑ x : Fin n, marginal law (fun a => (X a, Z a)) (x, z) := by
            rw [← Finset.sum_mul, mul_comm]
      _ = (H.c_lo * H.d)⁻¹ * marginal law Z z := by rw [hsplitZ]
  have hθ : condLaw law Y Z z b ≤ (H.c_lo * H.d)⁻¹ := by
    unfold condLaw condProb
    by_cases hz : marginal law Z z = 0
    · rw [hz, div_zero]
      exact inv_nonneg.mpr (mul_pos H.c_lo_pos H.d_pos).le
    · have hz_pos : 0 < marginal law Z z :=
        lt_of_le_of_ne (marginal_nonneg hlaw Z z) (Ne.symm hz)
      rw [div_le_iff₀ hz_pos]
      exact hnum
  have hmul := mul_le_mul_of_nonneg_left hθ (Nat.cast_nonneg n)
  refine le_trans hmul ?_
  unfold PrunedHost.p
  have hd : H.d ≠ 0 := H.d_pos.ne'
  have hcl : H.c_lo ≠ 0 := H.c_lo_pos.ne'
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr H.n_pos.ne'
  rw [show (n : ℝ) * (H.c_lo * H.d)⁻¹ = H.c_lo⁻¹ * ((H.d / (n : ℝ))⁻¹) by
    field_simp [hd, hcl, hn]]

/-- Subprobability non-injective `j`-tuple mass bound: if `0 ≤ u x ≤ δ` and `∑ u ≤ 1`,
then the product mass of non-injective `j`-tuples is at most `j^2 * δ`. -/
private lemma sum_noninj_prod_le {α : Type*} [Fintype α] [DecidableEq α] {j : ℕ}
    [DecidablePred fun f : Fin j → α => ¬Function.Injective f]
    {u : α → ℝ} {δ : ℝ}
    (hu_nn : ∀ x, 0 ≤ u x) (hu_sum : ∑ x, u x ≤ 1) (hu_le : ∀ x, u x ≤ δ) (hδ : 0 ≤ δ) :
    ∑ f ∈ Finset.univ.filter (fun f : Fin j → α => ¬Function.Injective f),
        ∏ i : Fin j, u (f i) ≤ (j : ℝ) ^ 2 * δ := by
  classical
  have hpair : ∀ i₁ i₂ : Fin j, i₁ ≠ i₂ →
      ∑ f ∈ Finset.univ.filter (fun f : Fin j → α => f i₁ = f i₂),
        ∏ i : Fin j, u (f i) ≤ δ := by
    intro i₁ i₂ hne
    let S := { i : Fin j // i ≠ i₂ }
    let e : { f : Fin j → α // f i₁ = f i₂ } ≃ (S → α) := {
      toFun := fun f i => f.1 i.1
      invFun := fun g =>
        ⟨fun i => if h : i = i₂ then g ⟨i₁, hne⟩ else g ⟨i, h⟩,
         by simp [hne]⟩
      left_inv := fun ⟨f, hf⟩ => by
        ext i
        by_cases h : i = i₂
        · subst h; simp [hf]
        · simp [h]
      right_inv := fun g => by
        ext ⟨i, hi⟩
        simp [hi]
    }
    have hsum_eq :
        ∑ f ∈ Finset.univ.filter (fun f : Fin j → α => f i₁ = f i₂),
          ∏ i : Fin j, u (f i) =
        ∑ f : { f : Fin j → α // f i₁ = f i₂ }, ∏ i : Fin j, u (f.1 i) :=
      Finset.sum_subtype (Finset.univ.filter (fun f : Fin j → α => f i₁ = f i₂))
        (p := fun f => f i₁ = f i₂) (by intro f; simp) (fun f => ∏ i : Fin j, u (f i))
    rw [hsum_eq]
    have hterm : ∀ f : { f : Fin j → α // f i₁ = f i₂ },
        ∏ i : Fin j, u (f.1 i) ≤ δ * ∏ i : S, u (e f i) := by
      intro f
      rw [← Finset.mul_prod_erase Finset.univ (fun i => u (f.1 i)) (Finset.mem_univ i₂)]
      have hprod_eq : ∏ i ∈ Finset.univ.erase i₂, u (f.1 i) = ∏ i : S, u (e f i) :=
        Finset.prod_subtype (Finset.univ.erase i₂) (p := fun i => i ≠ i₂)
          (by intro i; simp) (fun i => u (f.1 i))
      rw [hprod_eq]
      exact mul_le_mul_of_nonneg_right (hu_le (f.1 i₂))
        (Finset.prod_nonneg fun i _ => hu_nn _)
    calc ∑ f : { f : Fin j → α // f i₁ = f i₂ }, ∏ i : Fin j, u (f.1 i)
        ≤ ∑ f : { f : Fin j → α // f i₁ = f i₂ }, δ * ∏ i : S, u (e f i) :=
          Finset.sum_le_sum fun f _ => hterm f
      _ = δ * ∑ f : { f : Fin j → α // f i₁ = f i₂ }, ∏ i : S, u (e f i) := by
          rw [← Finset.mul_sum]
      _ = δ * ∑ g : S → α, ∏ i : S, u (g i) := by
          congr 1
          exact Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = δ * ∏ _i : S, ∑ x : α, u x := by
          rw [← Fintype.prod_sum]
      _ ≤ δ * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ hδ
          rw [Finset.prod_const]
          exact pow_le_one₀ (Finset.sum_nonneg fun x _ => hu_nn x) hu_sum
      _ = δ := mul_one δ
  have hcov : ∀ f ∈ Finset.univ.filter (fun f : Fin j → α => ¬Function.Injective f),
      ∏ i : Fin j, u (f i) ≤
        ∑ i₁ : Fin j, ∑ i₂ ∈ Finset.univ.erase i₁,
          if f i₁ = f i₂ then ∏ i : Fin j, u (f i) else 0 := by
    intro f hf
    have hnot : ¬Function.Injective f := (Finset.mem_filter.mp hf).2
    unfold Function.Injective at hnot
    push Not at hnot
    rcases hnot with ⟨i₁, i₂, heq, hne⟩
    have hi₂ : i₂ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
    have hinner : ∏ i : Fin j, u (f i) ≤
        ∑ i₂' ∈ Finset.univ.erase i₁, if f i₁ = f i₂' then ∏ i : Fin j, u (f i) else 0 := by
      have := Finset.single_le_sum (f := fun i₂' =>
          if f i₁ = f i₂' then ∏ i : Fin j, u (f i) else 0)
        (fun _ _ => by split_ifs; exact Finset.prod_nonneg fun _ _ => hu_nn _; exact le_rfl)
        hi₂
      simpa [heq] using this
    refine le_trans hinner ?_
    exact Finset.single_le_sum
      (f := fun i₁' => ∑ i₂' ∈ Finset.univ.erase i₁',
        if f i₁' = f i₂' then ∏ i : Fin j, u (f i) else 0)
      (fun _ _ => Finset.sum_nonneg fun _ _ => by
        split_ifs; exact Finset.prod_nonneg fun _ _ => hu_nn _; exact le_rfl)
      (Finset.mem_univ i₁)
  calc ∑ f ∈ Finset.univ.filter (fun f : Fin j → α => ¬Function.Injective f),
          ∏ i : Fin j, u (f i)
      ≤ ∑ f ∈ Finset.univ.filter (fun f : Fin j → α => ¬Function.Injective f),
          ∑ i₁ : Fin j, ∑ i₂ ∈ Finset.univ.erase i₁,
            if f i₁ = f i₂ then ∏ i : Fin j, u (f i) else 0 :=
        Finset.sum_le_sum hcov
    _ ≤ ∑ f : Fin j → α,
          ∑ i₁ : Fin j, ∑ i₂ ∈ Finset.univ.erase i₁,
            if f i₁ = f i₂ then ∏ i : Fin j, u (f i) else 0 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
            split_ifs; exact Finset.prod_nonneg fun _ _ => hu_nn _; exact le_rfl
    _ = ∑ i₁ : Fin j, ∑ i₂ ∈ Finset.univ.erase i₁,
          ∑ f ∈ Finset.univ.filter (fun f : Fin j → α => f i₁ = f i₂),
            ∏ i : Fin j, u (f i) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i₂ _ => ?_
        rw [Finset.sum_filter]
    _ ≤ ∑ i₁ : Fin j, ∑ _i₂ ∈ Finset.univ.erase i₁, δ := by
        refine Finset.sum_le_sum fun i₁ _ => Finset.sum_le_sum fun i₂ hi₂ => ?_
        exact hpair i₁ i₂ (Finset.mem_erase.mp hi₂).1.symm
    _ ≤ ∑ _i₁ : Fin j, ∑ _i₂ : Fin j, δ := by
        refine Finset.sum_le_sum fun i₁ _ => ?_
        exact Finset.sum_le_univ_sum_of_nonneg fun _ => hδ
    _ = (j : ℝ) ^ 2 * δ := by
        simp [sq]
        ring

/-- Finite-index quantitative expectation bound for Lemma 5 (`lem:post`): on the retained set
`Ret = { (z, b) | η ≤ Pr(E | Z = z, Y = b) ∧ maxCondAtom(E, X | Z = z, Y = b) ≤ δ }` with
`2 * j^2 * δ ≤ η^j`, we have `E[1_Ret * (n * θ(Z, Y))^{j - 1} / D_j(Y)] ≤ 4 / (η^j * c_lo^j)`. -/
theorem lemma_posterior_expect_bound {α ζ : Type*} [Fintype α] [Fintype ζ] {n q j : ℕ}
    {H : PrunedHost n} (S : ScoreSystem H q) (hj2 : 2 ≤ j) (hjq : j ≤ q)
    {law : α → ℝ} (hlaw : IsProb law)
    (E : α → Prop) (X : α → Fin n) (Z : α → ζ) (Y : α → Fin n)
    (hstep : IsOrdinaryStep H law X Z Y)
    {η δ : ℝ} (hη : 0 < η) (hδ : 0 ≤ δ) (hδ_small : 2 * (j : ℝ) ^ 2 * δ ≤ η ^ j) :
    let Ret : α → Prop := fun a =>
      η ≤ condProb law E (fun ω => (Z ω, Y ω)) (Z a, Y a) ∧
      maxCondAtom law E X (fun ω => (Z ω, Y ω)) (Z a, Y a) ≤ δ
    expect (restrict law Ret)
      (fun a => ((n : ℝ) * condLaw law Y Z (Z a) (Y a)) ^ (j - 1) / S.DScore j (Y a)) ≤
      4 / (η ^ j * H.c_lo ^ j) := by
  classical
  intro Ret
  let RetPair : ζ × Fin n → Prop := fun p =>
    η ≤ condProb law E (fun ω => (Z ω, Y ω)) p ∧
    maxCondAtom law E X (fun ω => (Z ω, Y ω)) p ≤ δ
  have hexp_eq :
      expect (restrict law Ret)
        (fun a => ((n : ℝ) * condLaw law Y Z (Z a) (Y a)) ^ (j - 1) / S.DScore j (Y a)) =
      ∑ z : ζ, marginal law Z z *
        ∑ b ∈ Finset.univ.filter (fun b : Fin n => RetPair (z, b)),
          condLaw law Y Z z b * (((n : ℝ) * condLaw law Y Z z b) ^ (j - 1) / S.DScore j b) := by
    have h1 :
        expect (restrict law Ret)
          (fun a => ((n : ℝ) * condLaw law Y Z (Z a) (Y a)) ^ (j - 1) / S.DScore j (Y a)) =
        expect law (fun a => if RetPair (Z a, Y a) then
          ((n : ℝ) * condLaw law Y Z (Z a) (Y a)) ^ (j - 1) / S.DScore j (Y a) else 0) := by
      unfold expect restrict
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : RetPair (Z a, Y a) <;> simp [Ret, RetPair, h]
    rw [h1, expect_comp_eq_expect_marginal law (fun a => (Z a, Y a))
      (fun p => if RetPair p then ((n : ℝ) * condLaw law Y Z p.1 p.2) ^ (j - 1) / S.DScore j p.2 else 0)]
    unfold expect
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hmarg : marginal law (fun a => (Z a, Y a)) (z, b) =
        marginal law Z z * condLaw law Y Z z b := by
      unfold condLaw
      rw [marginal_mul_condProb hlaw.1 (fun a => Y a = b) Z z, marginal_eq_prob]
      refine prob_congr (fun _ => rfl) fun a => ?_
      simp [and_comm]
    by_cases h : RetPair (z, b)
    · simp only [h, ↓reduceIte, hmarg, mul_assoc]
    · simp only [h, ↓reduceIte, mul_zero]
  rw [hexp_eq]
  have hper_z : ∀ z : ζ,
      ∑ b ∈ Finset.univ.filter (fun b : Fin n => RetPair (z, b)),
        condLaw law Y Z z b * (((n : ℝ) * condLaw law Y Z z b) ^ (j - 1) / S.DScore j b) ≤
      4 / (η ^ j * H.c_lo ^ j) := by
    intro z
    let π : Fin n → ℝ := fun x => condLaw law X Z z x
    have hπ_nn : ∀ x, 0 ≤ π x := fun x => condProb_nonneg hlaw.1 _ Z z
    have hπ_sum : ∑ x : Fin n, π x ≤ 1 := by
      have h1 : ∑ x : Fin n, π x = condProb law (fun _ => True) Z z := by
        have := sum_condAtom_eq_condProb law (fun _ => True) X Z z
        rw [← this]
        refine Finset.sum_congr rfl fun x _ => ?_
        unfold π condLaw condAtom condProb
        congr 1
        exact prob_congr (fun _ => rfl) fun a => by simp
      rw [h1]
      exact condProb_le_one hlaw.1 _ Z z
    have hpoint : ∀ b : Fin n, ∀ x : Fin n,
        condLaw law Y Z z b * condAtom law E X (fun ω => (Z ω, Y ω)) (z, b) x ≤
          π x * H.transP x b := by
      intro b x
      unfold condLaw condAtom condProb π
      by_cases hz : marginal law Z z = 0
      · rw [hz, div_zero, zero_mul]
        exact mul_nonneg (div_nonneg (prob_nonneg hlaw.1 _) (marginal_nonneg hlaw.1 _ _))
          (H.transP_nonneg x b)
      · have hz_pos : 0 < marginal law Z z :=
          lt_of_le_of_ne (marginal_nonneg hlaw.1 Z z) (Ne.symm hz)
        by_cases hzb : marginal law (fun ω => (Z ω, Y ω)) (z, b) = 0
        · rw [hzb, div_zero, mul_zero]
          exact mul_nonneg (div_nonneg (prob_nonneg hlaw.1 _) hz_pos.le) (H.transP_nonneg x b)
        · have heq_num : prob law (fun a => Y a = b ∧ Z a = z) =
              marginal law (fun ω => (Z ω, Y ω)) (z, b) := by
            rw [marginal_eq_prob]
            exact prob_congr (fun _ => rfl) fun a => by simp [and_comm]
          rw [heq_num]
          have hcancel :
              marginal law (fun ω => (Z ω, Y ω)) (z, b) / marginal law Z z *
                (prob law (fun a => (E a ∧ X a = x) ∧ (Z a, Y a) = (z, b)) /
                  marginal law (fun ω => (Z ω, Y ω)) (z, b)) =
              prob law (fun a => (E a ∧ X a = x) ∧ (Z a, Y a) = (z, b)) / marginal law Z z := by
            field_simp [hz, hzb]
          rw [hcancel]
          unfold condLaw condProb
          rw [div_mul_eq_mul_div]
          refine div_le_div_of_nonneg_right ?_ hz_pos.le
          have hle1 : prob law (fun a => (E a ∧ X a = x) ∧ (Z a, Y a) = (z, b)) ≤
              marginal law (fun a => (X a, Z a, Y a)) (x, z, b) := by
            rw [marginal_eq_prob]
            exact prob_mono hlaw.1 fun a ⟨⟨_, hX⟩, hZY⟩ => by
              have h1 := congrArg Prod.fst hZY
              have h2 := congrArg Prod.snd hZY
              exact Prod.ext hX (Prod.ext h1 h2)
          have heq2 : marginal law (fun a => (X a, Z a)) (x, z) =
              prob law (fun a => X a = x ∧ Z a = z) := by
            rw [marginal_eq_prob]
            exact prob_congr (fun _ => rfl) fun a => by simp
          rw [← heq2, ← hstep x z b]
          exact hle1
    have hret_step : ∀ b ∈ Finset.univ.filter (fun b : Fin n => RetPair (z, b)),
        (η ^ j / 2) * ((condLaw law Y Z z b) ^ j / S.DScore j b) ≤
          (H.c_lo * H.d)⁻¹ ^ j *
            ∑ f ∈ Finset.univ.filter (fun f : Fin j → Fin n => Function.Injective f),
              (∏ i : Fin j, π (f i)) *
                (if b ∈ commonNbrs H.hostG.graph f then (1 : ℝ) / S.DScore j b else 0) := by
      intro b hb
      have hRet : RetPair (z, b) := (Finset.mem_filter.mp hb).2
      let u : Fin n → ℝ := condAtom law E X (fun ω => (Z ω, Y ω)) (z, b)
      have hu_nn : ∀ x, 0 ≤ u x := fun x => condProb_nonneg hlaw.1 _ _ _
      have hu_sum_eq : ∑ x : Fin n, u x = condProb law E (fun ω => (Z ω, Y ω)) (z, b) :=
        sum_condAtom_eq_condProb law E X (fun ω => (Z ω, Y ω)) (z, b)
      have hu_sum_ge : η ≤ ∑ x : Fin n, u x := hu_sum_eq.symm ▸ hRet.1
      have hu_sum_le : ∑ x : Fin n, u x ≤ 1 := hu_sum_eq.symm ▸ condProb_le_one hlaw.1 _ _ _
      have hu_le_δ : ∀ x, u x ≤ δ := fun x =>
        le_trans (condAtom_le_maxCondAtom law E X (fun ω => (Z ω, Y ω)) (z, b) x) hRet.2
      have htot : ∑ f : Fin j → Fin n, ∏ i : Fin j, u (f i) = (∑ x : Fin n, u x) ^ j := by
        rw [← Fintype.prod_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hpart :
          (∑ f ∈ Finset.univ.filter (fun f : Fin j → Fin n => Function.Injective f),
              ∏ i : Fin j, u (f i)) +
          (∑ f ∈ Finset.univ.filter (fun f : Fin j → Fin n => ¬Function.Injective f),
              ∏ i : Fin j, u (f i)) =
          ∑ f : Fin j → Fin n, ∏ i : Fin j, u (f i) :=
        Finset.sum_filter_add_sum_filter_not _ _ _
      have hnoninj := sum_noninj_prod_le (j := j) hu_nn hu_sum_le hu_le_δ hδ
      have hinj_ge : η ^ j / 2 ≤
          ∑ f ∈ Finset.univ.filter (fun f : Fin j → Fin n => Function.Injective f),
            ∏ i : Fin j, u (f i) := by
        have hpow_ge : η ^ j ≤ (∑ x : Fin n, u x) ^ j :=
          pow_le_pow_left₀ hη.le hu_sum_ge j
        linarith
      have hθ_nn : 0 ≤ condLaw law Y Z z b := condProb_nonneg hlaw.1 _ Z z
      have hD_pos : 0 < S.DScore j b := S.DScore_pos j b
      have h1 : (η ^ j / 2) * ((condLaw law Y Z z b) ^ j / S.DScore j b) ≤
          ∑ f ∈ Finset.univ.filter (fun f : Fin j → Fin n => Function.Injective f),
            (∏ i : Fin j, (condLaw law Y Z z b * u (f i))) / S.DScore j b := by
        rw [← Finset.sum_div]
        have hprod_mul : ∀ f : Fin j → Fin n,
            ∏ i : Fin j, (condLaw law Y Z z b * u (f i)) =
              (condLaw law Y Z z b) ^ j * ∏ i : Fin j, u (f i) := by
          intro f
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        simp_rw [hprod_mul, ← Finset.mul_sum]
        have hrewL : (η ^ j / 2) * (condLaw law Y Z z b ^ j / S.DScore j b) =
            (condLaw law Y Z z b ^ j / S.DScore j b) * (η ^ j / 2) := mul_comm _ _
        have hrewR : (condLaw law Y Z z b ^ j *
            ∑ f ∈ Finset.univ.filter (fun f : Fin j → Fin n => Function.Injective f),
              ∏ i : Fin j, u (f i)) / S.DScore j b =
            (condLaw law Y Z z b ^ j / S.DScore j b) *
              ∑ f ∈ Finset.univ.filter (fun f : Fin j → Fin n => Function.Injective f),
                ∏ i : Fin j, u (f i) := div_mul_eq_mul_div _ _ _ |>.symm
        rw [hrewL, hrewR]
        exact mul_le_mul_of_nonneg_left hinj_ge
          (div_nonneg (pow_nonneg hθ_nn j) hD_pos.le)
      refine le_trans h1 ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun f _ => ?_
      have hprod_le : ∏ i : Fin j, (condLaw law Y Z z b * u (f i)) ≤
          ∏ i : Fin j, (π (f i) * H.transP (f i) b) :=
        prod_le_prod_nonneg Finset.univ (fun i _ => mul_nonneg hθ_nn (hu_nn _))
          (fun i _ => hpoint b (f i))
      by_cases hcb : b ∈ commonNbrs H.hostG.graph f
      · simp only [hcb, ↓reduceIte]
        have hprod_le2 : ∏ i : Fin j, (π (f i) * H.transP (f i) b) ≤
            (H.c_lo * H.d)⁻¹ ^ j * ∏ i : Fin j, π (f i) := by
          rw [Finset.prod_mul_distrib, mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ => hπ_nn _)
          calc ∏ i : Fin j, H.transP (f i) b
              ≤ ∏ _i : Fin j, (H.c_lo * H.d)⁻¹ :=
                prod_le_prod_nonneg Finset.univ (fun i _ => H.transP_nonneg _ _)
                  (fun i _ => transP_le_inv_c_lo_mul_d H (f i) b)
            _ = (H.c_lo * H.d)⁻¹ ^ j := by simp
        have h3 := le_trans hprod_le hprod_le2
        have h4 := div_le_div_of_nonneg_right h3 hD_pos.le
        simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h4
      · simp only [hcb, ↓reduceIte, mul_zero]
        have hzero : ∏ i : Fin j, (π (f i) * H.transP (f i) b) = 0 := by
          have hex : ∃ i : Fin j, ¬H.hostG.graph.Adj b (f i) := by
            by_contra hall
            push Not at hall
            exact hcb (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hall⟩)
          rcases hex with ⟨i₀, hi₀⟩
          refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
          have hnotH : ¬H.subH.Adj (f i₀) b := fun hadj =>
            hi₀ (H.hostG.graph.symm.symm _ _ (H.subH_le hadj))
          have ht0 : H.transP (f i₀) b = 0 := by simp [PrunedHost.transP, hnotH]
          rw [ht0, mul_zero]
        have hle0 : ∏ i : Fin j, (condLaw law Y Z z b * u (f i)) ≤ 0 := hzero ▸ hprod_le
        exact div_nonpos_of_nonpos_of_nonneg hle0 hD_pos.le
    have hsum_ret := Finset.sum_le_sum hret_step
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm] at hsum_ret
    have hinner_le :
        ∑ f ∈ Finset.univ.filter (fun f : Fin j → Fin n => Function.Injective f),
          ∑ b ∈ Finset.univ.filter (fun b : Fin n => RetPair (z, b)),
            (∏ i : Fin j, π (f i)) *
              (if b ∈ commonNbrs H.hostG.graph f then (1 : ℝ) / S.DScore j b else 0) ≤
        2 * (n : ℝ) * H.p ^ j := by
      calc ∑ f ∈ Finset.univ.filter (fun f : Fin j → Fin n => Function.Injective f),
            ∑ b ∈ Finset.univ.filter (fun b : Fin n => RetPair (z, b)),
              (∏ i : Fin j, π (f i)) *
                (if b ∈ commonNbrs H.hostG.graph f then (1 : ℝ) / S.DScore j b else 0)
          ≤ ∑ f ∈ Finset.univ.filter (fun f : Fin j → Fin n => Function.Injective f),
              (∏ i : Fin j, π (f i)) * (2 * (n : ℝ) * H.p ^ j) := by
            refine Finset.sum_le_sum fun f hf => ?_
            rw [← Finset.mul_sum]
            refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ => hπ_nn _)
            have hle_all :
                ∑ b ∈ Finset.univ.filter (fun b : Fin n => RetPair (z, b)),
                  (if b ∈ commonNbrs H.hostG.graph f then (1 : ℝ) / S.DScore j b else 0) ≤
                ∑ b ∈ commonNbrs H.hostG.graph f, (1 : ℝ) / S.DScore j b := by
              calc ∑ b ∈ Finset.univ.filter (fun b : Fin n => RetPair (z, b)),
                    (if b ∈ commonNbrs H.hostG.graph f then (1 : ℝ) / S.DScore j b else 0)
                  ≤ ∑ b : Fin n,
                      (if b ∈ commonNbrs H.hostG.graph f then (1 : ℝ) / S.DScore j b else 0) :=
                    Finset.sum_le_univ_sum_of_nonneg fun b => by
                      split_ifs; exact div_nonneg zero_le_one (S.DScore_pos j b).le; exact le_rfl
                _ = ∑ b ∈ commonNbrs H.hostG.graph f, (1 : ℝ) / S.DScore j b := by
                    rw [← Finset.sum_filter]
                    congr 1; ext b; simp
            exact le_trans hle_all (S.eq_delta_DScore hj2 hjq (Finset.mem_filter.mp hf).2)
        _ = (∑ f ∈ Finset.univ.filter (fun f : Fin j → Fin n => Function.Injective f),
              ∏ i : Fin j, π (f i)) * (2 * (n : ℝ) * H.p ^ j) := by rw [← Finset.sum_mul]
        _ ≤ (∑ f : Fin j → Fin n, ∏ i : Fin j, π (f i)) * (2 * (n : ℝ) * H.p ^ j) := by
            have hp_nn : 0 ≤ 2 * (n : ℝ) * H.p ^ j := by
              have := H.p_pos; positivity
            refine mul_le_mul_of_nonneg_right ?_ hp_nn
            exact Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.prod_nonneg fun _ _ => hπ_nn _
        _ = (∑ x : Fin n, π x) ^ j * (2 * (n : ℝ) * H.p ^ j) := by
            rw [← Fintype.prod_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ 1 ^ j * (2 * (n : ℝ) * H.p ^ j) := by
            have hp_nn : 0 ≤ 2 * (n : ℝ) * H.p ^ j := by
              have := H.p_pos; positivity
            refine mul_le_mul_of_nonneg_right ?_ hp_nn
            exact pow_le_pow_left₀ (Finset.sum_nonneg fun x _ => hπ_nn x) hπ_sum j
        _ = 2 * (n : ℝ) * H.p ^ j := by simp
    have hη_pos : 0 < η ^ j / 2 := by positivity
    have hbound1 :
        (η ^ j / 2) * ∑ b ∈ Finset.univ.filter (fun b : Fin n => RetPair (z, b)),
          (condLaw law Y Z z b) ^ j / S.DScore j b ≤
        (H.c_lo * H.d)⁻¹ ^ j * (2 * (n : ℝ) * H.p ^ j) := by
      have hcd_nn : 0 ≤ (H.c_lo * H.d)⁻¹ ^ j := by
        have := H.c_lo_pos; have := H.d_pos; positivity
      exact le_trans hsum_ret (mul_le_mul_of_nonneg_left hinner_le hcd_nn)
    have hrew_lhs :
        ∑ b ∈ Finset.univ.filter (fun b : Fin n => RetPair (z, b)),
          condLaw law Y Z z b * (((n : ℝ) * condLaw law Y Z z b) ^ (j - 1) / S.DScore j b) =
        (n : ℝ) ^ (j - 1) *
          ∑ b ∈ Finset.univ.filter (fun b : Fin n => RetPair (z, b)),
            (condLaw law Y Z z b) ^ j / S.DScore j b := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hj1 : j - 1 + 1 = j := by omega
      rw [mul_pow, ← mul_div_assoc, ← mul_div_assoc]
      congr 1
      have : condLaw law Y Z z b * ((n : ℝ) ^ (j - 1) * condLaw law Y Z z b ^ (j - 1)) =
          (n : ℝ) ^ (j - 1) * (condLaw law Y Z z b ^ (j - 1) * condLaw law Y Z z b) := by ring
      rw [this, ← pow_succ, hj1]
    rw [hrew_lhs]
    have hmul_n := mul_le_mul_of_nonneg_left hbound1 (pow_nonneg (Nat.cast_nonneg n) (j - 1))
    have halg :
        (n : ℝ) ^ (j - 1) * ((H.c_lo * H.d)⁻¹ ^ j * (2 * (n : ℝ) * H.p ^ j)) =
        2 / H.c_lo ^ j := by
      have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr H.n_pos.ne'
      have hd : H.d ≠ 0 := H.d_pos.ne'
      have hcl : H.c_lo ≠ 0 := H.c_lo_pos.ne'
      have hj1 : j - 1 + 1 = j := by omega
      unfold PrunedHost.p
      rw [mul_inv, mul_pow, div_pow]
      have hnp : (n : ℝ) ^ (j - 1) * (n : ℝ) = (n : ℝ) ^ j := by
        rw [← pow_succ, hj1]
      calc (n : ℝ) ^ (j - 1) * ((H.c_lo⁻¹ ^ j * H.d⁻¹ ^ j) * (2 * (n : ℝ) * (H.d ^ j / (n : ℝ) ^ j)))
          = 2 * ((n : ℝ) ^ (j - 1) * (n : ℝ)) * H.c_lo⁻¹ ^ j * (H.d⁻¹ ^ j * H.d ^ j) / (n : ℝ) ^ j := by
            ring
        _ = 2 * (n : ℝ) ^ j * H.c_lo⁻¹ ^ j * (H.d⁻¹ * H.d) ^ j / (n : ℝ) ^ j := by
            rw [hnp, ← mul_pow]
        _ = 2 / H.c_lo ^ j := by
            rw [inv_mul_cancel₀ hd, one_pow, mul_one, inv_pow]
            field_simp [hn, hcl]
    rw [halg] at hmul_n
    have hstep2 :
        (η ^ j / 2) * ((n : ℝ) ^ (j - 1) *
          ∑ b ∈ Finset.univ.filter (fun b : Fin n => RetPair (z, b)),
            (condLaw law Y Z z b) ^ j / S.DScore j b) ≤ 2 / H.c_lo ^ j := by
      linarith
    have hdiv_final := (le_div_iff₀' hη_pos).mpr hstep2
    have hrhs_eq : (2 / H.c_lo ^ j) / (η ^ j / 2) = 4 / (η ^ j * H.c_lo ^ j) := by
      have h1 : η ^ j ≠ 0 := (pow_pos hη j).ne'
      have h2 : H.c_lo ^ j ≠ 0 := (pow_pos H.c_lo_pos j).ne'
      field_simp [h1, h2]
      ring
    rwa [hrhs_eq] at hdiv_final
  calc ∑ z : ζ, marginal law Z z *
          ∑ b ∈ Finset.univ.filter (fun b : Fin n => RetPair (z, b)),
            condLaw law Y Z z b * (((n : ℝ) * condLaw law Y Z z b) ^ (j - 1) / S.DScore j b)
      ≤ ∑ z : ζ, marginal law Z z * (4 / (η ^ j * H.c_lo ^ j)) :=
        Finset.sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_left (hper_z z) (marginal_nonneg hlaw.1 Z z)
    _ = (∑ z : ζ, marginal law Z z) * (4 / (η ^ j * H.c_lo ^ j)) := by rw [← Finset.sum_mul]
    _ = 4 / (η ^ j * H.c_lo ^ j) := by rw [(hlaw.marginal Z).2, one_mul]

/-- **Lemma 5 (`lem:post`, An observed neighbour, `eq:posterior`):**
If given `(X, Z)` the variable `Y` is an ordinary `transP`-step from `X`, and `X` is diffuse
given `(Z, Y)` on `E` along a sequence of pruned hosts with uniformly bounded-below `c_lo`,
then `n * θ(Y) ≲ S(Y)` on `E` outside arbitrarily small fixed loss. -/
theorem lemma_posterior {n : ℕ → ℕ} {q : ℕ}
    (H : ∀ k, PrunedHost (n k)) (S : ∀ k, ScoreSystem (H k) q)
    {c_lo_min : ℝ} (hc_lo_min : 0 < c_lo_min) (hc_lo : ∀ k, c_lo_min ≤ (H k).c_lo)
    (PSeq : ProbSeq) {ζ : ℕ → Type*} [∀ k, Fintype (ζ k)]
    (E : ∀ k, PSeq.Ω k → Prop)
    (X : ∀ k, PSeq.Ω k → Fin (n k))
    (Z : ∀ k, PSeq.Ω k → ζ k)
    (Y : ∀ k, PSeq.Ω k → Fin (n k))
    (hstep : ∀ k, IsOrdinaryStep (H k) (PSeq.law k) (X k) (Z k) (Y k))
    (hdiff : IsDiffuse PSeq E X (fun k a => (Z k a, Y k a))) :
    ArbitrarilySmallLoss PSeq E
      (fun k a => (n k : ℝ) * condLaw (PSeq.law k) (Y k) (Z k) (Z k a) (Y k a))
      (fun k a => (S k).SScore (Y k a)) := by
  classical
  have hq2 : 2 ≤ q := (S 0).q_ge_two
  obtain ⟨δ, hδ_pos, hδ_tend, hprob_tend⟩ := hdiff.uniform_atom_bound
  intro η hη
  let η₁ : ℝ := η / 4
  have hη₁ : 0 < η₁ := by dsimp only [η₁]; linarith
  let B : ℝ := 4 / ((min 1 η₁) ^ q * (min 1 c_lo_min) ^ q)
  have hB_pos : 0 < B := by
    have h1 : 0 < min (1 : ℝ) η₁ := lt_min zero_lt_one hη₁
    have h2 : 0 < min (1 : ℝ) c_lo_min := lt_min zero_lt_one hc_lo_min
    positivity
  let K : ℝ := 2 * (q : ℝ) * B / η
  have hK_pos : 0 < K := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    positivity
  let C : ℝ := max c_lo_min⁻¹ (max 1 K)
  have hC_pos : 0 < C := lt_of_lt_of_le (inv_pos.mpr hc_lo_min) (le_max_left _ _)
  have hδ_thresh_pos : 0 < (min 1 η₁) ^ q / (2 * (q : ℝ) ^ 2) := by
    have h1 : 0 < min (1 : ℝ) η₁ := lt_min zero_lt_one hη₁
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    positivity
  rw [Metric.tendsto_atTop] at hδ_tend hprob_tend
  obtain ⟨k₁, hk₁⟩ := hδ_tend ((min 1 η₁) ^ q / (2 * (q : ℝ) ^ 2)) hδ_thresh_pos
  obtain ⟨k₂, hk₂⟩ := hprob_tend (η / 4) (by linarith)
  refine ⟨C, hC_pos, max k₁ k₂, fun k hk => ?_⟩
  have hk_ge1 : k₁ ≤ k := le_trans (le_max_left _ _) hk
  have hk_ge2 : k₂ ≤ k := le_trans (le_max_right _ _) hk
  have hδ_lt : δ k < (min 1 η₁) ^ q / (2 * (q : ℝ) ^ 2) := by
    have hdist := hk₁ k hk_ge1
    rw [Real.dist_eq, sub_zero, abs_of_pos (hδ_pos k)] at hdist
    exact hdist
  have hprob_lt : prob (PSeq.law k)
      (fun a => δ k ≤ maxCondAtom (PSeq.law k) (E k) (X k) (fun ω => (Z k ω, Y k ω))
        (Z k a, Y k a)) < η / 4 := by
    have hdist := hk₂ k hk_ge2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (prob_nonneg (PSeq.isProb k).1 _)] at hdist
    exact hdist
  let Ret : PSeq.Ω k → Prop := fun a =>
    η₁ ≤ condProb (PSeq.law k) (E k) (fun ω => (Z k ω, Y k ω)) (Z k a, Y k a) ∧
    maxCondAtom (PSeq.law k) (E k) (X k) (fun ω => (Z k ω, Y k ω)) (Z k a, Y k a) ≤ δ k
  let BadJ : ℕ → PSeq.Ω k → Prop := fun j a =>
    Ret a ∧ K < ((n k : ℝ) * condLaw (PSeq.law k) (Y k) (Z k) (Z k a) (Y k a)) ^ (j - 1) /
      (S k).DScore j (Y k a)
  have hcover : ∀ a : PSeq.Ω k,
      E k a ∧ ¬((n k : ℝ) * condLaw (PSeq.law k) (Y k) (Z k) (Z k a) (Y k a) ≤
        C * (S k).SScore (Y k a)) →
      (E k a ∧ condProb (PSeq.law k) (E k) (fun ω => (Z k ω, Y k ω)) (Z k a, Y k a) < η₁) ∨
      (δ k ≤ maxCondAtom (PSeq.law k) (E k) (X k) (fun ω => (Z k ω, Y k ω)) (Z k a, Y k a)) ∨
      (∃ j ∈ Finset.Icc 2 q, BadJ j a) := by
    intro a ⟨hEa, hfail⟩
    by_cases h1 : condProb (PSeq.law k) (E k) (fun ω => (Z k ω, Y k ω)) (Z k a, Y k a) < η₁
    · exact Or.inl ⟨hEa, h1⟩
    · by_cases h2 : δ k ≤ maxCondAtom (PSeq.law k) (E k) (X k) (fun ω => (Z k ω, Y k ω))
          (Z k a, Y k a)
      · exact Or.inr (Or.inl h2)
      · right; right
        have hRet_a : Ret a := ⟨not_lt.mp h1, le_of_not_ge h2⟩
        by_contra hnone
        push Not at hnone
        apply hfail
        unfold ScoreSystem.SScore
        rw [mul_min_of_nonneg _ _ hC_pos.le]
        refine le_min ?_ ?_
        · have htriv := ordinaryStep_condLaw_le (PSeq.isProb k).1 (hstep k) (Z k a) (Y k a)
          have hcl_inv : (H k).c_lo⁻¹ ≤ c_lo_min⁻¹ := inv_anti₀ hc_lo_min (hc_lo k)
          have hcl_le_C : (H k).c_lo⁻¹ ≤ C := le_trans hcl_inv (le_max_left _ _)
          exact le_trans htriv (mul_le_mul_of_nonneg_right hcl_le_C (inv_nonneg.mpr (H k).p_pos.le))
        · rw [← div_le_iff₀' hC_pos, Finset.le_inf'_iff]
          intro j hj
          rw [div_le_iff₀' hC_pos]
          have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
          have hleK : ((n k : ℝ) * condLaw (PSeq.law k) (Y k) (Z k) (Z k a) (Y k a)) ^ (j - 1) /
              (S k).DScore j (Y k a) ≤ K := not_lt.mp (fun hlt => hnone j hj ⟨hRet_a, hlt⟩)
          have hD_pos : 0 < (S k).DScore j (Y k a) := (S k).DScore_pos j (Y k a)
          have hpow_le : ((n k : ℝ) * condLaw (PSeq.law k) (Y k) (Z k) (Z k a) (Y k a)) ^ (j - 1) ≤
              K * (S k).DScore j (Y k a) := (div_le_iff₀ hD_pos).mp hleK
          have hK_le_C : K ≤ C := le_trans (le_max_right 1 K) (le_max_right _ _)
          have h1_le_C : 1 ≤ C := le_trans (le_max_left 1 K) (le_max_right _ _)
          have hj1_pos : (0 : ℝ) < (j : ℝ) - 1 := by
            have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
            linarith
          have hexp_pos : 0 < 1 / ((j : ℝ) - 1) := by positivity
          have hexp_le1 : 1 / ((j : ℝ) - 1) ≤ 1 := by
            have : (1 : ℝ) ≤ (j : ℝ) - 1 := by
              have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
              linarith
            exact (div_le_one hj1_pos).mpr this
          have hnn : 0 ≤ (n k : ℝ) * condLaw (PSeq.law k) (Y k) (Z k) (Z k a) (Y k a) :=
            mul_nonneg (Nat.cast_nonneg _) (condProb_nonneg (PSeq.isProb k).1 _ _ _)
          have hrpow_eq :
              (((n k : ℝ) * condLaw (PSeq.law k) (Y k) (Z k) (Z k a) (Y k a)) ^ (j - 1 : ℕ)) ^
                (1 / ((j : ℝ) - 1)) =
              (n k : ℝ) * condLaw (PSeq.law k) (Y k) (Z k) (Z k a) (Y k a) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
            have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega), Nat.cast_one]
            rw [hcast, mul_one_div_cancel hj1_pos.ne', Real.rpow_one]
          calc (n k : ℝ) * condLaw (PSeq.law k) (Y k) (Z k) (Z k a) (Y k a)
              = (((n k : ℝ) * condLaw (PSeq.law k) (Y k) (Z k) (Z k a) (Y k a)) ^ (j - 1 : ℕ)) ^
                  (1 / ((j : ℝ) - 1)) := hrpow_eq.symm
            _ ≤ (K * (S k).DScore j (Y k a)) ^ (1 / ((j : ℝ) - 1)) :=
                  Real.rpow_le_rpow (pow_nonneg hnn _) hpow_le hexp_pos.le
            _ = K ^ (1 / ((j : ℝ) - 1)) * ((S k).DScore j (Y k a)) ^ (1 / ((j : ℝ) - 1)) :=
                  Real.mul_rpow hK_pos.le hD_pos.le
            _ ≤ C ^ (1 / ((j : ℝ) - 1)) * ((S k).DScore j (Y k a)) ^ (1 / ((j : ℝ) - 1)) := by
                  gcongr
            _ ≤ C ^ (1 : ℝ) * ((S k).DScore j (Y k a)) ^ (1 / ((j : ℝ) - 1)) := by
                  gcongr
            _ = C * ((S k).DScore j (Y k a)) ^ (1 / ((j : ℝ) - 1)) := by rw [Real.rpow_one]
  have hp1 : prob (PSeq.law k)
      (fun a => E k a ∧ condProb (PSeq.law k) (E k) (fun ω => (Z k ω, Y k ω)) (Z k a, Y k a) < η₁) ≤
      η / 4 := by
    have hpr := prune_low_cond_mass_loss (PSeq.isProb k).1 (E k)
      (fun ω => (Z k ω, Y k ω)) hη₁.le
    rw [(PSeq.isProb k).2, mul_one] at hpr
    exact hpr
  have hp3 : prob (PSeq.law k) (fun a => ∃ j ∈ Finset.Icc 2 q, BadJ j a) ≤ η / 2 := by
    refine le_trans (prob_exists_finset_le (PSeq.isProb k).1 (Finset.Icc 2 q) BadJ) ?_
    have hper_j : ∀ j ∈ Finset.Icc 2 q, prob (PSeq.law k) (BadJ j) ≤ η / (2 * (q : ℝ)) := by
      intro j hj
      have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjq : j ≤ q := (Finset.mem_Icc.mp hj).2
      have hδ_small : 2 * (j : ℝ) ^ 2 * δ k ≤ η₁ ^ j := by
        have h1 : (min (1 : ℝ) η₁) ^ q ≤ η₁ ^ j := by
          have hm_nn : 0 ≤ min (1 : ℝ) η₁ := le_min zero_le_one hη₁.le
          have hm_le1 : min (1 : ℝ) η₁ ≤ 1 := min_le_left _ _
          exact le_trans (pow_le_pow_of_le_one hm_nn hm_le1 hjq)
            (pow_le_pow_left₀ hm_nn (min_le_right _ _) j)
        have hjq_sq : (j : ℝ) ^ 2 ≤ (q : ℝ) ^ 2 := by
          have : (j : ℝ) ≤ (q : ℝ) := by exact_mod_cast hjq
          nlinarith
        have hq_sq_pos : (0 : ℝ) < 2 * (q : ℝ) ^ 2 := by
          have : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
          positivity
        have h2 : 2 * (q : ℝ) ^ 2 * δ k ≤ (min 1 η₁) ^ q := by
          have := (lt_div_iff₀' hq_sq_pos).mp hδ_lt
          linarith
        have h3 : 2 * (j : ℝ) ^ 2 * δ k ≤ 2 * (q : ℝ) ^ 2 * δ k :=
          mul_le_mul_of_nonneg_right (by linarith) (hδ_pos k).le
        linarith
      have hexp := lemma_posterior_expect_bound (S k) hj2 hjq (PSeq.isProb k)
        (E k) (X k) (Z k) (Y k) (hstep k) hη₁ (hδ_pos k).le hδ_small
      have hB_ge : 4 / (η₁ ^ j * (H k).c_lo ^ j) ≤ B := by
        unfold B
        have h1 : (min (1 : ℝ) η₁) ^ q ≤ η₁ ^ j := by
          have hm_nn : 0 ≤ min (1 : ℝ) η₁ := le_min zero_le_one hη₁.le
          exact le_trans (pow_le_pow_of_le_one hm_nn (min_le_left _ _) hjq)
            (pow_le_pow_left₀ hm_nn (min_le_right _ _) j)
        have h2 : (min (1 : ℝ) c_lo_min) ^ q ≤ (H k).c_lo ^ j := by
          have hm_nn : 0 ≤ min (1 : ℝ) c_lo_min := le_min zero_le_one hc_lo_min.le
          exact le_trans (pow_le_pow_of_le_one hm_nn (min_le_left _ _) hjq)
            (pow_le_pow_left₀ hm_nn (le_trans (min_le_right _ _) (hc_lo k)) j)
        have hden_pos : 0 < (min (1 : ℝ) η₁) ^ q * (min (1 : ℝ) c_lo_min) ^ q := by
          have ha : 0 < min (1 : ℝ) η₁ := lt_min zero_lt_one hη₁
          have hb : 0 < min (1 : ℝ) c_lo_min := lt_min zero_lt_one hc_lo_min
          positivity
        have hden_le : (min (1 : ℝ) η₁) ^ q * (min (1 : ℝ) c_lo_min) ^ q ≤
            η₁ ^ j * (H k).c_lo ^ j :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
        exact div_le_div_of_nonneg_left (by norm_num) hden_pos hden_le
      have hmark := markov_subprob_restrict Ret (PSeq.isProb k).1
        (f := fun a => ((n k : ℝ) * condLaw (PSeq.law k) (Y k) (Z k) (Z k a) (Y k a)) ^ (j - 1) /
          (S k).DScore j (Y k a))
        (fun a _ => div_nonneg
          (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (condProb_nonneg (PSeq.isProb k).1 _ _ _)) _)
          ((S k).DScore_pos j (Y k a)).le)
        hK_pos
      have hbad_le : prob (PSeq.law k) (BadJ j) ≤
          prob (PSeq.law k) (fun a => Ret a ∧
            K ≤ ((n k : ℝ) * condLaw (PSeq.law k) (Y k) (Z k) (Z k a) (Y k a)) ^ (j - 1) /
              (S k).DScore j (Y k a)) :=
        prob_mono (PSeq.isProb k).1 fun a ⟨hR, hlt⟩ => ⟨hR, hlt.le⟩
      calc prob (PSeq.law k) (BadJ j)
          ≤ expect (restrict (PSeq.law k) Ret)
              (fun a => ((n k : ℝ) * condLaw (PSeq.law k) (Y k) (Z k) (Z k a) (Y k a)) ^ (j - 1) /
                (S k).DScore j (Y k a)) / K := le_trans hbad_le hmark
        _ ≤ B / K := div_le_div_of_nonneg_right (le_trans hexp hB_ge) hK_pos.le
        _ = η / (2 * (q : ℝ)) := by
            have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            dsimp only [K]
            field_simp [hB_pos.ne', hη.ne', hq_ne]
    calc ∑ j ∈ Finset.Icc 2 q, prob (PSeq.law k) (BadJ j)
        ≤ ∑ _j ∈ Finset.Icc 2 q, (η / (2 * (q : ℝ))) := Finset.sum_le_sum hper_j
      _ = ((Finset.Icc 2 q).card : ℝ) * (η / (2 * (q : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (q : ℝ) * (η / (2 * (q : ℝ))) := by
          have hcard : ((Finset.Icc 2 q).card : ℝ) ≤ (q : ℝ) := by
            rw [Nat.card_Icc]
            exact_mod_cast (show q + 1 - 2 ≤ q by omega)
          have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = η / 2 := by
          have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hq_ne]
  have htot1 := prob_mono (PSeq.isProb k).1 hcover
  have htot2 := prob_or_le (PSeq.isProb k).1
    (fun a => E k a ∧ condProb (PSeq.law k) (E k) (fun ω => (Z k ω, Y k ω)) (Z k a, Y k a) < η₁)
    (fun a => (δ k ≤ maxCondAtom (PSeq.law k) (E k) (X k) (fun ω => (Z k ω, Y k ω)) (Z k a, Y k a)) ∨
      ∃ j ∈ Finset.Icc 2 q, BadJ j a)
  have htot3 := prob_or_le (PSeq.isProb k).1
    (fun a => δ k ≤ maxCondAtom (PSeq.law k) (E k) (X k) (fun ω => (Z k ω, Y k ω)) (Z k a, Y k a))
    (fun a => ∃ j ∈ Finset.Icc 2 q, BadJ j a)
  linarith

/-! ## Section 3: Whole-Walk Bound, Maximal Predicted Set, Fork Finder, and Single-Side Bound (§3.2) -/

/-- Tuple of physical root labels at all interior positions of `P`. -/
abbrev LabelTuple {I : Type*} [Fintype I] [DecidableEq I] (P : ConnectedPiece I) (n : ℕ) :=
  ∀ z : I, Fin (P.r z) → Fin n

/-- An independent per-position label scheme (`powers.tex`, Section 3.2, `eq:label`):
at each interior position `z`, given `x = X_z` on host side `xor (P.isA z) flip`, labels are
drawn from `K z x`, supported on `G`-neighbours of `x`, and dominated by
`C_lbl * p^{-r_z} * rho z f / B z x` with `B z x ≥ 1`. -/
structure LabelScheme {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (H : PrunedHost n) (P : ConnectedPiece I) (flip : Bool) where
  K : ∀ z : I, Fin n → (Fin (P.r z) → Fin n) → ℝ
  K_nonneg : ∀ z x f, 0 ≤ K z x f
  K_isProb : ∀ z x, 0 < H.degH x → H.hostG.side x = xor (P.isA z) flip → IsProb (K z x)
  K_nbrs : ∀ z x f, 0 < K z x f → ∀ i : Fin (P.r z), H.hostG.graph.Adj x (f i)
  rho : ∀ z : I, (Fin (P.r z) → Fin n) → ℝ
  rho_isProb : ∀ z, IsProb (rho z)
  B : I → Fin n → ℝ
  one_le_B : ∀ z x, 1 ≤ B z x
  C_lbl : ℝ
  C_lbl_pos : 0 < C_lbl
  K_bound : ∀ z x f, H.hostG.side x = xor (P.isA z) flip →
    K z x f ≤ C_lbl * (H.p ^ (P.r z))⁻¹ * rho z f / B z x

lemma LabelScheme.B_pos {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    {H : PrunedHost n} {P : ConnectedPiece I} {flip : Bool}
    (L : LabelScheme H P flip) (z : I) (x : Fin n) : 0 < L.B z x :=
  lt_of_lt_of_le zero_lt_one (L.one_le_B z x)

/-- Joint law of stationary tree walk and independent labels `(X_I, f_I)`. -/
noncomputable def walkLabelLaw {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (H : PrunedHost n) (P : ConnectedPiece I) (origin : I) (flip : Bool)
    (L : LabelScheme H P flip) : (I → Fin n) × LabelTuple P n → ℝ :=
  kernelBind (H.walkLaw P origin flip) (indepLabelLaw L.K)

lemma walkLabelLaw_reroot {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (H : PrunedHost n) (P : ConnectedPiece I) (o₁ o₂ : I) (flip : Bool)
    (L : LabelScheme H P flip) (ω : (I → Fin n) × LabelTuple P n) :
    walkLabelLaw H P o₁ flip L ω = walkLabelLaw H P o₂ flip L ω := by
  unfold walkLabelLaw kernelBind
  rw [H.walkLaw_reroot P o₁ o₂ flip ω.1]

lemma walkLabelLaw_nonneg {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (H : PrunedHost n) (P : ConnectedPiece I) (origin : I) (flip : Bool)
    (L : LabelScheme H P flip) (ω : (I → Fin n) × LabelTuple P n) :
    0 ≤ walkLabelLaw H P origin flip L ω :=
  mul_nonneg (H.walkLaw_nonneg P origin flip ω.1) (indepLabelLaw_nonneg L.K_nonneg ω.1 ω.2)

lemma walkLabelLaw_isProb {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (H : PrunedHost n) (P : ConnectedPiece I) (origin : I) (flip : Bool)
    (L : LabelScheme H P flip) :
    IsProb (walkLabelLaw H P origin flip L) := by
  refine ⟨walkLabelLaw_nonneg H P origin flip L, ?_⟩
  unfold walkLabelLaw kernelBind
  rw [Fintype.sum_prod_type]
  have hrow : ∀ x : I → Fin n,
      ∑ f : LabelTuple P n, H.walkLaw P origin flip x * indepLabelLaw L.K x f =
        H.walkLaw P origin flip x := by
    intro x
    rw [← Finset.mul_sum]
    rcases lt_or_eq_of_le (H.walkLaw_nonneg P origin flip x) with hpos | h0
    · have hprop := (H.walkLaw_pos_properties P origin flip hpos).1
      have hprob := indepLabelLaw_isProb (K := L.K) (x := x) fun z =>
        L.K_isProb z (x z) (hprop z).1 (hprop z).2
      rw [hprob.2, mul_one]
    · rw [← h0, zero_mul]
  simp_rw [hrow]
  exact (H.walkLaw_isProb P origin flip).2

lemma walkLabelLaw_pos_properties {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (H : PrunedHost n) (P : ConnectedPiece I) (origin : I) (flip : Bool)
    (L : LabelScheme H P flip) {ω : (I → Fin n) × LabelTuple P n}
    (hpos : 0 < walkLabelLaw H P origin flip L ω) :
    (∀ z : I, 0 < H.degH (ω.1 z) ∧ H.hostG.side (ω.1 z) = xor (P.isA z) flip) ∧
    (∀ u v : I, P.tree.Adj u v → H.subH.Adj (ω.1 u) (ω.1 v)) ∧
    (∀ z : I, 0 < L.K z (ω.1 z) (ω.2 z)) := by
  unfold walkLabelLaw kernelBind at hpos
  have hwalk_pos : 0 < H.walkLaw P origin flip ω.1 := by
    by_contra h0
    have heq : H.walkLaw P origin flip ω.1 = 0 :=
      le_antisymm (not_lt.mp h0) (H.walkLaw_nonneg P origin flip ω.1)
    rw [heq, zero_mul] at hpos
    exact lt_irrefl 0 hpos
  have hindep_pos : 0 < indepLabelLaw L.K ω.1 ω.2 := by
    by_contra h0
    have heq : indepLabelLaw L.K ω.1 ω.2 = 0 :=
      le_antisymm (not_lt.mp h0) (indepLabelLaw_nonneg L.K_nonneg ω.1 ω.2)
    rw [heq, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  have hwp := H.walkLaw_pos_properties P origin flip hwalk_pos
  refine ⟨hwp.1, hwp.2, fun z => ?_⟩
  by_contra h0
  have heq : L.K z (ω.1 z) (ω.2 z) = 0 :=
    le_antisymm (not_lt.mp h0) (L.K_nonneg z (ω.1 z) (ω.2 z))
  have hp0 : indepLabelLaw L.K ω.1 ω.2 = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ z) heq
  linarith

/-- The `ProbSeq` of stationary walk + independent label experiments along a host sequence. -/
noncomputable def walkLabelProbSeq {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ → ℕ}
    (H : ∀ k, PrunedHost (n k)) (P : ConnectedPiece I) (origin : I) (flip : Bool)
    (L : ∀ k, LabelScheme (H k) P flip) : ProbSeq where
  Ω := fun k => (I → Fin (n k)) × LabelTuple P (n k)
  law := fun k => walkLabelLaw (H k) P origin flip (L k)
  isProb := fun k => walkLabelLaw_isProb (H k) P origin flip (L k)

/-- Scale identity relating `(n^|S|)^{-1} p^{-(|S|-1 + ∑ r_z)}` to `M^{-|S|} p^{1 - w(S)}`. -/
lemma inv_n_pow_mul_inv_p_pow_eq_M_rpow {n : ℕ} (H : PrunedHost n) {I : Type*}
    [Fintype I] [DecidableEq I] (P : ConnectedPiece I) (lam : ℝ) (S : Finset I)
    (hS : S.Nonempty) :
    ((n : ℝ) ^ S.card)⁻¹ * (H.p ^ (S.card - 1 + ∑ z ∈ S, P.r z))⁻¹ =
      (H.M lam) ^ (-(S.card : ℝ)) * H.p ^ (1 - P.wSet lam S) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr H.n_pos
  have hp_pos : 0 < H.p := H.p_pos
  have hcard_pos : 1 ≤ S.card := Finset.card_pos.mpr hS
  have hM_expand : (H.M lam) ^ (-(S.card : ℝ)) =
      (n : ℝ) ^ (-(S.card : ℝ)) * H.p ^ (-(lam * (S.card : ℝ))) := by
    unfold PrunedHost.M
    rw [Real.mul_rpow hn_pos.le (Real.rpow_pos_of_pos hp_pos lam).le,
      ← Real.rpow_mul hp_pos.le]
    ring_nf
  have hn_inv : ((n : ℝ) ^ S.card)⁻¹ = (n : ℝ) ^ (-(S.card : ℝ)) := by
    rw [Real.rpow_neg hn_pos.le, Real.rpow_natCast]
  have hp_inv : (H.p ^ (S.card - 1 + ∑ z ∈ S, P.r z))⁻¹ =
      H.p ^ (-(((S.card - 1 + ∑ z ∈ S, P.r z : ℕ) : ℝ))) := by
    rw [Real.rpow_neg hp_pos.le, Real.rpow_natCast]
  rw [hM_expand, hn_inv, hp_inv, mul_assoc, ← Real.rpow_add hp_pos]
  congr 2
  have hw : P.wSet lam S = (1 - lam) * (S.card : ℝ) + ((∑ z ∈ S, P.r z : ℕ) : ℝ) :=
    treeWeight_eq lam P.r S
  rw [hw, Nat.cast_add, Nat.cast_sub hcard_pos, Nat.cast_one]
  ring

lemma nuClass_le_const_div_n {n : ℕ} (H : PrunedHost n) (b : Bool) (v : Fin n) :
    H.nuClass b v ≤ (H.c_hi / H.c_edge) * (n : ℝ)⁻¹ := by
  unfold PrunedHost.nuClass PrunedHost.nu
  split_ifs with hs
  · by_cases hd : 0 < H.degH v
    · have hhi : (H.degH v : ℝ) ≤ H.c_hi * H.d := (H.degH_bounds v hd).2
      have he : H.c_edge * (n : ℝ) * H.d ≤ (H.edgeCountH : ℝ) := H.edgeCountH_ge
      have hden_pos : 0 < H.c_edge * (n : ℝ) * H.d := by
        have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr H.n_pos
        exact mul_pos (mul_pos H.c_edge_pos hn) H.d_pos
      calc (H.degH v : ℝ) / (H.edgeCountH : ℝ)
          ≤ (H.c_hi * H.d) / (H.edgeCountH : ℝ) :=
            div_le_div_of_nonneg_right hhi (Nat.cast_nonneg _)
        _ ≤ (H.c_hi * H.d) / (H.c_edge * (n : ℝ) * H.d) :=
            div_le_div_of_nonneg_left (mul_nonneg H.c_hi_pos.le H.d_pos.le) hden_pos he
        _ = (H.c_hi / H.c_edge) * (n : ℝ)⁻¹ := by
            have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr H.n_pos.ne'
            have hd' : H.d ≠ 0 := H.d_pos.ne'
            have hce : H.c_edge ≠ 0 := H.c_edge_pos.ne'
            field_simp [hn, hd', hce]
    · have h0 : H.degH v = 0 := by omega
      rw [h0, Nat.cast_zero, zero_div]
      have := H.c_hi_pos; have := H.c_edge_pos; positivity
  · have := H.c_hi_pos; have := H.c_edge_pos; positivity

lemma transP_le_const_inv_n_mul_inv_p {n : ℕ} (H : PrunedHost n) (x b : Fin n) :
    H.transP x b ≤ H.c_lo⁻¹ * ((n : ℝ)⁻¹ * H.p⁻¹) := by
  refine le_trans (transP_le_inv_c_lo_mul_d H x b) ?_
  unfold PrunedHost.p
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr H.n_pos.ne'
  have hd : H.d ≠ 0 := H.d_pos.ne'
  have hcl : H.c_lo ≠ 0 := H.c_lo_pos.ne'
  exact le_of_eq (by field_simp [hn, hd, hcl])

/-- Whole-walk bound (`powers.tex`, Section 3.2, `eq:whole`):
`Pr(X_I = x, f_I = f) ≤ C * M^{-|I|} * p^{1 - w(I)} * ∏_z ρ_z(f_z)`. -/
theorem whole_walk_bound {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (H : PrunedHost n) (P : ConnectedPiece I) (origin : I) (flip : Bool)
    (L : LabelScheme H P flip) (lam : ℝ)
    (x : I → Fin n) (f : LabelTuple P n) :
    walkLabelLaw H P origin flip L (x, f) ≤
      ((H.c_hi / H.c_edge) * (H.c_lo⁻¹) ^ (Fintype.card I - 1) * L.C_lbl ^ (Fintype.card I)) *
        (H.M lam) ^ (-(Fintype.card I : ℝ)) * H.p ^ (1 - P.wSet lam Finset.univ) *
        ∏ z : I, L.rho z (f z) := by
  classical
  have hC_nn : 0 ≤ (H.c_hi / H.c_edge) * (H.c_lo⁻¹) ^ (Fintype.card I - 1) *
      L.C_lbl ^ (Fintype.card I) := by
    have := H.c_hi_pos; have := H.c_edge_pos; have := H.c_lo_pos; have := L.C_lbl_pos; positivity
  have hrho_nn : 0 ≤ ∏ z : I, L.rho z (f z) := Finset.prod_nonneg fun z _ => (L.rho_isProb z).1 (f z)
  rcases lt_or_eq_of_le (walkLabelLaw_nonneg H P origin flip L (x, f)) with hpos | h0
  · have hprop := walkLabelLaw_pos_properties H P origin flip L hpos
    unfold walkLabelLaw kernelBind PrunedHost.walkLaw indepLabelLaw
    have hnu := nuClass_le_const_div_n H (xor (P.isA origin) flip) (x origin)
    have hsteps :
        ∏ z ∈ Finset.univ.erase origin, H.transP (x (P.parent origin z)) (x z) ≤
          (H.c_lo⁻¹ * ((n : ℝ)⁻¹ * H.p⁻¹)) ^ (Fintype.card I - 1) := by
      have hcard : (Finset.univ.erase origin).card = Fintype.card I - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ origin), Finset.card_univ]
      rw [← hcard, ← Finset.prod_const]
      exact prod_le_prod_nonneg (Finset.univ.erase origin) (fun z _ => H.transP_nonneg _ _)
        (fun z _ => transP_le_const_inv_n_mul_inv_p H _ _)
    have hlbl :
        ∏ z : I, L.K z (x z) (f z) ≤
          L.C_lbl ^ (Fintype.card I) * (H.p ^ (∑ z : I, P.r z))⁻¹ * ∏ z : I, L.rho z (f z) := by
      have hpt : ∀ z : I, L.K z (x z) (f z) ≤ L.C_lbl * (H.p ^ (P.r z))⁻¹ * L.rho z (f z) := by
        intro z
        have hb := L.K_bound z (x z) (f z) (hprop.1 z).2
        have hB1 : 1 ≤ L.B z (x z) := L.one_le_B z (x z)
        have hnum_nn : 0 ≤ L.C_lbl * (H.p ^ (P.r z))⁻¹ * L.rho z (f z) := by
          have := L.C_lbl_pos; have := H.p_pos; have := (L.rho_isProb z).1 (f z); positivity
        exact le_trans hb (div_le_self hnum_nn hB1)
      calc ∏ z : I, L.K z (x z) (f z)
          ≤ ∏ z : I, (L.C_lbl * (H.p ^ (P.r z))⁻¹ * L.rho z (f z)) :=
            prod_le_prod_nonneg Finset.univ (fun z _ => L.K_nonneg z (x z) (f z)) (fun z _ => hpt z)
        _ = (∏ _z : I, L.C_lbl) * (∏ z : I, (H.p ^ (P.r z))⁻¹) * (∏ z : I, L.rho z (f z)) := by
            simp only [Finset.prod_mul_distrib]
        _ = L.C_lbl ^ (Fintype.card I) * (H.p ^ (∑ z : I, P.r z))⁻¹ * ∏ z : I, L.rho z (f z) := by
            rw [Finset.prod_const, Finset.card_univ, Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
    have hmul1 :
        (H.nuClass (xor (P.isA origin) flip) (x origin) *
          ∏ z ∈ Finset.univ.erase origin, H.transP (x (P.parent origin z)) (x z)) *
          ∏ z : I, L.K z (x z) (f z) ≤
        ((H.c_hi / H.c_edge) * (n : ℝ)⁻¹ *
          (H.c_lo⁻¹ * ((n : ℝ)⁻¹ * H.p⁻¹)) ^ (Fintype.card I - 1)) *
          (L.C_lbl ^ (Fintype.card I) * (H.p ^ (∑ z : I, P.r z))⁻¹ * ∏ z : I, L.rho z (f z)) := by
      have hwalk_le := mul_le_mul hnu hsteps
        (Finset.prod_nonneg fun _ _ => H.transP_nonneg _ _)
        (by have := H.c_hi_pos; have := H.c_edge_pos; positivity)
      exact mul_le_mul hwalk_le hlbl
        (Finset.prod_nonneg fun z _ => L.K_nonneg z (x z) (f z))
        (by have := H.c_hi_pos; have := H.c_edge_pos; have := H.c_lo_pos; have := H.p_pos; positivity)
    refine le_trans hmul1 (le_of_eq ?_)
    have hcard_pos : 1 ≤ Fintype.card I := Fintype.card_pos_iff.mpr ⟨origin⟩
    have hn_pow : (n : ℝ)⁻¹ * ((n : ℝ)⁻¹) ^ (Fintype.card I - 1) = ((n : ℝ) ^ Fintype.card I)⁻¹ := by
      rw [inv_pow, ← mul_inv, ← pow_succ', Nat.sub_add_cancel hcard_pos]
    have hp_pow : (H.p⁻¹) ^ (Fintype.card I - 1) * (H.p ^ (∑ z : I, P.r z))⁻¹ =
        (H.p ^ (Fintype.card I - 1 + ∑ z : I, P.r z))⁻¹ := by
      rw [inv_pow, ← mul_inv, ← pow_add]
    have hscale := inv_n_pow_mul_inv_p_pow_eq_M_rpow H P lam Finset.univ ⟨origin, Finset.mem_univ origin⟩
    rw [Finset.card_univ] at hscale
    calc ((H.c_hi / H.c_edge) * (n : ℝ)⁻¹ *
            (H.c_lo⁻¹ * ((n : ℝ)⁻¹ * H.p⁻¹)) ^ (Fintype.card I - 1)) *
          (L.C_lbl ^ (Fintype.card I) * (H.p ^ (∑ z : I, P.r z))⁻¹ * ∏ z : I, L.rho z (f z))
        = ((H.c_hi / H.c_edge) * (H.c_lo⁻¹) ^ (Fintype.card I - 1) * L.C_lbl ^ (Fintype.card I)) *
          (((n : ℝ)⁻¹ * ((n : ℝ)⁻¹) ^ (Fintype.card I - 1)) *
            ((H.p⁻¹) ^ (Fintype.card I - 1) * (H.p ^ (∑ z : I, P.r z))⁻¹)) *
          ∏ z : I, L.rho z (f z) := by
            rw [mul_pow, mul_pow]
            ring
      _ = ((H.c_hi / H.c_edge) * (H.c_lo⁻¹) ^ (Fintype.card I - 1) * L.C_lbl ^ (Fintype.card I)) *
          (((n : ℝ) ^ Fintype.card I)⁻¹ * (H.p ^ (Fintype.card I - 1 + ∑ z : I, P.r z))⁻¹) *
          ∏ z : I, L.rho z (f z) := by rw [hn_pow, hp_pow]
      _ = ((H.c_hi / H.c_edge) * (H.c_lo⁻¹) ^ (Fintype.card I - 1) * L.C_lbl ^ (Fintype.card I)) *
          (H.M lam) ^ (-(Fintype.card I : ℝ)) * H.p ^ (1 - P.wSet lam Finset.univ) *
          ∏ z : I, L.rho z (f z) := by rw [hscale]; ring
  · rw [← h0]
    have := H.M_pos lam; have := H.p_pos; positivity

/-- Every full-walk predictor from labels has success probability `O(M^{-|I|})` under `eq:bal`. -/
theorem whole_walk_predictor_le {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (H : PrunedHost n) (P : ConnectedPiece I) (origin : I) (flip : Bool)
    (L : LabelScheme H P flip) {lam : ℝ}
    (hbal : P.SatisfiesBal lam) (hp1 : H.p ≤ 1)
    (g : LabelTuple P n → (I → Fin n)) :
    prob (walkLabelLaw H P origin flip L) (fun ω => ω.1 = g ω.2) ≤
      ((H.c_hi / H.c_edge) * (H.c_lo⁻¹) ^ (Fintype.card I - 1) * L.C_lbl ^ (Fintype.card I)) *
        (H.M lam) ^ (-(Fintype.card I : ℝ)) := by
  classical
  have huniv_conn : P.IsConnectedSub Finset.univ := by
    refine ⟨⟨origin, Finset.mem_univ origin⟩, ?_⟩
    have : Nonempty (Finset.univ : Finset I) := ⟨⟨origin, Finset.mem_univ origin⟩⟩
    have hwalk : ∀ {a b : I} (w : P.tree.Walk a b),
        (P.tree.induce ((Finset.univ : Finset I) : Set I)).Reachable
          ⟨a, Finset.mem_coe.mpr (Finset.mem_univ a)⟩
          ⟨b, Finset.mem_coe.mpr (Finset.mem_univ b)⟩ := by
      intro a b w
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b c hab _ ih =>
        exact SimpleGraph.Reachable.trans
          (SimpleGraph.Adj.reachable (show (P.tree.induce ((Finset.univ : Finset I) : Set I)).Adj
            ⟨a, Finset.mem_coe.mpr (Finset.mem_univ a)⟩
            ⟨b, Finset.mem_coe.mpr (Finset.mem_univ b)⟩ from hab))
          ih
    refine ⟨fun u v => ?_⟩
    obtain ⟨w⟩ := P.isTree.connected u.1 v.1
    exact hwalk w
  have hw_le : P.wSet lam Finset.univ ≤ 1 := hbal Finset.univ huniv_conn
  have hp_rpow_le : H.p ^ (1 - P.wSet lam Finset.univ) ≤ 1 :=
    Real.rpow_le_one H.p_pos.le hp1 (by linarith)
  have hC_nn : 0 ≤ (H.c_hi / H.c_edge) * (H.c_lo⁻¹) ^ (Fintype.card I - 1) *
      L.C_lbl ^ (Fintype.card I) := by
    have := H.c_hi_pos; have := H.c_edge_pos; have := H.c_lo_pos; have := L.C_lbl_pos; positivity
  rw [prob_eq_sum_filter, Finset.sum_filter, Fintype.sum_prod_type_right]
  have hinner : ∀ f : LabelTuple P n,
      (∑ x : I → Fin n, if x = g f then walkLabelLaw H P origin flip L (x, f) else 0) =
        walkLabelLaw H P origin flip L (g f, f) := fun f => by simp
  simp_rw [hinner]
  calc ∑ f : LabelTuple P n, walkLabelLaw H P origin flip L (g f, f)
      ≤ ∑ f : LabelTuple P n,
          ((H.c_hi / H.c_edge) * (H.c_lo⁻¹) ^ (Fintype.card I - 1) * L.C_lbl ^ (Fintype.card I)) *
            (H.M lam) ^ (-(Fintype.card I : ℝ)) * H.p ^ (1 - P.wSet lam Finset.univ) *
            ∏ z : I, L.rho z (f z) :=
        Finset.sum_le_sum fun f _ => whole_walk_bound H P origin flip L lam (g f) f
    _ = ((H.c_hi / H.c_edge) * (H.c_lo⁻¹) ^ (Fintype.card I - 1) * L.C_lbl ^ (Fintype.card I)) *
          (H.M lam) ^ (-(Fintype.card I : ℝ)) * H.p ^ (1 - P.wSet lam Finset.univ) *
          ∑ f : LabelTuple P n, ∏ z : I, L.rho z (f z) := by rw [← Finset.mul_sum]
    _ = ((H.c_hi / H.c_edge) * (H.c_lo⁻¹) ^ (Fintype.card I - 1) * L.C_lbl ^ (Fintype.card I)) *
          (H.M lam) ^ (-(Fintype.card I : ℝ)) * H.p ^ (1 - P.wSet lam Finset.univ) := by
        rw [← Fintype.prod_sum, Finset.prod_eq_one (fun z _ => (L.rho_isProb z).2), mul_one]
    _ ≤ ((H.c_hi / H.c_edge) * (H.c_lo⁻¹) ^ (Fintype.card I - 1) * L.C_lbl ^ (Fintype.card I)) *
          (H.M lam) ^ (-(Fintype.card I : ℝ)) * 1 := by
        have := H.M_pos lam
        exact mul_le_mul_of_nonneg_left hp_rpow_le (by positivity)
    _ = ((H.c_hi / H.c_edge) * (H.c_lo⁻¹) ^ (Fintype.card I - 1) * L.C_lbl ^ (Fintype.card I)) *
          (H.M lam) ^ (-(Fintype.card I : ℝ)) := mul_one _

/-- No predictor of the entire walk `X_I` from its labels `f_I` has positive success
(`powers.tex`, Section 3.2). -/
theorem no_full_walk_predictor {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ → ℕ}
    (H : ∀ k, PrunedHost (n k)) (P : ConnectedPiece I) (origin : I) (flip : Bool)
    (L : ∀ k, LabelScheme (H k) P flip) {lam : ℝ}
    (hbal : P.SatisfiesBal lam)
    {c_lo_min c_hi_max c_edge_min C_lbl_max : ℝ}
    (hc_lo_min : 0 < c_lo_min) (hc_edge_min : 0 < c_edge_min)
    (hc_lo : ∀ k, c_lo_min ≤ (H k).c_lo)
    (hc_hi : ∀ k, (H k).c_hi ≤ c_hi_max)
    (hc_edge : ∀ k, c_edge_min ≤ (H k).c_edge)
    (hC_lbl : ∀ k, (L k).C_lbl ≤ C_lbl_max)
    (hp1 : ∀ k, (H k).p ≤ 1)
    (hM_top : Tendsto (fun k => (H k).M lam) atTop atTop)
    (g : ∀ k, LabelTuple P (n k) → (I → Fin (n k))) :
    ¬PositiveEvent (walkLabelProbSeq H P origin flip L) (fun k ω => ω.1 = g k ω.2) := by
  rintro ⟨ε, hε, hge⟩
  have hhi_pos : 0 < c_hi_max := lt_of_lt_of_le (H 0).c_hi_pos (hc_hi 0)
  have hCl_pos : 0 < C_lbl_max := lt_of_lt_of_le (L 0).C_lbl_pos (hC_lbl 0)
  let C : ℝ := (c_hi_max / c_edge_min) * (c_lo_min⁻¹) ^ (Fintype.card I - 1) *
    C_lbl_max ^ (Fintype.card I)
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  have hcard_ge1 : (1 : ℝ) ≤ (Fintype.card I : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨origin⟩)
  rw [Filter.tendsto_atTop_atTop] at hM_top
  obtain ⟨k₀, hk₀⟩ := hM_top (max 1 (2 * C / ε))
  have hM_ge : max 1 (2 * C / ε) ≤ (H k₀).M lam := hk₀ k₀ le_rfl
  have hM_ge1 : 1 ≤ (H k₀).M lam := le_trans (le_max_left _ _) hM_ge
  have hM_geC : 2 * C / ε ≤ (H k₀).M lam := le_trans (le_max_right _ _) hM_ge
  have hM_pos : 0 < (H k₀).M lam := lt_of_lt_of_le zero_lt_one hM_ge1
  have hpow_le : ((H k₀).M lam) ^ (-(Fintype.card I : ℝ)) ≤ ((H k₀).M lam)⁻¹ := by
    rw [Real.rpow_neg hM_pos.le]
    refine inv_anti₀ hM_pos ?_
    calc (H k₀).M lam = ((H k₀).M lam) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ ((H k₀).M lam) ^ (Fintype.card I : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hM_ge1 hcard_ge1
  have hCk_le :
      ((H k₀).c_hi / (H k₀).c_edge) * ((H k₀).c_lo⁻¹) ^ (Fintype.card I - 1) *
        (L k₀).C_lbl ^ (Fintype.card I) ≤ C := by
    dsimp only [C]
    have h1 : (H k₀).c_hi / (H k₀).c_edge ≤ c_hi_max / c_edge_min := by
      calc (H k₀).c_hi / (H k₀).c_edge
          ≤ c_hi_max / (H k₀).c_edge := div_le_div_of_nonneg_right (hc_hi k₀) (H k₀).c_edge_pos.le
        _ ≤ c_hi_max / c_edge_min := div_le_div_of_nonneg_left hhi_pos.le hc_edge_min (hc_edge k₀)
    have h2 : ((H k₀).c_lo⁻¹) ^ (Fintype.card I - 1) ≤ (c_lo_min⁻¹) ^ (Fintype.card I - 1) :=
      pow_le_pow_left₀ (inv_nonneg.mpr (H k₀).c_lo_pos.le) (inv_anti₀ hc_lo_min (hc_lo k₀)) _
    have h3 : (L k₀).C_lbl ^ (Fintype.card I) ≤ C_lbl_max ^ (Fintype.card I) :=
      pow_le_pow_left₀ (L k₀).C_lbl_pos.le (hC_lbl k₀) _
    have h12 := mul_le_mul h1 h2 (by have := (H k₀).c_lo_pos; positivity) (by positivity)
    exact mul_le_mul h12 h3 (by have := (L k₀).C_lbl_pos; positivity) (by positivity)
  have hbound := whole_walk_predictor_le (H k₀) P origin flip (L k₀) hbal (hp1 k₀) (g k₀)
  have hle_half : C * ((H k₀).M lam)⁻¹ ≤ ε / 2 := by
    have h1 : 2 * C ≤ ε * (H k₀).M lam := (div_le_iff₀' hε).mp hM_geC
    rw [← div_eq_mul_inv, div_le_iff₀ hM_pos]
    linarith
  have hstep1 := le_trans (hge k₀) hbound
  have hstep2 :
      ((H k₀).c_hi / (H k₀).c_edge) * ((H k₀).c_lo⁻¹) ^ (Fintype.card I - 1) *
        (L k₀).C_lbl ^ (Fintype.card I) * ((H k₀).M lam) ^ (-(Fintype.card I : ℝ)) ≤
      C * ((H k₀).M lam)⁻¹ :=
    mul_le_mul hCk_le hpow_le (Real.rpow_nonneg hM_pos.le _) hC_pos.le
  linarith

/-- Extract a maximal jointly predicted subset `P_set ⊆ D` along a strictly increasing
subsequence so that every remaining position `z ∈ D \ P_set` is diffuse given `W` on `E`
(`powers.tex`, Section 3.2). -/
theorem exists_maximal_predicted_set {I : Type*} [Fintype I] [DecidableEq I]
    (PSeq : ProbSeq) {β γ : ℕ → Type*} [∀ k, Fintype (β k)] [∀ k, Fintype (γ k)]
    [∀ k, Nonempty (γ k)]
    (D : Finset I) (E₀ : ∀ k, PSeq.Ω k → Prop) (hE₀ : PositiveEvent PSeq E₀)
    (X : ∀ k, PSeq.Ω k → I → γ k) (W : ∀ k, PSeq.Ω k → β k) :
    ∃ (P_set : Finset I) (φ : ℕ → ℕ) (g : ∀ k, β (φ k) → I → γ (φ k)),
      P_set ⊆ D ∧ StrictMono φ ∧
      PositiveEvent (PSeq.subseq φ)
        (fun k ω => E₀ (φ k) ω ∧ ∀ z ∈ P_set, X (φ k) ω z = g k (W (φ k) ω) z) ∧
      ∀ z ∈ D \ P_set,
        IsDiffuse (PSeq.subseq φ)
          (fun k ω => E₀ (φ k) ω ∧ ∀ w ∈ P_set, X (φ k) ω w = g k (W (φ k) ω) w)
          (fun k ω => X (φ k) ω z) (fun k ω => W (φ k) ω) := by
  classical
  let PropPred : Finset I → (ℕ → ℕ) → Prop := fun S φ =>
    S ⊆ D ∧ ∃ g : ∀ k, β (φ k) → I → γ (φ k),
      PositiveEvent (PSeq.subseq φ)
        (fun k ω => E₀ (φ k) ω ∧ ∀ z ∈ S, X (φ k) ω z = g k (W (φ k) ω) z)
  have hbase : PropPred ∅ id := by
    refine ⟨Finset.empty_subset D, fun k _ _ => Classical.arbitrary (γ k), ?_⟩
    rcases hE₀ with ⟨ε, hε, hge⟩
    refine ⟨ε, hε, fun k => ?_⟩
    refine le_trans (hge k) (le_of_eq (prob_congr (fun _ => rfl) fun ω => by simp))
  obtain ⟨P_set, φ, hφ, ⟨hsubD, g, hpos⟩, hmax⟩ := exists_maximal_along_subseq PropPred hbase
  refine ⟨P_set, φ, g, hsubD, hφ, hpos, fun z hz => ?_⟩
  have hzD : z ∈ D := (Finset.mem_sdiff.mp hz).1
  have hznot : z ∉ P_set := (Finset.mem_sdiff.mp hz).2
  by_contra hnotdiff
  obtain ⟨ψ, ε, hpred, hψ, hε, hge⟩ :=
    (not_isDiffuse_iff_exists_predictor_subseq (S := PSeq.subseq φ)).mp hnotdiff
  let T : Finset I := insert z P_set
  have hST : P_set ⊂ T := Finset.ssubset_insert hznot
  apply hmax T hST ψ hψ
  refine ⟨Finset.insert_subset hzD hsubD, ?_⟩
  let g' : ∀ k, β ((φ ∘ ψ) k) → I → γ ((φ ∘ ψ) k) := fun k w u =>
    if u = z then hpred k w else g (ψ k) w u
  refine ⟨g', ε, hε, fun k => ?_⟩
  refine le_trans (hge k) (prob_mono (PSeq.isProb ((φ ∘ ψ) k)).1 fun ω hω => ?_)
  refine ⟨hω.1.1, fun u hu => ?_⟩
  rcases Finset.mem_insert.mp hu with rfl | huP
  · simp [g', hω.2]
  · have huz : u ≠ z := fun h => hznot (h ▸ huP)
    simp [g', huz, hω.1.2 u huP]

/-! ### Tree Connected Components and Deepest Diffuse Fork -/

/-- A connected component `V` of the diffuse subset `U_diff ⊆ I` in `P.tree`. -/
def IsDiffComponent {I : Type*} [Fintype I] [DecidableEq I]
    (P : ConnectedPiece I) (U_diff V : Finset I) : Prop :=
  P.IsConnectedSub V ∧ V ⊆ U_diff ∧ ∀ a ∈ V, ∀ b ∈ U_diff, P.tree.Adj a b → b ∈ V

/-- Exterior neighbours of `V ⊆ I` in `P.tree`. -/
noncomputable def extNbrs {I : Type*} [Fintype I] [DecidableEq I]
    (P : ConnectedPiece I) (V : Finset I) : Finset I := by
  classical exact Finset.univ.filter (fun w => w ∉ V ∧ ∃ u ∈ V, P.tree.Adj u w)

/-- Record of inner labels on `V` together with walk images on `extNbrs P V`. -/
def compRecord {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (P : ConnectedPiece I) (V : Finset I)
    (ω : (I → Fin n) × LabelTuple P n) :
    (∀ z : V, Fin (P.r z.1) → Fin n) × (extNbrs P V → Fin n) :=
  (fun z => ω.2 z.1, fun w => ω.1 w.1)

/-- Connected component of `u ∈ U_diff` inside `P.tree.induce U_diff`. -/
noncomputable def diffComponent {I : Type*} [Fintype I] [DecidableEq I]
    (P : ConnectedPiece I) (U_diff : Finset I) (u : I) : Finset I := by
  classical
  exact Finset.univ.filter (fun v =>
    ∃ (hu : u ∈ U_diff) (hv : v ∈ U_diff),
      (P.tree.induce (U_diff : Set I)).Reachable ⟨u, hu⟩ ⟨v, hv⟩)

lemma mem_diffComponent_self {I : Type*} [Fintype I] [DecidableEq I]
    (P : ConnectedPiece I) {U_diff : Finset I} {u : I} (hu : u ∈ U_diff) :
    u ∈ diffComponent P U_diff u := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu, hu, SimpleGraph.Reachable.refl _⟩

lemma diffComponent_isDiffComponent {I : Type*} [Fintype I] [DecidableEq I]
    (P : ConnectedPiece I) {U_diff : Finset I} {u : I} (hu : u ∈ U_diff) :
    IsDiffComponent P U_diff (diffComponent P U_diff u) := by
  classical
  let V := diffComponent P U_diff u
  have hsub : V ⊆ U_diff := by
    intro v hv
    rcases (Finset.mem_filter.mp hv).2 with ⟨_, hvU, _⟩
    exact hvU
  have hclosed : ∀ a ∈ V, ∀ b ∈ U_diff, P.tree.Adj a b → b ∈ V := by
    intro a ha b hb hadj
    rcases (Finset.mem_filter.mp ha).2 with ⟨huU, haU, hreach⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ b, huU, hb, ?_⟩
    exact hreach.trans (SimpleGraph.Adj.reachable (show (P.tree.induce (U_diff : Set I)).Adj
      ⟨a, haU⟩ ⟨b, hb⟩ from hadj))
  have hconn : P.IsConnectedSub V := by
    refine ⟨⟨u, mem_diffComponent_self P hu⟩, ?_⟩
    have : Nonempty (V : Set I) := ⟨⟨u, mem_diffComponent_self P hu⟩⟩
    have hreach_u : ∀ v : V, (P.tree.induce (V : Set I)).Reachable
        ⟨u, mem_diffComponent_self P hu⟩ v := by
      intro ⟨v, hv⟩
      rcases (Finset.mem_filter.mp hv).2 with ⟨huU, hvU, hreach⟩
      obtain ⟨w⟩ := hreach
      have hwalk : ∀ {a b : (U_diff : Set I)} (p : (P.tree.induce (U_diff : Set I)).Walk a b)
          (haV : a.1 ∈ V),
          ∃ hbV : b.1 ∈ V, (P.tree.induce (V : Set I)).Reachable ⟨a.1, haV⟩ ⟨b.1, hbV⟩ := by
        intro a b p
        induction p with
        | nil => intro haV; exact ⟨haV, SimpleGraph.Reachable.refl _⟩
        | @cons x y z hxy _ ih =>
          intro hxV
          have hyV : y.1 ∈ V := hclosed x.1 hxV y.1 y.2 hxy
          obtain ⟨hzV, hrz⟩ := ih hyV
          refine ⟨hzV, SimpleGraph.Reachable.trans
            (SimpleGraph.Adj.reachable (show (P.tree.induce (V : Set I)).Adj
              ⟨x.1, hxV⟩ ⟨y.1, hyV⟩ from hxy)) hrz⟩
      obtain ⟨hvV, hr⟩ := hwalk w (mem_diffComponent_self P hu)
      exact hr
    refine ⟨fun a b => (hreach_u a).symm.trans (hreach_u b)⟩
  exact ⟨hconn, hsub, hclosed⟩

/-- Any vertex `a ∈ downSubtree origin y` adjacent to `b ∉ downSubtree origin y` must equal `y`. -/
lemma eq_root_of_adj_mem_downSubtree_notMem {I : Type*} [Fintype I] [DecidableEq I]
    (P : ConnectedPiece I) (origin y a b : I)
    (ha : a ∈ P.downSubtree origin y) (hb : b ∉ P.downSubtree origin y)
    (hadj : P.tree.Adj a b) : a = y := by
  by_contra hne
  have ha_desc : P.IsDescendant origin y a := (P.mem_downSubtree_iff origin y a).mp ha
  have hdist_pos : 0 < P.tree.dist y a := by
    by_contra h0
    have hd0 : P.tree.dist y a = 0 := by omega
    exact hne ((P.dist_eq_zero_iff y a).mp hd0).symm
  rcases P.isTree.dist_eq_dist_add_one_of_adj origin hadj with hpar | hch
  · have hb_isPar : P.IsParent origin b a := ⟨P.tree.symm.symm _ _ hadj, hpar⟩
    have hdist_yb : P.tree.dist y b ≤ P.tree.dist y a + 1 := by
      have := P.dist_triangle y a b
      rw [P.dist_adj hadj] at this
      exact this
    have htri_y : P.tree.dist origin b + P.tree.dist b a = P.tree.dist origin a := by
      rw [P.dist_adj (P.tree.symm.symm _ _ hadj), hpar]
    -- `b` lies on the unique path from `origin` to `a`, and `y` also lies on it with `dist origin y < dist origin a`.
    have hb_desc : b ∈ P.downSubtree origin y := by
      rw [P.mem_downSubtree_iff]
      obtain ⟨q, hq, _⟩ := P.isTree.existsUnique_path origin a
      have hqlen := P.path_length_eq_dist q hq
      obtain ⟨q1, hq1, _⟩ := P.isTree.existsUnique_path origin y
      obtain ⟨q2, hq2, _⟩ := P.isTree.existsUnique_path y a
      have hq1len := P.path_length_eq_dist q1 hq1
      have hq2len := P.path_length_eq_dist q2 hq2
      obtain ⟨q3, hq3, _⟩ := P.isTree.existsUnique_path origin b
      have hq3len := P.path_length_eq_dist q3 hq3
      have ha_not : a ∉ q3.support := by
        intro hmem
        have hd := SimpleGraph.dist_le (q3.takeUntil a hmem)
        have htl := Walk.length_takeUntil_le_length q3 hmem
        omega
      have hcat_b : (q3.concat (P.tree.symm.symm _ _ hadj)).IsPath :=
        Walk.IsPath.concat hq3 ha_not (P.tree.symm.symm _ _ hadj)
      -- Also `q1.append q2` has length `dist origin a`, hence is a path from `origin` to `a`.
      have hq2_ne_nil : q2.length ≠ 0 := by omega
      -- Better: `q2.reverse` starts at `a`; its first edge must be `(a, b)`!
      cases hq2r : q2.reverse with
      | nil =>
        have : q2.reverse.length = 0 := by rw [hq2r]; rfl
        rw [Walk.length_reverse] at this
        omega
      | @cons _ w _ haw rest =>
        have hrev_path : q2.reverse.IsPath := hq2.reverse
        rw [hq2r] at hrev_path
        have hrest_path : rest.IsPath := hrev_path.of_cons
        have hrest_len := P.path_length_eq_dist rest hrest_path
        have hq2r_len : q2.reverse.length = 1 + rest.length := by
          rw [hq2r]; simp [add_comm]
        rw [Walk.length_reverse] at hq2r_len
        have hdist_wy : P.tree.dist y w = P.tree.dist y a - 1 := by
          rw [P.tree.dist_comm (u := y) (v := w)]
          omega
        have hdist_ow : P.tree.dist origin w + 1 = P.tree.dist origin a := by
          have htri1 := P.dist_triangle origin y w
          have htri2 := P.dist_triangle origin w a
          have hdwa := P.dist_adj (P.tree.symm.symm _ _ haw)
          unfold ConnectedPiece.IsDescendant at ha_desc
          omega
        have hw_isPar : P.IsParent origin w a := ⟨P.tree.symm.symm _ _ haw, hdist_ow.symm⟩
        have hbw : b = w := by
          rw [P.eq_parent_of_isParent hb_isPar, P.eq_parent_of_isParent hw_isPar]
        subst hbw
        unfold ConnectedPiece.IsDescendant at ha_desc ⊢
        omega
    exact hb hb_desc
  · have hb_desc : b ∈ P.downSubtree origin y := by
      rw [P.mem_downSubtree_iff]
      exact P.isDescendant_trans ha_desc (P.isDescendant_of_isParent ⟨hadj, hch⟩)
    exact hb hb_desc

/-- Pure-tree deepest diffuse component fork lemma (`powers.tex`, Section 3.2):
assuming every connected component `V` of `U_diff = I \ P_set` contains a vertex with at least
two neighbours outside `V`, choosing `V` of maximum minimum-depth yields a fork `x ∈ V` with
at least one child `y ∉ V`, and every such child starts a wholly predicted downward subtree. -/
theorem exists_deepest_component_fork {I : Type*} [Fintype I] [DecidableEq I]
    (P : ConnectedPiece I) (origin : I) (P_set : Finset I)
    (hU_ne : (Finset.univ \ P_set).Nonempty)
    (hfork : ∀ V : Finset I, IsDiffComponent P (Finset.univ \ P_set) V →
      ∃ x ∈ V, 2 ≤ ((by classical exact P.tree.neighborFinset x) \ V).card) :
    ∃ (V : Finset I) (x : I),
      IsDiffComponent P (Finset.univ \ P_set) V ∧
      x ∈ V ∧
      2 ≤ ((by classical exact P.tree.neighborFinset x) \ V).card ∧
      (∀ w ∈ (by classical exact P.tree.neighborFinset x) \ V, w ∈ P_set) ∧
      (P.children origin x \ V).Nonempty ∧
      ∀ y ∈ P.children origin x \ V, P.downSubtree origin y ⊆ P_set := by
  classical
  let U := Finset.univ \ P_set
  let compMinDepth : I → ℕ := fun u =>
    if hu : u ∈ U then
      ((diffComponent P U u).image (P.depth origin)).min'
        (Finset.Nonempty.image ⟨u, mem_diffComponent_self P hu⟩ _)
    else 0
  obtain ⟨u₀, hu₀U, hu₀_max⟩ := Finset.exists_max_image U compMinDepth hU_ne
  let V := diffComponent P U u₀
  have hV_comp : IsDiffComponent P U V := diffComponent_isDiffComponent P hu₀U
  obtain ⟨x, hxV, hx_deg⟩ := hfork V hV_comp
  have hex_pred : ∀ w ∈ P.tree.neighborFinset x \ V, w ∈ P_set := by
    intro w hw
    rcases Finset.mem_sdiff.mp hw with ⟨hwn, hwnotV⟩
    have hadj : P.tree.Adj x w := (SimpleGraph.mem_neighborFinset P.tree x w).mp hwn
    by_contra hw_notP
    have hwU : w ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw_notP⟩
    exact hwnotV (hV_comp.2.2 x hxV w hwU hadj)
  have hchild_ne : (P.children origin x \ V).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hsub_par : P.tree.neighborFinset x \ V ⊆ {P.parent origin x} := by
      intro w hw
      rcases Finset.mem_sdiff.mp hw with ⟨hwn, hwnotV⟩
      have hadj : P.tree.Adj x w := (SimpleGraph.mem_neighborFinset P.tree x w).mp hwn
      rcases P.isTree.dist_eq_dist_add_one_of_adj origin hadj with hpar | hch
      · have hp : P.IsParent origin w x := ⟨P.tree.symm.symm _ _ hadj, hpar⟩
        exact Finset.mem_singleton.mpr (P.eq_parent_of_isParent hp)
      · exfalso
        have hwc : w ∈ P.children origin x \ V :=
          Finset.mem_sdiff.mpr ⟨(P.mem_children_iff origin x w).mpr ⟨hadj, hch⟩, hwnotV⟩
        rw [hemp] at hwc
        exact Finset.notMem_empty _ hwc
    have hle1 : (P.tree.neighborFinset x \ V).card ≤ 1 := by
      calc (P.tree.neighborFinset x \ V).card ≤ ({P.parent origin x} : Finset I).card :=
            Finset.card_le_card hsub_par
        _ = 1 := Finset.card_singleton _
    omega
  refine ⟨V, x, hV_comp, hxV, hx_deg, hex_pred, hchild_ne, fun y hy => ?_⟩
  rcases Finset.mem_sdiff.mp hy with ⟨hyc, hynotV⟩
  have hy_par : P.IsParent origin x y := (P.mem_children_iff origin x y).mp hyc
  have hynotU : y ∉ U := fun hyU => hynotV (hV_comp.2.2 x hxV y hyU hy_par.1)
  intro w hwJ
  by_contra hw_notP
  have hwU : w ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw_notP⟩
  let V' := diffComponent P U w
  have hV'_sub_J : V' ⊆ P.downSubtree origin y := by
    intro z hz
    rcases (Finset.mem_filter.mp hz).2 with ⟨_, hzU, hreach⟩
    obtain ⟨p⟩ := hreach
    have hstay : ∀ {a b : (U : Set I)} (q : (P.tree.induce (U : Set I)).Walk a b),
        a.1 ∈ P.downSubtree origin y → b.1 ∈ P.downSubtree origin y := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons a₁ b₁ c₁ hab _ ih =>
        intro ha₁
        apply ih
        by_contra hb₁
        have heq := eq_root_of_adj_mem_downSubtree_notMem P origin y a₁.1 b₁.1 ha₁ hb₁ hab
        exact hynotU (heq ▸ a₁.2)
    exact hstay p hwJ
  have hmin_V'_gt : compMinDepth u₀ < compMinDepth w := by
    have hV_min_le : compMinDepth u₀ ≤ P.depth origin x := by
      dsimp only [compMinDepth]
      simp only [hu₀U, ↓reduceDIte]
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem (P.depth origin) hxV)
    have hV'_min_ge : P.depth origin y ≤ compMinDepth w := by
      dsimp only [compMinDepth]
      simp only [hwU, ↓reduceDIte]
      rw [Finset.le_min'_iff]
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨z, hzV', rfl⟩
      have hzJ : z ∈ P.downSubtree origin y := hV'_sub_J hzV'
      have hz_desc : P.IsDescendant origin y z := (P.mem_downSubtree_iff origin y z).mp hzJ
      unfold ConnectedPiece.depth ConnectedPiece.IsDescendant at *
      omega
    have hdy : P.depth origin y = P.depth origin x + 1 := hy_par.2
    omega
  have hle := hu₀_max w hwU
  omega

/-- Registration consequence (`powers.tex`, Sections 2.3–2.4 & 3.2): on any pruned subgraph
sequence `H k ≤ H0 (φ k)` (same `hostG` and `d`, uniform positive `c_lo, c_edge`) and any
uniformly bounded `LabelScheme` supported on injective neighbour lists, every connected diffuse
component `V` contains a fork `x ∈ V` with at least two neighbours outside `V`. -/
def DiffuseComponentHasFork {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ → ℕ}
    (P : ConnectedPiece I) (flip : Bool) (H0 : ∀ k, PrunedHost (n k)) : Prop :=
  ∀ (φ : ℕ → ℕ), StrictMono φ →
    ∀ (H : ∀ k, PrunedHost (n (φ k))),
      (∀ k, (H k).hostG = (H0 (φ k)).hostG) →
      (∀ k, (H k).d = (H0 (φ k)).d) →
      (∀ k, (H k).subH ≤ (H0 (φ k)).subH) →
      ∀ (c_lo_min c_edge_min : ℝ), 0 < c_lo_min → 0 < c_edge_min →
      (∀ k, c_lo_min ≤ (H k).c_lo) → (∀ k, c_edge_min ≤ (H k).c_edge) →
      ∀ (origin : I) (L : ∀ k, LabelScheme (H k) P flip) (C_lbl_max : ℝ),
      (∀ k, (L k).C_lbl ≤ C_lbl_max) →
      (∀ k z x f, 0 < (L k).K z x f → Function.Injective f) →
      ∀ (E : ∀ k, ((I → Fin (n (φ k))) × LabelTuple P (n (φ k))) → Prop),
      PositiveEvent (walkLabelProbSeq H P origin flip L) E →
      ∀ (V : Finset I), P.IsConnectedSub V →
      (∀ z ∈ V, IsDiffuse (walkLabelProbSeq H P origin flip L) E
        (fun k ω => ω.1 z) (fun k ω => compRecord P V ω)) →
      ∃ x ∈ V, 2 ≤ ((by classical exact P.tree.neighborFinset x) \ V).card

/-- Extracting a maximal predicted set, deepest diffuse component `V`, and fork `x ∈ V` with
wholly predicted child subtrees (`powers.tex`, Section 3.2). -/
theorem exists_deepest_diffuse_fork {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ → ℕ}
    (H0 : ∀ k, PrunedHost (n k)) (P : ConnectedPiece I) (origin : I) (flip : Bool)
    {lam : ℝ} (hbal : P.SatisfiesBal lam)
    (hreg : DiffuseComponentHasFork P flip H0)
    (H : ∀ k, PrunedHost (n k))
    (hG : ∀ k, (H k).hostG = (H0 k).hostG)
    (hd : ∀ k, (H k).d = (H0 k).d)
    (hsub : ∀ k, (H k).subH ≤ (H0 k).subH)
    (L : ∀ k, LabelScheme (H k) P flip)
    {c_lo_min c_hi_max c_edge_min C_lbl_max : ℝ}
    (hc_lo_min : 0 < c_lo_min) (hc_edge_min : 0 < c_edge_min)
    (hc_lo : ∀ k, c_lo_min ≤ (H k).c_lo)
    (hc_hi : ∀ k, (H k).c_hi ≤ c_hi_max)
    (hc_edge : ∀ k, c_edge_min ≤ (H k).c_edge)
    (hC_lbl : ∀ k, (L k).C_lbl ≤ C_lbl_max)
    (hK_inj : ∀ k z x f, 0 < (L k).K z x f → Function.Injective f)
    (hp1 : ∀ k, (H k).p ≤ 1)
    (hM_top : Tendsto (fun k => (H k).M lam) atTop atTop)
    (E₀ : ∀ k, ((I → Fin (n k)) × LabelTuple P (n k)) → Prop)
    (hE₀ : PositiveEvent (walkLabelProbSeq H P origin flip L) E₀) :
    ∃ (P_set V : Finset I) (x : I) (φ : ℕ → ℕ)
      (g : ∀ k, LabelTuple P (n (φ k)) → I → Fin (n (φ k))),
      StrictMono φ ∧
      PositiveEvent ((walkLabelProbSeq H P origin flip L).subseq φ)
        (fun k ω => E₀ (φ k) ω ∧ ∀ z ∈ P_set, ω.1 z = g k ω.2 z) ∧
      (∀ z ∈ Finset.univ \ P_set,
        IsDiffuse ((walkLabelProbSeq H P origin flip L).subseq φ)
          (fun k ω => E₀ (φ k) ω ∧ ∀ w ∈ P_set, ω.1 w = g k ω.2 w)
          (fun k ω => ω.1 z) (fun k ω => ω.2)) ∧
      IsDiffComponent P (Finset.univ \ P_set) V ∧
      x ∈ V ∧
      2 ≤ ((by classical exact P.tree.neighborFinset x) \ V).card ∧
      (∀ w ∈ (by classical exact P.tree.neighborFinset x) \ V, w ∈ P_set) ∧
      (P.children origin x \ V).Nonempty ∧
      ∀ y ∈ P.children origin x \ V, P.downSubtree origin y ⊆ P_set := by
  classical
  have : ∀ k, Nonempty (Fin (n k)) := fun k => ⟨⟨0, (H k).n_pos⟩⟩
  obtain ⟨P_set, φ, g, _, hφ, hpos, hdiff⟩ :=
    exists_maximal_predicted_set (walkLabelProbSeq H P origin flip L) Finset.univ E₀ hE₀
      (fun _ ω => ω.1) (fun _ ω => ω.2)
  let E : ∀ k, ((I → Fin (n (φ k))) × LabelTuple P (n (φ k))) → Prop :=
    fun k ω => E₀ (φ k) ω ∧ ∀ w ∈ P_set, ω.1 w = g k ω.2 w
  have hU_ne : (Finset.univ \ P_set).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    have hno := no_full_walk_predictor (fun k => H (φ k)) P origin flip (fun k => L (φ k))
      hbal hc_lo_min hc_edge_min (fun k => hc_lo (φ k)) (fun k => hc_hi (φ k))
      (fun k => hc_edge (φ k)) (fun k => hC_lbl (φ k)) (fun k => hp1 (φ k))
      (hM_top.comp hφ.tendsto_atTop) g
    apply hno
    exact hpos.mono fun k ω hω => funext fun z => hω.2 z (hemp (Finset.mem_univ z))
  have hfork : ∀ V : Finset I, IsDiffComponent P (Finset.univ \ P_set) V →
      ∃ x ∈ V, 2 ≤ (P.tree.neighborFinset x \ V).card := by
    intro V hV
    apply hreg φ hφ (fun k => H (φ k)) (fun k => hG (φ k)) (fun k => hd (φ k))
      (fun k => hsub (φ k)) c_lo_min c_edge_min hc_lo_min hc_edge_min
      (fun k => hc_lo (φ k)) (fun k => hc_edge (φ k)) origin (fun k => L (φ k)) C_lbl_max
      (fun k => hC_lbl (φ k)) (fun k => hK_inj (φ k)) E hpos V hV.1
    intro z hzV
    have hzU : z ∈ Finset.univ \ P_set := hV.2.1 hzV
    have hdz := hdiff z hzU
    refine hdz.of_factor fun k => ?_
    refine ⟨fun f => (fun u : V => f u.1, fun w : extNbrs P V => g k f w.1), fun ω hω => ?_⟩
    unfold compRecord
    refine Prod.ext rfl (funext fun w => ?_)
    have hw_mem := (Finset.mem_filter.mp w.2).2
    rcases hw_mem with ⟨hwnotV, u, huV, hadj⟩
    have hwP : w.1 ∈ P_set := by
      by_contra hnotP
      have hwU : w.1 ∈ Finset.univ \ P_set := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotP⟩
      exact hwnotV (hV.2.2 u huV w.1 hwU hadj)
    exact hω.2 w.1 hwP
  obtain ⟨V, x, hVc, hxV, hxdeg, hexP, hch_ne, hch_sub⟩ :=
    exists_deepest_component_fork P origin P_set hU_ne hfork
  exact ⟨P_set, V, x, φ, g, hφ, hpos, hdiff, hVc, hxV, hxdeg, hexP, hch_ne, hch_sub⟩

/-! ### Exact Markov Factorization at a Child Edge and Single-Side Bound (`eq:one`) -/

lemma dist_parent_downSubtree {I : Type*} [Fintype I] [DecidableEq I]
    (P : ConnectedPiece I) {origin x y w : I}
    (hy : y ∈ P.children origin x) (hw : w ∈ P.downSubtree origin y) :
    P.tree.dist x w = 1 + P.tree.dist y w := by
  have hy_par : P.IsParent origin x y := (P.mem_children_iff origin x y).mp hy
  have hw_desc : P.IsDescendant origin y w := (P.mem_downSubtree_iff origin y w).mp hw
  have hle : P.tree.dist x w ≤ 1 + P.tree.dist y w := by
    have h1 := P.dist_triangle x y w
    rw [P.dist_adj hy_par.1] at h1
    exact h1
  have hge : 1 + P.tree.dist y w ≤ P.tree.dist x w := by
    have h2 := P.dist_triangle origin x w
    unfold ConnectedPiece.IsDescendant at hw_desc
    have hdy := hy_par.2
    omega
  omega

lemma parent_reroot_in_downSubtree {I : Type*} [Fintype I] [DecidableEq I]
    (P : ConnectedPiece I) {origin x y z : I}
    (hy : y ∈ P.children origin x) (hz : z ∈ (P.downSubtree origin y).erase y) :
    P.parent x z = P.parent origin z ∧ P.parent origin z ∈ P.downSubtree origin y := by
  rcases Finset.mem_erase.mp hz with ⟨hzy, hzJ⟩
  have hzo : z ≠ origin := by
    intro h0
    have hy_par := (P.mem_children_iff origin x y).mp hy
    have hz_desc := (P.mem_downSubtree_iff origin y z).mp hzJ
    rw [h0] at hz_desc
    unfold ConnectedPiece.IsDescendant at hz_desc
    rw [SimpleGraph.dist_self] at hz_desc
    have hdy := hy_par.2
    omega
  have hp_par : P.IsParent origin (P.parent origin z) z := P.isParent_parent origin hzo
  have hp_mem : P.parent origin z ∈ P.downSubtree origin y := by
    by_contra hpnot
    have heq := eq_root_of_adj_mem_downSubtree_notMem P origin y z (P.parent origin z) hzJ hpnot
      (P.tree.symm.symm _ _ hp_par.1)
    exact hzy heq
  refine ⟨?_, hp_mem⟩
  symm
  apply P.eq_parent_of_isParent
  refine ⟨hp_par.1, ?_⟩
  have hdxz := dist_parent_downSubtree P hy hzJ
  have hdxp := dist_parent_downSubtree P hy hp_mem
  have hdz := (P.mem_downSubtree_iff origin y z).mp hzJ
  have hdp := (P.mem_downSubtree_iff origin y (P.parent origin z)).mp hp_mem
  unfold ConnectedPiece.IsDescendant at hdz hdp
  have hpar2 := hp_par.2
  omega

lemma parent_reroot_outside_downSubtree {I : Type*} [Fintype I] [DecidableEq I]
    (P : ConnectedPiece I) {origin x y z : I}
    (hy : y ∈ P.children origin x) (hz : z ∈ (Finset.univ \ P.downSubtree origin y).erase x) :
    P.parent x z ∈ Finset.univ \ P.downSubtree origin y := by
  rcases Finset.mem_erase.mp hz with ⟨hzx, hzOut⟩
  have hznotJ : z ∉ P.downSubtree origin y := (Finset.mem_sdiff.mp hzOut).2
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
  intro hpJ
  have hp_par := P.isParent_parent x hzx
  have hpy : P.parent x z = y :=
    eq_root_of_adj_mem_downSubtree_notMem P origin y (P.parent x z) z hpJ hznotJ hp_par.1
  have hadj_yz : P.tree.Adj y z := hpy ▸ hp_par.1
  have hy_par := (P.mem_children_iff origin x y).mp hy
  rcases P.isTree.dist_eq_dist_add_one_of_adj origin hadj_yz with hup | hdn
  · have hzp : P.IsParent origin z y := ⟨P.tree.symm.symm _ _ hadj_yz, hup⟩
    have hzx_eq : z = x := by
      rw [P.eq_parent_of_isParent hzp, ← P.eq_parent_of_isParent hy_par]
    exact hzx hzx_eq
  · exact hznotJ ((P.mem_downSubtree_iff origin y z).mpr
      (P.isDescendant_of_isParent ⟨hadj_yz, hdn⟩))

/-- Downward-side walk-and-label weight on `J = downSubtree origin y` given `x_J` and `f_J`. -/
noncomputable def downSideWeight {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (H : PrunedHost n) (P : ConnectedPiece I) (origin y : I) (flip : Bool)
    (L : LabelScheme H P flip) (x : I → Fin n) (f : LabelTuple P n) : ℝ :=
  (∏ z ∈ (P.downSubtree origin y).erase y, H.transP (x (P.parent origin z)) (x z)) *
    (∏ z ∈ P.downSubtree origin y, L.K z (x z) (f z))

/-- Complementary outside weight on `Out = univ \ downSubtree origin y` rooted at `x`. -/
noncomputable def outSideWeight {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (H : PrunedHost n) (P : ConnectedPiece I) (origin x y : I) (flip : Bool)
    (L : LabelScheme H P flip) (v : I → Fin n) (f : LabelTuple P n) : ℝ :=
  H.nuClass (xor (P.isA x) flip) (v x) *
    (∏ z ∈ (Finset.univ \ P.downSubtree origin y).erase x, H.transP (v (P.parent x z)) (v z)) *
    (∏ z ∈ Finset.univ \ P.downSubtree origin y, L.K z (v z) (f z))

/-- Exact Markov factorization of `walkLabelLaw` across a child edge `x ~ y`. -/
theorem walkLabelLaw_factor_downSubtree {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (H : PrunedHost n) (P : ConnectedPiece I) {origin x y : I} (flip : Bool)
    (L : LabelScheme H P flip) (hy : y ∈ P.children origin x)
    (v : I → Fin n) (f : LabelTuple P n) :
    walkLabelLaw H P origin flip L (v, f) =
      outSideWeight H P origin x y flip L v f *
        H.transP (v x) (v y) *
        downSideWeight H P origin y flip L v f := by
  classical
  rw [walkLabelLaw_reroot H P origin x flip L (v, f)]
  unfold walkLabelLaw kernelBind PrunedHost.walkLaw indepLabelLaw outSideWeight downSideWeight
  let J := P.downSubtree origin y
  let Out := Finset.univ \ J
  have hy_par := (P.mem_children_iff origin x y).mp hy
  have hx_notJ : x ∉ J := by
    intro hxJ
    have hdesc := (P.mem_downSubtree_iff origin y x).mp hxJ
    unfold ConnectedPiece.IsDescendant at hdesc
    have hdy := hy_par.2
    omega
  have hx_Out : x ∈ Out := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx_notJ⟩
  have hy_J : y ∈ J := P.self_mem_downSubtree origin y
  have hyx : y ≠ x := (P.tree.ne_of_adj hy_par.1).symm
  have hpart_lbl : (∏ z : I, L.K z (v z) (f z)) =
      (∏ z ∈ Out, L.K z (v z) (f z)) * (∏ z ∈ J, L.K z (v z) (f z)) := by
    rw [← Finset.prod_union (Finset.disjoint_sdiff.symm)]
    congr 1
    ext z; simp [J]
  have hpart_steps : Finset.univ.erase x = (Out.erase x) ∪ insert y (J.erase y) := by
    ext z
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_insert, Out, Finset.mem_sdiff, true_and]
    by_cases hzJ : z ∈ J
    · by_cases hzy : z = y
      · subst hzy; simp [hyx, hzJ]
      · have hzx : z ≠ x := fun h => hx_notJ (h ▸ hzJ)
        simp [hzy, hzJ, hzx]
    · have hzy : z ≠ y := fun h => hzJ (h ▸ hy_J)
      simp [hzJ, hzy]
  have hdisj_steps : Disjoint (Out.erase x) (insert y (J.erase y)) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    have hznotJ : z ∉ J := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hz1).2).2
    rcases Finset.mem_insert.mp hz2 with rfl | hz2'
    · exact hznotJ hy_J
    · exact hznotJ (Finset.mem_erase.mp hz2').2
  have hsteps_eq :
      (∏ z ∈ Finset.univ.erase x, H.transP (v (P.parent x z)) (v z)) =
      (∏ z ∈ Out.erase x, H.transP (v (P.parent x z)) (v z)) *
        H.transP (v x) (v y) *
        (∏ z ∈ J.erase y, H.transP (v (P.parent origin z)) (v z)) := by
    rw [hpart_steps, Finset.prod_union hdisj_steps,
      Finset.prod_insert (Finset.notMem_erase y J), P.parent_of_adj_origin hy_par.1]
    have hJ_congr :
        (∏ z ∈ J.erase y, H.transP (v (P.parent x z)) (v z)) =
        (∏ z ∈ J.erase y, H.transP (v (P.parent origin z)) (v z)) := by
      refine Finset.prod_congr rfl fun z hz => ?_
      rw [(parent_reroot_in_downSubtree P hy hz).1]
    rw [hJ_congr]
    ring
  rw [hpart_lbl, hsteps_eq]
  ring

/-- Summing `downSideWeight` over all `(x_{J \ {y}}, f_J)` at a fixed `x_y = b` of positive
`H`-degree on side `xor (P.isA y) flip` equals `1`. -/
lemma sum_downSideWeight_eq_one {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (H : PrunedHost n) (P : ConnectedPiece I) (origin y : I) (flip : Bool)
    (L : LabelScheme H P flip) {b : Fin n}
    (hb_deg : 0 < H.degH b) (hb_side : H.hostG.side b = xor (P.isA y) flip) :
    let J := P.downSubtree origin y
    ∑ xJ : ↥(J.erase y) → Fin n,
      ∑ fJ : (∀ z : J, Fin (P.r z.1) → Fin n),
        (∏ z ∈ J.erase y,
          H.transP (if P.parent origin z = y then b
            else if h2 : P.parent origin z ∈ J.erase y then xJ ⟨P.parent origin z, h2⟩ else b)
            (if hz : z ∈ J.erase y then xJ ⟨z, hz⟩ else b)) *
        (∏ z : J, L.K z.1 (if z.1 = y then b
            else if h2 : z.1 ∈ J.erase y then xJ ⟨z.1, h2⟩ else b) (fJ z)) = 1 := by
  classical
  intro J
  -- First sum over `fJ` for each `xJ` (equals 1 whenever every walk step is positive).
  let extX : (↥(J.erase y) → Fin n) → I → Fin n := fun xJ z =>
    if h : z = y then b else if h2 : z ∈ J.erase y then xJ ⟨z, h2⟩ else b
  have hwalk_sum :
      ∑ xJ : ↥(J.erase y) → Fin n,
        (∏ z ∈ J.erase y, H.transP (extX xJ (P.parent origin z)) (extX xJ z)) *
        (∑ fJ : (∀ z : J, Fin (P.r z.1) → Fin n), ∏ z : J, L.K z.1 (extX xJ z.1) (fJ z)) =
      ∑ xJ : ↥(J.erase y) → Fin n,
        ∏ z ∈ J.erase y, H.transP (extX xJ (P.parent origin z)) (extX xJ z) := by
    refine Finset.sum_congr rfl fun xJ _ => ?_
    rcases lt_or_eq_of_le (Finset.prod_nonneg fun z _ => H.transP_nonneg (extX xJ (P.parent origin z)) (extX xJ z)) with hpos | h0
    · have hstep_pos : ∀ z ∈ J.erase y, 0 < H.transP (extX xJ (P.parent origin z)) (extX xJ z) := by
        intro z hz
        by_contra hnot
        have hz0 : H.transP (extX xJ (P.parent origin z)) (extX xJ z) = 0 :=
          le_antisymm (not_lt.mp hnot) (H.transP_nonneg _ _)
        have hp0 : ∏ w ∈ J.erase y, H.transP (extX xJ (P.parent origin w)) (extX xJ w) = 0 :=
          Finset.prod_eq_zero hz hz0
        linarith
      have hprop : ∀ z ∈ J, 0 < H.degH (extX xJ z) ∧ H.hostG.side (extX xJ z) = xor (P.isA z) flip := by
        -- Induct on `P.tree.dist y z`.
        suffices h : ∀ d : ℕ, ∀ z ∈ J, P.tree.dist y z = d →
            0 < H.degH (extX xJ z) ∧ H.hostG.side (extX xJ z) = xor (P.isA z) flip by
          intro z hz; exact h (P.tree.dist y z) z hz rfl
        intro d
        induction d with
        | zero =>
          intro z _ hd
          have hzy : z = y := ((P.dist_eq_zero_iff y z).mp hd).symm
          subst hzy
          simpa [extX] using ⟨hb_deg, hb_side⟩
        | succ d ih =>
          intro z hz hd
          have hzy : z ≠ y := by
            intro h; subst h; rw [SimpleGraph.dist_self] at hd; omega
          have hze : z ∈ J.erase y := Finset.mem_erase.mpr ⟨hzy, hz⟩
          have hzo : z ≠ origin := by
            intro h
            have hdesc := (P.mem_downSubtree_iff origin y z).mp hz
            rw [h] at hdesc
            unfold ConnectedPiece.IsDescendant at hdesc
            rw [SimpleGraph.dist_self] at hdesc
            have hoy0 : P.tree.dist origin y = 0 := by omega
            have hyo : y = origin := ((P.dist_eq_zero_iff origin y).mp hoy0).symm
            exact hzy (h.trans hyo.symm)
          have hp_par := P.isParent_parent origin hzo
          have hp_mem : P.parent origin z ∈ J := by
            by_contra hpnot
            have heq := eq_root_of_adj_mem_downSubtree_notMem P origin y z (P.parent origin z) hz hpnot
              (P.tree.symm.symm _ _ hp_par.1)
            exact hzy heq
          have hdp : P.tree.dist y (P.parent origin z) = d := by
            have h1 := (P.mem_downSubtree_iff origin y z).mp hz
            have h2 := (P.mem_downSubtree_iff origin y (P.parent origin z)).mp hp_mem
            unfold ConnectedPiece.IsDescendant at h1 h2
            have h3 := hp_par.2
            omega
          have hih := ih (P.parent origin z) hp_mem hdp
          have hadj := H.adj_of_transP_pos (hstep_pos z hze)
          refine ⟨H.degH_pos_of_adj (H.subH.symm.symm _ _ hadj), ?_⟩
          have hne_H := H.hostG.proper (H.subH_le hadj)
          have hne_P := P.proper hp_par.1
          rw [hih.2] at hne_H
          cases h1 : P.isA (P.parent origin z) <;> cases h2 : P.isA z <;> cases flip <;>
            cases h3 : H.hostG.side (extX xJ z) <;> simp_all
      have hsum_f : ∑ fJ : (∀ z : J, Fin (P.r z.1) → Fin n), ∏ z : J, L.K z.1 (extX xJ z.1) (fJ z) = 1 := by
        rw [← Fintype.prod_sum]
        exact Finset.prod_eq_one fun z _ => (L.K_isProb z.1 (extX xJ z.1) (hprop z.1 z.2).1 (hprop z.1 z.2).2).2
      rw [hsum_f, mul_one]
    · rw [← h0, zero_mul]
  -- Rewrite the LHS using `hwalk_sum`
  have hlhs_eq :
      (∑ xJ : ↥(J.erase y) → Fin n,
        ∑ fJ : (∀ z : J, Fin (P.r z.1) → Fin n),
          (∏ z ∈ J.erase y,
            H.transP (if P.parent origin z = y then b
              else if h2 : P.parent origin z ∈ J.erase y then xJ ⟨P.parent origin z, h2⟩ else b)
              (if hz : z ∈ J.erase y then xJ ⟨z, hz⟩ else b)) *
          (∏ z : J, L.K z.1 (if z.1 = y then b
              else if h2 : z.1 ∈ J.erase y then xJ ⟨z.1, h2⟩ else b) (fJ z))) =
      ∑ xJ : ↥(J.erase y) → Fin n,
        ∏ z ∈ J.erase y, H.transP (extX xJ (P.parent origin z)) (extX xJ z) := by
    rw [← hwalk_sum]
    refine Finset.sum_congr rfl fun xJ _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    refine Finset.prod_congr rfl fun z hz => ?_
    have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
    have hzJ : z ∈ J := (Finset.mem_erase.mp hz).2
    simp [extX, hzy, hz, hzJ]
  rw [hlhs_eq]
  -- Now prove the walk-step sum over `J.erase y` equals 1 by induction on `|S|` for subsets
  -- `S ⊆ J` containing `y` that are closed under `parent origin` inside `J`.
  suffices h : ∀ k : ℕ, ∀ S : Finset I, y ∈ S → S ⊆ J →
      (∀ z ∈ S, z ≠ y → P.parent origin z ∈ S) → (S.erase y).card = k →
      ∑ xS : ↥(S.erase y) → Fin n,
        ∏ z ∈ S.erase y,
          H.transP (if h : P.parent origin z = y then b
            else if h2 : P.parent origin z ∈ S.erase y then xS ⟨P.parent origin z, h2⟩ else b)
            (if hz : z ∈ S.erase y then xS ⟨z, hz⟩ else b) = 1 by
    have hclosedJ : ∀ z ∈ J, z ≠ y → P.parent origin z ∈ J := by
      intro z hz hzy
      have hzo : z ≠ origin := by
        intro h
        have hdesc := (P.mem_downSubtree_iff origin y z).mp hz
        rw [h] at hdesc
        unfold ConnectedPiece.IsDescendant at hdesc
        rw [SimpleGraph.dist_self] at hdesc
        have hoy0 : P.tree.dist origin y = 0 := by omega
        have hyo : y = origin := ((P.dist_eq_zero_iff origin y).mp hoy0).symm
        exact hzy (h.trans hyo.symm)
      by_contra hpnot
      exact hzy (eq_root_of_adj_mem_downSubtree_notMem P origin y z (P.parent origin z) hz hpnot
        (P.tree.symm.symm _ _ (P.isParent_parent origin hzo).1))
    have hres := h (J.erase y).card J (P.self_mem_downSubtree origin y) Subset.rfl hclosedJ rfl
    refine Eq.trans (Finset.sum_congr rfl fun xJ _ => Finset.prod_congr rfl fun z hz => ?_) hres
    have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
    have hzJ : z ∈ J := (Finset.mem_erase.mp hz).2
    simp [extX, hzy, hz, hzJ]
  intro k
  induction k with
  | zero =>
    intro S _ _ _ hcard
    have hemp : S.erase y = ∅ := Finset.card_eq_zero.mp hcard
    have huniq : Fintype.card (↥(S.erase y) → Fin n) = 1 := by
      simp [hemp]
    have : Unique (↥(S.erase y) → Fin n) := (Fintype.card_eq_one_iff_nonempty_unique.mp huniq).some
    simp [hemp]
  | succ k ih =>
    intro S hyS hSJ hclosed hcard
    have hne : (S.erase y).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨w, hwS, hw_max⟩ := Finset.exists_max_image (S.erase y) (P.depth origin) hne
    have hwy : w ≠ y := (Finset.mem_erase.mp hwS).1
    have hw_memS : w ∈ S := (Finset.mem_erase.mp hwS).2
    let S' := S.erase w
    have hyS' : y ∈ S' := Finset.mem_erase.mpr ⟨hwy.symm, hyS⟩
    have hS'J : S' ⊆ J := Subset.trans (Finset.erase_subset w S) hSJ
    have hclosed' : ∀ z ∈ S', z ≠ y → P.parent origin z ∈ S' := by
      intro z hz hzy
      have hzS : z ∈ S := (Finset.mem_erase.mp hz).2
      have hpS : P.parent origin z ∈ S := hclosed z hzS hzy
      refine Finset.mem_erase.mpr ⟨?_, hpS⟩
      intro hpw
      have hz_er : z ∈ S.erase y := Finset.mem_erase.mpr ⟨hzy, hzS⟩
      have hzo : z ≠ origin := by
        intro h
        have hdesc := (P.mem_downSubtree_iff origin y z).mp (hSJ hzS)
        rw [h] at hdesc
        unfold ConnectedPiece.IsDescendant at hdesc
        rw [SimpleGraph.dist_self] at hdesc
        have hoy0 : P.tree.dist origin y = 0 := by omega
        have hyo : y = origin := ((P.dist_eq_zero_iff origin y).mp hoy0).symm
        exact hzy (h.trans hyo.symm)
      have hdist := P.dist_parent_add_one origin hzo
      have hle := hw_max z hz_er
      rw [hpw] at hdist
      unfold ConnectedPiece.depth at hle
      omega
    have hS'_er : S'.erase y = (S.erase y).erase w := by
      ext z
      simp only [S', Finset.mem_erase]
      tauto
    have hcard' : (S'.erase y).card = k := by
      rw [hS'_er, Finset.card_erase_of_mem hwS, hcard]; omega
    let e : (↥(S.erase y) → Fin n) ≃ ((↥(S'.erase y) → Fin n) × Fin n) := {
      toFun := fun xS =>
        (fun z => xS ⟨z.1, by
            have hz1 := Finset.mem_erase.mp z.2
            exact Finset.mem_erase.mpr ⟨hz1.1, (Finset.mem_erase.mp hz1.2).2⟩⟩, xS ⟨w, hwS⟩)
      invFun := fun p z =>
        if hz : z.1 = w then p.2
        else p.1 ⟨z.1, by rw [hS'_er]; exact Finset.mem_erase.mpr ⟨hz, z.2⟩⟩
      left_inv := fun xS => by
        ext ⟨z, hz⟩
        by_cases hzw : z = w
        · subst hzw; simp
        · simp [hzw]
      right_inv := fun ⟨xS', vw⟩ => by
        refine Prod.ext ?_ ?_
        · ext ⟨z, hz⟩
          have hzw : z ≠ w := by rw [hS'_er] at hz; exact (Finset.mem_erase.mp hz).1
          simp [hzw]
        · simp
    }
    have hpw_ne_w : P.parent origin w ≠ w := by
      have hwo : w ≠ origin := by
        intro h
        have hdesc := (P.mem_downSubtree_iff origin y w).mp (hSJ hw_memS)
        rw [h] at hdesc
        unfold ConnectedPiece.IsDescendant at hdesc
        rw [SimpleGraph.dist_self] at hdesc
        have hoy0 : P.tree.dist origin y = 0 := by omega
        have hyo : y = origin := ((P.dist_eq_zero_iff origin y).mp hoy0).symm
        exact hwy (h.trans hyo.symm)
      exact P.tree.ne_of_adj (P.parent_adj origin hwo)
    have hpw_memS : P.parent origin w ∈ S := hclosed w hw_memS hwy
    rw [Fintype.sum_equiv e _ (fun p =>
        ∏ z ∈ S.erase y,
          H.transP (if h : P.parent origin z = y then b
            else if h2 : P.parent origin z ∈ S.erase y then e.symm p ⟨P.parent origin z, h2⟩ else b)
            (if hz : z ∈ S.erase y then e.symm p ⟨z, hz⟩ else b))
      (fun xS => by simp)]
    rw [Fintype.sum_prod_type]
    have hrow : ∀ xS' : ↥(S'.erase y) → Fin n,
        ∑ vw : Fin n,
          (∏ z ∈ S.erase y,
            H.transP (if h : P.parent origin z = y then b
              else if h2 : P.parent origin z ∈ S.erase y then e.symm (xS', vw) ⟨P.parent origin z, h2⟩ else b)
              (if hz : z ∈ S.erase y then e.symm (xS', vw) ⟨z, hz⟩ else b)) =
        ∏ z ∈ S'.erase y,
          H.transP (if h : P.parent origin z = y then b
            else if h2 : P.parent origin z ∈ S'.erase y then xS' ⟨P.parent origin z, h2⟩ else b)
            (if hz : z ∈ S'.erase y then xS' ⟨z, hz⟩ else b) := by
      intro xS'
      let parVal : Fin n :=
        if h : P.parent origin w = y then b
        else if h2 : P.parent origin w ∈ S'.erase y then xS' ⟨P.parent origin w, h2⟩ else b
      let restProd : ℝ :=
        ∏ z ∈ S'.erase y,
          H.transP (if h : P.parent origin z = y then b
            else if h2 : P.parent origin z ∈ S'.erase y then xS' ⟨P.parent origin z, h2⟩ else b)
            (if hz : z ∈ S'.erase y then xS' ⟨z, hz⟩ else b)
      have hterm : ∀ vw : Fin n,
          (∏ z ∈ S.erase y,
            H.transP (if h : P.parent origin z = y then b
              else if h2 : P.parent origin z ∈ S.erase y then e.symm (xS', vw) ⟨P.parent origin z, h2⟩ else b)
              (if hz : z ∈ S.erase y then e.symm (xS', vw) ⟨z, hz⟩ else b)) =
          restProd * H.transP parVal vw := by
        intro vw
        rw [← Finset.mul_prod_erase (S.erase y) _ hwS, mul_comm]
        congr 1
        · rw [← hS'_er]
          refine Finset.prod_congr rfl fun z hz => ?_
          have hzw : z ≠ w := by rw [hS'_er] at hz; exact (Finset.mem_erase.mp hz).1
          have hz_er : z ∈ S.erase y := by rw [hS'_er] at hz; exact (Finset.mem_erase.mp hz).2
          have hp_memS' : P.parent origin z ∈ S' := hclosed' z (Finset.mem_erase.mp hz).2
            (Finset.mem_erase.mp hz).1
          have hpw_z : P.parent origin z ≠ w := (Finset.mem_erase.mp hp_memS').1
          by_cases hpy : P.parent origin z = y
          · simp [e, hzw, hz_er, hz, hpy]
          · have hp_er' : P.parent origin z ∈ S'.erase y := Finset.mem_erase.mpr ⟨hpy, hp_memS'⟩
            have hp_er : P.parent origin z ∈ S.erase y := by
              rw [hS'_er] at hp_er'; exact (Finset.mem_erase.mp hp_er').2
            simp [e, hzw, hz_er, hz, hpy, hp_er', hp_er, hpw_z]
        · by_cases hpy : P.parent origin w = y
          · simp [parVal, e, hwS, hpy]
          · have hp_er' : P.parent origin w ∈ S'.erase y :=
              Finset.mem_erase.mpr ⟨hpy, Finset.mem_erase.mpr ⟨hpw_ne_w, hpw_memS⟩⟩
            have hp_er : P.parent origin w ∈ S.erase y :=
              Finset.mem_erase.mpr ⟨hpy, hpw_memS⟩
            simp [parVal, e, hwS, hpy, hp_er', hp_er, hpw_ne_w]
      simp_rw [hterm, ← Finset.mul_sum]
      rcases lt_or_eq_of_le (Finset.prod_nonneg fun z _ => H.transP_nonneg _ _) with hpos | h0
      · -- Show `0 < H.degH parVal`
        have hdeg_par : 0 < H.degH parVal := by
          by_cases hpy : P.parent origin w = y
          · simp [parVal, hpy, hb_deg]
          · have hp_er' : P.parent origin w ∈ S'.erase y :=
              Finset.mem_erase.mpr ⟨hpy, Finset.mem_erase.mpr ⟨hpw_ne_w, hpw_memS⟩⟩
            have hstep_pos : 0 < H.transP
                (if h : P.parent origin (P.parent origin w) = y then b
                  else if h2 : P.parent origin (P.parent origin w) ∈ S'.erase y then
                    xS' ⟨P.parent origin (P.parent origin w), h2⟩ else b)
                (if hz : P.parent origin w ∈ S'.erase y then xS' ⟨P.parent origin w, hz⟩ else b) := by
              by_contra hnot
              have h0' := le_antisymm (not_lt.mp hnot) (H.transP_nonneg _ _)
              have hp0 : restProd = 0 := Finset.prod_eq_zero hp_er' h0'
              linarith
            have hadj := H.adj_of_transP_pos hstep_pos
            have hpar_eq : parVal =
                (if hz : P.parent origin w ∈ S'.erase y then xS' ⟨P.parent origin w, hz⟩ else b) := by
              simp [parVal, hpy, hp_er']
            rw [hpar_eq]
            exact H.degH_pos_of_adj (H.subH.symm.symm _ _ hadj)
        rw [(H.transP_isProb_of_degH_pos hdeg_par).2, mul_one]
      · have h0' : restProd = 0 := h0.symm
        rw [h0', zero_mul]
        exact h0
    simp_rw [hrow]
    exact ih S' hyS' hS'J hclosed' hcard'

/-- Given `X_x` and any record `W'` reading only `(X_{I \ J}, f_{I \ J})`, the first image
`Y = X_y` of a child side `J = downSubtree origin y` is an ordinary `transP`-step from `X_x`
(`powers.tex`, Section 3.2). -/
theorem isOrdinaryStep_downSubtree_first {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    {β' : Type*}
    (H : PrunedHost n) (P : ConnectedPiece I) {origin x y : I} (flip : Bool)
    (L : LabelScheme H P flip) (hy : y ∈ P.children origin x)
    (W' : ((I → Fin n) × LabelTuple P n) → β')
    (hW'_out : ∀ ω₁ ω₂,
      (∀ z ∈ Finset.univ \ P.downSubtree origin y, ω₁.1 z = ω₂.1 z ∧ ω₁.2 z = ω₂.2 z) →
      W' ω₁ = W' ω₂) :
    IsOrdinaryStep H (walkLabelLaw H P origin flip L)
      (fun ω => ω.1 x) W' (fun ω => ω.1 y) := by
  classical
  let J := P.downSubtree origin y
  let Out := Finset.univ \ J
  have hy_par := (P.mem_children_iff origin x y).mp hy
  have hy_J : y ∈ J := P.self_mem_downSubtree origin y
  have hx_notJ : x ∉ J := by
    intro hxJ
    have hdesc := (P.mem_downSubtree_iff origin y x).mp hxJ
    unfold ConnectedPiece.IsDescendant at hdesc
    have hdy := hy_par.2; omega
  have hx_Out : x ∈ Out := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx_notJ⟩
  -- Equivalence splitting `((I → Fin n) × LabelTuple P n)` into `(Out-part, y-val, J\y-walk, J-labels)`
  let OutType := (Out → Fin n) × (∀ z : Out, Fin (P.r z.1) → Fin n)
  let InType := (↥(J.erase y) → Fin n) × (∀ z : J, Fin (P.r z.1) → Fin n)
  let e : ((I → Fin n) × LabelTuple P n) ≃ OutType × Fin n × InType := {
    toFun := fun ω =>
      ((fun z => ω.1 z.1, fun z => ω.2 z.1),
       ω.1 y,
       (fun z => ω.1 z.1, fun z => ω.2 z.1))
    invFun := fun t =>
      (fun z => if h1 : z ∈ Out then t.1.1 ⟨z, h1⟩
                else if h2 : z = y then t.2.1
                else t.2.2.1 ⟨z, Finset.mem_erase.mpr ⟨h2, by
                  by_contra hnot; exact h1 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hnot⟩)⟩⟩,
       fun z => if h1 : z ∈ Out then t.1.2 ⟨z, h1⟩
                else t.2.2.2 ⟨z, by
                  by_contra hnot; exact h1 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hnot⟩)⟩)
    left_inv := fun ⟨v, f⟩ => by
      refine Prod.ext ?_ ?_
      · ext z
        by_cases h1 : z ∈ Out
        · simp [h1]
        · by_cases h2 : z = y
          · subst h2; simp [h1]
          · simp [h1, h2]
      · ext z i
        by_cases h1 : z ∈ Out
        · simp [h1]
        · simp [h1]
    right_inv := fun ⟨⟨vO, fO⟩, vy, ⟨vJ, fJ⟩⟩ => by
      refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ (Prod.ext ?_ ?_))
      · ext ⟨z, hz⟩; simp [hz]
      · ext ⟨z, hz⟩ i; simp [hz]
      · have hynotO : y ∉ Out := fun h => (Finset.mem_sdiff.mp h).2 hy_J
        simp [hynotO]
      · ext ⟨z, hz⟩
        have hzJ : z ∈ J := (Finset.mem_erase.mp hz).2
        have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
        have hznotO : z ∉ Out := fun h => (Finset.mem_sdiff.mp h).2 hzJ
        simp [hznotO, hzy]
      · ext ⟨z, hz⟩ i
        have hznotO : z ∉ Out := fun h => (Finset.mem_sdiff.mp h).2 hz
        simp [hznotO]
  }
  -- First compute `marginal (X_x, W', Y) (a, w', b)` as a sum over `OutType` matching `(a, w')`
  have htriple : ∀ a w' b,
      marginal (walkLabelLaw H P origin flip L) (fun ω => (ω.1 x, W' ω, ω.1 y)) (a, w', b) =
        (∑ o : OutType,
          if o.1 ⟨x, hx_Out⟩ = a ∧ W' (e.symm (o, b, (fun _ => b, fun _ _ => b))) = w' then
            outSideWeight H P origin x y flip L (e.symm (o, b, (fun _ => b, fun _ _ => b))).1
              (e.symm (o, b, (fun _ => b, fun _ _ => b))).2
          else 0) * H.transP a b := by
    intro a w' b
    unfold marginal
    rw [Fintype.sum_equiv e _
      (fun t => if ((e.symm t).1 x, W' (e.symm t), (e.symm t).1 y) = (a, w', b)
        then walkLabelLaw H P origin flip L (e.symm t) else 0)
      (fun ω => by simp)]
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [Fintype.sum_prod_type]
    let ref : (I → Fin n) × LabelTuple P n := e.symm (o, b, (fun _ => b, fun _ _ => b))
    have hout_eq : ∀ (vy : Fin n) (inp : InType),
        (e.symm (o, vy, inp)).1 x = o.1 ⟨x, hx_Out⟩ ∧
        W' (e.symm (o, vy, inp)) = W' ref ∧
        (e.symm (o, vy, inp)).1 y = vy ∧
        outSideWeight H P origin x y flip L (e.symm (o, vy, inp)).1 (e.symm (o, vy, inp)).2 =
          outSideWeight H P origin x y flip L ref.1 ref.2 := by
      intro vy inp
      have hagree : ∀ z ∈ Out, (e.symm (o, vy, inp)).1 z = ref.1 z ∧
          (e.symm (o, vy, inp)).2 z = ref.2 z := fun z hz => by simp [ref, e, hz]
      have hynotO : y ∉ Out := fun h => (Finset.mem_sdiff.mp h).2 hy_J
      refine ⟨by simp [e, hx_Out], hW'_out _ _ hagree, by simp [e, hynotO], ?_⟩
      unfold outSideWeight
      rw [(hagree x hx_Out).1]
      congr 1
      · congr 1
        refine Finset.prod_congr rfl fun z hz => ?_
        have hpO := parent_reroot_outside_downSubtree P hy hz
        rw [(hagree (P.parent x z) hpO).1, (hagree z (Finset.mem_erase.mp hz).2).1]
      · refine Finset.prod_congr rfl fun z hz => ?_
        rw [(hagree z hz).1, (hagree z hz).2]
    have hvy_collapse :
        ∑ vy : Fin n, ∑ inp : InType,
          (if ((e.symm (o, vy, inp)).1 x, W' (e.symm (o, vy, inp)), (e.symm (o, vy, inp)).1 y) = (a, w', b)
            then walkLabelLaw H P origin flip L (e.symm (o, vy, inp)) else 0) =
        if o.1 ⟨x, hx_Out⟩ = a ∧ W' ref = w' then
          outSideWeight H P origin x y flip L ref.1 ref.2 * H.transP a b *
            ∑ inp : InType, downSideWeight H P origin y flip L (e.symm (o, b, inp)).1 (e.symm (o, b, inp)).2
        else 0 := by
      have h1 : ∀ vy : Fin n,
          (∑ inp : InType,
            if ((e.symm (o, vy, inp)).1 x, W' (e.symm (o, vy, inp)), (e.symm (o, vy, inp)).1 y) = (a, w', b)
            then walkLabelLaw H P origin flip L (e.symm (o, vy, inp)) else 0) =
          if vy = b then
            if o.1 ⟨x, hx_Out⟩ = a ∧ W' ref = w' then
              outSideWeight H P origin x y flip L ref.1 ref.2 * H.transP a b *
                ∑ inp : InType, downSideWeight H P origin y flip L (e.symm (o, b, inp)).1 (e.symm (o, b, inp)).2
            else 0
          else 0 := by
        intro vy
        by_cases hvy : vy = b
        · subst hvy
          simp only [↓reduceIte]
          by_cases hcond : o.1 ⟨x, hx_Out⟩ = a ∧ W' ref = w'
          · simp only [hcond, and_self, ↓reduceIte, Finset.mul_sum]
            refine Finset.sum_congr rfl fun inp _ => ?_
            have ho := hout_eq vy inp
            have heq_t : ((e.symm (o, vy, inp)).1 x, W' (e.symm (o, vy, inp)), (e.symm (o, vy, inp)).1 y) = (a, w', vy) :=
              Prod.ext (ho.1.trans hcond.1) (Prod.ext (ho.2.1.trans hcond.2) ho.2.2.1)
            simp only [heq_t, ↓reduceIte]
            rw [walkLabelLaw_factor_downSubtree H P flip L hy, ho.2.2.2, ho.1, hcond.1, ho.2.2.1]
          · simp only [hcond, ↓reduceIte]
            refine Finset.sum_eq_zero fun inp _ => ?_
            have ho := hout_eq vy inp
            have hne_t : ((e.symm (o, vy, inp)).1 x, W' (e.symm (o, vy, inp)), (e.symm (o, vy, inp)).1 y) ≠ (a, w', vy) := by
              intro h; apply hcond
              exact ⟨ho.1.symm.trans (congrArg Prod.fst h), ho.2.1.symm.trans (congrArg (fun p => p.2.1) h)⟩
            simp [hne_t]
        · simp only [hvy, ↓reduceIte]
          refine Finset.sum_eq_zero fun inp _ => ?_
          have ho := hout_eq vy inp
          have hne_t : ((e.symm (o, vy, inp)).1 x, W' (e.symm (o, vy, inp)), (e.symm (o, vy, inp)).1 y) ≠ (a, w', b) := by
            intro h; exact hvy (ho.2.2.1.symm.trans (congrArg (fun p => p.2.2) h))
          simp [hne_t]
      simp_rw [h1]
      simp
    rw [hvy_collapse]
    split_ifs with hcond
    · have hout_nn : 0 ≤ outSideWeight H P origin x y flip L ref.1 ref.2 * H.transP a b :=
        mul_nonneg (mul_nonneg (mul_nonneg (H.nuClass_nonneg _ _)
          (Finset.prod_nonneg fun _ _ => H.transP_nonneg _ _))
          (Finset.prod_nonneg fun z _ => L.K_nonneg z _ _))
          (H.transP_nonneg a b)
      rcases lt_or_eq_of_le hout_nn with hpos | h0
      · have hnu_pos : 0 < H.nuClass (xor (P.isA x) flip) a := by
          by_contra hnot
          have hnu0 : H.nuClass (xor (P.isA x) flip) a = 0 :=
            le_antisymm (not_lt.mp hnot) (H.nuClass_nonneg _ _)
          have hrx : ref.1 x = a := by simp [ref, e, hx_Out, hcond.1]
          unfold outSideWeight at hpos
          rw [hrx, hnu0, zero_mul, zero_mul, zero_mul] at hpos
          exact lt_irrefl 0 hpos
        have hstep_pos : 0 < H.transP a b := by
          by_contra hnot
          have ht0 : H.transP a b = 0 := le_antisymm (not_lt.mp hnot) (H.transP_nonneg a b)
          rw [ht0, mul_zero] at hpos
          exact lt_irrefl 0 hpos
        have hadj := H.adj_of_transP_pos hstep_pos
        have hb_deg : 0 < H.degH b := H.degH_pos_of_adj (H.subH.symm.symm _ _ hadj)
        have ha_side := (H.degH_pos_of_nuClass_pos hnu_pos).2
        have hb_side : H.hostG.side b = xor (P.isA y) flip := by
          have hne_H := H.hostG.proper (H.subH_le hadj)
          have hne_P := P.proper hy_par.1
          rw [ha_side] at hne_H
          cases h1 : P.isA x <;> cases h2 : P.isA y <;> cases flip <;>
            cases h3 : H.hostG.side b <;> simp_all
        have hsum1 := sum_downSideWeight_eq_one H P origin y flip L hb_deg hb_side
        have hsum_eq :
            (∑ inp : InType, downSideWeight H P origin y flip L (e.symm (o, b, inp)).1 (e.symm (o, b, inp)).2) = 1 := by
          rw [Fintype.sum_prod_type]
          rw [← hsum1]
          refine Finset.sum_congr rfl fun xJ _ => Finset.sum_congr rfl fun fJ _ => ?_
          unfold downSideWeight
          congr 1
          · refine Finset.prod_congr rfl fun z hz => ?_
            have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
            have hzJ : z ∈ J := (Finset.mem_erase.mp hz).2
            have hznotO : z ∉ Out := fun h => (Finset.mem_sdiff.mp h).2 hzJ
            have hpJ := (parent_reroot_in_downSubtree P hy hz).2
            have hpnotO : P.parent origin z ∉ Out := fun h => (Finset.mem_sdiff.mp h).2 hpJ
            have he2 : (e.symm (o, b, (xJ, fJ))).1 z = xJ ⟨z, hz⟩ := by
              simp only [e, Equiv.coe_fn_symm_mk]
              rw [dite_eq_right hznotO, dite_eq_right hzy]
            by_cases hpy : P.parent origin z = y
            · have he1 : (e.symm (o, b, (xJ, fJ))).1 (P.parent origin z) = b := by
                simp only [e, Equiv.coe_fn_symm_mk]
                rw [dite_eq_right hpnotO, dite_eq_left hpy]
              rw [he1, he2, ite_eq_left hpy, dite_eq_left hz]
            · have hper : P.parent origin z ∈ J.erase y := Finset.mem_erase.mpr ⟨hpy, hpJ⟩
              have he1 : (e.symm (o, b, (xJ, fJ))).1 (P.parent origin z) = xJ ⟨P.parent origin z, hper⟩ := by
                simp only [e, Equiv.coe_fn_symm_mk]
                rw [dite_eq_right hpnotO, dite_eq_right hpy]
              rw [he1, he2, ite_eq_right hpy, dite_eq_left hper, dite_eq_left hz]
          · rw [Finset.prod_subtype J (p := fun z => z ∈ J) (fun _ => Iff.rfl)]
            refine Finset.prod_congr rfl fun z _ => ?_
            have hznotO : z.1 ∉ Out := fun h => (Finset.mem_sdiff.mp h).2 z.2
            have hf_eq : (e.symm (o, b, (xJ, fJ))).2 z.1 = fJ z := by
              simp only [e, Equiv.coe_fn_symm_mk]
              rw [dite_eq_right hznotO]
            by_cases hzy : z.1 = y
            · have hx_eq : (e.symm (o, b, (xJ, fJ))).1 z.1 = b := by
                simp only [e, Equiv.coe_fn_symm_mk]
                rw [dite_eq_right hznotO, dite_eq_left hzy]
              rw [hx_eq, hf_eq, ite_eq_left hzy]
            · have hzer : z.1 ∈ J.erase y := Finset.mem_erase.mpr ⟨hzy, z.2⟩
              have hx_eq : (e.symm (o, b, (xJ, fJ))).1 z.1 = xJ ⟨z.1, hzer⟩ := by
                simp only [e, Equiv.coe_fn_symm_mk]
                rw [dite_eq_right hznotO, dite_eq_right hzy]
              rw [hx_eq, hf_eq, ite_eq_right hzy, dite_eq_left hzer]
        rw [hsum_eq, mul_one]
      · rw [← h0, zero_mul]
    · rw [zero_mul]
  -- Now prove `IsOrdinaryStep`!
  intro a w' b
  have hmarg_XZ : marginal (walkLabelLaw H P origin flip L) (fun ω => (ω.1 x, W' ω)) (a, w') =
      ∑ b' : Fin n, marginal (walkLabelLaw H P origin flip L) (fun ω => (ω.1 x, W' ω, ω.1 y)) (a, w', b') := by
    rw [marginal_eq_prob, ← sum_prob_and_eq _ _ (fun ω => ω.1 y)]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [marginal_eq_prob]
    exact prob_congr (fun _ => rfl) fun ω => by simp [Prod.ext_iff, and_assoc]
  rw [hmarg_XZ]
  simp_rw [htriple]
  -- Notice the outer sum over `o : OutType` is INDEPENDENT of `b'`!
  let oSum : ℝ := ∑ o : OutType,
    if o.1 ⟨x, hx_Out⟩ = a ∧ W' (e.symm (o, a, (fun _ => a, fun _ _ => a))) = w' then
      outSideWeight H P origin x y flip L (e.symm (o, a, (fun _ => a, fun _ _ => a))).1
        (e.symm (o, a, (fun _ => a, fun _ _ => a))).2
    else 0
  have hindep : ∀ b' : Fin n,
      (∑ o : OutType,
        if o.1 ⟨x, hx_Out⟩ = a ∧ W' (e.symm (o, b', (fun _ => b', fun _ _ => b'))) = w' then
          outSideWeight H P origin x y flip L (e.symm (o, b', (fun _ => b', fun _ _ => b'))).1
            (e.symm (o, b', (fun _ => b', fun _ _ => b'))).2
        else 0) = oSum := by
    intro b'
    refine Finset.sum_congr rfl fun o _ => ?_
    have hagree : ∀ z ∈ Out,
        (e.symm (o, b', (fun _ => b', fun _ _ => b'))).1 z = (e.symm (o, a, (fun _ => a, fun _ _ => a))).1 z ∧
        (e.symm (o, b', (fun _ => b', fun _ _ => b'))).2 z = (e.symm (o, a, (fun _ => a, fun _ _ => a))).2 z :=
      fun z hz => by simp [e, hz]
    have hW_eq := hW'_out _ _ hagree
    have hout_eq :
        outSideWeight H P origin x y flip L (e.symm (o, b', (fun _ => b', fun _ _ => b'))).1
          (e.symm (o, b', (fun _ => b', fun _ _ => b'))).2 =
        outSideWeight H P origin x y flip L (e.symm (o, a, (fun _ => a, fun _ _ => a))).1
          (e.symm (o, a, (fun _ => a, fun _ _ => a))).2 := by
      unfold outSideWeight
      rw [(hagree x hx_Out).1]
      congr 1
      · congr 1
        refine Finset.prod_congr rfl fun z hz => ?_
        have hpO := parent_reroot_outside_downSubtree P hy hz
        rw [(hagree (P.parent x z) hpO).1, (hagree z (Finset.mem_erase.mp hz).2).1]
      · refine Finset.prod_congr rfl fun z hz => ?_
        rw [(hagree z hz).1, (hagree z hz).2]
    rw [hW_eq, hout_eq]
  simp_rw [hindep, ← Finset.mul_sum]
  by_cases ha_deg : 0 < H.degH a
  · rw [(H.transP_isProb_of_degH_pos ha_deg).2, mul_one]
  · have ht0 : ∀ b', H.transP a b' = 0 := fun b' => by
      by_contra hne
      have hpos := lt_of_le_of_ne (H.transP_nonneg a b') (Ne.symm hne)
      exact ha_deg (H.degH_pos_of_adj (H.adj_of_transP_pos hpos))
    simp [ht0]

/-- Single-side pointwise probability bound (`powers.tex`, Section 3.2, `eq:one`):
if `W'` depends only on `(X_{I \ J}, f_{I \ J})` and `n * θ(w', x_J y) ≤ C_post * S(x_J y)`,
then `Pr(W' = w', X_J = x_J, f_J = g_J) ≤ C_one * M^{-|J|} * p^{1 - w(J)} * S(x_J y) *
(∏_{z ∈ J} B_z(x_J z))⁻¹ * Pr(W' = w') * ∏_{z ∈ J} ρ_z(g_J z)`. -/
theorem one_side_pointwise_bound {I : Type*} [Fintype I] [DecidableEq I] {n q : ℕ}
    {β' : Type*}
    (H : PrunedHost n) (S : ScoreSystem H q) (P : ConnectedPiece I)
    {origin x y : I} (flip : Bool) (L : LabelScheme H P flip) (lam : ℝ)
    (hy : y ∈ P.children origin x)
    (W' : ((I → Fin n) × LabelTuple P n) → β')
    (hW'_out : ∀ ω₁ ω₂,
      (∀ z ∈ Finset.univ \ P.downSubtree origin y, ω₁.1 z = ω₂.1 z ∧ ω₁.2 z = ω₂.2 z) →
      W' ω₁ = W' ω₂)
    (w' : β')
    (xJ : ↥(P.downSubtree origin y) → Fin n)
    (fJ : ∀ z : P.downSubtree origin y, Fin (P.r z.1) → Fin n)
    {C_post : ℝ} (hC_post : 0 ≤ C_post)
    (hpost : (n : ℝ) * condLaw (walkLabelLaw H P origin flip L) (fun ω => ω.1 y) W' w'
      (xJ ⟨y, P.self_mem_downSubtree origin y⟩) ≤
      C_post * S.SScore (xJ ⟨y, P.self_mem_downSubtree origin y⟩)) :
    let J := P.downSubtree origin y
    let Y := xJ ⟨y, P.self_mem_downSubtree origin y⟩
    marginal (walkLabelLaw H P origin flip L)
      (fun ω => (W' ω, (fun z : J => ω.1 z.1), (fun z : J => ω.2 z.1))) (w', xJ, fJ) ≤
      (C_post * (H.c_lo⁻¹) ^ (J.card - 1) * L.C_lbl ^ J.card) *
        (H.M lam) ^ (-(J.card : ℝ)) * H.p ^ (1 - P.wSet lam J) *
        S.SScore Y * (∏ z : J, L.B z.1 (xJ z))⁻¹ *
        marginal (walkLabelLaw H P origin flip L) W' w' *
        ∏ z : J, L.rho z.1 (fJ z) := by
  classical
  intro J Y
  let Out := Finset.univ \ J
  have hy_par := (P.mem_children_iff origin x y).mp hy
  have hy_J : y ∈ J := P.self_mem_downSubtree origin y
  have hx_notJ : x ∉ J := by
    intro hxJ
    have hdesc := (P.mem_downSubtree_iff origin y x).mp hxJ
    unfold ConnectedPiece.IsDescendant at hdesc
    have hdy := hy_par.2; omega
  have hlaw_nn := walkLabelLaw_nonneg H P origin flip L
  have hrhs_nn : 0 ≤ (C_post * (H.c_lo⁻¹) ^ (J.card - 1) * L.C_lbl ^ J.card) *
      (H.M lam) ^ (-(J.card : ℝ)) * H.p ^ (1 - P.wSet lam J) *
      S.SScore Y * (∏ z : J, L.B z.1 (xJ z))⁻¹ *
      marginal (walkLabelLaw H P origin flip L) W' w' *
      ∏ z : J, L.rho z.1 (fJ z) := by
    have := H.c_lo_pos; have := L.C_lbl_pos; have := H.M_pos lam; have := H.p_pos
    have := S.SScore_nonneg Y
    have hB : 0 ≤ ∏ z : J, L.B z.1 (xJ z) := Finset.prod_nonneg fun z _ => (L.B_pos z.1 (xJ z)).le
    have hm := marginal_nonneg hlaw_nn W' w'
    have hr : 0 ≤ ∏ z : J, L.rho z.1 (fJ z) := Finset.prod_nonneg fun z _ => (L.rho_isProb z.1).1 (fJ z)
    positivity
  rcases lt_or_eq_of_le (marginal_nonneg hlaw_nn
    (fun ω => (W' ω, (fun z : J => ω.1 z.1), (fun z : J => ω.2 z.1))) (w', xJ, fJ)) with hpos | h0
  · -- Pick a witness `ω₀` in the support matching `(w', xJ, fJ)` to know host sides on `J`!
    have hex_wit : ∃ ω₀ : (I → Fin n) × LabelTuple P n,
        (W' ω₀, (fun z : J => ω₀.1 z.1), (fun z : J => ω₀.2 z.1)) = (w', xJ, fJ) ∧
        0 < walkLabelLaw H P origin flip L ω₀ := by
      by_contra hnone
      push Not at hnone
      have hsum0 : marginal (walkLabelLaw H P origin flip L)
          (fun ω => (W' ω, (fun z : J => ω.1 z.1), (fun z : J => ω.2 z.1))) (w', xJ, fJ) = 0 := by
        unfold marginal
        refine Finset.sum_eq_zero fun ω _ => ?_
        split_ifs with heq
        · exact le_antisymm (hnone ω heq) (hlaw_nn ω)
        · rfl
      linarith
    rcases hex_wit with ⟨ω₀, hω₀_eq, hω₀_pos⟩
    have hω₀_prop := walkLabelLaw_pos_properties H P origin flip L hω₀_pos
    have hxJ_side : ∀ z : J, H.hostG.side (xJ z) = xor (P.isA z.1) flip := by
      intro z
      have h1 : ω₀.1 z.1 = xJ z := congrFun (congrArg (fun p => p.2.1) hω₀_eq) z
      rw [← h1]
      exact (hω₀_prop.1 z.1).2
    -- Exact factorization of the marginal!
    let extX : I → Fin n := fun z => if hz : z ∈ J then xJ ⟨z, hz⟩ else ⟨0, H.n_pos⟩
    let extF : LabelTuple P n := fun z => if hz : z ∈ J then fJ ⟨z, hz⟩ else fun _ => ⟨0, H.n_pos⟩
    let sideVal : ℝ := downSideWeight H P origin y flip L extX extF
    have hmarg_fact :
        marginal (walkLabelLaw H P origin flip L)
          (fun ω => (W' ω, (fun z : J => ω.1 z.1), (fun z : J => ω.2 z.1))) (w', xJ, fJ) =
        marginal (walkLabelLaw H P origin flip L) W' w' *
          condLaw (walkLabelLaw H P origin flip L) (fun ω => ω.1 y) W' w' Y * sideVal := by
      have hWY : marginal (walkLabelLaw H P origin flip L) W' w' *
          condLaw (walkLabelLaw H P origin flip L) (fun ω => ω.1 y) W' w' Y =
          marginal (walkLabelLaw H P origin flip L) (fun ω => (W' ω, ω.1 y)) (w', Y) := by
        unfold condLaw
        rw [marginal_mul_condProb hlaw_nn (fun ω => ω.1 y = Y) W' w', marginal_eq_prob]
        exact prob_congr (fun _ => rfl) fun ω => by simp [and_comm]
      rw [hWY]
      -- Split both sides by `OutType × Fin n × InType`!
      let OutType := (Out → Fin n) × (∀ z : Out, Fin (P.r z.1) → Fin n)
      let InType := (↥(J.erase y) → Fin n) × (∀ z : J, Fin (P.r z.1) → Fin n)
      let e : ((I → Fin n) × LabelTuple P n) ≃ OutType × Fin n × InType := {
        toFun := fun ω =>
          ((fun z => ω.1 z.1, fun z => ω.2 z.1), ω.1 y, (fun z => ω.1 z.1, fun z => ω.2 z.1))
        invFun := fun t =>
          (fun z => if h1 : z ∈ Out then t.1.1 ⟨z, h1⟩
                    else if h2 : z = y then t.2.1
                    else t.2.2.1 ⟨z, Finset.mem_erase.mpr ⟨h2, by
                      by_contra hnot; exact h1 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hnot⟩)⟩⟩,
           fun z => if h1 : z ∈ Out then t.1.2 ⟨z, h1⟩
                    else t.2.2.2 ⟨z, by
                      by_contra hnot; exact h1 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hnot⟩)⟩)
        left_inv := fun ⟨v, f⟩ => by
          refine Prod.ext ?_ ?_
          · ext z
            by_cases h1 : z ∈ Out
            · simp [h1]
            · by_cases h2 : z = y
              · subst h2; simp [h1]
              · simp [h1, h2]
          · ext z i
            by_cases h1 : z ∈ Out
            · simp [h1]
            · simp [h1]
        right_inv := fun ⟨⟨vO, fO⟩, vy, ⟨vJ, fJ'⟩⟩ => by
          refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ (Prod.ext ?_ ?_))
          · ext ⟨z, hz⟩; simp [hz]
          · ext ⟨z, hz⟩ i; simp [hz]
          · have hynotO : y ∉ Out := fun h => (Finset.mem_sdiff.mp h).2 hy_J
            simp [hynotO]
          · ext ⟨z, hz⟩
            have hznotO : z ∉ Out := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_erase.mp hz).2
            simp [hznotO, (Finset.mem_erase.mp hz).1]
          · ext ⟨z, hz⟩ i
            have hznotO : z ∉ Out := fun h => (Finset.mem_sdiff.mp h).2 hz
            simp [hznotO]
      }
      let targetIn : InType := (fun z => xJ ⟨z.1, (Finset.mem_erase.mp z.2).2⟩, fJ)
      have hY_deg : 0 < H.degH Y := by
        have h1 : ω₀.1 y = Y := congrFun (congrArg (fun p => p.2.1) hω₀_eq) ⟨y, hy_J⟩
        rw [← h1]; exact (hω₀_prop.1 y).1
      have hY_side : H.hostG.side Y = xor (P.isA y) flip := hxJ_side ⟨y, hy_J⟩
      have hsum_in_one : ∀ o : OutType,
          ∑ inp : InType,
            downSideWeight H P origin y flip L (e.symm (o, Y, inp)).1 (e.symm (o, Y, inp)).2 = 1 := by
        intro o
        rw [Fintype.sum_prod_type]
        rw [← sum_downSideWeight_eq_one H P origin y flip L hY_deg hY_side]
        refine Finset.sum_congr rfl fun vJ _ => Finset.sum_congr rfl fun gJ _ => ?_
        unfold downSideWeight
        congr 1
        · refine Finset.prod_congr rfl fun z hz => ?_
          have hzy := (Finset.mem_erase.mp hz).1
          have hzJ := (Finset.mem_erase.mp hz).2
          have hznotO : z ∉ Out := fun h => (Finset.mem_sdiff.mp h).2 hzJ
          have hpJ := (parent_reroot_in_downSubtree P hy hz).2
          have hpnotO : P.parent origin z ∉ Out := fun h => (Finset.mem_sdiff.mp h).2 hpJ
          have he2 : (e.symm (o, Y, (vJ, gJ))).1 z = vJ ⟨z, hz⟩ := by
            simp only [e, Equiv.coe_fn_symm_mk]
            rw [dite_eq_right hznotO, dite_eq_right hzy]
          by_cases hpy : P.parent origin z = y
          · have he1 : (e.symm (o, Y, (vJ, gJ))).1 (P.parent origin z) = Y := by
              simp only [e, Equiv.coe_fn_symm_mk]
              rw [dite_eq_right hpnotO, dite_eq_left hpy]
            rw [he1, he2, ite_eq_left hpy, dite_eq_left hz]
          · have hper : P.parent origin z ∈ J.erase y := Finset.mem_erase.mpr ⟨hpy, hpJ⟩
            have he1 : (e.symm (o, Y, (vJ, gJ))).1 (P.parent origin z) = vJ ⟨P.parent origin z, hper⟩ := by
              simp only [e, Equiv.coe_fn_symm_mk]
              rw [dite_eq_right hpnotO, dite_eq_right hpy]
            rw [he1, he2, ite_eq_right hpy, dite_eq_left hper, dite_eq_left hz]
        · rw [Finset.prod_subtype J (p := fun z => z ∈ J) (fun _ => Iff.rfl)]
          refine Finset.prod_congr rfl fun z _ => ?_
          have hznotO : z.1 ∉ Out := fun h => (Finset.mem_sdiff.mp h).2 z.2
          have hf_eq : (e.symm (o, Y, (vJ, gJ))).2 z.1 = gJ z := by
            simp only [e, Equiv.coe_fn_symm_mk]
            rw [dite_eq_right hznotO]
          by_cases hzy : z.1 = y
          · have hx_eq : (e.symm (o, Y, (vJ, gJ))).1 z.1 = Y := by
              simp only [e, Equiv.coe_fn_symm_mk]
              rw [dite_eq_right hznotO, dite_eq_left hzy]
            rw [hx_eq, hf_eq, ite_eq_left hzy]
          · have hzer : z.1 ∈ J.erase y := Finset.mem_erase.mpr ⟨hzy, z.2⟩
            have hx_eq : (e.symm (o, Y, (vJ, gJ))).1 z.1 = vJ ⟨z.1, hzer⟩ := by
              simp only [e, Equiv.coe_fn_symm_mk]
              rw [dite_eq_right hznotO, dite_eq_right hzy]
            rw [hx_eq, hf_eq, ite_eq_right hzy, dite_eq_left hzer]
      have hside_target : ∀ o : OutType,
          downSideWeight H P origin y flip L (e.symm (o, Y, targetIn)).1 (e.symm (o, Y, targetIn)).2 =
            sideVal := by
        intro o
        unfold sideVal downSideWeight
        congr 1
        · refine Finset.prod_congr rfl fun z hz => ?_
          have hzy := (Finset.mem_erase.mp hz).1
          have hzJ := (Finset.mem_erase.mp hz).2
          have hznotO : z ∉ Out := fun h => (Finset.mem_sdiff.mp h).2 hzJ
          have hpJ := (parent_reroot_in_downSubtree P hy hz).2
          have hpnotO : P.parent origin z ∉ Out := fun h => (Finset.mem_sdiff.mp h).2 hpJ
          have he2 : (e.symm (o, Y, targetIn)).1 z = extX z := by
            simp only [e, Equiv.coe_fn_symm_mk, targetIn, extX]
            rw [dite_eq_right hznotO, dite_eq_right hzy, dite_eq_left hzJ]
          by_cases hpy : P.parent origin z = y
          · have he1 : (e.symm (o, Y, targetIn)).1 (P.parent origin z) = extX (P.parent origin z) := by
              simp only [e, Equiv.coe_fn_symm_mk, extX]
              rw [dite_eq_right hpnotO, dite_eq_left hpy, dite_eq_left hpJ]
              simp only [Y, hpy]
            rw [he1, he2]
          · have he1 : (e.symm (o, Y, targetIn)).1 (P.parent origin z) = extX (P.parent origin z) := by
              simp only [e, Equiv.coe_fn_symm_mk, targetIn, extX]
              rw [dite_eq_right hpnotO, dite_eq_right hpy, dite_eq_left hpJ]
            rw [he1, he2]
        · refine Finset.prod_congr rfl fun z hz => ?_
          have hznotO : z ∉ Out := fun h => (Finset.mem_sdiff.mp h).2 hz
          have hf_eq : (e.symm (o, Y, targetIn)).2 z = extF z := by
            simp only [e, Equiv.coe_fn_symm_mk, targetIn, extF]
            rw [dite_eq_right hznotO, dite_eq_left hz]
          by_cases hzy : z = y
          · have hx_eq : (e.symm (o, Y, targetIn)).1 z = extX z := by
              simp only [e, Equiv.coe_fn_symm_mk, extX]
              rw [dite_eq_right hznotO, dite_eq_left hzy, dite_eq_left hz]
              simp only [Y, hzy]
            rw [hx_eq, hf_eq]
          · have hx_eq : (e.symm (o, Y, targetIn)).1 z = extX z := by
              simp only [e, Equiv.coe_fn_symm_mk, targetIn, extX]
              rw [dite_eq_right hznotO, dite_eq_right hzy, dite_eq_left hz]
            rw [hx_eq, hf_eq]
      -- Compute LHS and RHS over `OutType`
      unfold marginal
      rw [Fintype.sum_equiv e _
          (fun t => if (W' (e.symm t), (fun z : J => (e.symm t).1 z.1), (fun z : J => (e.symm t).2 z.1)) = (w', xJ, fJ)
            then walkLabelLaw H P origin flip L (e.symm t) else 0) (fun _ => by simp),
          Fintype.sum_equiv e _
          (fun t => if (W' (e.symm t), (e.symm t).1 y) = (w', Y)
            then walkLabelLaw H P origin flip L (e.symm t) else 0) (fun _ => by simp)]
      have hsplitL :
          (∑ t : OutType × Fin n × InType,
            if (W' (e.symm t), (fun z : J => (e.symm t).1 z.1), (fun z : J => (e.symm t).2 z.1)) = (w', xJ, fJ)
            then walkLabelLaw H P origin flip L (e.symm t) else 0) =
          ∑ o : OutType, ∑ vy : Fin n, ∑ inp : InType,
            if (W' (e.symm (o, vy, inp)), (fun z : J => (e.symm (o, vy, inp)).1 z.1), (fun z : J => (e.symm (o, vy, inp)).2 z.1)) = (w', xJ, fJ)
            then walkLabelLaw H P origin flip L (e.symm (o, vy, inp)) else 0 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun o _ => Fintype.sum_prod_type _
      have hsplitR :
          (∑ t : OutType × Fin n × InType,
            if (W' (e.symm t), (e.symm t).1 y) = (w', Y)
            then walkLabelLaw H P origin flip L (e.symm t) else 0) =
          ∑ o : OutType, ∑ vy : Fin n, ∑ inp : InType,
            if (W' (e.symm (o, vy, inp)), (e.symm (o, vy, inp)).1 y) = (w', Y)
            then walkLabelLaw H P origin flip L (e.symm (o, vy, inp)) else 0 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun o _ => Fintype.sum_prod_type _
      rw [hsplitL, hsplitR, Finset.sum_mul]
      refine Finset.sum_congr rfl fun o _ => ?_
      let ref := e.symm (o, Y, targetIn)
      have hout_invar : ∀ (vy : Fin n) (inp : InType),
          W' (e.symm (o, vy, inp)) = W' ref ∧
          (e.symm (o, vy, inp)).1 y = vy ∧
          (e.symm (o, vy, inp)).1 x = ref.1 x ∧
          outSideWeight H P origin x y flip L (e.symm (o, vy, inp)).1 (e.symm (o, vy, inp)).2 =
            outSideWeight H P origin x y flip L ref.1 ref.2 := by
        intro vy inp
        have hagree : ∀ z ∈ Out, (e.symm (o, vy, inp)).1 z = ref.1 z ∧
            (e.symm (o, vy, inp)).2 z = ref.2 z := fun z hz => by simp [ref, e, hz]
        have hx_Out : x ∈ Out := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx_notJ⟩
        have hynotO : y ∉ Out := fun h => (Finset.mem_sdiff.mp h).2 hy_J
        refine ⟨hW'_out _ _ hagree, by simp [e, hynotO], (hagree x hx_Out).1, ?_⟩
        unfold outSideWeight
        rw [(hagree x hx_Out).1]
        congr 1
        · congr 1
          refine Finset.prod_congr rfl fun z hz => ?_
          have hpO := parent_reroot_outside_downSubtree P hy hz
          rw [(hagree (P.parent x z) hpO).1, (hagree z (Finset.mem_erase.mp hz).2).1]
        · refine Finset.prod_congr rfl fun z hz => ?_
          rw [(hagree z hz).1, (hagree z hz).2]
      have hLHS_o :
          (∑ vy : Fin n, ∑ inp : InType,
            if (W' (e.symm (o, vy, inp)),
                (fun z : J => (e.symm (o, vy, inp)).1 z.1),
                (fun z : J => (e.symm (o, vy, inp)).2 z.1)) = (w', xJ, fJ)
            then walkLabelLaw H P origin flip L (e.symm (o, vy, inp)) else 0) =
          if W' ref = w' then
            outSideWeight H P origin x y flip L ref.1 ref.2 * H.transP (ref.1 x) Y * sideVal
          else 0 := by
        have hiff : ∀ vy inp,
            ((W' (e.symm (o, vy, inp)),
              (fun z : J => (e.symm (o, vy, inp)).1 z.1),
              (fun z : J => (e.symm (o, vy, inp)).2 z.1)) = (w', xJ, fJ)) ↔
            (W' ref = w' ∧ vy = Y ∧ inp = targetIn) := by
          intro vy inp
          have ho := hout_invar vy inp
          constructor
          · intro heq
            have h1 : W' ref = w' := ho.1.symm.trans (congrArg Prod.fst heq)
            have h2 : (fun z : J => (e.symm (o, vy, inp)).1 z.1) = xJ := congrArg (fun p => p.2.1) heq
            have h3 : (fun z : J => (e.symm (o, vy, inp)).2 z.1) = fJ := congrArg (fun p => p.2.2) heq
            have hvy : vy = Y := ho.2.1.symm.trans (congrFun h2 ⟨y, hy_J⟩)
            refine ⟨h1, hvy, Prod.ext ?_ ?_⟩
            · funext ⟨z, hz⟩
              have hzJ := (Finset.mem_erase.mp hz).2
              have hzy := (Finset.mem_erase.mp hz).1
              have hznotO : z ∉ Out := fun h => (Finset.mem_sdiff.mp h).2 hzJ
              have hzval := congrFun h2 ⟨z, hzJ⟩
              dsimp only [e, Equiv.coe_fn_symm_mk] at hzval
              simp only [hznotO, hzy, ↓reduceDIte] at hzval
              exact hzval
            · funext ⟨z, hz⟩
              have hznotO : z ∉ Out := fun h => (Finset.mem_sdiff.mp h).2 hz
              have hzval := congrFun h3 ⟨z, hz⟩
              dsimp only [e, Equiv.coe_fn_symm_mk] at hzval
              simp only [hznotO, ↓reduceDIte] at hzval
              exact hzval
          · rintro ⟨h1, rfl, rfl⟩
            refine Prod.ext (ho.1.trans h1) (Prod.ext ?_ ?_)
            · funext ⟨z, hz⟩
              have hznotO : z ∉ Out := fun h => (Finset.mem_sdiff.mp h).2 hz
              by_cases hzy : z = y
              · simp only [e, Equiv.coe_fn_symm_mk]
                rw [dite_eq_right hznotO, dite_eq_left hzy]
                simp only [Y, hzy]
              · simp only [e, Equiv.coe_fn_symm_mk, targetIn]
                rw [dite_eq_right hznotO, dite_eq_right hzy]
            · funext ⟨z, hz⟩
              have hznotO : z ∉ Out := fun h => (Finset.mem_sdiff.mp h).2 hz
              simp only [e, Equiv.coe_fn_symm_mk, targetIn]
              rw [dite_eq_right hznotO]
        have hstep : ∀ vy : Fin n,
            (∑ inp : InType,
              if (W' (e.symm (o, vy, inp)),
                  (fun z : J => (e.symm (o, vy, inp)).1 z.1),
                  (fun z : J => (e.symm (o, vy, inp)).2 z.1)) = (w', xJ, fJ)
              then walkLabelLaw H P origin flip L (e.symm (o, vy, inp)) else 0) =
            if vy = Y then
              if W' ref = w' then
                outSideWeight H P origin x y flip L ref.1 ref.2 * H.transP (ref.1 x) Y * sideVal
              else 0
            else 0 := by
          intro vy
          by_cases hvy : vy = Y
          · rw [hvy]
            simp only [↓reduceIte]
            by_cases hW : W' ref = w'
            · simp only [hW, ↓reduceIte]
              trans (∑ inp : InType, if inp = targetIn then
                  walkLabelLaw H P origin flip L (e.symm (o, Y, inp)) else 0)
              · refine Finset.sum_congr rfl fun inp _ => ?_
                by_cases hi : inp = targetIn
                · rw [ite_eq_left ((hiff Y inp).mpr ⟨hW, rfl, hi⟩), ite_eq_left hi]
                · have hne : ¬((W' (e.symm (o, Y, inp)),
                    (fun z : J => (e.symm (o, Y, inp)).1 z.1),
                    (fun z : J => (e.symm (o, Y, inp)).2 z.1)) = (w', xJ, fJ)) :=
                    fun h => hi ((hiff Y inp).mp h).2.2
                  rw [ite_eq_right hne, ite_eq_right hi]
              · rw [Finset.sum_ite_eq']
                simp only [Finset.mem_univ, ↓reduceIte]
                rw [walkLabelLaw_factor_downSubtree H P flip L hy,
                  (hout_invar Y targetIn).2.1, hside_target o]
            · simp only [hW, ↓reduceIte]
              refine Finset.sum_eq_zero fun inp _ => ?_
              have hne : ¬((W' (e.symm (o, Y, inp)),
                  (fun z : J => (e.symm (o, Y, inp)).1 z.1),
                  (fun z : J => (e.symm (o, Y, inp)).2 z.1)) = (w', xJ, fJ)) :=
                fun h => hW ((hiff Y inp).mp h).1
              simp [hne]
          · simp only [hvy, ↓reduceIte]
            refine Finset.sum_eq_zero fun inp _ => ?_
            have hne : ¬((W' (e.symm (o, vy, inp)),
                (fun z : J => (e.symm (o, vy, inp)).1 z.1),
                (fun z : J => (e.symm (o, vy, inp)).2 z.1)) = (w', xJ, fJ)) :=
              fun h => hvy ((hiff vy inp).mp h).2.1
            simp [hne]
        simp_rw [hstep]
        simp
      have hRHS_o :
          (∑ vy : Fin n, ∑ inp : InType,
            if (W' (e.symm (o, vy, inp)), (e.symm (o, vy, inp)).1 y) = (w', Y)
            then walkLabelLaw H P origin flip L (e.symm (o, vy, inp)) else 0) =
          if W' ref = w' then
            outSideWeight H P origin x y flip L ref.1 ref.2 * H.transP (ref.1 x) Y
          else 0 := by
        have hstep : ∀ vy : Fin n,
            (∑ inp : InType,
              if (W' (e.symm (o, vy, inp)), (e.symm (o, vy, inp)).1 y) = (w', Y)
              then walkLabelLaw H P origin flip L (e.symm (o, vy, inp)) else 0) =
            if vy = Y then
              if W' ref = w' then
                outSideWeight H P origin x y flip L ref.1 ref.2 * H.transP (ref.1 x) Y
              else 0
            else 0 := by
          intro vy
          by_cases hvy : vy = Y
          · rw [hvy]
            simp only [↓reduceIte]
            by_cases hW : W' ref = w'
            · simp only [hW, ↓reduceIte]
              have hterms : ∀ inp : InType,
                  (if (W' (e.symm (o, Y, inp)), (e.symm (o, Y, inp)).1 y) = (w', Y)
                    then walkLabelLaw H P origin flip L (e.symm (o, Y, inp)) else 0) =
                  outSideWeight H P origin x y flip L ref.1 ref.2 * H.transP (ref.1 x) Y *
                    downSideWeight H P origin y flip L (e.symm (o, Y, inp)).1 (e.symm (o, Y, inp)).2 := by
                intro inp
                have ho := hout_invar Y inp
                have heq : (W' (e.symm (o, Y, inp)), (e.symm (o, Y, inp)).1 y) = (w', Y) :=
                  Prod.ext (ho.1.trans hW) ho.2.1
                simp only [heq, ↓reduceIte]
                rw [walkLabelLaw_factor_downSubtree H P flip L hy, ho.2.2.2, ho.2.2.1, ho.2.1]
              simp_rw [hterms, ← Finset.mul_sum, hsum_in_one o, mul_one]
            · simp only [hW, ↓reduceIte]
              refine Finset.sum_eq_zero fun inp _ => ?_
              have ho := hout_invar Y inp
              have hne : (W' (e.symm (o, Y, inp)), (e.symm (o, Y, inp)).1 y) ≠ (w', Y) :=
                fun h => hW (ho.1.symm.trans (congrArg Prod.fst h))
              simp [hne]
          · simp only [hvy, ↓reduceIte]
            refine Finset.sum_eq_zero fun inp _ => ?_
            have ho := hout_invar vy inp
            have hne : (W' (e.symm (o, vy, inp)), (e.symm (o, vy, inp)).1 y) ≠ (w', Y) :=
              fun h => hvy (ho.2.1.symm.trans (congrArg Prod.snd h))
            simp [hne]
        simp_rw [hstep]
        simp
      rw [hLHS_o, hRHS_o]
      split_ifs <;> ring
    -- Bound `sideVal` and combine with `hpost`!
    rw [hmarg_fact]
    have hside_le : sideVal ≤
        ((H.c_lo⁻¹) ^ (J.card - 1) * L.C_lbl ^ J.card) *
          (((n : ℝ) ^ (J.card - 1))⁻¹ * (H.p ^ (J.card - 1 + ∑ z ∈ J, P.r z))⁻¹) *
          (∏ z : J, L.B z.1 (xJ z))⁻¹ * ∏ z : J, L.rho z.1 (fJ z) := by
      unfold sideVal downSideWeight
      have hsteps :
          (∏ z ∈ J.erase y, H.transP (extX (P.parent origin z)) (extX z)) ≤
          (H.c_lo⁻¹ * ((n : ℝ)⁻¹ * H.p⁻¹)) ^ (J.card - 1) := by
        have hcard : (J.erase y).card = J.card - 1 := Finset.card_erase_of_mem hy_J
        rw [← hcard, ← Finset.prod_const]
        exact prod_le_prod_nonneg (J.erase y) (fun z _ => H.transP_nonneg _ _)
          (fun z _ => transP_le_const_inv_n_mul_inv_p H _ _)
      have hlbl :
          (∏ z ∈ J, L.K z (extX z) (extF z)) ≤
          L.C_lbl ^ J.card * (H.p ^ (∑ z ∈ J, P.r z))⁻¹ *
            (∏ z : J, L.B z.1 (xJ z))⁻¹ * ∏ z : J, L.rho z.1 (fJ z) := by
        rw [Finset.prod_subtype J (p := fun z => z ∈ J) (fun _ => Iff.rfl)]
        calc ∏ z : J, L.K z.1 (extX z.1) (extF z.1)
            = ∏ z : J, L.K z.1 (xJ z) (fJ z) := by
                refine Finset.prod_congr rfl fun z _ => by simp [extX, extF, z.2]
          _ ≤ ∏ z : J, (L.C_lbl * (H.p ^ (P.r z.1))⁻¹ * L.rho z.1 (fJ z) / L.B z.1 (xJ z)) :=
                prod_le_prod_nonneg Finset.univ (fun z _ => L.K_nonneg z.1 (xJ z) (fJ z))
                  (fun z _ => L.K_bound z.1 (xJ z) (fJ z) (hxJ_side z))
          _ = (∏ _z : J, L.C_lbl) * (∏ z : J, (H.p ^ (P.r z.1))⁻¹) *
                (∏ z : J, L.rho z.1 (fJ z)) / (∏ z : J, L.B z.1 (xJ z)) := by
                simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib]
          _ = L.C_lbl ^ J.card * (H.p ^ (∑ z ∈ J, P.r z))⁻¹ *
                (∏ z : J, L.B z.1 (xJ z))⁻¹ * ∏ z : J, L.rho z.1 (fJ z) := by
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe,
                  Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum,
                  ← Finset.sum_subtype J (p := fun z => z ∈ J) (fun _ => Iff.rfl) (fun z => P.r z),
                  div_eq_mul_inv]
                ring
      have hmul := mul_le_mul hsteps hlbl
        (Finset.prod_nonneg fun z _ => L.K_nonneg z _ _)
        (by have := H.c_lo_pos; have := H.p_pos; positivity)
      refine le_trans hmul (le_of_eq ?_)
      have hp_comb : (H.p⁻¹) ^ (J.card - 1) * (H.p ^ (∑ z ∈ J, P.r z))⁻¹ =
          (H.p ^ (J.card - 1 + ∑ z ∈ J, P.r z))⁻¹ := by
        rw [inv_pow, ← mul_inv, ← pow_add]
      rw [mul_pow, mul_pow, inv_pow (n : ℝ)]
      calc (H.c_lo⁻¹ ^ (J.card - 1) * (((n : ℝ) ^ (J.card - 1))⁻¹ * H.p⁻¹ ^ (J.card - 1))) *
            (L.C_lbl ^ J.card * (H.p ^ (∑ z ∈ J, P.r z))⁻¹ * (∏ z : J, L.B z.1 (xJ z))⁻¹ *
              ∏ z : J, L.rho z.1 (fJ z))
          = (H.c_lo⁻¹ ^ (J.card - 1) * L.C_lbl ^ J.card) *
              (((n : ℝ) ^ (J.card - 1))⁻¹ * (H.p⁻¹ ^ (J.card - 1) * (H.p ^ (∑ z ∈ J, P.r z))⁻¹)) *
              (∏ z : J, L.B z.1 (xJ z))⁻¹ * ∏ z : J, L.rho z.1 (fJ z) := by ring
        _ = (H.c_lo⁻¹ ^ (J.card - 1) * L.C_lbl ^ J.card) *
              (((n : ℝ) ^ (J.card - 1))⁻¹ * (H.p ^ (J.card - 1 + ∑ z ∈ J, P.r z))⁻¹) *
              (∏ z : J, L.B z.1 (xJ z))⁻¹ * ∏ z : J, L.rho z.1 (fJ z) := by rw [hp_comb]
    have hθ_le : condLaw (walkLabelLaw H P origin flip L) (fun ω => ω.1 y) W' w' Y ≤
        C_post * (n : ℝ)⁻¹ * S.SScore Y := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr H.n_pos
      have h1 := mul_le_mul_of_nonneg_left hpost (inv_nonneg.mpr hn_pos.le)
      rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul] at h1
      linarith
    have hmul_all :
        marginal (walkLabelLaw H P origin flip L) W' w' *
          condLaw (walkLabelLaw H P origin flip L) (fun ω => ω.1 y) W' w' Y * sideVal ≤
        marginal (walkLabelLaw H P origin flip L) W' w' *
          (C_post * (n : ℝ)⁻¹ * S.SScore Y) *
          (((H.c_lo⁻¹) ^ (J.card - 1) * L.C_lbl ^ J.card) *
            (((n : ℝ) ^ (J.card - 1))⁻¹ * (H.p ^ (J.card - 1 + ∑ z ∈ J, P.r z))⁻¹) *
            (∏ z : J, L.B z.1 (xJ z))⁻¹ * ∏ z : J, L.rho z.1 (fJ z)) := by
      have h1 := mul_le_mul_of_nonneg_left hθ_le (marginal_nonneg hlaw_nn W' w')
      have hside_nn : 0 ≤ sideVal :=
        mul_nonneg (Finset.prod_nonneg fun _ _ => H.transP_nonneg _ _)
          (Finset.prod_nonneg fun z _ => L.K_nonneg z _ _)
      have h2_nn : 0 ≤ marginal (walkLabelLaw H P origin flip L) W' w' *
          (C_post * (n : ℝ)⁻¹ * S.SScore Y) :=
        mul_nonneg (marginal_nonneg hlaw_nn W' w')
          (mul_nonneg (mul_nonneg hC_post (inv_nonneg.mpr (Nat.cast_nonneg n))) (S.SScore_nonneg Y))
      exact mul_le_mul h1 hside_le hside_nn h2_nn
    refine le_trans hmul_all (le_of_eq ?_)
    have hJ_pos : 1 ≤ J.card := Finset.card_pos.mpr ⟨y, hy_J⟩
    have hn_pow : (n : ℝ)⁻¹ * ((n : ℝ) ^ (J.card - 1))⁻¹ = ((n : ℝ) ^ J.card)⁻¹ := by
      rw [← mul_inv, ← pow_succ', Nat.sub_add_cancel hJ_pos]
    have hscale := inv_n_pow_mul_inv_p_pow_eq_M_rpow H P lam J ⟨y, hy_J⟩
    calc marginal (walkLabelLaw H P origin flip L) W' w' * (C_post * (n : ℝ)⁻¹ * S.SScore Y) *
          (((H.c_lo⁻¹) ^ (J.card - 1) * L.C_lbl ^ J.card) *
            (((n : ℝ) ^ (J.card - 1))⁻¹ * (H.p ^ (J.card - 1 + ∑ z ∈ J, P.r z))⁻¹) *
            (∏ z : J, L.B z.1 (xJ z))⁻¹ * ∏ z : J, L.rho z.1 (fJ z))
        = (C_post * (H.c_lo⁻¹) ^ (J.card - 1) * L.C_lbl ^ J.card) *
          (((n : ℝ)⁻¹ * ((n : ℝ) ^ (J.card - 1))⁻¹) * (H.p ^ (J.card - 1 + ∑ z ∈ J, P.r z))⁻¹) *
          S.SScore Y * (∏ z : J, L.B z.1 (xJ z))⁻¹ *
          marginal (walkLabelLaw H P origin flip L) W' w' * ∏ z : J, L.rho z.1 (fJ z) := by ring
      _ = (C_post * (H.c_lo⁻¹) ^ (J.card - 1) * L.C_lbl ^ J.card) *
          (((n : ℝ) ^ J.card)⁻¹ * (H.p ^ (J.card - 1 + ∑ z ∈ J, P.r z))⁻¹) *
          S.SScore Y * (∏ z : J, L.B z.1 (xJ z))⁻¹ *
          marginal (walkLabelLaw H P origin flip L) W' w' * ∏ z : J, L.rho z.1 (fJ z) := by rw [hn_pow]
      _ = (C_post * (H.c_lo⁻¹) ^ (J.card - 1) * L.C_lbl ^ J.card) *
          (H.M lam) ^ (-(J.card : ℝ)) * H.p ^ (1 - P.wSet lam J) *
          S.SScore Y * (∏ z : J, L.B z.1 (xJ z))⁻¹ *
          marginal (walkLabelLaw H P origin flip L) W' w' * ∏ z : J, L.rho z.1 (fJ z) := by
          rw [hscale]; ring
  · rw [← h0]; exact hrhs_nn

/-- Any downward subtree `downSubtree origin y` is a connected subset of `I`. -/
lemma downSubtree_isConnectedSub {I : Type*} [Fintype I] [DecidableEq I]
    (P : ConnectedPiece I) (origin y : I) :
    P.IsConnectedSub (P.downSubtree origin y) := by
  let J := P.downSubtree origin y
  refine ⟨P.downSubtree_nonempty origin y, ?_⟩
  have : Nonempty (J : Set I) := ⟨⟨y, P.self_mem_downSubtree origin y⟩⟩
  have hreach_y : ∀ z : J, (P.tree.induce (J : Set I)).Reachable ⟨y, P.self_mem_downSubtree origin y⟩ z := by
    suffices h : ∀ d : ℕ, ∀ z : J, P.tree.dist y z.1 = d →
        (P.tree.induce (J : Set I)).Reachable ⟨y, P.self_mem_downSubtree origin y⟩ z by
      intro z; exact h (P.tree.dist y z.1) z rfl
    intro d
    induction d with
    | zero =>
      intro ⟨z, hz⟩ hd
      have hzy : z = y := ((P.dist_eq_zero_iff y z).mp hd).symm
      subst hzy; exact SimpleGraph.Reachable.refl _
    | succ d ih =>
      intro ⟨z, hz⟩ hd
      have hzy : z ≠ y := by intro h; subst h; rw [SimpleGraph.dist_self] at hd; omega
      have hzo : z ≠ origin := by
        intro h
        have hdesc := (P.mem_downSubtree_iff origin y z).mp hz
        rw [h] at hdesc
        unfold ConnectedPiece.IsDescendant at hdesc
        rw [SimpleGraph.dist_self] at hdesc
        have hoy0 : P.tree.dist origin y = 0 := by omega
        have hyo : y = origin := ((P.dist_eq_zero_iff origin y).mp hoy0).symm
        exact hzy (h.trans hyo.symm)
      have hp_par := P.isParent_parent origin hzo
      have hpJ : P.parent origin z ∈ J := by
        by_contra hpnot
        exact hzy (eq_root_of_adj_mem_downSubtree_notMem P origin y z (P.parent origin z) hz hpnot
          (P.tree.symm.symm _ _ hp_par.1))
      have hdp : P.tree.dist y (P.parent origin z) = d := by
        have h1 := (P.mem_downSubtree_iff origin y z).mp hz
        have h2 := (P.mem_downSubtree_iff origin y (P.parent origin z)).mp hpJ
        unfold ConnectedPiece.IsDescendant at h1 h2
        dsimp only at hd
        have h3 := hp_par.2; omega
      exact (ih ⟨P.parent origin z, hpJ⟩ hdp).trans
        (SimpleGraph.Adj.reachable (show (P.tree.induce (J : Set I)).Adj
          ⟨P.parent origin z, hpJ⟩ ⟨z, hz⟩ from hp_par.1))
  exact ⟨fun a b => (hreach_y a).symm.trans (hreach_y b)⟩

/-- Single-side contradiction (`powers.tex`, Section 3.2, `eq:one`):
if a wholly predicted downward side `J = downSubtree origin y` hangs off a diffuse fork `x`,
and on the retained positive event `E` we have `S(Y) ≤ ∏_{z ∈ J} B_z(X_z)`, then `False`. -/
theorem contradiction_of_one_side_dom {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ → ℕ} {q : ℕ}
    (H : ∀ k, PrunedHost (n k)) (S : ∀ k, ScoreSystem (H k) q)
    (P : ConnectedPiece I) {origin x y : I} (flip : Bool)
    (L : ∀ k, LabelScheme (H k) P flip) {lam : ℝ}
    (hbal : P.SatisfiesBal lam)
    (hy : y ∈ P.children origin x)
    {c_lo_min C_lbl_max : ℝ} (hc_lo_min : 0 < c_lo_min)
    (hc_lo : ∀ k, c_lo_min ≤ (H k).c_lo)
    (hC_lbl : ∀ k, (L k).C_lbl ≤ C_lbl_max)
    (hp1 : ∀ k, (H k).p ≤ 1)
    (hM_top : Tendsto (fun k => (H k).M lam) atTop atTop)
    (E : ∀ k, ((I → Fin (n k)) × LabelTuple P (n k)) → Prop)
    (hE : PositiveEvent (walkLabelProbSeq H P origin flip L) E)
    (g : ∀ k, LabelTuple P (n k) → I → Fin (n k))
    (hpred : ∀ k ω, E k ω → ∀ z ∈ P.downSubtree origin y, ω.1 z = g k ω.2 z)
    (hdiff_x : IsDiffuse (walkLabelProbSeq H P origin flip L) E
      (fun _ ω => ω.1 x) (fun _ ω => ω.2))
    (hdom : ∀ k ω, E k ω → (S k).SScore (ω.1 y) ≤ ∏ z ∈ P.downSubtree origin y, (L k).B z (ω.1 z)) :
    False := by
  classical
  let J := P.downSubtree origin y
  let Out := Finset.univ \ J
  let PSeq := walkLabelProbSeq H P origin flip L
  let W' : ∀ k, ((I → Fin (n k)) × LabelTuple P (n k)) → (∀ z : Out, Fin (P.r z.1) → Fin (n k)) :=
    fun _ ω z => ω.2 z.1
  have hW'_out : ∀ k ω₁ ω₂,
      (∀ z ∈ Out, ω₁.1 z = ω₂.1 z ∧ ω₁.2 z = ω₂.2 z) → W' k ω₁ = W' k ω₂ := by
    intro _ ω₁ ω₂ h
    funext z
    exact (h z.1 z.2).2
  have hstep : ∀ k, IsOrdinaryStep (H k) (PSeq.law k) (fun ω => ω.1 x) (W' k) (fun ω => ω.1 y) :=
    fun k => isOrdinaryStep_downSubtree_first (H k) P flip (L k) hy (W' k) (hW'_out k)
  have hdiff_ZY : IsDiffuse PSeq E (fun k ω => ω.1 x) (fun k ω => (W' k ω, ω.1 y)) := by
    refine hdiff_x.of_factor fun k => ?_
    refine ⟨fun f => (fun z : Out => f z.1, g k f y), fun ω hω => ?_⟩
    exact Prod.ext rfl (hpred k ω hω y (P.self_mem_downSubtree origin y))
  have hpost := lemma_posterior H S hc_lo_min hc_lo PSeq E
    (fun k ω => ω.1 x) W' (fun k ω => ω.1 y) hstep hdiff_ZY
  rcases hE with ⟨ε, hε, hE_ge⟩
  obtain ⟨C_post, hC_post, k₁, hk₁⟩ := hpost (ε / 2) (by linarith)
  have hCl_pos : 0 < C_lbl_max := lt_of_lt_of_le (L 0).C_lbl_pos (hC_lbl 0)
  let C_tot : ℝ := C_post * (c_lo_min⁻¹) ^ (J.card - 1) * C_lbl_max ^ J.card
  have hC_tot_pos : 0 < C_tot := by dsimp only [C_tot]; positivity
  have hJ_card_ge1 : (1 : ℝ) ≤ (J.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (P.downSubtree_nonempty origin y)
  rw [Filter.tendsto_atTop_atTop] at hM_top
  obtain ⟨k₂, hk₂⟩ := hM_top (max 1 (4 * C_tot / ε))
  let k := max k₁ k₂
  have hk_ge1 : k₁ ≤ k := le_max_left _ _
  have hk_ge2 : k₂ ≤ k := le_max_right _ _
  let E_good : PSeq.Ω k → Prop := fun ω =>
    E k ω ∧ (n k : ℝ) * condLaw (PSeq.law k) (fun a => a.1 y) (W' k) (W' k ω) (ω.1 y) ≤
      C_post * (S k).SScore (ω.1 y)
  have hE_good_ge : ε / 2 ≤ prob (PSeq.law k) E_good := by
    have hloss := hk₁ k hk_ge1
    have hadd := prob_add_prob_and_not (PSeq.law k) (E k)
      (fun ω => (n k : ℝ) * condLaw (PSeq.law k) (fun a => a.1 y) (W' k) (W' k ω) (ω.1 y) ≤
        C_post * (S k).SScore (ω.1 y))
    have hge := hE_ge k
    linarith
  -- Bound `prob (PSeq.law k) E_good` by summing `one_side_pointwise_bound` over `(w', fJ)`!
  let combineF : (∀ z : Out, Fin (P.r z.1) → Fin (n k)) →
      (∀ z : J, Fin (P.r z.1) → Fin (n k)) → LabelTuple P (n k) :=
    fun w' fJ z => if hz : z ∈ J then fJ ⟨z, hz⟩
      else w' ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz⟩⟩
  have hw_le : P.wSet lam J ≤ 1 := hbal J (downSubtree_isConnectedSub P origin y)
  have hp_rpow_le : (H k).p ^ (1 - P.wSet lam J) ≤ 1 :=
    Real.rpow_le_one (H k).p_pos.le (hp1 k) (by linarith)
  have hE_good_le : prob (PSeq.law k) E_good ≤
      C_tot * ((H k).M lam) ^ (-(J.card : ℝ)) := by
    let pairOf : PSeq.Ω k → (∀ z : Out, Fin (P.r z.1) → Fin (n k)) ×
        (∀ z : J, Fin (P.r z.1) → Fin (n k)) :=
      fun ω => (W' k ω, fun z => ω.2 z.1)
    rw [← sum_prob_and_eq (PSeq.law k) E_good pairOf, Fintype.sum_prod_type]
    have hper : ∀ w' : (∀ z : Out, Fin (P.r z.1) → Fin (n k)),
        ∀ fJ : (∀ z : J, Fin (P.r z.1) → Fin (n k)),
        prob (PSeq.law k) (fun ω => E_good ω ∧ pairOf ω = (w', fJ)) ≤
          C_tot * ((H k).M lam) ^ (-(J.card : ℝ)) *
            marginal (PSeq.law k) (W' k) w' * ∏ z : J, (L k).rho z.1 (fJ z) := by
      intro w' fJ
      let f_full := combineF w' fJ
      let xJ : J → Fin (n k) := fun z => g k f_full z.1
      by_cases hex : ∃ ω : PSeq.Ω k, E_good ω ∧ pairOf ω = (w', fJ)
      · rcases hex with ⟨ω₀, hω₀g, hω₀p⟩
        have hf_eq : ω₀.2 = f_full := by
          funext z
          by_cases hz : z ∈ J
          · have h1 := congrFun (congrArg Prod.snd hω₀p) ⟨z, hz⟩
            dsimp only [f_full, combineF]
            simp only [hz, ↓reduceDIte]
            exact h1
          · have h1 := congrFun (congrArg Prod.fst hω₀p) ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz⟩⟩
            dsimp only [f_full, combineF]
            simp only [hz, ↓reduceDIte]
            exact h1
        have hxJ_eq : ∀ z : J, ω₀.1 z.1 = xJ z := fun z => by
          rw [hpred k ω₀ hω₀g.1 z.1 z.2, hf_eq]
        have hY_eq : ω₀.1 y = xJ ⟨y, P.self_mem_downSubtree origin y⟩ :=
          hxJ_eq ⟨y, P.self_mem_downSubtree origin y⟩
        have hW'_eq : W' k ω₀ = w' := congrArg Prod.fst hω₀p
        have hpost0 : (n k : ℝ) * condLaw (PSeq.law k) (fun a => a.1 y) (W' k) w'
            (xJ ⟨y, P.self_mem_downSubtree origin y⟩) ≤
            C_post * (S k).SScore (xJ ⟨y, P.self_mem_downSubtree origin y⟩) := by
          have := hω₀g.2
          rwa [hW'_eq, hY_eq] at this
        have hdom0 : (S k).SScore (xJ ⟨y, P.self_mem_downSubtree origin y⟩) ≤
            ∏ z : J, (L k).B z.1 (xJ z) := by
          have h1 := hdom k ω₀ hω₀g.1
          rw [hY_eq, Finset.prod_subtype J (p := fun z => z ∈ J) (fun _ => Iff.rfl)] at h1
          exact le_trans h1 (le_of_eq (Finset.prod_congr rfl fun z _ => by rw [hxJ_eq z]))
        have hsub_ev : prob (PSeq.law k) (fun ω => E_good ω ∧ pairOf ω = (w', fJ)) ≤
            marginal (PSeq.law k)
              (fun ω => (W' k ω, (fun z : J => ω.1 z.1), (fun z : J => ω.2 z.1))) (w', xJ, fJ) := by
          rw [marginal_eq_prob]
          refine prob_mono (PSeq.isProb k).1 ?_
          rintro ω ⟨hEg, hpair⟩
          have hfω : ω.2 = f_full := by
            funext z
            by_cases hz : z ∈ J
            · have h1 := congrFun (congrArg Prod.snd hpair) ⟨z, hz⟩
              dsimp only [f_full, combineF]
              simp only [hz, ↓reduceDIte]
              exact h1
            · have h1 := congrFun (congrArg Prod.fst hpair) ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz⟩⟩
              dsimp only [f_full, combineF]
              simp only [hz, ↓reduceDIte]
              exact h1
          have h1 : W' k ω = w' := congrArg Prod.fst hpair
          have h2 : (fun z : J => ω.2 z.1) = fJ := congrArg Prod.snd hpair
          refine Prod.ext h1 (Prod.ext ?_ h2)
          funext z
          rw [hpred k ω hEg.1 z.1 z.2, hfω]
        have hpt := one_side_pointwise_bound (H k) (S k) P flip (L k) lam hy (W' k) (hW'_out k)
          w' xJ fJ hC_post.le hpost0
        have hSB_le1 : (S k).SScore (xJ ⟨y, P.self_mem_downSubtree origin y⟩) *
            (∏ z : J, (L k).B z.1 (xJ z))⁻¹ ≤ 1 := by
          have hB_pos : 0 < ∏ z : J, (L k).B z.1 (xJ z) :=
            Finset.prod_pos fun z _ => (L k).B_pos z.1 (xJ z)
          rw [← div_eq_mul_inv, div_le_one hB_pos]
          exact hdom0
        have hCk_le : C_post * ((H k).c_lo⁻¹) ^ (J.card - 1) * (L k).C_lbl ^ J.card ≤ C_tot := by
          dsimp only [C_tot]
          have h1 : ((H k).c_lo⁻¹) ^ (J.card - 1) ≤ (c_lo_min⁻¹) ^ (J.card - 1) :=
            pow_le_pow_left₀ (inv_nonneg.mpr (H k).c_lo_pos.le) (inv_anti₀ hc_lo_min (hc_lo k)) _
          have h2 : (L k).C_lbl ^ J.card ≤ C_lbl_max ^ J.card :=
            pow_le_pow_left₀ (L k).C_lbl_pos.le (hC_lbl k) _
          have h12 := mul_le_mul_of_nonneg_left h1 hC_post.le
          exact mul_le_mul h12 h2 (by have := (L k).C_lbl_pos; positivity) (by positivity)
        have hM_nn : 0 ≤ ((H k).M lam) ^ (-(J.card : ℝ)) := Real.rpow_nonneg ((H k).M_pos lam).le _
        have hm_nn : 0 ≤ marginal (PSeq.law k) (W' k) w' := marginal_nonneg (PSeq.isProb k).1 _ _
        have hrho_nn : 0 ≤ ∏ z : J, (L k).rho z.1 (fJ z) :=
          Finset.prod_nonneg fun z _ => ((L k).rho_isProb z.1).1 (fJ z)
        calc prob (PSeq.law k) (fun ω => E_good ω ∧ pairOf ω = (w', fJ))
            ≤ (C_post * ((H k).c_lo⁻¹) ^ (J.card - 1) * (L k).C_lbl ^ J.card) *
                ((H k).M lam) ^ (-(J.card : ℝ)) * (H k).p ^ (1 - P.wSet lam J) *
                (S k).SScore (xJ ⟨y, P.self_mem_downSubtree origin y⟩) *
                (∏ z : J, (L k).B z.1 (xJ z))⁻¹ *
                marginal (PSeq.law k) (W' k) w' * ∏ z : J, (L k).rho z.1 (fJ z) :=
              le_trans hsub_ev hpt
          _ = (C_post * ((H k).c_lo⁻¹) ^ (J.card - 1) * (L k).C_lbl ^ J.card) *
                ((H k).M lam) ^ (-(J.card : ℝ)) * (H k).p ^ (1 - P.wSet lam J) *
                ((S k).SScore (xJ ⟨y, P.self_mem_downSubtree origin y⟩) *
                  (∏ z : J, (L k).B z.1 (xJ z))⁻¹) *
                (marginal (PSeq.law k) (W' k) w' * ∏ z : J, (L k).rho z.1 (fJ z)) := by ring
          _ ≤ C_tot * ((H k).M lam) ^ (-(J.card : ℝ)) * 1 * 1 *
                (marginal (PSeq.law k) (W' k) w' * ∏ z : J, (L k).rho z.1 (fJ z)) := by
              have h1 : (C_post * ((H k).c_lo⁻¹) ^ (J.card - 1) * (L k).C_lbl ^ J.card) *
                  ((H k).M lam) ^ (-(J.card : ℝ)) * (H k).p ^ (1 - P.wSet lam J) ≤
                  C_tot * ((H k).M lam) ^ (-(J.card : ℝ)) * 1 := by
                refine mul_le_mul (mul_le_mul_of_nonneg_right hCk_le hM_nn) hp_rpow_le
                  (Real.rpow_nonneg (H k).p_pos.le _) (mul_nonneg hC_tot_pos.le hM_nn)
              have h2 : (C_post * ((H k).c_lo⁻¹) ^ (J.card - 1) * (L k).C_lbl ^ J.card) *
                  ((H k).M lam) ^ (-(J.card : ℝ)) * (H k).p ^ (1 - P.wSet lam J) *
                  ((S k).SScore (xJ ⟨y, P.self_mem_downSubtree origin y⟩) *
                    (∏ z : J, (L k).B z.1 (xJ z))⁻¹) ≤
                  C_tot * ((H k).M lam) ^ (-(J.card : ℝ)) * 1 * 1 :=
                mul_le_mul h1 hSB_le1
                  (mul_nonneg ((S k).SScore_nonneg _) (inv_nonneg.mpr (Finset.prod_nonneg fun z _ => ((L k).B_pos z.1 _).le)))
                  (by positivity)
              exact mul_le_mul_of_nonneg_right h2 (mul_nonneg hm_nn hrho_nn)
          _ = C_tot * ((H k).M lam) ^ (-(J.card : ℝ)) *
                marginal (PSeq.law k) (W' k) w' * ∏ z : J, (L k).rho z.1 (fJ z) := by ring
      · have hzero : prob (PSeq.law k) (fun ω => E_good ω ∧ pairOf ω = (w', fJ)) = 0 := by
          unfold prob
          refine Finset.sum_eq_zero fun ω _ => ?_
          split_ifs with h
          · exact False.elim (hex ⟨ω, h⟩)
          · rfl
        rw [hzero]
        have hM_nn : 0 ≤ ((H k).M lam) ^ (-(J.card : ℝ)) := Real.rpow_nonneg ((H k).M_pos lam).le _
        have hm_nn : 0 ≤ marginal (PSeq.law k) (W' k) w' := marginal_nonneg (PSeq.isProb k).1 _ _
        have hrho_nn : 0 ≤ ∏ z : J, (L k).rho z.1 (fJ z) :=
          Finset.prod_nonneg fun z _ => ((L k).rho_isProb z.1).1 (fJ z)
        positivity
    calc ∑ w' : (∀ z : Out, Fin (P.r z.1) → Fin (n k)),
          ∑ fJ : (∀ z : J, Fin (P.r z.1) → Fin (n k)),
            prob (PSeq.law k) (fun ω => E_good ω ∧ pairOf ω = (w', fJ))
        ≤ ∑ w' : (∀ z : Out, Fin (P.r z.1) → Fin (n k)),
            ∑ fJ : (∀ z : J, Fin (P.r z.1) → Fin (n k)),
              C_tot * ((H k).M lam) ^ (-(J.card : ℝ)) *
                marginal (PSeq.law k) (W' k) w' * ∏ z : J, (L k).rho z.1 (fJ z) :=
          Finset.sum_le_sum fun w' _ => Finset.sum_le_sum fun fJ _ => hper w' fJ
      _ = C_tot * ((H k).M lam) ^ (-(J.card : ℝ)) *
            (∑ w' : (∀ z : Out, Fin (P.r z.1) → Fin (n k)), marginal (PSeq.law k) (W' k) w') *
            (∑ fJ : (∀ z : J, Fin (P.r z.1) → Fin (n k)), ∏ z : J, (L k).rho z.1 (fJ z)) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          rw [← Finset.mul_sum]
      _ = C_tot * ((H k).M lam) ^ (-(J.card : ℝ)) := by
          rw [((PSeq.isProb k).marginal (W' k)).2, ← Fintype.prod_sum,
            Finset.prod_eq_one (fun z _ => ((L k).rho_isProb z.1).2), mul_one, mul_one]
  have hM_ge := hk₂ k hk_ge2
  have hM_ge1 : 1 ≤ (H k).M lam := le_trans (le_max_left _ _) hM_ge
  have hM_geC : 4 * C_tot / ε ≤ (H k).M lam := le_trans (le_max_right _ _) hM_ge
  have hM_pos : 0 < (H k).M lam := lt_of_lt_of_le zero_lt_one hM_ge1
  have hpow_le : ((H k).M lam) ^ (-(J.card : ℝ)) ≤ ((H k).M lam)⁻¹ := by
    rw [Real.rpow_neg hM_pos.le]
    refine inv_anti₀ hM_pos ?_
    calc (H k).M lam = ((H k).M lam) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ ((H k).M lam) ^ (J.card : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hM_ge1 hJ_card_ge1
  have hle_quarter : C_tot * ((H k).M lam)⁻¹ ≤ ε / 4 := by
    have h1 : 4 * C_tot ≤ ε * (H k).M lam := (div_le_iff₀' hε).mp hM_geC
    rw [← div_eq_mul_inv, div_le_iff₀ hM_pos]
    linarith
  have hfinal := le_trans hE_good_ge (le_trans hE_good_le
    (le_trans (mul_le_mul_of_nonneg_left hpow_le hC_tot_pos.le) hle_quarter))
  linarith

/-! ## Section 4: Two-Step Monotonicity, Edge Ordering (`eq:ordered`), and `q = 2` (§3.3) -/

/-- Exact marginal of `walkLaw` on an oriented tree edge `(a, b)`:
`Pr(X_a = va, X_b = vb) = ν_{b_a}(va) * P(va, vb)`. -/
theorem walkLaw_edge_marginal {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (H : PrunedHost n) (P : ConnectedPiece I) (origin : I) (flip : Bool)
    {a b : I} (hadj : P.tree.Adj a b) (va vb : Fin n) :
    marginal (H.walkLaw P origin flip) (fun x : I → Fin n => (x a, x b)) (va, vb) =
      H.nuClass (xor (P.isA a) flip) va * H.transP va vb := by
  classical
  have hreroot : H.walkLaw P origin flip = H.walkLaw P a flip :=
    funext fun x => H.walkLaw_reroot P origin a flip x
  rw [hreroot]
  have hab : a ≠ b := P.tree.ne_of_adj hadj
  let S : Finset I := {a, b}
  have hS : P.IsAncestorClosed a S := by
    refine ⟨Finset.mem_insert_self a {b}, fun z hz hza => ?_⟩
    rcases Finset.mem_insert.mp hz with rfl | hzb
    · exact False.elim (hza rfl)
    · have hzb' : z = b := Finset.mem_singleton.mp hzb
      rw [hzb', P.parent_of_adj_origin hadj]
      exact Finset.mem_insert_self a {b}
  let x₀ : ↥S → Fin n := fun z => if z.1 = a then va else vb
  have hmarg := H.marginal_walkLaw_ancestorClosed P a flip hS x₀
  have heq : marginal (H.walkLaw P a flip) (fun x : I → Fin n => (x a, x b)) (va, vb) =
      marginal (H.walkLaw P a flip) (fun x : I → Fin n => fun z : S => x z.1) x₀ := by
    unfold marginal
    refine Finset.sum_congr rfl fun x _ => ?_
    have hiff : (x a, x b) = (va, vb) ↔ (fun z : S => x z.1) = x₀ := by
      constructor
      · intro h
        funext ⟨z, hz⟩
        rcases Finset.mem_insert.mp hz with rfl | hzb
        · simp only [x₀, ↓reduceIte]
          exact congrArg Prod.fst h
        · have hzb' : z = b := Finset.mem_singleton.mp hzb
          subst hzb'
          simp only [x₀, hab.symm, ↓reduceIte]
          exact congrArg Prod.snd h
      · intro h
        have ha1 := congrFun h ⟨a, Finset.mem_insert_self a {b}⟩
        have hb1 := congrFun h ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩
        simp only [x₀, ↓reduceIte, hab.symm] at ha1 hb1
        exact Prod.ext ha1 hb1
    by_cases h1 : (x a, x b) = (va, vb)
    · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
    · rw [ite_eq_right h1, ite_eq_right (mt hiff.mpr h1)]
  rw [heq, hmarg]
  unfold PrunedHost.partialWalkWeight
  have herase : S.erase a = {b} := by
    ext z
    simp only [S, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl⟩
      · exact False.elim (hne rfl)
      · rfl
    · rintro rfl; exact ⟨hab.symm, Or.inr rfl⟩
  rw [herase, Finset.prod_singleton, P.parent_of_adj_origin hadj]
  have haS : a ∈ S := Finset.mem_insert_self a {b}
  have hbS : b ∈ S := Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  simp [x₀, haS, hbS, hab.symm]

/-- Exact marginal of `walkLaw` on a 2-star `(x, u₁, u₂)` with distinct neighbours `u₁, u₂` of `x`. -/
theorem walkLaw_two_star_marginal {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (H : PrunedHost n) (P : ConnectedPiece I) (origin : I) (flip : Bool)
    {x u₁ u₂ : I} (h1 : P.tree.Adj x u₁) (h2 : P.tree.Adj x u₂) (hne : u₁ ≠ u₂)
    (a b₁ b₂ : Fin n) :
    marginal (H.walkLaw P origin flip) (fun v : I → Fin n => (v x, v u₁, v u₂)) (a, b₁, b₂) =
      H.nuClass (xor (P.isA x) flip) a * H.transP a b₁ * H.transP a b₂ := by
  classical
  have hreroot : H.walkLaw P origin flip = H.walkLaw P x flip :=
    funext fun v => H.walkLaw_reroot P origin x flip v
  rw [hreroot]
  have hx1 : x ≠ u₁ := P.tree.ne_of_adj h1
  have hx2 : x ≠ u₂ := P.tree.ne_of_adj h2
  let S : Finset I := {x, u₁, u₂}
  have hS : P.IsAncestorClosed x S := by
    refine ⟨Finset.mem_insert_self x _, fun z hz hzx => ?_⟩
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact False.elim (hzx rfl)
    · rcases Finset.mem_insert.mp hz' with rfl | hz''
      · rw [P.parent_of_adj_origin h1]; exact Finset.mem_insert_self x _
      · have heq : z = u₂ := Finset.mem_singleton.mp hz''
        rw [heq, P.parent_of_adj_origin h2]; exact Finset.mem_insert_self x _
  let x₀ : ↥S → Fin n := fun z => if z.1 = x then a else if z.1 = u₁ then b₁ else b₂
  have hmarg := H.marginal_walkLaw_ancestorClosed P x flip hS x₀
  have hxS : x ∈ S := Finset.mem_insert_self x _
  have hu1S : u₁ ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self u₁ _)
  have hu2S : u₂ ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂))
  have heq : marginal (H.walkLaw P x flip) (fun v : I → Fin n => (v x, v u₁, v u₂)) (a, b₁, b₂) =
      marginal (H.walkLaw P x flip) (fun v : I → Fin n => fun z : S => v z.1) x₀ := by
    unfold marginal
    refine Finset.sum_congr rfl fun v _ => ?_
    have hiff : (v x, v u₁, v u₂) = (a, b₁, b₂) ↔ (fun z : S => v z.1) = x₀ := by
      constructor
      · intro h
        have ha : v x = a := congrArg Prod.fst h
        have hb1 : v u₁ = b₁ := congrArg (fun p => p.2.1) h
        have hb2 : v u₂ = b₂ := congrArg (fun p => p.2.2) h
        funext ⟨z, hz⟩
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · simp [x₀, ha]
        · rcases Finset.mem_insert.mp hz' with rfl | hz''
          · simp [x₀, hx1.symm, hb1]
          · have heqz : z = u₂ := Finset.mem_singleton.mp hz''
            subst heqz; simp [x₀, hx2.symm, hne.symm, hb2]
      · intro h
        have ha := congrFun h ⟨x, hxS⟩
        have hb1 := congrFun h ⟨u₁, hu1S⟩
        have hb2 := congrFun h ⟨u₂, hu2S⟩
        simp only [x₀, ↓reduceIte, hx1.symm, hx2.symm, hne.symm] at ha hb1 hb2
        exact Prod.ext ha (Prod.ext hb1 hb2)
    by_cases hcond : (v x, v u₁, v u₂) = (a, b₁, b₂)
    · rw [ite_eq_left hcond, ite_eq_left (hiff.mp hcond)]
    · rw [ite_eq_right hcond, ite_eq_right (mt hiff.mpr hcond)]
  rw [heq, hmarg]
  unfold PrunedHost.partialWalkWeight
  have herase : S.erase x = {u₁, u₂} := by
    ext z
    simp only [S, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hneq, rfl | rfl | rfl⟩
      · exact False.elim (hneq rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨hx1.symm, Or.inr (Or.inl rfl)⟩
      · exact ⟨hx2.symm, Or.inr (Or.inr rfl)⟩
  rw [herase, Finset.prod_pair hne, P.parent_of_adj_origin h1, P.parent_of_adj_origin h2]
  simp only [dite_eq_left hxS, dite_eq_left hu1S, dite_eq_left hu2S, x₀, ↓reduceIte,
    hx1.symm, hx2.symm, hne.symm, mul_assoc]

/-- Exact marginal of `(X_x, f_x, X_{u₁}, X_{u₂})` under `walkLabelLaw`. -/
theorem walkLabelLaw_two_star_marginal {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (H : PrunedHost n) (P : ConnectedPiece I) (origin : I) (flip : Bool)
    (L : LabelScheme H P flip)
    {x u₁ u₂ : I} (h1 : P.tree.Adj x u₁) (h2 : P.tree.Adj x u₂) (hne : u₁ ≠ u₂)
    (a : Fin n) (fx : Fin (P.r x) → Fin n) (b₁ b₂ : Fin n) :
    marginal (walkLabelLaw H P origin flip L)
      (fun ω => (ω.1 x, ω.2 x, ω.1 u₁, ω.1 u₂)) (a, fx, b₁, b₂) =
      H.nuClass (xor (P.isA x) flip) a * L.K x a fx * H.transP a b₁ * H.transP a b₂ := by
  classical
  let eF : LabelTuple P n ≃ (Fin (P.r x) → Fin n) × (∀ z : ↥(Finset.univ.erase x), Fin (P.r z.1) → Fin n) := {
    toFun := fun f => (f x, fun z => f z.1)
    invFun := fun p z => if hz : z = x then hz ▸ p.1 else p.2 ⟨z, Finset.mem_erase.mpr ⟨hz, Finset.mem_univ z⟩⟩
    left_inv := fun f => by
      funext z
      by_cases hz : z = x
      · subst hz; simp
      · simp [hz]
    right_inv := fun ⟨gx, grest⟩ => by
      refine Prod.ext ?_ ?_
      · simp
      · funext ⟨z, hz⟩
        have hzx : z ≠ x := (Finset.mem_erase.mp hz).1
        simp [hzx]
  }
  unfold marginal walkLabelLaw kernelBind
  rw [Fintype.sum_prod_type]
  have hrow : ∀ v : I → Fin n,
      (∑ f : LabelTuple P n,
        if (v x, f x, v u₁, v u₂) = (a, fx, b₁, b₂) then
          H.walkLaw P origin flip v * indepLabelLaw L.K v f
        else 0) =
      (if (v x, v u₁, v u₂) = (a, b₁, b₂) then H.walkLaw P origin flip v else 0) * L.K x a fx := by
    intro v
    by_cases hv : (v x, v u₁, v u₂) = (a, b₁, b₂)
    · rw [ite_eq_left hv]
      have hvx : v x = a := congrArg Prod.fst hv
      have hv1 : v u₁ = b₁ := congrArg (fun p => p.2.1) hv
      have hv2 : v u₂ = b₂ := congrArg (fun p => p.2.2) hv
      have heq_f : ∀ f : LabelTuple P n,
          (if (v x, f x, v u₁, v u₂) = (a, fx, b₁, b₂) then
            H.walkLaw P origin flip v * indepLabelLaw L.K v f
          else 0) =
          if f x = fx then H.walkLaw P origin flip v * indepLabelLaw L.K v f else 0 := by
        intro f
        by_cases hfx : f x = fx
        · have heq : (v x, f x, v u₁, v u₂) = (a, fx, b₁, b₂) :=
            Prod.ext hvx (Prod.ext hfx (Prod.ext hv1 hv2))
          rw [ite_eq_left heq, ite_eq_left hfx]
        · have hne' : (v x, f x, v u₁, v u₂) ≠ (a, fx, b₁, b₂) :=
            fun h => hfx (congrArg (fun p => p.2.1) h)
          rw [ite_eq_right hne', ite_eq_right hfx]
      simp_rw [heq_f]
      rw [Fintype.sum_equiv eF _
        (fun p => if p.1 = fx then H.walkLaw P origin flip v * indepLabelLaw L.K v (eF.symm p) else 0)
        (fun f => by rw [eF.symm_apply_apply f]; rfl)]
      rw [Fintype.sum_prod_type]
      have hcollapse :
          (∑ gx : Fin (P.r x) → Fin n, ∑ grest : (∀ z : ↥(Finset.univ.erase x), Fin (P.r z.1) → Fin n),
            if gx = fx then H.walkLaw P origin flip v * indepLabelLaw L.K v (eF.symm (gx, grest)) else 0) =
          H.walkLaw P origin flip v * L.K x a fx *
            ∑ grest : (∀ z : ↥(Finset.univ.erase x), Fin (P.r z.1) → Fin n),
              ∏ z : ↥(Finset.univ.erase x), L.K z.1 (v z.1) (grest z) := by
        have hstep : ∀ gx : Fin (P.r x) → Fin n,
            (∑ grest : (∀ z : ↥(Finset.univ.erase x), Fin (P.r z.1) → Fin n),
              if gx = fx then H.walkLaw P origin flip v * indepLabelLaw L.K v (eF.symm (gx, grest)) else 0) =
            if gx = fx then
              H.walkLaw P origin flip v * L.K x a fx *
                ∑ grest : (∀ z : ↥(Finset.univ.erase x), Fin (P.r z.1) → Fin n),
                  ∏ z : ↥(Finset.univ.erase x), L.K z.1 (v z.1) (grest z)
            else 0 := by
          intro gx
          by_cases hgx : gx = fx
          · subst hgx
            rw [ite_eq_left rfl, Finset.mul_sum]
            refine Finset.sum_congr rfl fun grest _ => ?_
            rw [ite_eq_left rfl]
            unfold indepLabelLaw
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x),
              Finset.prod_subtype (Finset.univ.erase x) (p := fun z => z ∈ Finset.univ.erase x)
                (fun _ => Iff.rfl)]
            have hfx_eq : eF.symm (gx, grest) x = gx := by simp [eF]
            have hrest_eq : ∀ z : ↥(Finset.univ.erase x), eF.symm (gx, grest) z.1 = grest z := by
              intro z
              have hzx : z.1 ≠ x := (Finset.mem_erase.mp z.2).1
              simp [eF, hzx]
            rw [hvx, hfx_eq, Finset.prod_congr rfl (fun z _ => by rw [hrest_eq z]), mul_assoc]
          · rw [ite_eq_right hgx]
            refine Finset.sum_eq_zero fun grest _ => ite_eq_right hgx
        simp_rw [hstep]
        rw [Finset.sum_ite_eq']
        exact ite_eq_left (Finset.mem_univ fx)
      rw [hcollapse]
      rcases lt_or_eq_of_le (H.walkLaw_nonneg P origin flip v) with hpos | h0
      · have hprop := (H.walkLaw_pos_properties P origin flip hpos).1
        rw [← Fintype.prod_sum,
          Finset.prod_eq_one (fun z _ => (L.K_isProb z.1 (v z.1) (hprop z.1).1 (hprop z.1).2).2),
          mul_one]
      · rw [← h0, zero_mul, zero_mul]
    · rw [ite_eq_right hv, zero_mul]
      refine Finset.sum_eq_zero fun f _ => ?_
      have hne' : (v x, f x, v u₁, v u₂) ≠ (a, fx, b₁, b₂) := by
        intro h
        have h1 : v x = a := congrArg Prod.fst h
        have h2 : v u₁ = b₁ := congrArg (fun p => p.2.2.1) h
        have h3 : v u₂ = b₂ := congrArg (fun p => p.2.2.2) h
        exact hv (Prod.ext h1 (Prod.ext h2 h3))
      exact ite_eq_right hne'
  simp_rw [hrow, ← Finset.sum_mul]
  have hEq_sum : (∑ i : I → Fin n, if (i x, i u₁, i u₂) = (a, b₁, b₂) then H.walkLaw P origin flip i else 0) =
      marginal (H.walkLaw P origin flip) (fun v => (v x, v u₁, v u₂)) (a, b₁, b₂) := by
    unfold marginal
    exact Finset.sum_congr rfl fun v _ => by split_ifs <;> rfl
  rw [hEq_sum, walkLaw_two_star_marginal H P origin flip h1 h2 hne a b₁ b₂]
  ring

/-- Exact marginal of `(X_x, f_x, X_{u₁})` under `walkLabelLaw`. -/
theorem walkLabelLaw_one_star_marginal {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (H : PrunedHost n) (P : ConnectedPiece I) (origin : I) (flip : Bool)
    (L : LabelScheme H P flip)
    {x u₁ : I} (h1 : P.tree.Adj x u₁)
    (a : Fin n) (fx : Fin (P.r x) → Fin n) (b₁ : Fin n) :
    marginal (walkLabelLaw H P origin flip L)
      (fun ω => (ω.1 x, ω.2 x, ω.1 u₁)) (a, fx, b₁) =
      H.nuClass (xor (P.isA x) flip) a * L.K x a fx * H.transP a b₁ := by
  classical
  let eF : LabelTuple P n ≃ (Fin (P.r x) → Fin n) × (∀ z : ↥(Finset.univ.erase x), Fin (P.r z.1) → Fin n) := {
    toFun := fun f => (f x, fun z => f z.1)
    invFun := fun p z => if hz : z = x then hz ▸ p.1 else p.2 ⟨z, Finset.mem_erase.mpr ⟨hz, Finset.mem_univ z⟩⟩
    left_inv := fun f => by
      funext z; by_cases hz : z = x
      · subst hz; simp
      · simp [hz]
    right_inv := fun ⟨gx, grest⟩ => by
      refine Prod.ext (by simp) ?_
      funext ⟨z, hz⟩; simp [(Finset.mem_erase.mp hz).1]
  }
  unfold marginal walkLabelLaw kernelBind
  rw [Fintype.sum_prod_type]
  have hrow : ∀ v : I → Fin n,
      (∑ f : LabelTuple P n,
        if (v x, f x, v u₁) = (a, fx, b₁) then
          H.walkLaw P origin flip v * indepLabelLaw L.K v f
        else 0) =
      (if (v x, v u₁) = (a, b₁) then H.walkLaw P origin flip v else 0) * L.K x a fx := by
    intro v
    by_cases hv : (v x, v u₁) = (a, b₁)
    · rw [ite_eq_left hv]
      have hvx : v x = a := congrArg Prod.fst hv
      have hv1 : v u₁ = b₁ := congrArg Prod.snd hv
      have heq_f : ∀ f : LabelTuple P n,
          (if (v x, f x, v u₁) = (a, fx, b₁) then
            H.walkLaw P origin flip v * indepLabelLaw L.K v f
          else 0) =
          if f x = fx then H.walkLaw P origin flip v * indepLabelLaw L.K v f else 0 := by
        intro f
        by_cases hfx : f x = fx
        · rw [ite_eq_left (Prod.ext hvx (Prod.ext hfx hv1)), ite_eq_left hfx]
        · have hne' : (v x, f x, v u₁) ≠ (a, fx, b₁) := fun h => hfx (congrArg (fun p => p.2.1) h)
          rw [ite_eq_right hne', ite_eq_right hfx]
      simp_rw [heq_f]
      rw [Fintype.sum_equiv eF _
        (fun p => if p.1 = fx then H.walkLaw P origin flip v * indepLabelLaw L.K v (eF.symm p) else 0)
        (fun f => by rw [eF.symm_apply_apply f]; rfl), Fintype.sum_prod_type]
      have hstep : ∀ gx : Fin (P.r x) → Fin n,
          (∑ grest : (∀ z : ↥(Finset.univ.erase x), Fin (P.r z.1) → Fin n),
            if gx = fx then H.walkLaw P origin flip v * indepLabelLaw L.K v (eF.symm (gx, grest)) else 0) =
          if gx = fx then
            H.walkLaw P origin flip v * L.K x a fx *
              ∑ grest : (∀ z : ↥(Finset.univ.erase x), Fin (P.r z.1) → Fin n),
                ∏ z : ↥(Finset.univ.erase x), L.K z.1 (v z.1) (grest z)
          else 0 := by
        intro gx
        by_cases hgx : gx = fx
        · subst hgx
          rw [ite_eq_left rfl, Finset.mul_sum]
          refine Finset.sum_congr rfl fun grest _ => ?_
          rw [ite_eq_left rfl]
          unfold indepLabelLaw
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x),
            Finset.prod_subtype (Finset.univ.erase x) (p := fun z => z ∈ Finset.univ.erase x)
              (fun _ => Iff.rfl)]
          have hfx_eq : eF.symm (gx, grest) x = gx := by simp [eF]
          have hrest_eq : ∀ z : ↥(Finset.univ.erase x), eF.symm (gx, grest) z.1 = grest z := by
            intro z; simp [eF, (Finset.mem_erase.mp z.2).1]
          rw [hvx, hfx_eq, Finset.prod_congr rfl (fun z _ => by rw [hrest_eq z]), mul_assoc]
        · rw [ite_eq_right hgx]
          refine Finset.sum_eq_zero fun grest _ => ite_eq_right hgx
      simp_rw [hstep]
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ fx)]
      rcases lt_or_eq_of_le (H.walkLaw_nonneg P origin flip v) with hpos | h0
      · have hprop := (H.walkLaw_pos_properties P origin flip hpos).1
        rw [← Fintype.prod_sum,
          Finset.prod_eq_one (fun z _ => (L.K_isProb z.1 (v z.1) (hprop z.1).1 (hprop z.1).2).2),
          mul_one]
      · rw [← h0, zero_mul, zero_mul]
    · rw [ite_eq_right hv, zero_mul]
      refine Finset.sum_eq_zero fun f _ => ?_
      have hne' : (v x, f x, v u₁) ≠ (a, fx, b₁) := by
        intro h
        have h1 : v x = a := congrArg Prod.fst h
        have h2 : v u₁ = b₁ := congrArg (fun p => p.2.2) h
        exact hv (Prod.ext h1 h2)
      exact ite_eq_right hne'
  simp_rw [hrow, ← Finset.sum_mul]
  have hEq_sum : (∑ i : I → Fin n, if (i x, i u₁) = (a, b₁) then H.walkLaw P origin flip i else 0) =
      marginal (H.walkLaw P origin flip) (fun v => (v x, v u₁)) (a, b₁) := by
    unfold marginal
    exact Finset.sum_congr rfl fun v _ => by split_ifs <;> rfl
  rw [hEq_sum, walkLaw_edge_marginal H P origin flip h1 a b₁]
  ring

/-! ### Children-Ordering Step Lemma (Shared by §3.3 Two-Step Monotonicity and §4 Lemma 6) -/

/-- Tree-exposure invariant for exposing all children of one vertex at a time:
`Done ⊆ S`, `S` is ancestor-closed, and `S = {origin} ∪ ⋃_{v ∈ Done} children(v)`. -/
def IsExposed {I : Type*} [Fintype I] [DecidableEq I]
    (P : ConnectedPiece I) (origin : I) (Done S : Finset I) : Prop :=
  P.IsAncestorClosed origin S ∧ Done ⊆ S ∧
    S = insert origin (Done.biUnion (fun v => P.children origin v))

lemma isExposed_empty {I : Type*} [Fintype I] [DecidableEq I]
    (P : ConnectedPiece I) (origin : I) :
    IsExposed P origin ∅ {origin} :=
  ⟨P.singleton_origin_isAncestorClosed origin, Finset.empty_subset _, by simp⟩

lemma exists_unexposed_mem {I : Type*} [Fintype I] [DecidableEq I]
    (P : ConnectedPiece I) (origin : I) {Done S : Finset I}
    (hexp : IsExposed P origin Done S) (hne : (Finset.univ \ Done).Nonempty) :
    ∃ v ∈ S, v ∉ Done := by
  classical
  obtain ⟨w, hw, hmin⟩ := Finset.exists_min_image (Finset.univ \ Done) (P.depth origin) hne
  have hwnotD : w ∉ Done := (Finset.mem_sdiff.mp hw).2
  by_cases hwo : w = origin
  · subst hwo; exact ⟨w, hexp.1.1, hwnotD⟩
  · have hpD : P.parent origin w ∈ Done := by
      by_contra hpnot
      have hle := hmin (P.parent origin w) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hpnot⟩)
      have hd := P.dist_parent_add_one origin hwo
      unfold ConnectedPiece.depth at hle
      omega
    have hwS : w ∈ S := by
      rw [hexp.2.2]
      refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨P.parent origin w, hpD, ?_⟩)
      exact (P.mem_children_iff origin (P.parent origin w) w).mpr (P.isParent_parent origin hwo)
    exact ⟨w, hwS, hwnotD⟩

lemma isExposed_insert {I : Type*} [Fintype I] [DecidableEq I]
    (P : ConnectedPiece I) (origin : I) {Done S : Finset I}
    (hexp : IsExposed P origin Done S) {v : I} (hvS : v ∈ S) (hvnotD : v ∉ Done) :
    Disjoint S (P.children origin v) ∧
      IsExposed P origin (insert v Done) (S ∪ P.children origin v) := by
  classical
  have hdisj : Disjoint S (P.children origin v) := by
    rw [Finset.disjoint_left]
    intro c hcS hcc
    have hcpar := (P.mem_children_iff origin v c).mp hcc
    have hco : c ≠ origin := by
      intro h
      have h2 := hcpar.2
      rw [h, SimpleGraph.dist_self] at h2
      omega
    rw [hexp.2.2] at hcS
    rcases Finset.mem_insert.mp hcS with rfl | hcb
    · exact hco rfl
    · rcases Finset.mem_biUnion.mp hcb with ⟨v', hv'D, hcv'⟩
      have hv'par := (P.mem_children_iff origin v' c).mp hcv'
      have heq : v = v' := by rw [P.eq_parent_of_isParent hcpar, P.eq_parent_of_isParent hv'par]
      exact hvnotD (heq ▸ hv'D)
  refine ⟨hdisj, ?_, ?_, ?_⟩
  · refine ⟨Finset.mem_union_left _ hexp.1.1, fun z hz hzo => ?_⟩
    rcases Finset.mem_union.mp hz with hzS | hzc
    · exact Finset.mem_union_left _ (hexp.1.2 z hzS hzo)
    · have hpar := (P.mem_children_iff origin v z).mp hzc
      rw [← P.eq_parent_of_isParent hpar]
      exact Finset.mem_union_left _ hvS
  · exact Finset.insert_subset (Finset.mem_union_left _ hvS)
      (Subset.trans hexp.2.1 Finset.subset_union_left)
  · rw [hexp.2.2, Finset.biUnion_insert]
    ext z
    simp only [Finset.mem_union, Finset.mem_insert]
    tauto

/-- Core tail-observation step for exposing all children `C` of `v ≠ origin` at once
(upper-tail version, `powers.tex`, Section 3.3 & Lemma 6):
if `E_S` depends only on `x|_S` and `Disjoint S C`, then requiring `val (x (parent v)) ≤ val (x c)`
for all `c ∈ C` retains probability at least `(Pr(E_S) / 2) ^ (|C| + 1)`. -/
theorem prob_walk_children_order_upper {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (H : PrunedHost n) (P : ConnectedPiece I) (origin : I) (flip : Bool)
    {S : Finset I} (hS : P.IsAncestorClosed origin S)
    {v : I} (hvS : v ∈ S) (hvo : v ≠ origin)
    (hdisj : Disjoint S (P.children origin v))
    (val : Fin n → ℝ) (E_S : (I → Fin n) → Prop)
    (hE_meas : ∀ x y : I → Fin n, (∀ z ∈ S, x z = y z) → (E_S x ↔ E_S y)) :
    let u := P.parent origin v
    let C := P.children origin v
    let η := prob (H.walkLaw P origin flip) E_S
    (η / 2) ^ (C.card + 1) ≤
      prob (H.walkLaw P origin flip) (fun x => E_S x ∧ ∀ c ∈ C, val (x u) ≤ val (x c)) := by
  classical
  intro u C η
  have huS : u ∈ S := hS.2 v hvS hvo
  have hwalk_prob := H.walkLaw_isProb P origin flip
  have hη_nn : 0 ≤ η := prob_nonneg hwalk_prob.1 E_S
  let S' := S ∪ C
  have hS' : P.IsAncestorClosed origin S' := by
    refine ⟨Finset.mem_union_left _ hS.1, fun z hz hzo => ?_⟩
    rcases Finset.mem_union.mp hz with hzS | hzc
    · exact Finset.mem_union_left _ (hS.2 z hzS hzo)
    · have hpar := (P.mem_children_iff origin v z).mp hzc
      rw [← P.eq_parent_of_isParent hpar]
      exact Finset.mem_union_left _ hvS
  have ho_notC : origin ∉ C := by
    intro hoC
    have hpar := ((P.mem_children_iff origin v origin).mp hoC).2
    rw [SimpleGraph.dist_self] at hpar
    omega
  have hS'_er : S'.erase origin = (S.erase origin) ∪ C := by
    ext z
    simp only [S', Finset.mem_erase, Finset.mem_union]
    constructor
    · rintro ⟨hzo, hzS | hzC⟩
      · exact Or.inl ⟨hzo, hzS⟩
      · exact Or.inr hzC
    · rintro (⟨hzo, hzS⟩ | hzC)
      · exact ⟨hzo, Or.inl hzS⟩
      · exact ⟨fun h => ho_notC (h ▸ hzC), Or.inr hzC⟩
  have hdisj_er : Disjoint (S.erase origin) C :=
    Finset.disjoint_of_subset_left (Finset.erase_subset origin S) hdisj
  -- Product factorization of `partialWalkWeight` on `S' = S ∪ C`.
  have hpw_split : ∀ x : I → Fin n,
      H.partialWalkWeight P origin flip S' x =
        H.partialWalkWeight P origin flip S x * ∏ c ∈ C, H.transP (x v) (x c) := by
    intro x
    unfold PrunedHost.partialWalkWeight
    rw [hS'_er, Finset.prod_union hdisj_er, mul_assoc]
    congr 2
    refine Finset.prod_congr rfl fun c hc => ?_
    rw [← P.eq_parent_of_isParent ((P.mem_children_iff origin v c).mp hc)]
  let extS : (↥S → Fin n) → (I → Fin n) := fun xS z => if hz : z ∈ S then xS ⟨z, hz⟩ else ⟨0, H.n_pos⟩
  let extS' : (↥S' → Fin n) → (I → Fin n) := fun xS' z => if hz : z ∈ S' then xS' ⟨z, hz⟩ else ⟨0, H.n_pos⟩
  let eSC : (↥S' → Fin n) ≃ (↥S → Fin n) × (↥C → Fin n) := {
    toFun := fun xS' =>
      (fun z => xS' ⟨z.1, Finset.mem_union_left _ z.2⟩,
       fun z => xS' ⟨z.1, Finset.mem_union_right _ z.2⟩)
    invFun := fun p z =>
      if h : z.1 ∈ S then p.1 ⟨z.1, h⟩
      else p.2 ⟨z.1, (Finset.mem_union.mp z.2).resolve_left h⟩
    left_inv := fun xS' => by
      funext ⟨z, hz⟩
      by_cases h : z ∈ S
      · simp [h]
      · simp [h]
    right_inv := fun ⟨xS, xC⟩ => by
      refine Prod.ext ?_ ?_
      · funext ⟨z, hz⟩; simp [hz]
      · funext ⟨z, hz⟩
        have hznotS : z ∉ S := Finset.disjoint_right.mp hdisj hz
        simp [hznotS]
  }
  -- Express `prob (E_S ∧ ∀ c ∈ C, val (x u) ≤ val (x c))` via `marginal_walkLaw_ancestorClosed`.
  have hprob_eq :
      prob (H.walkLaw P origin flip) (fun x => E_S x ∧ ∀ c ∈ C, val (x u) ≤ val (x c)) =
      ∑ xS : ↥S → Fin n,
        (if E_S (extS xS) then H.partialWalkWeight P origin flip S (extS xS) else 0) *
        (upperTail (H.transP (xS ⟨v, hvS⟩)) val (val (xS ⟨u, huS⟩))) ^ C.card := by
    let projS' : (I → Fin n) → (↥S' → Fin n) := fun x z => x z.1
    have hcomp : prob (H.walkLaw P origin flip) (fun x => E_S x ∧ ∀ c ∈ C, val (x u) ≤ val (x c)) =
        prob (marginal (H.walkLaw P origin flip) projS')
          (fun xS' => E_S (extS' xS') ∧ ∀ c : C, val (xS' ⟨u, Finset.mem_union_left _ huS⟩) ≤
            val (xS' ⟨c.1, Finset.mem_union_right _ c.2⟩)) := by
      rw [← prob_comp_eq_prob_marginal]
      refine prob_congr (fun _ => rfl) fun x => ?_
      have hagree : ∀ z ∈ S, x z = extS' (projS' x) z := fun z hz => by
        simp [extS', projS', S', hz]
      rw [hE_meas x (extS' (projS' x)) hagree]
      simp [projS']
    rw [hcomp]
    unfold prob
    dsimp only [projS']
    simp_rw [H.marginal_walkLaw_ancestorClosed P origin flip hS']
    rw [Fintype.sum_equiv eSC _
      (fun p => if E_S (extS' (eSC.symm p)) ∧
          ∀ c : C, val ((eSC.symm p) ⟨u, Finset.mem_union_left _ huS⟩) ≤
            val ((eSC.symm p) ⟨c.1, Finset.mem_union_right _ c.2⟩)
        then H.partialWalkWeight P origin flip S' (extS' (eSC.symm p)) else 0)
      (fun xS' => by rw [eSC.symm_apply_apply xS'])]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun xS _ => ?_
    have hrow : ∀ xC : ↥C → Fin n,
        (if E_S (extS' (eSC.symm (xS, xC))) ∧
            ∀ c : C, val ((eSC.symm (xS, xC)) ⟨u, Finset.mem_union_left _ huS⟩) ≤
              val ((eSC.symm (xS, xC)) ⟨c.1, Finset.mem_union_right _ c.2⟩)
          then H.partialWalkWeight P origin flip S' (extS' (eSC.symm (xS, xC))) else 0) =
        (if E_S (extS xS) then H.partialWalkWeight P origin flip S (extS xS) else 0) *
          ∏ c : C, (if val (xS ⟨u, huS⟩) ≤ val (xC c) then H.transP (xS ⟨v, hvS⟩) (xC c) else 0) := by
      intro xC
      have hagreeS : ∀ z ∈ S, extS' (eSC.symm (xS, xC)) z = extS xS z := fun z hz => by
        have hzS' : z ∈ S' := Finset.mem_union_left _ hz
        simp [extS', extS, eSC, hz, hzS']
      have hE_iff : E_S (extS' (eSC.symm (xS, xC))) ↔ E_S (extS xS) := hE_meas _ _ hagreeS
      have hu_val : (eSC.symm (xS, xC)) ⟨u, Finset.mem_union_left _ huS⟩ = xS ⟨u, huS⟩ := by
        simp [eSC, huS]
      have hv_val : extS' (eSC.symm (xS, xC)) v = xS ⟨v, hvS⟩ := by
        rw [hagreeS v hvS]; simp [extS, hvS]
      have hc_val : ∀ c : C, (eSC.symm (xS, xC)) ⟨c.1, Finset.mem_union_right _ c.2⟩ = xC c := by
        intro c
        have hcnotS : c.1 ∉ S := Finset.disjoint_right.mp hdisj c.2
        simp [eSC, hcnotS]
      have hc_ext : ∀ c : C, extS' (eSC.symm (xS, xC)) c.1 = xC c := by
        intro c
        have hcS' : c.1 ∈ S' := Finset.mem_union_right _ c.2
        have hcnotS : c.1 ∉ S := Finset.disjoint_right.mp hdisj c.2
        simp [extS', eSC, hcS', hcnotS]
      by_cases hE : E_S (extS xS)
      · rw [ite_eq_left hE]
        by_cases hall : ∀ c : C, val (xS ⟨u, huS⟩) ≤ val (xC c)
        · have hcond : E_S (extS' (eSC.symm (xS, xC))) ∧
              ∀ c : C, val ((eSC.symm (xS, xC)) ⟨u, Finset.mem_union_left _ huS⟩) ≤
                val ((eSC.symm (xS, xC)) ⟨c.1, Finset.mem_union_right _ c.2⟩) := by
            refine ⟨hE_iff.mpr hE, fun c => ?_⟩
            rw [hu_val, hc_val c]; exact hall c
          rw [ite_eq_left hcond, hpw_split,
            H.partialWalkWeight_congr P origin flip hS hagreeS,
            Finset.prod_subtype C (p := fun c => c ∈ C) (fun _ => Iff.rfl)]
          congr 1
          refine Finset.prod_congr rfl fun c _ => ?_
          rw [hv_val, hc_ext c, ite_eq_left (hall c)]
        · have hnot : ¬(E_S (extS' (eSC.symm (xS, xC))) ∧
              ∀ c : C, val ((eSC.symm (xS, xC)) ⟨u, Finset.mem_union_left _ huS⟩) ≤
                val ((eSC.symm (xS, xC)) ⟨c.1, Finset.mem_union_right _ c.2⟩)) := by
            rintro ⟨_, h2⟩; apply hall; intro c
            have := h2 c; rwa [hu_val, hc_val c] at this
          rw [ite_eq_right hnot]
          push Not at hall
          rcases hall with ⟨c₀, hc₀⟩
          have hprod0 : ∏ c : C, (if val (xS ⟨u, huS⟩) ≤ val (xC c) then H.transP (xS ⟨v, hvS⟩) (xC c) else 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ c₀) (ite_eq_right (not_le.mpr hc₀))
          rw [hprod0, mul_zero]
      · have hnot : ¬(E_S (extS' (eSC.symm (xS, xC))) ∧
            ∀ c : C, val ((eSC.symm (xS, xC)) ⟨u, Finset.mem_union_left _ huS⟩) ≤
              val ((eSC.symm (xS, xC)) ⟨c.1, Finset.mem_union_right _ c.2⟩)) :=
          fun h => hE (hE_iff.mp h.1)
        rw [ite_eq_right hnot, ite_eq_right hE, zero_mul]
    simp_rw [hrow, ← Finset.mul_sum]
    rw [← Fintype.prod_sum (fun (_ : C) (w : Fin n) =>
      if val (xS ⟨u, huS⟩) ≤ val w then H.transP (xS ⟨v, hvS⟩) w else 0)]
    congr 1
    have htail : ∀ _c : C,
        (∑ w : Fin n, if val (xS ⟨u, huS⟩) ≤ val w then H.transP (xS ⟨v, hvS⟩) w else 0) =
        upperTail (H.transP (xS ⟨v, hvS⟩)) val (val (xS ⟨u, huS⟩)) := fun _ => by
      unfold upperTail prob
      refine Finset.sum_congr rfl fun w _ => ?_
      split_ifs <;> rfl
    rw [Finset.prod_congr rfl fun c _ => htail c]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  -- Bound the bad-tail probability using `walkLaw_edge_marginal` + `tail_observation_upper`.
  let Bad : (I → Fin n) → Prop := fun x =>
    upperTail (H.transP (x v)) val (val (x u)) < η / 2
  have hBad_le : prob (H.walkLaw P origin flip) Bad ≤ η / 2 := by
    have hcomp : prob (H.walkLaw P origin flip) Bad =
        prob (marginal (H.walkLaw P origin flip) (fun x : I → Fin n => (x v, x u)))
          (fun p => upperTail (H.transP p.1) val (val p.2) < η / 2) :=
      prob_comp_eq_prob_marginal (H.walkLaw P origin flip) (fun x : I → Fin n => (x v, x u))
        (fun p => upperTail (H.transP p.1) val (val p.2) < η / 2)
    rw [hcomp]
    unfold prob
    rw [Fintype.sum_prod_type]
    have hadj_vu : P.tree.Adj v u := P.tree.symm.symm _ _ (P.parent_adj origin hvo)
    have hrow : ∀ a : Fin n,
        (∑ b : Fin n, if upperTail (H.transP a) val (val b) < η / 2 then
          marginal (H.walkLaw P origin flip) (fun x => (x v, x u)) (a, b) else 0) =
        H.nuClass (xor (P.isA v) flip) a *
          prob (H.transP a) (fun b => upperTail (H.transP a) val (val b) < η / 2) := by
      intro a
      unfold prob
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [walkLaw_edge_marginal H P origin flip hadj_vu a b]
      by_cases hb : upperTail (H.transP a) val (val b) < η / 2
      · rw [ite_eq_left hb, ite_eq_left hb]
      · rw [ite_eq_right hb, ite_eq_right hb, mul_zero]
    simp_rw [hrow]
    calc ∑ a : Fin n, H.nuClass (xor (P.isA v) flip) a *
            prob (H.transP a) (fun b => upperTail (H.transP a) val (val b) < η / 2)
        ≤ ∑ a : Fin n, H.nuClass (xor (P.isA v) flip) a * (η / 2) :=
          Finset.sum_le_sum fun a _ =>
            mul_le_mul_of_nonneg_left (tail_observation_upper val (H.transP_nonneg a) (by linarith))
              (H.nuClass_nonneg _ a)
      _ = (∑ a : Fin n, H.nuClass (xor (P.isA v) flip) a) * (η / 2) := by rw [← Finset.sum_mul]
      _ = η / 2 := by rw [(H.nuClass_isProb _).2, one_mul]
  -- Lower bound `prob (E_S ∧ ¬Bad)` and sum!
  have hgood_ge : η / 2 ≤ prob (H.walkLaw P origin flip) (fun x => E_S x ∧ ¬Bad x) := by
    have hadd := prob_add_prob_and_not (H.walkLaw P origin flip) E_S Bad
    have hle := prob_and_le_right hwalk_prob.1 E_S Bad
    linarith
  have hgood_eq :
      prob (H.walkLaw P origin flip) (fun x => E_S x ∧ ¬Bad x) =
      ∑ xS : ↥S → Fin n,
        if E_S (extS xS) ∧ ¬(upperTail (H.transP (xS ⟨v, hvS⟩)) val (val (xS ⟨u, huS⟩)) < η / 2)
        then H.partialWalkWeight P origin flip S (extS xS) else 0 := by
    let projS : (I → Fin n) → (↥S → Fin n) := fun x z => x z.1
    have hcomp : prob (H.walkLaw P origin flip) (fun x => E_S x ∧ ¬Bad x) =
        prob (marginal (H.walkLaw P origin flip) projS)
          (fun xS => E_S (extS xS) ∧ ¬(upperTail (H.transP (xS ⟨v, hvS⟩)) val (val (xS ⟨u, huS⟩)) < η / 2)) := by
      rw [← prob_comp_eq_prob_marginal]
      refine prob_congr (fun _ => rfl) fun x => ?_
      have hagree : ∀ z ∈ S, x z = extS (projS x) z := fun z hz => by simp [extS, projS, hz]
      rw [hE_meas x (extS (projS x)) hagree]
    rw [hcomp]
    unfold prob
    dsimp only [projS]
    simp_rw [H.marginal_walkLaw_ancestorClosed P origin flip hS]
    refine Finset.sum_congr rfl fun xS _ => ?_
    split_ifs <;> rfl
  rw [hprob_eq]
  calc (η / 2) ^ (C.card + 1)
      = (η / 2) * (η / 2) ^ C.card := by rw [pow_succ']
    _ ≤ prob (H.walkLaw P origin flip) (fun x => E_S x ∧ ¬Bad x) * (η / 2) ^ C.card :=
        mul_le_mul_of_nonneg_right hgood_ge (pow_nonneg (by linarith) C.card)
    _ = ∑ xS : ↥S → Fin n,
          (if E_S (extS xS) ∧ ¬(upperTail (H.transP (xS ⟨v, hvS⟩)) val (val (xS ⟨u, huS⟩)) < η / 2)
            then H.partialWalkWeight P origin flip S (extS xS) else 0) * (η / 2) ^ C.card := by
        rw [hgood_eq, Finset.sum_mul]
    _ ≤ ∑ xS : ↥S → Fin n,
          (if E_S (extS xS) then H.partialWalkWeight P origin flip S (extS xS) else 0) *
            (upperTail (H.transP (xS ⟨v, hvS⟩)) val (val (xS ⟨u, huS⟩))) ^ C.card := by
        refine Finset.sum_le_sum fun xS _ => ?_
        by_cases hE : E_S (extS xS)
        · rw [ite_eq_left hE]
          by_cases hB : upperTail (H.transP (xS ⟨v, hvS⟩)) val (val (xS ⟨u, huS⟩)) < η / 2
          · rw [ite_eq_right (fun h => h.2 hB), zero_mul]
            exact mul_nonneg (H.partialWalkWeight_nonneg _ _ _ _ _)
              (pow_nonneg (prob_nonneg (H.transP_nonneg _) _) _)
          · rw [ite_eq_left ⟨hE, hB⟩]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by linarith) (not_lt.mp hB) C.card)
              (H.partialWalkWeight_nonneg _ _ _ _ _)
        · rw [ite_eq_right (fun h => hE h.1), ite_eq_right hE, zero_mul, zero_mul]

/-- Lower-tail twin of `prob_walk_children_order_upper`: requiring `val (x c) ≤ val (x (parent v))`
for all `c ∈ C` retains probability at least `(Pr(E_S) / 2) ^ (|C| + 1)`. -/
theorem prob_walk_children_order_lower {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (H : PrunedHost n) (P : ConnectedPiece I) (origin : I) (flip : Bool)
    {S : Finset I} (hS : P.IsAncestorClosed origin S)
    {v : I} (hvS : v ∈ S) (hvo : v ≠ origin)
    (hdisj : Disjoint S (P.children origin v))
    (val : Fin n → ℝ) (E_S : (I → Fin n) → Prop)
    (hE_meas : ∀ x y : I → Fin n, (∀ z ∈ S, x z = y z) → (E_S x ↔ E_S y)) :
    let u := P.parent origin v
    let C := P.children origin v
    let η := prob (H.walkLaw P origin flip) E_S
    (η / 2) ^ (C.card + 1) ≤
      prob (H.walkLaw P origin flip) (fun x => E_S x ∧ ∀ c ∈ C, val (x c) ≤ val (x u)) := by
  have hup := prob_walk_children_order_upper H P origin flip hS hvS hvo hdisj
    (fun a => -val a) E_S hE_meas
  refine le_trans hup (le_of_eq (prob_congr (fun _ => rfl) fun x => ?_))
  simp [neg_le_neg_iff]

/-! ### Two-Step Score Monotonicity (`powers.tex`, Section 3.3) -/

/-- Two-step score monotonicity away from `origin`: every vertex at depth `≥ 2` has
`val (x (grandparent)) ≤ val (x z)`. -/
def TwoStepMono {I : Type*} [Fintype I] [DecidableEq I]
    (P : ConnectedPiece I) (origin : I) {n : ℕ} (val : Fin n → ℝ) (x : I → Fin n) : Prop :=
  ∀ z : I, z ≠ origin → P.parent origin z ≠ origin →
    val (x (P.parent origin (P.parent origin z))) ≤ val (x z)

/-- Explicit positive probability lower bound for `TwoStepMono`, depending only on `|I|`. -/
noncomputable def twoStepConst (m : ℕ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => (twoStepConst m k / 2) ^ (m + 1)

lemma twoStepConst_pos (m k : ℕ) : 0 < twoStepConst m k := by
  induction k with
  | zero => unfold twoStepConst; norm_num
  | succ k ih => unfold twoStepConst; positivity

lemma twoStepConst_le_one (m k : ℕ) : twoStepConst m k ≤ 1 := by
  induction k with
  | zero => unfold twoStepConst; norm_num
  | succ k ih =>
    unfold twoStepConst
    have hpos := twoStepConst_pos m k
    exact pow_le_one₀ (by linarith) (by linarith)

lemma one_le_prod_real {ι : Type*} (s : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  have h := prod_le_prod_nonneg s (f := fun _ => (1 : ℝ)) (g := f) (fun _ _ => zero_le_one) hf
  simpa using h

lemma twoStepConst_antitone_step (m k : ℕ) : twoStepConst m (k + 1) ≤ twoStepConst m k := by
  change (twoStepConst m k / 2) ^ (m + 1) ≤ twoStepConst m k
  have hpos := twoStepConst_pos m k
  have hle := twoStepConst_le_one m k
  calc (twoStepConst m k / 2) ^ (m + 1)
      ≤ (twoStepConst m k / 2) ^ 1 :=
        pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.succ_pos m)
    _ = twoStepConst m k / 2 := pow_one _
    _ ≤ twoStepConst m k := by linarith

/-- Restricting an event to the positive-probability support does not change its probability. -/
lemma prob_and_law_pos_eq {α : Type*} [Fintype α] {p : α → ℝ} (hp : ∀ a, 0 ≤ p a)
    (E : α → Prop) :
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

/-- Marginal of `walkLabelLaw` onto the walk coordinates `x : I → Fin n` is `H.walkLaw`. -/
theorem walkLabelLaw_marginal_walk {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (H : PrunedHost n) (P : ConnectedPiece I) (origin : I) (flip : Bool)
    (L : LabelScheme H P flip) :
    marginal (walkLabelLaw H P origin flip L) Prod.fst = H.walkLaw P origin flip := by
  classical
  funext x
  unfold marginal
  rw [Fintype.sum_prod_type]
  have hrow : ∀ v : I → Fin n,
      (∑ f : LabelTuple P n, if v = x then walkLabelLaw H P origin flip L (v, f) else 0) =
      if v = x then H.walkLaw P origin flip x else 0 := by
    intro v
    by_cases hv : v = x
    · subst hv
      simp only [↓reduceIte, walkLabelLaw, kernelBind]
      rw [← Finset.mul_sum]
      rcases lt_or_eq_of_le (H.walkLaw_nonneg P origin flip v) with hpos | h0
      · have hprop := (H.walkLaw_pos_properties P origin flip hpos).1
        have hind := indepLabelLaw_isProb (r := P.r) (K := L.K) (x := v)
          (fun z => L.K_isProb z (v z) (hprop z).1 (hprop z).2)
        rw [hind.2, mul_one]
      · rw [← h0, zero_mul]
    · simp [hv]
  trans (∑ v : I → Fin n, if v = x then H.walkLaw P origin flip x else 0)
  · refine Finset.sum_congr rfl fun v _ => ?_
    exact (Finset.sum_congr rfl fun f _ => by by_cases h : v = x <;> simp [h]).trans (hrow v)
  · rw [Finset.sum_eq_single x (fun v _ hv => ite_eq_right hv)
      (fun h => False.elim (h (Finset.mem_univ x))), ite_eq_left rfl]

/-- Finite-host positive lower bound for `TwoStepMono` (`powers.tex`, Section 3.3):
for ANY `H`, `P`, `origin`, `flip`, `val`, `Pr(TwoStepMono P origin val) ≥ twoStepConst |I| |I| > 0`. -/
theorem two_step_monotone_bound {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (H : PrunedHost n) (P : ConnectedPiece I) (origin : I) (flip : Bool)
    (val : Fin n → ℝ) :
    twoStepConst (Fintype.card I) (Fintype.card I) ≤
      prob (H.walkLaw P origin flip) (TwoStepMono P origin val) := by
  classical
  let m := Fintype.card I
  let MonoOn : Finset I → (I → Fin n) → Prop := fun S x =>
    ∀ z ∈ S, z ≠ origin → P.parent origin z ≠ origin →
      val (x (P.parent origin (P.parent origin z))) ≤ val (x z)
  have hwalk_prob := H.walkLaw_isProb P origin flip
  have hind : ∀ k : ℕ, k ≤ m →
      ∃ Done S : Finset I, IsExposed P origin Done S ∧ Done.card = k ∧
        twoStepConst m k ≤ prob (H.walkLaw P origin flip) (MonoOn S) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨∅, {origin}, isExposed_empty P origin, Finset.card_empty, ?_⟩
      have htrue : prob (H.walkLaw P origin flip) (MonoOn {origin}) = 1 := by
        rw [prob_congr (fun _ => rfl) (F := fun _ => True) (fun x => by
          constructor
          · intro _; trivial
          · intro _ z hz hzo; exact False.elim (hzo (Finset.mem_singleton.mp hz)))]
        rw [prob_true, hwalk_prob.2]
      rw [htrue]
      unfold twoStepConst
      exact le_rfl
    | succ k ih =>
      intro hk
      obtain ⟨Done, S, hexp, hcard, hbound⟩ := ih (Nat.le_of_succ_le hk)
      have hne : (Finset.univ \ Done).Nonempty := by
        rw [Finset.sdiff_nonempty]
        intro hsub
        have hle : m ≤ Done.card := by
          simpa [m, Finset.card_univ] using Finset.card_le_card hsub
        omega
      obtain ⟨v, hvS, hvnotD⟩ := exists_unexposed_mem P origin hexp hne
      obtain ⟨hdisj, hexp'⟩ := isExposed_insert P origin hexp hvS hvnotD
      let C := P.children origin v
      refine ⟨insert v Done, S ∪ C, hexp', by rw [Finset.card_insert_of_notMem hvnotD, hcard], ?_⟩
      by_cases hvo : v = origin
      · have hiff : ∀ x : I → Fin n, MonoOn (S ∪ C) x ↔ MonoOn S x := by
          intro x
          constructor
          · intro h z hzS; exact h z (Finset.mem_union_left _ hzS)
          · intro h z hzSC hzo hpzo
            rcases Finset.mem_union.mp hzSC with hzS | hzC
            · exact h z hzS hzo hpzo
            · have hpar : P.IsParent origin origin z := by
                have := (P.mem_children_iff origin v z).mp hzC
                rwa [hvo] at this
              exact False.elim (hpzo (P.eq_parent_of_isParent hpar).symm)
        rw [prob_congr (fun _ => rfl) hiff]
        exact le_trans (twoStepConst_antitone_step m k) hbound
      · have hmeas : ∀ x y : I → Fin n, (∀ z ∈ S, x z = y z) → (MonoOn S x ↔ MonoOn S y) := by
          intro x y hxy
          constructor <;> intro h z hzS hzo hpzo
          · have hp1S : P.parent origin z ∈ S := hexp.1.2 z hzS hzo
            have hp2S : P.parent origin (P.parent origin z) ∈ S := hexp.1.2 _ hp1S hpzo
            rw [← hxy _ hp2S, ← hxy _ hzS]
            exact h z hzS hzo hpzo
          · have hp1S : P.parent origin z ∈ S := hexp.1.2 z hzS hzo
            have hp2S : P.parent origin (P.parent origin z) ∈ S := hexp.1.2 _ hp1S hpzo
            rw [hxy _ hp2S, hxy _ hzS]
            exact h z hzS hzo hpzo
        have hstep := prob_walk_children_order_upper H P origin flip hexp.1 hvS hvo hdisj
          val (MonoOn S) hmeas
        have himp : ∀ x : I → Fin n,
            (MonoOn S x ∧ ∀ c ∈ C, val (x (P.parent origin v)) ≤ val (x c)) →
            MonoOn (S ∪ C) x := by
          intro x ⟨hMS, hC⟩ z hzSC hzo hpzo
          rcases Finset.mem_union.mp hzSC with hzS | hzC
          · exact hMS z hzS hzo hpzo
          · have hpz : P.parent origin z = v :=
              (P.eq_parent_of_isParent ((P.mem_children_iff origin v z).mp hzC)).symm
            rw [hpz]
            exact hC z hzC
        have hprob_mono : prob (H.walkLaw P origin flip)
            (fun x => MonoOn S x ∧ ∀ c ∈ C, val (x (P.parent origin v)) ≤ val (x c)) ≤
            prob (H.walkLaw P origin flip) (MonoOn (S ∪ C)) :=
          prob_mono hwalk_prob.1 himp
        have hpos := twoStepConst_pos m k
        have hle1 := twoStepConst_le_one m k
        have hC_le : C.card + 1 ≤ m + 1 := Nat.succ_le_succ (Finset.card_le_univ C)
        calc twoStepConst m (k + 1)
            = (twoStepConst m k / 2) ^ (m + 1) := rfl
          _ ≤ (twoStepConst m k / 2) ^ (C.card + 1) :=
              pow_le_pow_of_le_one (by linarith) (by linarith) hC_le
          _ ≤ (prob (H.walkLaw P origin flip) (MonoOn S) / 2) ^ (C.card + 1) :=
              pow_le_pow_left₀ (by linarith) (by linarith) (C.card + 1)
          _ ≤ prob (H.walkLaw P origin flip) (MonoOn (S ∪ C)) :=
              le_trans hstep hprob_mono
  obtain ⟨Done, S, hexp, hcard, hbound⟩ := hind m le_rfl
  have hDone_univ : Done = Finset.univ := Finset.eq_univ_of_card Done hcard
  have hS_univ : S = Finset.univ :=
    Finset.Subset.antisymm (Finset.subset_univ S) (hDone_univ ▸ hexp.2.1)
  rw [hS_univ] at hbound
  refine le_trans hbound (le_of_eq (prob_congr (fun _ => rfl) fun x => ?_))
  simp [MonoOn, TwoStepMono]

/-- Lifting `two_step_monotone_bound` to `walkLabelLaw`. -/
theorem two_step_monotone_walkLabel_bound {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (H : PrunedHost n) (P : ConnectedPiece I) (origin : I) (flip : Bool)
    (L : LabelScheme H P flip) (val : Fin n → ℝ) :
    twoStepConst (Fintype.card I) (Fintype.card I) ≤
      prob (walkLabelLaw H P origin flip L) (fun ω => TwoStepMono P origin val ω.1) := by
  rw [prob_comp_eq_prob_marginal (walkLabelLaw H P origin flip L) Prod.fst (TwoStepMono P origin val),
    walkLabelLaw_marginal_walk]
  exact two_step_monotone_bound H P origin flip val

/-- Two-step score monotonicity away from `origin` holds on a `PositiveEvent` along any
walk-label sequence (`powers.tex`, Section 3.3). -/
theorem two_step_monotone_positive_event {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ → ℕ}
    (H : ∀ k, PrunedHost (n k)) (P : ConnectedPiece I) (origin : I) (flip : Bool)
    (L : ∀ k, LabelScheme (H k) P flip) (val : ∀ k, Fin (n k) → ℝ) :
    PositiveEvent (walkLabelProbSeq H P origin flip L)
      (fun k ω => TwoStepMono P origin (val k) ω.1) :=
  ⟨twoStepConst (Fintype.card I) (Fintype.card I),
   twoStepConst_pos (Fintype.card I) (Fintype.card I),
   fun k => two_step_monotone_walkLabel_bound (H k) P origin flip (L k) (val k)⟩

/-- On `TwoStepMono`, any descendant `w` of `u` on the SAME tree side (`P.isA u = P.isA w`)
satisfies `val (x u) ≤ val (x w)`. -/
lemma twoStepMono_le_of_isDescendant_same_side {I : Type*} [Fintype I] [DecidableEq I]
    {P : ConnectedPiece I} {origin : I} {n : ℕ} {val : Fin n → ℝ} {x : I → Fin n}
    (hmono : TwoStepMono P origin val x) {u w : I}
    (hdesc : P.IsDescendant origin u w) (hside : P.isA u = P.isA w) :
    val (x u) ≤ val (x w) := by
  suffices h : ∀ d : ℕ, ∀ w : I, P.IsDescendant origin u w → P.isA u = P.isA w →
      P.tree.dist u w = d → val (x u) ≤ val (x w) by
    exact h (P.tree.dist u w) w hdesc hside rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro w hdesc hside hd
    rcases d with _ | d₁
    · have huw : u = w := (P.dist_eq_zero_iff u w).mp hd
      rw [huw]
    · have hwu : w ≠ u := by
        intro h; rw [h, SimpleGraph.dist_self] at hd; omega
      have hwo : w ≠ origin := by
        intro h
        unfold ConnectedPiece.IsDescendant at hdesc
        rw [hd, h, SimpleGraph.dist_self] at hdesc
        omega
      let p₁ := P.parent origin w
      have hp1_par := P.isParent_parent origin hwo
      have hp1_desc : P.IsDescendant origin u p₁ := by
        by_contra hnot
        have hwJ : w ∈ P.downSubtree origin u := (P.mem_downSubtree_iff origin u w).mpr hdesc
        have hp1notJ : p₁ ∉ P.downSubtree origin u := fun hm =>
          hnot ((P.mem_downSubtree_iff origin u p₁).mp hm)
        exact hwu (eq_root_of_adj_mem_downSubtree_notMem P origin u w p₁ hwJ hp1notJ
          (P.tree.symm.symm _ _ hp1_par.1))
      have hdp1 : P.tree.dist u p₁ = d₁ := by
        unfold ConnectedPiece.IsDescendant at hdesc hp1_desc
        have h2 : P.tree.dist origin w = P.tree.dist origin p₁ + 1 := hp1_par.2
        omega
      rcases d₁ with _ | d₂
      · have hup1 : u = p₁ := (P.dist_eq_zero_iff u p₁).mp hdp1
        have hadj : P.tree.Adj u w := hup1 ▸ hp1_par.1
        exact False.elim (P.proper hadj hside)
      · have hp1u : p₁ ≠ u := by
          intro h; rw [h, SimpleGraph.dist_self] at hdp1; omega
        have hp1o : p₁ ≠ origin := by
          intro h
          unfold ConnectedPiece.IsDescendant at hp1_desc
          rw [hdp1, h, SimpleGraph.dist_self] at hp1_desc
          omega
        let p₂ := P.parent origin p₁
        have hp2_par := P.isParent_parent origin hp1o
        have hp2_desc : P.IsDescendant origin u p₂ := by
          by_contra hnot
          have hp1J : p₁ ∈ P.downSubtree origin u := (P.mem_downSubtree_iff origin u p₁).mpr hp1_desc
          have hp2notJ : p₂ ∉ P.downSubtree origin u := fun hm =>
            hnot ((P.mem_downSubtree_iff origin u p₂).mp hm)
          exact hp1u (eq_root_of_adj_mem_downSubtree_notMem P origin u p₁ p₂ hp1J hp2notJ
            (P.tree.symm.symm _ _ hp2_par.1))
        have hdp2 : P.tree.dist u p₂ = d₂ := by
          unfold ConnectedPiece.IsDescendant at hp1_desc hp2_desc
          have h2 : P.tree.dist origin p₁ = P.tree.dist origin p₂ + 1 := hp2_par.2
          omega
        have hside_p2 : P.isA u = P.isA p₂ := by
          have h1 : P.isA p₁ ≠ P.isA w := P.proper hp1_par.1
          have h2 : P.isA p₂ ≠ P.isA p₁ := P.proper hp2_par.1
          cases ha : P.isA u <;> cases hw : P.isA w <;> cases h1a : P.isA p₁ <;>
            cases h2a : P.isA p₂ <;> simp_all
        have hle1 : val (x u) ≤ val (x p₂) :=
          ih d₂ (by omega) p₂ hp2_desc hside_p2 hdp2
        have hle2 : val (x p₂) ≤ val (x w) := hmono w hwo hp1o
        exact le_trans hle1 hle2

/-- On `TwoStepMono`, any descendant `w` of `u` on the OPPOSITE tree side (`P.isA u ≠ P.isA w`)
lies under a child `c ∈ P.children origin u` with `P.isA c = P.isA w` and `val (x c) ≤ val (x w)`. -/
lemma twoStepMono_child_le_of_isDescendant_opp_side {I : Type*} [Fintype I] [DecidableEq I]
    {P : ConnectedPiece I} {origin : I} {n : ℕ} {val : Fin n → ℝ} {x : I → Fin n}
    (hmono : TwoStepMono P origin val x) {u w : I}
    (hdesc : P.IsDescendant origin u w) (hside : P.isA u ≠ P.isA w) :
    ∃ c ∈ P.children origin u, P.IsDescendant origin c w ∧ P.isA c = P.isA w ∧
      val (x c) ≤ val (x w) := by
  have hwu : w ≠ u := fun h => hside (h ▸ rfl)
  obtain ⟨c, hc, hwc⟩ := P.exists_child_of_mem_downSubtree_ne
    ((P.mem_downSubtree_iff origin u w).mpr hdesc) hwu
  have hc_adj : P.tree.Adj u c := ((P.mem_children_iff origin u c).mp hc).1
  have hc_side : P.isA c = P.isA w := by
    have huc := P.proper hc_adj
    cases ha : P.isA u <;> cases hw : P.isA w <;> cases hc' : P.isA c <;> simp_all
  have hc_desc : P.IsDescendant origin c w := (P.mem_downSubtree_iff origin c w).mp hwc
  exact ⟨c, hc, hc_desc, hc_side, twoStepMono_le_of_isDescendant_same_side hmono hc_desc hc_side⟩

/-! ### Finite-Graph Edge-Fraction Pruning (`powers.tex`, Section 3.3) -/

/-- Spanning subgraph of `F` obtained by deleting all edges incident to vertices in `D`. -/
def deleteVertsSubgraph {n : ℕ} (F : SimpleGraph (Fin n)) (D : Finset (Fin n)) :
    SimpleGraph (Fin n) where
  Adj u v := F.Adj u v ∧ u ∉ D ∧ v ∉ D
  symm := ⟨fun _ _ ⟨h1, h2, h3⟩ => ⟨F.symm.symm _ _ h1, h3, h2⟩⟩
  loopless := ⟨fun u ⟨h1, _, _⟩ => F.loopless.irrefl u h1⟩

lemma deleteVertsSubgraph_le {n : ℕ} (F : SimpleGraph (Fin n)) (D : Finset (Fin n)) :
    deleteVertsSubgraph F D ≤ F := fun _ _ h => h.1

lemma deleteVertsSubgraph_empty {n : ℕ} (F : SimpleGraph (Fin n)) :
    deleteVertsSubgraph F ∅ = F := by
  ext u v
  simp [deleteVertsSubgraph]

lemma deleteVertsSubgraph_insert_le {n : ℕ} (F : SimpleGraph (Fin n)) (D : Finset (Fin n))
    (v : Fin n) :
    deleteVertsSubgraph F (insert v D) ≤ deleteVertsSubgraph F D := by
  intro u w ⟨h1, h2, h3⟩
  exact ⟨h1, fun hu => h2 (Finset.mem_insert_of_mem hu), fun hw => h3 (Finset.mem_insert_of_mem hw)⟩

lemma edgeCount_deleteVertsSubgraph_insert {n : ℕ} (F : SimpleGraph (Fin n))
    (D : Finset (Fin n)) (v : Fin n) :
    edgeCount (deleteVertsSubgraph F D) =
      edgeCount (deleteVertsSubgraph F (insert v D)) +
        (by classical exact (deleteVertsSubgraph F D).degree v) := by
  classical
  let G₁ := deleteVertsSubgraph F D
  let G₂ := deleteVertsSubgraph F (insert v D)
  have hsub : G₂.edgeFinset ⊆ G₁.edgeFinset :=
    SimpleGraph.edgeFinset_mono (deleteVertsSubgraph_insert_le F D v)
  have hdiff_card : (G₁.edgeFinset \ G₂.edgeFinset).card = G₁.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    symm
    refine Finset.card_bij (fun w _ => s(v, w)) ?_ ?_ ?_
    · intro w hw
      have hadj : G₁.Adj v w := (SimpleGraph.mem_neighborFinset G₁ v w).mp hw
      refine Finset.mem_sdiff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj, ?_⟩
      rw [SimpleGraph.mem_edgeFinset]
      intro hadj2
      exact hadj2.2.1 (Finset.mem_insert_self v D)
    · intro w₁ _ w₂ hw₂ heq
      have hne2 : v ≠ w₂ := G₁.ne_of_adj ((SimpleGraph.mem_neighborFinset G₁ v w₂).mp hw₂)
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2
      · exact False.elim (hne2 h1)
    · intro e he
      rcases Finset.mem_sdiff.mp he with ⟨he1, he2⟩
      rw [SimpleGraph.mem_edgeFinset] at he1 he2
      induction e using Sym2.ind with
      | _ x y =>
        have hxy : G₁.Adj x y := he1
        have hnot2 : ¬G₂.Adj x y := he2
        have hmem_v : x = v ∨ y = v := by
          by_contra hnor
          push Not at hnor
          apply hnot2
          exact ⟨hxy.1, fun hx => by
            rcases Finset.mem_insert.mp hx with rfl | hxD
            · exact hnor.1 rfl
            · exact hxy.2.1 hxD,
            fun hy => by
            rcases Finset.mem_insert.mp hy with rfl | hyD
            · exact hnor.2 rfl
            · exact hxy.2.2 hyD⟩
        rcases hmem_v with rfl | rfl
        · exact ⟨y, (SimpleGraph.mem_neighborFinset G₁ x y).mpr hxy, rfl⟩
        · exact ⟨x, (SimpleGraph.mem_neighborFinset G₁ y x).mpr (G₁.symm.symm _ _ hxy), Sym2.eq_swap⟩
  rw [edgeCount_eq_card_edgeFinset, edgeCount_eq_card_edgeFinset, ← hdiff_card, add_comm]
  exact (Finset.card_sdiff_add_card_eq_card hsub).symm

/-- Edge-fraction pruning (`powers.tex`, Section 3.3): given any subgraph `F ≤ H.subH` retaining
at least a fraction `c_frac > 0` of `H`'s edges, deleting low-degree vertices via a potential
maximizer yields a `PrunedHost` `H'` with `H'.hostG = H.hostG`, `H'.d = H.d`, `H'.subH ≤ F`,
and `H'.c_lo = H'.c_edge = c_frac * H.c_edge / 2`. -/
noncomputable def pruneEdgeSubgraph {n : ℕ} (H : PrunedHost n) (F : SimpleGraph (Fin n))
    (hF_le : F ≤ H.subH) {c_frac : ℝ} (hc_frac : 0 < c_frac)
    (hF_edges : c_frac * (H.edgeCountH : ℝ) ≤ (edgeCount F : ℝ)) : PrunedHost n := by
  classical
  let t : ℝ := (c_frac * H.c_edge / 2) * H.d
  let Φ : Finset (Fin n) → ℝ := fun D =>
    (edgeCount (deleteVertsSubgraph F D) : ℝ) + t * (D.card : ℝ)
  let hmax_ex := Finset.exists_max_image (Finset.univ : Finset (Finset (Fin n))) Φ
    ⟨∅, Finset.mem_univ ∅⟩
  let Dstar : Finset (Fin n) := hmax_ex.choose
  have hDstar_max : ∀ D : Finset (Fin n), Φ D ≤ Φ Dstar := fun D =>
    hmax_ex.choose_spec.2 D (Finset.mem_univ D)
  let Gstar := deleteVertsSubgraph F Dstar
  have hGstar_le_H : Gstar ≤ H.subH := le_trans (deleteVertsSubgraph_le F Dstar) hF_le
  have ht_pos : 0 < t := by dsimp only [t]; have := H.c_edge_pos; have := H.d_pos; positivity
  have hΦ0_ge : 2 * t * (n : ℝ) ≤ Φ ∅ := by
    have hF_ge : c_frac * (H.c_edge * (n : ℝ) * H.d) ≤ (edgeCount F : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left H.edgeCountH_ge hc_frac.le) hF_edges
    dsimp only [Φ, t]
    rw [deleteVertsSubgraph_empty, Finset.card_empty, Nat.cast_zero, mul_zero, add_zero]
    linarith
  have hD_card_le : (Dstar.card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show Dstar.card ≤ n by simpa [Fintype.card_fin] using Finset.card_le_univ Dstar)
  have hedge_ge : (c_frac * H.c_edge / 2) * (n : ℝ) * H.d ≤ (edgeCount Gstar : ℝ) := by
    have hle := le_trans hΦ0_ge (hDstar_max ∅)
    dsimp only [Φ] at hle
    have htn : t * (Dstar.card : ℝ) ≤ t * (n : ℝ) := mul_le_mul_of_nonneg_left hD_card_le ht_pos.le
    dsimp only [Gstar]
    have h1 : t * (n : ℝ) ≤ (edgeCount (deleteVertsSubgraph F Dstar) : ℝ) := by linarith
    dsimp only [t] at h1
    linarith
  have hdeg_bounds : ∀ v : Fin n, 0 < Gstar.degree v →
      (c_frac * H.c_edge / 2) * H.d ≤ (Gstar.degree v : ℝ) ∧
        (Gstar.degree v : ℝ) ≤ H.c_hi * H.d := by
    intro v hv_pos
    have hv_notD : v ∉ Dstar := by
      intro hvD
      rw [← SimpleGraph.card_neighborFinset_eq_degree] at hv_pos
      rcases Finset.card_pos.mp hv_pos with ⟨w, hw⟩
      have hadj : Gstar.Adj v w := (SimpleGraph.mem_neighborFinset Gstar v w).mp hw
      exact hadj.2.1 hvD
    have hdeg_le_H : Gstar.degree v ≤ H.subH.degree v := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_le_card fun w hw => ?_
      rw [SimpleGraph.mem_neighborFinset] at hw ⊢
      exact hGstar_le_H hw
    have hvH_pos : 0 < H.subH.degree v := lt_of_lt_of_le hv_pos hdeg_le_H
    have hupper : (Gstar.degree v : ℝ) ≤ H.c_hi * H.d :=
      le_trans (by exact_mod_cast hdeg_le_H) (H.degH_bounds v hvH_pos).2
    have hmax_ins := hDstar_max (insert v Dstar)
    dsimp only [Φ] at hmax_ins
    have hcard_ins : ((insert v Dstar).card : ℝ) = (Dstar.card : ℝ) + 1 := by
      exact_mod_cast Finset.card_insert_of_notMem hv_notD
    have hedge_ins : (edgeCount Gstar : ℝ) =
        (edgeCount (deleteVertsSubgraph F (insert v Dstar)) : ℝ) + (Gstar.degree v : ℝ) := by
      exact_mod_cast edgeCount_deleteVertsSubgraph_insert F Dstar v
    dsimp only [Gstar] at hedge_ins
    rw [hcard_ins] at hmax_ins
    have hlower : t ≤ (Gstar.degree v : ℝ) := by linarith
    exact ⟨hlower, hupper⟩
  exact {
    hostG := H.hostG
    subH := Gstar
    subH_le := le_trans hGstar_le_H H.subH_le
    d := H.d
    c_lo := c_frac * H.c_edge / 2
    c_hi := H.c_hi
    c_edge := c_frac * H.c_edge / 2
    c_G := H.c_G
    n_pos := H.n_pos
    d_pos := H.d_pos
    c_lo_pos := by have := H.c_edge_pos; positivity
    c_hi_pos := H.c_hi_pos
    c_edge_pos := by have := H.c_edge_pos; positivity
    c_G_pos := H.c_G_pos
    edgeCountH_ge := hedge_ge
    degH_bounds := fun v hv => by
      have hv' : 0 < Gstar.degree v := by convert hv
      have hb := hdeg_bounds v hv'
      exact ⟨by convert hb.1, by convert hb.2⟩
    degG_le := H.degG_le
  }

lemma pruneEdgeSubgraph_hostG {n : ℕ} (H : PrunedHost n) (F : SimpleGraph (Fin n))
    (hF_le : F ≤ H.subH) {c_frac : ℝ} (hc_frac : 0 < c_frac)
    (hF_edges : c_frac * (H.edgeCountH : ℝ) ≤ (edgeCount F : ℝ)) :
    (pruneEdgeSubgraph H F hF_le hc_frac hF_edges).hostG = H.hostG := rfl

lemma pruneEdgeSubgraph_d {n : ℕ} (H : PrunedHost n) (F : SimpleGraph (Fin n))
    (hF_le : F ≤ H.subH) {c_frac : ℝ} (hc_frac : 0 < c_frac)
    (hF_edges : c_frac * (H.edgeCountH : ℝ) ≤ (edgeCount F : ℝ)) :
    (pruneEdgeSubgraph H F hF_le hc_frac hF_edges).d = H.d := rfl

lemma pruneEdgeSubgraph_subH_le {n : ℕ} (H : PrunedHost n) (F : SimpleGraph (Fin n))
    (hF_le : F ≤ H.subH) {c_frac : ℝ} (hc_frac : 0 < c_frac)
    (hF_edges : c_frac * (H.edgeCountH : ℝ) ≤ (edgeCount F : ℝ)) :
    (pruneEdgeSubgraph H F hF_le hc_frac hF_edges).subH ≤ F :=
  deleteVertsSubgraph_le F _

lemma pruneEdgeSubgraph_c_lo {n : ℕ} (H : PrunedHost n) (F : SimpleGraph (Fin n))
    (hF_le : F ≤ H.subH) {c_frac : ℝ} (hc_frac : 0 < c_frac)
    (hF_edges : c_frac * (H.edgeCountH : ℝ) ≤ (edgeCount F : ℝ)) :
    (pruneEdgeSubgraph H F hF_le hc_frac hF_edges).c_lo = c_frac * H.c_edge / 2 := rfl

lemma pruneEdgeSubgraph_c_edge {n : ℕ} (H : PrunedHost n) (F : SimpleGraph (Fin n))
    (hF_le : F ≤ H.subH) {c_frac : ℝ} (hc_frac : 0 < c_frac)
    (hF_edges : c_frac * (H.edgeCountH : ℝ) ≤ (edgeCount F : ℝ)) :
    (pruneEdgeSubgraph H F hF_le hc_frac hF_edges).c_edge = c_frac * H.c_edge / 2 := rfl

lemma pruneEdgeSubgraph_c_hi {n : ℕ} (H : PrunedHost n) (F : SimpleGraph (Fin n))
    (hF_le : F ≤ H.subH) {c_frac : ℝ} (hc_frac : 0 < c_frac)
    (hF_edges : c_frac * (H.edgeCountH : ℝ) ≤ (edgeCount F : ℝ)) :
    (pruneEdgeSubgraph H F hF_le hc_frac hF_edges).c_hi = H.c_hi := rfl

lemma pruneEdgeSubgraph_p {n : ℕ} (H : PrunedHost n) (F : SimpleGraph (Fin n))
    (hF_le : F ≤ H.subH) {c_frac : ℝ} (hc_frac : 0 < c_frac)
    (hF_edges : c_frac * (H.edgeCountH : ℝ) ≤ (edgeCount F : ℝ)) :
    (pruneEdgeSubgraph H F hF_le hc_frac hF_edges).p = H.p := rfl

lemma pruneEdgeSubgraph_M {n : ℕ} (H : PrunedHost n) (F : SimpleGraph (Fin n))
    (hF_le : F ≤ H.subH) {c_frac : ℝ} (hc_frac : 0 < c_frac)
    (hF_edges : c_frac * (H.edgeCountH : ℝ) ≤ (edgeCount F : ℝ)) (lam : ℝ) :
    (pruneEdgeSubgraph H F hF_le hc_frac hF_edges).M lam = H.M lam := rfl

/-- Keep only the edges of `H.subH` satisfying a symmetric predicate `R`. -/
def filterSubHEdges {n : ℕ} (H : PrunedHost n) (R : Fin n → Fin n → Prop)
    (hR : ∀ u v, R u v → R v u) : SimpleGraph (Fin n) where
  Adj u v := H.subH.Adj u v ∧ R u v
  symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨H.subH.symm.symm _ _ h1, hR _ _ h2⟩⟩
  loopless := ⟨fun u ⟨h1, _⟩ => H.subH.loopless.irrefl u h1⟩

lemma filterSubHEdges_le {n : ℕ} (H : PrunedHost n) (R : Fin n → Fin n → Prop)
    (hR : ∀ u v, R u v → R v u) :
    filterSubHEdges H R hR ≤ H.subH := fun _ _ h => h.1

/-- The subgraph of `H.subH` keeping edges whose `sideA`-endpoint has smaller `S`-score than
its opposite endpoint. -/
def sOrderSubgraph {n q : ℕ} (H : PrunedHost n) (S : ScoreSystem H q) (sideA : Bool) :
    SimpleGraph (Fin n) :=
  filterSubHEdges H
    (fun u v => (H.hostG.side u = sideA → S.SScore u ≤ S.SScore v) ∧
                (H.hostG.side v = sideA → S.SScore v ≤ S.SScore u))
    (fun _ _ ⟨h1, h2⟩ => ⟨h2, h1⟩)

lemma sOrderSubgraph_le {n q : ℕ} (H : PrunedHost n) (S : ScoreSystem H q) (sideA : Bool) :
    sOrderSubgraph H S sideA ≤ H.subH :=
  filterSubHEdges_le H _ _

lemma exists_half_sOrder_side {n q : ℕ} (H : PrunedHost n) (S : ScoreSystem H q) :
    ∃ sideA : Bool,
      (1 / 2 : ℝ) * (H.edgeCountH : ℝ) ≤ (edgeCount (sOrderSubgraph H S sideA) : ℝ) := by
  classical
  have hcov : H.subH.edgeFinset ⊆
      (sOrderSubgraph H S true).edgeFinset ∪ (sOrderSubgraph H S false).edgeFinset := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      rw [Finset.mem_union, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset]
      have hne : H.hostG.side u ≠ H.hostG.side v := H.hostG.proper (H.subH_le he)
      rcases le_total (S.SScore u) (S.SScore v) with huv | hvu
      · cases hu : H.hostG.side u
        · right; exact ⟨he, fun _ => huv, fun hv => False.elim (hne (hu.trans hv.symm))⟩
        · left; exact ⟨he, fun _ => huv, fun hv => False.elim (hne (hu.trans hv.symm))⟩
      · cases hv : H.hostG.side v
        · right; exact ⟨he, fun hu => False.elim (hne (hu.trans hv.symm)), fun _ => hvu⟩
        · left; exact ⟨he, fun hu => False.elim (hne (hu.trans hv.symm)), fun _ => hvu⟩
  have hcard : H.edgeCountH ≤
      edgeCount (sOrderSubgraph H S true) + edgeCount (sOrderSubgraph H S false) := by
    unfold PrunedHost.edgeCountH
    rw [edgeCount_eq_card_edgeFinset, edgeCount_eq_card_edgeFinset, edgeCount_eq_card_edgeFinset]
    exact le_trans (Finset.card_le_card hcov) (Finset.card_union_le _ _)
  have hreal : (H.edgeCountH : ℝ) ≤
      (edgeCount (sOrderSubgraph H S true) : ℝ) + (edgeCount (sOrderSubgraph H S false) : ℝ) := by
    exact_mod_cast hcard
  by_cases hT : (1 / 2 : ℝ) * (H.edgeCountH : ℝ) ≤ (edgeCount (sOrderSubgraph H S true) : ℝ)
  · exact ⟨true, hT⟩
  · exact ⟨false, by linarith⟩

/-! ### Preliminary Label Scheme, Edge Ordering (`eq:ordered`), and `q = 2` (§3.3) -/

/-- The §3.3 preliminary label scheme (`powers.tex`, Section 3.3): conditioned `r_z`-list
whenever `r_z ≥ 2`, and a single ordinary `transP` step when `r_z = 1`. -/
noncomputable def prelimLabelScheme {I : Type*} [Fintype I] [DecidableEq I] {n q : ℕ}
    (H : PrunedHost n) (S : ScoreSystem H q) (P : ConnectedPiece I) (flip : Bool)
    (hr_le : ∀ z : I, P.r z ≤ q) : LabelScheme H P flip where
  K := fun z x f =>
    if h2 : 2 ≤ P.r z then S.conditionedListKernel (P.r z) x f
    else H.transP x (f ⟨0, P.r_pos z⟩)
  K_nonneg := by
    intro z x f
    by_cases h2 : 2 ≤ P.r z
    · simp only [h2, ↓reduceDIte]
      exact (S.conditionedListKernel_isProb h2 (hr_le z) x).1 f
    · simp only [h2, ↓reduceDIte]
      exact H.transP_nonneg x _
  K_isProb := by
    intro z x hx_deg _
    by_cases h2 : 2 ≤ P.r z
    · simp only [h2, ↓reduceDIte]
      exact S.conditionedListKernel_isProb h2 (hr_le z) x
    · simp only [h2, ↓reduceDIte]
      have hr1 : P.r z = 1 := by have := P.r_pos z; omega
      let e : (Fin (P.r z) → Fin n) ≃ Fin n := {
        toFun := fun f => f ⟨0, P.r_pos z⟩
        invFun := fun v _ => v
        left_inv := fun f => by
          funext i
          have hi : i = ⟨0, P.r_pos z⟩ := Fin.ext (by omega)
          rw [hi]
        right_inv := fun _ => rfl
      }
      refine ⟨fun f => H.transP_nonneg x (f ⟨0, P.r_pos z⟩), ?_⟩
      change ∑ f : Fin (P.r z) → Fin n, H.transP x (e f) = 1
      rw [Fintype.sum_equiv e (fun f => H.transP x (e f)) (fun v => H.transP x v) (fun _ => rfl)]
      exact (H.transP_isProb_of_degH_pos hx_deg).2
  K_nbrs := by
    intro z x f hf
    by_cases h2 : 2 ≤ P.r z
    · simp only [h2, ↓reduceDIte] at hf
      exact (S.conditionedListKernel_support h2 (hr_le z) x hf).2
    · simp only [h2, ↓reduceDIte] at hf
      have hr1 : P.r z = 1 := by have := P.r_pos z; omega
      intro i
      have hi : i = ⟨0, P.r_pos z⟩ := Fin.ext (by omega)
      rw [hi]
      exact H.subH_le (H.adj_of_transP_pos hf)
  rho := fun z f =>
    if h2 : 2 ≤ P.r z then S.mu (xor (P.isA z) flip) (P.r z) f
    else H.nuClass (!(xor (P.isA z) flip)) (f ⟨0, P.r_pos z⟩)
  rho_isProb := by
    intro z
    by_cases h2 : 2 ≤ P.r z
    · simp only [h2, ↓reduceDIte]
      exact S.mu_isProb _ (P.r z) h2 (hr_le z)
    · simp only [h2, ↓reduceDIte]
      have hr1 : P.r z = 1 := by have := P.r_pos z; omega
      let e : (Fin (P.r z) → Fin n) ≃ Fin n := {
        toFun := fun f => f ⟨0, P.r_pos z⟩
        invFun := fun v _ => v
        left_inv := fun f => by
          funext i
          have hi : i = ⟨0, P.r_pos z⟩ := Fin.ext (by omega)
          rw [hi]
        right_inv := fun _ => rfl
      }
      refine ⟨fun f => H.nuClass_nonneg _ _, ?_⟩
      change ∑ f : Fin (P.r z) → Fin n, H.nuClass (!(xor (P.isA z) flip)) (e f) = 1
      rw [Fintype.sum_equiv e (fun f => H.nuClass (!(xor (P.isA z) flip)) (e f))
        (fun v => H.nuClass (!(xor (P.isA z) flip)) v) (fun _ => rfl)]
      exact (H.nuClass_isProb _).2
  B := fun z x =>
    if 2 ≤ P.r z then S.DScore (P.r z) x else 1
  one_le_B := by
    intro z x
    by_cases h2 : 2 ≤ P.r z
    · simp only [h2, ↓reduceIte]; exact S.one_le_DScore (P.r z) x
    · simp only [h2, ↓reduceIte]; exact le_rfl
  C_lbl := max (max 1 S.c_unif⁻¹) (H.c_hi / H.c_lo ^ 2)
  C_lbl_pos := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left 1 _) (le_max_left _ _))
  K_bound := by
    intro z x f hx_side
    by_cases h2 : 2 ≤ P.r z
    · simp only [h2, ↓reduceDIte, ↓reduceIte]
      have hkb := S.conditionedListKernel_bound h2 (hr_le z) x f
      rw [hx_side] at hkb
      refine le_trans hkb ?_
      refine div_le_div_of_nonneg_right ?_ (S.DScore_pos _ _).le
      refine mul_le_mul_of_nonneg_right ?_ ((S.mu_isProb _ _ h2 (hr_le z)).1 f)
      refine mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr (pow_nonneg H.p_pos.le _))
    · simp only [h2, ↓reduceDIte, ↓reduceIte]
      have hr1 : P.r z = 1 := by have := P.r_pos z; omega
      have hp_eq : H.p ^ P.r z = H.p := by rw [hr1, pow_one]
      rw [hp_eq, div_one]
      have hord := ordinaryLabelKernel_bound H (xor (P.isA z) flip) hx_side
        (fun _ : Fin 1 => f ⟨0, P.r_pos z⟩)
      unfold ordinaryLabelKernel ordinaryLabelComp at hord
      rw [pow_one, div_one] at hord
      refine le_trans hord ?_
      refine mul_le_mul_of_nonneg_right ?_ (H.nuClass_nonneg _ _)
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.mpr H.p_pos.le)

lemma prelimLabelScheme_K_inj {I : Type*} [Fintype I] [DecidableEq I] {n q : ℕ}
    (H : PrunedHost n) (S : ScoreSystem H q) (P : ConnectedPiece I) (flip : Bool)
    (hr_le : ∀ z : I, P.r z ≤ q) {z : I} {x : Fin n} {f : Fin (P.r z) → Fin n}
    (hf : 0 < (prelimLabelScheme H S P flip hr_le).K z x f) :
    Function.Injective f := by
  dsimp only [prelimLabelScheme] at hf
  by_cases h2 : 2 ≤ P.r z
  · simp only [h2, ↓reduceDIte] at hf
    exact (S.conditionedListKernel_support h2 (hr_le z) x hf).1
  · have hr1 : P.r z = 1 := by have := P.r_pos z; omega
    intro i j _
    exact Fin.ext (by omega)

lemma prelimLabelScheme_B_ge_one {I : Type*} [Fintype I] [DecidableEq I] {n q : ℕ}
    (H : PrunedHost n) (S : ScoreSystem H q) (P : ConnectedPiece I) (flip : Bool)
    (hr_le : ∀ z : I, P.r z ≤ q) (z : I) (x : Fin n) :
    1 ≤ (prelimLabelScheme H S P flip hr_le).B z x := by
  dsimp only [prelimLabelScheme]
  by_cases h2 : 2 ≤ P.r z
  · rw [ite_eq_left h2]; exact S.one_le_DScore (P.r z) x
  · rw [ite_eq_right h2]

lemma prelimLabelScheme_B_of_r_eq_q {I : Type*} [Fintype I] [DecidableEq I] {n q : ℕ}
    (H : PrunedHost n) (S : ScoreSystem H q) (P : ConnectedPiece I) (flip : Bool)
    (hr_le : ∀ z : I, P.r z ≤ q) {z : I} (hrq : P.r z = q) (x : Fin n) :
    (prelimLabelScheme H S P flip hr_le).B z x = S.DeltaScore x := by
  dsimp only [prelimLabelScheme]
  have h2 : 2 ≤ P.r z := hrq ▸ S.q_ge_two
  rw [ite_eq_left h2, hrq]
  rfl

lemma prelimLabelScheme_C_lbl_le {I : Type*} [Fintype I] [DecidableEq I] {n q : ℕ}
    (H : PrunedHost n) (S : ScoreSystem H q) (P : ConnectedPiece I) (flip : Bool)
    (hr_le : ∀ z : I, P.r z ≤ q)
    {c_lo_min c_hi_max c_unif_min : ℝ}
    (hc_lo_min : 0 < c_lo_min) (hc_unif_min : 0 < c_unif_min)
    (hc_lo : c_lo_min ≤ H.c_lo) (hc_hi : H.c_hi ≤ c_hi_max) (hc_unif : c_unif_min ≤ S.c_unif) :
    (prelimLabelScheme H S P flip hr_le).C_lbl ≤
      max (max 1 c_unif_min⁻¹) (c_hi_max / c_lo_min ^ 2) := by
  dsimp only [prelimLabelScheme]
  refine max_le (le_trans (max_le_max_left 1 (inv_anti₀ hc_unif_min hc_unif)) (le_max_left _ _))
    (le_trans ?_ (le_max_right _ _))
  have hsq : c_lo_min ^ 2 ≤ H.c_lo ^ 2 := by nlinarith
  have hchi_nn : 0 ≤ c_hi_max := le_trans H.c_hi_pos.le hc_hi
  exact div_le_div₀ hchi_nn hc_hi (sq_pos_of_pos hc_lo_min) hsq

/-- Two-class score function equal to `Δ` on host class `sideA` (`A`) and `S` on `!sideA` (`B`)
(`powers.tex`, Section 3.3). -/
noncomputable def classScore {n q : ℕ} {H : PrunedHost n} (S : ScoreSystem H q)
    (sideA : Bool) (v : Fin n) : ℝ :=
  if H.hostG.side v = sideA then S.DeltaScore v else S.SScore v

lemma classScore_le_DeltaScore {n q : ℕ} {H : PrunedHost n} (S : ScoreSystem H q)
    (sideA : Bool) (v : Fin n) :
    classScore S sideA v ≤ S.DeltaScore v := by
  unfold classScore
  split_ifs
  · exact le_rfl
  · exact S.SScore_le_DeltaScore v

/-- Edge ordering `eq:ordered` (`powers.tex`, Section 3.3) with host class `sideA` named `A`:
every edge `{u, v}` of `H.subH` with `u` in `A` (`H.hostG.side u = sideA`) satisfies
`Δ(u) ≤ S(v)`. -/
def IsOrderedHost {n q : ℕ} (H : PrunedHost n) (S : ScoreSystem H q) (sideA : Bool) : Prop :=
  ∀ u v : Fin n, H.subH.Adj u v → H.hostG.side u = sideA → S.DeltaScore u ≤ S.SScore v

/-- Consequence of `eq:ordered` (`powers.tex`, Section 3.3): every positive-degree vertex in `A`
has `Δ(u) ≤ p⁻¹`. -/
lemma IsOrderedHost.DeltaScore_le_inv_p {n q : ℕ} {H : PrunedHost n} {S : ScoreSystem H q}
    {sideA : Bool} (hord : IsOrderedHost H S sideA) {u : Fin n}
    (hu_deg : 0 < H.degH u) (hu_side : H.hostG.side u = sideA) :
    S.DeltaScore u ≤ H.p⁻¹ := by
  classical
  have hne : (H.subH.neighborFinset u).Nonempty := by
    rw [← Finset.card_pos, SimpleGraph.card_neighborFinset_eq_degree]
    exact hu_deg
  rcases hne with ⟨v, hv⟩
  have hadj : H.subH.Adj u v := (SimpleGraph.mem_neighborFinset H.subH u v).mp hv
  exact le_trans (hord u v hadj hu_side) (S.SScore_le_inv_p v)

lemma DiffuseComponentHasFork.subseq {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ → ℕ}
    {P : ConnectedPiece I} {flip : Bool} {H0 : ∀ k, PrunedHost (n k)}
    (hreg : DiffuseComponentHasFork P flip H0) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    DiffuseComponentHasFork P flip (fun k => H0 (φ k)) := by
  intro ψ hψ H hG hd hsub c_lo_min c_edge_min hc_lo_min hc_edge_min hc_lo hc_edge
    origin L C_lbl_max hC_lbl hK_inj E hE V hV hdiff
  exact hreg (φ ∘ ψ) (hφ.comp hψ) H hG hd hsub c_lo_min c_edge_min hc_lo_min hc_edge_min
    hc_lo hc_edge origin L C_lbl_max hC_lbl hK_inj E hE V hV hdiff

/-- Edge ordering and pendant-in-`A` extraction (`powers.tex`, Section 3.3, `eq:ordered`):
orienting the host classes so `S(X_A) ≤ S(X_B)` on at least half the edges and pruning twice,
we obtain a strictly increasing subsequence and pruned hosts `H_ord k ≤ H (φ k)` such that
`I` has a pendant position in `A`, `Δ(X_A) ≤ S(X_B)` on every edge of `H_ord k`, and
`Δ(X_A) ≤ p⁻¹` at every active `A`-vertex. -/
theorem ordered_host_and_pendant_in_A {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ → ℕ} {q : ℕ}
    (H : ∀ k, PrunedHost (n k)) (S : ∀ k, ScoreSystem (H k) q)
    (P : ConnectedPiece I) (origin : I) (flip : Bool)
    {lam : ℝ} (hbal : P.SatisfiesBal lam)
    (hr_le : ∀ z : I, P.r z ≤ q)
    (hpendant_q : ∀ z : I, P.IsPendant z → P.r z = q)
    (hreg : DiffuseComponentHasFork P flip H)
    {c_lo_min c_hi_max c_edge_min c_unif_min : ℝ}
    (_hc_lo_min : 0 < c_lo_min) (hc_edge_min : 0 < c_edge_min) (hc_unif_min : 0 < c_unif_min)
    (_hc_lo : ∀ k, c_lo_min ≤ (H k).c_lo)
    (hc_hi : ∀ k, (H k).c_hi ≤ c_hi_max)
    (hc_edge : ∀ k, c_edge_min ≤ (H k).c_edge)
    (hc_unif : ∀ k, c_unif_min ≤ (S k).c_unif)
    (hp1 : ∀ k, (H k).p ≤ 1)
    (hM_top : Tendsto (fun k => (H k).M lam) atTop atTop) :
    ∃ (sideA : Bool) (φ : ℕ → ℕ) (H_ord : ∀ k, PrunedHost (n (φ k)))
      (S_ord : ∀ k, ScoreSystem (H_ord k) q),
      StrictMono φ ∧
      (∃ z : I, P.IsPendant z ∧ xor (P.isA z) flip = sideA) ∧
      (∀ k, (H_ord k).hostG = (H (φ k)).hostG) ∧
      (∀ k, (H_ord k).d = (H (φ k)).d) ∧
      (∀ k, (H_ord k).subH ≤ (H (φ k)).subH) ∧
      (∀ k, c_edge_min / 16 ≤ (H_ord k).c_lo) ∧
      (∀ k, c_edge_min / 16 ≤ (H_ord k).c_edge) ∧
      (∀ k, (H_ord k).c_hi ≤ c_hi_max) ∧
      (∀ k, c_unif_min ≤ (S_ord k).c_unif) ∧
      (∀ k, IsOrderedHost (H_ord k) (S_ord k) sideA) ∧
      (∀ k u, 0 < (H_ord k).degH u → (H_ord k).hostG.side u = sideA →
        (S_ord k).DeltaScore u ≤ (H_ord k).p⁻¹) := by
  classical
  -- Step 1: Orient `sideA : Bool` so `S(X_A) ≤ S(X_B)` on ≥ 1/2 of edges along a subsequence `φ₁`.
  choose sideSeq hsideSeq using fun k => exists_half_sOrder_side (H k) (S k)
  obtain ⟨sideA, φ₁, hφ₁, hsideA_eq⟩ := subseq_of_finite_choice sideSeq
  have hhalf₁ : ∀ k, (1 / 2 : ℝ) * ((H (φ₁ k)).edgeCountH : ℝ) ≤
      (edgeCount (sOrderSubgraph (H (φ₁ k)) (S (φ₁ k)) sideA) : ℝ) := fun k => by
    rw [← hsideA_eq k]; exact hsideSeq (φ₁ k)
  let H₁ : ∀ k, PrunedHost (n (φ₁ k)) := fun k =>
    pruneEdgeSubgraph (H (φ₁ k)) (sOrderSubgraph (H (φ₁ k)) (S (φ₁ k)) sideA)
      (sOrderSubgraph_le _ _ _) (by norm_num) (hhalf₁ k)
  let S₁ : ∀ k, ScoreSystem (H₁ k) q := fun k =>
    (S (φ₁ k)).transport (pruneEdgeSubgraph_hostG _ _ _ _ _) (pruneEdgeSubgraph_d _ _ _ _ _)
  have hH₁_sub : ∀ k, (H₁ k).subH ≤ (H (φ₁ k)).subH := fun k =>
    le_trans (pruneEdgeSubgraph_subH_le _ _ _ _ _) (sOrderSubgraph_le _ _ _)
  have hH₁_sorder : ∀ k u v, (H₁ k).subH.Adj u v → (H₁ k).hostG.side u = sideA →
      (S₁ k).SScore u ≤ (S₁ k).SScore v := by
    intro k u v hadj hu
    have h1 := (pruneEdgeSubgraph_subH_le _ _ _ _ _ hadj).2.1 hu
    simpa [S₁, ScoreSystem.transport_SScore] using h1
  have hH₁_clo : ∀ k, c_edge_min / 4 ≤ (H₁ k).c_lo := fun k => by
    change c_edge_min / 4 ≤ (1 / 2 : ℝ) * (H (φ₁ k)).c_edge / 2
    linarith [hc_edge (φ₁ k)]
  have hH₁_cedge : ∀ k, c_edge_min / 4 ≤ (H₁ k).c_edge := fun k => by
    change c_edge_min / 4 ≤ (1 / 2 : ℝ) * (H (φ₁ k)).c_edge / 2
    linarith [hc_edge (φ₁ k)]
  have hH₁_chi : ∀ k, (H₁ k).c_hi ≤ c_hi_max := fun k => by
    change (H (φ₁ k)).c_hi ≤ c_hi_max
    exact hc_hi (φ₁ k)
  have hS₁_unif : ∀ k, c_unif_min ≤ (S₁ k).c_unif := fun k => hc_unif (φ₁ k)
  have hreg₁ : DiffuseComponentHasFork P flip (fun k => H (φ₁ k)) := hreg.subseq hφ₁
  -- Step 2: Prove `I` has a pendant in `A` (`xor (P.isA z) flip = sideA`).
  have hpendant_A : ∃ z : I, P.IsPendant z ∧ xor (P.isA z) flip = sideA := by
    by_contra hnoA
    push Not at hnoA
    let L₁ : ∀ k, LabelScheme (H₁ k) P flip := fun k => prelimLabelScheme (H₁ k) (S₁ k) P flip hr_le
    let C_lbl_max₁ : ℝ := max (max 1 c_unif_min⁻¹) (c_hi_max / (c_edge_min / 4) ^ 2)
    have hC₁ : ∀ k, (L₁ k).C_lbl ≤ C_lbl_max₁ := fun k =>
      prelimLabelScheme_C_lbl_le (H₁ k) (S₁ k) P flip hr_le (by linarith) hc_unif_min
        (hH₁_clo k) (hH₁_chi k) (hS₁_unif k)
    let E₀ : ∀ k, ((I → Fin (n (φ₁ k))) × LabelTuple P (n (φ₁ k))) → Prop := fun k ω =>
      TwoStepMono P origin (classScore (S₁ k) sideA) ω.1 ∧
        0 < walkLabelLaw (H₁ k) P origin flip (L₁ k) ω
    have hE₀ : PositiveEvent (walkLabelProbSeq H₁ P origin flip L₁) E₀ := by
      rcases two_step_monotone_positive_event H₁ P origin flip L₁
          (fun k => classScore (S₁ k) sideA) with ⟨ε, hε, hge⟩
      refine ⟨ε, hε, fun k => ?_⟩
      change ε ≤ prob (walkLabelLaw (H₁ k) P origin flip (L₁ k)) (E₀ k)
      rw [prob_and_law_pos_eq (walkLabelLaw_nonneg _ _ _ _ _)]
      exact hge k
    obtain ⟨P_set, V, x, ψ, g, hψ, hpos, hdiff, hVc, hxV, _, _, hch_ne, hch_sub⟩ :=
      exists_deepest_diffuse_fork (fun k => H (φ₁ k)) P origin flip hbal hreg₁ H₁
        (fun k => pruneEdgeSubgraph_hostG _ _ _ _ _)
        (fun k => pruneEdgeSubgraph_d _ _ _ _ _) hH₁_sub L₁
        (by linarith) (by linarith) hH₁_clo hH₁_chi hH₁_cedge hC₁
        (fun k _ _ _ hf => prelimLabelScheme_K_inj (H₁ k) (S₁ k) P flip hr_le hf)
        (fun k => hp1 (φ₁ k))
        (hM_top.comp hφ₁.tendsto_atTop)
        E₀ hE₀
    rcases hch_ne with ⟨y, hy_mem⟩
    have hy_ch : y ∈ P.children origin x := (Finset.mem_sdiff.mp hy_mem).1
    have hJ_sub : P.downSubtree origin y ⊆ P_set := hch_sub y hy_mem
    obtain ⟨w, hwJ, hwpend⟩ := P.exists_pendant_in_downSubtree origin y
    have hwrq : P.r w = q := hpendant_q w hwpend
    have hw_notA : xor (P.isA w) flip ≠ sideA := hnoA w hwpend
    have hdiff_x := hdiff x (hVc.2.1 hxV)
    apply contradiction_of_one_side_dom (fun k => H₁ (ψ k)) (fun k => S₁ (ψ k)) P flip
      (fun k => L₁ (ψ k)) hbal hy_ch (by linarith) (fun k => hH₁_clo (ψ k))
      (fun k => hC₁ (ψ k))
      (fun k => hp1 (φ₁ (ψ k)))
      (hM_top.comp (hφ₁.comp hψ).tendsto_atTop)
      (fun k ω => E₀ (ψ k) ω ∧ ∀ z ∈ P_set, ω.1 z = g k ω.2 z) hpos g
      (fun k ω hω z hzJ => hω.2 z (hJ_sub hzJ)) hdiff_x
    intro k ω hω
    have hmono := hω.1.1
    have hsupp := walkLabelLaw_pos_properties (H₁ (ψ k)) P origin flip (L₁ (ψ k)) hω.1.2
    have hprod_ge : (L₁ (ψ k)).B w (ω.1 w) ≤
        ∏ z ∈ P.downSubtree origin y, (L₁ (ψ k)).B z (ω.1 z) := by
      rw [← Finset.mul_prod_erase _ _ hwJ]
      have hrest : 1 ≤ ∏ z ∈ (P.downSubtree origin y).erase w, (L₁ (ψ k)).B z (ω.1 z) :=
        one_le_prod_real _ fun z _ => prelimLabelScheme_B_ge_one _ _ _ _ _ z _
      have hBw_nn : 0 ≤ (L₁ (ψ k)).B w (ω.1 w) := ((L₁ (ψ k)).B_pos w _).le
      nlinarith
    have hBw_ge : classScore (S₁ (ψ k)) sideA (ω.1 w) ≤ (L₁ (ψ k)).B w (ω.1 w) := by
      rw [prelimLabelScheme_B_of_r_eq_q _ _ _ _ _ hwrq]
      exact classScore_le_DeltaScore _ _ _
    have hdesc_yw : P.IsDescendant origin y w := (P.mem_downSubtree_iff origin y w).mp hwJ
    have hSy_le : (S₁ (ψ k)).SScore (ω.1 y) ≤ classScore (S₁ (ψ k)) sideA (ω.1 w) := by
      by_cases hsame : P.isA y = P.isA w
      · have hy_notA : (H₁ (ψ k)).hostG.side (ω.1 y) ≠ sideA := by
          rw [(hsupp.1 y).2, hsame]; exact hw_notA
        have hcs_y : classScore (S₁ (ψ k)) sideA (ω.1 y) = (S₁ (ψ k)).SScore (ω.1 y) :=
          ite_eq_right hy_notA
        rw [← hcs_y]
        exact twoStepMono_le_of_isDescendant_same_side hmono hdesc_yw hsame
      · obtain ⟨c, hc, _, hcs_side, hcle⟩ :=
          twoStepMono_child_le_of_isDescendant_opp_side hmono hdesc_yw hsame
        have hy_adj_c : (H₁ (ψ k)).subH.Adj (ω.1 y) (ω.1 c) :=
          hsupp.2.1 y c ((P.mem_children_iff origin y c).mp hc).1
        have hy_A : (H₁ (ψ k)).hostG.side (ω.1 y) = sideA := by
          rw [(hsupp.1 y).2]
          cases ha : P.isA y <;> cases hw : P.isA w <;> cases flip <;> cases sideA <;> simp_all
        have hc_notA : (H₁ (ψ k)).hostG.side (ω.1 c) ≠ sideA := by
          rw [(hsupp.1 c).2, hcs_side]; exact hw_notA
        have hSy_Sc : (S₁ (ψ k)).SScore (ω.1 y) ≤ (S₁ (ψ k)).SScore (ω.1 c) :=
          hH₁_sorder (ψ k) (ω.1 y) (ω.1 c) hy_adj_c hy_A
        have hcs_c : classScore (S₁ (ψ k)) sideA (ω.1 c) = (S₁ (ψ k)).SScore (ω.1 c) :=
          ite_eq_right hc_notA
        rw [← hcs_c] at hSy_Sc
        exact le_trans hSy_Sc hcle
    exact le_trans hSy_le (le_trans hBw_ge hprod_ge)
  -- Step 3: Show the reverse-ordered edges `S(X_B) ≤ Δ(X_A)` have fraction `< 1/2` eventually on `H₁`.
  let revSub : ∀ k, SimpleGraph (Fin (n (φ₁ k))) := fun k =>
    filterSubHEdges (H₁ k)
      (fun u v => ((H₁ k).hostG.side u = sideA → (S₁ k).SScore v ≤ (S₁ k).DeltaScore u) ∧
                  ((H₁ k).hostG.side v = sideA → (S₁ k).SScore u ≤ (S₁ k).DeltaScore v))
      (fun _ _ ⟨h1, h2⟩ => ⟨h2, h1⟩)
  have hevent_small : ∃ k₀ : ℕ, ∀ k ≥ k₀,
      (edgeCount (revSub k) : ℝ) < (1 / 2 : ℝ) * ((H₁ k).edgeCountH : ℝ) := by
    by_contra hnot
    push Not at hnot
    obtain ⟨ψ, hψ, hrev_ge⟩ := exists_strictMono_subseq_of_frequently hnot
    let H₂ : ∀ k, PrunedHost (n (φ₁ (ψ k))) := fun k =>
      pruneEdgeSubgraph (H₁ (ψ k)) (revSub (ψ k)) (filterSubHEdges_le _ _ _)
        (by norm_num) (hrev_ge k)
    let S₂ : ∀ k, ScoreSystem (H₂ k) q := fun k =>
      (S₁ (ψ k)).transport (pruneEdgeSubgraph_hostG _ _ _ _ _) (pruneEdgeSubgraph_d _ _ _ _ _)
    have hH₂_sub_H₁ : ∀ k, (H₂ k).subH ≤ (H₁ (ψ k)).subH := fun k =>
      le_trans (pruneEdgeSubgraph_subH_le _ _ _ _ _) (filterSubHEdges_le _ _ _)
    have hH₂_sub_H : ∀ k, (H₂ k).subH ≤ (H (φ₁ (ψ k))).subH := fun k =>
      le_trans (hH₂_sub_H₁ k) (hH₁_sub (ψ k))
    have hH₂_sorder : ∀ k u v, (H₂ k).subH.Adj u v → (H₂ k).hostG.side u = sideA →
        (S₂ k).SScore u ≤ (S₂ k).SScore v := by
      intro k u v hadj hu
      have h1 := hH₁_sorder (ψ k) u v (hH₂_sub_H₁ k hadj) hu
      simpa [S₂, ScoreSystem.transport_SScore] using h1
    have hH₂_rev : ∀ k u v, (H₂ k).subH.Adj u v → (H₂ k).hostG.side u = sideA →
        (S₂ k).SScore v ≤ (S₂ k).DeltaScore u := by
      intro k u v hadj hu
      have h1 := (pruneEdgeSubgraph_subH_le _ _ _ _ _ hadj).2.1 hu
      simpa [S₂, ScoreSystem.transport_SScore, ScoreSystem.transport_DeltaScore] using h1
    have hH₂_clo : ∀ k, c_edge_min / 16 ≤ (H₂ k).c_lo := fun k => by
      dsimp only [H₂]; rw [pruneEdgeSubgraph_c_lo]; linarith [hH₁_cedge (ψ k)]
    have hH₂_cedge : ∀ k, c_edge_min / 16 ≤ (H₂ k).c_edge := fun k => by
      dsimp only [H₂]; rw [pruneEdgeSubgraph_c_edge]; linarith [hH₁_cedge (ψ k)]
    have hH₂_chi : ∀ k, (H₂ k).c_hi ≤ c_hi_max := fun k => by
      dsimp only [H₂]; rw [pruneEdgeSubgraph_c_hi]; exact hH₁_chi (ψ k)
    have hS₂_unif : ∀ k, c_unif_min ≤ (S₂ k).c_unif := fun k => hS₁_unif (ψ k)
    let L₂ : ∀ k, LabelScheme (H₂ k) P flip := fun k => prelimLabelScheme (H₂ k) (S₂ k) P flip hr_le
    let C_lbl_max₂ : ℝ := max (max 1 c_unif_min⁻¹) (c_hi_max / (c_edge_min / 16) ^ 2)
    have hC₂ : ∀ k, (L₂ k).C_lbl ≤ C_lbl_max₂ := fun k =>
      prelimLabelScheme_C_lbl_le (H₂ k) (S₂ k) P flip hr_le (by linarith) hc_unif_min
        (hH₂_clo k) (hH₂_chi k) (hS₂_unif k)
    let E₂ : ∀ k, ((I → Fin (n (φ₁ (ψ k)))) × LabelTuple P (n (φ₁ (ψ k)))) → Prop := fun k ω =>
      TwoStepMono P origin (classScore (S₂ k) sideA) ω.1 ∧
        0 < walkLabelLaw (H₂ k) P origin flip (L₂ k) ω
    have hE₂ : PositiveEvent (walkLabelProbSeq H₂ P origin flip L₂) E₂ := by
      rcases two_step_monotone_positive_event H₂ P origin flip L₂
          (fun k => classScore (S₂ k) sideA) with ⟨ε, hε, hge⟩
      refine ⟨ε, hε, fun k => ?_⟩
      change ε ≤ prob (walkLabelLaw (H₂ k) P origin flip (L₂ k)) (E₂ k)
      rw [prob_and_law_pos_eq (walkLabelLaw_nonneg _ _ _ _ _)]
      exact hge k
    obtain ⟨P_set, V, x, χ, g, hχ, hpos, hdiff, hVc, hxV, _, _, hch_ne, hch_sub⟩ :=
      exists_deepest_diffuse_fork (fun k => H (φ₁ (ψ k))) P origin flip hbal (hreg₁.subseq hψ) H₂
        (fun k => (pruneEdgeSubgraph_hostG _ _ _ _ _).trans (pruneEdgeSubgraph_hostG _ _ _ _ _))
        (fun k => (pruneEdgeSubgraph_d _ _ _ _ _).trans (pruneEdgeSubgraph_d _ _ _ _ _))
        hH₂_sub_H L₂ (by linarith) (by linarith) hH₂_clo hH₂_chi hH₂_cedge hC₂
        (fun k _ _ _ hf => prelimLabelScheme_K_inj (H₂ k) (S₂ k) P flip hr_le hf)
        (fun k => hp1 (φ₁ (ψ k)))
        (hM_top.comp (hφ₁.comp hψ).tendsto_atTop)
        E₂ hE₂
    rcases hch_ne with ⟨y, hy_mem⟩
    have hy_ch : y ∈ P.children origin x := (Finset.mem_sdiff.mp hy_mem).1
    have hJ_sub : P.downSubtree origin y ⊆ P_set := hch_sub y hy_mem
    obtain ⟨w, hwJ, hwpend⟩ := P.exists_pendant_in_downSubtree origin y
    have hwrq : P.r w = q := hpendant_q w hwpend
    have hdiff_x := hdiff x (hVc.2.1 hxV)
    apply contradiction_of_one_side_dom (fun k => H₂ (χ k)) (fun k => S₂ (χ k)) P flip
      (fun k => L₂ (χ k)) hbal hy_ch (by linarith) (fun k => hH₂_clo (χ k))
      (fun k => hC₂ (χ k))
      (fun k => hp1 (φ₁ (ψ (χ k))))
      (hM_top.comp ((hφ₁.comp hψ).comp hχ).tendsto_atTop)
      (fun k ω => E₂ (χ k) ω ∧ ∀ z ∈ P_set, ω.1 z = g k ω.2 z) hpos g
      (fun k ω hω z hzJ => hω.2 z (hJ_sub hzJ)) hdiff_x
    intro k ω hω
    have hmono := hω.1.1
    have hsupp := walkLabelLaw_pos_properties (H₂ (χ k)) P origin flip (L₂ (χ k)) hω.1.2
    have hprod_ge : (L₂ (χ k)).B w (ω.1 w) ≤
        ∏ z ∈ P.downSubtree origin y, (L₂ (χ k)).B z (ω.1 z) := by
      rw [← Finset.mul_prod_erase _ _ hwJ]
      have hrest : 1 ≤ ∏ z ∈ (P.downSubtree origin y).erase w, (L₂ (χ k)).B z (ω.1 z) :=
        one_le_prod_real _ fun z _ => prelimLabelScheme_B_ge_one _ _ _ _ _ z _
      have hBw_nn : 0 ≤ (L₂ (χ k)).B w (ω.1 w) := ((L₂ (χ k)).B_pos w _).le
      nlinarith
    have hBw_ge : classScore (S₂ (χ k)) sideA (ω.1 w) ≤ (L₂ (χ k)).B w (ω.1 w) := by
      rw [prelimLabelScheme_B_of_r_eq_q _ _ _ _ _ hwrq]
      exact classScore_le_DeltaScore _ _ _
    have hdesc_yw : P.IsDescendant origin y w := (P.mem_downSubtree_iff origin y w).mp hwJ
    have hSy_le : (S₂ (χ k)).SScore (ω.1 y) ≤ classScore (S₂ (χ k)) sideA (ω.1 w) := by
      by_cases hsame : P.isA y = P.isA w
      · have hle_cs := twoStepMono_le_of_isDescendant_same_side hmono hdesc_yw hsame
        refine le_trans ?_ hle_cs
        unfold classScore
        split_ifs
        · exact (S₂ (χ k)).SScore_le_DeltaScore (ω.1 y)
        · exact le_rfl
      · obtain ⟨c, hc, _, _, hcle⟩ :=
          twoStepMono_child_le_of_isDescendant_opp_side hmono hdesc_yw hsame
        have hy_adj_c : (H₂ (χ k)).subH.Adj (ω.1 y) (ω.1 c) :=
          hsupp.2.1 y c ((P.mem_children_iff origin y c).mp hc).1
        have hne_side : (H₂ (χ k)).hostG.side (ω.1 y) ≠ (H₂ (χ k)).hostG.side (ω.1 c) :=
          (H₂ (χ k)).hostG.proper ((H₂ (χ k)).subH_le hy_adj_c)
        refine le_trans ?_ hcle
        by_cases hyA : (H₂ (χ k)).hostG.side (ω.1 y) = sideA
        · have hc_notA : (H₂ (χ k)).hostG.side (ω.1 c) ≠ sideA := fun h => hne_side (hyA.trans h.symm)
          unfold classScore
          rw [ite_eq_right hc_notA]
          exact hH₂_sorder (χ k) (ω.1 y) (ω.1 c) hy_adj_c hyA
        · have hcA : (H₂ (χ k)).hostG.side (ω.1 c) = sideA := by
            generalize (H₂ (χ k)).hostG.side (ω.1 y) = b1 at hyA hne_side
            generalize (H₂ (χ k)).hostG.side (ω.1 c) = b2 at hne_side ⊢
            revert hyA hne_side
            cases b1 <;> cases b2 <;> cases sideA <;> decide
          unfold classScore
          rw [ite_eq_left hcA]
          exact hH₂_rev (χ k) (ω.1 c) (ω.1 y) ((H₂ (χ k)).subH.symm.symm _ _ hy_adj_c) hcA
    exact le_trans hSy_le (le_trans hBw_ge hprod_ge)
  -- Step 4: Keep the complementary ordered edges `Δ(X_A) ≤ S(X_B)` for `k ≥ k₀` and prune!
  rcases hevent_small with ⟨k₀, hk₀⟩
  let φ : ℕ → ℕ := fun k => φ₁ (k + k₀)
  have hφ : StrictMono φ := hφ₁.comp (strictMono_nat_of_lt_succ fun k => by omega)
  let ordSub : ∀ k, SimpleGraph (Fin (n (φ k))) := fun k =>
    filterSubHEdges (H₁ (k + k₀))
      (fun u v => ((H₁ (k + k₀)).hostG.side u = sideA → (S₁ (k + k₀)).DeltaScore u ≤ (S₁ (k + k₀)).SScore v) ∧
                  ((H₁ (k + k₀)).hostG.side v = sideA → (S₁ (k + k₀)).DeltaScore v ≤ (S₁ (k + k₀)).SScore u))
      (fun _ _ ⟨h1, h2⟩ => ⟨h2, h1⟩)
  have hord_ge : ∀ k, (1 / 2 : ℝ) * ((H₁ (k + k₀)).edgeCountH : ℝ) ≤ (edgeCount (ordSub k) : ℝ) := by
    intro k
    have hcov : (H₁ (k + k₀)).subH.edgeFinset ⊆
        (revSub (k + k₀)).edgeFinset ∪ (ordSub k).edgeFinset := by
      intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u v =>
        rw [Finset.mem_union, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset]
        have hne := (H₁ (k + k₀)).hostG.proper ((H₁ (k + k₀)).subH_le he)
        by_cases huA : (H₁ (k + k₀)).hostG.side u = sideA
        · have hvnotA : (H₁ (k + k₀)).hostG.side v ≠ sideA := fun h => hne (huA.trans h.symm)
          rcases le_total ((S₁ (k + k₀)).SScore v) ((S₁ (k + k₀)).DeltaScore u) with h1 | h2
          · exact Or.inl ⟨he, fun _ => h1, fun hv => False.elim (hvnotA hv)⟩
          · exact Or.inr ⟨he, fun _ => h2, fun hv => False.elim (hvnotA hv)⟩
        · have hvA : (H₁ (k + k₀)).hostG.side v = sideA := by
            cases h1 : (H₁ (k + k₀)).hostG.side u <;> cases h2 : (H₁ (k + k₀)).hostG.side v <;>
              cases sideA <;> simp_all
          rcases le_total ((S₁ (k + k₀)).SScore u) ((S₁ (k + k₀)).DeltaScore v) with h1 | h2
          · exact Or.inl ⟨he, fun hu => False.elim (huA hu), fun _ => h1⟩
          · exact Or.inr ⟨he, fun hu => False.elim (huA hu), fun _ => h2⟩
    have hcard : (H₁ (k + k₀)).edgeCountH ≤ edgeCount (revSub (k + k₀)) + edgeCount (ordSub k) := by
      unfold PrunedHost.edgeCountH
      rw [edgeCount_eq_card_edgeFinset, edgeCount_eq_card_edgeFinset, edgeCount_eq_card_edgeFinset]
      exact le_trans (Finset.card_le_card hcov) (Finset.card_union_le _ _)
    have hreal : ((H₁ (k + k₀)).edgeCountH : ℝ) ≤
        (edgeCount (revSub (k + k₀)) : ℝ) + (edgeCount (ordSub k) : ℝ) := by exact_mod_cast hcard
    have hlt := hk₀ (k + k₀) (Nat.le_add_left k₀ k)
    linarith
  let H_ord : ∀ k, PrunedHost (n (φ k)) := fun k =>
    pruneEdgeSubgraph (H₁ (k + k₀)) (ordSub k) (filterSubHEdges_le _ _ _) (by norm_num) (hord_ge k)
  let S_ord : ∀ k, ScoreSystem (H_ord k) q := fun k =>
    (S₁ (k + k₀)).transport (pruneEdgeSubgraph_hostG _ _ _ _ _) (pruneEdgeSubgraph_d _ _ _ _ _)
  have hord_prop : ∀ k, IsOrderedHost (H_ord k) (S_ord k) sideA := by
    intro k u v hadj hu
    have h1 := (pruneEdgeSubgraph_subH_le _ _ _ _ _ hadj).2.1 hu
    simpa [S_ord, ScoreSystem.transport_DeltaScore, ScoreSystem.transport_SScore] using h1
  refine ⟨sideA, φ, H_ord, S_ord, hφ, hpendant_A,
    fun k => (pruneEdgeSubgraph_hostG _ _ _ _ _).trans (pruneEdgeSubgraph_hostG _ _ _ _ _),
    fun k => (pruneEdgeSubgraph_d _ _ _ _ _).trans (pruneEdgeSubgraph_d _ _ _ _ _),
    fun k => le_trans (le_trans (pruneEdgeSubgraph_subH_le _ _ _ _ _) (filterSubHEdges_le _ _ _))
      (hH₁_sub (k + k₀)),
    fun k => by rw [pruneEdgeSubgraph_c_lo]; linarith [hH₁_cedge (k + k₀)],
    fun k => by rw [pruneEdgeSubgraph_c_edge]; linarith [hH₁_cedge (k + k₀)],
    fun k => by rw [pruneEdgeSubgraph_c_hi]; exact hH₁_chi (k + k₀),
    fun k => hS₁_unif (k + k₀),
    hord_prop,
    fun k u hdeg hu => (hord_prop k).DeltaScore_le_inv_p hdeg hu⟩

/-! ### Bounded Candidate Sets Contradict Diffuseness and the `q = 2` Contradiction (§3.3) -/

/-- If `X` lies inside a `W`-measurable candidate set `Cand(W)` of cardinality at most `C₀` on a
subevent `E' ⊆ E` with probability `≥ ε₀ > 0` for all sufficiently large `k`, then `X` cannot be
`IsDiffuse` given `W` on `E` (`powers.tex`, Section 3.3). -/
theorem not_isDiffuse_of_bounded_candidate_set {S : ProbSeq} {β γ : ℕ → Type*}
    [∀ k, Fintype (β k)] [∀ k, Fintype (γ k)] [∀ k, DecidableEq (γ k)]
    {E E' : ∀ k, S.Ω k → Prop} {X : ∀ k, S.Ω k → γ k} {W : ∀ k, S.Ω k → β k}
    (hsub : ∀ k ω, E' k ω → E k ω)
    (Cand : ∀ k, β k → Finset (γ k)) {C₀ : ℕ} {ε₀ : ℝ} {k₀ : ℕ}
    (hε₀ : 0 < ε₀)
    (hE'_ge : ∀ k ≥ k₀, ε₀ ≤ prob (S.law k) (E' k))
    (hmem : ∀ k ω, E' k ω → X k ω ∈ Cand k (W k ω))
    (hcard : ∀ k ω, E' k ω → (Cand k (W k ω)).card ≤ C₀)
    (hdiff : IsDiffuse S E X W) : False := by
  classical
  have hC₀_pos : (0 : ℝ) < (C₀ : ℝ) + 1 := by positivity
  have hbest_ge : ∀ k ≥ k₀, ε₀ / ((C₀ : ℝ) + 1) ≤ bestPredSuccess (S.law k) (E k) (X k) (W k) := by
    intro k hk
    rw [div_le_iff₀ hC₀_pos]
    have hbound : prob (S.law k) (E' k) ≤
        ((C₀ : ℝ) + 1) * bestPredSuccess (S.law k) (E k) (X k) (W k) := by
      rw [← sum_prob_and_eq (S.law k) (E' k) (W k)]
      unfold bestPredSuccess
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun w _ => ?_
      by_cases hcard_w : (Cand k w).card ≤ C₀
      · have hsum_cand : prob (S.law k) (fun ω => E' k ω ∧ W k ω = w) ≤
            ∑ x ∈ Cand k w, prob (S.law k) (fun ω => (E k ω ∧ X k ω = x) ∧ W k ω = w) := by
          rw [← sum_prob_and_eq (S.law k) (fun ω => E' k ω ∧ W k ω = w) (X k)]
          have hzero : ∀ x ∈ Finset.univ \ Cand k w,
              prob (S.law k) (fun ω => (E' k ω ∧ W k ω = w) ∧ X k ω = x) = 0 := by
            intro x hx
            have hxnot : x ∉ Cand k w := (Finset.mem_sdiff.mp hx).2
            unfold prob
            refine Finset.sum_eq_zero fun ω _ => ?_
            split_ifs with h
            · exfalso
              have h1 := hmem k ω h.1.1
              rw [h.1.2, h.2] at h1
              exact hxnot h1
            · rfl
          have hsplit : ∑ x : γ k, prob (S.law k) (fun ω => (E' k ω ∧ W k ω = w) ∧ X k ω = x) =
              ∑ x ∈ Cand k w, prob (S.law k) (fun ω => (E' k ω ∧ W k ω = w) ∧ X k ω = x) := by
            rw [← Finset.sum_sdiff (Finset.subset_univ (Cand k w)),
              Finset.sum_eq_zero hzero, zero_add]
          rw [hsplit]
          refine Finset.sum_le_sum fun x _ => prob_mono (S.isProb k).1 ?_
          rintro ω ⟨⟨hE', hW⟩, hX⟩
          exact ⟨⟨hsub k ω hE', hX⟩, hW⟩
        have hper_x : ∀ x ∈ Cand k w,
            prob (S.law k) (fun ω => (E k ω ∧ X k ω = x) ∧ W k ω = w) ≤
              marginal (S.law k) (W k) w * maxCondAtom (S.law k) (E k) (X k) (W k) w := by
          intro x _
          rw [← marginal_mul_condProb (S.isProb k).1]
          exact mul_le_mul_of_nonneg_left
            (condAtom_le_maxCondAtom (S.law k) (E k) (X k) (W k) w x)
            (marginal_nonneg (S.isProb k).1 _ _)
        calc prob (S.law k) (fun ω => E' k ω ∧ W k ω = w)
            ≤ ∑ _x ∈ Cand k w,
                marginal (S.law k) (W k) w * maxCondAtom (S.law k) (E k) (X k) (W k) w :=
              le_trans hsum_cand (Finset.sum_le_sum hper_x)
          _ = ((Cand k w).card : ℝ) *
                (marginal (S.law k) (W k) w * maxCondAtom (S.law k) (E k) (X k) (W k) w) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((C₀ : ℝ) + 1) *
                (marginal (S.law k) (W k) w * maxCondAtom (S.law k) (E k) (X k) (W k) w) := by
              refine mul_le_mul_of_nonneg_right ?_
                (mul_nonneg (marginal_nonneg (S.isProb k).1 _ _)
                  (maxCondAtom_nonneg (S.isProb k).1 _ _ _ _))
              have : ((Cand k w).card : ℝ) ≤ (C₀ : ℝ) := by exact_mod_cast hcard_w
              linarith
      · have hzero : prob (S.law k) (fun ω => E' k ω ∧ W k ω = w) = 0 := by
          unfold prob
          refine Finset.sum_eq_zero fun ω _ => ?_
          split_ifs with h
          · exfalso
            have hc := hcard k ω h.1
            rw [h.2] at hc
            exact hcard_w hc
          · rfl
        rw [hzero]
        exact mul_nonneg hC₀_pos.le
          (mul_nonneg (marginal_nonneg (S.isProb k).1 _ _)
            (maxCondAtom_nonneg (S.isProb k).1 _ _ _ _))
    linarith [hE'_ge k hk]
  unfold IsDiffuse at hdiff
  rw [Metric.tendsto_atTop] at hdiff
  obtain ⟨k₁, hk₁⟩ := hdiff (ε₀ / ((C₀ : ℝ) + 1)) (div_pos hε₀ hC₀_pos)
  let k := max k₀ k₁
  have hlt := hk₁ k (le_max_right _ _)
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (bestPredSuccess_nonneg (S.isProb k).1 _ _ _)] at hlt
  linarith [hbest_ge k (le_max_left _ _)]

/-- Append a single vertex `y` to a `q`-tuple `f : Fin q → Fin n`. -/
def snocTuple {n q : ℕ} (f : Fin q → Fin n) (y : Fin n) : Fin (q + 1) → Fin n :=
  fun i => if h : i.1 < q then f ⟨i.1, h⟩ else y

/-- Joint law of a `q`-list `f` from kernel `K` plus one independent ordinary step `y`
from a stationary vertex `x` on host side `sideA` (`powers.tex`, Section 2.5, `eq:pendant`). -/
noncomputable def pendantStarLaw {n q : ℕ} (H : PrunedHost n) (sideA : Bool)
    (K : Fin n → (Fin q → Fin n) → ℝ) : (Fin n × (Fin q → Fin n) × Fin n) → ℝ :=
  fun p => H.nuClass sideA p.1 * K p.1 p.2.1 * H.transP p.1 p.2.2

/-- Joint law of an ordinary `m`-star from a stationary vertex `x` on host side `sideA`
(`powers.tex`, Section 2.5, `eq:pendant`). -/
noncomputable def ordinaryStarLaw {n m : ℕ} (H : PrunedHost n) (sideA : Bool) :
    (Fin n × (Fin m → Fin n)) → ℝ :=
  fun p => H.nuClass sideA p.1 * ∏ i : Fin m, H.transP p.1 (p.2 i)

/-- The pendant common-neighbour bound `eq:pendant` (`powers.tex`, Section 2.5) on host class
`sideA` for a sequence of pruned hosts `H`:
1. For any `G`-neighbour distinct `q`-list kernel `K` plus one ordinary `H`-step `Y`,
   `|N_G(f ∪ {Y})| ≤ C₀` holds outside arbitrarily small fixed mass.
2. For an ordinary `(q + 1)`-star `f` in `H`, `|N_G(f)| ≤ C₀` holds outside arbitrarily small
   fixed mass. -/
def PendantStarBound {n : ℕ → ℕ} (H : ∀ k, PrunedHost (n k)) (q : ℕ) (sideA : Bool) : Prop :=
  (∀ (K : ∀ k, Fin (n k) → (Fin q → Fin (n k)) → ℝ),
    (∀ k a, 0 < (H k).degH a → (H k).hostG.side a = sideA → IsProb (K k a)) →
    (∀ k a f, 0 < K k a f → IsNbrList (H k).hostG.graph a f) →
    ∀ η : ℝ, 0 < η → ∃ (C₀ : ℕ) (k₀ : ℕ), ∀ k ≥ k₀,
      prob (pendantStarLaw (H k) sideA (K k))
        (fun p => C₀ < (commonNbrs (H k).hostG.graph (snocTuple p.2.1 p.2.2)).card) ≤ η) ∧
  (∀ η : ℝ, 0 < η → ∃ (C₀ : ℕ) (k₀ : ℕ), ∀ k ≥ k₀,
    prob (ordinaryStarLaw (H k) sideA (m := q + 1))
      (fun p => C₀ < (commonNbrs (H k).hostG.graph p.2).card) ≤ η)

lemma conditionedListKernel_cast {n q j₁ j₂ : ℕ} {H : PrunedHost n} (S : ScoreSystem H q)
    (h : j₁ = j₂) (x : Fin n) (f : Fin j₁ → Fin n) :
    S.conditionedListKernel j₁ x f =
      S.conditionedListKernel j₂ x (fun i => f ⟨i.1, h ▸ i.2⟩) := by
  subst h
  rfl

/-- Contradiction for `q = 2` (`2 ≤ λ < 3`, `powers.tex`, Section 3.3) on an ordered host
sequence satisfying `eq:ordered` and `PendantStarBound` on class `A`. -/
theorem contradiction_q_eq_2_ordered {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ → ℕ}
    (H : ∀ k, PrunedHost (n k)) (S : ∀ k, ScoreSystem (H k) 2)
    (P : ConnectedPiece I) (origin : I) (flip sideA : Bool)
    {lam : ℝ} (hbal : P.SatisfiesBal lam)
    (hr_le : ∀ z : I, P.r z ≤ 2)
    (hpendant_q : ∀ z : I, P.IsPendant z → P.r z = 2)
    (hreg : DiffuseComponentHasFork P flip H)
    (hord : ∀ k, IsOrderedHost (H k) (S k) sideA)
    (hpendant_star : PendantStarBound H 2 sideA)
    {c_lo_min c_hi_max c_edge_min c_unif_min : ℝ}
    (hc_lo_min : 0 < c_lo_min) (hc_edge_min : 0 < c_edge_min) (hc_unif_min : 0 < c_unif_min)
    (hc_lo : ∀ k, c_lo_min ≤ (H k).c_lo)
    (hc_hi : ∀ k, (H k).c_hi ≤ c_hi_max)
    (hc_edge : ∀ k, c_edge_min ≤ (H k).c_edge)
    (hc_unif : ∀ k, c_unif_min ≤ (S k).c_unif)
    (hp1 : ∀ k, (H k).p ≤ 1)
    (hM_top : Tendsto (fun k => (H k).M lam) atTop atTop) : False := by
  classical
  let L : ∀ k, LabelScheme (H k) P flip := fun k => prelimLabelScheme (H k) (S k) P flip hr_le
  let C_lbl_max : ℝ := max (max 1 c_unif_min⁻¹) (c_hi_max / c_lo_min ^ 2)
  have hC : ∀ k, (L k).C_lbl ≤ C_lbl_max := fun k =>
    prelimLabelScheme_C_lbl_le (H k) (S k) P flip hr_le hc_lo_min hc_unif_min
      (hc_lo k) (hc_hi k) (hc_unif k)
  let E₀ : ∀ k, ((I → Fin (n k)) × LabelTuple P (n k)) → Prop := fun k ω =>
    TwoStepMono P origin (classScore (S k) sideA) ω.1 ∧
      0 < walkLabelLaw (H k) P origin flip (L k) ω
  have hE₀ : PositiveEvent (walkLabelProbSeq H P origin flip L) E₀ := by
    rcases two_step_monotone_positive_event H P origin flip L
        (fun k => classScore (S k) sideA) with ⟨ε, hε, hge⟩
    refine ⟨ε, hε, fun k => ?_⟩
    change ε ≤ prob (walkLabelLaw (H k) P origin flip (L k)) (E₀ k)
    rw [prob_and_law_pos_eq (walkLabelLaw_nonneg _ _ _ _ _)]
    exact hge k
  obtain ⟨P_set, V, x, φ, g, hφ, hpos, hdiff, hVc, hxV, hxdeg, hexP, hch_ne, hch_sub⟩ :=
    exists_deepest_diffuse_fork H P origin flip hbal hreg H
      (fun _ => rfl) (fun _ => rfl) (fun _ => le_rfl) L
      hc_lo_min hc_edge_min hc_lo hc_hi hc_edge hC
      (fun k _ _ _ hf => prelimLabelScheme_K_inj (H k) (S k) P flip hr_le hf)
      hp1 hM_top E₀ hE₀
  let PSeq := (walkLabelProbSeq H P origin flip L).subseq φ
  let E : ∀ k, PSeq.Ω k → Prop := fun k ω => E₀ (φ k) ω ∧ ∀ z ∈ P_set, ω.1 z = g k ω.2 z
  have hdiff_x : IsDiffuse PSeq E (fun k ω => ω.1 x) (fun k ω => ω.2) := hdiff x (hVc.2.1 hxV)
  by_cases hxA : xor (P.isA x) flip = sideA
  · -- Case 1: Fork `x` lies in class `A`. Apply the pendant test `eq:pendant` (`r_x = 1` or `2`).
    rcases hpos with ⟨ε, hε, hE_ge⟩
    have hrx_cases : P.r x = 1 ∨ P.r x = 2 := by
      have h1 := P.r_pos x; have h2 := hr_le x; omega
    rcases hrx_cases with hrx1 | hrx2
    · -- Subcase `r_x = 1`: ordinary 3-star from `x` using `f_x 0` and two observed neighbours `u₁ ≠ u₂`.
      obtain ⟨u₁, hu₁, u₂, hu₂, hu12⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by norm_num) hxdeg)
      have hadj1 : P.tree.Adj x u₁ :=
        (SimpleGraph.mem_neighborFinset P.tree x u₁).mp (Finset.mem_sdiff.mp hu₁).1
      have hadj2 : P.tree.Adj x u₂ :=
        (SimpleGraph.mem_neighborFinset P.tree x u₂).mp (Finset.mem_sdiff.mp hu₂).1
      have hu₁P : u₁ ∈ P_set := hexP u₁ hu₁
      have hu₂P : u₂ ∈ P_set := hexP u₂ hu₂
      obtain ⟨C₀, k₀, hk₀⟩ := hpendant_star.2 (ε / 2) (by linarith)
      let star3 : ∀ k, ((I → Fin (n k)) × LabelTuple P (n k)) → Fin (n k) × (Fin 3 → Fin (n k)) :=
        fun _ ω => (ω.1 x, fun i : Fin 3 =>
          if i.1 = 0 then ω.2 x ⟨0, P.r_pos x⟩
          else if i.1 = 1 then ω.1 u₁
          else ω.1 u₂)
      have hmarg3 : ∀ k,
          marginal (walkLabelLaw (H k) P origin flip (L k)) (star3 k) =
            ordinaryStarLaw (H k) sideA (m := 3) := by
        intro k
        funext ⟨a, tup⟩
        have hiff : ∀ ω : (I → Fin (n k)) × LabelTuple P (n k),
            star3 k ω = (a, tup) ↔
              (ω.1 x, ω.2 x, ω.1 u₁, ω.1 u₂) = (a, (fun _ => tup 0), tup 1, tup 2) := by
          intro ω
          constructor
          · intro h
            have h1 : ω.1 x = a := congrArg Prod.fst h
            have h2 := congrArg Prod.snd h
            have ht0 : ω.2 x ⟨0, P.r_pos x⟩ = tup 0 := by
              have := congrFun h2 0; simpa [star3] using this
            have ht1 : ω.1 u₁ = tup 1 := by
              have := congrFun h2 1; simpa [star3] using this
            have ht2 : ω.1 u₂ = tup 2 := by
              have := congrFun h2 2; simpa [star3] using this
            refine Prod.ext h1 (Prod.ext ?_ (Prod.ext ht1 ht2))
            funext i
            have hi : i = ⟨0, P.r_pos x⟩ := Fin.ext (by omega)
            dsimp only
            rw [hi, ht0]
          · intro h
            have h1 : ω.1 x = a := congrArg Prod.fst h
            have hfx : ω.2 x = fun _ => tup 0 := congrArg (fun p => p.2.1) h
            have ht1 : ω.1 u₁ = tup 1 := congrArg (fun p => p.2.2.1) h
            have ht2 : ω.1 u₂ = tup 2 := congrArg (fun p => p.2.2.2) h
            refine Prod.ext h1 ?_
            funext i
            fin_cases i
            · simp [star3, hfx]
            · simp [star3, ht1]
            · simp [star3, ht2]
        have hEq : marginal (walkLabelLaw (H k) P origin flip (L k)) (star3 k) (a, tup) =
            marginal (walkLabelLaw (H k) P origin flip (L k))
              (fun ω => (ω.1 x, ω.2 x, ω.1 u₁, ω.1 u₂)) (a, (fun _ => tup 0), tup 1, tup 2) := by
          rw [marginal_eq_prob, marginal_eq_prob]
          exact prob_congr (fun _ => rfl) hiff
        rw [hEq, walkLabelLaw_two_star_marginal (H k) P origin flip (L k) hadj1 hadj2 hu12, hxA]
        unfold ordinaryStarLaw
        rw [Fin.prod_univ_three]
        have hnot2 : ¬(2 ≤ P.r x) := by omega
        have hK_eq : (L k).K x a (fun _ => tup 0) = (H k).transP a (tup 0) := by
          dsimp only [L, prelimLabelScheme]
          rw [dite_eq_right hnot2]
        rw [hK_eq]
        ring
      let E' : ∀ k, PSeq.Ω k → Prop := fun k ω =>
        E k ω ∧ (commonNbrs (H (φ k)).hostG.graph (star3 (φ k) ω).2).card ≤ C₀
      let Cand : ∀ k, LabelTuple P (n (φ k)) → Finset (Fin (n (φ k))) := fun k f =>
        commonNbrs (H (φ k)).hostG.graph (fun i : Fin 3 =>
          if i.1 = 0 then f x ⟨0, P.r_pos x⟩
          else if i.1 = 1 then g k f u₁
          else g k f u₂)
      have hE'_ge : ∀ k ≥ k₀, ε / 2 ≤ prob (PSeq.law k) (E' k) := by
        intro k hk
        have hbad : prob (PSeq.law k)
            (fun ω => C₀ < (commonNbrs (H (φ k)).hostG.graph (star3 (φ k) ω).2).card) ≤ ε / 2 := by
          change prob (walkLabelLaw (H (φ k)) P origin flip (L (φ k)))
            (fun ω => C₀ < (commonNbrs (H (φ k)).hostG.graph (star3 (φ k) ω).2).card) ≤ ε / 2
          rw [prob_comp_eq_prob_marginal _ (star3 (φ k))
            (fun p => C₀ < (commonNbrs (H (φ k)).hostG.graph p.2).card), hmarg3 (φ k)]
          exact hk₀ (φ k) (le_trans hk (hφ.id_le k))
        have hadd := prob_add_prob_and_not (PSeq.law k) (E k)
          (fun ω => (commonNbrs (H (φ k)).hostG.graph (star3 (φ k) ω).2).card ≤ C₀)
        have hle := prob_and_le_right (PSeq.isProb k).1 (E k)
          (fun ω => ¬((commonNbrs (H (φ k)).hostG.graph (star3 (φ k) ω).2).card ≤ C₀))
        have hcongr : prob (PSeq.law k)
            (fun ω => ¬((commonNbrs (H (φ k)).hostG.graph (star3 (φ k) ω).2).card ≤ C₀)) =
            prob (PSeq.law k)
              (fun ω => C₀ < (commonNbrs (H (φ k)).hostG.graph (star3 (φ k) ω).2).card) :=
          prob_congr (fun _ => rfl) (fun _ => not_le)
        linarith [hE_ge k]
      have hcand_eq : ∀ k ω, E' k ω →
          Cand k ω.2 = commonNbrs (H (φ k)).hostG.graph (star3 (φ k) ω).2 := by
        intro k ω hω
        dsimp only [Cand, star3]
        congr 1
        funext i
        fin_cases i
        · simp
        · simp [hω.1.2 u₁ hu₁P]
        · simp [hω.1.2 u₂ hu₂P]
      refine not_isDiffuse_of_bounded_candidate_set (S := PSeq) (E := E) (E' := E')
        (X := fun _ ω => ω.1 x) (W := fun _ ω => ω.2) (fun _ _ h => h.1) Cand (C₀ := C₀)
        (ε₀ := ε / 2) (k₀ := k₀) (by linarith) hE'_ge ?_ ?_ hdiff_x
      · intro k ω hω
        rw [hcand_eq k ω hω]
        have hsupp := walkLabelLaw_pos_properties (H (φ k)) P origin flip (L (φ k)) hω.1.1.2
        have hnot2 : ¬(2 ≤ P.r x) := by omega
        have hK_pos : 0 < (H (φ k)).transP (ω.1 x) (ω.2 x ⟨0, P.r_pos x⟩) := by
          have h1 := hsupp.2.2 x
          dsimp only [L, prelimLabelScheme] at h1
          rwa [dite_eq_right hnot2] at h1
        have hadj0 : (H (φ k)).hostG.graph.Adj (ω.1 x) (ω.2 x ⟨0, P.r_pos x⟩) :=
          (H (φ k)).subH_le ((H (φ k)).adj_of_transP_pos hK_pos)
        have hadj_u1 : (H (φ k)).hostG.graph.Adj (ω.1 x) (ω.1 u₁) :=
          (H (φ k)).subH_le (hsupp.2.1 x u₁ hadj1)
        have hadj_u2 : (H (φ k)).hostG.graph.Adj (ω.1 x) (ω.1 u₂) :=
          (H (φ k)).subH_le (hsupp.2.1 x u₂ hadj2)
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
        fin_cases i
        · simpa [star3] using hadj0
        · simpa [star3] using hadj_u1
        · simpa [star3] using hadj_u2
      · intro k ω hω
        rw [hcand_eq k ω hω]
        exact hω.2
    · -- Subcase `r_x = 2`: conditioned 2-list at `x` plus one observed neighbour `u₁`.
      have hne_ext : (P.tree.neighborFinset x \ V).Nonempty := Finset.card_pos.mp (by omega)
      rcases hne_ext with ⟨u₁, hu₁⟩
      have hadj1 : P.tree.Adj x u₁ :=
        (SimpleGraph.mem_neighborFinset P.tree x u₁).mp (Finset.mem_sdiff.mp hu₁).1
      have hu₁P : u₁ ∈ P_set := hexP u₁ hu₁
      obtain ⟨C₀, k₀, hk₀⟩ := hpendant_star.1 (fun k => (S k).conditionedListKernel 2)
        (fun k a _ _ => (S k).conditionedListKernel_isProb le_rfl le_rfl a)
        (fun k a f hf => (S k).conditionedListKernel_support le_rfl le_rfl a hf)
        (ε / 2) (by linarith)
      let cast2 : ∀ {m : ℕ}, (Fin (P.r x) → Fin m) → (Fin 2 → Fin m) :=
        fun f i => f ⟨i.1, by omega⟩
      let uncast2 : ∀ {m : ℕ}, (Fin 2 → Fin m) → (Fin (P.r x) → Fin m) :=
        fun f i => f ⟨i.1, by omega⟩
      let star2 : ∀ k, ((I → Fin (n k)) × LabelTuple P (n k)) →
          Fin (n k) × (Fin 2 → Fin (n k)) × Fin (n k) :=
        fun _ ω => (ω.1 x, cast2 (ω.2 x), ω.1 u₁)
      have hmarg2 : ∀ k,
          marginal (walkLabelLaw (H k) P origin flip (L k)) (star2 k) =
            pendantStarLaw (H k) sideA ((S k).conditionedListKernel 2) := by
        intro k
        funext ⟨a, fx2, b₁⟩
        have hiff : ∀ ω : (I → Fin (n k)) × LabelTuple P (n k),
            star2 k ω = (a, fx2, b₁) ↔ (ω.1 x, ω.2 x, ω.1 u₁) = (a, uncast2 fx2, b₁) := by
          intro ω
          constructor
          · intro h
            have h1 : ω.1 x = a := congrArg Prod.fst h
            have h2 : cast2 (ω.2 x) = fx2 := congrArg (fun p => p.2.1) h
            have h3 : ω.1 u₁ = b₁ := congrArg (fun p => p.2.2) h
            refine Prod.ext h1 (Prod.ext ?_ h3)
            funext i
            have := congrFun h2 ⟨i.1, by omega⟩
            simpa [cast2, uncast2] using this
          · intro h
            have h1 : ω.1 x = a := congrArg Prod.fst h
            have h2 : ω.2 x = uncast2 fx2 := congrArg (fun p => p.2.1) h
            have h3 : ω.1 u₁ = b₁ := congrArg (fun p => p.2.2) h
            refine Prod.ext h1 (Prod.ext ?_ h3)
            funext i
            dsimp only [star2, cast2]
            rw [h2]
        have hEq : marginal (walkLabelLaw (H k) P origin flip (L k)) (star2 k) (a, fx2, b₁) =
            marginal (walkLabelLaw (H k) P origin flip (L k))
              (fun ω => (ω.1 x, ω.2 x, ω.1 u₁)) (a, uncast2 fx2, b₁) := by
          rw [marginal_eq_prob, marginal_eq_prob]
          exact prob_congr (fun _ => rfl) hiff
        rw [hEq, walkLabelLaw_one_star_marginal (H k) P origin flip (L k) hadj1, hxA]
        unfold pendantStarLaw
        have h2 : 2 ≤ P.r x := by omega
        have hK_eq : (L k).K x a (uncast2 fx2) = (S k).conditionedListKernel 2 a fx2 := by
          dsimp only [L, prelimLabelScheme]
          rw [dite_eq_left h2, conditionedListKernel_cast (S k) hrx2 a (uncast2 fx2)]
        rw [hK_eq]
      let E' : ∀ k, PSeq.Ω k → Prop := fun k ω =>
        E k ω ∧ (commonNbrs (H (φ k)).hostG.graph (snocTuple (cast2 (ω.2 x)) (ω.1 u₁))).card ≤ C₀
      let Cand : ∀ k, LabelTuple P (n (φ k)) → Finset (Fin (n (φ k))) := fun k f =>
        commonNbrs (H (φ k)).hostG.graph (snocTuple (cast2 (f x)) (g k f u₁))
      have hE'_ge : ∀ k ≥ k₀, ε / 2 ≤ prob (PSeq.law k) (E' k) := by
        intro k hk
        have hbad : prob (PSeq.law k)
            (fun ω => C₀ < (commonNbrs (H (φ k)).hostG.graph
              (snocTuple (cast2 (ω.2 x)) (ω.1 u₁))).card) ≤ ε / 2 := by
          change prob (walkLabelLaw (H (φ k)) P origin flip (L (φ k)))
            (fun ω => C₀ < (commonNbrs (H (φ k)).hostG.graph
              (snocTuple (star2 (φ k) ω).2.1 (star2 (φ k) ω).2.2)).card) ≤ ε / 2
          rw [prob_comp_eq_prob_marginal _ (star2 (φ k))
            (fun p => C₀ < (commonNbrs (H (φ k)).hostG.graph (snocTuple p.2.1 p.2.2)).card),
            hmarg2 (φ k)]
          exact hk₀ (φ k) (le_trans hk (hφ.id_le k))
        have hadd := prob_add_prob_and_not (PSeq.law k) (E k)
          (fun ω => (commonNbrs (H (φ k)).hostG.graph
            (snocTuple (cast2 (ω.2 x)) (ω.1 u₁))).card ≤ C₀)
        have hle := prob_and_le_right (PSeq.isProb k).1 (E k)
          (fun ω => ¬((commonNbrs (H (φ k)).hostG.graph
            (snocTuple (cast2 (ω.2 x)) (ω.1 u₁))).card ≤ C₀))
        have hcongr : prob (PSeq.law k)
            (fun ω => ¬((commonNbrs (H (φ k)).hostG.graph
              (snocTuple (cast2 (ω.2 x)) (ω.1 u₁))).card ≤ C₀)) =
            prob (PSeq.law k)
              (fun ω => C₀ < (commonNbrs (H (φ k)).hostG.graph
                (snocTuple (cast2 (ω.2 x)) (ω.1 u₁))).card) :=
          prob_congr (fun _ => rfl) (fun _ => not_le)
        linarith [hE_ge k]
      have hcand_eq : ∀ k ω, E' k ω →
          Cand k ω.2 = commonNbrs (H (φ k)).hostG.graph (snocTuple (cast2 (ω.2 x)) (ω.1 u₁)) := by
        intro k ω hω
        dsimp only [Cand]
        rw [hω.1.2 u₁ hu₁P]
      refine not_isDiffuse_of_bounded_candidate_set (S := PSeq) (E := E) (E' := E')
        (X := fun _ ω => ω.1 x) (W := fun _ ω => ω.2) (fun _ _ h => h.1) Cand (C₀ := C₀)
        (ε₀ := ε / 2) (k₀ := k₀) (by linarith) hE'_ge ?_ ?_ hdiff_x
      · intro k ω hω
        rw [hcand_eq k ω hω]
        have hsupp := walkLabelLaw_pos_properties (H (φ k)) P origin flip (L (φ k)) hω.1.1.2
        have h2 : 2 ≤ P.r x := by omega
        have hK_pos : 0 < (S (φ k)).conditionedListKernel (P.r x) (ω.1 x) (ω.2 x) := by
          have h1 := hsupp.2.2 x
          dsimp only [L, prelimLabelScheme] at h1
          rwa [dite_eq_left h2] at h1
        have hnbr := ((S (φ k)).conditionedListKernel_support h2 (hr_le x) (ω.1 x) hK_pos).2
        have hadj_u1 : (H (φ k)).hostG.graph.Adj (ω.1 x) (ω.1 u₁) :=
          (H (φ k)).subH_le (hsupp.2.1 x u₁ hadj1)
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
        unfold snocTuple
        split_ifs with hi
        · exact hnbr ⟨i.1, by omega⟩
        · exact hadj_u1
      · intro k ω hω
        rw [hcand_eq k ω hω]
        exact hω.2
  · -- Case 2: Fork `x` lies in class `B`. Any child `y` lies in `A`, and `eq:ordered` + `TwoStepMono`
    -- yields a pendant `w ∈ J` with `S(Y) ≤ B_w(X_w) ≤ ∏_{z ∈ J} B_z(X_z)`, contradicting `eq:one`.
    rcases hch_ne with ⟨y, hy_mem⟩
    have hy_ch : y ∈ P.children origin x := (Finset.mem_sdiff.mp hy_mem).1
    have hJ_sub : P.downSubtree origin y ⊆ P_set := hch_sub y hy_mem
    obtain ⟨w, hwJ, hwpend⟩ := P.exists_pendant_in_downSubtree origin y
    have hwrq : P.r w = 2 := hpendant_q w hwpend
    have hyA : xor (P.isA y) flip = sideA := by
      have hadj : P.tree.Adj x y := ((P.mem_children_iff origin x y).mp hy_ch).1
      have hdiff_side := P.proper hadj
      cases h1 : P.isA x <;> cases h2 : P.isA y <;> cases flip <;> cases sideA <;> simp_all
    apply contradiction_of_one_side_dom (fun k => H (φ k)) (fun k => S (φ k)) P flip
      (fun k => L (φ k)) hbal hy_ch hc_lo_min (fun k => hc_lo (φ k)) (fun k => hC (φ k))
      (fun k => hp1 (φ k)) (hM_top.comp hφ.tendsto_atTop) E hpos g
      (fun k ω hω z hzJ => hω.2 z (hJ_sub hzJ)) hdiff_x
    intro k ω hω
    have hmono := hω.1.1
    have hsupp := walkLabelLaw_pos_properties (H (φ k)) P origin flip (L (φ k)) hω.1.2
    have hprod_ge : (L (φ k)).B w (ω.1 w) ≤
        ∏ z ∈ P.downSubtree origin y, (L (φ k)).B z (ω.1 z) := by
      rw [← Finset.mul_prod_erase _ _ hwJ]
      have hrest : 1 ≤ ∏ z ∈ (P.downSubtree origin y).erase w, (L (φ k)).B z (ω.1 z) :=
        one_le_prod_real _ fun z _ => prelimLabelScheme_B_ge_one _ _ _ _ _ z _
      have hBw_nn : 0 ≤ (L (φ k)).B w (ω.1 w) := ((L (φ k)).B_pos w _).le
      nlinarith
    have hBw_ge : classScore (S (φ k)) sideA (ω.1 w) ≤ (L (φ k)).B w (ω.1 w) := by
      rw [prelimLabelScheme_B_of_r_eq_q _ _ _ _ _ hwrq]
      exact classScore_le_DeltaScore _ _ _
    have hdesc_yw : P.IsDescendant origin y w := (P.mem_downSubtree_iff origin y w).mp hwJ
    have hy_hostA : (H (φ k)).hostG.side (ω.1 y) = sideA := by
      rw [(hsupp.1 y).2, hyA]
    have hSy_le : (S (φ k)).SScore (ω.1 y) ≤ classScore (S (φ k)) sideA (ω.1 w) := by
      by_cases hsame : P.isA y = P.isA w
      · have hle_cs := twoStepMono_le_of_isDescendant_same_side hmono hdesc_yw hsame
        have hcs_y : classScore (S (φ k)) sideA (ω.1 y) = (S (φ k)).DeltaScore (ω.1 y) :=
          ite_eq_left hy_hostA
        rw [hcs_y] at hle_cs
        exact le_trans ((S (φ k)).SScore_le_DeltaScore (ω.1 y)) hle_cs
      · obtain ⟨c, hc, _, _, hcle⟩ :=
          twoStepMono_child_le_of_isDescendant_opp_side hmono hdesc_yw hsame
        have hy_adj_c : (H (φ k)).subH.Adj (ω.1 y) (ω.1 c) :=
          hsupp.2.1 y c ((P.mem_children_iff origin y c).mp hc).1
        have hc_notA : (H (φ k)).hostG.side (ω.1 c) ≠ sideA := by
          have hne := (H (φ k)).hostG.proper ((H (φ k)).subH_le hy_adj_c)
          intro hcA; exact hne (hy_hostA.trans hcA.symm)
        have hcs_c : classScore (S (φ k)) sideA (ω.1 c) = (S (φ k)).SScore (ω.1 c) :=
          ite_eq_right hc_notA
        have hord_yc : (S (φ k)).DeltaScore (ω.1 y) ≤ (S (φ k)).SScore (ω.1 c) :=
          hord (φ k) (ω.1 y) (ω.1 c) hy_adj_c hy_hostA
        exact le_trans ((S (φ k)).SScore_le_DeltaScore (ω.1 y))
          (le_trans hord_yc (by rwa [← hcs_c]))
    exact le_trans hSy_le (le_trans hBw_ge hprod_ge)

/-- Complete `q = 2` (`2 ≤ λ < 3`) contradiction (`powers.tex`, Section 3.3): combines
`ordered_host_and_pendant_in_A` with `contradiction_q_eq_2_ordered` directly on an unordered
pruned-host sequence. -/
theorem contradiction_q_eq_2 {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ → ℕ}
    (H : ∀ k, PrunedHost (n k)) (S : ∀ k, ScoreSystem (H k) 2)
    (P : ConnectedPiece I) (origin : I) (flip : Bool)
    {lam : ℝ} (hbal : P.SatisfiesBal lam)
    (hr_le : ∀ z : I, P.r z ≤ 2)
    (hpendant_q : ∀ z : I, P.IsPendant z → P.r z = 2)
    (hreg : DiffuseComponentHasFork P flip H)
    (hpendant_star : ∀ (sideA : Bool),
      (∃ z : I, P.IsPendant z ∧ xor (P.isA z) flip = sideA) →
      ∀ (φ : ℕ → ℕ), StrictMono φ →
      ∀ (H' : ∀ k, PrunedHost (n (φ k))),
        (∀ k, (H' k).hostG = (H (φ k)).hostG) →
        (∀ k, (H' k).d = (H (φ k)).d) →
        (∀ k, (H' k).subH ≤ (H (φ k)).subH) →
        ∀ (c_lo' c_edge' : ℝ), 0 < c_lo' → 0 < c_edge' →
        (∀ k, c_lo' ≤ (H' k).c_lo) → (∀ k, c_edge' ≤ (H' k).c_edge) →
        PendantStarBound H' 2 sideA)
    {c_lo_min c_hi_max c_edge_min c_unif_min : ℝ}
    (hc_lo_min : 0 < c_lo_min) (hc_edge_min : 0 < c_edge_min) (hc_unif_min : 0 < c_unif_min)
    (hc_lo : ∀ k, c_lo_min ≤ (H k).c_lo)
    (hc_hi : ∀ k, (H k).c_hi ≤ c_hi_max)
    (hc_edge : ∀ k, c_edge_min ≤ (H k).c_edge)
    (hc_unif : ∀ k, c_unif_min ≤ (S k).c_unif)
    (hp1 : ∀ k, (H k).p ≤ 1)
    (hM_top : Tendsto (fun k => (H k).M lam) atTop atTop) : False := by
  obtain ⟨sideA, φ, H_ord, S_ord, hφ, hpA, hG, hd, hsub, hclo, hcedge, hchi, hunif, hord, _⟩ :=
    ordered_host_and_pendant_in_A H S P origin flip hbal hr_le hpendant_q hreg
      hc_lo_min hc_edge_min hc_unif_min hc_lo hc_hi hc_edge hc_unif hp1 hM_top
  have hreg_ord : DiffuseComponentHasFork P flip H_ord := by
    intro ψ hψ H' hG' hd' hsub' c_lo' c_edge' hc_lo' hc_edge' hclo' hcedge' origin' L' C_max hC' hK_inj' E' hE' V hV hdiff'
    exact hreg (φ ∘ ψ) (hφ.comp hψ) H'
      (fun k => (hG' k).trans (hG (ψ k)))
      (fun k => (hd' k).trans (hd (ψ k)))
      (fun k => le_trans (hsub' k) (hsub (ψ k)))
      c_lo' c_edge' hc_lo' hc_edge' hclo' hcedge' origin' L' C_max hC' hK_inj' E' hE' V hV hdiff'
  have hstar_ord : PendantStarBound H_ord 2 sideA :=
    hpendant_star sideA hpA φ hφ H_ord hG hd hsub (c_edge_min / 16) (c_edge_min / 16)
      (by linarith) (by linarith) hclo hcedge
  have hp1_ord : ∀ k, (H_ord k).p ≤ 1 := fun k => by
    have : (H_ord k).p = (H (φ k)).p := by unfold PrunedHost.p; rw [hd k]
    rw [this]; exact hp1 (φ k)
  have hM_ord : Tendsto (fun k => (H_ord k).M lam) atTop atTop :=
    (hM_top.comp hφ.tendsto_atTop).congr fun k => by
      dsimp only [Function.comp_def]; unfold PrunedHost.M PrunedHost.p; rw [hd k]
  exact contradiction_q_eq_2_ordered H_ord S_ord P origin flip sideA hbal hr_le hpendant_q
    hreg_ord hord hstar_ord (by linarith) (by linarith) hc_unif_min hclo hchi hcedge hunif
    hp1_ord hM_ord

/-! ## Section 5: Section 4 Label Laws, Common Threshold (`lem:rank`), and Sorted First Labels (§§4–4.1) -/

/-! ### Head–Tail Tuple Equivalence and the Section 4 Label Scheme (`mainLabelScheme`) -/

/-- Canonical equivalence splitting a nonempty tuple `Fin m → α` (`m ≥ 1`) into its first entry
`f 0` and the remaining `m - 1` entries. -/
def finHeadTailEquiv {m : ℕ} (hm : 1 ≤ m) (α : Type*) :
    (Fin m → α) ≃ α × (Fin (m - 1) → α) where
  toFun f := (f ⟨0, hm⟩, fun i => f ⟨i.1 + 1, by omega⟩)
  invFun p i := if h : i.1 = 0 then p.1 else p.2 ⟨i.1 - 1, by omega⟩
  left_inv f := by
    funext i
    by_cases h : i.1 = 0
    · dsimp only
      rw [dite_eq_left h]
      congr 1
      exact Fin.ext h.symm
    · dsimp only
      rw [dite_eq_right h]
      congr 1
      exact Fin.ext (by dsimp only; omega)
  right_inv p := by
    refine Prod.ext rfl ?_
    funext i
    dsimp only
    rw [dite_eq_right (Nat.succ_ne_zero i.1)]
    congr 1

/-- Kernel for the remaining `r - 1` labels at a class-`B` position (`powers.tex`, Section 4):
a conditioned `(r - 1)`-list when `r ≥ 3`, and independent ordinary steps when `r ≤ 2`
(empty product `1` for `r = 1`, single ordinary step for `r = 2`). -/
noncomputable def mainB_restKernel {n q : ℕ} (H : PrunedHost n) (S : ScoreSystem H q)
    (r : ℕ) (x : Fin n) (g : Fin (r - 1) → Fin n) : ℝ :=
  if 3 ≤ r then S.conditionedListKernel (r - 1) x g
  else ∏ i : Fin (r - 1), H.transP x (g i)

/-- Comparison probability for the remaining `r - 1` labels at a class-`B` position. -/
noncomputable def mainB_restRho {n q : ℕ} (H : PrunedHost n) (S : ScoreSystem H q)
    (sideA : Bool) (r : ℕ) (g : Fin (r - 1) → Fin n) : ℝ :=
  if 3 ≤ r then S.mu (!sideA) (r - 1) g
  else ∏ i : Fin (r - 1), H.nuClass sideA (g i)

lemma mainB_restKernel_nonneg {n q : ℕ} (H : PrunedHost n) (S : ScoreSystem H q)
    {r : ℕ} (hrq : r ≤ q) (x : Fin n) (g : Fin (r - 1) → Fin n) :
    0 ≤ mainB_restKernel H S r x g := by
  unfold mainB_restKernel
  by_cases h3 : 3 ≤ r
  · rw [ite_eq_left h3]
    exact (S.conditionedListKernel_isProb (by omega) (by omega) x).1 g
  · rw [ite_eq_right h3]
    exact Finset.prod_nonneg fun _ _ => H.transP_nonneg x _

lemma mainB_restKernel_isProb {n q : ℕ} (H : PrunedHost n) (S : ScoreSystem H q)
    {r : ℕ} (hrq : r ≤ q) {x : Fin n} (hx : 0 < H.degH x) :
    IsProb (mainB_restKernel H S r x) := by
  unfold mainB_restKernel
  by_cases h3 : 3 ≤ r
  · refine ⟨fun g => by dsimp only; rw [ite_eq_left h3]; exact (S.conditionedListKernel_isProb (by omega) (by omega) x).1 g, ?_⟩
    simp_rw [ite_eq_left h3]
    exact (S.conditionedListKernel_isProb (by omega) (by omega) x).2
  · refine ⟨fun g => by dsimp only; rw [ite_eq_right h3]; exact Finset.prod_nonneg fun _ _ => H.transP_nonneg x _, ?_⟩
    simp_rw [ite_eq_right h3]
    rw [← Fintype.prod_sum (fun (_ : Fin (r - 1)) (v : Fin n) => H.transP x v)]
    exact Finset.prod_eq_one fun _ _ => (H.transP_isProb_of_degH_pos hx).2

lemma mainB_restKernel_nbrs {n q : ℕ} (H : PrunedHost n) (S : ScoreSystem H q)
    {r : ℕ} (hrq : r ≤ q) {x : Fin n} {g : Fin (r - 1) → Fin n}
    (hg : 0 < mainB_restKernel H S r x g) :
    ∀ i : Fin (r - 1), H.hostG.graph.Adj x (g i) := by
  unfold mainB_restKernel at hg
  by_cases h3 : 3 ≤ r
  · rw [ite_eq_left h3] at hg
    exact (S.conditionedListKernel_support (by omega) (by omega) x hg).2
  · rw [ite_eq_right h3] at hg
    intro i
    have hi_pos : 0 < H.transP x (g i) := by
      by_contra h0
      have heq0 : H.transP x (g i) = 0 := le_antisymm (not_lt.mp h0) (H.transP_nonneg x _)
      have hp0 : ∏ j : Fin (r - 1), H.transP x (g j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) heq0
      linarith
    exact H.subH_le (H.adj_of_transP_pos hi_pos)

lemma mainB_restRho_isProb {n q : ℕ} (H : PrunedHost n) (S : ScoreSystem H q)
    (sideA : Bool) {r : ℕ} (hrq : r ≤ q) :
    IsProb (mainB_restRho H S sideA r) := by
  unfold mainB_restRho
  by_cases h3 : 3 ≤ r
  · refine ⟨fun g => by dsimp only; rw [ite_eq_left h3]; exact (S.mu_isProb (!sideA) (r - 1) (by omega) (by omega)).1 g, ?_⟩
    simp_rw [ite_eq_left h3]
    exact (S.mu_isProb (!sideA) (r - 1) (by omega) (by omega)).2
  · refine ⟨fun g => by dsimp only; rw [ite_eq_right h3]; exact Finset.prod_nonneg fun _ _ => H.nuClass_nonneg sideA _, ?_⟩
    simp_rw [ite_eq_right h3]
    rw [← Fintype.prod_sum (fun (_ : Fin (r - 1)) (v : Fin n) => H.nuClass sideA v)]
    exact Finset.prod_eq_one fun _ _ => (H.nuClass_isProb sideA).2

/-- Helper `eq:label` bound for `m` independent ordinary steps on host side `b_x`. -/
private lemma prod_transP_bound {n m : ℕ} (H : PrunedHost n) (b_x : Bool)
    {x : Fin n} (hx : H.hostG.side x = b_x) (f : Fin m → Fin n) :
    (∏ i : Fin m, H.transP x (f i)) ≤
      (H.c_hi / H.c_lo ^ 2) ^ m * (H.p ^ m)⁻¹ * ∏ i : Fin m, H.nuClass (!b_x) (f i) := by
  have hper : ∀ i : Fin m,
      H.transP x (f i) ≤ (H.c_hi / H.c_lo ^ 2) * H.p⁻¹ * H.nuClass (!b_x) (f i) := by
    intro i
    have h1 := ordinaryLabelKernel_bound H b_x hx (fun _ : Fin 1 => f i)
    unfold ordinaryLabelKernel ordinaryLabelComp at h1
    rwa [pow_one, div_one] at h1
  calc ∏ i : Fin m, H.transP x (f i)
      ≤ ∏ i : Fin m, ((H.c_hi / H.c_lo ^ 2) * H.p⁻¹ * H.nuClass (!b_x) (f i)) :=
        prod_le_prod_nonneg Finset.univ (fun i _ => H.transP_nonneg x (f i)) (fun i _ => hper i)
    _ = (∏ _i : Fin m, (H.c_hi / H.c_lo ^ 2)) * (∏ _i : Fin m, H.p⁻¹) *
          ∏ i : Fin m, H.nuClass (!b_x) (f i) := by
        simp only [Finset.prod_mul_distrib]
    _ = (H.c_hi / H.c_lo ^ 2) ^ m * (H.p ^ m)⁻¹ * ∏ i : Fin m, H.nuClass (!b_x) (f i) := by
        rw [Finset.prod_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]

/-- The Section 4 label scheme (`powers.tex`, Section 4) for `q ≥ 3`:
- In class `A` (`xor (P.isA z) flip = sideA`): conditioned `q`-list if `r_z = q`, otherwise `r_z`
  independent ordinary steps.
- In class `B` (`xor (P.isA z) flip ≠ sideA`): first label `f z 0` is an ordinary step,
  independently of `mainB_restKernel` (ordinary if `r_z ≤ 2`, conditioned `(r_z - 1)`-list if
  `r_z ≥ 3`). -/
noncomputable def mainLabelScheme {I : Type*} [Fintype I] [DecidableEq I] {n q : ℕ}
    (H : PrunedHost n) (S : ScoreSystem H q) (P : ConnectedPiece I) (flip sideA : Bool)
    (hr_le : ∀ z : I, P.r z ≤ q) : LabelScheme H P flip where
  K := fun z x f =>
    if hA : xor (P.isA z) flip = sideA then
      if hq : P.r z = q then S.conditionedListKernel (P.r z) x f
      else ∏ i : Fin (P.r z), H.transP x (f i)
    else
      H.transP x (f ⟨0, P.r_pos z⟩) *
        mainB_restKernel H S (P.r z) x (fun i => f ⟨i.1 + 1, by omega⟩)
  K_nonneg := by
    intro z x f
    by_cases hA : xor (P.isA z) flip = sideA
    · rw [dite_eq_left hA]
      by_cases hq : P.r z = q
      · rw [dite_eq_left hq]
        exact (S.conditionedListKernel_isProb (hq ▸ S.q_ge_two) (hr_le z) x).1 f
      · rw [dite_eq_right hq]
        exact Finset.prod_nonneg fun _ _ => H.transP_nonneg x _
    · rw [dite_eq_right hA]
      exact mul_nonneg (H.transP_nonneg x _) (mainB_restKernel_nonneg H S (hr_le z) x _)
  K_isProb := by
    intro z x hx_deg _
    by_cases hA : xor (P.isA z) flip = sideA
    · by_cases hq : P.r z = q
      · refine ⟨fun f => by dsimp only; rw [dite_eq_left hA, dite_eq_left hq]; exact (S.conditionedListKernel_isProb (hq ▸ S.q_ge_two) (hr_le z) x).1 f, ?_⟩
        simp_rw [dite_eq_left hA, dite_eq_left hq]
        exact (S.conditionedListKernel_isProb (hq ▸ S.q_ge_two) (hr_le z) x).2
      · refine ⟨fun f => by dsimp only; rw [dite_eq_left hA, dite_eq_right hq]; exact Finset.prod_nonneg fun _ _ => H.transP_nonneg x _, ?_⟩
        simp_rw [dite_eq_left hA, dite_eq_right hq]
        rw [← Fintype.prod_sum (fun (_ : Fin (P.r z)) (v : Fin n) => H.transP x v)]
        exact Finset.prod_eq_one fun _ _ => (H.transP_isProb_of_degH_pos hx_deg).2
    · refine ⟨fun f => by dsimp only; rw [dite_eq_right hA]; exact mul_nonneg (H.transP_nonneg x _) (mainB_restKernel_nonneg H S (hr_le z) x _), ?_⟩
      simp_rw [dite_eq_right hA]
      let e := finHeadTailEquiv (P.r_pos z) (Fin n)
      rw [Fintype.sum_equiv e (fun f => H.transP x (f ⟨0, P.r_pos z⟩) *
            mainB_restKernel H S (P.r z) x (fun i => f ⟨i.1 + 1, by omega⟩))
        (fun p => H.transP x p.1 * mainB_restKernel H S (P.r z) x p.2)
        (fun _ => rfl), Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, (mainB_restKernel_isProb H S (hr_le z) hx_deg).2, mul_one]
      exact (H.transP_isProb_of_degH_pos hx_deg).2
  K_nbrs := by
    intro z x f hf
    by_cases hA : xor (P.isA z) flip = sideA
    · rw [dite_eq_left hA] at hf
      by_cases hq : P.r z = q
      · rw [dite_eq_left hq] at hf
        exact (S.conditionedListKernel_support (hq ▸ S.q_ge_two) (hr_le z) x hf).2
      · rw [dite_eq_right hq] at hf
        intro i
        have hi_pos : 0 < H.transP x (f i) := by
          by_contra h0
          have heq0 : H.transP x (f i) = 0 := le_antisymm (not_lt.mp h0) (H.transP_nonneg x _)
          have hp0 : ∏ j : Fin (P.r z), H.transP x (f j) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i) heq0
          linarith
        exact H.subH_le (H.adj_of_transP_pos hi_pos)
    · rw [dite_eq_right hA] at hf
      have h0_pos : 0 < H.transP x (f ⟨0, P.r_pos z⟩) := by
        by_contra h0
        have heq0 : H.transP x (f ⟨0, P.r_pos z⟩) = 0 :=
          le_antisymm (not_lt.mp h0) (H.transP_nonneg x _)
        rw [heq0, zero_mul] at hf
        exact lt_irrefl 0 hf
      have hr_pos : 0 < mainB_restKernel H S (P.r z) x (fun i => f ⟨i.1 + 1, by omega⟩) := by
        by_contra h0
        have heq0 : mainB_restKernel H S (P.r z) x (fun i => f ⟨i.1 + 1, by omega⟩) = 0 :=
          le_antisymm (not_lt.mp h0) (mainB_restKernel_nonneg H S (hr_le z) x _)
        rw [heq0, mul_zero] at hf
        exact lt_irrefl 0 hf
      have hnbr_rest := mainB_restKernel_nbrs H S (hr_le z) hr_pos
      intro i
      by_cases hi0 : i.1 = 0
      · have hi_eq : i = ⟨0, P.r_pos z⟩ := Fin.ext hi0
        rw [hi_eq]
        exact H.subH_le (H.adj_of_transP_pos h0_pos)
      · have h1 := hnbr_rest ⟨i.1 - 1, by omega⟩
        have hi_eq : (⟨i.1 - 1 + 1, by omega⟩ : Fin (P.r z)) = i := Fin.ext (by dsimp only; omega)
        rwa [hi_eq] at h1
  rho := fun z f =>
    if hA : xor (P.isA z) flip = sideA then
      if hq : P.r z = q then S.mu sideA (P.r z) f
      else ∏ i : Fin (P.r z), H.nuClass (!sideA) (f i)
    else
      H.nuClass sideA (f ⟨0, P.r_pos z⟩) *
        mainB_restRho H S sideA (P.r z) (fun i => f ⟨i.1 + 1, by omega⟩)
  rho_isProb := by
    intro z
    by_cases hA : xor (P.isA z) flip = sideA
    · by_cases hq : P.r z = q
      · refine ⟨fun f => by dsimp only; rw [dite_eq_left hA, dite_eq_left hq]; exact (S.mu_isProb sideA _ (hq ▸ S.q_ge_two) (hr_le z)).1 f, ?_⟩
        simp_rw [dite_eq_left hA, dite_eq_left hq]
        exact (S.mu_isProb sideA _ (hq ▸ S.q_ge_two) (hr_le z)).2
      · refine ⟨fun f => by dsimp only; rw [dite_eq_left hA, dite_eq_right hq]; exact Finset.prod_nonneg fun _ _ => H.nuClass_nonneg _ _, ?_⟩
        simp_rw [dite_eq_left hA, dite_eq_right hq]
        rw [← Fintype.prod_sum (fun (_ : Fin (P.r z)) (v : Fin n) => H.nuClass (!sideA) v)]
        exact Finset.prod_eq_one fun _ _ => (H.nuClass_isProb (!sideA)).2
    · refine ⟨fun f => by dsimp only; rw [dite_eq_right hA]; exact mul_nonneg (H.nuClass_nonneg sideA _) ((mainB_restRho_isProb H S sideA (hr_le z)).1 _), ?_⟩
      simp_rw [dite_eq_right hA]
      let e := finHeadTailEquiv (P.r_pos z) (Fin n)
      rw [Fintype.sum_equiv e (fun f => H.nuClass sideA (f ⟨0, P.r_pos z⟩) *
            mainB_restRho H S sideA (P.r z) (fun i => f ⟨i.1 + 1, by omega⟩))
        (fun p => H.nuClass sideA p.1 * mainB_restRho H S sideA (P.r z) p.2)
        (fun _ => rfl), Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, (mainB_restRho_isProb H S sideA (hr_le z)).2, mul_one]
      exact (H.nuClass_isProb sideA).2
  B := fun z x =>
    if xor (P.isA z) flip = sideA then
      if P.r z = q then S.DeltaScore x else 1
    else
      if 3 ≤ P.r z then S.DScore (P.r z - 1) x else 1
  one_le_B := by
    intro z x
    by_cases hA : xor (P.isA z) flip = sideA
    · rw [ite_eq_left hA]
      by_cases hq : P.r z = q
      · rw [ite_eq_left hq]; exact S.one_le_DeltaScore x
      · rw [ite_eq_right hq]
    · rw [ite_eq_right hA]
      by_cases h3 : 3 ≤ P.r z
      · rw [ite_eq_left h3]; exact S.one_le_DScore _ x
      · rw [ite_eq_right h3]
  C_lbl := (max 1 (H.c_hi / H.c_lo ^ 2)) ^ q * max 1 S.c_unif⁻¹
  C_lbl_pos := by
    have h1 : (1 : ℝ) ≤ max 1 (H.c_hi / H.c_lo ^ 2) := le_max_left 1 _
    have h2 : (1 : ℝ) ≤ max 1 S.c_unif⁻¹ := le_max_left 1 _
    positivity
  K_bound := by
    intro z x f hx_side
    let M_ord : ℝ := max 1 (H.c_hi / H.c_lo ^ 2)
    let M_cond : ℝ := max 1 S.c_unif⁻¹
    have hM_ord_ge1 : 1 ≤ M_ord := le_max_left 1 _
    have hM_cond_ge1 : 1 ≤ M_cond := le_max_left 1 _
    have hord_le : H.c_hi / H.c_lo ^ 2 ≤ M_ord := le_max_right 1 _
    have hord_nn : 0 ≤ H.c_hi / H.c_lo ^ 2 := div_nonneg H.c_hi_pos.le (sq_nonneg _)
    by_cases hA : xor (P.isA z) flip = sideA
    · have hxA : H.hostG.side x = sideA := hx_side.trans hA
      rw [dite_eq_left hA, dite_eq_left hA, ite_eq_left hA]
      by_cases hq : P.r z = q
      · rw [dite_eq_left hq, dite_eq_left hq, ite_eq_left hq]
        have hkb := S.conditionedListKernel_bound (hq ▸ S.q_ge_two) (hr_le z) x f
        rw [hxA] at hkb
        have hD_eq : S.DScore (P.r z) x = S.DeltaScore x := by rw [hq]; rfl
        rw [hD_eq] at hkb
        refine le_trans hkb ?_
        refine div_le_div_of_nonneg_right ?_ (S.DeltaScore_pos x).le
        refine mul_le_mul_of_nonneg_right ?_ ((S.mu_isProb sideA _ (hq ▸ S.q_ge_two) (hr_le z)).1 f)
        refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (pow_nonneg H.p_pos.le _))
        have hpow1 : (1 : ℝ) ≤ M_ord ^ q := one_le_pow₀ hM_ord_ge1
        calc M_cond = 1 * M_cond := (one_mul _).symm
          _ ≤ M_ord ^ q * M_cond := mul_le_mul_of_nonneg_right hpow1 (by linarith)
      · rw [dite_eq_right hq, dite_eq_right hq, ite_eq_right hq, div_one]
        have hprod := prod_transP_bound H sideA hxA f
        refine le_trans hprod ?_
        refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => H.nuClass_nonneg _ _)
        refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (pow_nonneg H.p_pos.le _))
        have h1 : (H.c_hi / H.c_lo ^ 2) ^ P.r z ≤ M_ord ^ P.r z :=
          pow_le_pow_left₀ hord_nn hord_le _
        have h2 : M_ord ^ P.r z ≤ M_ord ^ q := pow_le_pow_right₀ hM_ord_ge1 (hr_le z)
        calc (H.c_hi / H.c_lo ^ 2) ^ P.r z ≤ M_ord ^ q := le_trans h1 h2
          _ = M_ord ^ q * 1 := (mul_one _).symm
          _ ≤ M_ord ^ q * M_cond := mul_le_mul_of_nonneg_left hM_cond_ge1 (by positivity)
    · have hxB : H.hostG.side x = !sideA := by
        rw [hx_side]
        generalize xor (P.isA z) flip = b at hA ⊢
        revert hA; cases b <;> cases sideA <;> decide
      rw [dite_eq_right hA, dite_eq_right hA, ite_eq_right hA]
      have hfirst : H.transP x (f ⟨0, P.r_pos z⟩) ≤
          (H.c_hi / H.c_lo ^ 2) * H.p⁻¹ * H.nuClass sideA (f ⟨0, P.r_pos z⟩) := by
        have h1 := ordinaryLabelKernel_bound H (!sideA) hxB (fun _ : Fin 1 => f ⟨0, P.r_pos z⟩)
        unfold ordinaryLabelKernel ordinaryLabelComp at h1
        rwa [Bool.not_not, pow_one, div_one] at h1
      have hp_split : H.p⁻¹ * (H.p ^ (P.r z - 1))⁻¹ = (H.p ^ P.r z)⁻¹ := by
        rw [← mul_inv, ← pow_succ', Nat.sub_add_cancel (P.r_pos z)]
      by_cases h3 : 3 ≤ P.r z
      · rw [ite_eq_left h3]
        unfold mainB_restKernel mainB_restRho
        rw [ite_eq_left h3, ite_eq_left h3]
        have hrz_q := hr_le z
        have hrest := S.conditionedListKernel_bound (j := P.r z - 1) (by omega) (by omega) x
          (fun i => f ⟨i.1 + 1, by omega⟩)
        rw [hxB] at hrest
        have hmul := mul_le_mul hfirst hrest
          ((S.conditionedListKernel_isProb (j := P.r z - 1) (by omega) (by omega) x).1 _)
          (by have := H.p_pos; have := H.nuClass_nonneg sideA (f ⟨0, P.r_pos z⟩); positivity)
        have hDpos := S.DScore_pos (P.r z - 1) x
        have hC_le : (H.c_hi / H.c_lo ^ 2) * M_cond ≤ M_ord ^ q * M_cond := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          calc H.c_hi / H.c_lo ^ 2 ≤ M_ord := hord_le
            _ = M_ord ^ 1 := (pow_one _).symm
            _ ≤ M_ord ^ q := pow_le_pow_right₀ hM_ord_ge1 (by have := S.q_ge_two; omega)
        calc H.transP x (f ⟨0, P.r_pos z⟩) *
              S.conditionedListKernel (P.r z - 1) x (fun i => f ⟨i.1 + 1, by omega⟩)
            ≤ ((H.c_hi / H.c_lo ^ 2) * H.p⁻¹ * H.nuClass sideA (f ⟨0, P.r_pos z⟩)) *
                (M_cond * (H.p ^ (P.r z - 1))⁻¹ *
                  S.mu (!sideA) (P.r z - 1) (fun i => f ⟨i.1 + 1, by omega⟩) /
                  S.DScore (P.r z - 1) x) := hmul
          _ = ((H.c_hi / H.c_lo ^ 2) * M_cond) * (H.p⁻¹ * (H.p ^ (P.r z - 1))⁻¹) *
                (H.nuClass sideA (f ⟨0, P.r_pos z⟩) *
                  S.mu (!sideA) (P.r z - 1) (fun i => f ⟨i.1 + 1, by omega⟩)) /
                S.DScore (P.r z - 1) x := by ring
          _ = ((H.c_hi / H.c_lo ^ 2) * M_cond) * (H.p ^ P.r z)⁻¹ *
                (H.nuClass sideA (f ⟨0, P.r_pos z⟩) *
                  S.mu (!sideA) (P.r z - 1) (fun i => f ⟨i.1 + 1, by omega⟩)) /
                S.DScore (P.r z - 1) x := by rw [hp_split]
          _ ≤ (M_ord ^ q * M_cond) * (H.p ^ P.r z)⁻¹ *
                (H.nuClass sideA (f ⟨0, P.r_pos z⟩) *
                  S.mu (!sideA) (P.r z - 1) (fun i => f ⟨i.1 + 1, by omega⟩)) /
                S.DScore (P.r z - 1) x := by
              refine div_le_div_of_nonneg_right ?_ hDpos.le
              refine mul_le_mul_of_nonneg_right ?_
                (mul_nonneg (H.nuClass_nonneg _ _) ((S.mu_isProb _ _ (by omega) (by omega)).1 _))
              exact mul_le_mul_of_nonneg_right hC_le (inv_nonneg.mpr (pow_nonneg H.p_pos.le _))
      · rw [ite_eq_right h3, div_one]
        unfold mainB_restKernel mainB_restRho
        rw [ite_eq_right h3, ite_eq_right h3]
        have hrest := prod_transP_bound H (!sideA) hxB (fun i : Fin (P.r z - 1) => f ⟨i.1 + 1, by omega⟩)
        rw [Bool.not_not] at hrest
        have hmul := mul_le_mul hfirst hrest
          (Finset.prod_nonneg fun _ _ => H.transP_nonneg x _)
          (by have := H.p_pos; have := H.nuClass_nonneg sideA (f ⟨0, P.r_pos z⟩); positivity)
        have hC_pow : (H.c_hi / H.c_lo ^ 2) * (H.c_hi / H.c_lo ^ 2) ^ (P.r z - 1) =
            (H.c_hi / H.c_lo ^ 2) ^ P.r z := by
          rw [← pow_succ', Nat.sub_add_cancel (P.r_pos z)]
        have hC_le : (H.c_hi / H.c_lo ^ 2) ^ P.r z ≤ M_ord ^ q * M_cond := by
          calc (H.c_hi / H.c_lo ^ 2) ^ P.r z ≤ M_ord ^ P.r z := pow_le_pow_left₀ hord_nn hord_le _
            _ ≤ M_ord ^ q := pow_le_pow_right₀ hM_ord_ge1 (hr_le z)
            _ = M_ord ^ q * 1 := (mul_one _).symm
            _ ≤ M_ord ^ q * M_cond := mul_le_mul_of_nonneg_left hM_cond_ge1 (by positivity)
        calc H.transP x (f ⟨0, P.r_pos z⟩) *
              ∏ i : Fin (P.r z - 1), H.transP x (f ⟨i.1 + 1, by omega⟩)
            ≤ ((H.c_hi / H.c_lo ^ 2) * H.p⁻¹ * H.nuClass sideA (f ⟨0, P.r_pos z⟩)) *
                ((H.c_hi / H.c_lo ^ 2) ^ (P.r z - 1) * (H.p ^ (P.r z - 1))⁻¹ *
                  ∏ i : Fin (P.r z - 1), H.nuClass sideA (f ⟨i.1 + 1, by omega⟩)) := hmul
          _ = ((H.c_hi / H.c_lo ^ 2) * (H.c_hi / H.c_lo ^ 2) ^ (P.r z - 1)) *
                (H.p⁻¹ * (H.p ^ (P.r z - 1))⁻¹) *
                (H.nuClass sideA (f ⟨0, P.r_pos z⟩) *
                  ∏ i : Fin (P.r z - 1), H.nuClass sideA (f ⟨i.1 + 1, by omega⟩)) := by ring
          _ = (H.c_hi / H.c_lo ^ 2) ^ P.r z * (H.p ^ P.r z)⁻¹ *
                (H.nuClass sideA (f ⟨0, P.r_pos z⟩) *
                  ∏ i : Fin (P.r z - 1), H.nuClass sideA (f ⟨i.1 + 1, by omega⟩)) := by
              rw [hC_pow, hp_split]
          _ ≤ (M_ord ^ q * M_cond) * (H.p ^ P.r z)⁻¹ *
                (H.nuClass sideA (f ⟨0, P.r_pos z⟩) *
                  ∏ i : Fin (P.r z - 1), H.nuClass sideA (f ⟨i.1 + 1, by omega⟩)) := by
              refine mul_le_mul_of_nonneg_right ?_
                (mul_nonneg (H.nuClass_nonneg _ _) (Finset.prod_nonneg fun _ _ => H.nuClass_nonneg _ _))
              exact mul_le_mul_of_nonneg_right hC_le (inv_nonneg.mpr (pow_nonneg H.p_pos.le _))

lemma mainLabelScheme_K_B_factor {I : Type*} [Fintype I] [DecidableEq I] {n q : ℕ}
    (H : PrunedHost n) (S : ScoreSystem H q) (P : ConnectedPiece I) (flip sideA : Bool)
    (hr_le : ∀ z : I, P.r z ≤ q) {z : I} (hzB : xor (P.isA z) flip ≠ sideA)
    (x : Fin n) (f : Fin (P.r z) → Fin n) :
    (mainLabelScheme H S P flip sideA hr_le).K z x f =
      H.transP x (f ⟨0, P.r_pos z⟩) *
        mainB_restKernel H S (P.r z) x (fun i => f ⟨i.1 + 1, by omega⟩) := by
  dsimp only [mainLabelScheme]
  exact dite_eq_right hzB

/-! ### Exact Neighbourhood Quantiles `l_η(v), h_η(v)` and Lemma 6 (`lem:rank`, Common Threshold `τ`) -/

/-- Lower `η`-quantile `l_η(v)` of `Δ` on a uniform `H`-neighbour of `v` (`powers.tex`, Lemma 6):
the least value `t` in `Δ(N_H(v))` with `lowerTail (transP v) Δ t ≥ η`. -/
noncomputable def lowerQuantile {n q : ℕ} (H : PrunedHost n) (S : ScoreSystem H q)
    (η : ℝ) (v : Fin n) : ℝ := by
  classical
  let vals := (H.subH.neighborFinset v).image S.DeltaScore
  let Lset := vals.filter (fun t => η ≤ lowerTail (H.transP v) S.DeltaScore t)
  exact if h : Lset.Nonempty then Lset.min' h else 1

/-- Upper `η`-quantile `h_η(v)` of `Δ` on a uniform `H`-neighbour of `v` (`powers.tex`, Lemma 6):
the greatest value `t` in `Δ(N_H(v))` with `upperTail (transP v) Δ t ≥ η`. -/
noncomputable def upperQuantile {n q : ℕ} (H : PrunedHost n) (S : ScoreSystem H q)
    (η : ℝ) (v : Fin n) : ℝ := by
  classical
  let vals := (H.subH.neighborFinset v).image S.DeltaScore
  let Uset := vals.filter (fun t => η ≤ upperTail (H.transP v) S.DeltaScore t)
  exact if h : Uset.Nonempty then Uset.max' h else 1

private lemma lowerTail_transP_max_eq_one {n q : ℕ} (H : PrunedHost n) (S : ScoreSystem H q)
    {v : Fin n} (hv : 0 < H.degH v) :
    let vals : Finset ℝ := by classical exact (H.subH.neighborFinset v).image S.DeltaScore
    ∃ hne : vals.Nonempty, lowerTail (H.transP v) S.DeltaScore (vals.max' hne) = 1 := by
  classical
  have hne_nbr : (H.subH.neighborFinset v).Nonempty := by
    rw [← Finset.card_pos, SimpleGraph.card_neighborFinset_eq_degree]; exact hv
  have hne : ((H.subH.neighborFinset v).image S.DeltaScore).Nonempty := hne_nbr.image S.DeltaScore
  refine ⟨hne, ?_⟩
  unfold lowerTail prob
  have hterm : ∀ a : Fin n,
      (if S.DeltaScore a ≤ ((H.subH.neighborFinset v).image S.DeltaScore).max' hne
        then H.transP v a else 0) = H.transP v a := by
    intro a
    by_cases hadj : H.subH.Adj v a
    · have hmem : S.DeltaScore a ∈ (H.subH.neighborFinset v).image S.DeltaScore :=
        Finset.mem_image_of_mem S.DeltaScore ((SimpleGraph.mem_neighborFinset H.subH v a).mpr hadj)
      exact ite_eq_left (Finset.le_max' _ _ hmem)
    · have h0 : H.transP v a = 0 := by simp [PrunedHost.transP, hadj]
      rw [h0]; split_ifs <;> rfl
  simp_rw [hterm]
  exact (H.transP_isProb_of_degH_pos hv).2

private lemma upperTail_transP_min_eq_one {n q : ℕ} (H : PrunedHost n) (S : ScoreSystem H q)
    {v : Fin n} (hv : 0 < H.degH v) :
    let vals : Finset ℝ := by classical exact (H.subH.neighborFinset v).image S.DeltaScore
    ∃ hne : vals.Nonempty, upperTail (H.transP v) S.DeltaScore (vals.min' hne) = 1 := by
  classical
  have hne_nbr : (H.subH.neighborFinset v).Nonempty := by
    rw [← Finset.card_pos, SimpleGraph.card_neighborFinset_eq_degree]; exact hv
  have hne : ((H.subH.neighborFinset v).image S.DeltaScore).Nonempty := hne_nbr.image S.DeltaScore
  refine ⟨hne, ?_⟩
  unfold upperTail prob
  have hterm : ∀ a : Fin n,
      (if ((H.subH.neighborFinset v).image S.DeltaScore).min' hne ≤ S.DeltaScore a
        then H.transP v a else 0) = H.transP v a := by
    intro a
    by_cases hadj : H.subH.Adj v a
    · have hmem : S.DeltaScore a ∈ (H.subH.neighborFinset v).image S.DeltaScore :=
        Finset.mem_image_of_mem S.DeltaScore ((SimpleGraph.mem_neighborFinset H.subH v a).mpr hadj)
      exact ite_eq_left (Finset.min'_le _ _ hmem)
    · have h0 : H.transP v a = 0 := by simp [PrunedHost.transP, hadj]
      rw [h0]; split_ifs <;> rfl
  simp_rw [hterm]
  exact (H.transP_isProb_of_degH_pos hv).2

lemma lowerQuantile_mem_image {n q : ℕ} (H : PrunedHost n) (S : ScoreSystem H q)
    {η : ℝ} (hη1 : η ≤ 1) {v : Fin n} (hv : 0 < H.degH v) :
    ∃ a : Fin n, H.subH.Adj v a ∧ S.DeltaScore a = lowerQuantile H S η v := by
  classical
  obtain ⟨hne, hmax1⟩ := lowerTail_transP_max_eq_one H S hv
  let vals := (H.subH.neighborFinset v).image S.DeltaScore
  let Lset := vals.filter (fun t => η ≤ lowerTail (H.transP v) S.DeltaScore t)
  have hLne : Lset.Nonempty :=
    ⟨vals.max' hne, Finset.mem_filter.mpr ⟨Finset.max'_mem vals hne, hmax1 ▸ hη1⟩⟩
  have hmem : Lset.min' hLne ∈ vals := (Finset.mem_filter.mp (Finset.min'_mem Lset hLne)).1
  rcases Finset.mem_image.mp hmem with ⟨a, ha_nbr, ha_eq⟩
  refine ⟨a, (SimpleGraph.mem_neighborFinset H.subH v a).mp ha_nbr, ?_⟩
  unfold lowerQuantile
  dsimp only
  rw [dite_eq_left hLne]
  exact ha_eq

lemma upperQuantile_mem_image {n q : ℕ} (H : PrunedHost n) (S : ScoreSystem H q)
    {η : ℝ} (hη1 : η ≤ 1) {v : Fin n} (hv : 0 < H.degH v) :
    ∃ a : Fin n, H.subH.Adj v a ∧ S.DeltaScore a = upperQuantile H S η v := by
  classical
  obtain ⟨hne, hmin1⟩ := upperTail_transP_min_eq_one H S hv
  let vals := (H.subH.neighborFinset v).image S.DeltaScore
  let Uset := vals.filter (fun t => η ≤ upperTail (H.transP v) S.DeltaScore t)
  have hUne : Uset.Nonempty :=
    ⟨vals.min' hne, Finset.mem_filter.mpr ⟨Finset.min'_mem vals hne, hmin1 ▸ hη1⟩⟩
  have hmem : Uset.max' hUne ∈ vals := (Finset.mem_filter.mp (Finset.max'_mem Uset hUne)).1
  rcases Finset.mem_image.mp hmem with ⟨a, ha_nbr, ha_eq⟩
  refine ⟨a, (SimpleGraph.mem_neighborFinset H.subH v a).mp ha_nbr, ?_⟩
  unfold upperQuantile
  dsimp only
  rw [dite_eq_left hUne]
  exact ha_eq

lemma lowerQuantile_le_iff {n q : ℕ} (H : PrunedHost n) (S : ScoreSystem H q)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) {v : Fin n} (hv : 0 < H.degH v) (t : ℝ) :
    lowerQuantile H S η v ≤ t ↔ η ≤ lowerTail (H.transP v) S.DeltaScore t := by
  classical
  obtain ⟨hne, hmax1⟩ := lowerTail_transP_max_eq_one H S hv
  let vals := (H.subH.neighborFinset v).image S.DeltaScore
  let Lset := vals.filter (fun s => η ≤ lowerTail (H.transP v) S.DeltaScore s)
  have hLne : Lset.Nonempty :=
    ⟨vals.max' hne, Finset.mem_filter.mpr ⟨Finset.max'_mem vals hne, hmax1 ▸ hη1⟩⟩
  have hl_eq : lowerQuantile H S η v = Lset.min' hLne := by
    unfold lowerQuantile; dsimp only; exact dite_eq_left hLne
  rw [hl_eq]
  constructor
  · intro hle
    have hge : η ≤ lowerTail (H.transP v) S.DeltaScore (Lset.min' hLne) :=
      (Finset.mem_filter.mp (Finset.min'_mem Lset hLne)).2
    exact le_trans hge (prob_mono (H.transP_nonneg v) fun a ha => le_trans ha hle)
  · intro htail
    let Sle := vals.filter (fun s => s ≤ t)
    by_cases hSne : Sle.Nonempty
    · let s' := Sle.max' hSne
      have hs'S : s' ∈ Sle := Finset.max'_mem Sle hSne
      have hs'_val : s' ∈ vals := (Finset.mem_filter.mp hs'S).1
      have hs'_le : s' ≤ t := (Finset.mem_filter.mp hs'S).2
      have htail_eq : lowerTail (H.transP v) S.DeltaScore s' = lowerTail (H.transP v) S.DeltaScore t := by
        unfold lowerTail prob
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases hadj : H.subH.Adj v a
        · have hiff : S.DeltaScore a ≤ s' ↔ S.DeltaScore a ≤ t := by
            constructor
            · exact fun h => le_trans h hs'_le
            · intro h
              have hmem : S.DeltaScore a ∈ Sle := Finset.mem_filter.mpr
                ⟨Finset.mem_image_of_mem S.DeltaScore ((SimpleGraph.mem_neighborFinset H.subH v a).mpr hadj), h⟩
              exact Finset.le_max' Sle _ hmem
          by_cases ha : S.DeltaScore a ≤ s'
          · rw [ite_eq_left ha, ite_eq_left (hiff.mp ha)]
          · rw [ite_eq_right ha, ite_eq_right (mt hiff.mpr ha)]
        · have h0 : H.transP v a = 0 := by simp [PrunedHost.transP, hadj]
          rw [h0]; split_ifs <;> rfl
      have hs'L : s' ∈ Lset := Finset.mem_filter.mpr ⟨hs'_val, htail_eq ▸ htail⟩
      exact le_trans (Finset.min'_le Lset s' hs'L) hs'_le
    · exfalso
      rw [Finset.not_nonempty_iff_eq_empty] at hSne
      have h0 : lowerTail (H.transP v) S.DeltaScore t = 0 := by
        unfold lowerTail prob
        refine Finset.sum_eq_zero fun a _ => ?_
        by_cases hadj : H.subH.Adj v a
        · by_cases ha : S.DeltaScore a ≤ t
          · exfalso
            have hmem : S.DeltaScore a ∈ Sle := Finset.mem_filter.mpr
              ⟨Finset.mem_image_of_mem S.DeltaScore ((SimpleGraph.mem_neighborFinset H.subH v a).mpr hadj), ha⟩
            rw [hSne] at hmem
            exact Finset.notMem_empty _ hmem
          · exact ite_eq_right ha
        · have hz : H.transP v a = 0 := by simp [PrunedHost.transP, hadj]
          rw [hz]; split_ifs <;> rfl
      linarith

lemma le_upperQuantile_iff {n q : ℕ} (H : PrunedHost n) (S : ScoreSystem H q)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) {v : Fin n} (hv : 0 < H.degH v) (t : ℝ) :
    t ≤ upperQuantile H S η v ↔ η ≤ upperTail (H.transP v) S.DeltaScore t := by
  classical
  obtain ⟨hne, hmin1⟩ := upperTail_transP_min_eq_one H S hv
  let vals := (H.subH.neighborFinset v).image S.DeltaScore
  let Uset := vals.filter (fun s => η ≤ upperTail (H.transP v) S.DeltaScore s)
  have hUne : Uset.Nonempty :=
    ⟨vals.min' hne, Finset.mem_filter.mpr ⟨Finset.min'_mem vals hne, hmin1 ▸ hη1⟩⟩
  have hh_eq : upperQuantile H S η v = Uset.max' hUne := by
    unfold upperQuantile; dsimp only; exact dite_eq_left hUne
  rw [hh_eq]
  constructor
  · intro hle
    have hge : η ≤ upperTail (H.transP v) S.DeltaScore (Uset.max' hUne) :=
      (Finset.mem_filter.mp (Finset.max'_mem Uset hUne)).2
    exact le_trans hge (prob_mono (H.transP_nonneg v) fun a ha => le_trans hle ha)
  · intro htail
    let Sge := vals.filter (fun s => t ≤ s)
    by_cases hSne : Sge.Nonempty
    · let s' := Sge.min' hSne
      have hs'S : s' ∈ Sge := Finset.min'_mem Sge hSne
      have hs'_val : s' ∈ vals := (Finset.mem_filter.mp hs'S).1
      have hs'_ge : t ≤ s' := (Finset.mem_filter.mp hs'S).2
      have htail_eq : upperTail (H.transP v) S.DeltaScore s' = upperTail (H.transP v) S.DeltaScore t := by
        unfold upperTail prob
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases hadj : H.subH.Adj v a
        · have hiff : s' ≤ S.DeltaScore a ↔ t ≤ S.DeltaScore a := by
            constructor
            · exact fun h => le_trans hs'_ge h
            · intro h
              have hmem : S.DeltaScore a ∈ Sge := Finset.mem_filter.mpr
                ⟨Finset.mem_image_of_mem S.DeltaScore ((SimpleGraph.mem_neighborFinset H.subH v a).mpr hadj), h⟩
              exact Finset.min'_le Sge _ hmem
          by_cases ha : s' ≤ S.DeltaScore a
          · rw [ite_eq_left ha, ite_eq_left (hiff.mp ha)]
          · rw [ite_eq_right ha, ite_eq_right (mt hiff.mpr ha)]
        · have h0 : H.transP v a = 0 := by simp [PrunedHost.transP, hadj]
          rw [h0]; split_ifs <;> rfl
      have hs'U : s' ∈ Uset := Finset.mem_filter.mpr ⟨hs'_val, htail_eq ▸ htail⟩
      exact le_trans hs'_ge (Finset.le_max' Uset s' hs'U)
    · exfalso
      rw [Finset.not_nonempty_iff_eq_empty] at hSne
      have h0 : upperTail (H.transP v) S.DeltaScore t = 0 := by
        unfold upperTail prob
        refine Finset.sum_eq_zero fun a _ => ?_
        by_cases hadj : H.subH.Adj v a
        · by_cases ha : t ≤ S.DeltaScore a
          · exfalso
            have hmem : S.DeltaScore a ∈ Sge := Finset.mem_filter.mpr
              ⟨Finset.mem_image_of_mem S.DeltaScore ((SimpleGraph.mem_neighborFinset H.subH v a).mpr hadj), ha⟩
            rw [hSne] at hmem
            exact Finset.notMem_empty _ hmem
          · exact ite_eq_right ha
        · have hz : H.transP v a = 0 := by simp [PrunedHost.transP, hadj]
          rw [hz]; split_ifs <;> rfl
      linarith

lemma inRankInterval_iff_quantiles {n q : ℕ} (H : PrunedHost n) (S : ScoreSystem H q)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) {v : Fin n} (hv : 0 < H.degH v) (t : ℝ) :
    InRankInterval H S η v t ↔ lowerQuantile H S η v ≤ t ∧ t ≤ upperQuantile H S η v := by
  unfold InRankInterval
  rw [lowerQuantile_le_iff H S hη0 hη1 hv t, le_upperQuantile_iff H S hη0 hη1 hv t]

lemma prob_Delta_lt_lowerQuantile_lt {n q : ℕ} (H : PrunedHost n) (S : ScoreSystem H q)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) {v : Fin n} (hv : 0 < H.degH v) :
    prob (H.transP v) (fun a => S.DeltaScore a < lowerQuantile H S η v) < η := by
  classical
  let l := lowerQuantile H S η v
  let vals := (H.subH.neighborFinset v).image S.DeltaScore
  let Slt := vals.filter (fun s => s < l)
  by_cases hSne : Slt.Nonempty
  · let s' := Slt.max' hSne
    have hs'_lt : s' < l := (Finset.mem_filter.mp (Finset.max'_mem Slt hSne)).2
    have hlt_eta : lowerTail (H.transP v) S.DeltaScore s' < η := by
      by_contra hge
      push Not at hge
      have := (lowerQuantile_le_iff H S hη0 hη1 hv s').mpr hge
      linarith
    have heq : prob (H.transP v) (fun a => S.DeltaScore a < l) =
        lowerTail (H.transP v) S.DeltaScore s' := by
      unfold lowerTail prob
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hadj : H.subH.Adj v a
      · have hiff : S.DeltaScore a < l ↔ S.DeltaScore a ≤ s' := by
          constructor
          · intro h
            have hmem : S.DeltaScore a ∈ Slt := Finset.mem_filter.mpr
              ⟨Finset.mem_image_of_mem S.DeltaScore ((SimpleGraph.mem_neighborFinset H.subH v a).mpr hadj), h⟩
            exact Finset.le_max' Slt _ hmem
          · exact fun h => lt_of_le_of_lt h hs'_lt
        by_cases ha : S.DeltaScore a < l
        · rw [ite_eq_left ha, ite_eq_left (hiff.mp ha)]
        · rw [ite_eq_right ha, ite_eq_right (mt hiff.mpr ha)]
      · have hz : H.transP v a = 0 := by simp [PrunedHost.transP, hadj]
        rw [hz]; split_ifs <;> rfl
    rwa [heq]
  · rw [Finset.not_nonempty_iff_eq_empty] at hSne
    have h0 : prob (H.transP v) (fun a => S.DeltaScore a < l) = 0 := by
      unfold prob
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases hadj : H.subH.Adj v a
      · by_cases ha : S.DeltaScore a < l
        · exfalso
          have hmem : S.DeltaScore a ∈ Slt := Finset.mem_filter.mpr
            ⟨Finset.mem_image_of_mem S.DeltaScore ((SimpleGraph.mem_neighborFinset H.subH v a).mpr hadj), ha⟩
          rw [hSne] at hmem
          exact Finset.notMem_empty _ hmem
        · exact ite_eq_right ha
      · have hz : H.transP v a = 0 := by simp [PrunedHost.transP, hadj]
        rw [hz]; split_ifs <;> rfl
    linarith

lemma prob_upperQuantile_lt_Delta_lt {n q : ℕ} (H : PrunedHost n) (S : ScoreSystem H q)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) {v : Fin n} (hv : 0 < H.degH v) :
    prob (H.transP v) (fun a => upperQuantile H S η v < S.DeltaScore a) < η := by
  classical
  let h := upperQuantile H S η v
  let vals := (H.subH.neighborFinset v).image S.DeltaScore
  let Sgt := vals.filter (fun s => h < s)
  by_cases hSne : Sgt.Nonempty
  · let s' := Sgt.min' hSne
    have hs'_gt : h < s' := (Finset.mem_filter.mp (Finset.min'_mem Sgt hSne)).2
    have hlt_eta : upperTail (H.transP v) S.DeltaScore s' < η := by
      by_contra hge
      push Not at hge
      have := (le_upperQuantile_iff H S hη0 hη1 hv s').mpr hge
      linarith
    have heq : prob (H.transP v) (fun a => h < S.DeltaScore a) =
        upperTail (H.transP v) S.DeltaScore s' := by
      unfold upperTail prob
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hadj : H.subH.Adj v a
      · have hiff : h < S.DeltaScore a ↔ s' ≤ S.DeltaScore a := by
          constructor
          · intro ha
            have hmem : S.DeltaScore a ∈ Sgt := Finset.mem_filter.mpr
              ⟨Finset.mem_image_of_mem S.DeltaScore ((SimpleGraph.mem_neighborFinset H.subH v a).mpr hadj), ha⟩
            exact Finset.min'_le Sgt _ hmem
          · exact fun ha => lt_of_lt_of_le hs'_gt ha
        by_cases ha : h < S.DeltaScore a
        · rw [ite_eq_left ha, ite_eq_left (hiff.mp ha)]
        · rw [ite_eq_right ha, ite_eq_right (mt hiff.mpr ha)]
      · have hz : H.transP v a = 0 := by simp [PrunedHost.transP, hadj]
        rw [hz]; split_ifs <;> rfl
    rwa [heq]
  · rw [Finset.not_nonempty_iff_eq_empty] at hSne
    have h0 : prob (H.transP v) (fun a => h < S.DeltaScore a) = 0 := by
      unfold prob
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases hadj : H.subH.Adj v a
      · by_cases ha : h < S.DeltaScore a
        · exfalso
          have hmem : S.DeltaScore a ∈ Sgt := Finset.mem_filter.mpr
            ⟨Finset.mem_image_of_mem S.DeltaScore ((SimpleGraph.mem_neighborFinset H.subH v a).mpr hadj), ha⟩
          rw [hSne] at hmem
          exact Finset.notMem_empty _ hmem
        · exact ite_eq_right ha
      · have hz : H.transP v a = 0 := by simp [PrunedHost.transP, hadj]
        rw [hz]; split_ifs <;> rfl
    linarith

lemma lowerQuantile_le_upperQuantile {n q : ℕ} (H : PrunedHost n) (S : ScoreSystem H q)
    {η : ℝ} (hη0 : 0 < η) (hη_half : η ≤ 1 / 2) {v : Fin n} (hv : 0 < H.degH v) :
    lowerQuantile H S η v ≤ upperQuantile H S η v := by
  by_contra hgt
  push Not at hgt
  have hcov : ∀ a : Fin n, S.DeltaScore a < lowerQuantile H S η v ∨
      upperQuantile H S η v < S.DeltaScore a := fun a => by
    rcases lt_or_ge (S.DeltaScore a) (lowerQuantile H S η v) with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (lt_of_lt_of_le hgt h2)
  have h1 : (1 : ℝ) ≤ prob (H.transP v) (fun a => S.DeltaScore a < lowerQuantile H S η v ∨
      upperQuantile H S η v < S.DeltaScore a) := by
    rw [← (H.transP_isProb_of_degH_pos hv).2, ← prob_true]
    exact prob_mono (H.transP_nonneg v) fun a _ => hcov a
  have h2 := prob_or_le (H.transP_nonneg v)
    (fun a => S.DeltaScore a < lowerQuantile H S η v)
    (fun a => upperQuantile H S η v < S.DeltaScore a)
  have h3 := prob_Delta_lt_lowerQuantile_lt H S hη0 (by linarith) hv
  have h4 := prob_upperQuantile_lt_Delta_lt H S hη0 (by linarith) hv
  linarith

lemma lowerQuantile_mono_eta {n q : ℕ} (H : PrunedHost n) (S : ScoreSystem H q)
    {η₁ η₂ : ℝ} (hη₁ : 0 < η₁) (h12 : η₁ ≤ η₂) (hη₂ : η₂ ≤ 1)
    {v : Fin n} (hv : 0 < H.degH v) :
    lowerQuantile H S η₁ v ≤ lowerQuantile H S η₂ v := by
  rw [lowerQuantile_le_iff H S hη₁ (le_trans h12 hη₂) hv]
  exact le_trans h12 ((lowerQuantile_le_iff H S (lt_of_lt_of_le hη₁ h12) hη₂ hv _).mp le_rfl)

lemma upperQuantile_anti_eta {n q : ℕ} (H : PrunedHost n) (S : ScoreSystem H q)
    {η₁ η₂ : ℝ} (hη₁ : 0 < η₁) (h12 : η₁ ≤ η₂) (hη₂ : η₂ ≤ 1)
    {v : Fin n} (hv : 0 < H.degH v) :
    upperQuantile H S η₂ v ≤ upperQuantile H S η₁ v := by
  rw [le_upperQuantile_iff H S hη₁ (le_trans h12 hη₂) hv]
  exact le_trans h12 ((le_upperQuantile_iff H S (lt_of_lt_of_le hη₁ h12) hη₂ hv _).mp le_rfl)

/-- Under `eq:ordered`, any `t` in the rank interval of a `B`-vertex `v` satisfies `t ≤ S(v)`. -/
lemma InRankInterval.SScore_ge {n q : ℕ} {H : PrunedHost n} {S : ScoreSystem H q} {sideA : Bool}
    (hord : IsOrderedHost H S sideA) {η : ℝ} (hη : 0 < η) {v : Fin n}
    (hv_side : H.hostG.side v ≠ sideA) {t : ℝ} (hrank : InRankInterval H S η v t) :
    t ≤ S.SScore v := by
  have hup : 0 < upperTail (H.transP v) S.DeltaScore t := lt_of_lt_of_le hη hrank.2
  have hex : ∃ a : Fin n, t ≤ S.DeltaScore a ∧ 0 < H.transP v a := by
    by_contra hnot
    push Not at hnot
    have h0 : upperTail (H.transP v) S.DeltaScore t = 0 := by
      unfold upperTail prob
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases ha : t ≤ S.DeltaScore a
      · rw [ite_eq_left ha]
        exact le_antisymm (hnot a ha) (H.transP_nonneg v a)
      · exact ite_eq_right ha
    linarith
  rcases hex with ⟨a, hta, hpos⟩
  have hadj : H.subH.Adj a v := H.subH.symm.symm _ _ (H.adj_of_transP_pos hpos)
  have haA : H.hostG.side a = sideA := by
    have hne := H.hostG.proper (H.subH_le hadj)
    generalize H.hostG.side a = b1 at hne ⊢
    generalize H.hostG.side v = b2 at hv_side hne
    revert hv_side hne; cases b1 <;> cases b2 <;> cases sideA <;> decide
  exact le_trans hta (hord a v hadj haA)

/-- Any connected tree `I` with `|I| ≥ 2` contains a class-`B` position. -/
lemma exists_B_vertex_of_card_ge_two {I : Type*} [Fintype I] [DecidableEq I]
    (P : ConnectedPiece I) (flip sideA : Bool) (hcard : 2 ≤ Fintype.card I) :
    ∃ z₀ : I, xor (P.isA z₀) flip ≠ sideA := by
  obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card I)
  obtain ⟨w⟩ := P.isTree.connected u v
  cases w with
  | nil => exact False.elim (huv rfl)
  | @cons _ y _ huy _ =>
    have hdiff := P.proper huy
    by_cases hu : xor (P.isA u) flip = sideA
    · refine ⟨y, ?_⟩
      generalize P.isA u = b1 at hdiff hu
      generalize P.isA y = b2 at hdiff ⊢
      revert hdiff hu; cases b1 <;> cases b2 <;> cases flip <;> cases sideA <;> decide
    · exact ⟨u, hu⟩

/-- Explicit `(δ_k, η_k)` recursion for Lemma 6 (`lem:rank`), depending solely on `m = |I|`. -/
noncomputable def rankParams (m : ℕ) : ℕ → ℝ × ℝ
  | 0 => (1, 1 / 2)
  | k + 1 =>
    let p := rankParams m k
    (min (p.1 * p.2 ^ m) ((p.1 / 2) ^ (m + 1) / 2),
     min p.2 ((p.1 / 2) ^ (m + 1) / (2 * ((m : ℝ) + 1))))

/-- Explicit final probability lower bound `δ_0 > 0` for Lemma 6. -/
noncomputable def rankProb (m : ℕ) : ℝ := (rankParams m m).1

/-- Explicit final rank-interval mass threshold `η_0 > 0` for Lemma 6. -/
noncomputable def rankEta (m : ℕ) : ℝ := (rankParams m m).2

lemma rankParams_bounds (m k : ℕ) :
    0 < (rankParams m k).1 ∧ (rankParams m k).1 ≤ 1 ∧
    0 < (rankParams m k).2 ∧ (rankParams m k).2 ≤ 1 / 2 := by
  induction k with
  | zero =>
    unfold rankParams
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  | succ k ih =>
    rcases ih with ⟨h1pos, h1le, h2pos, h2le⟩
    change 0 < min _ _ ∧ min _ _ ≤ 1 ∧ 0 < min _ _ ∧ min _ _ ≤ 1 / 2
    refine ⟨lt_min (mul_pos h1pos (pow_pos h2pos m)) (by positivity),
      le_trans (min_le_left _ _) (by
        have hpow : (rankParams m k).2 ^ m ≤ 1 := pow_le_one₀ h2pos.le (by linarith)
        nlinarith),
      lt_min h2pos (by positivity),
      le_trans (min_le_left _ _) h2le⟩

lemma rankProb_pos (m : ℕ) : 0 < rankProb m := (rankParams_bounds m m).1
lemma rankEta_pos (m : ℕ) : 0 < rankEta m := (rankParams_bounds m m).2.2.1
lemma rankEta_le_half (m : ℕ) : rankEta m ≤ 1 / 2 := (rankParams_bounds m m).2.2.2

/-- Common threshold `τ(X_I) = l_{1/2}(X_{z₀})` from Lemma 6 (`powers.tex`, Section 4). -/
noncomputable def rankTau {I : Type*} {n q : ℕ} (H : PrunedHost n) (S : ScoreSystem H q)
    (z₀ : I) (x : I → Fin n) : ℝ :=
  lowerQuantile H S (1 / 2) (x z₀)

/-- The Lemma 6 rank event (`powers.tex`, Section 4, `lem:rank`) on a walk `x : I → Fin n`. -/
def RankEvent {I : Type*} [Fintype I] [DecidableEq I] {n q : ℕ}
    (H : PrunedHost n) (S : ScoreSystem H q) (P : ConnectedPiece I)
    (z₀ : I) (flip sideA : Bool) (η : ℝ) (x : I → Fin n) : Prop :=
  0 < H.walkLaw P z₀ flip x ∧
  (1 ≤ rankTau H S z₀ x ∧ rankTau H S z₀ x ≤ H.p⁻¹) ∧
  (∀ z : I, xor (P.isA z) flip = sideA → P.r z = q → rankTau H S z₀ x ≤ S.DeltaScore (x z)) ∧
  (∀ z : I, xor (P.isA z) flip = sideA → P.r z < q → S.DeltaScore (x z) ≤ rankTau H S z₀ x) ∧
  (∀ z : I, xor (P.isA z) flip ≠ sideA →
    rankTau H S z₀ x ≤ S.SScore (x z) ∧ InRankInterval H S η (x z) (rankTau H S z₀ x))

/-- Children-exposure step from a `B`-vertex `v` whose image satisfies `InRankInterval H S η (x v) (tau x)`:
exposing all `A`-children `C` with the requested high (`r = q`) / low (`r < q`) inequalities retains
at least `η ^ |C|` of the prefix probability (`powers.tex`, Lemma 6). -/
private theorem prob_walk_B_children_rank {I : Type*} [Fintype I] [DecidableEq I] {n q : ℕ}
    (H : PrunedHost n) (S_sys : ScoreSystem H q) (P : ConnectedPiece I) (z₀ : I) (flip : Bool)
    {S : Finset I} (hS : P.IsAncestorClosed z₀ S)
    {v : I} (hvS : v ∈ S) (hdisj : Disjoint S (P.children z₀ v))
    {η : ℝ} (hη_nn : 0 ≤ η)
    (tau : (I → Fin n) → ℝ)
    (htau_meas : ∀ x y : I → Fin n, (∀ z ∈ S, x z = y z) → tau x = tau y)
    (E_S : (I → Fin n) → Prop)
    (hE_meas : ∀ x y : I → Fin n, (∀ z ∈ S, x z = y z) → (E_S x ↔ E_S y))
    (hE_rank : ∀ x, E_S x → InRankInterval H S_sys η (x v) (tau x)) :
    let C := P.children z₀ v
    η ^ C.card * prob (H.walkLaw P z₀ flip) E_S ≤
      prob (H.walkLaw P z₀ flip) (fun x => E_S x ∧ ∀ c ∈ C,
        0 < H.degH (x c) ∧
        (P.r c = q → tau x ≤ S_sys.DeltaScore (x c)) ∧
        (P.r c < q → S_sys.DeltaScore (x c) ≤ tau x)) := by
  classical
  intro C
  let S' := S ∪ C
  have hS' : P.IsAncestorClosed z₀ S' := by
    refine ⟨Finset.mem_union_left _ hS.1, fun z hz hzo => ?_⟩
    rcases Finset.mem_union.mp hz with hzS | hzc
    · exact Finset.mem_union_left _ (hS.2 z hzS hzo)
    · rw [← P.eq_parent_of_isParent ((P.mem_children_iff z₀ v z).mp hzc)]
      exact Finset.mem_union_left _ hvS
  have ho_notC : z₀ ∉ C := by
    intro hoC
    have hpar := ((P.mem_children_iff z₀ v z₀).mp hoC).2
    rw [SimpleGraph.dist_self] at hpar
    omega
  have hS'_er : S'.erase z₀ = (S.erase z₀) ∪ C := by
    ext z
    simp only [S', Finset.mem_erase, Finset.mem_union]
    constructor
    · rintro ⟨hzo, hzS | hzC⟩
      · exact Or.inl ⟨hzo, hzS⟩
      · exact Or.inr hzC
    · rintro (⟨hzo, hzS⟩ | hzC)
      · exact ⟨hzo, Or.inl hzS⟩
      · exact ⟨fun h => ho_notC (h ▸ hzC), Or.inr hzC⟩
  have hdisj_er : Disjoint (S.erase z₀) C :=
    Finset.disjoint_of_subset_left (Finset.erase_subset z₀ S) hdisj
  have hpw_split : ∀ x : I → Fin n,
      H.partialWalkWeight P z₀ flip S' x =
        H.partialWalkWeight P z₀ flip S x * ∏ c ∈ C, H.transP (x v) (x c) := by
    intro x
    unfold PrunedHost.partialWalkWeight
    rw [hS'_er, Finset.prod_union hdisj_er, mul_assoc]
    congr 2
    refine Finset.prod_congr rfl fun c hc => ?_
    rw [← P.eq_parent_of_isParent ((P.mem_children_iff z₀ v c).mp hc)]
  let extS : (↥S → Fin n) → (I → Fin n) := fun xS z => if hz : z ∈ S then xS ⟨z, hz⟩ else ⟨0, H.n_pos⟩
  let extS' : (↥S' → Fin n) → (I → Fin n) := fun xS' z => if hz : z ∈ S' then xS' ⟨z, hz⟩ else ⟨0, H.n_pos⟩
  let eSC : (↥S' → Fin n) ≃ (↥S → Fin n) × (↥C → Fin n) := {
    toFun := fun xS' =>
      (fun z => xS' ⟨z.1, Finset.mem_union_left _ z.2⟩,
       fun z => xS' ⟨z.1, Finset.mem_union_right _ z.2⟩)
    invFun := fun p z =>
      if h : z.1 ∈ S then p.1 ⟨z.1, h⟩
      else p.2 ⟨z.1, (Finset.mem_union.mp z.2).resolve_left h⟩
    left_inv := fun xS' => by
      funext ⟨z, hz⟩; by_cases h : z ∈ S <;> simp [h]
    right_inv := fun ⟨xS, xC⟩ => by
      refine Prod.ext (by funext ⟨z, hz⟩; simp [hz]) (by
        funext ⟨z, hz⟩; simp [Finset.disjoint_right.mp hdisj hz])
  }
  let condC : I → ℝ → Fin n → Prop := fun c t w =>
    0 < H.degH w ∧ (P.r c = q → t ≤ S_sys.DeltaScore w) ∧ (P.r c < q → S_sys.DeltaScore w ≤ t)
  let projS' : (I → Fin n) → (↥S' → Fin n) := fun x z => x z.1
  let projS : (I → Fin n) → (↥S → Fin n) := fun x z => x z.1
  have hRHS_eq :
      prob (H.walkLaw P z₀ flip) (fun x => E_S x ∧ ∀ c ∈ C, condC c (tau x) (x c)) =
      ∑ xS : ↥S → Fin n,
        (if E_S (extS xS) then H.partialWalkWeight P z₀ flip S (extS xS) else 0) *
        ∏ c : C, prob (H.transP (xS ⟨v, hvS⟩)) (condC c.1 (tau (extS xS))) := by
    have hcomp : prob (H.walkLaw P z₀ flip) (fun x => E_S x ∧ ∀ c ∈ C, condC c (tau x) (x c)) =
        prob (marginal (H.walkLaw P z₀ flip) projS')
          (fun xS' => E_S (extS' xS') ∧ ∀ c : C, condC c.1 (tau (extS' xS'))
            (xS' ⟨c.1, Finset.mem_union_right _ c.2⟩)) := by
      rw [← prob_comp_eq_prob_marginal]
      refine prob_congr (fun _ => rfl) fun x => ?_
      have hagree : ∀ z ∈ S, x z = extS' (projS' x) z := fun z hz => by simp [extS', projS', S', hz]
      rw [hE_meas x (extS' (projS' x)) hagree, htau_meas x (extS' (projS' x)) hagree]
      simp [projS']
    rw [hcomp]
    unfold prob
    dsimp only [projS']
    simp_rw [H.marginal_walkLaw_ancestorClosed P z₀ flip hS']
    rw [Fintype.sum_equiv eSC _
      (fun p => if E_S (extS' (eSC.symm p)) ∧
          ∀ c : C, condC c.1 (tau (extS' (eSC.symm p))) ((eSC.symm p) ⟨c.1, Finset.mem_union_right _ c.2⟩)
        then H.partialWalkWeight P z₀ flip S' (extS' (eSC.symm p)) else 0)
      (fun xS' => by rw [eSC.symm_apply_apply xS'])]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun xS _ => ?_
    have hrow : ∀ xC : ↥C → Fin n,
        (if E_S (extS' (eSC.symm (xS, xC))) ∧
            ∀ c : C, condC c.1 (tau (extS' (eSC.symm (xS, xC))))
              ((eSC.symm (xS, xC)) ⟨c.1, Finset.mem_union_right _ c.2⟩)
          then H.partialWalkWeight P z₀ flip S' (extS' (eSC.symm (xS, xC))) else 0) =
        (if E_S (extS xS) then H.partialWalkWeight P z₀ flip S (extS xS) else 0) *
          ∏ c : C, (if condC c.1 (tau (extS xS)) (xC c) then H.transP (xS ⟨v, hvS⟩) (xC c) else 0) := by
      intro xC
      have hagreeS : ∀ z ∈ S, extS' (eSC.symm (xS, xC)) z = extS xS z := fun z hz => by
        have hzS' : z ∈ S' := Finset.mem_union_left _ hz
        simp [extS', extS, eSC, hz, hzS']
      have hE_iff := hE_meas _ _ hagreeS
      have htau_eq := htau_meas _ _ hagreeS
      have hv_val : extS' (eSC.symm (xS, xC)) v = xS ⟨v, hvS⟩ := by
        rw [hagreeS v hvS]; simp [extS, hvS]
      have hc_val : ∀ c : C, (eSC.symm (xS, xC)) ⟨c.1, Finset.mem_union_right _ c.2⟩ = xC c := fun c => by
        simp [eSC, Finset.disjoint_right.mp hdisj c.2]
      have hc_ext : ∀ c : C, extS' (eSC.symm (xS, xC)) c.1 = xC c := fun c => by
        have hcS' : c.1 ∈ S' := Finset.mem_union_right _ c.2
        simp [extS', eSC, hcS', Finset.disjoint_right.mp hdisj c.2]
      by_cases hE : E_S (extS xS)
      · rw [ite_eq_left hE]
        by_cases hall : ∀ c : C, condC c.1 (tau (extS xS)) (xC c)
        · have hcond : E_S (extS' (eSC.symm (xS, xC))) ∧
              ∀ c : C, condC c.1 (tau (extS' (eSC.symm (xS, xC))))
                ((eSC.symm (xS, xC)) ⟨c.1, Finset.mem_union_right _ c.2⟩) := by
            refine ⟨hE_iff.mpr hE, fun c => ?_⟩
            rw [htau_eq, hc_val c]; exact hall c
          rw [ite_eq_left hcond, hpw_split,
            H.partialWalkWeight_congr P z₀ flip hS hagreeS,
            Finset.prod_subtype C (p := fun c => c ∈ C) (fun _ => Iff.rfl)]
          congr 1
          refine Finset.prod_congr rfl fun c _ => ?_
          rw [hv_val, hc_ext c, ite_eq_left (hall c)]
        · have hnot : ¬(E_S (extS' (eSC.symm (xS, xC))) ∧
              ∀ c : C, condC c.1 (tau (extS' (eSC.symm (xS, xC))))
                ((eSC.symm (xS, xC)) ⟨c.1, Finset.mem_union_right _ c.2⟩)) := by
            rintro ⟨_, h2⟩; apply hall; intro c
            have := h2 c; rwa [htau_eq, hc_val c] at this
          rw [ite_eq_right hnot]
          push Not at hall
          rcases hall with ⟨c₀, hc₀⟩
          rw [Finset.prod_eq_zero (Finset.mem_univ c₀) (ite_eq_right hc₀), mul_zero]
      · have hnot : ¬(E_S (extS' (eSC.symm (xS, xC))) ∧
            ∀ c : C, condC c.1 (tau (extS' (eSC.symm (xS, xC))))
              ((eSC.symm (xS, xC)) ⟨c.1, Finset.mem_union_right _ c.2⟩)) :=
          fun h => hE (hE_iff.mp h.1)
        rw [ite_eq_right hnot, ite_eq_right hE, zero_mul]
    simp_rw [hrow, ← Finset.mul_sum]
    rw [← Fintype.prod_sum (fun (c : C) (w : Fin n) =>
      if condC c.1 (tau (extS xS)) w then H.transP (xS ⟨v, hvS⟩) w else 0)]
    congr 1
    refine Finset.prod_congr rfl fun c _ => ?_
    refine Finset.sum_congr rfl fun w _ => by split_ifs <;> rfl
  have hLHS_eq :
      prob (H.walkLaw P z₀ flip) E_S =
      ∑ xS : ↥S → Fin n, if E_S (extS xS) then H.partialWalkWeight P z₀ flip S (extS xS) else 0 := by
    have hcomp : prob (H.walkLaw P z₀ flip) E_S =
        prob (marginal (H.walkLaw P z₀ flip) projS) (fun xS => E_S (extS xS)) := by
      rw [← prob_comp_eq_prob_marginal]
      refine prob_congr (fun _ => rfl) fun x =>
        hE_meas x (extS (projS x)) (fun z hz => by simp [extS, projS, hz])
    rw [hcomp]
    unfold prob
    dsimp only [projS]
    simp_rw [H.marginal_walkLaw_ancestorClosed P z₀ flip hS]
    refine Finset.sum_congr rfl fun xS _ => by split_ifs <;> rfl
  rw [hRHS_eq, hLHS_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun xS _ => ?_
  by_cases hE : E_S (extS xS)
  · rw [ite_eq_left hE, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (H.partialWalkWeight_nonneg _ _ _ _ _)
    have hrank : InRankInterval H S_sys η (xS ⟨v, hvS⟩) (tau (extS xS)) := by
      have h1 := hE_rank (extS xS) hE
      simpa [extS, hvS] using h1
    have hper_c : ∀ c : C, η ≤ prob (H.transP (xS ⟨v, hvS⟩)) (condC c.1 (tau (extS xS))) := by
      intro c
      have hdeg_drop : ∀ Q : Fin n → Prop,
          prob (H.transP (xS ⟨v, hvS⟩)) (fun w => 0 < H.degH w ∧ Q w) =
            prob (H.transP (xS ⟨v, hvS⟩)) Q := fun Q => by
        unfold prob
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hw : 0 < H.degH w
        · by_cases hQ : Q w <;> simp [hw, hQ]
        · have h0 : H.transP (xS ⟨v, hvS⟩) w = 0 := by
            by_contra hne
            have hpos : 0 < H.transP (xS ⟨v, hvS⟩) w :=
              lt_of_le_of_ne (H.transP_nonneg _ _) (Ne.symm hne)
            exact hw (H.degH_pos_of_adj (H.subH.symm.symm _ _ (H.adj_of_transP_pos hpos)))
          rw [h0]; split_ifs <;> rfl
      rw [hdeg_drop]
      by_cases hrc : P.r c.1 = q
      · refine le_trans hrank.2 (prob_mono (H.transP_nonneg _) fun w hw => ?_)
        exact ⟨fun _ => hw, fun hlt => False.elim (by omega)⟩
      · by_cases hlt : P.r c.1 < q
        · refine le_trans hrank.1 (prob_mono (H.transP_nonneg _) fun w hw => ?_)
          exact ⟨fun heq => False.elim (hrc heq), fun _ => hw⟩
        · refine le_trans hrank.1 (prob_mono (H.transP_nonneg _) fun w _ => ?_)
          exact ⟨fun heq => False.elim (hrc heq), fun h => False.elim (hlt h)⟩
    have hprod := prod_le_prod_nonneg (Finset.univ : Finset C) (f := fun _ => η)
      (g := fun c => prob (H.transP (xS ⟨v, hvS⟩)) (condC c.1 (tau (extS xS))))
      (fun _ _ => hη_nn) (fun c _ => hper_c c)
    simpa [Finset.prod_const, Finset.card_univ, Fintype.card_coe] using hprod
  · rw [ite_eq_right hE, mul_zero, zero_mul]

/-- Lemma 6 (`lem:rank`, `powers.tex`, Section 4): on any ordered host `H` (`eq:ordered`) and any
connected interior tree `I` with a fixed class-`B` position `z₀`, the common threshold
`τ(X_I) = l_{1/2}(X_{z₀}) ∈ [1, p⁻¹]` satisfies all rank conditions with probability at least
`rankProb |I| > 0` (independent of `n, H, S`). -/
theorem lemma_rank {I : Type*} [Fintype I] [DecidableEq I] {n q : ℕ}
    (H : PrunedHost n) (S_sys : ScoreSystem H q) (P : ConnectedPiece I)
    (z₀ : I) (flip sideA : Bool)
    (hz₀B : xor (P.isA z₀) flip ≠ sideA)
    (hr_le : ∀ z : I, P.r z ≤ q)
    (hord : IsOrderedHost H S_sys sideA) :
    rankProb (Fintype.card I) ≤
      prob (H.walkLaw P z₀ flip)
        (RankEvent H S_sys P z₀ flip sideA (rankEta (Fintype.card I))) := by
  classical
  let m := Fintype.card I
  let tau : (I → Fin n) → ℝ := rankTau H S_sys z₀
  let RankCore : ℝ → Finset I → (I → Fin n) → Prop := fun η S x =>
    (∀ z ∈ S, 0 < H.degH (x z)) ∧
    (∀ z ∈ S, xor (P.isA z) flip = sideA → P.r z = q → tau x ≤ S_sys.DeltaScore (x z)) ∧
    (∀ z ∈ S, xor (P.isA z) flip = sideA → P.r z < q → S_sys.DeltaScore (x z) ≤ tau x) ∧
    (∀ z ∈ S, xor (P.isA z) flip ≠ sideA → InRankInterval H S_sys η (x z) (tau x))
  have hwalk_prob := H.walkLaw_isProb P z₀ flip
  have hind : ∀ k : ℕ, k ≤ m →
      ∃ Done S : Finset I, IsExposed P z₀ Done S ∧ Done.card = k ∧
        (rankParams m k).1 ≤ prob (H.walkLaw P z₀ flip) (RankCore (rankParams m k).2 S) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨∅, {z₀}, isExposed_empty P z₀, Finset.card_empty, ?_⟩
      change 1 ≤ prob (H.walkLaw P z₀ flip) (RankCore (1 / 2) {z₀})
      rw [← prob_and_law_pos_eq hwalk_prob.1]
      have hall : prob (H.walkLaw P z₀ flip) (fun x => RankCore (1 / 2) {z₀} x ∧ 0 < H.walkLaw P z₀ flip x) =
          prob (H.walkLaw P z₀ flip) (fun x => 0 < H.walkLaw P z₀ flip x) := by
        refine prob_congr (fun _ => rfl) fun x => ?_
        constructor
        · exact fun h => h.2
        · intro hpos
          refine ⟨?_, hpos⟩
          have hdeg0 : 0 < H.degH (x z₀) := (H.walkLaw_pos_properties P z₀ flip hpos).1 z₀ |>.1
          refine ⟨fun z hz => by rw [Finset.mem_singleton.mp hz]; exact hdeg0,
            fun z hz hA => by rw [Finset.mem_singleton.mp hz] at hA; exact False.elim (hz₀B hA),
            fun z hz hA => by rw [Finset.mem_singleton.mp hz] at hA; exact False.elim (hz₀B hA),
            fun z hz _ => ?_⟩
          rw [Finset.mem_singleton.mp hz]
          rw [inRankInterval_iff_quantiles H S_sys (by norm_num) (by norm_num) hdeg0]
          exact ⟨le_rfl, lowerQuantile_le_upperQuantile H S_sys (by norm_num) le_rfl hdeg0⟩
      rw [hall, prob_congr (fun _ => rfl) (F := fun x => True ∧ 0 < H.walkLaw P z₀ flip x) (fun _ => by simp),
        prob_and_law_pos_eq hwalk_prob.1, prob_true, hwalk_prob.2]
    | succ k ih =>
      intro hk
      obtain ⟨Done, S, hexp, hcard, hbound⟩ := ih (Nat.le_of_succ_le hk)
      have hne : (Finset.univ \ Done).Nonempty := by
        rw [Finset.sdiff_nonempty]
        intro hsub
        have hle : m ≤ Done.card := by simpa [m, Finset.card_univ] using Finset.card_le_card hsub
        omega
      obtain ⟨v, hvS, hvnotD⟩ := exists_unexposed_mem P z₀ hexp hne
      obtain ⟨hdisj, hexp'⟩ := isExposed_insert P z₀ hexp hvS hvnotD
      let C := P.children z₀ v
      let δ := (rankParams m k).1
      let η := (rankParams m k).2
      let δ' := (rankParams m (k + 1)).1
      let η' := (rankParams m (k + 1)).2
      have hpb := rankParams_bounds m k
      have hpb' := rankParams_bounds m (k + 1)
      have hη'_le_η : η' ≤ η := min_le_left _ _
      have hmeas_E : ∀ x y : I → Fin n, (∀ z ∈ S, x z = y z) → (RankCore η S x ↔ RankCore η S y) := by
        intro x y hxy
        have htau : tau x = tau y := by unfold tau rankTau; rw [hxy z₀ hexp.1.1]
        simp only [RankCore, htau]
        constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩
        · exact fun z hz => by rw [← hxy z hz]; exact h1 z hz
        · exact fun z hz => by rw [← hxy z hz]; exact h2 z hz
        · exact fun z hz => by rw [← hxy z hz]; exact h3 z hz
        · exact fun z hz => by rw [← hxy z hz]; exact h4 z hz
        · exact fun z hz => by rw [hxy z hz]; exact h1 z hz
        · exact fun z hz => by rw [hxy z hz]; exact h2 z hz
        · exact fun z hz => by rw [hxy z hz]; exact h3 z hz
        · exact fun z hz => by rw [hxy z hz]; exact h4 z hz
      refine ⟨insert v Done, S ∪ C, hexp', by rw [Finset.card_insert_of_notMem hvnotD, hcard], ?_⟩
      by_cases hvA : xor (P.isA v) flip = sideA
      · -- Case `v ∈ A`: `v ≠ z₀`, parent `u ∈ S ∩ B`, all children `c ∈ C` lie in `B`.
        have hvz₀ : v ≠ z₀ := fun h => hz₀B (h ▸ hvA)
        let u := P.parent z₀ v
        have huS : u ∈ S := hexp.1.2 v hvS hvz₀
        have huB : xor (P.isA u) flip ≠ sideA := by
          have hadj := P.parent_adj z₀ hvz₀
          have hdiff := P.proper hadj
          generalize P.isA u = b1 at hdiff ⊢
          generalize P.isA v = b2 at hdiff hvA
          revert hdiff hvA; cases b1 <;> cases b2 <;> cases flip <;> cases sideA <;> decide
        have hcB : ∀ c ∈ C, xor (P.isA c) flip ≠ sideA := by
          intro c hc
          have hdiff := P.proper ((P.mem_children_iff z₀ v c).mp hc).1
          generalize P.isA v = b1 at hdiff hvA
          generalize P.isA c = b2 at hdiff ⊢
          revert hdiff hvA; cases b1 <;> cases b2 <;> cases flip <;> cases sideA <;> decide
        have hC_card_le : C.card ≤ m := Finset.card_le_univ C
        have hC_eta'_le : (C.card : ℝ) * η' ≤ (δ / 2) ^ (m + 1) / 2 := by
          have h1 : η' ≤ (δ / 2) ^ (m + 1) / (2 * ((m : ℝ) + 1)) := min_le_right _ _
          have h2 : (C.card : ℝ) ≤ (m : ℝ) + 1 := by
            have : (C.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hC_card_le
            linarith
          have hden : (0 : ℝ) < 2 * ((m : ℝ) + 1) := by positivity
          calc (C.card : ℝ) * η'
              ≤ ((m : ℝ) + 1) * ((δ / 2) ^ (m + 1) / (2 * ((m : ℝ) + 1))) :=
                mul_le_mul h2 h1 hpb'.2.2.1.le (by positivity)
            _ = (δ / 2) ^ (m + 1) / 2 := by field_simp [ne_of_gt (show (0 : ℝ) < (m : ℝ) + 1 by positivity)]
        have hδ'_le : δ' ≤ (δ / 2) ^ (m + 1) / 2 := min_le_right _ _
        have hpow_mono : (δ / 2) ^ (m + 1) ≤ (prob (H.walkLaw P z₀ flip) (RankCore η S) / 2) ^ (C.card + 1) := by
          calc (δ / 2) ^ (m + 1)
              ≤ (δ / 2) ^ (C.card + 1) :=
                pow_le_pow_of_le_one (by linarith [hpb.1]) (by linarith [hpb.2.1]) (Nat.succ_le_succ hC_card_le)
            _ ≤ (prob (H.walkLaw P z₀ flip) (RankCore η S) / 2) ^ (C.card + 1) :=
                pow_le_pow_left₀ (by linarith [hpb.1]) (by linarith) (C.card + 1)
        by_cases hrvq : P.r v = q
        · -- High case (`r v = q`, `τ ≤ Δ(x v)`): require `l_{η'}(x c) ≤ l_{η'}(x u)` and `Δ(x v) ≤ h_{η'}(x c)`.
          have hord_step := prob_walk_children_order_lower H P z₀ flip hexp.1 hvS hvz₀ hdisj
            (lowerQuantile H S_sys η') (RankCore η S) hmeas_E
          let Bad : I → (I → Fin n) → Prop := fun c x =>
            upperQuantile H S_sys η' (x c) < S_sys.DeltaScore (x v)
          have hBad_c : ∀ c ∈ C, prob (H.walkLaw P z₀ flip) (Bad c) ≤ η' := by
            intro c hc
            have hadj_cv : P.tree.Adj c v := P.tree.symm.symm _ _ ((P.mem_children_iff z₀ v c).mp hc).1
            rw [prob_comp_eq_prob_marginal (H.walkLaw P z₀ flip) (fun x : I → Fin n => (x c, x v))
              (fun p => upperQuantile H S_sys η' p.1 < S_sys.DeltaScore p.2)]
            unfold prob
            rw [Fintype.sum_prod_type]
            have hrow : ∀ w : Fin n,
                (∑ a : Fin n, if upperQuantile H S_sys η' w < S_sys.DeltaScore a then
                  marginal (H.walkLaw P z₀ flip) (fun x : I → Fin n => (x c, x v)) (w, a) else 0) =
                H.nuClass (xor (P.isA c) flip) w *
                  prob (H.transP w) (fun a => upperQuantile H S_sys η' w < S_sys.DeltaScore a) := by
              intro w
              unfold prob
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [walkLaw_edge_marginal H P z₀ flip hadj_cv w a]
              split_ifs <;> ring
            simp_rw [hrow]
            calc ∑ w : Fin n, H.nuClass (xor (P.isA c) flip) w *
                    prob (H.transP w) (fun a => upperQuantile H S_sys η' w < S_sys.DeltaScore a)
                ≤ ∑ w : Fin n, H.nuClass (xor (P.isA c) flip) w * η' := by
                  refine Finset.sum_le_sum fun w _ => ?_
                  rcases lt_or_eq_of_le (H.nuClass_nonneg (xor (P.isA c) flip) w) with hpos | h0
                  · have hdegw := (H.degH_pos_of_nuClass_pos hpos).1
                    exact mul_le_mul_of_nonneg_left
                      (prob_upperQuantile_lt_Delta_lt H S_sys hpb'.2.2.1 (by linarith [hpb'.2.2.2]) hdegw).le hpos.le
                  · rw [← h0, zero_mul, zero_mul]
              _ = η' := by rw [← Finset.sum_mul, (H.nuClass_isProb _).2, one_mul]
          have hBad_tot : prob (H.walkLaw P z₀ flip) (fun x => ∃ c ∈ C, Bad c x) ≤ (C.card : ℝ) * η' := by
            calc prob (H.walkLaw P z₀ flip) (fun x => ∃ c ∈ C, Bad c x)
                ≤ ∑ c ∈ C, prob (H.walkLaw P z₀ flip) (Bad c) :=
                  prob_exists_finset_le hwalk_prob.1 C Bad
              _ ≤ ∑ _c ∈ C, η' := Finset.sum_le_sum hBad_c
              _ = (C.card : ℝ) * η' := by rw [Finset.sum_const, nsmul_eq_mul]
          let Good := fun x : I → Fin n =>
            (RankCore η S x ∧ ∀ c ∈ C, lowerQuantile H S_sys η' (x c) ≤ lowerQuantile H S_sys η' (x u)) ∧
            ¬(∃ c ∈ C, Bad c x) ∧ 0 < H.walkLaw P z₀ flip x
          have hGood_ge : (δ / 2) ^ (m + 1) / 2 ≤ prob (H.walkLaw P z₀ flip) Good := by
            have h1 := prob_and_law_pos_eq hwalk_prob.1
              (fun x => (RankCore η S x ∧ ∀ c ∈ C, lowerQuantile H S_sys η' (x c) ≤ lowerQuantile H S_sys η' (x u)) ∧
                ¬(∃ c ∈ C, Bad c x))
            have h2 := prob_add_prob_and_not (H.walkLaw P z₀ flip)
              (fun x => RankCore η S x ∧ ∀ c ∈ C, lowerQuantile H S_sys η' (x c) ≤ lowerQuantile H S_sys η' (x u))
              (fun x => ∃ c ∈ C, Bad c x)
            have h3 := prob_and_le_right hwalk_prob.1
              (fun x => RankCore η S x ∧ ∀ c ∈ C, lowerQuantile H S_sys η' (x c) ≤ lowerQuantile H S_sys η' (x u))
              (fun x => ∃ c ∈ C, Bad c x)
            have h4 : prob (H.walkLaw P z₀ flip) Good =
                prob (H.walkLaw P z₀ flip) (fun x =>
                  (RankCore η S x ∧ ∀ c ∈ C, lowerQuantile H S_sys η' (x c) ≤ lowerQuantile H S_sys η' (x u)) ∧
                  ¬(∃ c ∈ C, Bad c x)) := by
              rw [← h1]
              exact prob_congr (fun _ => rfl) fun _ => by tauto
            linarith
          refine le_trans hδ'_le (le_trans hGood_ge (prob_mono hwalk_prob.1 ?_))
          rintro x ⟨⟨hRC, hlow⟩, hnoBad, hpos⟩
          push Not at hnoBad
          have hdeg_all := (H.walkLaw_pos_properties P z₀ flip hpos).1
          refine ⟨fun z _ => (hdeg_all z).1,
            fun z hz hA hq => ?_,
            fun z hz hA hlt => ?_,
            fun z hz hzB => ?_⟩
          · rcases Finset.mem_union.mp hz with hzS | hzC
            · exact hRC.2.1 z hzS hA hq
            · exact False.elim (hcB z hzC hA)
          · rcases Finset.mem_union.mp hz with hzS | hzC
            · exact hRC.2.2.1 z hzS hA hlt
            · exact False.elim (hcB z hzC hA)
          · rcases Finset.mem_union.mp hz with hzS | hzC
            · exact (hRC.2.2.2 z hzS hzB).mono_eta hη'_le_η
            · rw [inRankInterval_iff_quantiles H S_sys hpb'.2.2.1 (by linarith [hpb'.2.2.2]) (hdeg_all z).1]
              have hu_rank := (inRankInterval_iff_quantiles H S_sys hpb.2.2.1 (by linarith [hpb.2.2.2])
                (hdeg_all u).1 _).mp (hRC.2.2.2 u huS huB)
              have hl_mono := lowerQuantile_mono_eta H S_sys hpb'.2.2.1 hη'_le_η (by linarith [hpb.2.2.2]) (hdeg_all u).1
              have hv_high : tau x ≤ S_sys.DeltaScore (x v) := hRC.2.1 v hvS hvA hrvq
              have hup_ge : S_sys.DeltaScore (x v) ≤ upperQuantile H S_sys η' (x z) := not_lt.mp (hnoBad z hzC)
              exact ⟨le_trans (hlow z hzC) (le_trans hl_mono hu_rank.1), le_trans hv_high hup_ge⟩
        · -- Low case (`r v < q`, `Δ(x v) ≤ τ`): require `h_{η'}(x u) ≤ h_{η'}(x c)` and `l_{η'}(x c) ≤ Δ(x v)`.
          have hrv_lt : P.r v < q := lt_of_le_of_ne (hr_le v) hrvq
          have hord_step := prob_walk_children_order_upper H P z₀ flip hexp.1 hvS hvz₀ hdisj
            (upperQuantile H S_sys η') (RankCore η S) hmeas_E
          let Bad : I → (I → Fin n) → Prop := fun c x =>
            S_sys.DeltaScore (x v) < lowerQuantile H S_sys η' (x c)
          have hBad_c : ∀ c ∈ C, prob (H.walkLaw P z₀ flip) (Bad c) ≤ η' := by
            intro c hc
            have hadj_cv : P.tree.Adj c v := P.tree.symm.symm _ _ ((P.mem_children_iff z₀ v c).mp hc).1
            rw [prob_comp_eq_prob_marginal (H.walkLaw P z₀ flip) (fun x : I → Fin n => (x c, x v))
              (fun p => S_sys.DeltaScore p.2 < lowerQuantile H S_sys η' p.1)]
            unfold prob
            rw [Fintype.sum_prod_type]
            have hrow : ∀ w : Fin n,
                (∑ a : Fin n, if S_sys.DeltaScore a < lowerQuantile H S_sys η' w then
                  marginal (H.walkLaw P z₀ flip) (fun x : I → Fin n => (x c, x v)) (w, a) else 0) =
                H.nuClass (xor (P.isA c) flip) w *
                  prob (H.transP w) (fun a => S_sys.DeltaScore a < lowerQuantile H S_sys η' w) := by
              intro w
              unfold prob
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [walkLaw_edge_marginal H P z₀ flip hadj_cv w a]
              split_ifs <;> ring
            simp_rw [hrow]
            calc ∑ w : Fin n, H.nuClass (xor (P.isA c) flip) w *
                    prob (H.transP w) (fun a => S_sys.DeltaScore a < lowerQuantile H S_sys η' w)
                ≤ ∑ w : Fin n, H.nuClass (xor (P.isA c) flip) w * η' := by
                  refine Finset.sum_le_sum fun w _ => ?_
                  rcases lt_or_eq_of_le (H.nuClass_nonneg (xor (P.isA c) flip) w) with hpos | h0
                  · have hdegw := (H.degH_pos_of_nuClass_pos hpos).1
                    exact mul_le_mul_of_nonneg_left
                      (prob_Delta_lt_lowerQuantile_lt H S_sys hpb'.2.2.1 (by linarith [hpb'.2.2.2]) hdegw).le hpos.le
                  · rw [← h0, zero_mul, zero_mul]
              _ = η' := by rw [← Finset.sum_mul, (H.nuClass_isProb _).2, one_mul]
          have hBad_tot : prob (H.walkLaw P z₀ flip) (fun x => ∃ c ∈ C, Bad c x) ≤ (C.card : ℝ) * η' := by
            calc prob (H.walkLaw P z₀ flip) (fun x => ∃ c ∈ C, Bad c x)
                ≤ ∑ c ∈ C, prob (H.walkLaw P z₀ flip) (Bad c) :=
                  prob_exists_finset_le hwalk_prob.1 C Bad
              _ ≤ ∑ _c ∈ C, η' := Finset.sum_le_sum hBad_c
              _ = (C.card : ℝ) * η' := by rw [Finset.sum_const, nsmul_eq_mul]
          let Good := fun x : I → Fin n =>
            (RankCore η S x ∧ ∀ c ∈ C, upperQuantile H S_sys η' (x u) ≤ upperQuantile H S_sys η' (x c)) ∧
            ¬(∃ c ∈ C, Bad c x) ∧ 0 < H.walkLaw P z₀ flip x
          have hGood_ge : (δ / 2) ^ (m + 1) / 2 ≤ prob (H.walkLaw P z₀ flip) Good := by
            have h1 := prob_and_law_pos_eq hwalk_prob.1
              (fun x => (RankCore η S x ∧ ∀ c ∈ C, upperQuantile H S_sys η' (x u) ≤ upperQuantile H S_sys η' (x c)) ∧
                ¬(∃ c ∈ C, Bad c x))
            have h2 := prob_add_prob_and_not (H.walkLaw P z₀ flip)
              (fun x => RankCore η S x ∧ ∀ c ∈ C, upperQuantile H S_sys η' (x u) ≤ upperQuantile H S_sys η' (x c))
              (fun x => ∃ c ∈ C, Bad c x)
            have h3 := prob_and_le_right hwalk_prob.1
              (fun x => RankCore η S x ∧ ∀ c ∈ C, upperQuantile H S_sys η' (x u) ≤ upperQuantile H S_sys η' (x c))
              (fun x => ∃ c ∈ C, Bad c x)
            have h4 : prob (H.walkLaw P z₀ flip) Good =
                prob (H.walkLaw P z₀ flip) (fun x =>
                  (RankCore η S x ∧ ∀ c ∈ C, upperQuantile H S_sys η' (x u) ≤ upperQuantile H S_sys η' (x c)) ∧
                  ¬(∃ c ∈ C, Bad c x)) := by
              rw [← h1]
              exact prob_congr (fun _ => rfl) fun _ => by tauto
            linarith
          refine le_trans hδ'_le (le_trans hGood_ge (prob_mono hwalk_prob.1 ?_))
          rintro x ⟨⟨hRC, hup⟩, hnoBad, hpos⟩
          push Not at hnoBad
          have hdeg_all := (H.walkLaw_pos_properties P z₀ flip hpos).1
          refine ⟨fun z _ => (hdeg_all z).1,
            fun z hz hA hq => ?_,
            fun z hz hA hlt => ?_,
            fun z hz hzB => ?_⟩
          · rcases Finset.mem_union.mp hz with hzS | hzC
            · exact hRC.2.1 z hzS hA hq
            · exact False.elim (hcB z hzC hA)
          · rcases Finset.mem_union.mp hz with hzS | hzC
            · exact hRC.2.2.1 z hzS hA hlt
            · exact False.elim (hcB z hzC hA)
          · rcases Finset.mem_union.mp hz with hzS | hzC
            · exact (hRC.2.2.2 z hzS hzB).mono_eta hη'_le_η
            · rw [inRankInterval_iff_quantiles H S_sys hpb'.2.2.1 (by linarith [hpb'.2.2.2]) (hdeg_all z).1]
              have hu_rank := (inRankInterval_iff_quantiles H S_sys hpb.2.2.1 (by linarith [hpb.2.2.2])
                (hdeg_all u).1 _).mp (hRC.2.2.2 u huS huB)
              have hh_anti := upperQuantile_anti_eta H S_sys hpb'.2.2.1 hη'_le_η (by linarith [hpb.2.2.2]) (hdeg_all u).1
              have hv_low : S_sys.DeltaScore (x v) ≤ tau x := hRC.2.2.1 v hvS hvA hrv_lt
              have hlow_le : lowerQuantile H S_sys η' (x z) ≤ S_sys.DeltaScore (x v) := not_lt.mp (hnoBad z hzC)
              exact ⟨le_trans hlow_le hv_low, le_trans hu_rank.2 (le_trans hh_anti (hup z hzC))⟩
      · -- Case `v ∈ B`: all children `c ∈ C` lie in `A`.
        have hcA : ∀ c ∈ C, xor (P.isA c) flip = sideA := by
          intro c hc
          have hdiff := P.proper ((P.mem_children_iff z₀ v c).mp hc).1
          generalize P.isA v = b1 at hdiff hvA
          generalize P.isA c = b2 at hdiff ⊢
          revert hdiff hvA; cases b1 <;> cases b2 <;> cases flip <;> cases sideA <;> decide
        have hstep := prob_walk_B_children_rank H S_sys P z₀ flip hexp.1 hvS hdisj hpb.2.2.1.le
          tau (fun x y hxy => by unfold tau rankTau; rw [hxy z₀ hexp.1.1])
          (RankCore η S) hmeas_E (fun x hRC => hRC.2.2.2 v hvS hvA)
        have hδ'_le : δ' ≤ δ * η ^ m := min_le_left _ _
        have hC_le : C.card ≤ m := Finset.card_le_univ C
        have hpow_ge : η ^ m ≤ η ^ C.card :=
          pow_le_pow_of_le_one hpb.2.2.1.le (by linarith [hpb.2.2.2]) hC_le
        have hmul_le : δ * η ^ m ≤ η ^ C.card * prob (H.walkLaw P z₀ flip) (RankCore η S) := by
          rw [mul_comm]
          exact mul_le_mul hpow_ge hbound hpb.1.le (pow_nonneg hpb.2.2.1.le _)
        refine le_trans hδ'_le (le_trans hmul_le (le_trans hstep (prob_mono hwalk_prob.1 ?_)))
        rintro x ⟨hRC, hC⟩
        refine ⟨fun z hz => ?_, fun z hz hA hq => ?_, fun z hz hA hlt => ?_, fun z hz hzB => ?_⟩
        · rcases Finset.mem_union.mp hz with hzS | hzC
          · exact hRC.1 z hzS
          · exact (hC z hzC).1
        · rcases Finset.mem_union.mp hz with hzS | hzC
          · exact hRC.2.1 z hzS hA hq
          · exact (hC z hzC).2.1 hq
        · rcases Finset.mem_union.mp hz with hzS | hzC
          · exact hRC.2.2.1 z hzS hA hlt
          · exact (hC z hzC).2.2 hlt
        · rcases Finset.mem_union.mp hz with hzS | hzC
          · exact (hRC.2.2.2 z hzS hzB).mono_eta hη'_le_η
          · exact False.elim (hzB (hcA z hzC))
  obtain ⟨Done, S, hexp, hcard, hbound⟩ := hind m le_rfl
  have hDone_univ : Done = Finset.univ := Finset.eq_univ_of_card Done hcard
  have hS_univ : S = Finset.univ :=
    Finset.Subset.antisymm (Finset.subset_univ S) (hDone_univ ▸ hexp.2.1)
  rw [hS_univ, ← prob_and_law_pos_eq hwalk_prob.1] at hbound
  refine le_trans hbound (prob_mono hwalk_prob.1 ?_)
  rintro x ⟨hRC, hpos⟩
  have hprop := (H.walkLaw_pos_properties P z₀ flip hpos).1
  have hz₀_side : H.hostG.side (x z₀) ≠ sideA := by rw [(hprop z₀).2]; exact hz₀B
  obtain ⟨a₀, ha₀_adj, ha₀_eq⟩ := lowerQuantile_mem_image H S_sys (η := 1 / 2) (by norm_num) (hprop z₀).1
  have htau_ge1 : 1 ≤ tau x := by
    change 1 ≤ lowerQuantile H S_sys (1 / 2) (x z₀)
    rw [← ha₀_eq]; exact S_sys.one_le_DeltaScore a₀
  have htau_le_invp : tau x ≤ H.p⁻¹ := by
    have hS_ge := (hRC.2.2.2 z₀ (Finset.mem_univ z₀) hz₀B).SScore_ge hord (rankEta_pos m) hz₀_side
    exact le_trans hS_ge (S_sys.SScore_le_inv_p (x z₀))
  refine ⟨hpos, ⟨htau_ge1, htau_le_invp⟩,
    fun z hA hq => hRC.2.1 z (Finset.mem_univ z) hA hq,
    fun z hA hlt => hRC.2.2.1 z (Finset.mem_univ z) hA hlt,
    fun z hzB => ?_⟩
  have hz_rank := hRC.2.2.2 z (Finset.mem_univ z) hzB
  have hz_side : H.hostG.side (x z) ≠ sideA := by rw [(hprop z).2]; exact hzB
  exact ⟨hz_rank.SScore_ge hord (rankEta_pos m) hz_side, hz_rank⟩

/-- Consequence of Lemma 6 (`powers.tex`, Section 4): on `RankEvent`, every position `z ∈ I`
satisfies `τ^{b_z} ≤ B_z(X_z)` for `mainLabelScheme`. -/
theorem rankEvent_B_ge_tau_pow {I : Type*} [Fintype I] [DecidableEq I] {n q : ℕ}
    (H : PrunedHost n) (S : ScoreSystem H q) (P : ConnectedPiece I)
    (z₀ : I) (flip sideA : Bool) (hr_le : ∀ z : I, P.r z ≤ q) {η : ℝ} {x : I → Fin n}
    (hrank : RankEvent H S P z₀ flip sideA η x) (z : I) :
    (rankTau H S z₀ x) ^ (bVertex q (decide (xor (P.isA z) flip = sideA)) (P.r z)) ≤
      (mainLabelScheme H S P flip sideA hr_le).B z (x z) := by
  have htau1 : 1 ≤ rankTau H S z₀ x := hrank.2.1.1
  dsimp only [mainLabelScheme]
  by_cases hA : xor (P.isA z) flip = sideA
  · rw [ite_eq_left hA]
    simp only [hA, decide_true, bVertex, ↓reduceIte]
    by_cases hq : P.r z = q
    · rw [ite_eq_left hq, ite_eq_left hq, pow_one]
      exact hrank.2.2.1 z hA hq
    · rw [ite_eq_right hq, ite_eq_right hq, pow_zero]
  · rw [ite_eq_right hA]
    simp only [hA, decide_false, bVertex, Bool.false_eq_true, ↓reduceIte]
    by_cases h3 : 3 ≤ P.r z
    · rw [ite_eq_left h3]
      have hS_ge : rankTau H S z₀ x ≤ S.SScore (x z) := (hrank.2.2.2.2 z hA).1
      have hrz_q := hr_le z
      have hD := S.SScore_rpow_le_DScore (j := P.r z - 1) (by omega) (by omega) (x z)
      have hexp : (((P.r z - 1 : ℕ) : ℝ) - 1) = ((P.r z - 2 : ℕ) : ℝ) := by
        have h1 : 1 ≤ P.r z := P.r_pos z
        have h2 : 2 ≤ P.r z := by omega
        rw [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_one]
        push_cast; ring
      rw [hexp, Real.rpow_natCast] at hD
      exact le_trans (pow_le_pow_left₀ (by linarith) hS_ge (P.r z - 2)) hD
    · rw [ite_eq_right h3]
      have h0 : P.r z - 2 = 0 := by omega
      rw [h0, pow_zero]

/-- Lifting `lemma_rank` to `walkLabelLaw` rooted at ANY `origin : I` (via rerooting invariance). -/
theorem lemma_rank_walkLabel {I : Type*} [Fintype I] [DecidableEq I] {n q : ℕ}
    (H : PrunedHost n) (S : ScoreSystem H q) (P : ConnectedPiece I)
    (origin z₀ : I) (flip sideA : Bool)
    (hz₀B : xor (P.isA z₀) flip ≠ sideA)
    (hr_le : ∀ z : I, P.r z ≤ q)
    (hord : IsOrderedHost H S sideA)
    (L : LabelScheme H P flip) :
    rankProb (Fintype.card I) ≤
      prob (walkLabelLaw H P origin flip L)
        (fun ω => RankEvent H S P z₀ flip sideA (rankEta (Fintype.card I)) ω.1) := by
  rw [prob_comp_eq_prob_marginal (walkLabelLaw H P origin flip L) Prod.fst _,
    walkLabelLaw_marginal_walk]
  have hreroot : H.walkLaw P origin flip = H.walkLaw P z₀ flip := by
    funext x; exact H.walkLaw_reroot P origin z₀ flip x
  rw [hreroot]
  exact lemma_rank H S P z₀ flip sideA hz₀B hr_le hord

/-- Asymptotic `PositiveEvent` version of Lemma 6 (`lem:rank`). -/
theorem lemma_rank_positive_event {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ → ℕ} {q : ℕ}
    (H : ∀ k, PrunedHost (n k)) (S : ∀ k, ScoreSystem (H k) q)
    (P : ConnectedPiece I) (origin z₀ : I) (flip sideA : Bool)
    (hz₀B : xor (P.isA z₀) flip ≠ sideA)
    (hr_le : ∀ z : I, P.r z ≤ q)
    (hord : ∀ k, IsOrderedHost (H k) (S k) sideA)
    (L : ∀ k, LabelScheme (H k) P flip) :
    PositiveEvent (walkLabelProbSeq H P origin flip L)
      (fun k ω => RankEvent (H k) (S k) P z₀ flip sideA (rankEta (Fintype.card I)) ω.1) :=
  ⟨rankProb (Fintype.card I), rankProb_pos (Fintype.card I),
   fun k => lemma_rank_walkLabel (H k) (S k) P origin z₀ flip sideA hz₀B hr_le (hord k) (L k)⟩

/-! ### Section 4.1: Downward Branch Law, Slope Binning, and Sorted First Labels (`eq:sort`) -/

/-- Complement of `downSubtree origin z` equals `downSubtree z (parent origin z)` for `z ≠ origin`. -/
lemma compl_downSubtree_eq_downSubtree_parent {I : Type*} [Fintype I] [DecidableEq I]
    (P : ConnectedPiece I) {origin z : I} (hzo : z ≠ origin) :
    Finset.univ \ P.downSubtree origin z = P.downSubtree z (P.parent origin z) := by
  let u := P.parent origin z
  have hpar := P.isParent_parent origin hzo
  have hzu_adj : P.tree.Adj z u := P.tree.symm.symm _ _ hpar.1
  have hdist_zu : P.tree.dist z u = 1 := P.dist_adj hzu_adj
  ext w
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, P.mem_downSubtree_iff]
  constructor
  · intro hwnot
    suffices h : ∀ d : ℕ, ∀ w : I, P.tree.dist z w = d → ¬P.IsDescendant origin z w →
        P.IsDescendant z u w by
      exact h (P.tree.dist z w) w rfl hwnot
    intro d
    induction d with
    | zero =>
      intro w hd hnot
      have hwz : w = z := ((P.dist_eq_zero_iff z w).mp hd).symm
      exact False.elim (hnot (hwz ▸ P.isDescendant_refl origin z))
    | succ d ih =>
      intro w hd hnot
      have hwz : w ≠ z := by intro h; rw [h, SimpleGraph.dist_self] at hd; omega
      let p := P.parent z w
      have hp_par := P.isParent_parent z hwz
      have hdp : P.tree.dist z p = d := by
        have h2 : P.tree.dist z w = P.tree.dist z p + 1 := hp_par.2
        omega
      by_cases hpu : p = u
      · unfold ConnectedPiece.IsDescendant
        have hduw : P.tree.dist u w = 1 := P.dist_adj (hpu ▸ hp_par.1)
        have hdzw : P.tree.dist z w = 2 := by
          have h2 : P.tree.dist z w = P.tree.dist z p + 1 := hp_par.2
          rw [hpu, hdist_zu] at h2; omega
        omega
      · by_cases hp_desc : P.IsDescendant origin z p
        · have hp_mem : p ∈ P.downSubtree origin z := (P.mem_downSubtree_iff origin z p).mpr hp_desc
          have hwnot_mem : w ∉ P.downSubtree origin z := fun hm =>
            hnot ((P.mem_downSubtree_iff origin z w).mp hm)
          have hpz : p = z :=
            eq_root_of_adj_mem_downSubtree_notMem P origin z p w hp_mem hwnot_mem hp_par.1
          have hzw : P.tree.Adj z w := hpz ▸ hp_par.1
          by_cases hwu : w = u
          · rw [hwu]; exact P.isDescendant_refl z u
          · exfalso
            rcases P.isTree.dist_eq_dist_add_one_of_adj origin hzw with hup | hdn
            · have hwp : P.IsParent origin w z := ⟨P.tree.symm.symm _ _ hzw, hup⟩
              exact hwu (P.eq_parent_of_isParent hwp)
            · exact hnot (P.isDescendant_of_isParent ⟨hzw, hdn⟩)
        · have hpu_desc : P.IsDescendant z u p := ih p hdp hp_desc
          unfold ConnectedPiece.IsDescendant at hpu_desc ⊢
          have htri1 := P.dist_triangle z u w
          have htri2 := P.dist_triangle u p w
          have hdpw : P.tree.dist p w = 1 := P.dist_adj hp_par.1
          have h2 : P.tree.dist z w = P.tree.dist z p + 1 := hp_par.2
          omega
  · intro hwu hzw
    unfold ConnectedPiece.IsDescendant at hwu hzw
    have htri : P.tree.dist origin w ≤ P.tree.dist origin u + P.tree.dist u w := P.dist_triangle origin u w
    have h2 : P.tree.dist origin z = P.tree.dist origin u + 1 := hpar.2
    have hwu' : P.tree.dist z u + P.tree.dist u w = P.tree.dist z w := hwu
    omega

/-- Physical labels in the descending side of `z` excluding `f z 0` (`powers.tex`, Section 4.1). -/
abbrev DownObs {I : Type*} [Fintype I] [DecidableEq I] (P : ConnectedPiece I)
    (origin z : I) (n : ℕ) :=
  (Fin (P.r z - 1) → Fin n) × (∀ w : ↥((P.downSubtree origin z).erase z), Fin (P.r w.1) → Fin n)

/-- Extract the downward observation `o_z` from a full label tuple `f`. -/
def downObsOf {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (P : ConnectedPiece I) (origin z : I) (f : LabelTuple P n) : DownObs P origin z n :=
  (fun i => f z ⟨i.1 + 1, by omega⟩, fun w => f w.1)

/-- Unrestricted conditional law `L_v(o)` of the downward observation `o_z` given `X_z = v`
(`powers.tex`, Section 4.1). -/
noncomputable def downBranchLaw {I : Type*} [Fintype I] [DecidableEq I] {n q : ℕ}
    (H : PrunedHost n) (S : ScoreSystem H q) (P : ConnectedPiece I)
    (origin : I) (flip sideA : Bool) (hr_le : ∀ z : I, P.r z ≤ q) (z : I)
    (v : Fin n) (o : DownObs P origin z n) : ℝ :=
  let Dz := P.downSubtree origin z
  let L := mainLabelScheme H S P flip sideA hr_le
  mainB_restKernel H S (P.r z) v o.1 *
    ∑ xD : ↥(Dz.erase z) → Fin n,
      let extX : I → Fin n := fun w =>
        if w = z then v
        else if h2 : w ∈ Dz.erase z then xD ⟨w, h2⟩ else v
      (∏ w ∈ Dz.erase z, H.transP (extX (P.parent origin w)) (extX w)) *
      (∏ w : ↥(Dz.erase z), L.K w.1 (xD w) (o.2 w))

lemma downBranchLaw_nonneg {I : Type*} [Fintype I] [DecidableEq I] {n q : ℕ}
    (H : PrunedHost n) (S : ScoreSystem H q) (P : ConnectedPiece I)
    (origin : I) (flip sideA : Bool) (hr_le : ∀ z : I, P.r z ≤ q) (z : I)
    (v : Fin n) (o : DownObs P origin z n) :
    0 ≤ downBranchLaw H S P origin flip sideA hr_le z v o := by
  unfold downBranchLaw
  exact mul_nonneg (mainB_restKernel_nonneg H S (hr_le z) v o.1)
    (Finset.sum_nonneg fun xD _ => mul_nonneg
      (Finset.prod_nonneg fun _ _ => H.transP_nonneg _ _)
      (Finset.prod_nonneg fun w _ => (mainLabelScheme H S P flip sideA hr_le).K_nonneg w.1 _ _))

/-- Helper: parent of any `w ∈ (downSubtree origin z).erase z` lies in `downSubtree origin z`. -/
private lemma parent_mem_downSubtree_of_mem_erase {I : Type*} [Fintype I] [DecidableEq I]
    (P : ConnectedPiece I) {origin z w : I} (hw : w ∈ (P.downSubtree origin z).erase z) :
    w ≠ origin ∧ P.parent origin w ∈ P.downSubtree origin z := by
  rcases Finset.mem_erase.mp hw with ⟨hwz, hwD⟩
  have hwo : w ≠ origin := by
    intro h
    have hdesc := (P.mem_downSubtree_iff origin z w).mp hwD
    rw [h] at hdesc
    unfold ConnectedPiece.IsDescendant at hdesc
    rw [SimpleGraph.dist_self] at hdesc
    have hzw0 : P.tree.dist z origin = 0 := by omega
    exact hwz (h.trans ((P.dist_eq_zero_iff z origin).mp hzw0).symm)
  refine ⟨hwo, ?_⟩
  by_contra hpnot
  exact hwz (eq_root_of_adj_mem_downSubtree_notMem P origin z w (P.parent origin w) hwD hpnot
    (P.tree.symm.symm _ _ (P.parent_adj origin hwo)))

/-- Helper: summing `∏_{w ∈ Dz.erase z} H.transP (extX (parent origin w)) (extX w)` over
`xD : ↥(Dz.erase z) → Fin n` equals `1` whenever `0 < H.degH v`. -/
private lemma sum_downSubtree_steps_eq_one {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (H : PrunedHost n) (P : ConnectedPiece I) (origin z : I) {v : Fin n} (hv : 0 < H.degH v) :
    let Dz := P.downSubtree origin z
    ∑ xD : ↥(Dz.erase z) → Fin n,
      (∏ w ∈ Dz.erase z, H.transP
        (if P.parent origin w = z then v
         else if h2 : P.parent origin w ∈ Dz.erase z then xD ⟨P.parent origin w, h2⟩ else v)
        (if w = z then v else if h2 : w ∈ Dz.erase z then xD ⟨w, h2⟩ else v)) = 1 := by
  classical
  let Dz := P.downSubtree origin z
  suffices h : ∀ k : ℕ, ∀ T : Finset I, z ∈ T → T ⊆ Dz →
      (∀ w ∈ T, w ≠ z → P.parent origin w ∈ T) → (T.erase z).card = k →
      ∑ xT : ↥(T.erase z) → Fin n,
        (∏ w ∈ T.erase z, H.transP
          (if P.parent origin w = z then v
           else if h2 : P.parent origin w ∈ T.erase z then xT ⟨P.parent origin w, h2⟩ else v)
          (if w = z then v else if h2 : w ∈ T.erase z then xT ⟨w, h2⟩ else v)) = 1 by
    exact h (Dz.erase z).card Dz (P.self_mem_downSubtree origin z) Subset.rfl
      (fun w hw hwz => (parent_mem_downSubtree_of_mem_erase P (Finset.mem_erase.mpr ⟨hwz, hw⟩)).2) rfl
  intro k
  induction k with
  | zero =>
    intro T _ _ _ hcard
    have hemp : T.erase z = ∅ := Finset.card_eq_zero.mp hcard
    have huniq : Unique (↥(T.erase z) → Fin n) := {
      default := fun w => False.elim (by rw [hemp] at w; exact Finset.notMem_empty w.1 w.2)
      uniq := fun f => funext fun w => False.elim (by rw [hemp] at w; exact Finset.notMem_empty w.1 w.2)
    }
    rw [Fintype.sum_unique]
    exact Finset.prod_eq_one fun w hw => False.elim (by rw [hemp] at hw; exact Finset.notMem_empty w hw)
  | succ k ih =>
    intro T hzT hTD hcl hcard
    have hne : (T.erase z).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨w, hw_er, hw_max⟩ := Finset.exists_max_image (T.erase z) (P.depth origin) hne
    have hwz : w ≠ z := (Finset.mem_erase.mp hw_er).1
    have hwT : w ∈ T := (Finset.mem_erase.mp hw_er).2
    let T' := T.erase w
    have hzT' : z ∈ T' := Finset.mem_erase.mpr ⟨hwz.symm, hzT⟩
    have hT'D : T' ⊆ Dz := Subset.trans (Finset.erase_subset w T) hTD
    have hwnot_par : ∀ u ∈ T.erase z, P.parent origin u ≠ w := by
      intro u hu hpu
      have huo : u ≠ origin := (parent_mem_downSubtree_of_mem_erase P
        (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu).1, hTD (Finset.mem_erase.mp hu).2⟩)).1
      have hle := hw_max u hu
      have hd := P.dist_parent_add_one origin huo
      unfold ConnectedPiece.depth at hle
      rw [hpu] at hd
      omega
    have hcl' : ∀ u ∈ T', u ≠ z → P.parent origin u ∈ T' := by
      intro u hu huz
      have huT : u ∈ T := (Finset.mem_erase.mp hu).2
      exact Finset.mem_erase.mpr ⟨hwnot_par u (Finset.mem_erase.mpr ⟨huz, huT⟩), hcl u huT huz⟩
    have her_eq : (T.erase z).erase w = T'.erase z := by
      ext u; simp [T', and_left_comm]
    have hcard' : (T'.erase z).card = k := by
      rw [← her_eq, Finset.card_erase_of_mem hw_er, hcard]; omega
    let eT : (↥(T.erase z) → Fin n) ≃ (↥(T'.erase z) → Fin n) × Fin n := {
      toFun := fun xT =>
        (fun u => xT ⟨u.1, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp u.2).1,
          (Finset.mem_erase.mp (Finset.mem_erase.mp u.2).2).2⟩⟩,
         xT ⟨w, hw_er⟩)
      invFun := fun p u =>
        if h : u.1 = w then p.2
        else p.1 ⟨u.1, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp u.2).1,
          Finset.mem_erase.mpr ⟨h, (Finset.mem_erase.mp u.2).2⟩⟩⟩
      left_inv := fun xT => by
        funext ⟨u, hu⟩
        by_cases h : u = w
        · subst h; simp
        · simp [h]
      right_inv := fun ⟨xT', y⟩ => by
        refine Prod.ext ?_ (by simp)
        funext ⟨u, hu⟩
        have huw : u ≠ w := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
        simp [huw]
    }
    rw [Fintype.sum_equiv eT _
      (fun p => ∏ u ∈ T.erase z, H.transP
        (if P.parent origin u = z then v
         else if h2 : P.parent origin u ∈ T.erase z then eT.symm p ⟨P.parent origin u, h2⟩ else v)
        (if u = z then v else if h2 : u ∈ T.erase z then eT.symm p ⟨u, h2⟩ else v))
      (fun xT => by rw [eT.symm_apply_apply xT]), Fintype.sum_prod_type]
    have hrow : ∀ xT' : ↥(T'.erase z) → Fin n,
        (∑ y : Fin n, ∏ u ∈ T.erase z, H.transP
          (if P.parent origin u = z then v
           else if h2 : P.parent origin u ∈ T.erase z then eT.symm (xT', y) ⟨P.parent origin u, h2⟩ else v)
          (if u = z then v else if h2 : u ∈ T.erase z then eT.symm (xT', y) ⟨u, h2⟩ else v)) =
        ∏ u ∈ T'.erase z, H.transP
          (if P.parent origin u = z then v
           else if h2 : P.parent origin u ∈ T'.erase z then xT' ⟨P.parent origin u, h2⟩ else v)
          (if u = z then v else if h2 : u ∈ T'.erase z then xT' ⟨u, h2⟩ else v) := by
      intro xT'
      let parVal : Fin n :=
        if P.parent origin w = z then v
        else if h2 : P.parent origin w ∈ T'.erase z then xT' ⟨P.parent origin w, h2⟩ else v
      let restProd : ℝ :=
        ∏ u ∈ T'.erase z, H.transP
          (if P.parent origin u = z then v
           else if h2 : P.parent origin u ∈ T'.erase z then xT' ⟨P.parent origin u, h2⟩ else v)
          (if u = z then v else if h2 : u ∈ T'.erase z then xT' ⟨u, h2⟩ else v)
      have hfactor : ∀ y : Fin n,
          (∏ u ∈ T.erase z, H.transP
            (if P.parent origin u = z then v
             else if h2 : P.parent origin u ∈ T.erase z then eT.symm (xT', y) ⟨P.parent origin u, h2⟩ else v)
            (if u = z then v else if h2 : u ∈ T.erase z then eT.symm (xT', y) ⟨u, h2⟩ else v)) =
          restProd * H.transP parVal y := by
        intro y
        rw [← Finset.mul_prod_erase (T.erase z) _ hw_er, mul_comm]
        congr 1
        · refine Finset.prod_congr her_eq fun u hu => ?_
          have huz : u ≠ z := (Finset.mem_erase.mp hu).1
          have huw : u ≠ w := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
          have huT : u ∈ T.erase z := Finset.mem_erase.mpr ⟨huz, (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).2⟩
          have hpu_w : P.parent origin u ≠ w := hwnot_par u huT
          have harg2 : (if u = z then v else if h2 : u ∈ T.erase z then eT.symm (xT', y) ⟨u, h2⟩ else v) =
              (if u = z then v else if h2 : u ∈ T'.erase z then xT' ⟨u, h2⟩ else v) := by
            rw [ite_eq_right huz, dite_eq_left huT, ite_eq_right huz, dite_eq_left hu]
            simp [eT, huw]
          have harg1 : (if P.parent origin u = z then v
                else if h2 : P.parent origin u ∈ T.erase z then eT.symm (xT', y) ⟨P.parent origin u, h2⟩ else v) =
              (if P.parent origin u = z then v
                else if h2 : P.parent origin u ∈ T'.erase z then xT' ⟨P.parent origin u, h2⟩ else v) := by
            by_cases hpz : P.parent origin u = z
            · rw [ite_eq_left hpz, ite_eq_left hpz]
            · have hpT' : P.parent origin u ∈ T'.erase z :=
                Finset.mem_erase.mpr ⟨hpz, hcl' u (Finset.mem_erase.mp hu).2 huz⟩
              have hpT : P.parent origin u ∈ T.erase z :=
                Finset.mem_erase.mpr ⟨hpz, hcl u (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).2 huz⟩
              rw [ite_eq_right hpz, dite_eq_left hpT, ite_eq_right hpz, dite_eq_left hpT']
              simp [eT, hpu_w]
          rw [harg1, harg2]
        · have harg2 : (if w = z then v else if h2 : w ∈ T.erase z then eT.symm (xT', y) ⟨w, h2⟩ else v) = y := by
            rw [ite_eq_right hwz, dite_eq_left hw_er]; simp [eT]
          have harg1 : (if P.parent origin w = z then v
              else if h2 : P.parent origin w ∈ T.erase z then eT.symm (xT', y) ⟨P.parent origin w, h2⟩ else v) = parVal := by
            dsimp only [parVal]
            by_cases hpz : P.parent origin w = z
            · rw [ite_eq_left hpz, ite_eq_left hpz]
            · have hpw_ne : P.parent origin w ≠ w := hwnot_par w hw_er
              have hpT : P.parent origin w ∈ T.erase z := Finset.mem_erase.mpr ⟨hpz, hcl w hwT hwz⟩
              have hpT' : P.parent origin w ∈ T'.erase z :=
                Finset.mem_erase.mpr ⟨hpz, Finset.mem_erase.mpr ⟨hpw_ne, hcl w hwT hwz⟩⟩
              rw [ite_eq_right hpz, dite_eq_left hpT, ite_eq_right hpz, dite_eq_left hpT']
              simp [eT, hpw_ne]
          rw [harg1, harg2]
      simp_rw [hfactor, ← Finset.mul_sum]
      rcases lt_or_eq_of_le (Finset.prod_nonneg fun _ _ => H.transP_nonneg _ _ : 0 ≤ restProd) with hpos | h0
      · have hdeg_par : 0 < H.degH parVal := by
          by_cases hpz : P.parent origin w = z
          · dsimp only [parVal]; rw [ite_eq_left hpz]; exact hv
          · have hpw_ne : P.parent origin w ≠ w := hwnot_par w hw_er
            have hpT' : P.parent origin w ∈ T'.erase z :=
              Finset.mem_erase.mpr ⟨hpz, Finset.mem_erase.mpr ⟨hpw_ne, hcl w hwT hwz⟩⟩
            have hstep_pos : 0 < H.transP
                (if P.parent origin (P.parent origin w) = z then v
                 else if h2 : P.parent origin (P.parent origin w) ∈ T'.erase z then xT' ⟨P.parent origin (P.parent origin w), h2⟩ else v)
                (if P.parent origin w = z then v else if h2 : P.parent origin w ∈ T'.erase z then xT' ⟨P.parent origin w, h2⟩ else v) := by
              by_contra hnot
              have h0' := le_antisymm (not_lt.mp hnot) (H.transP_nonneg _ _)
              have hp0 : restProd = 0 := Finset.prod_eq_zero hpT' h0'
              linarith
            have hadj := H.adj_of_transP_pos hstep_pos
            have hpar_eq : parVal =
                (if P.parent origin w = z then v else if h2 : P.parent origin w ∈ T'.erase z then xT' ⟨P.parent origin w, h2⟩ else v) := rfl
            rw [hpar_eq]
            exact H.degH_pos_of_adj (H.subH.symm.symm _ _ hadj)
        rw [(H.transP_isProb_of_degH_pos hdeg_par).2, mul_one]
      · have h0' : restProd = 0 := h0.symm
        change restProd * _ = restProd
        rw [h0', zero_mul]
    simp_rw [hrow]
    exact ih T' hzT' hT'D hcl' hcard'

/-- `downBranchLaw` is a probability distribution on `DownObs` whenever `0 < H.degH v` and
`v` lies on the host side of `z`. -/
theorem downBranchLaw_isProb {I : Type*} [Fintype I] [DecidableEq I] {n q : ℕ}
    (H : PrunedHost n) (S : ScoreSystem H q) (P : ConnectedPiece I)
    (origin : I) (flip sideA : Bool) (hr_le : ∀ z : I, P.r z ≤ q) (z : I)
    {v : Fin n} (hv_deg : 0 < H.degH v) (hv_side : H.hostG.side v = xor (P.isA z) flip) :
    IsProb (downBranchLaw H S P origin flip sideA hr_le z v) := by
  classical
  let Dz := P.downSubtree origin z
  let L := mainLabelScheme H S P flip sideA hr_le
  refine ⟨downBranchLaw_nonneg H S P origin flip sideA hr_le z v, ?_⟩
  unfold downBranchLaw
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [(mainB_restKernel_isProb H S (hr_le z) hv_deg).2, one_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ xD : ↥(Dz.erase z) → Fin n,
      (∑ o2 : (∀ w : ↥(Dz.erase z), Fin (P.r w.1) → Fin n),
        (∏ w ∈ Dz.erase z, H.transP
          (if P.parent origin w = z then v
           else if h2 : P.parent origin w ∈ Dz.erase z then xD ⟨P.parent origin w, h2⟩ else v)
          (if w = z then v else if h2 : w ∈ Dz.erase z then xD ⟨w, h2⟩ else v)) *
        ∏ w : ↥(Dz.erase z), L.K w.1 (xD w) (o2 w)) =
      ∏ w ∈ Dz.erase z, H.transP
        (if P.parent origin w = z then v
         else if h2 : P.parent origin w ∈ Dz.erase z then xD ⟨P.parent origin w, h2⟩ else v)
        (if w = z then v else if h2 : w ∈ Dz.erase z then xD ⟨w, h2⟩ else v) := by
    intro xD
    let extX : I → Fin n := fun w =>
      if w = z then v else if h2 : w ∈ Dz.erase z then xD ⟨w, h2⟩ else v
    let stepProd : ℝ := ∏ w ∈ Dz.erase z, H.transP (extX (P.parent origin w)) (extX w)
    rw [← Finset.mul_sum]
    rcases lt_or_eq_of_le (Finset.prod_nonneg fun _ _ => H.transP_nonneg _ _ : 0 ≤ stepProd) with hpos | h0
    · have hprop : ∀ w ∈ Dz, 0 < H.degH (extX w) ∧ H.hostG.side (extX w) = xor (P.isA w) flip := by
        suffices h : ∀ d : ℕ, ∀ w ∈ Dz, P.tree.dist z w = d →
            0 < H.degH (extX w) ∧ H.hostG.side (extX w) = xor (P.isA w) flip by
          intro w hw; exact h (P.tree.dist z w) w hw rfl
        intro d
        induction d with
        | zero =>
          intro w _ hd
          have hwz : w = z := ((P.dist_eq_zero_iff z w).mp hd).symm
          subst hwz
          have he : extX w = v := by simp [extX]
          rw [he]; exact ⟨hv_deg, hv_side⟩
        | succ d ih =>
          intro w hwD hd
          have hwz : w ≠ z := by intro h; rw [h, SimpleGraph.dist_self] at hd; omega
          have hw_er : w ∈ Dz.erase z := Finset.mem_erase.mpr ⟨hwz, hwD⟩
          have ⟨hwo, hpD⟩ := parent_mem_downSubtree_of_mem_erase P hw_er
          have hpar := P.isParent_parent origin hwo
          have hdp : P.tree.dist z (P.parent origin w) = d := by
            have h1 := (P.mem_downSubtree_iff origin z w).mp hwD
            have h2 := (P.mem_downSubtree_iff origin z (P.parent origin w)).mp hpD
            unfold ConnectedPiece.IsDescendant at h1 h2
            have h3 := hpar.2
            omega
          have hp_prop := ih (P.parent origin w) hpD hdp
          have hstep : 0 < H.transP (extX (P.parent origin w)) (extX w) := by
            by_contra hnot
            have hz0 := le_antisymm (not_lt.mp hnot) (H.transP_nonneg _ _)
            have hp0 : stepProd = 0 := Finset.prod_eq_zero hw_er hz0
            linarith
          have hadj := H.adj_of_transP_pos hstep
          refine ⟨H.degH_pos_of_adj (H.subH.symm.symm _ _ hadj), ?_⟩
          have hne_host := H.hostG.proper (H.subH_le hadj)
          have hne_tree := P.proper hpar.1
          rw [hp_prop.2] at hne_host
          generalize H.hostG.side (extX w) = b1 at hne_host ⊢
          generalize P.isA (P.parent origin w) = b2 at hne_host hne_tree
          generalize P.isA w = b3 at hne_tree ⊢
          revert hne_host hne_tree; cases b1 <;> cases b2 <;> cases b3 <;> cases flip <;> decide
      rw [← Fintype.prod_sum (fun (w : ↥(Dz.erase z)) (g : Fin (P.r w.1) → Fin n) => L.K w.1 (xD w) g)]
      have h1 : ∏ w : ↥(Dz.erase z), ∑ g : Fin (P.r w.1) → Fin n, L.K w.1 (xD w) g = 1 := by
        refine Finset.prod_eq_one fun w _ => ?_
        have hw_er := w.2
        have hwz : w.1 ≠ z := (Finset.mem_erase.mp hw_er).1
        have hwD : w.1 ∈ Dz := (Finset.mem_erase.mp hw_er).2
        have hx_eq : extX w.1 = xD w := by dsimp only [extX]; rw [ite_eq_right hwz, dite_eq_left hw_er]
        have hp := hprop w.1 hwD
        rw [hx_eq] at hp
        exact (L.K_isProb w.1 (xD w) hp.1 hp.2).2
      rw [h1, mul_one]
    · have h0' : stepProd = 0 := h0.symm
      change stepProd * _ = stepProd
      rw [h0', zero_mul]
  rw [Finset.sum_congr rfl fun xD _ => hinner xD]
  exact sum_downSubtree_steps_eq_one H P origin z hv_deg

/-- Exact joint marginal of `(X_z, o_z, X_{parent z})` under `walkLabelLaw` with `mainLabelScheme`
(`powers.tex`, Section 4.1): given `(X_z = v, o_z = o)` in the unrestricted law, `X_{parent z}`
is an independent ordinary step `H.transP v a`! -/
theorem mainWalkLabelLaw_branch_marginal {I : Type*} [Fintype I] [DecidableEq I] {n q : ℕ}
    (H : PrunedHost n) (S : ScoreSystem H q) (P : ConnectedPiece I)
    (origin z : I) (flip sideA : Bool) (hr_le : ∀ w : I, P.r w ≤ q)
    (hzo : z ≠ origin) (hzB : xor (P.isA z) flip ≠ sideA)
    (v : Fin n) (o : DownObs P origin z n) (a : Fin n) :
    marginal (walkLabelLaw H P origin flip (mainLabelScheme H S P flip sideA hr_le))
      (fun ω => (ω.1 z, downObsOf P origin z ω.2, ω.1 (P.parent origin z))) (v, o, a) =
      H.nuClass (!sideA) v * downBranchLaw H S P origin flip sideA hr_le z v o * H.transP v a := by
  classical
  let L := mainLabelScheme H S P flip sideA hr_le
  let u := P.parent origin z
  let Dz := P.downSubtree origin z
  let Out := P.downSubtree z u
  have hpar_z := P.isParent_parent origin hzo
  have hu_ch : u ∈ P.children z z := (P.mem_children_iff z z u).mpr
    ⟨P.tree.symm.symm _ _ hpar_z.1, by rw [P.dist_adj (P.tree.symm.symm _ _ hpar_z.1), SimpleGraph.dist_self]⟩
  have hOut_eq : Finset.univ \ Dz = Out := compl_downSubtree_eq_downSubtree_parent P hzo
  have hDz_eq : Finset.univ \ Out = Dz := by
    rw [← hOut_eq, Finset.sdiff_sdiff_eq_self (Finset.subset_univ Dz)]
  have hz_Dz : z ∈ Dz := P.self_mem_downSubtree origin z
  have hu_Out : u ∈ Out := P.self_mem_downSubtree z u
  have hzu : z ≠ u := (P.tree.ne_of_adj hpar_z.1).symm
  have hz_notOut : z ∉ Out := by rw [← hOut_eq]; simp [hz_Dz]
  have hu_notDz : u ∉ Dz := by
    intro h; have h1 : u ∉ Finset.univ \ Dz := by simp [h]
    rw [hOut_eq] at h1; exact h1 hu_Out
  have hside_z : xor (P.isA z) flip = !sideA := by
    generalize xor (P.isA z) flip = b at hzB ⊢
    revert hzB; cases b <;> cases sideA <;> decide
  have hside_u : xor (P.isA u) flip = sideA := by
    have hdiff := P.proper hpar_z.1
    generalize P.isA u = b1 at hdiff ⊢
    generalize P.isA z = b2 at hdiff hzB
    revert hdiff hzB; cases b1 <;> cases b2 <;> cases flip <;> cases sideA <;> decide
  have hpar_Dz_eq : ∀ w ∈ Dz.erase z, P.parent z w = P.parent origin w := by
    intro w hw
    have h1 := (parent_reroot_in_downSubtree P ((P.mem_children_iff origin u z).mpr hpar_z) hw).1
    have hwz : w ≠ z := (Finset.mem_erase.mp hw).1
    have hwu : w ≠ u := fun h => hu_notDz (h ▸ (Finset.mem_erase.mp hw).2)
    rw [P.parent_eq_of_adj_origin (P.tree.symm.symm _ _ hpar_z.1) hwz hwu, h1]
  -- Reroot `walkLabelLaw` at `z`.
  have hreroot : walkLabelLaw H P origin flip L = walkLabelLaw H P z flip L :=
    funext fun ω => walkLabelLaw_reroot H P origin z flip L ω
  rw [hreroot]
  -- Equivalence splitting `((I → Fin n) × LabelTuple P n)` into
  -- `(x z, downObsOf z f, x u)` and `(g_z, xD, (xOut, fOut))`.
  let eHT := finHeadTailEquiv (P.r_pos z) (Fin n)
  let ObsType := Fin n × DownObs P origin z n × Fin n
  let OutInType := (↥(Out.erase u) → Fin n) × (∀ w : Out, Fin (P.r w.1) → Fin n)
  let HidType := Fin n × (↥(Dz.erase z) → Fin n) × OutInType
  let eB : ((I → Fin n) × LabelTuple P n) ≃ ObsType × HidType := {
    toFun := fun ω =>
      ((ω.1 z, downObsOf P origin z ω.2, ω.1 u),
       (ω.2 z ⟨0, P.r_pos z⟩, fun w => ω.1 w.1, (fun w => ω.1 w.1, fun w => ω.2 w.1)))
    invFun := fun p =>
      (fun w =>
        if h1 : w = z then p.1.1
        else if h2 : w ∈ Dz.erase z then p.2.2.1 ⟨w, h2⟩
        else if h3 : w = u then p.1.2.2
        else p.2.2.2.1 ⟨w, Finset.mem_erase.mpr ⟨h3, by
          rw [← hOut_eq]; refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, ?_⟩
          intro hwD; exact h2 (Finset.mem_erase.mpr ⟨h1, hwD⟩)⟩⟩,
       fun w =>
        if h1 : w = z then h1 ▸ eHT.symm (p.2.1, p.1.2.1.1)
        else if h2 : w ∈ Dz.erase z then p.1.2.1.2 ⟨w, h2⟩
        else p.2.2.2.2 ⟨w, by
          rw [← hOut_eq]; refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, ?_⟩
          intro hwD; exact h2 (Finset.mem_erase.mpr ⟨h1, hwD⟩)⟩)
    left_inv := fun ⟨x, f⟩ => by
      refine Prod.ext ?_ ?_
      · funext w
        by_cases h1 : w = z
        · subst h1; simp
        · by_cases h2 : w ∈ Dz.erase z
          · simp [h1, h2]
          · by_cases h3 : w = u
            · subst h3; simp [h1, h2]
            · simp [h1, h2, h3]
      · funext w
        by_cases h1 : w = z
        · subst h1
          simp only [↓reduceDIte]
          exact eHT.left_inv (f w)
        · by_cases h2 : w ∈ Dz.erase z
          · simp only [h1, h2, ↓reduceDIte]; rfl
          · simp [h1, h2]
    right_inv := fun ⟨⟨v', ⟨o1, o2⟩, a'⟩, ⟨gz, xD, ⟨xO, fO⟩⟩⟩ => by
      refine Prod.ext (Prod.ext (by simp) (Prod.ext (Prod.ext ?_ ?_) ?_))
        (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
      · funext i
        dsimp only [downObsOf]
        simp only [↓reduceDIte]
        exact congrFun (congrArg Prod.snd (eHT.right_inv (gz, o1))) i
      · funext ⟨w, hw⟩
        have hwz : w ≠ z := (Finset.mem_erase.mp hw).1
        dsimp only [downObsOf]
        rw [dite_eq_right hwz, dite_eq_left hw]
      · have hunotDz : u ∉ Dz.erase z := fun h => hu_notDz (Finset.mem_erase.mp h).2
        dsimp only
        rw [dite_eq_right hzu.symm, dite_eq_right hunotDz, dite_eq_left rfl]
      · simp only [↓reduceDIte]
        exact congrArg Prod.fst (eHT.right_inv (gz, o1))
      · funext ⟨w, hw⟩
        have hwz : w ≠ z := (Finset.mem_erase.mp hw).1
        dsimp only
        rw [dite_eq_right hwz, dite_eq_left hw]
      · funext ⟨w, hw⟩
        have hwu : w ≠ u := (Finset.mem_erase.mp hw).1
        have hwO : w ∈ Out := (Finset.mem_erase.mp hw).2
        have hwnotD : w ∉ Dz := by
          rw [← hOut_eq] at hwO; exact (Finset.mem_sdiff.mp hwO).2
        have hwz : w ≠ z := fun h => hwnotD (h ▸ hz_Dz)
        have hwnotDer : w ∉ Dz.erase z := fun h => hwnotD (Finset.mem_erase.mp h).2
        dsimp only
        rw [dite_eq_right hwz, dite_eq_right hwnotDer, dite_eq_right hwu]
      · funext ⟨w, hw⟩
        have hwnotD : w ∉ Dz := by
          rw [← hOut_eq] at hw; exact (Finset.mem_sdiff.mp hw).2
        have hwz : w ≠ z := fun h => hwnotD (h ▸ hz_Dz)
        have hwnotDer : w ∉ Dz.erase z := fun h => hwnotD (Finset.mem_erase.mp h).2
        dsimp only
        rw [dite_eq_right hwz, dite_eq_right hwnotDer]
  }
  unfold marginal
  rw [Fintype.sum_equiv eB _
    (fun p => if p.1 = (v, o, a) then walkLabelLaw H P z flip L (eB.symm p) else 0)
    (fun ω => by
      rw [eB.symm_apply_apply ω]
      by_cases h : (ω.1 z, downObsOf P origin z ω.2, ω.1 (P.parent origin z)) = (v, o, a) <;>
        simp [eB, u, h])]
  rw [Fintype.sum_prod_type]
  have hobs : ∀ obs : ObsType,
      (∑ hid : HidType, if obs = (v, o, a) then walkLabelLaw H P z flip L (eB.symm (obs, hid)) else 0) =
      if obs = (v, o, a) then
        ∑ hid : HidType, walkLabelLaw H P z flip L (eB.symm ((v, o, a), hid))
      else 0 := by
    intro obs
    by_cases h : obs = (v, o, a)
    · subst h; simp
    · simp [h]
  simp_rw [hobs]
  have hsingle : (∑ x : ObsType, if x = (v, o, a) then
        ∑ hid : HidType, walkLabelLaw H P z flip L (eB.symm ((v, o, a), hid)) else 0) =
      ∑ hid : HidType, walkLabelLaw H P z flip L (eB.symm ((v, o, a), hid)) := by
    rw [Finset.sum_eq_single (v, o, a)]
    · exact ite_eq_left rfl
    · intro obs _ hne; exact ite_eq_right hne
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [hsingle]
  rw [Fintype.sum_prod_type]
  have hsplit2 : ∀ f : Fin n → (↥(Dz.erase z) → Fin n) × OutInType → ℝ,
      (∑ gz : Fin n, ∑ p : (↥(Dz.erase z) → Fin n) × OutInType, f gz p) =
      ∑ gz : Fin n, ∑ xD : ↥(Dz.erase z) → Fin n, ∑ inO : OutInType, f gz (xD, inO) :=
    fun f => Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _
  rw [hsplit2]
  -- Factor `walkLabelLaw H P z flip L (eB.symm ((v, o, a), (gz, xD, (xO, fO))))`!
  let extX : (↥(Dz.erase z) → Fin n) → I → Fin n := fun xD w =>
    if w = z then v else if h2 : w ∈ Dz.erase z then xD ⟨w, h2⟩ else v
  let stepD : (↥(Dz.erase z) → Fin n) → ℝ := fun xD =>
    (∏ w ∈ Dz.erase z, H.transP (extX xD (P.parent origin w)) (extX xD w)) *
      (∏ w : ↥(Dz.erase z), L.K w.1 (xD w) (o.2 w))
  let outW : OutInType → ℝ := fun p =>
    (∏ w ∈ Out.erase u,
      H.transP (if P.parent z w = u then a
        else if h2 : P.parent z w ∈ Out.erase u then p.1 ⟨P.parent z w, h2⟩ else a)
        (if hw : w ∈ Out.erase u then p.1 ⟨w, hw⟩ else a)) *
    (∏ w : Out, L.K w.1 (if w.1 = u then a
        else if h2 : w.1 ∈ Out.erase u then p.1 ⟨w.1, h2⟩ else a) (p.2 w))
  have hfact : ∀ (gz : Fin n) (xD : ↥(Dz.erase z) → Fin n) (inO : OutInType),
      walkLabelLaw H P z flip L (eB.symm ((v, o, a), (gz, xD, inO))) =
        (H.nuClass (!sideA) v * H.transP v a) * H.transP v gz *
          (mainB_restKernel H S (P.r z) v o.1 * stepD xD) * outW inO := by
    intro gz xD inO
    rw [walkLabelLaw_factor_downSubtree H P flip L hu_ch]
    let ω := eB.symm ((v, o, a), (gz, xD, inO))
    have hωz : ω.1 z = v := by simp [ω, eB]
    have hωu : ω.1 u = a := by
      have hunotDer : u ∉ Dz.erase z := fun h => hu_notDz (Finset.mem_erase.mp h).2
      dsimp only [ω, eB, Equiv.coe_fn_symm_mk]
      rw [dite_eq_right hzu.symm, dite_eq_right hunotDer, dite_eq_left rfl]
    have hωD : ∀ w ∈ Dz, ω.1 w = extX xD w := by
      intro w hwD
      dsimp only [ω, eB, Equiv.coe_fn_symm_mk, extX]
      by_cases hwz : w = z
      · rw [dite_eq_left hwz, ite_eq_left hwz]
      · have hwer : w ∈ Dz.erase z := Finset.mem_erase.mpr ⟨hwz, hwD⟩
        rw [dite_eq_right hwz, dite_eq_left hwer, ite_eq_right hwz, dite_eq_left hwer]
    have hout_eq : outSideWeight H P z z u flip L ω.1 ω.2 =
        H.nuClass (!sideA) v * (H.transP v gz * mainB_restKernel H S (P.r z) v o.1) * stepD xD := by
      unfold outSideWeight
      rw [hside_z, hωz, hDz_eq]
      have hsteps : ∏ w ∈ Dz.erase z, H.transP (ω.1 (P.parent z w)) (ω.1 w) =
          ∏ w ∈ Dz.erase z, H.transP (extX xD (P.parent origin w)) (extX xD w) := by
        refine Finset.prod_congr rfl fun w hw => ?_
        rw [hpar_Dz_eq w hw, hωD _ (parent_mem_downSubtree_of_mem_erase P hw).2,
          hωD w (Finset.mem_erase.mp hw).2]
      have hlbls : ∏ w ∈ Dz, L.K w (ω.1 w) (ω.2 w) =
          (H.transP v gz * mainB_restKernel H S (P.r z) v o.1) *
            ∏ w : ↥(Dz.erase z), L.K w.1 (xD w) (o.2 w) := by
        rw [← Finset.mul_prod_erase Dz _ hz_Dz, Finset.prod_subtype (Dz.erase z) (fun _ => Iff.rfl)]
        congr 1
        · rw [hωz, mainLabelScheme_K_B_factor H S P flip sideA hr_le hzB v (ω.2 z)]
          have hfz : ω.2 z = eHT.symm (gz, o.1) := by simp [ω, eB]
          rw [hfz]
          have h0 : eHT.symm (gz, o.1) ⟨0, P.r_pos z⟩ = gz := congrArg Prod.fst (eHT.right_inv (gz, o.1))
          have h1 : (fun i : Fin (P.r z - 1) => eHT.symm (gz, o.1) ⟨i.1 + 1, by omega⟩) = o.1 :=
            congrArg Prod.snd (eHT.right_inv (gz, o.1))
          rw [h0, h1]
        · refine Finset.prod_congr rfl fun w _ => ?_
          have hwz : w.1 ≠ z := (Finset.mem_erase.mp w.2).1
          have hxw : ω.1 w.1 = xD w := by
            dsimp only [ω, eB, Equiv.coe_fn_symm_mk]
            rw [dite_eq_right hwz, dite_eq_left w.2]
          have hfw : ω.2 w.1 = o.2 w := by
            dsimp only [ω, eB, Equiv.coe_fn_symm_mk]
            rw [dite_eq_right hwz, dite_eq_left w.2]
          rw [hxw, hfw]
      rw [hsteps, hlbls]
      dsimp only [stepD]
      ring
    have hdown_eq : downSideWeight H P z u flip L ω.1 ω.2 = outW inO := by
      unfold downSideWeight outW
      congr 1
      · refine Finset.prod_congr rfl fun w hw => ?_
        have hwu : w ≠ u := (Finset.mem_erase.mp hw).1
        have hwO : w ∈ Out := (Finset.mem_erase.mp hw).2
        have hpO : P.parent z w ∈ Out := (parent_mem_downSubtree_of_mem_erase P hw).2
        have hval : ∀ t ∈ Out, ω.1 t =
            (if t = u then a else if h2 : t ∈ Out.erase u then inO.1 ⟨t, h2⟩ else a) := by
          intro t htO
          have htnotD : t ∉ Dz := by rw [← hOut_eq] at htO; exact (Finset.mem_sdiff.mp htO).2
          have htz : t ≠ z := fun h => htnotD (h ▸ hz_Dz)
          have htnotDer : t ∉ Dz.erase z := fun h => htnotD (Finset.mem_erase.mp h).2
          dsimp only [ω, eB, Equiv.coe_fn_symm_mk]
          by_cases htu : t = u
          · rw [dite_eq_right htz, dite_eq_right htnotDer, dite_eq_left htu, ite_eq_left htu]
          · have hter : t ∈ Out.erase u := Finset.mem_erase.mpr ⟨htu, htO⟩
            rw [dite_eq_right htz, dite_eq_right htnotDer, dite_eq_right htu, ite_eq_right htu,
              dite_eq_left hter]
        have hval_w : ω.1 w = (if hw' : w ∈ Out.erase u then inO.1 ⟨w, hw'⟩ else a) := by
          rw [hval w hwO, ite_eq_right hwu]
        rw [hval _ hpO, hval_w]
      · rw [Finset.prod_subtype Out (p := fun w => w ∈ Out) (fun _ => Iff.rfl)]
        have hmem_notDz : ∀ x ∈ Out, x ∉ Dz := fun x hx =>
          (Finset.mem_sdiff.mp (hOut_eq.symm ▸ hx)).2
        refine Finset.prod_congr rfl fun w _ => ?_
        have hwO : w.1 ∈ Out := w.2
        have hwnotD : w.1 ∉ Dz := hmem_notDz w.1 hwO
        have hwz : w.1 ≠ z := fun h => hwnotD (h ▸ hz_Dz)
        have hwnotDer : w.1 ∉ Dz.erase z := fun h => hwnotD (Finset.mem_erase.mp h).2
        have hxw : ω.1 w.1 =
            (if w.1 = u then a else if h2 : w.1 ∈ Out.erase u then inO.1 ⟨w.1, h2⟩ else a) := by
          dsimp only [ω, eB, Equiv.coe_fn_symm_mk]
          by_cases hwu : w.1 = u
          · rw [dite_eq_right hwz, dite_eq_right hwnotDer, dite_eq_left hwu, ite_eq_left hwu]
          · have hwer : w.1 ∈ Out.erase u := Finset.mem_erase.mpr ⟨hwu, hwO⟩
            rw [dite_eq_right hwz, dite_eq_right hwnotDer, dite_eq_right hwu, ite_eq_right hwu,
              dite_eq_left hwer]
        have hfw : ω.2 w.1 = inO.2 w := by
          dsimp only [ω, eB, Equiv.coe_fn_symm_mk]
          rw [dite_eq_right hwz, dite_eq_right hwnotDer]
        rw [hxw, hfw]
    rw [hout_eq, hωz, hωu, hdown_eq]
    ring
  have hsum_eq :
      (∑ gz : Fin n, ∑ xD : ↥(Dz.erase z) → Fin n, ∑ inO : OutInType,
        walkLabelLaw H P z flip L (eB.symm ((v, o, a), (gz, (xD, inO))))) =
      H.nuClass (!sideA) v * H.transP v a *
        (∑ gz : Fin n, H.transP v gz) *
        (mainB_restKernel H S (P.r z) v o.1 * ∑ xD : ↥(Dz.erase z) → Fin n, stepD xD) *
        (∑ inO : OutInType, outW inO) := by
    simp_rw [hfact, ← Finset.mul_sum, ← Finset.sum_mul]
    have hinner : ∀ gz : Fin n,
        (∑ xD : ↥(Dz.erase z) → Fin n,
          H.nuClass (!sideA) v * H.transP v a * H.transP v gz *
            (mainB_restKernel H S (P.r z) v o.1 * stepD xD)) =
        (H.nuClass (!sideA) v * H.transP v a * H.transP v gz) *
          (mainB_restKernel H S (P.r z) v o.1 * ∑ xD : ↥(Dz.erase z) → Fin n, stepD xD) := by
      intro gz
      rw [← Finset.mul_sum, ← Finset.mul_sum]
    simp_rw [hinner, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [hsum_eq]
  rcases lt_or_eq_of_le (mul_nonneg (H.nuClass_nonneg (!sideA) v) (H.transP_nonneg v a)) with hpos | h0
  · have hnu_pos : 0 < H.nuClass (!sideA) v := by
      by_contra h; have h1 := le_antisymm (not_lt.mp h) (H.nuClass_nonneg (!sideA) v); rw [h1, zero_mul] at hpos; exact lt_irrefl 0 hpos
    have htp_pos : 0 < H.transP v a := by
      by_contra h; have h1 := le_antisymm (not_lt.mp h) (H.transP_nonneg v a); rw [h1, mul_zero] at hpos; exact lt_irrefl 0 hpos
    have hv_deg : 0 < H.degH v := (H.degH_pos_of_nuClass_pos hnu_pos).1
    have hadj_va := H.adj_of_transP_pos htp_pos
    have ha_deg : 0 < H.degH a := H.degH_pos_of_adj (H.subH.symm.symm _ _ hadj_va)
    have ha_side : H.hostG.side a = xor (P.isA u) flip := by
      rw [hside_u]
      have hne := H.hostG.proper (H.subH_le hadj_va)
      have hv_side : H.hostG.side v = !sideA := (H.degH_pos_of_nuClass_pos hnu_pos).2
      rw [hv_side] at hne
      generalize H.hostG.side a = b1 at hne ⊢
      revert hne; cases b1 <;> cases sideA <;> decide
    have hsum_gz : ∑ gz : Fin n, H.transP v gz = 1 := (H.transP_isProb_of_degH_pos hv_deg).2
    have hsum_out : ∑ inO : OutInType, outW inO = 1 := by
      rw [Fintype.sum_prod_type]
      exact sum_downSideWeight_eq_one H P z u flip L ha_deg ha_side
    have hD_eq : mainB_restKernel H S (P.r z) v o.1 * ∑ xD : ↥(Dz.erase z) → Fin n, stepD xD =
        downBranchLaw H S P origin flip sideA hr_le z v o := rfl
    rw [hsum_gz, mul_one, hsum_out, mul_one, hD_eq]
    ring
  · have h0' : H.nuClass (!sideA) v * H.transP v a = 0 := h0.symm
    rw [h0', zero_mul, zero_mul, zero_mul]
    calc (0 : ℝ) = (H.nuClass (!sideA) v * H.transP v a) * downBranchLaw H S P origin flip sideA hr_le z v o := by
          rw [h0', zero_mul]
      _ = H.nuClass (!sideA) v * downBranchLaw H S P origin flip sideA hr_le z v o * H.transP v a := by ring

/-! ### Slope Binning and Bottom-Up First-Label Sorting (`powers.tex`, Section 4.1, `eq:sort`) -/

/-- Number of bins `N = ⌈γ / ξ⌉ + 1 ≥ 1` partitioning `[0, γ]` into subintervals of length `≤ ξ`. -/
noncomputable def sortNumBins (q : ℕ) (ξ : ℝ) : ℕ :=
  Nat.ceil (gamma q / ξ) + 1

lemma sortNumBins_pos (q : ℕ) (ξ : ℝ) : 0 < sortNumBins q ξ := Nat.succ_pos _

/-- Bin index in `Fin N` of a slope `s ∈ [0, γ]`, clamping the right endpoint `γ` into bin `N - 1`. -/
noncomputable def slopeBin (q N : ℕ) (hN : 0 < N) (s : ℝ) : Fin N :=
  ⟨min (N - 1) (Nat.floor (s * (N : ℝ) / gamma q)), by omega⟩

/-- Two slopes in `[0, γ]` landing in the same `slopeBin` differ by at most `γ / N`. -/
lemma slopeBin_dist_le {q N : ℕ} (hq : 2 ≤ q) (hN : 0 < N) {s₁ s₂ : ℝ}
    (hs₁0 : 0 ≤ s₁) (hs₁g : s₁ ≤ gamma q) (hs₂0 : 0 ≤ s₂) (hs₂g : s₂ ≤ gamma q)
    (heq : slopeBin q N hN s₁ = slopeBin q N hN s₂) :
    |s₁ - s₂| ≤ gamma q / (N : ℝ) := by
  have hg : 0 < gamma q := gamma_pos hq
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let t₁ : ℝ := s₁ * (N : ℝ) / gamma q
  let t₂ : ℝ := s₂ * (N : ℝ) / gamma q
  have ht₁_nn : 0 ≤ t₁ := by positivity
  have ht₂_nn : 0 ≤ t₂ := by positivity
  have ht₁_le : t₁ ≤ (N : ℝ) := by
    dsimp only [t₁]; rw [div_le_iff₀ hg]; nlinarith
  have ht₂_le : t₂ ≤ (N : ℝ) := by
    dsimp only [t₂]; rw [div_le_iff₀ hg]; nlinarith
  have hval : min (N - 1) (Nat.floor t₁) = min (N - 1) (Nat.floor t₂) := congrArg Fin.val heq
  have htdist : |t₁ - t₂| ≤ 1 := by
    by_cases htop : min (N - 1) (Nat.floor t₁) = N - 1
    · have h1 : N - 1 ≤ Nat.floor t₁ := by omega
      have h2 : N - 1 ≤ Nat.floor t₂ := by omega
      have h1r : (N : ℝ) - 1 ≤ t₁ := by
        have := Nat.floor_le ht₁_nn
        have hc : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub hN, Nat.cast_one]
        have h1' : ((N - 1 : ℕ) : ℝ) ≤ (Nat.floor t₁ : ℝ) := by exact_mod_cast h1
        linarith
      have h2r : (N : ℝ) - 1 ≤ t₂ := by
        have := Nat.floor_le ht₂_nn
        have hc : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub hN, Nat.cast_one]
        have h2' : ((N - 1 : ℕ) : ℝ) ≤ (Nat.floor t₂ : ℝ) := by exact_mod_cast h2
        linarith
      rw [abs_le]; constructor <;> linarith
    · have hf1 : Nat.floor t₁ < N - 1 := by omega
      have hf2 : Nat.floor t₂ < N - 1 := by omega
      have hfeq : Nat.floor t₁ = Nat.floor t₂ := by omega
      have h1a := Nat.floor_le ht₁_nn
      have h1b := Nat.lt_floor_add_one t₁
      have h2a := Nat.floor_le ht₂_nn
      have h2b := Nat.lt_floor_add_one t₂
      rw [hfeq] at h1a h1b
      rw [abs_le]; constructor <;> linarith
  have hscale : |t₁ - t₂| = |s₁ - s₂| * ((N : ℝ) / gamma q) := by
    have hdiff : t₁ - t₂ = (s₁ - s₂) * ((N : ℝ) / gamma q) := by dsimp only [t₁, t₂]; ring
    rw [hdiff, abs_mul, abs_of_pos (div_pos hNr hg)]
  rw [hscale] at htdist
  rw [le_div_iff₀ hNr]
  have h1 := mul_le_mul_of_nonneg_right htdist hg.le
  have h2 : |s₁ - s₂| * ((N : ℝ) / gamma q) * gamma q = |s₁ - s₂| * (N : ℝ) := by
    field_simp [ne_of_gt hg]
  linarith

lemma slopeBin_dist_le_xi {q : ℕ} (hq : 2 ≤ q) {ξ : ℝ} (hξ : 0 < ξ) {s₁ s₂ : ℝ}
    (hs₁0 : 0 ≤ s₁) (hs₁g : s₁ ≤ gamma q) (hs₂0 : 0 ≤ s₂) (hs₂g : s₂ ≤ gamma q)
    (heq : slopeBin q (sortNumBins q ξ) (sortNumBins_pos q ξ) s₁ =
           slopeBin q (sortNumBins q ξ) (sortNumBins_pos q ξ) s₂) :
    |s₁ - s₂| ≤ ξ := by
  have h1 := slopeBin_dist_le hq (sortNumBins_pos q ξ) hs₁0 hs₁g hs₂0 hs₂g heq
  refine le_trans h1 ?_
  have hNpos : (0 : ℝ) < (sortNumBins q ξ : ℝ) := Nat.cast_pos.mpr (sortNumBins_pos q ξ)
  rw [div_le_iff₀ hNpos]
  have hceil : gamma q / ξ ≤ (sortNumBins q ξ : ℝ) := by
    unfold sortNumBins
    have := Nat.le_ceil (gamma q / ξ)
    push_cast
    linarith
  have h2 := mul_le_mul_of_nonneg_right hceil hξ.le
  rw [div_mul_cancel₀ _ hξ.ne'] at h2
  linarith

/-- Helper factorization: conditioning on all walk coordinates and all labels EXCEPT the fresh
first ordinary label `f z 0` at a class-`B` position `z`, if a rest-measurable event `A` implies
that a fresh `H.transP (x z)`-step satisfies `Q` with probability `≥ c`, then intersecting with `Q`
retains at least `c * Pr(A)`. -/
private theorem prob_walkLabel_fresh_first_label {I : Type*} [Fintype I] [DecidableEq I] {n q : ℕ}
    (H : PrunedHost n) (S : ScoreSystem H q) (P : ConnectedPiece I)
    (origin : I) (flip sideA : Bool) (hr_le : ∀ w : I, P.r w ≤ q)
    {z : I} (hzB : xor (P.isA z) flip ≠ sideA)
    (A : ((I → Fin n) × LabelTuple P n) → Prop)
    (Q : ((I → Fin n) × LabelTuple P n) → Fin n → Prop)
    (hA_indep : ∀ ω₁ ω₂, ω₁.1 = ω₂.1 →
      (∀ w ≠ z, ω₁.2 w = ω₂.2 w) →
      (∀ i : Fin (P.r z - 1), ω₁.2 z ⟨i.1 + 1, by omega⟩ = ω₂.2 z ⟨i.1 + 1, by omega⟩) →
      (A ω₁ ↔ A ω₂))
    (hQ_indep : ∀ ω₁ ω₂ g, ω₁.1 = ω₂.1 →
      (∀ w ≠ z, ω₁.2 w = ω₂.2 w) →
      (∀ i : Fin (P.r z - 1), ω₁.2 z ⟨i.1 + 1, by omega⟩ = ω₂.2 z ⟨i.1 + 1, by omega⟩) →
      (Q ω₁ g ↔ Q ω₂ g))
    {c : ℝ}
    (hQ_ge : ∀ ω, A ω → 0 < walkLabelLaw H P origin flip (mainLabelScheme H S P flip sideA hr_le) ω →
      c ≤ prob (H.transP (ω.1 z)) (Q ω)) :
    let L := mainLabelScheme H S P flip sideA hr_le
    c * prob (walkLabelLaw H P origin flip L) A ≤
      prob (walkLabelLaw H P origin flip L) (fun ω => A ω ∧ Q ω (ω.2 z ⟨0, P.r_pos z⟩)) := by
  classical
  intro L
  let eHT := finHeadTailEquiv (P.r_pos z) (Fin n)
  let RestType := (I → Fin n) × (Fin (P.r z - 1) → Fin n) ×
    (∀ w : ↥(Finset.univ.erase z), Fin (P.r w.1) → Fin n)
  let eG : ((I → Fin n) × LabelTuple P n) ≃ RestType × Fin n := {
    toFun := fun ω => ((ω.1, fun i => ω.2 z ⟨i.1 + 1, by omega⟩, fun w => ω.2 w.1), ω.2 z ⟨0, P.r_pos z⟩)
    invFun := fun p =>
      (p.1.1, fun w =>
        if h : w = z then h ▸ eHT.symm (p.2, p.1.2.1)
        else p.1.2.2 ⟨w, Finset.mem_erase.mpr ⟨h, Finset.mem_univ w⟩⟩)
    left_inv := fun ⟨x, f⟩ => by
      refine Prod.ext rfl ?_
      funext w
      by_cases h : w = z
      · subst h; simp only [↓reduceDIte]; exact eHT.left_inv (f w)
      · simp [h]
    right_inv := fun ⟨⟨x, o1, frest⟩, g0⟩ => by
      refine Prod.ext (Prod.ext rfl (Prod.ext ?_ ?_)) ?_
      · funext i; simp only [↓reduceDIte]
        exact congrFun (congrArg Prod.snd (eHT.right_inv (g0, o1))) i
      · funext ⟨w, hw⟩; simp [(Finset.mem_erase.mp hw).1]
      · simp only [↓reduceDIte]
        exact congrArg Prod.fst (eHT.right_inv (g0, o1))
  }
  let restW : RestType → ℝ := fun r =>
    H.walkLaw P origin flip r.1 *
      mainB_restKernel H S (P.r z) (r.1 z) r.2.1 *
      ∏ w : ↥(Finset.univ.erase z), L.K w.1 (r.1 w.1) (r.2.2 w)
  have hrestW_nn : ∀ r, 0 ≤ restW r := fun r =>
    mul_nonneg (mul_nonneg (H.walkLaw_nonneg P origin flip r.1) (mainB_restKernel_nonneg H S (hr_le z) _ _))
      (Finset.prod_nonneg fun w _ => L.K_nonneg w.1 _ _)
  have hlaw_fact : ∀ (r : RestType) (g0 : Fin n),
      walkLabelLaw H P origin flip L (eG.symm (r, g0)) = restW r * H.transP (r.1 z) g0 := by
    intro r g0
    unfold walkLabelLaw kernelBind indepLabelLaw restW
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ z),
      Finset.prod_subtype (Finset.univ.erase z) (fun _ => Iff.rfl)]
    have hfz : (eG.symm (r, g0)).2 z = eHT.symm (g0, r.2.1) := by simp [eG]
    have hfw : ∀ w : ↥(Finset.univ.erase z), (eG.symm (r, g0)).2 w.1 = r.2.2 w := fun w => by
      simp [eG, (Finset.mem_erase.mp w.2).1]
    have hx1 : (eG.symm (r, g0)).1 = r.1 := rfl
    rw [hx1, hfz]
    dsimp only [L]
    rw [mainLabelScheme_K_B_factor H S P flip sideA hr_le hzB (r.1 z) (eHT.symm (g0, r.2.1))]
    have h0 : eHT.symm (g0, r.2.1) ⟨0, P.r_pos z⟩ = g0 := congrArg Prod.fst (eHT.right_inv (g0, r.2.1))
    have h1 : (fun i : Fin (P.r z - 1) => eHT.symm (g0, r.2.1) ⟨i.1 + 1, by omega⟩) = r.2.1 :=
      congrArg Prod.snd (eHT.right_inv (g0, r.2.1))
    rw [h0, h1, Finset.prod_congr rfl fun w _ => by rw [hfw w]]
    ring
  let d0 : Fin n := ⟨0, H.n_pos⟩
  have hagree : ∀ (r : RestType) (g0 : Fin n),
      (eG.symm (r, g0)).1 = (eG.symm (r, d0)).1 ∧
      (∀ w ≠ z, (eG.symm (r, g0)).2 w = (eG.symm (r, d0)).2 w) ∧
      (∀ i : Fin (P.r z - 1), (eG.symm (r, g0)).2 z ⟨i.1 + 1, by omega⟩ =
        (eG.symm (r, d0)).2 z ⟨i.1 + 1, by omega⟩) := by
    intro r g0
    refine ⟨rfl, fun w hw => by simp [eG, hw], fun i => ?_⟩
    simp only [eG, Equiv.coe_fn_symm_mk, ↓reduceDIte]
    have h1 := congrFun (congrArg Prod.snd (eHT.right_inv (g0, r.2.1))) i
    have h2 := congrFun (congrArg Prod.snd (eHT.right_inv (d0, r.2.1))) i
    exact h1.trans h2.symm
  unfold prob
  rw [Fintype.sum_equiv eG _
    (fun p => if A (eG.symm p) then walkLabelLaw H P origin flip L (eG.symm p) else 0)
    (fun ω => by rw [eG.symm_apply_apply ω]),
    Fintype.sum_equiv eG _
    (fun p => if A (eG.symm p) ∧ Q (eG.symm p) p.2 then walkLabelLaw H P origin flip L (eG.symm p) else 0)
    (fun ω => by
      rw [eG.symm_apply_apply ω]
      by_cases h : A ω ∧ Q ω (ω.2 z ⟨0, P.r_pos z⟩) <;> simp [eG, h])]
  have hsplitL : (∑ p : RestType × Fin n,
      if A (eG.symm p) then walkLabelLaw H P origin flip L (eG.symm p) else 0) =
      ∑ r : RestType, ∑ g0 : Fin n,
        if A (eG.symm (r, g0)) then walkLabelLaw H P origin flip L (eG.symm (r, g0)) else 0 :=
    Fintype.sum_prod_type _
  have hsplitR : (∑ p : RestType × Fin n,
      if A (eG.symm p) ∧ Q (eG.symm p) p.2 then walkLabelLaw H P origin flip L (eG.symm p) else 0) =
      ∑ r : RestType, ∑ g0 : Fin n,
        if A (eG.symm (r, g0)) ∧ Q (eG.symm (r, g0)) g0 then
          walkLabelLaw H P origin flip L (eG.symm (r, g0)) else 0 :=
    Fintype.sum_prod_type _
  rw [hsplitL, hsplitR, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  by_cases hA : A (eG.symm (r, d0))
  · have hLHS : c * ∑ g0 : Fin n,
        (if A (eG.symm (r, g0)) then walkLabelLaw H P origin flip L (eG.symm (r, g0)) else 0) =
        restW r * (c * ∑ g0 : Fin n, H.transP (r.1 z) g0) := by
      have hterm : ∀ g0 : Fin n,
          (if A (eG.symm (r, g0)) then walkLabelLaw H P origin flip L (eG.symm (r, g0)) else 0) =
          restW r * H.transP (r.1 z) g0 := fun g0 => by
        have hA' := (hA_indep _ _ (hagree r g0).1 (hagree r g0).2.1 (hagree r g0).2.2).mpr hA
        rw [ite_eq_left hA', hlaw_fact]
      simp_rw [hterm, ← Finset.mul_sum]
      ring
    have hRHS : ∑ g0 : Fin n,
        (if A (eG.symm (r, g0)) ∧ Q (eG.symm (r, g0)) g0 then
          walkLabelLaw H P origin flip L (eG.symm (r, g0)) else 0) =
        restW r * prob (H.transP (r.1 z)) (Q (eG.symm (r, d0))) := by
      unfold prob
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g0 _ => ?_
      have hA' := (hA_indep _ _ (hagree r g0).1 (hagree r g0).2.1 (hagree r g0).2.2).mpr hA
      have hQ' := hQ_indep _ _ g0 (hagree r g0).1 (hagree r g0).2.1 (hagree r g0).2.2
      by_cases hQ : Q (eG.symm (r, d0)) g0
      · rw [ite_eq_left ⟨hA', hQ'.mpr hQ⟩, ite_eq_left hQ, hlaw_fact]
      · rw [ite_eq_right (fun h => hQ (hQ'.mp h.2)), ite_eq_right hQ, mul_zero]
    rw [hLHS, hRHS]
    rcases lt_or_eq_of_le (hrestW_nn r) with hrpos | hr0
    · refine mul_le_mul_of_nonneg_left ?_ hrpos.le
      have hwalk_pos : 0 < H.walkLaw P origin flip r.1 := by
        by_contra h0
        have heq0 := le_antisymm (not_lt.mp h0) (H.walkLaw_nonneg P origin flip r.1)
        have : restW r = 0 := by unfold restW; rw [heq0, zero_mul, zero_mul]
        linarith
      have hdegz : 0 < H.degH (r.1 z) := ((H.walkLaw_pos_properties P origin flip hwalk_pos).1 z).1
      rw [(H.transP_isProb_of_degH_pos hdegz).2, mul_one]
      have hex_g : ∃ g1 : Fin n, 0 < H.transP (r.1 z) g1 := by
        by_contra hnot
        push Not at hnot
        have h0 : ∑ g1 : Fin n, H.transP (r.1 z) g1 = 0 :=
          Finset.sum_eq_zero fun g1 _ => le_antisymm (hnot g1) (H.transP_nonneg _ _)
        linarith [(H.transP_isProb_of_degH_pos hdegz).2]
      rcases hex_g with ⟨g1, hg1⟩
      have hlaw_pos : 0 < walkLabelLaw H P origin flip L (eG.symm (r, g1)) := by
        rw [hlaw_fact]; exact mul_pos hrpos hg1
      have hA1 := (hA_indep _ _ (hagree r g1).1 (hagree r g1).2.1 (hagree r g1).2.2).mpr hA
      have hge := hQ_ge (eG.symm (r, g1)) hA1 hlaw_pos
      refine le_trans hge (le_of_eq (prob_congr (fun _ => rfl) fun g => ?_))
      exact hQ_indep _ _ g (hagree r g1).1 (hagree r g1).2.1 (hagree r g1).2.2
    · rw [← hr0, zero_mul, zero_mul]
  · have hLHS0 : ∑ g0 : Fin n,
        (if A (eG.symm (r, g0)) then walkLabelLaw H P origin flip L (eG.symm (r, g0)) else 0) = 0 :=
      Finset.sum_eq_zero fun g0 _ =>
        ite_eq_right (fun h => hA ((hA_indep _ _ (hagree r g0).1 (hagree r g0).2.1 (hagree r g0).2.2).mp h))
    have hRHS0 : ∑ g0 : Fin n,
        (if A (eG.symm (r, g0)) ∧ Q (eG.symm (r, g0)) g0 then
          walkLabelLaw H P origin flip L (eG.symm (r, g0)) else 0) = 0 :=
      Finset.sum_eq_zero fun g0 _ =>
        ite_eq_right (fun h => hA ((hA_indep _ _ (hagree r g0).1 (hagree r g0).2.1 (hagree r g0).2.2).mp h.1))
    rw [hLHS0, hRHS0, mul_zero]

/-- Explicit probability lower bound recursion for Section 4.1 first-label sorting (`eq:sort`),
depending solely on `m = |I|` and the number of slope bins `N = sortNumBins q ξ`. -/
noncomputable def sortProbRec (m N : ℕ) : ℕ → ℝ
  | 0 => rankProb m
  | k + 1 =>
    let δ := sortProbRec m N k
    min (rankEta m * δ) (δ ^ 2 / (4 * (N : ℝ)))

lemma sortProbRec_pos (m N : ℕ) (hN : 0 < N) (k : ℕ) : 0 < sortProbRec m N k := by
  induction k with
  | zero => exact rankProb_pos m
  | succ k ih =>
    unfold sortProbRec
    have hη := rankEta_pos m
    have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    exact lt_min (mul_pos hη ih) (by positivity)

/-- Explicit final probability lower bound `> 0` for `SortedRankEvent` (Section 4.1). -/
noncomputable def sortProb (m q : ℕ) (ξ : ℝ) : ℝ :=
  sortProbRec m (sortNumBins q ξ) m

lemma sortProb_pos (m q : ℕ) (ξ : ℝ) : 0 < sortProb m q ξ :=
  sortProbRec_pos m (sortNumBins q ξ) (sortNumBins_pos q ξ) m

/-- The Section 4.1 sorted rank event (`powers.tex`, Section 4.1, `eq:sort`):
on `(x, f)` drawn from `walkLabelLaw` with `mainLabelScheme`:
1. `RankEvent` holds on `x` with threshold `τ = rankTau H S z₀ x` and mass `rankEta |I|`.
2. Every class-`B` position `z` has `Δ(f z 0) ≤ τ`.
3. Every class-`B` position `z ≠ origin` whose parent `u = parent origin z` has `r_u < q` satisfies
   `eq:sort`: `Δ(f z 0) ≤ Δ(x u)` AND `ℓ_{o_z}(f z 0)` and `ℓ_{o_z}(x u)` fall in the same
   `ξ`-bin of `[0, γ]` (hence `|ℓ_{o_z}(f z 0) - ℓ_{o_z}(x u)| ≤ ξ`). -/
def SortedRankEvent {I : Type*} [Fintype I] [DecidableEq I] {n q : ℕ}
    (H : PrunedHost n) (S : ScoreSystem H q) (P : ConnectedPiece I)
    (origin z₀ : I) (flip sideA : Bool) (hr_le : ∀ w : I, P.r w ≤ q) (ξ : ℝ)
    (ω : (I → Fin n) × LabelTuple P n) : Prop :=
  let N := sortNumBins q ξ
  let hN := sortNumBins_pos q ξ
  RankEvent H S P z₀ flip sideA (rankEta (Fintype.card I)) ω.1 ∧
  (∀ z : I, xor (P.isA z) flip ≠ sideA →
    S.DeltaScore (ω.2 z ⟨0, P.r_pos z⟩) ≤ rankTau H S z₀ ω.1) ∧
  (∀ z : I, xor (P.isA z) flip ≠ sideA → z ≠ origin → P.r (P.parent origin z) < q →
    let g := ω.2 z ⟨0, P.r_pos z⟩
    let X := ω.1 (P.parent origin z)
    let o := downObsOf P origin z ω.2
    let Lz := downBranchLaw H S P origin flip sideA hr_le z
    S.DeltaScore g ≤ S.DeltaScore X ∧
    slopeBin q N hN (branchLogSlope H S (!sideA) Lz o g) =
      slopeBin q N hN (branchLogSlope H S (!sideA) Lz o X))

/-- Immediate slope-difference corollary of `SortedRankEvent`:
`|ℓ_{o_z}(g_z) - ℓ_{o_z}(X_{parent z})| ≤ ξ`. -/
lemma SortedRankEvent.slope_dist_le {I : Type*} [Fintype I] [DecidableEq I] {n q : ℕ}
    {H : PrunedHost n} {S : ScoreSystem H q} {P : ConnectedPiece I}
    {origin z₀ : I} {flip sideA : Bool} {hr_le : ∀ w : I, P.r w ≤ q} {ξ : ℝ} (hξ : 0 < ξ)
    {ω : (I → Fin n) × LabelTuple P n}
    (hsort : SortedRankEvent H S P origin z₀ flip sideA hr_le ξ ω)
    {z : I} (hzB : xor (P.isA z) flip ≠ sideA) (hzo : z ≠ origin)
    (hru : P.r (P.parent origin z) < q) :
    let g := ω.2 z ⟨0, P.r_pos z⟩
    let X := ω.1 (P.parent origin z)
    let o := downObsOf P origin z ω.2
    let Lz := downBranchLaw H S P origin flip sideA hr_le z
    |branchLogSlope H S (!sideA) Lz o g - branchLogSlope H S (!sideA) Lz o X| ≤ ξ := by
  have h1 := (hsort.2.2 z hzB hzo hru).2
  have hb1 := branchLogSlope_mem_Icc H S (!sideA)
    (downBranchLaw H S P origin flip sideA hr_le z) (downObsOf P origin z ω.2) (ω.2 z ⟨0, P.r_pos z⟩)
  have hb2 := branchLogSlope_mem_Icc H S (!sideA)
    (downBranchLaw H S P origin flip sideA hr_le z) (downObsOf P origin z ω.2) (ω.1 (P.parent origin z))
  exact slopeBin_dist_le_xi S.q_ge_two hξ hb1.1 hb1.2 hb2.1 hb2.2 h1

/-- Section 4.1 Sorted First Labels (`powers.tex`, Section 4.1, `eq:sort`):
for any ordered host `H`, `q ≥ 2`, `ξ > 0`, and `z₀ ∈ B`, the sorted rank event
`SortedRankEvent` holds under `walkLabelLaw` with `mainLabelScheme` with probability at least
`sortProb |I| q ξ > 0` (independent of `n, H, S`). -/
theorem lemma_sort_first_labels {I : Type*} [Fintype I] [DecidableEq I] {n q : ℕ}
    (H : PrunedHost n) (S : ScoreSystem H q) (P : ConnectedPiece I)
    (origin z₀ : I) (flip sideA : Bool)
    (hz₀B : xor (P.isA z₀) flip ≠ sideA)
    (hr_le : ∀ w : I, P.r w ≤ q)
    (hord : IsOrderedHost H S sideA)
    (ξ : ℝ) :
    sortProb (Fintype.card I) q ξ ≤
      prob (walkLabelLaw H P origin flip (mainLabelScheme H S P flip sideA hr_le))
        (SortedRankEvent H S P origin z₀ flip sideA hr_le ξ) := by
  classical
  let m := Fintype.card I
  let N := sortNumBins q ξ
  have hN : 0 < N := sortNumBins_pos q ξ
  let L := mainLabelScheme H S P flip sideA hr_le
  let law := walkLabelLaw H P origin flip L
  have hlaw_prob : IsProb law := walkLabelLaw_isProb H P origin flip L
  let Bverts : Finset I := Finset.univ.filter (fun z => xor (P.isA z) flip ≠ sideA)
  let IsDownClosed : Finset I → Prop := fun Drawn =>
    Drawn ⊆ Bverts ∧ ∀ w ∈ Drawn, ∀ z ∈ Bverts, P.IsDescendant origin w z → z ∈ Drawn
  let SortedOn : Finset I → ((I → Fin n) × LabelTuple P n) → Prop := fun Drawn ω =>
    RankEvent H S P z₀ flip sideA (rankEta m) ω.1 ∧
    (∀ z ∈ Drawn, S.DeltaScore (ω.2 z ⟨0, P.r_pos z⟩) ≤ rankTau H S z₀ ω.1) ∧
    (∀ z ∈ Drawn, z ≠ origin → P.r (P.parent origin z) < q →
      let g := ω.2 z ⟨0, P.r_pos z⟩
      let X := ω.1 (P.parent origin z)
      let o := downObsOf P origin z ω.2
      let Lz := downBranchLaw H S P origin flip sideA hr_le z
      S.DeltaScore g ≤ S.DeltaScore X ∧
      slopeBin q N hN (branchLogSlope H S (!sideA) Lz o g) =
        slopeBin q N hN (branchLogSlope H S (!sideA) Lz o X))
  -- Forward induction on `k ≤ Bverts.card`, exposing one maximal-depth `B`-position at a time.
  have hind : ∀ k : ℕ, k ≤ Bverts.card →
      ∃ Drawn : Finset I, IsDownClosed Drawn ∧ Drawn.card = k ∧
        sortProbRec m N k ≤ prob law (SortedOn Drawn) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨∅, ⟨Finset.empty_subset _, fun _ h => False.elim (Finset.notMem_empty _ h)⟩,
        Finset.card_empty, ?_⟩
      change rankProb m ≤ prob law (SortedOn ∅)
      refine le_trans (lemma_rank_walkLabel H S P origin z₀ flip sideA hz₀B hr_le hord L) ?_
      exact prob_mono hlaw_prob.1 fun ω hR => ⟨hR, fun _ h => False.elim (Finset.notMem_empty _ h),
        fun _ h => False.elim (Finset.notMem_empty _ h)⟩
    | succ k ih =>
      intro hk
      obtain ⟨Drawn, hDC, hcard, hbound⟩ := ih (Nat.le_of_succ_le hk)
      have hdiff_ne : (Bverts \ Drawn).Nonempty := by
        rw [Finset.sdiff_nonempty]
        intro hsub
        have := Finset.card_le_card hsub
        omega
      obtain ⟨z, hz_diff, hz_max⟩ := Finset.exists_max_image (Bverts \ Drawn) (P.depth origin) hdiff_ne
      have hz_B : z ∈ Bverts := (Finset.mem_sdiff.mp hz_diff).1
      have hz_notD : z ∉ Drawn := (Finset.mem_sdiff.mp hz_diff).2
      have hzB : xor (P.isA z) flip ≠ sideA := (Finset.mem_filter.mp hz_B).2
      have hDC' : IsDownClosed (insert z Drawn) := by
        refine ⟨Finset.insert_subset hz_B hDC.1, fun w hw t ht hdesc => ?_⟩
        rcases Finset.mem_insert.mp hw with rfl | hwD
        · by_cases htz : t = w
          · rw [htz]; exact Finset.mem_insert_self _ _
          · refine Finset.mem_insert_of_mem ?_
            by_contra htnotD
            have hle := hz_max t (Finset.mem_sdiff.mpr ⟨ht, htnotD⟩)
            have hdt : P.tree.dist origin w + P.tree.dist w t = P.tree.dist origin t := hdesc
            have hwt_pos : 0 < P.tree.dist w t := Nat.pos_of_ne_zero fun h0 =>
              htz ((P.dist_eq_zero_iff w t).mp h0).symm
            unfold ConnectedPiece.depth at hle
            omega
        · exact Finset.mem_insert_of_mem (hDC.2 w hwD t ht hdesc)
      -- Key independence fact: `SortedOn Drawn` does NOT read `ω.2 z ⟨0, P.r_pos z⟩`!
      have hSorted_indep : ∀ ω₁ ω₂, ω₁.1 = ω₂.1 →
          (∀ w ≠ z, ω₁.2 w = ω₂.2 w) →
          (∀ i : Fin (P.r z - 1), ω₁.2 z ⟨i.1 + 1, by omega⟩ = ω₂.2 z ⟨i.1 + 1, by omega⟩) →
          (SortedOn Drawn ω₁ ↔ SortedOn Drawn ω₂) := by
        intro ω₁ ω₂ hx hlbl _
        have hnot_desc : ∀ w ∈ Drawn, ¬P.IsDescendant origin w z := fun w hw hdesc =>
          hz_notD (hDC.2 w hw z hz_B hdesc)
        have hobs_eq : ∀ w ∈ Drawn, downObsOf P origin w ω₁.2 = downObsOf P origin w ω₂.2 := by
          intro w hw
          have hwz : w ≠ z := fun h => hz_notD (h ▸ hw)
          refine Prod.ext (funext fun i => by dsimp only [downObsOf]; rw [hlbl w hwz]) (funext fun u => ?_)
          have huz : u.1 ≠ z := fun h =>
            hnot_desc w hw ((P.mem_downSubtree_iff origin w z).mp (h ▸ (Finset.mem_erase.mp u.2).2))
          exact hlbl u.1 huz
        have hfirst_eq : ∀ w ∈ Drawn, ω₁.2 w ⟨0, P.r_pos w⟩ = ω₂.2 w ⟨0, P.r_pos w⟩ := by
          intro w hw; rw [hlbl w (fun h => hz_notD (h ▸ hw))]
        dsimp only [SortedOn]
        rw [hx]
        refine and_congr Iff.rfl (and_congr ?_ ?_)
        · exact forall₂_congr fun w hw => by rw [hfirst_eq w hw]
        · exact forall₂_congr fun w hw => by rw [hfirst_eq w hw, hobs_eq w hw]
      let δ_prev := sortProbRec m N k
      have hδ_pos : 0 < δ_prev := sortProbRec_pos m N hN k
      refine ⟨insert z Drawn, hDC', by rw [Finset.card_insert_of_notMem hz_notD, hcard], ?_⟩
      by_cases hsort_case : z ≠ origin ∧ P.r (P.parent origin z) < q
      · -- Case B: `z ≠ origin` and `P.r (parent z) < q`. Impose `eq:sort` using `tail_observation_lower_binned`!
        rcases hsort_case with ⟨hzo, hru⟩
        let u := P.parent origin z
        let Lz := downBranchLaw H S P origin flip sideA hr_le z
        let binOf : DownObs P origin z n → Fin n → Fin N := fun o a =>
          slopeBin q N hN (branchLogSlope H S (!sideA) Lz o a)
        let δ := δ_prev / (2 * (N : ℝ))
        have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
        have hδ_bin_pos : 0 < δ := by dsimp only [δ]; positivity
        let Bad : ((I → Fin n) × LabelTuple P n) → Prop := fun ω =>
          lowerTail (restrict (H.transP (ω.1 z))
              (fun b => binOf (downObsOf P origin z ω.2) b = binOf (downObsOf P origin z ω.2) (ω.1 u)))
            S.DeltaScore (S.DeltaScore (ω.1 u)) < δ
        -- Bound `prob law Bad ≤ N * δ = δ_prev / 2` via `mainWalkLabelLaw_branch_marginal` + `tail_observation_lower_binned`!
        have hBad_le : prob law Bad ≤ δ_prev / 2 := by
          let proj : ((I → Fin n) × LabelTuple P n) → Fin n × DownObs P origin z n × Fin n :=
            fun ω => (ω.1 z, downObsOf P origin z ω.2, ω.1 u)
          let BadP : Fin n × DownObs P origin z n × Fin n → Prop := fun p =>
            lowerTail (restrict (H.transP p.1) (fun b => binOf p.2.1 b = binOf p.2.1 p.2.2))
              S.DeltaScore (S.DeltaScore p.2.2) < δ
          have hcomp : prob law Bad = prob (marginal law proj) BadP :=
            prob_comp_eq_prob_marginal law proj BadP
          rw [hcomp]
          unfold prob
          rw [Fintype.sum_prod_type]
          have hsplit_oa : ∀ f : Fin n → DownObs P origin z n × Fin n → ℝ,
              (∑ v : Fin n, ∑ p : DownObs P origin z n × Fin n, f v p) =
              ∑ v : Fin n, ∑ o : DownObs P origin z n, ∑ a : Fin n, f v (o, a) :=
            fun f => Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _
          rw [hsplit_oa]
          have hrow : ∀ (v : Fin n) (o : DownObs P origin z n),
              (∑ a : Fin n, if BadP (v, o, a) then marginal law proj (v, o, a) else 0) =
              H.nuClass (!sideA) v * Lz v o *
                prob (H.transP v) (fun a => lowerTail (restrict (H.transP v) (fun b => binOf o b = binOf o a))
                  S.DeltaScore (S.DeltaScore a) < δ) := by
            intro v o
            unfold prob
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            have hmarg := mainWalkLabelLaw_branch_marginal H S P origin z flip sideA hr_le hzo hzB v o a
            change (if BadP (v, o, a) then marginal law proj (v, o, a) else 0) = _
            rw [hmarg]
            split_ifs <;> ring
          simp_rw [hrow]
          have hside_z : xor (P.isA z) flip = !sideA := by
            generalize xor (P.isA z) flip = b at hzB ⊢
            revert hzB; cases b <;> cases sideA <;> decide
          calc ∑ v : Fin n, ∑ o : DownObs P origin z n,
                H.nuClass (!sideA) v * Lz v o *
                  prob (H.transP v) (fun a => lowerTail (restrict (H.transP v) (fun b => binOf o b = binOf o a))
                    S.DeltaScore (S.DeltaScore a) < δ)
              ≤ ∑ v : Fin n, ∑ o : DownObs P origin z n,
                  H.nuClass (!sideA) v * Lz v o * ((N : ℝ) * δ) := by
                refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun o _ => ?_
                exact mul_le_mul_of_nonneg_left
                  (tail_observation_lower_binned S.DeltaScore (binOf o) (H.transP_nonneg v) hδ_bin_pos.le)
                  (mul_nonneg (H.nuClass_nonneg _ _) (downBranchLaw_nonneg H S P origin flip sideA hr_le z v o))
            _ = (∑ v : Fin n, H.nuClass (!sideA) v * ∑ o : DownObs P origin z n, Lz v o) * ((N : ℝ) * δ) := by
                simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
            _ = (∑ v : Fin n, H.nuClass (!sideA) v) * ((N : ℝ) * δ) := by
                congr 1
                refine Finset.sum_congr rfl fun v _ => ?_
                rcases lt_or_eq_of_le (H.nuClass_nonneg (!sideA) v) with hpos | h0
                · have ⟨hv_deg, hv_side⟩ := H.degH_pos_of_nuClass_pos hpos
                  rw [(downBranchLaw_isProb H S P origin flip sideA hr_le z hv_deg (hv_side.trans hside_z.symm)).2, mul_one]
                · rw [← h0, zero_mul]
            _ = (N : ℝ) * δ := by rw [(H.nuClass_isProb _).2, one_mul]
            _ = δ_prev / 2 := by dsimp only [δ]; field_simp [ne_of_gt hNr]
        let A_good : ((I → Fin n) × LabelTuple P n) → Prop := fun ω => SortedOn Drawn ω ∧ ¬Bad ω
        have hA_good_ge : δ_prev / 2 ≤ prob law A_good := by
          have hadd := prob_add_prob_and_not law (SortedOn Drawn) Bad
          have hle := prob_and_le_right hlaw_prob.1 (SortedOn Drawn) Bad
          linarith
        have hA_indep : ∀ ω₁ ω₂, ω₁.1 = ω₂.1 →
            (∀ w ≠ z, ω₁.2 w = ω₂.2 w) →
            (∀ i : Fin (P.r z - 1), ω₁.2 z ⟨i.1 + 1, by omega⟩ = ω₂.2 z ⟨i.1 + 1, by omega⟩) →
            (A_good ω₁ ↔ A_good ω₂) := by
          intro ω₁ ω₂ hx hlbl hrest
          have hoz_eq : downObsOf P origin z ω₁.2 = downObsOf P origin z ω₂.2 :=
            Prod.ext (funext hrest) (funext fun w => hlbl w.1 (Finset.mem_erase.mp w.2).1)
          refine and_congr (hSorted_indep ω₁ ω₂ hx hlbl hrest) ?_
          dsimp only [Bad]
          rw [hx, hoz_eq]
        let Q : ((I → Fin n) × LabelTuple P n) → Fin n → Prop := fun ω g =>
          S.DeltaScore g ≤ S.DeltaScore (ω.1 u) ∧
          binOf (downObsOf P origin z ω.2) g = binOf (downObsOf P origin z ω.2) (ω.1 u)
        have hQ_indep : ∀ ω₁ ω₂ g, ω₁.1 = ω₂.1 →
            (∀ w ≠ z, ω₁.2 w = ω₂.2 w) →
            (∀ i : Fin (P.r z - 1), ω₁.2 z ⟨i.1 + 1, by omega⟩ = ω₂.2 z ⟨i.1 + 1, by omega⟩) →
            (Q ω₁ g ↔ Q ω₂ g) := by
          intro ω₁ ω₂ g hx hlbl hrest
          have hoz_eq : downObsOf P origin z ω₁.2 = downObsOf P origin z ω₂.2 :=
            Prod.ext (funext hrest) (funext fun w => hlbl w.1 (Finset.mem_erase.mp w.2).1)
          dsimp only [Q]; rw [hx, hoz_eq]
        have hQ_ge : ∀ ω, A_good ω → 0 < law ω → δ ≤ prob (H.transP (ω.1 z)) (Q ω) := by
          intro ω hAg _
          have hnotBad : δ ≤ lowerTail (restrict (H.transP (ω.1 z))
              (fun b => binOf (downObsOf P origin z ω.2) b = binOf (downObsOf P origin z ω.2) (ω.1 u)))
              S.DeltaScore (S.DeltaScore (ω.1 u)) := not_lt.mp hAg.2
          refine le_trans hnotBad (le_of_eq ?_)
          unfold lowerTail
          rw [prob_restrict]
          exact prob_congr (fun _ => rfl) fun _ => and_comm
        have hfresh := prob_walkLabel_fresh_first_label H S P origin flip sideA hr_le hzB
          A_good Q hA_indep hQ_indep hQ_ge
        have hrec_le : sortProbRec m N (k + 1) ≤ δ_prev ^ 2 / (4 * (N : ℝ)) := min_le_right _ _
        have hstep_val : δ_prev ^ 2 / (4 * (N : ℝ)) = δ * (δ_prev / 2) := by
          dsimp only [δ]; ring
        have huA : xor (P.isA u) flip = sideA := by
          have hdiff := P.proper (P.parent_adj origin hzo)
          generalize P.isA u = b1 at hdiff ⊢
          generalize P.isA z = b2 at hdiff hzB
          revert hdiff hzB; cases b1 <;> cases b2 <;> cases flip <;> cases sideA <;> decide
        refine le_trans hrec_le (le_trans (le_of_eq hstep_val)
          (le_trans (mul_le_mul_of_nonneg_left hA_good_ge hδ_bin_pos.le)
            (le_trans hfresh (prob_mono hlaw_prob.1 ?_))))
        rintro ω ⟨⟨hS_drawn, _⟩, hQ_z⟩
        have hXu_le_tau : S.DeltaScore (ω.1 u) ≤ rankTau H S z₀ ω.1 :=
          hS_drawn.1.2.2.2.1 u huA hru
        refine ⟨hS_drawn.1, fun w hw => ?_, fun w hw hwo hrw => ?_⟩
        · rcases Finset.mem_insert.mp hw with rfl | hwD
          · exact le_trans hQ_z.1 hXu_le_tau
          · exact hS_drawn.2.1 w hwD
        · rcases Finset.mem_insert.mp hw with rfl | hwD
          · exact hQ_z
          · exact hS_drawn.2.2 w hwD hwo hrw
      · -- Case A: `z = origin` or `P.r (parent z) ≥ q`. Impose only `Δ(g_z) ≤ τ`!
        let Q : ((I → Fin n) × LabelTuple P n) → Fin n → Prop := fun ω g =>
          S.DeltaScore g ≤ rankTau H S z₀ ω.1
        have hQ_indep : ∀ ω₁ ω₂ g, ω₁.1 = ω₂.1 →
            (∀ w ≠ z, ω₁.2 w = ω₂.2 w) →
            (∀ i : Fin (P.r z - 1), ω₁.2 z ⟨i.1 + 1, by omega⟩ = ω₂.2 z ⟨i.1 + 1, by omega⟩) →
            (Q ω₁ g ↔ Q ω₂ g) := by
          intro ω₁ ω₂ g hx _ _; dsimp only [Q]; rw [hx]
        have hQ_ge : ∀ ω, SortedOn Drawn ω → 0 < law ω → rankEta m ≤ prob (H.transP (ω.1 z)) (Q ω) := by
          intro ω hSD _
          exact (hSD.1.2.2.2.2 z hzB).2.1
        have hfresh := prob_walkLabel_fresh_first_label H S P origin flip sideA hr_le hzB
          (SortedOn Drawn) Q hSorted_indep hQ_indep hQ_ge
        have hrec_le : sortProbRec m N (k + 1) ≤ rankEta m * δ_prev := min_le_left _ _
        refine le_trans hrec_le (le_trans (mul_le_mul_of_nonneg_left hbound (rankEta_pos m).le)
          (le_trans hfresh (prob_mono hlaw_prob.1 ?_)))
        rintro ω ⟨hSD, hQz⟩
        refine ⟨hSD.1, fun w hw => ?_, fun w hw hwo hrw => ?_⟩
        · rcases Finset.mem_insert.mp hw with rfl | hwD
          · exact hQz
          · exact hSD.2.1 w hwD
        · rcases Finset.mem_insert.mp hw with rfl | hwD
          · exact False.elim (hsort_case ⟨hwo, hrw⟩)
          · exact hSD.2.2 w hwD hwo hrw
  obtain ⟨Drawn, hDC, hcard, hbound⟩ := hind Bverts.card le_rfl
  have hDrawn_eq : Drawn = Bverts := Finset.eq_of_subset_of_card_le hDC.1 (by omega)
  have hBcard_le : Bverts.card ≤ m := Finset.card_le_univ Bverts
  -- Notice `sortProbRec m N` is antitone in `k` (since `rankEta m ≤ 1/2 ≤ 1`), so `sortProb m q ξ ≤ sortProbRec m N Bverts.card`!
  have hanti : ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → sortProbRec m N k₂ ≤ sortProbRec m N k₁ := by
    intro k₁ k₂ hk
    induction hk with
    | refl => exact le_rfl
    | @step j _ ih =>
      refine le_trans ?_ ih
      change min (rankEta m * sortProbRec m N j) _ ≤ sortProbRec m N j
      refine le_trans (min_le_left _ _) ?_
      have hη := rankEta_le_half m
      have hpos := sortProbRec_pos m N hN j
      nlinarith
  refine le_trans (hanti Bverts.card m hBcard_le) (le_trans hbound (prob_mono hlaw_prob.1 ?_))
  rw [hDrawn_eq]
  rintro ω ⟨hR, h1, h2⟩
  refine ⟨hR, fun z hzB => h1 z (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzB⟩),
    fun z hzB hzo hru => h2 z (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzB⟩) hzo hru⟩

/-- Asymptotic `PositiveEvent` version of Section 4.1 Sorted First Labels (`eq:sort`). -/
theorem lemma_sort_first_labels_positive_event {I : Type*} [Fintype I] [DecidableEq I]
    {n : ℕ → ℕ} {q : ℕ}
    (H : ∀ k, PrunedHost (n k)) (S : ∀ k, ScoreSystem (H k) q)
    (P : ConnectedPiece I) (origin z₀ : I) (flip sideA : Bool)
    (hz₀B : xor (P.isA z₀) flip ≠ sideA)
    (hr_le : ∀ w : I, P.r w ≤ q)
    (hord : ∀ k, IsOrderedHost (H k) (S k) sideA)
    (ξ : ℝ) :
    PositiveEvent (walkLabelProbSeq H P origin flip
        (fun k => mainLabelScheme (H k) (S k) P flip sideA hr_le))
      (fun k ω => SortedRankEvent (H k) (S k) P origin z₀ flip sideA hr_le ξ ω) :=
  ⟨sortProb (Fintype.card I) q ξ, sortProb_pos (Fintype.card I) q ξ,
   fun k => lemma_sort_first_labels (H k) (S k) P origin z₀ flip sideA hz₀B hr_le (hord k) ξ⟩

end BalancedTreePowers
