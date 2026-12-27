import BalancedTreePowers.Defs
import BalancedTreePowers.Prob
import BalancedTreePowers.Numerical
import BalancedTreePowers.Walk
import BalancedTreePowers.SimplexFlow

/-!
# Section 5: Two Walks with the Same Observations (Comparison Lemma)

Faithful Lean 4 formalization of Section 5 (**Lemma 7, Comparison**, `lem:compare`) of
*One root neighbour suffices for powers of balanced trees* (`powers.tex`, lines 777–1066):

* **§5.1 (`eq:either`):** Order-`q` posterior expectation bound from `eq:delta` and
  `likelihood_either_side` (`r_o(X) ≲ max(Δ(X), Δ(g))^γ` outside arbitrarily small fixed loss).
* **§5.2 (`eq:flow`):** `bounded_alternatives_flow` constructing bounded exclusion sets
  `J(v, g)` of size `≤ 2 q` via `SimplexFlow.bipartite_cut_of_choose_bound` and
  `SimplexFlow.exists_bounded_alternatives_split`.
* **§5.3 (`eq:down`):** Downward comparison law `downwardCompLaw`, pointwise inequality
  `eq_down`, and paired branch bound `downward_branch_paired_bound`.
* **§5.4:** Upward comparison law `upwardCompLaw` and paired branch bound
  `upward_branch_paired_bound`.
* **§5.5 (`eq:energy`):** Combined reference law `ρ_ref = μ ⊗ ν^{⊗ m}`, local weight `Z`,
  paired weighted mass `A_0`, and energy bounds `energy_bound_eq_t` (`m = t`) and
  `energy_bound_lt_t` (`m < t`).
* **§5.6 (`eq:quantile`, Lemma 7):** Conditional quantile bound `eq_quantile_bound` and
  **Lemma 7 (`lemma_comparison`)**.
-/

namespace BalancedTreePowers

open Finset Filter

/-! ## Combinatorial Helpers for Finite Tuples -/

section TupleHelpers

/-- Monotonicity of finite products of nonnegative real functions. -/
lemma prod_le_prod_of_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfga := hfg a (Finset.mem_insert_self a s)
    have hps_nn : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hfga hih hps_nn (le_trans hfa hfga)

/-- Helper: if `x` is on host side `!b` and adjacent in `H` to `v`, then `v` is on side `b`. -/
lemma side_eq_of_adj_not {n : ℕ} (H : PrunedHost n) {b : Bool} {x v : Fin n}
    (hx : H.hostG.side x = !b) (hadj : H.subH.Adj x v) : H.hostG.side v = b := by
  have hne := H.hostG.proper (H.subH_le hadj)
  rw [hx] at hne
  cases b <;> cases hv : H.hostG.side v <;> simp_all

/-- Pushforward of a marginal along a deterministic map `π : β → γ`. -/
lemma marginal_comp_eq_sum {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq γ]
    (p : α → ℝ) (W : α → β) (π : β → γ) (y : γ) :
    marginal p (fun a => π (W a)) y =
      ∑ w : β, if π w = y then marginal p W w else 0 := by
  classical
  unfold marginal
  have h1 : ∀ w : β, (if π w = y then ∑ a : α, if W a = w then p a else 0 else 0) =
      ∑ a : α, if W a = w ∧ π w = y then p a else 0 := by
    intro w
    by_cases h : π w = y <;> simp [h]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  symm
  trans (∑ w : β, if w = W a then (if π (W a) = y then p a else 0) else 0)
  · refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : w = W a
    · subst hw; by_cases h : π (W a) = y <;> simp [h]
    · have hne : W a ≠ w := fun h => hw h.symm
      simp [hw, hne]
  · simp

/-- Append a tuple `f : Fin r₀ → α` and `g : Fin t → α` into `Fin q → α` when `r₀ + t = q`. -/
def appendFin {α : Type*} {r₀ t q : ℕ} (h : r₀ + t = q)
    (f : Fin r₀ → α) (g : Fin t → α) : Fin q → α :=
  fun k =>
    if hk : k.1 < r₀ then f ⟨k.1, hk⟩
    else g ⟨k.1 - r₀, by omega⟩

/-- Left projection from `Fin q → α` to `Fin r₀ → α` when `r₀ + t = q`. -/
def splitFinLeft {α : Type*} {r₀ t q : ℕ} (h : r₀ + t = q)
    (u : Fin q → α) : Fin r₀ → α :=
  fun i => u ⟨i.1, by omega⟩

/-- Right projection from `Fin q → α` to `Fin t → α` when `r₀ + t = q`. -/
def splitFinRight {α : Type*} {r₀ t q : ℕ} (h : r₀ + t = q)
    (u : Fin q → α) : Fin t → α :=
  fun j => u ⟨r₀ + j.1, by omega⟩

/-- Equivalence `(Fin r₀ → α) × (Fin t → α) ≃ (Fin q → α)` when `r₀ + t = q`. -/
def appendFinEquiv {α : Type*} {r₀ t q : ℕ} (h : r₀ + t = q) :
    (Fin r₀ → α) × (Fin t → α) ≃ (Fin q → α) where
  toFun p := appendFin h p.1 p.2
  invFun u := (splitFinLeft h u, splitFinRight h u)
  left_inv p := by
    ext i
    · simp [appendFin, splitFinLeft, i.2]
    · have hnot : ¬(r₀ + i.1 < r₀) := by omega
      simp [appendFin, splitFinRight, hnot]
  right_inv u := by
    funext k
    dsimp [appendFin, splitFinLeft, splitFinRight]
    split_ifs with hk
    · rfl
    · congr 1
      ext
      dsimp
      omega

lemma appendFin_injective_iff {α : Type*} {r₀ t q : ℕ} (h : r₀ + t = q)
    (f : Fin r₀ → α) (g : Fin t → α) :
    Function.Injective (appendFin h f g) ↔
      Function.Injective f ∧ Function.Injective g ∧ ∀ i j, f i ≠ g j := by
  constructor
  · intro hinj
    refine ⟨?_, ?_, ?_⟩
    · intro i₁ i₂ heq
      have h1 : appendFin h f g ⟨i₁.1, by omega⟩ = appendFin h f g ⟨i₂.1, by omega⟩ := by
        simpa [appendFin, i₁.2, i₂.2] using heq
      have h2 := hinj h1
      exact Fin.ext (by simpa using congrArg Fin.val h2)
    · intro j₁ j₂ heq
      have h1 : appendFin h f g ⟨r₀ + j₁.1, by omega⟩ = appendFin h f g ⟨r₀ + j₂.1, by omega⟩ := by
        have hn1 : ¬(r₀ + j₁.1 < r₀) := by omega
        have hn2 : ¬(r₀ + j₂.1 < r₀) := by omega
        simpa [appendFin, hn1, hn2] using heq
      have h2 := hinj h1
      have hval : r₀ + j₁.1 = r₀ + j₂.1 := congrArg Fin.val h2
      exact Fin.ext (by omega)
    · intro i j heq
      have h1 : appendFin h f g ⟨i.1, by omega⟩ = appendFin h f g ⟨r₀ + j.1, by omega⟩ := by
        have hn : ¬(r₀ + j.1 < r₀) := by omega
        simpa [appendFin, i.2, hn] using heq
      have h2 := congrArg Fin.val (hinj h1)
      dsimp at h2
      omega
  · rintro ⟨hf, hg, hdisj⟩ k₁ k₂ heq
    dsimp [appendFin] at heq
    by_cases h1 : k₁.1 < r₀ <;> by_cases h2 : k₂.1 < r₀ <;>
      simp only [h1, h2, ↓reduceDIte] at heq
    · have hval : k₁.1 = k₂.1 := congrArg (fun x : Fin r₀ => x.1) (hf heq)
      exact Fin.ext hval
    · exact False.elim (hdisj ⟨k₁.1, h1⟩ ⟨k₂.1 - r₀, by omega⟩ heq)
    · exact False.elim (hdisj ⟨k₂.1, h2⟩ ⟨k₁.1 - r₀, by omega⟩ heq.symm)
    · have hval : k₁.1 - r₀ = k₂.1 - r₀ := congrArg Fin.val (hg heq)
      exact Fin.ext (by omega)

lemma prod_appendFin {α : Type*} {r₀ t q : ℕ} (h : r₀ + t = q)
    (f : Fin r₀ → α) (g : Fin t → α) (φ : α → ℝ) :
    ∏ k : Fin q, φ (appendFin h f g k) = (∏ i : Fin r₀, φ (f i)) * (∏ j : Fin t, φ (g j)) := by
  let e : Fin r₀ ⊕ Fin t ≃ Fin q :=
    { toFun := fun s => match s with
        | Sum.inl i => ⟨i.1, by omega⟩
        | Sum.inr j => ⟨r₀ + j.1, by omega⟩
      invFun := fun k => if hk : k.1 < r₀ then Sum.inl ⟨k.1, hk⟩ else Sum.inr ⟨k.1 - r₀, by omega⟩
      left_inv := fun s => by
        cases s with
        | inl i => simp [i.2]
        | inr j =>
          have hn : ¬(r₀ + j.1 < r₀) := by omega
          simp [hn]
      right_inv := fun k => by
        dsimp
        split_ifs with hk
        · rfl
        · ext; dsimp; omega }
  rw [← Fintype.prod_equiv e (fun s => φ (appendFin h f g (e s))) (fun k => φ (appendFin h f g k))
    (fun _ => rfl), Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp [e, appendFin, i.2]
  · refine Finset.prod_congr rfl fun j _ => ?_
    have hn : ¬(r₀ + j.1 < r₀) := by omega
    simp [e, appendFin, hn]

/-- Number of injective `k`-tuples into a finite set `A` equals `|A|.descFactorial k`. -/
lemma card_injective_fin_maps_into {α : Type*} [Fintype α] [DecidableEq α]
    (k : ℕ) (A : Finset α) :
    (Finset.univ.filter (fun f : Fin k → α => Function.Injective f ∧ ∀ i, f i ∈ A)).card =
      A.card.descFactorial k := by
  induction k with
  | zero =>
    have hcard :
        (Finset.univ.filter (fun f : Fin 0 → α => Function.Injective f ∧ ∀ i, f i ∈ A)).card =
          1 := by
      have huniv : Finset.univ.filter
          (fun f : Fin 0 → α => Function.Injective f ∧ ∀ i, f i ∈ A) = Finset.univ := by
        ext f
        simp [Function.Injective]
      rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]
    simpa using hcard
  | succ k ih =>
    let S_next := Finset.univ.filter
      (fun f : Fin (k + 1) → α => Function.Injective f ∧ ∀ i, f i ∈ A)
    let S_prev := Finset.univ.filter
      (fun g : Fin k → α => Function.Injective g ∧ ∀ i, g i ∈ A)
    let extMap : (g : Fin k → α) → α → (Fin (k + 1) → α) :=
      fun g a i => if hi : i.1 < k then g ⟨i.1, hi⟩ else a
    let T := S_prev.sigma (fun g => A \ Finset.univ.image g)
    have hbij : S_next.card = T.card := by
      symm
      refine Finset.card_bij (fun p _ => extMap p.1 p.2) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_sigma.mp hp with ⟨hg, ha⟩
        rcases (Finset.mem_filter.mp hg).2 with ⟨hginj, hgA⟩
        rcases Finset.mem_sdiff.mp ha with ⟨haA, haNot⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · intro i₁ i₂ heq
          dsimp [extMap] at heq
          by_cases h1 : i₁.1 < k <;> by_cases h2 : i₂.1 < k <;>
            simp only [h1, h2, ↓reduceDIte] at heq
          · have hval : i₁.1 = i₂.1 := congrArg (fun x : Fin k => x.1) (hginj heq)
            exact Fin.ext hval
          · exfalso
            exact haNot (Finset.mem_image.mpr ⟨⟨i₁.1, h1⟩, Finset.mem_univ _, heq⟩)
          · exfalso
            exact haNot (Finset.mem_image.mpr ⟨⟨i₂.1, h2⟩, Finset.mem_univ _, heq.symm⟩)
          · exact Fin.ext (by omega)
        · intro i
          dsimp [extMap]
          split_ifs with hi
          · exact hgA ⟨i.1, hi⟩
          · exact haA
      · intro p₁ _ p₂ _ heq
        have h1 : p₁.1 = p₂.1 := by
          funext i
          have := congrFun heq ⟨i.1, by omega⟩
          simpa [extMap, i.2] using this
        have h2 : p₁.2 = p₂.2 := by
          have := congrFun heq ⟨k, by omega⟩
          simpa [extMap] using this
        exact Sigma.ext h1 (heq_of_eq h2)
      · intro f hf
        rcases (Finset.mem_filter.mp hf).2 with ⟨hfinj, hfA⟩
        let g : Fin k → α := fun i => f ⟨i.1, by omega⟩
        let a : α := f ⟨k, by omega⟩
        refine ⟨⟨g, a⟩, ?_, ?_⟩
        · refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun i => hfA ⟨i.1, by omega⟩⟩
            intro i₁ i₂ heq
            have := congrArg Fin.val (hfinj heq)
            exact Fin.ext this
          · refine Finset.mem_sdiff.mpr ⟨hfA ⟨k, by omega⟩, ?_⟩
            intro hmem
            rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
            have hval := congrArg Fin.val (hfinj hi)
            dsimp at hval
            omega
        · funext i
          dsimp [extMap, g, a]
          split_ifs with hi
          · rfl
          · congr 1
            ext
            dsimp
            omega
    rw [hbij, Finset.card_sigma]
    have hfiber : ∀ g ∈ S_prev, (A \ Finset.univ.image g).card = A.card - k := by
      intro g hg
      rcases (Finset.mem_filter.mp hg).2 with ⟨hginj, hgA⟩
      have hsub : Finset.univ.image g ⊆ A := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        exact hgA i
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_image_of_injective _ hginj,
        Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, ih,
      Nat.descFactorial_succ, mul_comm]

/-- Sum of `∏_k u(f k)` over all tuples with `f i = f j` (`i ≠ j`) is at most
`c * (∑ x, u x)^(q - 1)` when `0 ≤ u x ≤ c` and `2 ≤ q`. -/
private lemma sum_eq_coord_prod_le {α : Type*} [Fintype α] [DecidableEq α]
    {q : ℕ} (hq : 2 ≤ q) {u : α → ℝ} {c : ℝ}
    (hu : ∀ x, 0 ≤ u x) (huc : ∀ x, u x ≤ c) {i j : Fin q} (hij : i ≠ j) :
    ∑ f ∈ Finset.univ.filter (fun f : Fin q → α => f i = f j), ∏ k : Fin q, u (f k) ≤
      c * (∑ x : α, u x) ^ (q - 1) := by
  classical
  let rest : Finset (Fin q) := (Finset.univ.erase i).erase j
  have hrest_card : rest.card = q - 2 := by
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
    omega
  let e : (α × (rest → α)) ≃ {f : Fin q → α // f i = f j} :=
    { toFun := fun p =>
        ⟨fun k => if hk : k ∈ rest then p.2 ⟨k, hk⟩ else p.1, by
          have hi : i ∉ rest := by simp [rest]
          have hj : j ∉ rest := by simp [rest]
          simp [hi, hj]⟩
      invFun := fun f => (f.1 i, fun k => f.1 k.1)
      left_inv := fun p => by
        ext
        · have hi : i ∉ rest := by simp [rest]
          simp [hi]
        · rename_i k
          simp [k.2]
      right_inv := fun f => by
        apply Subtype.ext
        funext k
        dsimp
        split_ifs with hk
        · rfl
        · have hkj : k = j ∨ k = i := by
            simp only [rest, Finset.mem_erase, Finset.mem_univ, and_true, not_and,
              not_not] at hk
            by_cases h1 : k = j
            · exact Or.inl h1
            · exact Or.inr (hk h1)
          rcases hkj with rfl | rfl
          · exact f.2
          · rfl }
  have hlhs :
      ∑ f ∈ Finset.univ.filter (fun f : Fin q → α => f i = f j), ∏ k : Fin q, u (f k) =
        ∑ p : α × (rest → α), (u p.1 * u p.1) * ∏ k : rest, u (p.2 k) := by
    rw [Finset.sum_subtype (Finset.univ.filter (fun f : Fin q → α => f i = f j))
      (p := fun f : Fin q → α => f i = f j) (fun _ => by simp)]
    rw [← Fintype.sum_equiv e (fun p => ∏ k : Fin q, u ((e p).1 k))
      (fun f => ∏ k : Fin q, u (f.1 k)) (fun _ => rfl)]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
    have hi_not : i ∉ rest := by simp [rest]
    have hj_not : j ∉ rest := by simp [rest]
    have h1 : (e p).1 i = p.1 := by simp [e, hi_not]
    have h2 : (e p).1 j = p.1 := by simp [e, hj_not]
    rw [h1, h2, ← mul_assoc]
    congr 1
    change ∏ k ∈ rest, u ((e p).1 k) = ∏ k : rest, u (p.2 k)
    rw [← Finset.prod_coe_sort rest (fun k => u ((e p).1 k))]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp [e, k.2]
  rw [hlhs, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  have hprod_rest : ∑ g : rest → α, ∏ k : rest, u (g k) = (∑ x : α, u x) ^ (q - 2) := by
    rw [← Fintype.prod_sum (fun (_ : rest) (x : α) => u x), Finset.prod_const, Finset.card_univ,
      Fintype.card_coe, hrest_card]
  rw [hprod_rest]
  have hsq : ∑ x : α, u x * u x ≤ c * ∑ x : α, u x := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (huc x) (hu x)
  have hpow_nn : 0 ≤ (∑ x : α, u x) ^ (q - 2) := pow_nonneg (Finset.sum_nonneg fun x _ => hu x) _
  calc (∑ x : α, u x * u x) * (∑ x : α, u x) ^ (q - 2)
      ≤ (c * ∑ x : α, u x) * (∑ x : α, u x) ^ (q - 2) := mul_le_mul_of_nonneg_right hsq hpow_nn
    _ = c * ((∑ x : α, u x) ^ 1 * (∑ x : α, u x) ^ (q - 2)) := by ring
    _ = c * (∑ x : α, u x) ^ (q - 1) := by
        rw [← pow_add, show 1 + (q - 2) = q - 1 by omega]

/-- Upper bound on the product mass of non-injective `q`-tuples (`powers.tex`, §5.1). -/
lemma sum_noninjective_prod_le {α : Type*} [Fintype α] [DecidableEq α]
    {q : ℕ} (hq : 2 ≤ q) {u : α → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hu : ∀ x, 0 ≤ u x) (huc : ∀ x, u x ≤ c) :
    ∑ f ∈ Finset.univ.filter (fun f : Fin q → α => ¬ Function.Injective f),
        ∏ k : Fin q, u (f k) ≤
      ((q : ℝ) ^ 2) * c * (∑ x : α, u x) ^ (q - 1) := by
  classical
  let P : Finset (Fin q × Fin q) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  have hcover :
      ∑ f ∈ Finset.univ.filter (fun f : Fin q → α => ¬ Function.Injective f),
          ∏ k : Fin q, u (f k) ≤
        ∑ p ∈ P, ∑ f ∈ Finset.univ.filter (fun f : Fin q → α => f p.1 = f p.2),
          ∏ k : Fin q, u (f k) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun f _ => ?_
    have hprod_nn : 0 ≤ ∏ k : Fin q, u (f k) := Finset.prod_nonneg fun k _ => hu (f k)
    by_cases hinj : Function.Injective f
    · simp only [hinj, not_true_eq_false, ↓reduceIte]
      exact Finset.sum_nonneg fun p _ => by split_ifs <;> [exact hprod_nn; exact le_rfl]
    · simp only [hinj, not_false_eq_true, ↓reduceIte]
      have hex : ∃ p ∈ P, f p.1 = f p.2 := by
        unfold Function.Injective at hinj
        push Not at hinj
        rcases hinj with ⟨i, j, heq, hne⟩
        exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, heq⟩
      rcases hex with ⟨p₀, hp₀, heq₀⟩
      calc ∏ k : Fin q, u (f k)
          = (if f p₀.1 = f p₀.2 then ∏ k : Fin q, u (f k) else 0) := by simp [heq₀]
        _ ≤ ∑ p ∈ P, (if f p.1 = f p.2 then ∏ k : Fin q, u (f k) else 0) :=
            Finset.single_le_sum
              (f := fun p : Fin q × Fin q => if f p.1 = f p.2 then ∏ k : Fin q, u (f k) else 0)
              (fun p _ => by split_ifs <;> [exact hprod_nn; exact le_rfl]) hp₀
  have hsum_le :
      ∑ p ∈ P, ∑ f ∈ Finset.univ.filter (fun f : Fin q → α => f p.1 = f p.2),
          ∏ k : Fin q, u (f k) ≤
        (P.card : ℝ) * (c * (∑ x : α, u x) ^ (q - 1)) := by
    calc ∑ p ∈ P, ∑ f ∈ Finset.univ.filter (fun f : Fin q → α => f p.1 = f p.2),
            ∏ k : Fin q, u (f k)
        ≤ ∑ _p ∈ P, (c * (∑ x : α, u x) ^ (q - 1)) :=
          Finset.sum_le_sum fun p hp =>
            sum_eq_coord_prod_le hq hu huc (Finset.mem_filter.mp hp).2
      _ = (P.card : ℝ) * (c * (∑ x : α, u x) ^ (q - 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hPcard : (P.card : ℝ) ≤ (q : ℝ) ^ 2 := by
    have hnat : P.card ≤ q * q := by
      calc P.card ≤ (Finset.univ : Finset (Fin q × Fin q)).card := Finset.card_le_univ P
        _ = q * q := by simp
    have hcast : (P.card : ℝ) ≤ ((q * q : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hcast
    linarith [sq (q : ℝ)]
  have hfac_nn : 0 ≤ c * (∑ x : α, u x) ^ (q - 1) :=
    mul_nonneg hc (pow_nonneg (Finset.sum_nonneg fun x _ => hu x) _)
  calc ∑ f ∈ Finset.univ.filter (fun f : Fin q → α => ¬ Function.Injective f),
          ∏ k : Fin q, u (f k)
      ≤ (P.card : ℝ) * (c * (∑ x : α, u x) ^ (q - 1)) := le_trans hcover hsum_le
    _ ≤ (q : ℝ) ^ 2 * (c * (∑ x : α, u x) ^ (q - 1)) :=
        mul_le_mul_of_nonneg_right hPcard hfac_nn
    _ = ((q : ℝ) ^ 2) * c * (∑ x : α, u x) ^ (q - 1) := by ring

/-- Lower bound on the product mass of injective `q`-tuples when total mass is `≥ η`
and every atom is `≤ c` with `q^2 c ≤ η / 2` (`powers.tex`, §5.1). -/
lemma sum_injective_prod_ge {α : Type*} [Fintype α] [DecidableEq α]
    {q : ℕ} (hq : 2 ≤ q) {u : α → ℝ} {η c : ℝ}
    (hη : 0 < η) (hc : 0 ≤ c) (hu : ∀ x, 0 ≤ u x) (huc : ∀ x, u x ≤ c)
    (hsum : η ≤ ∑ x : α, u x) (hsmall : ((q : ℝ) ^ 2) * c ≤ η / 2) :
    η ^ q / 2 ≤
      ∑ f ∈ Finset.univ.filter (fun f : Fin q → α => Function.Injective f),
        ∏ k : Fin q, u (f k) := by
  classical
  have htot :
      (∑ f ∈ Finset.univ.filter (fun f : Fin q → α => Function.Injective f),
          ∏ k : Fin q, u (f k)) +
        (∑ f ∈ Finset.univ.filter (fun f : Fin q → α => ¬ Function.Injective f),
          ∏ k : Fin q, u (f k)) =
        (∑ x : α, u x) ^ q := by
    rw [Finset.sum_filter_add_sum_filter_not, ← Fintype.prod_sum (fun (_ : Fin q) (x : α) => u x),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hnoninj := sum_noninjective_prod_le hq hc hu huc
  set S : ℝ := ∑ x : α, u x
  have hS_nn : 0 ≤ S := le_trans (le_of_lt hη) hsum
  have hSq : S ^ q = S * S ^ (q - 1) := by
    rw [← pow_succ', show q - 1 + 1 = q by omega]
  have hpow_ge : η ^ (q - 1) ≤ S ^ (q - 1) := pow_le_pow_left₀ (le_of_lt hη) hsum (q - 1)
  have hdiff_ge : η / 2 ≤ S - (q : ℝ) ^ 2 * c := by linarith
  have hmul_ge : (η / 2) * η ^ (q - 1) ≤ (S - (q : ℝ) ^ 2 * c) * S ^ (q - 1) :=
    mul_le_mul hdiff_ge hpow_ge (pow_nonneg (le_of_lt hη) _) (by linarith)
  have hηq : (η / 2) * η ^ (q - 1) = η ^ q / 2 := by
    rw [div_mul_eq_mul_div, ← pow_succ', show q - 1 + 1 = q by omega]
  linarith

end TupleHelpers

/-! ## §5.1 The Likelihood from Either Side (`eq:either`) -/

section EitherSide

/-- Joint unrestricted marginal law of a single additional branch `(X, v, g, o)`:
`v ~ ν_{b_v}`, and given `v`, `X`, `g`, `o` are independent with laws `P(v, ·)`, `P(v, ·)`,
`L v` (`powers.tex`, Section 5.1). -/
noncomputable def branchJointLaw {n : ℕ} {β : Type*} (H : PrunedHost n) (b_v : Bool)
    (L : Fin n → β → ℝ) (xvgo : Fin n × Fin n × Fin n × β) : ℝ :=
  H.nuClass b_v xvgo.2.1 * H.transP xvgo.2.1 xvgo.1 *
    H.transP xvgo.2.1 xvgo.2.2.1 * L xvgo.2.1 xvgo.2.2.2

lemma branchJointLaw_nonneg {n : ℕ} {β : Type*} (H : PrunedHost n) (b_v : Bool)
    {L : Fin n → β → ℝ} (hL : ∀ v o, 0 ≤ L v o) (xvgo : Fin n × Fin n × Fin n × β) :
    0 ≤ branchJointLaw H b_v L xvgo :=
  mul_nonneg (mul_nonneg (mul_nonneg (H.nuClass_nonneg _ _) (H.transP_nonneg _ _))
    (H.transP_nonneg _ _)) (hL _ _)

lemma branchJointLaw_sum_x {n : ℕ} {β : Type*} (H : PrunedHost n) (b_v : Bool)
    (L : Fin n → β → ℝ) (v g : Fin n) (o : β) :
    ∑ x : Fin n, branchJointLaw H b_v L (x, v, g, o) =
      H.nuClass b_v v * H.transP v g * L v o := by
  unfold branchJointLaw
  have hrew : ∀ x : Fin n,
      H.nuClass b_v v * H.transP v x * H.transP v g * L v o =
        (H.nuClass b_v v * H.transP v g * L v o) * H.transP v x := fun x => by ring
  simp_rw [hrew, ← Finset.mul_sum]
  by_cases hv : 0 < H.degH v
  · rw [(H.transP_isProb_of_degH_pos hv).2, mul_one]
  · have hnu0 : H.nuClass b_v v = 0 := by
      unfold PrunedHost.nuClass PrunedHost.nu
      have hd0 : H.degH v = 0 := by omega
      simp [hd0]
    simp [hnu0]

lemma branchJointLaw_sum_g {n : ℕ} {β : Type*} (H : PrunedHost n) (b_v : Bool)
    (L : Fin n → β → ℝ) (x v : Fin n) (o : β) :
    ∑ g : Fin n, branchJointLaw H b_v L (x, v, g, o) =
      H.nuClass b_v v * H.transP v x * L v o := by
  unfold branchJointLaw
  have hrew : ∀ g : Fin n,
      H.nuClass b_v v * H.transP v x * H.transP v g * L v o =
        (H.nuClass b_v v * H.transP v x * L v o) * H.transP v g := fun g => by ring
  simp_rw [hrew, ← Finset.mul_sum]
  by_cases hv : 0 < H.degH v
  · rw [(H.transP_isProb_of_degH_pos hv).2, mul_one]
  · have hnu0 : H.nuClass b_v v = 0 := by
      unfold PrunedHost.nuClass PrunedHost.nu
      have hd0 : H.degH v = 0 := by omega
      simp [hd0]
    simp [hnu0]

lemma sum_nuClass_transP_L_eq {n : ℕ} {β : Type*} (H : PrunedHost n) (b_v : Bool)
    {L : Fin n → β → ℝ} (hL : ∀ v o, 0 ≤ L v o) (o : β) (u : Fin n) :
    ∑ v : Fin n, H.nuClass b_v v * H.transP v u * L v o =
      H.nuClass (!b_v) u * branchSigma1 H b_v L o * branchLikRatio H b_v L o u := by
  have hrew : ∀ v : Fin n,
      H.nuClass b_v v * H.transP v u * L v o =
        H.nuClass (!b_v) u * (H.transP u v * L v o) := by
    intro v
    have hrev := H.nuClass_mul_transP_symm b_v v u
    calc H.nuClass b_v v * H.transP v u * L v o
        = (H.nuClass (!b_v) u * H.transP u v) * L v o := by rw [hrev]
      _ = H.nuClass (!b_v) u * (H.transP u v * L v o) := by ring
  simp_rw [hrew, ← Finset.mul_sum]
  unfold branchLikRatio
  by_cases hσ : branchSigma1 H b_v L o = 0
  · rw [hσ, mul_zero, zero_mul]
    by_cases hu : H.nuClass (!b_v) u = 0
    · rw [hu, zero_mul]
    · suffices hsum0 : ∑ v : Fin n, H.transP u v * L v o = 0 by rw [hsum0, mul_zero]
      have hu_pos : 0 < H.nuClass (!b_v) u :=
        lt_of_le_of_ne (H.nuClass_nonneg _ _) (Ne.symm hu)
      have hu_side : H.hostG.side u = !b_v := (H.degH_pos_of_nuClass_pos hu_pos).2
      refine Finset.sum_eq_zero fun v _ => ?_
      by_cases hadj : H.subH.Adj u v
      · have hv_side : H.hostG.side v = b_v := by
          have hne := H.hostG.proper (H.subH_le hadj)
          rw [hu_side] at hne
          cases b_v <;> cases hv : H.hostG.side v <;> simp_all
        have hv_deg : 0 < H.degH v := H.degH_pos_of_adj (H.subH.symm.symm _ _ hadj)
        have hv_nu_pos : 0 < H.nuClass b_v v := by
          unfold PrunedHost.nuClass PrunedHost.nu
          simp only [hv_side, ↓reduceIte]
          exact div_pos (Nat.cast_pos.mpr hv_deg) (Nat.cast_pos.mpr H.edgeCountH_pos)
        have hzero : H.nuClass b_v v * L v o = 0 := by
          have hle : H.nuClass b_v v * L v o ≤ branchSigma1 H b_v L o :=
            Finset.single_le_sum (fun w _ => mul_nonneg (H.nuClass_nonneg b_v w) (hL w o))
              (Finset.mem_univ v)
          have hge : 0 ≤ H.nuClass b_v v * L v o := mul_nonneg (le_of_lt hv_nu_pos) (hL v o)
          linarith
        rcases mul_eq_zero.mp hzero with hnu0 | hL0
        · exact False.elim (ne_of_gt hv_nu_pos hnu0)
        · rw [hL0, mul_zero]
      · have hp0 : H.transP u v = 0 := by classical simp [PrunedHost.transP, hadj]
        rw [hp0, zero_mul]
  · rw [mul_assoc, mul_div_cancel₀ _ hσ]

/-- Core order-`q` posterior expectation bound (`powers.tex`, Lemma 5 / §5.1):
if `Y_dst` is a fresh `H.transP` step from `X_src` given `(X_src, Z)`, then on the retained
part of any event `F` where conditional event mass is `≥ η` and every conditional `X_src`-atom
is `≤ c` with `q^2 c ≤ η / 2`, we have `E[(n θ(Z, Y_dst))^{q - 1} / Δ(Y_dst) ; F ∧ Ret] ≤ 4 / (η^q c_lo^q)`. -/
theorem order_q_posterior_expect_bound {Ω β : Type*} [Fintype Ω] [Fintype β]
    {n q : ℕ} (H : PrunedHost n) (S : ScoreSystem H q)
    {p : Ω → ℝ} (hp : IsProb p)
    (Z : Ω → β) (X_src Y_dst : Ω → Fin n)
    (hstep : ∀ x z y,
      marginal p (fun a => ((X_src a, Z a), Y_dst a)) ((x, z), y) =
        marginal p (fun a => (X_src a, Z a)) (x, z) * H.transP x y)
    (F : Ω → Prop) {η c : ℝ} (hη : 0 < η) (hc : 0 ≤ c)
    (hsmall : ((q : ℝ) ^ 2) * c ≤ η / 2) :
    let θ : β → Fin n → ℝ := fun z y => condProb p (fun a => Y_dst a = y) Z z
    let Ret : β → Fin n → Prop := fun z y =>
      η ≤ condProb p F (fun a => (Z a, Y_dst a)) (z, y) ∧
        maxCondAtom p F X_src (fun a => (Z a, Y_dst a)) (z, y) ≤ c
    expect (restrict p (fun a => F a ∧ Ret (Z a) (Y_dst a)))
      (fun a => ((n : ℝ) * θ (Z a) (Y_dst a)) ^ (q - 1) / S.DeltaScore (Y_dst a)) ≤
      4 / (η ^ q * H.c_lo ^ q) := by
  classical
  intro θ Ret
  have hq2 : 2 ≤ q := S.q_ge_two
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr H.n_pos
  have hd_pos : 0 < H.d := H.d_pos
  have hcl_pos : 0 < H.c_lo := H.c_lo_pos
  -- Step 1: bound expectation on `F ∧ Ret` by marginal expectation over `(z, b)` with `Ret z b`.
  have hstep1 :
      expect (restrict p (fun a => F a ∧ Ret (Z a) (Y_dst a)))
        (fun a => ((n : ℝ) * θ (Z a) (Y_dst a)) ^ (q - 1) / S.DeltaScore (Y_dst a)) ≤
      ∑ z : β, marginal p Z z *
        ∑ b ∈ Finset.univ.filter (fun b : Fin n => Ret z b),
          θ z b * (((n : ℝ) * θ z b) ^ (q - 1) / S.DeltaScore b) := by
    have hcomp :
        expect (restrict p (fun a => F a ∧ Ret (Z a) (Y_dst a)))
          (fun a => ((n : ℝ) * θ (Z a) (Y_dst a)) ^ (q - 1) / S.DeltaScore (Y_dst a)) ≤
        expect p (fun a =>
          if Ret (Z a) (Y_dst a) then
            ((n : ℝ) * θ (Z a) (Y_dst a)) ^ (q - 1) / S.DeltaScore (Y_dst a)
          else 0) := by
      unfold expect restrict
      refine Finset.sum_le_sum fun a _ => ?_
      have hterm_nn : 0 ≤ ((n : ℝ) * θ (Z a) (Y_dst a)) ^ (q - 1) / S.DeltaScore (Y_dst a) :=
        div_nonneg (pow_nonneg (mul_nonneg (le_of_lt hn_pos) (condProb_nonneg hp.1 _ _ _)) _)
          (le_of_lt (S.DeltaScore_pos _))
      by_cases hR : Ret (Z a) (Y_dst a)
      · by_cases hF : F a
        · simp [hF, hR]
        · simp [hF, hR, mul_nonneg (hp.1 a) hterm_nn]
      · simp [hR]
    refine le_trans hcomp ?_
    rw [expect_comp_eq_expect_marginal p (fun a => (Z a, Y_dst a))
      (fun zb => if Ret zb.1 zb.2 then ((n : ℝ) * θ zb.1 zb.2) ^ (q - 1) / S.DeltaScore zb.2 else 0)]
    unfold expect
    rw [Fintype.sum_prod_type]
    refine le_of_eq (Finset.sum_congr rfl fun z _ => ?_)
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hmarg_eq : marginal p (fun a => (Z a, Y_dst a)) (z, b) = marginal p Z z * θ z b := by
      dsimp only [θ]
      rw [marginal_mul_condProb hp.1]
      unfold marginal prob
      refine Finset.sum_congr rfl fun a _ => ?_
      have hiff : (Z a, Y_dst a) = (z, b) ↔ Y_dst a = b ∧ Z a = z := by
        rw [Prod.mk.injEq, and_comm]
      by_cases h1 : (Z a, Y_dst a) = (z, b)
      · simp [hiff.mp h1]
      · simp [h1, mt hiff.mpr h1]
    rw [hmarg_eq]
    by_cases hR : Ret z b <;> simp [hR, mul_assoc]
  -- Step 2: for each fixed `z : β` with `marginal p Z z > 0`, bound the inner sum over `b`.
  have hinner : ∀ z : β, 0 < marginal p Z z →
      ∑ b ∈ Finset.univ.filter (fun b : Fin n => Ret z b),
          θ z b * (((n : ℝ) * θ z b) ^ (q - 1) / S.DeltaScore b) ≤
        4 / (η ^ q * H.c_lo ^ q) := by
    intro z hz_pos
    let π : Fin n → ℝ := fun x => marginal p (fun a => (X_src a, Z a)) (x, z) / marginal p Z z
    have hπ_nn : ∀ x, 0 ≤ π x := fun x =>
      div_nonneg (marginal_nonneg hp.1 _ _) (le_of_lt hz_pos)
    have hπ_sum : ∑ x : Fin n, π x = 1 := by
      dsimp only [π]
      rw [← Finset.sum_div]
      have hnum : ∑ x : Fin n, marginal p (fun a => (X_src a, Z a)) (x, z) = marginal p Z z := by
        unfold marginal
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases hza : Z a = z
        · simp [hza]
        · simp [hza]
      rw [hnum, div_self (ne_of_gt hz_pos)]
    have hθ_u_le : ∀ b x,
        θ z b * condAtom p F X_src (fun a => (Z a, Y_dst a)) (z, b) x ≤ π x * H.transP x b := by
      intro b x
      have hmul :
          marginal p Z z * (θ z b * condAtom p F X_src (fun a => (Z a, Y_dst a)) (z, b) x) ≤
            marginal p Z z * (π x * H.transP x b) := by
        have hlhs :
            marginal p Z z * (θ z b * condAtom p F X_src (fun a => (Z a, Y_dst a)) (z, b) x) =
              prob p (fun a => (F a ∧ X_src a = x) ∧ (Z a, Y_dst a) = (z, b)) := by
          have hmarg_eq : marginal p (fun a => (Z a, Y_dst a)) (z, b) = marginal p Z z * θ z b := by
            dsimp only [θ]
            rw [marginal_mul_condProb hp.1]
            unfold marginal prob
            refine Finset.sum_congr rfl fun a _ => ?_
            have hiff : (Z a, Y_dst a) = (z, b) ↔ Y_dst a = b ∧ Z a = z := by
              rw [Prod.mk.injEq, and_comm]
            by_cases h1 : (Z a, Y_dst a) = (z, b)
            · simp [hiff.mp h1]
            · simp [h1, mt hiff.mpr h1]
          rw [← mul_assoc, ← hmarg_eq]
          exact marginal_mul_condProb hp.1 _ _ _
        have hrhs :
            marginal p Z z * (π x * H.transP x b) =
              marginal p (fun a => ((X_src a, Z a), Y_dst a)) ((x, z), b) := by
          rw [hstep x z b, ← mul_assoc]
          dsimp only [π]
          rw [mul_div_cancel₀ _ (ne_of_gt hz_pos)]
        rw [hlhs, hrhs, marginal_eq_prob]
        exact prob_mono hp.1 fun a ⟨⟨_, hx⟩, hzb⟩ => by
          rcases Prod.mk.inj hzb with ⟨hz', hy'⟩
          simp [hx, hz', hy']
      exact le_of_mul_le_mul_left hmul hz_pos
    let Bset : Finset (Fin n) := Finset.univ.filter (fun b : Fin n => Ret z b)
    have hstep_b : ∀ b ∈ Bset,
        (η ^ q / 2) * (θ z b ^ q / S.DeltaScore b) ≤
          (1 / (H.c_lo * H.d)) ^ q *
            ∑ f ∈ Finset.univ.filter (fun f : Fin q → Fin n => Function.Injective f),
              (∏ k : Fin q, π (f k)) *
                (if b ∈ commonNbrs H.hostG.graph f then 1 / S.DeltaScore b else 0) := by
      intro b hb
      have hRet : Ret z b := (Finset.mem_filter.mp hb).2
      let u : Fin n → ℝ := fun x => condAtom p F X_src (fun a => (Z a, Y_dst a)) (z, b) x
      have hu_nn : ∀ x, 0 ≤ u x := fun x => condProb_nonneg hp.1 _ _ _
      have hu_le : ∀ x, u x ≤ c := fun x => le_trans (condAtom_le_maxCondAtom _ _ _ _ _ _) hRet.2
      have hu_sum : η ≤ ∑ x : Fin n, u x := by
        rw [sum_condAtom_eq_condProb]
        exact hRet.1
      have hinj_ge := sum_injective_prod_ge hq2 hη hc hu_nn hu_le hu_sum hsmall
      have hθ_nn : 0 ≤ θ z b := condProb_nonneg hp.1 _ _ _
      have hD_pos : 0 < S.DeltaScore b := S.DeltaScore_pos b
      calc (η ^ q / 2) * (θ z b ^ q / S.DeltaScore b)
          ≤ (∑ f ∈ Finset.univ.filter (fun f : Fin q → Fin n => Function.Injective f),
                ∏ k : Fin q, u (f k)) * (θ z b ^ q / S.DeltaScore b) :=
            mul_le_mul_of_nonneg_right hinj_ge
              (div_nonneg (pow_nonneg hθ_nn q) (le_of_lt hD_pos))
        _ = ∑ f ∈ Finset.univ.filter (fun f : Fin q → Fin n => Function.Injective f),
              (∏ k : Fin q, (θ z b * u (f k))) / S.DeltaScore b := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun f _ => ?_
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            ring
        _ ≤ ∑ f ∈ Finset.univ.filter (fun f : Fin q → Fin n => Function.Injective f),
              (∏ k : Fin q, (π (f k) * H.transP (f k) b)) / S.DeltaScore b := by
            refine Finset.sum_le_sum fun f _ => div_le_div_of_nonneg_right ?_ (le_of_lt hD_pos)
            exact prod_le_prod_of_nonneg (fun k _ => mul_nonneg hθ_nn (hu_nn (f k)))
              (fun k _ => hθ_u_le b (f k))
        _ ≤ ∑ f ∈ Finset.univ.filter (fun f : Fin q → Fin n => Function.Injective f),
              (1 / (H.c_lo * H.d)) ^ q *
                ((∏ k : Fin q, π (f k)) *
                  (if b ∈ commonNbrs H.hostG.graph f then 1 / S.DeltaScore b else 0)) := by
            refine Finset.sum_le_sum fun f _ => ?_
            by_cases hall : ∀ k : Fin q, H.subH.Adj (f k) b
            · have hmem : b ∈ commonNbrs H.hostG.graph f := by
                unfold commonNbrs
                exact Finset.mem_filter.mpr
                  ⟨Finset.mem_univ b, fun k => H.subH_le (H.subH.symm.symm _ _ (hall k))⟩
              simp only [hmem, ↓reduceIte]
              have hP_le : ∀ k : Fin q, H.transP (f k) b ≤ 1 / (H.c_lo * H.d) := by
                intro k
                have hadj := hall k
                have hdeg_pos : 0 < H.degH (f k) := H.degH_pos_of_adj hadj
                have hdeg_lo : H.c_lo * H.d ≤ (H.degH (f k) : ℝ) := (H.degH_bounds (f k) hdeg_pos).1
                unfold PrunedHost.transP
                simp only [hadj, ↓reduceIte]
                exact one_div_le_one_div_of_le (mul_pos hcl_pos hd_pos) hdeg_lo
              have hprod_le :
                  ∏ k : Fin q, (π (f k) * H.transP (f k) b) ≤
                    (1 / (H.c_lo * H.d)) ^ q * ∏ k : Fin q, π (f k) := by
                rw [Finset.prod_mul_distrib, mul_comm]
                refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun k _ => hπ_nn (f k))
                calc ∏ k : Fin q, H.transP (f k) b
                    ≤ ∏ _k : Fin q, (1 / (H.c_lo * H.d)) :=
                      prod_le_prod_of_nonneg (fun k _ => H.transP_nonneg _ _) (fun k _ => hP_le k)
                  _ = (1 / (H.c_lo * H.d)) ^ q := by
                      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
              calc (∏ k : Fin q, (π (f k) * H.transP (f k) b)) / S.DeltaScore b
                  ≤ ((1 / (H.c_lo * H.d)) ^ q * ∏ k : Fin q, π (f k)) / S.DeltaScore b :=
                    div_le_div_of_nonneg_right hprod_le (le_of_lt hD_pos)
                _ = (1 / (H.c_lo * H.d)) ^ q * ((∏ k : Fin q, π (f k)) * (1 / S.DeltaScore b)) := by
                    ring
            · push Not at hall
              rcases hall with ⟨k₀, hk₀⟩
              have hP0 : H.transP (f k₀) b = 0 := by simp [PrunedHost.transP, hk₀]
              have hprod0 : ∏ k : Fin q, (π (f k) * H.transP (f k) b) = 0 :=
                Finset.prod_eq_zero (Finset.mem_univ k₀) (by rw [hP0, mul_zero])
              rw [hprod0, zero_div]
              have h1 : 0 ≤ (1 / (H.c_lo * H.d)) ^ q := by positivity
              have h2 : 0 ≤ ∏ k : Fin q, π (f k) := Finset.prod_nonneg fun k _ => hπ_nn (f k)
              have h3 : 0 ≤ (if b ∈ commonNbrs H.hostG.graph f then 1 / S.DeltaScore b else 0) := by
                split_ifs
                · positivity
                · exact le_rfl
              exact mul_nonneg h1 (mul_nonneg h2 h3)
        _ = (1 / (H.c_lo * H.d)) ^ q *
              ∑ f ∈ Finset.univ.filter (fun f : Fin q → Fin n => Function.Injective f),
                (∏ k : Fin q, π (f k)) *
                  (if b ∈ commonNbrs H.hostG.graph f then 1 / S.DeltaScore b else 0) := by
            rw [← Finset.mul_sum]
    have hsum_b :
        (η ^ q / 2) * ∑ b ∈ Bset, θ z b ^ q / S.DeltaScore b ≤
          2 * (H.c_lo ^ q)⁻¹ * (n : ℝ) ^ (1 - (q : ℤ)) := by
      rw [Finset.mul_sum]
      calc ∑ b ∈ Bset, (η ^ q / 2) * (θ z b ^ q / S.DeltaScore b)
          ≤ ∑ b ∈ Bset,
              (1 / (H.c_lo * H.d)) ^ q *
                ∑ f ∈ Finset.univ.filter (fun f : Fin q → Fin n => Function.Injective f),
                  (∏ k : Fin q, π (f k)) *
                    (if b ∈ commonNbrs H.hostG.graph f then 1 / S.DeltaScore b else 0) :=
            Finset.sum_le_sum hstep_b
        _ = (1 / (H.c_lo * H.d)) ^ q *
              ∑ f ∈ Finset.univ.filter (fun f : Fin q → Fin n => Function.Injective f),
                (∏ k : Fin q, π (f k)) *
                  ∑ b ∈ Bset, (if b ∈ commonNbrs H.hostG.graph f then 1 / S.DeltaScore b else 0) := by
            rw [← Finset.mul_sum, Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl fun f _ => ?_
            rw [← Finset.mul_sum]
        _ ≤ (1 / (H.c_lo * H.d)) ^ q *
              ∑ f ∈ Finset.univ.filter (fun f : Fin q → Fin n => Function.Injective f),
                (∏ k : Fin q, π (f k)) * (2 * (n : ℝ) * H.p ^ q) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f hf => ?_) (by positivity)
            refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun k _ => hπ_nn (f k))
            have hle_univ :
                ∑ b ∈ Bset, (if b ∈ commonNbrs H.hostG.graph f then 1 / S.DeltaScore b else 0) ≤
                  ∑ b ∈ commonNbrs H.hostG.graph f, 1 / S.DeltaScore b := by
              rw [← Finset.sum_filter]
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_
                (fun b _ _ => div_nonneg zero_le_one (le_of_lt (S.DeltaScore_pos b)))
              intro b hb
              exact (Finset.mem_filter.mp hb).2
            exact le_trans hle_univ (S.eq_delta_DScore hq2 le_rfl (Finset.mem_filter.mp hf).2)
        _ ≤ (1 / (H.c_lo * H.d)) ^ q * (1 * (2 * (n : ℝ) * H.p ^ q)) := by
            rw [← Finset.sum_mul]
            have hp_pos : 0 < H.p := H.p_pos
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
            calc ∑ f ∈ Finset.univ.filter (fun f : Fin q → Fin n => Function.Injective f),
                    ∏ k : Fin q, π (f k)
                ≤ ∑ f : Fin q → Fin n, ∏ k : Fin q, π (f k) :=
                  Finset.sum_le_univ_sum_of_nonneg fun f =>
                    Finset.prod_nonneg fun k _ => hπ_nn (f k)
              _ = (∑ x : Fin n, π x) ^ q := by
                  rw [← Fintype.prod_sum (fun (_ : Fin q) (x : Fin n) => π x),
                    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
              _ = 1 := by rw [hπ_sum, one_pow]
        _ = 2 * (H.c_lo ^ q)⁻¹ * (n : ℝ) ^ (1 - (q : ℤ)) := by
            unfold PrunedHost.p
            rw [one_mul, one_div, inv_pow, mul_pow, div_pow, zpow_sub₀ (ne_of_gt hn_pos),
              zpow_one, zpow_natCast]
            have hclq : H.c_lo ^ q ≠ 0 := pow_ne_zero q (ne_of_gt hcl_pos)
            have hdq : H.d ^ q ≠ 0 := pow_ne_zero q (ne_of_gt hd_pos)
            have hnq : (n : ℝ) ^ q ≠ 0 := pow_ne_zero q (ne_of_gt hn_pos)
            field_simp [hclq, hdq, hnq]
    -- Multiply by `n^(q - 1)` and divide by `η^q / 2`.
    have hlhs_rew :
        ∑ b ∈ Bset, θ z b * (((n : ℝ) * θ z b) ^ (q - 1) / S.DeltaScore b) =
          (n : ℝ) ^ (q - 1) * ∑ b ∈ Bset, θ z b ^ q / S.DeltaScore b := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [mul_pow]
      have hpow : θ z b * θ z b ^ (q - 1) = θ z b ^ q := by
        rw [← pow_succ', show q - 1 + 1 = q by omega]
      calc θ z b * ((n : ℝ) ^ (q - 1) * θ z b ^ (q - 1) / S.DeltaScore b)
          = (n : ℝ) ^ (q - 1) * ((θ z b * θ z b ^ (q - 1)) / S.DeltaScore b) := by ring
        _ = (n : ℝ) ^ (q - 1) * (θ z b ^ q / S.DeltaScore b) := by rw [hpow]
    rw [hlhs_rew]
    have hη_half_pos : 0 < η ^ q / 2 := by positivity
    have hmul_le :
        (η ^ q / 2) * ((n : ℝ) ^ (q - 1) * ∑ b ∈ Bset, θ z b ^ q / S.DeltaScore b) ≤
          (η ^ q / 2) * (4 / (η ^ q * H.c_lo ^ q)) := by
      have h1 : (n : ℝ) ^ (q - 1) * (n : ℝ) ^ (1 - (q : ℤ)) = 1 := by
        rw [← zpow_natCast, ← zpow_add₀ (ne_of_gt hn_pos)]
        have hexp : ((q - 1 : ℕ) : ℤ) + (1 - (q : ℤ)) = 0 := by omega
        rw [hexp, zpow_zero]
      calc (η ^ q / 2) * ((n : ℝ) ^ (q - 1) * ∑ b ∈ Bset, θ z b ^ q / S.DeltaScore b)
          = (n : ℝ) ^ (q - 1) * ((η ^ q / 2) * ∑ b ∈ Bset, θ z b ^ q / S.DeltaScore b) := by ring
        _ ≤ (n : ℝ) ^ (q - 1) * (2 * (H.c_lo ^ q)⁻¹ * (n : ℝ) ^ (1 - (q : ℤ))) :=
            mul_le_mul_of_nonneg_left hsum_b (by positivity)
        _ = 2 * (H.c_lo ^ q)⁻¹ * ((n : ℝ) ^ (q - 1) * (n : ℝ) ^ (1 - (q : ℤ))) := by ring
        _ = 2 * (H.c_lo ^ q)⁻¹ := by rw [h1, mul_one]
        _ = (η ^ q / 2) * (4 / (η ^ q * H.c_lo ^ q)) := by
            have hηq : η ^ q ≠ 0 := pow_ne_zero q (ne_of_gt hη)
            have hclq : H.c_lo ^ q ≠ 0 := pow_ne_zero q (ne_of_gt hcl_pos)
            field_simp [hηq, hclq]
            ring
    exact le_of_mul_le_mul_left hmul_le hη_half_pos
  -- Step 3: average over `z : β` against `marginal p Z z`.
  refine le_trans hstep1 ?_
  calc ∑ z : β, marginal p Z z *
          ∑ b ∈ Finset.univ.filter (fun b : Fin n => Ret z b),
            θ z b * (((n : ℝ) * θ z b) ^ (q - 1) / S.DeltaScore b)
      ≤ ∑ z : β, marginal p Z z * (4 / (η ^ q * H.c_lo ^ q)) := by
        refine Finset.sum_le_sum fun z _ => ?_
        rcases eq_or_lt_of_le (marginal_nonneg hp.1 Z z) with hz0 | hz_pos
        · rw [← hz0, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (hinner z hz_pos) (le_of_lt hz_pos)
    _ = (∑ z : β, marginal p Z z) * (4 / (η ^ q * H.c_lo ^ q)) := (Finset.sum_mul _ _ _).symm
    _ = 4 / (η ^ q * H.c_lo ^ q) := by rw [sum_marginal, hp.2, one_mul]

/-- Bayes' rule cancellation on an additional branch (`powers.tex`, §5.1):
when `a_X(v) ≥ c > 0` on an outcome in the support of `p`, the factor `P(v, X) = P(v, g) = 1/d_H(v)`
cancels and yields `r_o(X) ≤ (c_hi / (c_lo * c)) * r_o(g)`. -/
lemma branch_bayes_cancel {Ω β : Type*} [Fintype Ω] [Fintype β]
    {n : ℕ} (H : PrunedHost n) (b_v : Bool) {L : Fin n → β → ℝ}
    (hL : ∀ v, IsProb (L v))
    {p : Ω → ℝ} (hp : IsProb p)
    (X v g : Ω → Fin n) (o : Ω → β)
    (hmarg : marginal p (fun a => (X a, v a, g a, o a)) = branchJointLaw H b_v L)
    {c : ℝ} (hc : 0 < c) {a : Ω} (hpa : 0 < p a)
    (haX : c ≤ condAtom p (fun _ => True) v (fun a => (o a, X a)) (o a, X a) (v a)) :
    branchLikRatio H b_v L (o a) (X a) ≤
      (H.c_hi / (H.c_lo * c)) * branchLikRatio H b_v L (o a) (g a) := by
  classical
  have hjoint_pos : 0 < branchJointLaw H b_v L (X a, v a, g a, o a) := by
    rw [← hmarg, marginal_eq_prob]
    unfold prob
    refine lt_of_lt_of_le hpa ?_
    have hle := Finset.single_le_sum
      (f := fun a' : Ω => if (X a', v a', g a', o a') = (X a, v a, g a, o a) then p a' else 0)
      (fun a' _ => by split_ifs <;> [exact hp.1 a'; exact le_rfl])
      (Finset.mem_univ a)
    simp only [↓reduceIte] at hle
    exact le_trans hle (le_of_eq (Finset.sum_congr rfl fun _ _ => by congr 1))
  -- Extract strict positivity of every factor in `branchJointLaw`.
  unfold branchJointLaw at hjoint_pos
  have hnu_v_nn : 0 ≤ H.nuClass b_v (v a) := H.nuClass_nonneg _ _
  have hPX_nn : 0 ≤ H.transP (v a) (X a) := H.transP_nonneg _ _
  have hPg_nn : 0 ≤ H.transP (v a) (g a) := H.transP_nonneg _ _
  have hL_nn : 0 ≤ L (v a) (o a) := (hL _).1 _
  have hPX_pos : 0 < H.transP (v a) (X a) := by
    by_contra h0
    have heq : H.transP (v a) (X a) = 0 := le_antisymm (not_lt.mp h0) hPX_nn
    rw [heq, mul_zero, zero_mul, zero_mul] at hjoint_pos
    exact lt_irrefl 0 hjoint_pos
  have hPg_pos : 0 < H.transP (v a) (g a) := by
    by_contra h0
    have heq : H.transP (v a) (g a) = 0 := le_antisymm (not_lt.mp h0) hPg_nn
    rw [heq, mul_zero, zero_mul] at hjoint_pos
    exact lt_irrefl 0 hjoint_pos
  have hnu_v_pos : 0 < H.nuClass b_v (v a) := by
    by_contra h0
    have heq : H.nuClass b_v (v a) = 0 := le_antisymm (not_lt.mp h0) hnu_v_nn
    rw [heq, zero_mul, zero_mul, zero_mul] at hjoint_pos
    exact lt_irrefl 0 hjoint_pos
  have hL_pos : 0 < L (v a) (o a) := by
    by_contra h0
    have heq : L (v a) (o a) = 0 := le_antisymm (not_lt.mp h0) hL_nn
    rw [heq, mul_zero] at hjoint_pos
    exact lt_irrefl 0 hjoint_pos
  have hadjX : H.subH.Adj (v a) (X a) := H.adj_of_transP_pos hPX_pos
  have hadjg : H.subH.Adj (v a) (g a) := H.adj_of_transP_pos hPg_pos
  have hP_eq : H.transP (v a) (X a) = H.transP (v a) (g a) := by
    unfold PrunedHost.transP
    simp [hadjX, hadjg]
  have hside_v : H.hostG.side (v a) = b_v := (H.degH_pos_of_nuClass_pos hnu_v_pos).2
  have hside_X : H.hostG.side (X a) = !b_v := by
    have hne := H.hostG.proper (H.subH_le hadjX)
    rw [hside_v] at hne
    cases b_v <;> cases hx : H.hostG.side (X a) <;> simp_all
  have hside_g : H.hostG.side (g a) = !b_v := by
    have hne := H.hostG.proper (H.subH_le hadjg)
    rw [hside_v] at hne
    cases b_v <;> cases hg : H.hostG.side (g a) <;> simp_all
  have hdegX_pos : 0 < H.degH (X a) := H.degH_pos_of_adj (H.subH.symm.symm _ _ hadjX)
  have hdegg_pos : 0 < H.degH (g a) := H.degH_pos_of_adj (H.subH.symm.symm _ _ hadjg)
  have hnuX_pos : 0 < H.nuClass (!b_v) (X a) := by
    unfold PrunedHost.nuClass PrunedHost.nu
    simp only [hside_X, ↓reduceIte]
    exact div_pos (Nat.cast_pos.mpr hdegX_pos) (Nat.cast_pos.mpr H.edgeCountH_pos)
  have hσ_pos : 0 < branchSigma1 H b_v L (o a) := by
    unfold branchSigma1
    exact lt_of_lt_of_le (mul_pos hnu_v_pos hL_pos)
      (Finset.single_le_sum (fun w _ => mul_nonneg (H.nuClass_nonneg b_v w) ((hL w).1 (o a)))
        (Finset.mem_univ (v a)))
  -- Compute exact marginals of `(o, X)`, `(o, g)`, and `(v, o, X)`.
  have hmarg_oX :
      marginal p (fun a' => (o a', X a')) (o a, X a) =
        H.nuClass (!b_v) (X a) * branchSigma1 H b_v L (o a) * branchLikRatio H b_v L (o a) (X a) := by
    have hsum :
        marginal p (fun a' => (o a', X a')) (o a, X a) =
          ∑ v' : Fin n, ∑ g' : Fin n, marginal p (fun a' => (X a', v a', g a', o a')) (X a, v', g', o a) := by
      have hc := marginal_comp_eq_sum p (fun a' => (X a', v a', g a', o a'))
        (fun w => (w.2.2.2, w.1)) (o a, X a)
      dsimp only at hc
      rw [hc, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      trans (∑ v' : Fin n, ∑ x' : Fin n, ∑ g' : Fin n, ∑ o' : β,
        if (o', x') = (o a, X a) then
          marginal p (fun a' => (X a', v a', g a', o a')) (x', v', g', o')
        else 0)
      · rfl
      · refine Finset.sum_congr rfl fun v' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun g' _ => ?_
        rw [Finset.sum_comm]
        have h1 : ∀ o' : β,
            (∑ x' : Fin n, if (o', x') = (o a, X a) then
              marginal p (fun a' => (X a', v a', g a', o a')) (x', v', g', o') else 0) =
            if o' = o a then marginal p (fun a' => (X a', v a', g a', o a')) (X a, v', g', o') else 0 := by
          intro o'
          by_cases ho' : o' = o a
          · subst ho'; simp
          · simp [ho']
        simp_rw [h1]
        simp
    rw [hsum, hmarg]
    simp_rw [branchJointLaw_sum_g]
    exact sum_nuClass_transP_L_eq H b_v (fun w o' => (hL w).1 o') (o a) (X a)
  have hmarg_og :
      marginal p (fun a' => (o a', g a')) (o a, g a) =
        H.nuClass (!b_v) (g a) * branchSigma1 H b_v L (o a) * branchLikRatio H b_v L (o a) (g a) := by
    have hsum :
        marginal p (fun a' => (o a', g a')) (o a, g a) =
          ∑ v' : Fin n, ∑ x' : Fin n, marginal p (fun a' => (X a', v a', g a', o a')) (x', v', g a, o a) := by
      have hc := marginal_comp_eq_sum p (fun a' => (X a', v a', g a', o a'))
        (fun w => (w.2.2.2, w.2.2.1)) (o a, g a)
      dsimp only at hc
      rw [hc, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v' _ => ?_
      refine Finset.sum_congr rfl fun x' _ => ?_
      have h1 : ∀ g' : Fin n,
          (∑ o' : β, if (o', g') = (o a, g a) then
            marginal p (fun a' => (X a', v a', g a', o a')) (x', v', g', o') else 0) =
          if g' = g a then marginal p (fun a' => (X a', v a', g a', o a')) (x', v', g', o a) else 0 := by
        intro g'
        by_cases hg' : g' = g a
        · subst hg'; simp
        · simp [hg']
      simp_rw [h1]
      simp
    rw [hsum, hmarg]
    simp_rw [branchJointLaw_sum_x]
    exact sum_nuClass_transP_L_eq H b_v (fun w o' => (hL w).1 o') (o a) (g a)
  have hprob_v_oX :
      prob p (fun a' => (True ∧ v a' = v a) ∧ (o a', X a') = (o a, X a)) =
        H.nuClass b_v (v a) * H.transP (v a) (X a) * L (v a) (o a) := by
    have hsum :
        prob p (fun a' => (True ∧ v a' = v a) ∧ (o a', X a') = (o a, X a)) =
          ∑ g' : Fin n, marginal p (fun a' => (X a', v a', g a', o a')) (X a, v a, g', o a) := by
      unfold prob marginal
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a' _ => ?_
      by_cases hcond : (True ∧ v a' = v a) ∧ (o a', X a') = (o a, X a)
      · rcases hcond with ⟨⟨_, hv'⟩, hoX⟩
        rcases Prod.mk.inj hoX with ⟨ho', hX'⟩
        simp [hv', ho', hX']
      · simp only [hcond, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun g' _ => ?_
        have hne : (X a', v a', g a', o a') ≠ (X a, v a, g', o a) := by
          intro h; apply hcond
          have h1 := Prod.mk.inj h
          have h2 := Prod.mk.inj h1.2
          have h3 := Prod.mk.inj h2.2
          exact ⟨⟨trivial, h2.1⟩, Prod.ext h3.2 h1.1⟩
        simp [hne]
    rw [hsum, hmarg]
    exact branchJointLaw_sum_g H b_v L (X a) (v a) (o a)
  have hprob_v_og :
      prob p (fun a' => (True ∧ v a' = v a) ∧ (o a', g a') = (o a, g a)) =
        H.nuClass b_v (v a) * H.transP (v a) (g a) * L (v a) (o a) := by
    have hsum :
        prob p (fun a' => (True ∧ v a' = v a) ∧ (o a', g a') = (o a, g a)) =
          ∑ x' : Fin n, marginal p (fun a' => (X a', v a', g a', o a')) (x', v a, g a, o a) := by
      unfold prob marginal
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a' _ => ?_
      by_cases hcond : (True ∧ v a' = v a) ∧ (o a', g a') = (o a, g a)
      · rcases hcond with ⟨⟨_, hv'⟩, hog⟩
        rcases Prod.mk.inj hog with ⟨ho', hg'⟩
        simp [hv', ho', hg']
      · simp only [hcond, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun x' _ => ?_
        have hne : (X a', v a', g a', o a') ≠ (x', v a, g a, o a) := by
          intro h; apply hcond
          have h1 := Prod.mk.inj h
          have h2 := Prod.mk.inj h1.2
          have h3 := Prod.mk.inj h2.2
          exact ⟨⟨trivial, h2.1⟩, Prod.ext h3.2 h3.1⟩
        simp [hne]
    rw [hsum, hmarg]
    exact branchJointLaw_sum_x H b_v L (v a) (g a) (o a)
  -- Put Bayes' rule together: `c * marg(o, X) ≤ prob(v, o, X) = prob(v, o, g) ≤ marg(o, g)`.
  have h1 : c * marginal p (fun a' => (o a', X a')) (o a, X a) ≤
      prob p (fun a' => (True ∧ v a' = v a) ∧ (o a', X a') = (o a, X a)) := by
    rw [← marginal_mul_condProb hp.1 (fun a' => True ∧ v a' = v a) (fun a' => (o a', X a')) (o a, X a),
      mul_comm]
    exact mul_le_mul_of_nonneg_left haX (marginal_nonneg hp.1 _ _)
  have h2 : prob p (fun a' => (True ∧ v a' = v a) ∧ (o a', X a') = (o a, X a)) =
      prob p (fun a' => (True ∧ v a' = v a) ∧ (o a', g a') = (o a, g a)) := by
    rw [hprob_v_oX, hprob_v_og, hP_eq]
  have h3 : prob p (fun a' => (True ∧ v a' = v a) ∧ (o a', g a') = (o a, g a)) ≤
      marginal p (fun a' => (o a', g a')) (o a, g a) := by
    rw [marginal_eq_prob]
    exact prob_mono hp.1 fun _ h => h.2
  have hchain :
      c * (H.nuClass (!b_v) (X a) * branchSigma1 H b_v L (o a) * branchLikRatio H b_v L (o a) (X a)) ≤
        H.nuClass (!b_v) (g a) * branchSigma1 H b_v L (o a) * branchLikRatio H b_v L (o a) (g a) := by
    rw [← hmarg_oX, ← hmarg_og]
    linarith
  have hnu_ratio : H.nuClass (!b_v) (g a) ≤ (H.c_hi / H.c_lo) * H.nuClass (!b_v) (X a) := by
    unfold PrunedHost.nuClass PrunedHost.nu
    simp only [hside_X, hside_g, ↓reduceIte]
    have hX_lo : H.c_lo * H.d ≤ (H.degH (X a) : ℝ) := (H.degH_bounds (X a) hdegX_pos).1
    have hg_hi : (H.degH (g a) : ℝ) ≤ H.c_hi * H.d := (H.degH_bounds (g a) hdegg_pos).2
    have he_pos : (0 : ℝ) < (H.edgeCountH : ℝ) := Nat.cast_pos.mpr H.edgeCountH_pos
    have hcl_pos : 0 < H.c_lo := H.c_lo_pos
    have hch_pos : 0 < H.c_hi := H.c_hi_pos
    have hd_pos : 0 < H.d := H.d_pos
    have hdeg_le : (H.degH (g a) : ℝ) ≤ (H.c_hi / H.c_lo) * (H.degH (X a) : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hcl_pos]
      nlinarith
    calc (H.degH (g a) : ℝ) / (H.edgeCountH : ℝ)
        ≤ ((H.c_hi / H.c_lo) * (H.degH (X a) : ℝ)) / (H.edgeCountH : ℝ) :=
          div_le_div_of_nonneg_right hdeg_le (le_of_lt he_pos)
      _ = (H.c_hi / H.c_lo) * ((H.degH (X a) : ℝ) / (H.edgeCountH : ℝ)) := by ring
  have hr_g_nn : 0 ≤ branchLikRatio H b_v L (o a) (g a) :=
    branchLikRatio_nonneg H b_v (fun w o' => (hL w).1 o') (o a) (g a)
  have hmul :
      (c * H.nuClass (!b_v) (X a) * branchSigma1 H b_v L (o a)) * branchLikRatio H b_v L (o a) (X a) ≤
        (c * H.nuClass (!b_v) (X a) * branchSigma1 H b_v L (o a)) *
          ((H.c_hi / (H.c_lo * c)) * branchLikRatio H b_v L (o a) (g a)) := by
    calc (c * H.nuClass (!b_v) (X a) * branchSigma1 H b_v L (o a)) *
            branchLikRatio H b_v L (o a) (X a)
        = c * (H.nuClass (!b_v) (X a) * branchSigma1 H b_v L (o a) *
            branchLikRatio H b_v L (o a) (X a)) := by ring
      _ ≤ H.nuClass (!b_v) (g a) * branchSigma1 H b_v L (o a) *
            branchLikRatio H b_v L (o a) (g a) := hchain
      _ ≤ ((H.c_hi / H.c_lo) * H.nuClass (!b_v) (X a)) * branchSigma1 H b_v L (o a) *
            branchLikRatio H b_v L (o a) (g a) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hnu_ratio (le_of_lt hσ_pos)) hr_g_nn
      _ = (c * H.nuClass (!b_v) (X a) * branchSigma1 H b_v L (o a)) *
            ((H.c_hi / (H.c_lo * c)) * branchLikRatio H b_v L (o a) (g a)) := by
          have hc_ne : c ≠ 0 := ne_of_gt hc
          have hcl_ne : H.c_lo ≠ 0 := ne_of_gt H.c_lo_pos
          field_simp [hc_ne, hcl_ne]
  exact le_of_mul_le_mul_left hmul (mul_pos (mul_pos hc hnuX_pos) hσ_pos)

/-- Helper connecting `branchLikRatio H b_v L o u` to `n * Pr(Y = u | o)` on the support. -/
private lemma branchLikRatio_le_const_mul_n_condProb {Ω β : Type*} [Fintype Ω] [Fintype β]
    {n : ℕ} (H : PrunedHost n) (b_v : Bool) {L : Fin n → β → ℝ} (hL : ∀ v, IsProb (L v))
    {p : Ω → ℝ} (hp : IsProb p)
    (Y : Ω → Fin n) (o : Ω → β)
    (hmarg_oY : ∀ o₀ u, marginal p (fun a => (o a, Y a)) (o₀, u) =
      H.nuClass (!b_v) u * branchSigma1 H b_v L o₀ * branchLikRatio H b_v L o₀ u)
    (hmarg_o : ∀ o₀, marginal p o o₀ = branchSigma1 H b_v L o₀)
    {a : Ω} (hpa : 0 < p a) :
    branchLikRatio H b_v L (o a) (Y a) ≤
      (H.c_hi / H.c_lo) * ((n : ℝ) * condProb p (fun a' => Y a' = Y a) o (o a)) := by
  classical
  have hm_pos : 0 < marginal p (fun a' => (o a', Y a')) (o a, Y a) := by
    rw [marginal_eq_prob]
    unfold prob
    refine lt_of_lt_of_le hpa ?_
    have hle := Finset.single_le_sum
      (f := fun a' : Ω => if (o a', Y a') = (o a, Y a) then p a' else 0)
      (fun a' _ => by split_ifs <;> [exact hp.1 a'; exact le_rfl])
      (Finset.mem_univ a)
    simp only [↓reduceIte] at hle
    exact le_trans hle (le_of_eq (Finset.sum_congr rfl fun _ _ => by congr 1))
  rw [hmarg_oY] at hm_pos
  have hnu_pos : 0 < H.nuClass (!b_v) (Y a) := by
    by_contra h0
    have heq : H.nuClass (!b_v) (Y a) = 0 := le_antisymm (not_lt.mp h0) (H.nuClass_nonneg _ _)
    rw [heq, zero_mul, zero_mul] at hm_pos
    exact lt_irrefl 0 hm_pos
  have hσ_pos : 0 < branchSigma1 H b_v L (o a) := by
    by_contra h0
    have heq : branchSigma1 H b_v L (o a) = 0 :=
      le_antisymm (not_lt.mp h0) (branchSigma1_nonneg H b_v (fun v o' => (hL v).1 o') _)
    rw [heq, mul_zero, zero_mul] at hm_pos
    exact lt_irrefl 0 hm_pos
  have hcond_eq :
      condProb p (fun a' => Y a' = Y a) o (o a) =
        H.nuClass (!b_v) (Y a) * branchLikRatio H b_v L (o a) (Y a) := by
    unfold condProb
    have hnum : prob p (fun a' => Y a' = Y a ∧ o a' = o a) =
        marginal p (fun a' => (o a', Y a')) (o a, Y a) := by
      rw [marginal_eq_prob]
      exact prob_congr (fun _ => rfl) fun a' => by rw [Prod.mk.injEq, and_comm]
    rw [hnum, hmarg_oY, hmarg_o]
    have hσ_ne : branchSigma1 H b_v L (o a) ≠ 0 := ne_of_gt hσ_pos
    field_simp [hσ_ne]
  have ⟨hdeg_pos, hside⟩ := H.degH_pos_of_nuClass_pos hnu_pos
  have hnu_lo : (H.c_lo / H.c_hi) / (n : ℝ) ≤ H.nuClass (!b_v) (Y a) := by
    unfold PrunedHost.nuClass PrunedHost.nu
    simp only [hside, ↓reduceIte]
    have hdeg_lo : H.c_lo * H.d ≤ (H.degH (Y a) : ℝ) := (H.degH_bounds (Y a) hdeg_pos).1
    have he_hi : (H.edgeCountH : ℝ) ≤ (n : ℝ) * (H.c_hi * H.d) := H.edgeCountH_le_n_mul_c_hi_mul_d
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr H.n_pos
    have he_pos : (0 : ℝ) < (H.edgeCountH : ℝ) := Nat.cast_pos.mpr H.edgeCountH_pos
    have hch_pos : 0 < H.c_hi := H.c_hi_pos
    have hd_pos : 0 < H.d := H.d_pos
    rw [div_div, div_le_div_iff₀ (mul_pos hch_pos hn_pos) he_pos]
    have hmul1 : H.c_lo * (H.edgeCountH : ℝ) * H.d ≤ H.c_lo * ((n : ℝ) * (H.c_hi * H.d)) * H.d := by
      have : 0 ≤ H.c_lo * H.d := mul_nonneg (le_of_lt H.c_lo_pos) (le_of_lt hd_pos)
      nlinarith
    have hmul2 : (H.c_lo * H.d) * (H.c_hi * (n : ℝ)) ≤ (H.degH (Y a) : ℝ) * (H.c_hi * (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hdeg_lo (mul_nonneg (le_of_lt hch_pos) (le_of_lt hn_pos))
    nlinarith
  have hr_nn : 0 ≤ branchLikRatio H b_v L (o a) (Y a) :=
    branchLikRatio_nonneg H b_v (fun v o' => (hL v).1 o') _ _
  have hcl_pos : 0 < H.c_lo := H.c_lo_pos
  have hch_pos : 0 < H.c_hi := H.c_hi_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr H.n_pos
  rw [hcond_eq]
  have hscale : 1 ≤ (H.c_hi / H.c_lo) * ((n : ℝ) * H.nuClass (!b_v) (Y a)) := by
    have h1 : (H.c_lo / H.c_hi) ≤ (n : ℝ) * H.nuClass (!b_v) (Y a) := by
      have := mul_le_mul_of_nonneg_left hnu_lo (le_of_lt hn_pos)
      rwa [mul_div_cancel₀ _ (ne_of_gt hn_pos)] at this
    have := mul_le_mul_of_nonneg_left h1 (div_nonneg (le_of_lt hch_pos) (le_of_lt hcl_pos))
    have hid : (H.c_hi / H.c_lo) * (H.c_lo / H.c_hi) = 1 := by
      field_simp [ne_of_gt hcl_pos, ne_of_gt hch_pos]
    rwa [hid] at this
  calc branchLikRatio H b_v L (o a) (Y a)
      = 1 * branchLikRatio H b_v L (o a) (Y a) := (one_mul _).symm
    _ ≤ ((H.c_hi / H.c_lo) * ((n : ℝ) * H.nuClass (!b_v) (Y a))) *
          branchLikRatio H b_v L (o a) (Y a) := mul_le_mul_of_nonneg_right hscale hr_nn
    _ = (H.c_hi / H.c_lo) * ((n : ℝ) * (H.nuClass (!b_v) (Y a) *
          branchLikRatio H b_v L (o a) (Y a))) := by ring

/-- **§5.1 Likelihood from either side (`eq:either`):**
on a single additional branch where `(X, v, g, o)` has unrestricted marginal `branchJointLaw`
and `v` is diffuse given `(o, g)` on `E`, we have `r_o(X) ≲ max(Δ(X), Δ(g))^γ` outside
arbitrarily small fixed loss on `E` (`powers.tex`, lines 834–855). -/
theorem likelihood_either_side {q : ℕ} {n : ℕ → ℕ}
    (H : ∀ j, PrunedHost (n j)) (S : ∀ j, ScoreSystem (H j) q)
    {c_lo₀ c_hi₀ : ℝ} (hc_lo₀ : 0 < c_lo₀) (hc_hi₀ : 0 < c_hi₀)
    (hH_lo : ∀ j, c_lo₀ ≤ (H j).c_lo) (hH_hi : ∀ j, (H j).c_hi ≤ c_hi₀)
    (b_v : ℕ → Bool) {β : ℕ → Type*} [∀ j, Fintype (β j)]
    (L : ∀ j, Fin (n j) → β j → ℝ) (hL : ∀ j v, IsProb (L j v))
    (PS : ProbSeq)
    (X v g : ∀ j, PS.Ω j → Fin (n j)) (o : ∀ j, PS.Ω j → β j)
    (hmarg : ∀ j, marginal (PS.law j) (fun a => (X j a, v j a, g j a, o j a)) =
      branchJointLaw (H j) (b_v j) (L j))
    (E : ∀ j, PS.Ω j → Prop)
    (hdiff : IsDiffuse PS E v (fun j a => (o j a, g j a))) :
    ArbitrarilySmallLoss PS E
      (fun j a => branchLikRatio (H j) (b_v j) (L j) (o j a) (X j a))
      (fun j a => (max ((S j).DeltaScore (X j a)) ((S j).DeltaScore (g j a))) ^ (gamma q)) := by
  classical
  have hq2 : 2 ≤ q := (S 0).q_ge_two
  have hγ_pos : 0 < gamma q := gamma_pos hq2
  have hq1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by
    have : 1 ≤ q - 1 := by omega
    exact Nat.cast_pos.mpr (by omega)
  have hq1_cast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  -- Extract uniform vanishing atom bound from diffuseness of `v` given `(o, g)` on `E`.
  obtain ⟨δ_atom, hδ_pos, hδ_tend, hbad_tend⟩ := hdiff.uniform_atom_bound
  intro η₀ hη₀
  set η : ℝ := η₀ / 6
  have hη : 0 < η := by positivity
  set c : ℝ := η / (2 * ((q : ℝ) ^ 2 + 1))
  have hc_pos : 0 < c := by positivity
  have hc_small : ((q : ℝ) ^ 2) * c ≤ η / 2 := by
    dsimp only [c]
    have hden : (0 : ℝ) < (q : ℝ) ^ 2 + 1 := by positivity
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  -- Choose `j₀` so `δ_atom j ≤ c` and bad-atom probability `≤ η`.
  have hev1 : ∀ᶠ j in atTop, δ_atom j < c := by
    have := (Metric.tendsto_atTop.mp hδ_tend) c hc_pos
    rw [Filter.eventually_atTop]
    rcases this with ⟨N, hN⟩
    refine ⟨N, fun j hj => ?_⟩
    have hd := hN j hj
    rw [Real.dist_eq, sub_zero, abs_of_pos (hδ_pos j)] at hd
    exact hd
  have hev2 : ∀ᶠ j in atTop,
      prob (PS.law j) (fun a =>
        δ_atom j ≤ maxCondAtom (PS.law j) (E j) (v j) (fun a => (o j a, g j a)) (o j a, g j a)) < η := by
    have := (Metric.tendsto_atTop.mp hbad_tend) η hη
    rw [Filter.eventually_atTop]
    rcases this with ⟨N, hN⟩
    refine ⟨N, fun j hj => ?_⟩
    have hd := hN j hj
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (prob_nonneg (PS.isProb j).1 _)] at hd
    exact hd
  rcases (Filter.eventually_atTop.mp (hev1.and hev2)) with ⟨j₀, hj₀⟩
  -- Explicit Markov constants independent of `j`.
  set B₀ : ℝ := (c_hi₀ / c_lo₀) ^ (q - 1) * (4 / (η ^ q * c_lo₀ ^ q))
  have hB₀_nn : 0 ≤ B₀ := by positivity
  set M₁ : ℝ := (B₀ + 1) / η
  have hM₁_pos : 0 < M₁ := by positivity
  set C_g : ℝ := M₁ ^ (gamma q)
  have hC_g_pos : 0 < C_g := Real.rpow_pos_of_pos hM₁_pos _
  set C_final : ℝ := max C_g ((c_hi₀ / (c_lo₀ * c)) * C_g)
  have hC_final_pos : 0 < C_final := lt_of_lt_of_le hC_g_pos (le_max_left _ _)
  refine ⟨C_final, hC_final_pos, j₀, fun j hj => ?_⟩
  have hδ_lt_c : δ_atom j < c := (hj₀ j hj).1
  have hbad_atom_le :
      prob (PS.law j) (fun a =>
        δ_atom j ≤ maxCondAtom (PS.law j) (E j) (v j) (fun a => (o j a, g j a)) (o j a, g j a)) ≤ η :=
    le_of_lt (hj₀ j hj).2
  -- Helper marginal identities at index `j`.
  have hmarg_o : ∀ o₀, marginal (PS.law j) (o j) o₀ = branchSigma1 (H j) (b_v j) (L j) o₀ := by
    intro o₀
    have hsum :
        marginal (PS.law j) (o j) o₀ =
          ∑ v' : Fin (n j), ∑ g' : Fin (n j), ∑ x' : Fin (n j),
            marginal (PS.law j) (fun a => (X j a, v j a, g j a, o j a)) (x', v', g', o₀) := by
      have hc := marginal_comp_eq_sum (PS.law j) (fun a => (X j a, v j a, g j a, o j a))
        (fun w => w.2.2.2) o₀
      dsimp only at hc
      rw [hc, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g' _ => ?_
      refine Finset.sum_congr rfl fun x' _ => ?_
      simp
    rw [hsum, hmarg j]
    simp_rw [branchJointLaw_sum_x]
    unfold branchSigma1
    refine Finset.sum_congr rfl fun v' _ => ?_
    have hrew : ∀ g' : Fin (n j),
        (H j).nuClass (b_v j) v' * (H j).transP v' g' * L j v' o₀ =
          ((H j).nuClass (b_v j) v' * L j v' o₀) * (H j).transP v' g' := fun _ => by ring
    simp_rw [hrew, ← Finset.mul_sum]
    by_cases hv : 0 < (H j).degH v'
    · rw [((H j).transP_isProb_of_degH_pos hv).2, mul_one]
    · have hnu0 : (H j).nuClass (b_v j) v' = 0 := by
        unfold PrunedHost.nuClass PrunedHost.nu
        have hd0 : (H j).degH v' = 0 := by omega
        simp [hd0]
      simp [hnu0]
  have hmarg_vo : ∀ v₀ o₀,
      marginal (PS.law j) (fun a => (v j a, o j a)) (v₀, o₀) =
        (H j).nuClass (b_v j) v₀ * L j v₀ o₀ := by
    intro v₀ o₀
    have hsum :
        marginal (PS.law j) (fun a => (v j a, o j a)) (v₀, o₀) =
          ∑ g' : Fin (n j), ∑ x' : Fin (n j),
            marginal (PS.law j) (fun a => (X j a, v j a, g j a, o j a)) (x', v₀, g', o₀) := by
      have hc := marginal_comp_eq_sum (PS.law j) (fun a => (X j a, v j a, g j a, o j a))
        (fun w => (w.2.1, w.2.2.2)) (v₀, o₀)
      dsimp only at hc
      rw [hc, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      have h1 : ∀ x' v' g' : Fin (n j),
          (∑ o' : β j, if (v', o') = (v₀, o₀) then
            marginal (PS.law j) (fun a => (X j a, v j a, g j a, o j a)) (x', v', g', o') else 0) =
          if v' = v₀ then
            marginal (PS.law j) (fun a => (X j a, v j a, g j a, o j a)) (x', v', g', o₀) else 0 := by
        intro x' v' g'
        by_cases hv' : v' = v₀
        · subst hv'; simp
        · simp [hv']
      simp_rw [h1]
      have h2 : ∀ x' v' : Fin (n j),
          (∑ g' : Fin (n j), if v' = v₀ then
            marginal (PS.law j) (fun a => (X j a, v j a, g j a, o j a)) (x', v', g', o₀) else 0) =
          if v' = v₀ then
            ∑ g' : Fin (n j),
              marginal (PS.law j) (fun a => (X j a, v j a, g j a, o j a)) (x', v', g', o₀) else 0 := by
        intro x' v'
        by_cases hv' : v' = v₀ <;> simp [hv']
      simp_rw [h2]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [Finset.sum_comm]
    rw [hsum, hmarg j]
    simp_rw [branchJointLaw_sum_x]
    have hrew : ∀ g' : Fin (n j),
        (H j).nuClass (b_v j) v₀ * (H j).transP v₀ g' * L j v₀ o₀ =
          ((H j).nuClass (b_v j) v₀ * L j v₀ o₀) * (H j).transP v₀ g' := fun _ => by ring
    simp_rw [hrew, ← Finset.mul_sum]
    by_cases hv : 0 < (H j).degH v₀
    · rw [((H j).transP_isProb_of_degH_pos hv).2, mul_one]
    · have hnu0 : (H j).nuClass (b_v j) v₀ = 0 := by
        unfold PrunedHost.nuClass PrunedHost.nu
        have hd0 : (H j).degH v₀ = 0 := by omega
        simp [hd0]
      simp [hnu0]
  have hstep_g : ∀ v₀ o₀ g₀,
      marginal (PS.law j) (fun a => ((v j a, o j a), g j a)) ((v₀, o₀), g₀) =
        marginal (PS.law j) (fun a => (v j a, o j a)) (v₀, o₀) * (H j).transP v₀ g₀ := by
    intro v₀ o₀ g₀
    have hsum :
        marginal (PS.law j) (fun a => ((v j a, o j a), g j a)) ((v₀, o₀), g₀) =
          ∑ x' : Fin (n j),
            marginal (PS.law j) (fun a => (X j a, v j a, g j a, o j a)) (x', v₀, g₀, o₀) := by
      unfold marginal
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : ((v j a, o j a), g j a) = ((v₀, o₀), g₀)
      · rcases Prod.mk.inj h with ⟨hvo, hg'⟩
        rcases Prod.mk.inj hvo with ⟨hv', ho'⟩
        simp [hv', ho', hg']
      · simp only [h, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun x' _ => ?_
        have hne : (X j a, v j a, g j a, o j a) ≠ (x', v₀, g₀, o₀) := by
          intro h'; apply h
          have h2 := Prod.mk.inj (Prod.mk.inj h').2
          have h3 := Prod.mk.inj h2.2
          exact Prod.ext (Prod.ext h2.1 h3.2) h3.1
        simp [hne]
    rw [hsum, hmarg j, branchJointLaw_sum_x, hmarg_vo]
    ring
  have hstep_X : ∀ v₀ o₀ x₀,
      marginal (PS.law j) (fun a => ((v j a, o j a), X j a)) ((v₀, o₀), x₀) =
        marginal (PS.law j) (fun a => (v j a, o j a)) (v₀, o₀) * (H j).transP v₀ x₀ := by
    intro v₀ o₀ x₀
    have hsum :
        marginal (PS.law j) (fun a => ((v j a, o j a), X j a)) ((v₀, o₀), x₀) =
          ∑ g' : Fin (n j),
            marginal (PS.law j) (fun a => (X j a, v j a, g j a, o j a)) (x₀, v₀, g', o₀) := by
      unfold marginal
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : ((v j a, o j a), X j a) = ((v₀, o₀), x₀)
      · rcases Prod.mk.inj h with ⟨hvo, hX'⟩
        rcases Prod.mk.inj hvo with ⟨hv', ho'⟩
        simp [hv', ho', hX']
      · simp only [h, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun g' _ => ?_
        have hne : (X j a, v j a, g j a, o j a) ≠ (x₀, v₀, g', o₀) := by
          intro h'; apply h
          have h1 := Prod.mk.inj h'
          have h2 := Prod.mk.inj h1.2
          have h3 := Prod.mk.inj h2.2
          exact Prod.ext (Prod.ext h2.1 h3.2) h1.1
        simp [hne]
    rw [hsum, hmarg j, branchJointLaw_sum_g, hmarg_vo]
    ring
  have hmarg_og : ∀ o₀ g₀,
      marginal (PS.law j) (fun a => (o j a, g j a)) (o₀, g₀) =
        (H j).nuClass (!(b_v j)) g₀ * branchSigma1 (H j) (b_v j) (L j) o₀ *
          branchLikRatio (H j) (b_v j) (L j) o₀ g₀ := by
    intro o₀ g₀
    have hsum :
        marginal (PS.law j) (fun a => (o j a, g j a)) (o₀, g₀) =
          ∑ v' : Fin (n j),
            marginal (PS.law j) (fun a => ((v j a, o j a), g j a)) ((v', o₀), g₀) := by
      unfold marginal
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : (o j a, g j a) = (o₀, g₀)
      · rcases Prod.mk.inj h with ⟨ho', hg'⟩
        simp [ho', hg']
      · simp only [h, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun v' _ => ?_
        have hne : ((v j a, o j a), g j a) ≠ ((v', o₀), g₀) := by
          intro h'; apply h
          exact Prod.ext (Prod.mk.inj (Prod.mk.inj h').1).2 (Prod.mk.inj h').2
        simp [hne]
    rw [hsum]
    simp_rw [hstep_g, hmarg_vo]
    have hrew : ∀ v' : Fin (n j),
        (H j).nuClass (b_v j) v' * L j v' o₀ * (H j).transP v' g₀ =
          (H j).nuClass (b_v j) v' * (H j).transP v' g₀ * L j v' o₀ := fun _ => by ring
    simp_rw [hrew]
    exact sum_nuClass_transP_L_eq (H j) (b_v j) (fun w o' => (hL j w).1 o') o₀ g₀
  have hmarg_oX : ∀ o₀ x₀,
      marginal (PS.law j) (fun a => (o j a, X j a)) (o₀, x₀) =
        (H j).nuClass (!(b_v j)) x₀ * branchSigma1 (H j) (b_v j) (L j) o₀ *
          branchLikRatio (H j) (b_v j) (L j) o₀ x₀ := by
    intro o₀ x₀
    have hsum :
        marginal (PS.law j) (fun a => (o j a, X j a)) (o₀, x₀) =
          ∑ v' : Fin (n j),
            marginal (PS.law j) (fun a => ((v j a, o j a), X j a)) ((v', o₀), x₀) := by
      unfold marginal
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : (o j a, X j a) = (o₀, x₀)
      · rcases Prod.mk.inj h with ⟨ho', hX'⟩
        simp [ho', hX']
      · simp only [h, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun v' _ => ?_
        have hne : ((v j a, o j a), X j a) ≠ ((v', o₀), x₀) := by
          intro h'; apply h
          exact Prod.ext (Prod.mk.inj (Prod.mk.inj h').1).2 (Prod.mk.inj h').2
        simp [hne]
    rw [hsum]
    simp_rw [hstep_X, hmarg_vo]
    have hrew : ∀ v' : Fin (n j),
        (H j).nuClass (b_v j) v' * L j v' o₀ * (H j).transP v' x₀ =
          (H j).nuClass (b_v j) v' * (H j).transP v' x₀ * L j v' o₀ := fun _ => by ring
    simp_rw [hrew]
    exact sum_nuClass_transP_L_eq (H j) (b_v j) (fun w o' => (hL j w).1 o') o₀ x₀
  -- Step A: `r_o(g) ≤ C_g * Δ(g)^γ` outside `E`-mass `≤ 3 * η`.
  let Ret_g : β j → Fin (n j) → Prop := fun o₀ g₀ =>
    η ≤ condProb (PS.law j) (E j) (fun a => (o j a, g j a)) (o₀, g₀) ∧
      maxCondAtom (PS.law j) (E j) (v j) (fun a => (o j a, g j a)) (o₀, g₀) ≤ c
  have hexp_g :
      expect (restrict (PS.law j) (fun a => E j a ∧ Ret_g (o j a) (g j a)))
        (fun a => (branchLikRatio (H j) (b_v j) (L j) (o j a) (g j a)) ^ (q - 1) /
          (S j).DeltaScore (g j a)) ≤ B₀ := by
    have hbase := order_q_posterior_expect_bound (H j) (S j) (PS.isProb j)
      (o j) (v j) (g j) hstep_g (E j) hη (le_of_lt hc_pos) hc_small
    have hratio_le : (H j).c_hi / (H j).c_lo ≤ c_hi₀ / c_lo₀ :=
      div_le_div₀ (le_of_lt hc_hi₀) (hH_hi j) hc_lo₀ (hH_lo j)
    have hcl_pow : c_lo₀ ^ q ≤ (H j).c_lo ^ q := pow_le_pow_left₀ (le_of_lt hc_lo₀) (hH_lo j) q
    have hpt :
        expect (restrict (PS.law j) (fun a => E j a ∧ Ret_g (o j a) (g j a)))
          (fun a => (branchLikRatio (H j) (b_v j) (L j) (o j a) (g j a)) ^ (q - 1) /
            (S j).DeltaScore (g j a)) ≤
        (c_hi₀ / c_lo₀) ^ (q - 1) *
          expect (restrict (PS.law j) (fun a => E j a ∧ Ret_g (o j a) (g j a)))
            (fun a => ((n j : ℝ) * condProb (PS.law j) (fun a' => g j a' = g j a) (o j) (o j a)) ^
              (q - 1) / (S j).DeltaScore (g j a)) := by
      rw [← expect_const_mul]
      unfold expect restrict
      refine Finset.sum_le_sum fun a _ => ?_
      by_cases hcond : E j a ∧ Ret_g (o j a) (g j a)
      · simp only [hcond, and_self, ↓reduceIte]
        rcases eq_or_lt_of_le ((PS.isProb j).1 a) with hp0 | hpa
        · rw [← hp0, zero_mul, zero_mul]
        · refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hpa)
          have hlik := branchLikRatio_le_const_mul_n_condProb (H j) (b_v j) (hL j) (PS.isProb j)
            (g j) (o j) hmarg_og hmarg_o hpa
          have hlik2 : branchLikRatio (H j) (b_v j) (L j) (o j a) (g j a) ≤
              (c_hi₀ / c_lo₀) * ((n j : ℝ) * condProb (PS.law j) (fun a' => g j a' = g j a) (o j) (o j a)) :=
            le_trans hlik (mul_le_mul_of_nonneg_right hratio_le
              (mul_nonneg (Nat.cast_nonneg _) (condProb_nonneg (PS.isProb j).1 _ _ _)))
          have hr_nn : 0 ≤ branchLikRatio (H j) (b_v j) (L j) (o j a) (g j a) :=
            branchLikRatio_nonneg (H j) (b_v j) (fun w o' => (hL j w).1 o') _ _
          have hpow := pow_le_pow_left₀ hr_nn hlik2 (q - 1)
          rw [mul_pow] at hpow
          calc (branchLikRatio (H j) (b_v j) (L j) (o j a) (g j a)) ^ (q - 1) /
                  (S j).DeltaScore (g j a)
              ≤ ((c_hi₀ / c_lo₀) ^ (q - 1) *
                  ((n j : ℝ) * condProb (PS.law j) (fun a' => g j a' = g j a) (o j) (o j a)) ^
                    (q - 1)) / (S j).DeltaScore (g j a) :=
                div_le_div_of_nonneg_right hpow (le_of_lt ((S j).DeltaScore_pos _))
            _ = (c_hi₀ / c_lo₀) ^ (q - 1) *
                  (((n j : ℝ) * condProb (PS.law j) (fun a' => g j a' = g j a) (o j) (o j a)) ^
                    (q - 1) / (S j).DeltaScore (g j a)) := by ring
      · simp [hcond]
    refine le_trans hpt ?_
    calc (c_hi₀ / c_lo₀) ^ (q - 1) *
            expect (restrict (PS.law j) (fun a => E j a ∧ Ret_g (o j a) (g j a)))
              (fun a => ((n j : ℝ) * condProb (PS.law j) (fun a' => g j a' = g j a) (o j) (o j a)) ^
                (q - 1) / (S j).DeltaScore (g j a))
        ≤ (c_hi₀ / c_lo₀) ^ (q - 1) * (4 / (η ^ q * (H j).c_lo ^ q)) :=
          mul_le_mul_of_nonneg_left hbase (by positivity)
      _ ≤ (c_hi₀ / c_lo₀) ^ (q - 1) * (4 / (η ^ q * c_lo₀ ^ q)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (mul_le_mul_of_nonneg_left hcl_pow (by positivity))
  have hbad_g_markov :
      prob (PS.law j) (fun a => (E j a ∧ Ret_g (o j a) (g j a)) ∧
          M₁ < (branchLikRatio (H j) (b_v j) (L j) (o j a) (g j a)) ^ (q - 1) /
            (S j).DeltaScore (g j a)) ≤ η := by
    have hm := markov_subprob_restrict (fun a => E j a ∧ Ret_g (o j a) (g j a))
      (PS.isProb j).1
      (f := fun a => (branchLikRatio (H j) (b_v j) (L j) (o j a) (g j a)) ^ (q - 1) /
        (S j).DeltaScore (g j a))
      (fun a _ => div_nonneg (pow_nonneg (branchLikRatio_nonneg (H j) (b_v j)
        (fun w o' => (hL j w).1 o') _ _) _) (le_of_lt ((S j).DeltaScore_pos _)))
      hM₁_pos
    calc prob (PS.law j) (fun a => (E j a ∧ Ret_g (o j a) (g j a)) ∧
            M₁ < (branchLikRatio (H j) (b_v j) (L j) (o j a) (g j a)) ^ (q - 1) /
              (S j).DeltaScore (g j a))
        ≤ prob (PS.law j) (fun a => (E j a ∧ Ret_g (o j a) (g j a)) ∧
            M₁ ≤ (branchLikRatio (H j) (b_v j) (L j) (o j a) (g j a)) ^ (q - 1) /
              (S j).DeltaScore (g j a)) :=
          prob_mono (PS.isProb j).1 fun _ ⟨h1, h2⟩ => ⟨h1, le_of_lt h2⟩
      _ ≤ expect (restrict (PS.law j) (fun a => E j a ∧ Ret_g (o j a) (g j a)))
            (fun a => (branchLikRatio (H j) (b_v j) (L j) (o j a) (g j a)) ^ (q - 1) /
              (S j).DeltaScore (g j a)) / M₁ := hm
      _ ≤ B₀ / M₁ := div_le_div_of_nonneg_right hexp_g (le_of_lt hM₁_pos)
      _ ≤ (B₀ + 1) / M₁ := div_le_div_of_nonneg_right (by linarith) (le_of_lt hM₁_pos)
      _ = η := by
          dsimp only [M₁]
          have hB1 : B₀ + 1 ≠ 0 := by linarith
          field_simp [hB1, ne_of_gt hη]
  -- Step B: On `F := E ∧ a_X(v) < c`, every conditional atom is `≤ c`, so `r_o(X) ≤ C_g * Δ(X)^γ`
  -- outside `F`-mass `≤ 2 * η`.
  let F : PS.Ω j → Prop := fun a =>
    E j a ∧ condAtom (PS.law j) (fun _ => True) (v j) (fun a => (o j a, X j a))
      (o j a, X j a) (v j a) < c
  have hF_atom : ∀ o₀ x₀,
      maxCondAtom (PS.law j) F (v j) (fun a => (o j a, X j a)) (o₀, x₀) ≤ c := by
    intro o₀ x₀
    unfold maxCondAtom
    split_ifs with hne
    · rw [Finset.sup'_le_iff]
      intro v₀ _
      by_cases hlt :
          condAtom (PS.law j) (fun _ => True) (v j) (fun a => (o j a, X j a)) (o₀, x₀) v₀ < c
      · exact le_trans (condProb_mono (PS.isProb j).1 (fun _ ⟨_, hv⟩ => ⟨trivial, hv⟩) _ _)
          (le_of_lt hlt)
      · have hzero :
            prob (PS.law j) (fun a => (F a ∧ v j a = v₀) ∧ (o j a, X j a) = (o₀, x₀)) = 0 := by
          rw [prob_eq_sum_filter]
          refine Finset.sum_eq_zero fun a ha => ?_
          exfalso
          rcases (Finset.mem_filter.mp ha).2 with ⟨⟨⟨_, ha_lt⟩, hv_eq⟩, hoX_eq⟩
          rw [hv_eq, hoX_eq] at ha_lt
          exact hlt ha_lt
        unfold condAtom condProb
        rw [hzero, zero_div]
        exact le_of_lt hc_pos
    · exact le_of_lt hc_pos
  let Ret_X : β j → Fin (n j) → Prop := fun o₀ x₀ =>
    η ≤ condProb (PS.law j) F (fun a => (o j a, X j a)) (o₀, x₀) ∧
      maxCondAtom (PS.law j) F (v j) (fun a => (o j a, X j a)) (o₀, x₀) ≤ c
  have hexp_X :
      expect (restrict (PS.law j) (fun a => F a ∧ Ret_X (o j a) (X j a)))
        (fun a => (branchLikRatio (H j) (b_v j) (L j) (o j a) (X j a)) ^ (q - 1) /
          (S j).DeltaScore (X j a)) ≤ B₀ := by
    have hbase := order_q_posterior_expect_bound (H j) (S j) (PS.isProb j)
      (o j) (v j) (X j) hstep_X F hη (le_of_lt hc_pos) hc_small
    have hratio_le : (H j).c_hi / (H j).c_lo ≤ c_hi₀ / c_lo₀ :=
      div_le_div₀ (le_of_lt hc_hi₀) (hH_hi j) hc_lo₀ (hH_lo j)
    have hcl_pow : c_lo₀ ^ q ≤ (H j).c_lo ^ q := pow_le_pow_left₀ (le_of_lt hc_lo₀) (hH_lo j) q
    have hpt :
        expect (restrict (PS.law j) (fun a => F a ∧ Ret_X (o j a) (X j a)))
          (fun a => (branchLikRatio (H j) (b_v j) (L j) (o j a) (X j a)) ^ (q - 1) /
            (S j).DeltaScore (X j a)) ≤
        (c_hi₀ / c_lo₀) ^ (q - 1) *
          expect (restrict (PS.law j) (fun a => F a ∧ Ret_X (o j a) (X j a)))
            (fun a => ((n j : ℝ) * condProb (PS.law j) (fun a' => X j a' = X j a) (o j) (o j a)) ^
              (q - 1) / (S j).DeltaScore (X j a)) := by
      rw [← expect_const_mul]
      unfold expect restrict
      refine Finset.sum_le_sum fun a _ => ?_
      by_cases hcond : F a ∧ Ret_X (o j a) (X j a)
      · simp only [hcond, and_self, ↓reduceIte]
        rcases eq_or_lt_of_le ((PS.isProb j).1 a) with hp0 | hpa
        · rw [← hp0, zero_mul, zero_mul]
        · refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hpa)
          have hlik := branchLikRatio_le_const_mul_n_condProb (H j) (b_v j) (hL j) (PS.isProb j)
            (X j) (o j) hmarg_oX hmarg_o hpa
          have hlik2 : branchLikRatio (H j) (b_v j) (L j) (o j a) (X j a) ≤
              (c_hi₀ / c_lo₀) * ((n j : ℝ) * condProb (PS.law j) (fun a' => X j a' = X j a) (o j) (o j a)) :=
            le_trans hlik (mul_le_mul_of_nonneg_right hratio_le
              (mul_nonneg (Nat.cast_nonneg _) (condProb_nonneg (PS.isProb j).1 _ _ _)))
          have hr_nn : 0 ≤ branchLikRatio (H j) (b_v j) (L j) (o j a) (X j a) :=
            branchLikRatio_nonneg (H j) (b_v j) (fun w o' => (hL j w).1 o') _ _
          have hpow := pow_le_pow_left₀ hr_nn hlik2 (q - 1)
          rw [mul_pow] at hpow
          calc (branchLikRatio (H j) (b_v j) (L j) (o j a) (X j a)) ^ (q - 1) /
                  (S j).DeltaScore (X j a)
              ≤ ((c_hi₀ / c_lo₀) ^ (q - 1) *
                  ((n j : ℝ) * condProb (PS.law j) (fun a' => X j a' = X j a) (o j) (o j a)) ^
                    (q - 1)) / (S j).DeltaScore (X j a) :=
                div_le_div_of_nonneg_right hpow (le_of_lt ((S j).DeltaScore_pos _))
            _ = (c_hi₀ / c_lo₀) ^ (q - 1) *
                  (((n j : ℝ) * condProb (PS.law j) (fun a' => X j a' = X j a) (o j) (o j a)) ^
                    (q - 1) / (S j).DeltaScore (X j a)) := by ring
      · simp [hcond]
    refine le_trans hpt ?_
    calc (c_hi₀ / c_lo₀) ^ (q - 1) *
            expect (restrict (PS.law j) (fun a => F a ∧ Ret_X (o j a) (X j a)))
              (fun a => ((n j : ℝ) * condProb (PS.law j) (fun a' => X j a' = X j a) (o j) (o j a)) ^
                (q - 1) / (S j).DeltaScore (X j a))
        ≤ (c_hi₀ / c_lo₀) ^ (q - 1) * (4 / (η ^ q * (H j).c_lo ^ q)) :=
          mul_le_mul_of_nonneg_left hbase (by positivity)
      _ ≤ (c_hi₀ / c_lo₀) ^ (q - 1) * (4 / (η ^ q * c_lo₀ ^ q)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (mul_le_mul_of_nonneg_left hcl_pow (by positivity))
  have hbad_X_markov :
      prob (PS.law j) (fun a => (F a ∧ Ret_X (o j a) (X j a)) ∧
          M₁ < (branchLikRatio (H j) (b_v j) (L j) (o j a) (X j a)) ^ (q - 1) /
            (S j).DeltaScore (X j a)) ≤ η := by
    have hm := markov_subprob_restrict (fun a => F a ∧ Ret_X (o j a) (X j a))
      (PS.isProb j).1
      (f := fun a => (branchLikRatio (H j) (b_v j) (L j) (o j a) (X j a)) ^ (q - 1) /
        (S j).DeltaScore (X j a))
      (fun a _ => div_nonneg (pow_nonneg (branchLikRatio_nonneg (H j) (b_v j)
        (fun w o' => (hL j w).1 o') _ _) _) (le_of_lt ((S j).DeltaScore_pos _)))
      hM₁_pos
    calc prob (PS.law j) (fun a => (F a ∧ Ret_X (o j a) (X j a)) ∧
            M₁ < (branchLikRatio (H j) (b_v j) (L j) (o j a) (X j a)) ^ (q - 1) /
              (S j).DeltaScore (X j a))
        ≤ prob (PS.law j) (fun a => (F a ∧ Ret_X (o j a) (X j a)) ∧
            M₁ ≤ (branchLikRatio (H j) (b_v j) (L j) (o j a) (X j a)) ^ (q - 1) /
              (S j).DeltaScore (X j a)) :=
          prob_mono (PS.isProb j).1 fun _ ⟨h1, h2⟩ => ⟨h1, le_of_lt h2⟩
      _ ≤ expect (restrict (PS.law j) (fun a => F a ∧ Ret_X (o j a) (X j a)))
            (fun a => (branchLikRatio (H j) (b_v j) (L j) (o j a) (X j a)) ^ (q - 1) /
              (S j).DeltaScore (X j a)) / M₁ := hm
      _ ≤ B₀ / M₁ := div_le_div_of_nonneg_right hexp_X (le_of_lt hM₁_pos)
      _ ≤ (B₀ + 1) / M₁ := div_le_div_of_nonneg_right (by linarith) (le_of_lt hM₁_pos)
      _ = η := by
          dsimp only [M₁]
          have hB1 : B₀ + 1 ≠ 0 := by linarith
          field_simp [hB1, ne_of_gt hη]
  -- Helper: `r^(q-1) / Δ ≤ M₁` implies `r ≤ C_g * Δ^γ`.
  have hroot_of_div : ∀ r Δ : ℝ, 0 ≤ r → 0 < Δ → r ^ (q - 1) / Δ ≤ M₁ → r ≤ C_g * Δ ^ (gamma q) := by
    intro r Δ hr hΔ hle
    have hpow_le : r ^ (q - 1) ≤ M₁ * Δ := (div_le_iff₀ hΔ).mp hle
    have hrpow : r ^ ((q - 1 : ℕ) : ℝ) ≤ M₁ * Δ := by
      rwa [Real.rpow_natCast]
    have hmono := Real.rpow_le_rpow (Real.rpow_nonneg hr _) hrpow (le_of_lt hγ_pos)
    rw [← Real.rpow_mul hr, hq1_cast, show ((q : ℝ) - 1) * gamma q = 1 by
      unfold gamma; field_simp [show (q : ℝ) - 1 ≠ 0 by linarith], Real.rpow_one,
      Real.mul_rpow (le_of_lt hM₁_pos) (le_of_lt hΔ)] at hmono
    exact hmono
  -- Combine all 5 bad subevents by union bound (discarding 0-weight outcomes for free).
  let Bad1 : PS.Ω j → Prop := fun a =>
    E j a ∧ condProb (PS.law j) (E j) (fun a => (o j a, g j a)) (o j a, g j a) < η
  let Bad2 : PS.Ω j → Prop := fun a =>
    δ_atom j ≤ maxCondAtom (PS.law j) (E j) (v j) (fun a => (o j a, g j a)) (o j a, g j a)
  let Bad3 : PS.Ω j → Prop := fun a =>
    (E j a ∧ Ret_g (o j a) (g j a)) ∧
      M₁ < (branchLikRatio (H j) (b_v j) (L j) (o j a) (g j a)) ^ (q - 1) /
        (S j).DeltaScore (g j a)
  let Bad4 : PS.Ω j → Prop := fun a =>
    F a ∧ condProb (PS.law j) F (fun a => (o j a, X j a)) (o j a, X j a) < η
  let Bad5 : PS.Ω j → Prop := fun a =>
    (F a ∧ Ret_X (o j a) (X j a)) ∧
      M₁ < (branchLikRatio (H j) (b_v j) (L j) (o j a) (X j a)) ^ (q - 1) /
        (S j).DeltaScore (X j a)
  have hcover :
      prob (PS.law j) (fun a => E j a ∧ ¬(branchLikRatio (H j) (b_v j) (L j) (o j a) (X j a) ≤
          C_final * (max ((S j).DeltaScore (X j a)) ((S j).DeltaScore (g j a))) ^ (gamma q))) ≤
      prob (PS.law j) (fun a => Bad1 a ∨ Bad2 a ∨ Bad3 a ∨ Bad4 a ∨ Bad5 a) := by
    unfold prob
    refine Finset.sum_le_sum fun a _ => ?_
    by_cases hbad : E j a ∧ ¬(branchLikRatio (H j) (b_v j) (L j) (o j a) (X j a) ≤
        C_final * (max ((S j).DeltaScore (X j a)) ((S j).DeltaScore (g j a))) ^ (gamma q))
    · rcases eq_or_lt_of_le ((PS.isProb j).1 a) with hp0 | hpa
      · rw [← hp0]; split_ifs <;> exact le_rfl
      · simp only [hbad]
        have hor : Bad1 a ∨ Bad2 a ∨ Bad3 a ∨ Bad4 a ∨ Bad5 a := by
          by_contra hnone
          push Not at hnone
          rcases hnone with ⟨hn1, hn2, hn3, hn4, hn5⟩
          have hE : E j a := hbad.1
          apply hbad.2
          by_cases haX :
              c ≤ condAtom (PS.law j) (fun _ => True) (v j) (fun a => (o j a, X j a))
                (o j a, X j a) (v j a)
          · -- Branch A: Bayes' rule + `r_o(g) ≤ C_g * Δ(g)^γ`.
            have hRetg : Ret_g (o j a) (g j a) := by
              refine ⟨?_, ?_⟩
              · by_contra hlt; push Not at hlt; exact hn1 ⟨hE, hlt⟩
              · have hlt : maxCondAtom (PS.law j) (E j) (v j) (fun a => (o j a, g j a))
                    (o j a, g j a) < δ_atom j := by
                  by_contra hge; push Not at hge; exact hn2 hge
                exact le_of_lt (lt_trans hlt hδ_lt_c)
            have hdiv_le :
                (branchLikRatio (H j) (b_v j) (L j) (o j a) (g j a)) ^ (q - 1) /
                  (S j).DeltaScore (g j a) ≤ M₁ := by
              by_contra hgt; push Not at hgt; exact hn3 ⟨⟨hE, hRetg⟩, hgt⟩
            have hrg : branchLikRatio (H j) (b_v j) (L j) (o j a) (g j a) ≤
                C_g * ((S j).DeltaScore (g j a)) ^ (gamma q) :=
              hroot_of_div _ _ (branchLikRatio_nonneg (H j) (b_v j) (fun w o' => (hL j w).1 o') _ _)
                ((S j).DeltaScore_pos _) hdiv_le
            have hbayes := branch_bayes_cancel (H j) (b_v j) (hL j) (PS.isProb j)
              (X j) (v j) (g j) (o j) (hmarg j) hc_pos hpa haX
            have hratio : (H j).c_hi / ((H j).c_lo * c) ≤ c_hi₀ / (c_lo₀ * c) :=
              div_le_div₀ (le_of_lt hc_hi₀) (hH_hi j) (mul_pos hc_lo₀ hc_pos)
                (mul_le_mul_of_nonneg_right (hH_lo j) (le_of_lt hc_pos))
            have hrg_nn : 0 ≤ branchLikRatio (H j) (b_v j) (L j) (o j a) (g j a) :=
              branchLikRatio_nonneg (H j) (b_v j) (fun w o' => (hL j w).1 o') _ _
            have hmax : ((S j).DeltaScore (g j a)) ^ (gamma q) ≤
                (max ((S j).DeltaScore (X j a)) ((S j).DeltaScore (g j a))) ^ (gamma q) :=
              Real.rpow_le_rpow (le_of_lt ((S j).DeltaScore_pos _)) (le_max_right _ _)
                (le_of_lt hγ_pos)
            calc branchLikRatio (H j) (b_v j) (L j) (o j a) (X j a)
                ≤ ((H j).c_hi / ((H j).c_lo * c)) *
                    branchLikRatio (H j) (b_v j) (L j) (o j a) (g j a) := hbayes
              _ ≤ (c_hi₀ / (c_lo₀ * c)) *
                    (C_g * ((S j).DeltaScore (g j a)) ^ (gamma q)) :=
                  mul_le_mul hratio hrg hrg_nn (by positivity)
              _ = ((c_hi₀ / (c_lo₀ * c)) * C_g) * ((S j).DeltaScore (g j a)) ^ (gamma q) := by ring
              _ ≤ C_final * (max ((S j).DeltaScore (X j a)) ((S j).DeltaScore (g j a))) ^ (gamma q) :=
                  mul_le_mul (le_max_right _ _) hmax
                    (Real.rpow_nonneg (le_of_lt ((S j).DeltaScore_pos _)) _)
                    (le_of_lt hC_final_pos)
          · -- Branch B: `F` holds, so `r_o(X) ≤ C_g * Δ(X)^γ`.
            push Not at haX
            have hF : F a := ⟨hE, haX⟩
            have hRetX : Ret_X (o j a) (X j a) := by
              refine ⟨?_, hF_atom (o j a) (X j a)⟩
              by_contra hlt; push Not at hlt; exact hn4 ⟨hF, hlt⟩
            have hdiv_le :
                (branchLikRatio (H j) (b_v j) (L j) (o j a) (X j a)) ^ (q - 1) /
                  (S j).DeltaScore (X j a) ≤ M₁ := by
              by_contra hgt; push Not at hgt; exact hn5 ⟨⟨hF, hRetX⟩, hgt⟩
            have hrX : branchLikRatio (H j) (b_v j) (L j) (o j a) (X j a) ≤
                C_g * ((S j).DeltaScore (X j a)) ^ (gamma q) :=
              hroot_of_div _ _ (branchLikRatio_nonneg (H j) (b_v j) (fun w o' => (hL j w).1 o') _ _)
                ((S j).DeltaScore_pos _) hdiv_le
            have hmax : ((S j).DeltaScore (X j a)) ^ (gamma q) ≤
                (max ((S j).DeltaScore (X j a)) ((S j).DeltaScore (g j a))) ^ (gamma q) :=
              Real.rpow_le_rpow (le_of_lt ((S j).DeltaScore_pos _)) (le_max_left _ _)
                (le_of_lt hγ_pos)
            calc branchLikRatio (H j) (b_v j) (L j) (o j a) (X j a)
                ≤ C_g * ((S j).DeltaScore (X j a)) ^ (gamma q) := hrX
              _ ≤ C_final * (max ((S j).DeltaScore (X j a)) ((S j).DeltaScore (g j a))) ^ (gamma q) :=
                  mul_le_mul (le_max_left _ _) hmax
                    (Real.rpow_nonneg (le_of_lt ((S j).DeltaScore_pos _)) _)
                    (le_of_lt hC_final_pos)
        simp [hor]
    · simp only [hbad, ↓reduceIte]
      split_ifs
      · exact (PS.isProb j).1 a
      · exact le_rfl
  have hBad1 : prob (PS.law j) Bad1 ≤ η := by
    have h := prune_low_cond_mass_loss (PS.isProb j).1 (E j) (fun a => (o j a, g j a)) (le_of_lt hη)
    rwa [(PS.isProb j).2, mul_one] at h
  have hBad4 : prob (PS.law j) Bad4 ≤ η := by
    have h := prune_low_cond_mass_loss (PS.isProb j).1 F (fun a => (o j a, X j a)) (le_of_lt hη)
    rwa [(PS.isProb j).2, mul_one] at h
  have hunion :
      prob (PS.law j) (fun a => Bad1 a ∨ Bad2 a ∨ Bad3 a ∨ Bad4 a ∨ Bad5 a) ≤
        prob (PS.law j) Bad1 + prob (PS.law j) Bad2 + prob (PS.law j) Bad3 +
          prob (PS.law j) Bad4 + prob (PS.law j) Bad5 := by
    have h1 := prob_or_le (PS.isProb j).1 Bad1 (fun a => Bad2 a ∨ Bad3 a ∨ Bad4 a ∨ Bad5 a)
    have h2 := prob_or_le (PS.isProb j).1 Bad2 (fun a => Bad3 a ∨ Bad4 a ∨ Bad5 a)
    have h3 := prob_or_le (PS.isProb j).1 Bad3 (fun a => Bad4 a ∨ Bad5 a)
    have h4 := prob_or_le (PS.isProb j).1 Bad4 Bad5
    linarith
  calc prob (PS.law j) (fun a => E j a ∧ ¬(branchLikRatio (H j) (b_v j) (L j) (o j a) (X j a) ≤
          C_final * (max ((S j).DeltaScore (X j a)) ((S j).DeltaScore (g j a))) ^ (gamma q)))
      ≤ prob (PS.law j) Bad1 + prob (PS.law j) Bad2 + prob (PS.law j) Bad3 +
          prob (PS.law j) Bad4 + prob (PS.law j) Bad5 := le_trans hcover hunion
    _ ≤ η + η + η + η + η := by linarith [hBad1, hbad_atom_le, hbad_g_markov, hBad4, hbad_X_markov]
    _ ≤ η₀ := by dsimp only [η]; linarith

end EitherSide

/-! ## §5.2 Bounded List of Alternatives (`eq:flow`) -/

section FlowBound

/-- Explicit `eq:flow` constant for a pruned host `H` and integer `q`. -/
noncomputable def flowBoundConst {n : ℕ} (H : PrunedHost n) (q : ℕ) : ℝ :=
  2 * (H.c_hi / H.c_lo ^ 3) * (H.c_hi ^ (1 - gamma q) * (2 : ℝ) ^ (gamma q))

lemma flowBoundConst_pos {n q : ℕ} (H : PrunedHost n) : 0 < flowBoundConst H q := by
  unfold flowBoundConst
  have hcl : 0 < H.c_lo := H.c_lo_pos
  have hch : 0 < H.c_hi := H.c_hi_pos
  positivity

lemma flowBoundConst_le_uniform {n q : ℕ} (hq : 2 ≤ q) (H : PrunedHost n)
    {c_lo₀ c_hi₀ : ℝ} (hc_lo₀ : 0 < c_lo₀) (hc_hi₀ : 0 < c_hi₀)
    (hlo : c_lo₀ ≤ H.c_lo) (hhi : H.c_hi ≤ c_hi₀) :
    flowBoundConst H q ≤ 4 * (c_hi₀ / c_lo₀ ^ 3) * max 1 c_hi₀ := by
  unfold flowBoundConst
  have hγ_pos : 0 < gamma q := gamma_pos hq
  have hγ_le1 : gamma q ≤ 1 := by
    unfold gamma
    have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    exact (div_le_one (by linarith)).mpr (by linarith)
  have h1 : H.c_hi / H.c_lo ^ 3 ≤ c_hi₀ / c_lo₀ ^ 3 :=
    div_le_div₀ (le_of_lt hc_hi₀) hhi (pow_pos hc_lo₀ 3)
      (pow_le_pow_left₀ (le_of_lt hc_lo₀) hlo 3)
  have h2 : H.c_hi ^ (1 - gamma q) ≤ max 1 c_hi₀ := by
    calc H.c_hi ^ (1 - gamma q)
        ≤ (max 1 c_hi₀) ^ (1 - gamma q) :=
          Real.rpow_le_rpow (le_of_lt H.c_hi_pos) (le_trans hhi (le_max_right 1 c_hi₀))
            (by linarith)
      _ ≤ (max 1 c_hi₀) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (le_max_left 1 c_hi₀) (by linarith)
      _ = max 1 c_hi₀ := Real.rpow_one _
  have h3 : (2 : ℝ) ^ (gamma q) ≤ 2 := by
    calc (2 : ℝ) ^ (gamma q) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hγ_le1
      _ = 2 := Real.rpow_one _
  have h23 : H.c_hi ^ (1 - gamma q) * (2 : ℝ) ^ (gamma q) ≤ max 1 c_hi₀ * 2 :=
    mul_le_mul h2 h3 (by positivity) (le_trans zero_le_one (le_max_left 1 c_hi₀))
  have h23_nn : 0 ≤ H.c_hi ^ (1 - gamma q) * (2 : ℝ) ^ (gamma q) :=
    mul_nonneg (Real.rpow_nonneg (le_of_lt H.c_hi_pos) _) (by positivity)
  have hprod := mul_le_mul h1 h23 h23_nn (by positivity)
  linarith

/-- Pair-step ratio bound `P(v, g) P(z, g) / ν(g) ≤ (c_hi / c_lo^3) / (n p^2)` on shared
`H`-neighbours (`powers.tex`, §§5.2, 5.5). -/
lemma transP_mul_transP_div_nu_le {n : ℕ} (H : PrunedHost n) (v z g : Fin n) :
    H.transP v g * H.transP z g / H.nu g ≤
      (H.c_hi / H.c_lo ^ 3) / ((n : ℝ) * H.p ^ 2) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr H.n_pos
  have hd_pos : 0 < H.d := H.d_pos
  have hcl_pos : 0 < H.c_lo := H.c_lo_pos
  have hch_pos : 0 < H.c_hi := H.c_hi_pos
  have hp_pos : 0 < H.p := H.p_pos
  by_cases hadj : H.subH.Adj v g ∧ H.subH.Adj z g
  · rcases hadj with ⟨hvg, hzg⟩
    have hdv_pos : 0 < H.degH v := H.degH_pos_of_adj hvg
    have hdz_pos : 0 < H.degH z := H.degH_pos_of_adj hzg
    have hdg_pos : 0 < H.degH g := H.degH_pos_of_adj (H.subH.symm.symm _ _ hvg)
    have hdv_lo : H.c_lo * H.d ≤ (H.degH v : ℝ) := (H.degH_bounds v hdv_pos).1
    have hdz_lo : H.c_lo * H.d ≤ (H.degH z : ℝ) := (H.degH_bounds z hdz_pos).1
    have hdg_lo : H.c_lo * H.d ≤ (H.degH g : ℝ) := (H.degH_bounds g hdg_pos).1
    have he_hi : (H.edgeCountH : ℝ) ≤ (n : ℝ) * (H.c_hi * H.d) := H.edgeCountH_le_n_mul_c_hi_mul_d
    unfold PrunedHost.transP PrunedHost.nu PrunedHost.p
    simp only [hvg, hzg, ↓reduceIte]
    have hdvR : (0 : ℝ) < (H.degH v : ℝ) := Nat.cast_pos.mpr hdv_pos
    have hdzR : (0 : ℝ) < (H.degH z : ℝ) := Nat.cast_pos.mpr hdz_pos
    have hdgR : (0 : ℝ) < (H.degH g : ℝ) := Nat.cast_pos.mpr hdg_pos
    have heR : (0 : ℝ) < (H.edgeCountH : ℝ) := Nat.cast_pos.mpr H.edgeCountH_pos
    have hprod_lo : (H.c_lo * H.d) ^ 3 ≤ (H.degH v : ℝ) * (H.degH z : ℝ) * (H.degH g : ℝ) := by
      have h12 : (H.c_lo * H.d) * (H.c_lo * H.d) ≤ (H.degH v : ℝ) * (H.degH z : ℝ) :=
        mul_le_mul hdv_lo hdz_lo (by positivity) (le_of_lt hdvR)
      have h123 := mul_le_mul h12 hdg_lo (by positivity) (by positivity)
      linarith [show (H.c_lo * H.d) * (H.c_lo * H.d) * (H.c_lo * H.d) = (H.c_lo * H.d) ^ 3 by ring]
    have hlhs :
        1 / (H.degH v : ℝ) * (1 / (H.degH z : ℝ)) / ((H.degH g : ℝ) / (H.edgeCountH : ℝ)) =
          (H.edgeCountH : ℝ) / ((H.degH v : ℝ) * (H.degH z : ℝ) * (H.degH g : ℝ)) := by
      field_simp [ne_of_gt hdvR, ne_of_gt hdzR, ne_of_gt hdgR, ne_of_gt heR]
    have hrhs :
        (H.c_hi / H.c_lo ^ 3) / ((n : ℝ) * (H.d / (n : ℝ)) ^ 2) =
          ((n : ℝ) * (H.c_hi * H.d)) / (H.c_lo * H.d) ^ 3 := by
      field_simp [ne_of_gt hcl_pos, ne_of_gt hd_pos, ne_of_gt hn_pos]
    rw [hlhs, hrhs]
    exact div_le_div₀ (by positivity) he_hi (by positivity) hprod_lo
  · have hzero : H.transP v g * H.transP z g = 0 := by
      by_cases hvg : H.subH.Adj v g
      · have hzg : ¬H.subH.Adj z g := fun h => hadj ⟨hvg, h⟩
        simp [PrunedHost.transP, hzg]
      · simp [PrunedHost.transP, hvg]
    rw [hzero, zero_div]
    positivity

/-- **§5.2 Bounded list of alternatives (`eq:flow`):**
for every `H : PrunedHost n` and `S : ScoreSystem H q`, there exist exclusion sets
`J v g : Finset (Fin n)` of size `≤ 2 * q` such that for every `v` and every `z ≠ v`,
`∑_{g : z ∉ J v g} P(v, g) P(z, g) / (ν(g) Δ(g)^γ) ≤ flowBoundConst H q`
(`powers.tex`, lines 858–893). -/
theorem bounded_alternatives_flow {n q : ℕ} (H : PrunedHost n) (S : ScoreSystem H q) :
    ∃ J : Fin n → Fin n → Finset (Fin n),
      (∀ v g : Fin n, (J v g).card ≤ 2 * q) ∧
      (∀ v z : Fin n, z ≠ v →
        ∑ g : Fin n,
          (if z ∉ J v g then
            H.transP v g * H.transP z g / (H.nu g * (S.DeltaScore g) ^ (gamma q))
          else 0) ≤ flowBoundConst H q) := by
  classical
  have hq2 : 2 ≤ q := S.q_ge_two
  have hγ_pos : 0 < gamma q := gamma_pos hq2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr H.n_pos
  have hp_pos : 0 < H.p := H.p_pos
  have hch_pos : 0 < H.c_hi := H.c_hi_pos
  -- Construct `J_v` for each fixed `v : Fin n` via `SimplexFlow`.
  have hper_v : ∀ v : Fin n,
      ∃ Jv : Fin n → Finset (Fin n),
        (∀ g : Fin n, (Jv g).card ≤ 2 * q) ∧
        (∀ z : Fin n, z ≠ v →
          ∑ g : Fin n,
            (if z ∉ Jv g then
              H.transP v g * H.transP z g / (H.nu g * (S.DeltaScore g) ^ (gamma q))
            else 0) ≤ flowBoundConst H q) := by
    intro v
    let U := {g : Fin n // H.subH.Adj v g}
    let Z := {z : Fin n // z ≠ v}
    let adj : U → Z → Prop := fun g z => H.subH.Adj g.1 z.1
    let Δ : U → ℝ := fun g => S.DeltaScore g.1
    have hΔ : ∀ g : U, 0 < Δ g := fun g => S.DeltaScore_pos g.1
    set M : ℝ := H.c_hi * (n : ℝ) * H.p
    have hM : (Fintype.card U : ℝ) ≤ M := by
      have hcardU : Fintype.card U = H.degH v := by
        unfold PrunedHost.degH
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        change Fintype.card {g : Fin n // H.subH.Adj v g} = (H.subH.neighborFinset v).card
        rw [Fintype.card_subtype]
        congr 1
        ext g
        simp [SimpleGraph.mem_neighborFinset]
      rw [hcardU]
      have hMd : M = H.c_hi * H.d := by
        dsimp only [M]; unfold PrunedHost.p
        field_simp [ne_of_gt hn_pos]
      rw [hMd]
      by_cases hv : 0 < H.degH v
      · exact (H.degH_bounds v hv).2
      · have h0 : H.degH v = 0 := by omega
        rw [h0, Nat.cast_zero]
        exact mul_nonneg (le_of_lt hch_pos) (le_of_lt H.d_pos)
    set B : ℝ := 2 * (n : ℝ) * H.p ^ q / (((q - 1).factorial : ℕ) : ℝ)
    have hfac_pos : (0 : ℝ) < (((q - 1).factorial : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos (q - 1))
    have hB_nn : 0 ≤ B := by positivity
    -- Prove the `(q - 1)`-choose cut bound from `S.eq_delta_DScore` with `v` + `(q - 1)` elements of `Z'`.
    have hchoose : ∀ (U' : Finset U) (Z' : Finset Z),
        ∑ g ∈ U', (((Z'.filter (adj g)).card.choose (q - 1) : ℕ) : ℝ) / Δ g ≤
          B * (Z'.card : ℝ) ^ (q - 1) := by
      intro U' Z'
      set m : ℕ := q - 1
      have hmq : 1 + m = q := by omega
      let InjZ := Finset.univ.filter
        (fun h : Fin m → Z => Function.Injective h ∧ ∀ i, h i ∈ Z')
      have hcard_g : ∀ g : U,
          (((m.factorial * (Z'.filter (adj g)).card.choose m : ℕ) : ℝ)) =
            ((InjZ.filter (fun h => ∀ i, adj g (h i))).card : ℝ) := by
        intro g
        rw [← Nat.descFactorial_eq_factorial_mul_choose]
        congr 1
        rw [← card_injective_fin_maps_into m (Z'.filter (adj g))]
        congr 1
        ext h
        simp only [InjZ, Finset.mem_filter, Finset.mem_univ, true_and, forall_and]
        tauto
      have hdouble :
          (((m.factorial : ℕ) : ℝ)) *
              ∑ g ∈ U', (((Z'.filter (adj g)).card.choose m : ℕ) : ℝ) / Δ g =
            ∑ h ∈ InjZ, ∑ g ∈ U'.filter (fun g => ∀ i, adj g (h i)), 1 / Δ g := by
        rw [Finset.mul_sum]
        have hrew : ∀ g ∈ U',
            (((m.factorial : ℕ) : ℝ)) * ((((Z'.filter (adj g)).card.choose m : ℕ) : ℝ) / Δ g) =
              ∑ h ∈ InjZ, if ∀ i, adj g (h i) then 1 / Δ g else 0 := by
          intro g _
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← hcard_g g]
          push_cast
          ring
        rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [Finset.sum_filter]
      have hper_h : ∀ h ∈ InjZ,
          ∑ g ∈ U'.filter (fun g => ∀ i, adj g (h i)), 1 / Δ g ≤ 2 * (n : ℝ) * H.p ^ q := by
        intro h hh
        have hhinj : Function.Injective h := (Finset.mem_filter.mp hh).2.1
        let f : Fin q → Fin n := appendFin hmq (fun _ => v) (fun i => (h i).1)
        have hfinj : Function.Injective f := by
          rw [appendFin_injective_iff]
          refine ⟨fun i₁ i₂ _ => Subsingleton.elim i₁ i₂, ?_, ?_⟩
          · intro i₁ i₂ heq
            exact hhinj (Subtype.ext heq)
          · intro _ j heq
            exact (h j).2 heq.symm
        have hsub_sum :
            ∑ g ∈ U'.filter (fun g => ∀ i, adj g (h i)), 1 / Δ g ≤
              ∑ x ∈ commonNbrs H.hostG.graph f, 1 / S.DeltaScore x := by
          let img := (U'.filter (fun g => ∀ i, adj g (h i))).image Subtype.val
          have hsum_img :
              ∑ g ∈ U'.filter (fun g => ∀ i, adj g (h i)), 1 / Δ g =
                ∑ x ∈ img, 1 / S.DeltaScore x := by
            symm
            exact Finset.sum_image (fun a _ b _ hab => Subtype.ext hab)
          rw [hsum_img]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_
            (fun x _ _ => div_nonneg zero_le_one (le_of_lt (S.DeltaScore_pos x)))
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨g, hg, rfl⟩
          have hgall : ∀ i, H.subH.Adj g.1 (h i).1 := (Finset.mem_filter.mp hg).2
          unfold commonNbrs
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k => ?_⟩
          dsimp only [f, appendFin]
          split_ifs with hk
          · exact H.subH_le (H.subH.symm.symm _ _ g.2)
          · exact H.subH_le (hgall ⟨k.1 - 1, by omega⟩)
        exact le_trans hsub_sum (S.eq_delta_DScore hq2 le_rfl hfinj)
      have hInjZ_card : (InjZ.card : ℝ) ≤ (Z'.card : ℝ) ^ m := by
        have hnat : InjZ.card ≤ Z'.card ^ m := by
          rw [card_injective_fin_maps_into]
          exact Nat.descFactorial_le_pow Z'.card m
        exact_mod_cast hnat
      have hmul_bound :
          (((m.factorial : ℕ) : ℝ)) *
              ∑ g ∈ U', (((Z'.filter (adj g)).card.choose m : ℕ) : ℝ) / Δ g ≤
            (Z'.card : ℝ) ^ m * (2 * (n : ℝ) * H.p ^ q) := by
        rw [hdouble]
        calc ∑ h ∈ InjZ, ∑ g ∈ U'.filter (fun g => ∀ i, adj g (h i)), 1 / Δ g
            ≤ ∑ _h ∈ InjZ, (2 * (n : ℝ) * H.p ^ q) := Finset.sum_le_sum hper_h
          _ = (InjZ.card : ℝ) * (2 * (n : ℝ) * H.p ^ q) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (Z'.card : ℝ) ^ m * (2 * (n : ℝ) * H.p ^ q) :=
              mul_le_mul_of_nonneg_right hInjZ_card (by positivity)
      have hB_eq : B * (Z'.card : ℝ) ^ m =
          ((Z'.card : ℝ) ^ m * (2 * (n : ℝ) * H.p ^ q)) / (((m.factorial : ℕ) : ℝ)) := by
        dsimp only [B, m]; ring
      rw [hB_eq, le_div_iff₀ hfac_pos, mul_comm]
      exact hmul_bound
    -- Apply `SimplexFlow.bipartite_cut_of_choose_bound` and `exists_bounded_alternatives_split`.
    have hcut_raw := bipartite_cut_of_choose_bound adj hq2 Δ hΔ B M hB_nn hM hchoose
    set C_col : ℝ := (H.c_hi ^ (1 - gamma q) * (2 : ℝ) ^ (gamma q)) * ((n : ℝ) * H.p ^ 2)
    have hCcol_eq :
        (((q - 1).factorial : ℝ) ^ (gamma q) * M ^ (1 - gamma q) * B ^ (gamma q)) = C_col := by
      have h1γ : 0 ≤ 1 - gamma q := by
        unfold gamma
        have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
        have : 1 / ((q : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        linarith
      have hqγ : ((q : ℝ) - 1) * gamma q = 1 := by
        unfold gamma
        have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
        field_simp [show (q : ℝ) - 1 ≠ 0 by linarith]
      have hB_rpow :
          B ^ (gamma q) =
            ((2 : ℝ) ^ (gamma q) * (n : ℝ) ^ (gamma q) * (H.p ^ q) ^ (gamma q)) /
              (((q - 1).factorial : ℝ) ^ (gamma q)) := by
        dsimp only [B]
        rw [Real.div_rpow (by positivity) (le_of_lt hfac_pos),
          Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by norm_num) (le_of_lt hn_pos)]
      have hM_rpow :
          M ^ (1 - gamma q) =
            H.c_hi ^ (1 - gamma q) * (n : ℝ) ^ (1 - gamma q) * H.p ^ (1 - gamma q) := by
        dsimp only [M]
        rw [Real.mul_rpow (by positivity) (le_of_lt hp_pos),
          Real.mul_rpow (le_of_lt hch_pos) (le_of_lt hn_pos)]
      have hn_comb : (n : ℝ) ^ (1 - gamma q) * (n : ℝ) ^ (gamma q) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos, sub_add_cancel, Real.rpow_one]
      have hp_comb : H.p ^ (1 - gamma q) * (H.p ^ q) ^ (gamma q) = H.p ^ 2 := by
        rw [← Real.rpow_natCast H.p q, ← Real.rpow_mul (le_of_lt hp_pos), ← Real.rpow_add hp_pos]
        have hexp : 1 - gamma q + (q : ℝ) * gamma q = (2 : ℝ) := by linarith
        rw [hexp, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hfac_rpow_ne : (((q - 1).factorial : ℝ) ^ (gamma q)) ≠ 0 :=
        ne_of_gt (Real.rpow_pos_of_pos hfac_pos _)
      rw [hM_rpow, hB_rpow]
      dsimp only [C_col]
      calc (((q - 1).factorial : ℝ) ^ (gamma q)) *
              (H.c_hi ^ (1 - gamma q) * (n : ℝ) ^ (1 - gamma q) * H.p ^ (1 - gamma q)) *
              ((2 : ℝ) ^ (gamma q) * (n : ℝ) ^ (gamma q) * (H.p ^ q) ^ (gamma q) /
                (((q - 1).factorial : ℝ) ^ (gamma q)))
          = ((((q - 1).factorial : ℝ) ^ (gamma q)) / (((q - 1).factorial : ℝ) ^ (gamma q))) *
              (H.c_hi ^ (1 - gamma q) * (2 : ℝ) ^ (gamma q)) *
              (((n : ℝ) ^ (1 - gamma q) * (n : ℝ) ^ (gamma q)) *
                (H.p ^ (1 - gamma q) * (H.p ^ q) ^ (gamma q))) := by ring
        _ = (H.c_hi ^ (1 - gamma q) * (2 : ℝ) ^ (gamma q)) * ((n : ℝ) * H.p ^ 2) := by
            rw [div_self hfac_rpow_ne, one_mul, hn_comb, hp_comb]
    let a : U → ℝ := fun g => (Δ g) ^ (-gamma q)
    have ha_pos : ∀ g : U, 0 < a g := fun g => Real.rpow_pos_of_pos (hΔ g) _
    have hcut : ∀ (U' : Finset U) (Z' : Finset Z),
        ∑ g ∈ U', a g * ((Z'.filter (adj g)).card : ℝ) ≤
          (q : ℝ) * (∑ g ∈ U', a g) + C_col * (Z'.card : ℝ) := by
      intro U' Z'
      have h := hcut_raw U' Z'
      dsimp only at h
      have hγ_def : (1 : ℝ) / ((q : ℝ) - 1) = gamma q := rfl
      rw [hγ_def, hCcol_eq] at h
      exact h
    obtain ⟨J_raw, _, hJ_card, hJ_col⟩ :=
      exists_bounded_alternatives_split adj a (q : ℝ) C_col ha_pos (Nat.cast_nonneg q)
        (by positivity) hcut
    let Jv : Fin n → Finset (Fin n) := fun g =>
      if hvg : H.subH.Adj v g then (J_raw ⟨g, hvg⟩).image Subtype.val else ∅
    refine ⟨Jv, fun g => ?_, fun z hzv => ?_⟩
    · dsimp only [Jv]
      split_ifs with hvg
      · have hle_nat : ((J_raw ⟨g, hvg⟩).image Subtype.val).card ≤ (J_raw ⟨g, hvg⟩).card :=
          Finset.card_image_le
        have hleR : ((J_raw ⟨g, hvg⟩).card : ℝ) ≤ (2 * q : ℕ) := by
          push_cast; exact hJ_card ⟨g, hvg⟩
        exact le_trans hle_nat (by exact_mod_cast hleR)
      · simp
    · let z' : Z := ⟨z, hzv⟩
      have hcol := hJ_col z'
      have hstep_sum :
          ∑ g : Fin n,
            (if z ∉ Jv g then
              H.transP v g * H.transP z g / (H.nu g * (S.DeltaScore g) ^ (gamma q))
            else 0) ≤
          ((H.c_hi / H.c_lo ^ 3) / ((n : ℝ) * H.p ^ 2)) *
            ∑ g ∈ Finset.univ.filter (fun g : U => adj g z' ∧ z' ∉ J_raw g), a g := by
        rw [Finset.mul_sum]
        have hsub_sum :
            ∑ g ∈ Finset.univ.filter (fun g : U => adj g z' ∧ z' ∉ J_raw g),
                ((H.c_hi / H.c_lo ^ 3) / ((n : ℝ) * H.p ^ 2)) * a g =
              ∑ g : Fin n,
                if hvg : H.subH.Adj v g then
                  if H.subH.Adj g z ∧ z ∉ Jv g then
                    ((H.c_hi / H.c_lo ^ 3) / ((n : ℝ) * H.p ^ 2)) * (S.DeltaScore g) ^ (-gamma q)
                  else 0
                else 0 := by
          rw [Finset.sum_filter]
          have h1 :
              ∑ g : U, (if adj g z' ∧ z' ∉ J_raw g then
                  ((H.c_hi / H.c_lo ^ 3) / ((n : ℝ) * H.p ^ 2)) * a g else 0) =
                ∑ g ∈ Finset.univ.filter (fun g : Fin n => H.subH.Adj v g),
                  if hvg : H.subH.Adj v g then
                    if H.subH.Adj g z ∧ z ∉ Jv g then
                      ((H.c_hi / H.c_lo ^ 3) / ((n : ℝ) * H.p ^ 2)) * (S.DeltaScore g) ^ (-gamma q)
                    else 0
                  else 0 := by
            rw [Finset.sum_subtype (Finset.univ.filter (fun g : Fin n => H.subH.Adj v g))
              (p := fun g : Fin n => H.subH.Adj v g) (fun _ => by simp)]
            refine Finset.sum_congr rfl fun g _ => ?_
            have hmem_iff : z' ∈ J_raw g ↔ z ∈ Jv g.1 := by
              simp only [Jv, g.2, ↓reduceDIte, Finset.mem_image]
              constructor
              · intro hz; exact ⟨z', hz, rfl⟩
              · rintro ⟨w, hw, hweq⟩
                have : w = z' := Subtype.ext hweq
                rwa [← this]
            simp only [g.2, ↓reduceDIte, adj, z', a, Δ, hmem_iff]
          rw [h1, Finset.sum_filter]
          refine Finset.sum_congr rfl fun g _ => ?_
          by_cases hvg : H.subH.Adj v g <;> simp [hvg]
        rw [hsub_sum]
        refine Finset.sum_le_sum fun g _ => ?_
        by_cases hvg : H.subH.Adj v g
        · simp only [hvg, ↓reduceDIte]
          by_cases hzg : H.subH.Adj g z
          · by_cases hnot : z ∉ Jv g
            · simp only [hnot, hzg]
              have hratio := transP_mul_transP_div_nu_le H v z g
              rw [div_mul_eq_div_div, div_eq_mul_inv (H.transP v g * H.transP z g / H.nu g),
                ← Real.rpow_neg (le_of_lt (S.DeltaScore_pos g))]
              exact mul_le_mul_of_nonneg_right hratio
                (Real.rpow_nonneg (le_of_lt (S.DeltaScore_pos g)) _)
            · simp [hnot]
          · have hzg' : ¬H.subH.Adj z g := fun h => hzg (H.subH.symm.symm _ _ h)
            have hP0 : H.transP z g = 0 := by simp [PrunedHost.transP, hzg']
            simp [hzg, hP0]
        · have hP0 : H.transP v g = 0 := by simp [PrunedHost.transP, hvg]
          simp [hvg, hP0]
      refine le_trans hstep_sum ?_
      have hfac_nn : 0 ≤ (H.c_hi / H.c_lo ^ 3) / ((n : ℝ) * H.p ^ 2) :=
        div_nonneg (div_nonneg (le_of_lt hch_pos) (pow_nonneg (le_of_lt H.c_lo_pos) 3))
          (mul_nonneg (le_of_lt hn_pos) (sq_nonneg H.p))
      calc ((H.c_hi / H.c_lo ^ 3) / ((n : ℝ) * H.p ^ 2)) *
              ∑ g ∈ Finset.univ.filter (fun g : U => adj g z' ∧ z' ∉ J_raw g), a g
          ≤ ((H.c_hi / H.c_lo ^ 3) / ((n : ℝ) * H.p ^ 2)) * (2 * C_col) :=
            mul_le_mul_of_nonneg_left hcol hfac_nn
        _ = flowBoundConst H q := by
            dsimp only [C_col, flowBoundConst]
            have hnp2 : (n : ℝ) * H.p ^ 2 ≠ 0 := ne_of_gt (by positivity)
            field_simp [hnp2]
  choose J hJ_card hJ_sum using hper_v
  exact ⟨J, hJ_card, hJ_sum⟩

/-- Class-restricted form of `eq:flow` when `v` has host side `b_v`. -/
lemma flow_sum_nuClass_le {n q : ℕ} (H : PrunedHost n) (S : ScoreSystem H q)
    {J : Fin n → Fin n → Finset (Fin n)} {C_flow : ℝ}
    (hflow : ∀ v z : Fin n, z ≠ v →
      ∑ g : Fin n,
        (if z ∉ J v g then
          H.transP v g * H.transP z g / (H.nu g * (S.DeltaScore g) ^ (gamma q))
        else 0) ≤ C_flow)
    {b_v : Bool} {v z : Fin n} (hv_side : H.hostG.side v = b_v) (hzv : z ≠ v) :
    ∑ g : Fin n,
      (if z ∉ J v g then
        H.transP v g * H.transP z g / (H.nuClass (!b_v) g * (S.DeltaScore g) ^ (gamma q))
      else 0) ≤ C_flow := by
  have heq :
      ∑ g : Fin n,
        (if z ∉ J v g then
          H.transP v g * H.transP z g / (H.nuClass (!b_v) g * (S.DeltaScore g) ^ (gamma q))
        else 0) =
      ∑ g : Fin n,
        (if z ∉ J v g then
          H.transP v g * H.transP z g / (H.nu g * (S.DeltaScore g) ^ (gamma q))
        else 0) := by
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases hnot : z ∉ J v g
    · simp only [hnot]
      by_cases hvg : H.subH.Adj v g
      · have hg_side : H.hostG.side g = !b_v := by
          have hne := H.hostG.proper (H.subH_le hvg)
          rw [hv_side] at hne
          cases b_v <;> cases hg : H.hostG.side g <;> simp_all
        simp [PrunedHost.nuClass, hg_side]
      · have hP0 : H.transP v g = 0 := by classical simp [PrunedHost.transP, hvg]
        simp [hP0]
    · simp [hnot]
  rw [heq]
  exact hflow v z hzv

end FlowBound

/-! ## §5.3 Downward Side (`eq:down`) and §5.4 Upward Side -/

section BranchSides

/-- Downward branch comparison law `ρ_d(g, o) = σ_1(o) ν(g) R_o(g)` (`powers.tex`, §5.3). -/
noncomputable def downwardCompLaw {n : ℕ} {β : Type*} (H : PrunedHost n) (b_v : Bool)
    (L : Fin n → β → ℝ) (go : Fin n × β) : ℝ :=
  branchSigma1 H b_v L go.2 * H.nuClass (!b_v) go.1 * branchSmoothRatio H b_v L go.2 go.1

lemma downwardCompLaw_nonneg {n : ℕ} {β : Type*} (H : PrunedHost n) (b_v : Bool)
    {L : Fin n → β → ℝ} (hL : ∀ v o, 0 ≤ L v o) (go : Fin n × β) :
    0 ≤ downwardCompLaw H b_v L go :=
  mul_nonneg (mul_nonneg (branchSigma1_nonneg H b_v hL go.2) (H.nuClass_nonneg (!b_v) go.1))
    (le_trans (by norm_num) (half_le_branchSmoothRatio H b_v hL go.2 go.1))

lemma sum_branchSigma1_eq_one {n : ℕ} {β : Type*} [Fintype β] (H : PrunedHost n) (b_v : Bool)
    {L : Fin n → β → ℝ} (hL : ∀ v, IsProb (L v)) :
    ∑ o : β, branchSigma1 H b_v L o = 1 := by
  unfold branchSigma1
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, fun v => (hL v).2, mul_one]
  exact (H.nuClass_isProb b_v).2

theorem downwardCompLaw_isProb {n : ℕ} {β : Type*} [Fintype β] (H : PrunedHost n) (b_v : Bool)
    {L : Fin n → β → ℝ} (hL : ∀ v, IsProb (L v)) :
    IsProb (downwardCompLaw H b_v L) := by
  refine ⟨downwardCompLaw_nonneg H b_v (fun v o => (hL v).1 o), ?_⟩
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hinner : ∀ o : β,
      ∑ g : Fin n, downwardCompLaw H b_v L (g, o) = branchSigma1 H b_v L o := by
    intro o
    unfold downwardCompLaw
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rcases eq_or_lt_of_le (branchSigma1_nonneg H b_v (fun v o' => (hL v).1 o') o) with h0 | hpos
    · rw [← h0, zero_mul]
    · rw [sum_nuClass_mul_branchSmoothRatio_eq_one H b_v hpos, mul_one]
  simp_rw [hinner]
  exact sum_branchSigma1_eq_one H b_v hL

/-- **§5.3 Pointwise downward inequality (`eq:down`):**
under `eq:sort` (`Δ(g) ≤ Δ(X)` and `ℓ_o(g) ≥ ℓ_o(X) - ξ`) and `eq:either`
(`r_o(X) ≤ C_e * max(Δ(X), Δ(g))^γ`), we have
`Δ(g)^γ / R_o(g) ≤ (2 * max 1 ((1 + C_e) / 2)) * (T(X)^(γ + ξ) / R_o(X))`
(`powers.tex`, lines 904–909). -/
theorem eq_down {n q : ℕ} {β : Type*} (H : PrunedHost n) (S : ScoreSystem H q) (b_v : Bool)
    {L : Fin n → β → ℝ} (hL : ∀ v o, 0 ≤ L v o)
    {ξ C_e : ℝ} (hCe : 0 ≤ C_e) (o : β) (X g : Fin n)
    (hΔ_le : S.DeltaScore g ≤ S.DeltaScore X)
    (hslope : branchLogSlope H S b_v L o X - ξ ≤ branchLogSlope H S b_v L o g)
    (heither : branchLikRatio H b_v L o X ≤
      C_e * (max (S.DeltaScore X) (S.DeltaScore g)) ^ (gamma q)) :
    (S.DeltaScore g) ^ (gamma q) / branchSmoothRatio H b_v L o g ≤
      (2 * max 1 ((1 + C_e) / 2)) *
        ((S.TScore X) ^ (gamma q + ξ) / branchSmoothRatio H b_v L o X) := by
  have hγ_pos : 0 < gamma q := gamma_pos S.q_ge_two
  have hTg_pos : 0 < S.TScore g := S.TScore_pos g
  have hTX_pos : 0 < S.TScore X := S.TScore_pos X
  have hTX_ge1 : (1 : ℝ) ≤ S.TScore X := by linarith [S.two_le_TScore X]
  have hRg_pos : 0 < branchSmoothRatio H b_v L o g :=
    lt_of_lt_of_le (by norm_num) (half_le_branchSmoothRatio H b_v hL o g)
  have hRX_pos : 0 < branchSmoothRatio H b_v L o X :=
    lt_of_lt_of_le (by norm_num) (half_le_branchSmoothRatio H b_v hL o X)
  have hTg_le_TX : S.TScore g ≤ S.TScore X := max_le_max_left 2 hΔ_le
  have hmax_eq : max (S.DeltaScore X) (S.DeltaScore g) = S.DeltaScore X := max_eq_left hΔ_le
  rw [hmax_eq] at heither
  have hlow_g := TScore_rpow_logSlope_le_two_mul_smooth H S b_v hL o g
  have hup_X := smooth_le_const_mul_TScore_rpow_logSlope H S b_v hL o X hCe heither
  have hslope_le_γ : branchLogSlope H S b_v L o g ≤ gamma q :=
    (branchLogSlope_mem_Icc H S b_v L o g).2
  set K : ℝ := max 1 ((1 + C_e) / 2)
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have h1 : (S.DeltaScore g) ^ (gamma q) / branchSmoothRatio H b_v L o g ≤
      2 * (S.TScore g) ^ (gamma q - branchLogSlope H S b_v L o g) := by
    have hΔT : (S.DeltaScore g) ^ (gamma q) ≤ (S.TScore g) ^ (gamma q) :=
      Real.rpow_le_rpow (le_of_lt (S.DeltaScore_pos g)) (S.DeltaScore_le_TScore g) (le_of_lt hγ_pos)
    have hTpow_pos : 0 < (S.TScore g) ^ (branchLogSlope H S b_v L o g) :=
      Real.rpow_pos_of_pos hTg_pos _
    rw [div_le_iff₀ hRg_pos]
    calc (S.DeltaScore g) ^ (gamma q)
        ≤ (S.TScore g) ^ (gamma q) := hΔT
      _ = (S.TScore g) ^ (gamma q - branchLogSlope H S b_v L o g) *
            (S.TScore g) ^ (branchLogSlope H S b_v L o g) := by
          rw [← Real.rpow_add hTg_pos, sub_add_cancel]
      _ = (2 * (S.TScore g) ^ (gamma q - branchLogSlope H S b_v L o g)) *
            ((S.TScore g) ^ (branchLogSlope H S b_v L o g) / 2) := by ring
      _ ≤ (2 * (S.TScore g) ^ (gamma q - branchLogSlope H S b_v L o g)) *
            branchSmoothRatio H b_v L o g :=
          mul_le_mul_of_nonneg_left hlow_g (by positivity)
  have h2 : (S.TScore g) ^ (gamma q - branchLogSlope H S b_v L o g) ≤
      (S.TScore X) ^ (gamma q + ξ - branchLogSlope H S b_v L o X) := by
    calc (S.TScore g) ^ (gamma q - branchLogSlope H S b_v L o g)
        ≤ (S.TScore X) ^ (gamma q - branchLogSlope H S b_v L o g) :=
          Real.rpow_le_rpow (le_of_lt hTg_pos) hTg_le_TX (by linarith)
      _ ≤ (S.TScore X) ^ (gamma q + ξ - branchLogSlope H S b_v L o X) :=
          Real.rpow_le_rpow_of_exponent_le hTX_ge1 (by linarith)
  have h3 : (S.TScore X) ^ (gamma q + ξ - branchLogSlope H S b_v L o X) ≤
      K * ((S.TScore X) ^ (gamma q + ξ) / branchSmoothRatio H b_v L o X) := by
    rw [Real.rpow_sub hTX_pos]
    have hTpowX_pos : 0 < (S.TScore X) ^ (branchLogSlope H S b_v L o X) :=
      Real.rpow_pos_of_pos hTX_pos _
    have hdiv : branchSmoothRatio H b_v L o X / K ≤
        (S.TScore X) ^ (branchLogSlope H S b_v L o X) :=
      (div_le_iff₀' hK_pos).mpr hup_X
    calc (S.TScore X) ^ (gamma q + ξ) / (S.TScore X) ^ (branchLogSlope H S b_v L o X)
        ≤ (S.TScore X) ^ (gamma q + ξ) / (branchSmoothRatio H b_v L o X / K) :=
          div_le_div_of_nonneg_left (by positivity) (div_pos hRX_pos hK_pos) hdiv
      _ = K * ((S.TScore X) ^ (gamma q + ξ) / branchSmoothRatio H b_v L o X) := by
          field_simp [ne_of_gt hRX_pos, ne_of_gt hK_pos]
  calc (S.DeltaScore g) ^ (gamma q) / branchSmoothRatio H b_v L o g
      ≤ 2 * (S.TScore g) ^ (gamma q - branchLogSlope H S b_v L o g) := h1
    _ ≤ 2 * (S.TScore X) ^ (gamma q + ξ - branchLogSlope H S b_v L o X) :=
        mul_le_mul_of_nonneg_left h2 (by norm_num)
    _ ≤ 2 * (K * ((S.TScore X) ^ (gamma q + ξ) / branchSmoothRatio H b_v L o X)) :=
        mul_le_mul_of_nonneg_left h3 (by norm_num)
    _ = (2 * K) * ((S.TScore X) ^ (gamma q + ξ) / branchSmoothRatio H b_v L o X) := by ring

/-- Paired weighted sum for a downward branch at fixed centres `X, X'` (`powers.tex`, §5.3). -/
noncomputable def downwardPairedSum {n q : ℕ} {β : Type*} [Fintype β]
    (H : PrunedHost n) (S : ScoreSystem H q) (b_v : Bool) (L : Fin n → β → ℝ)
    (α : ℝ) (J : Fin n → Fin n → Finset (Fin n)) (Good : Fin n → Fin n → β → Prop)
    (X X' : Fin n) : ℝ := by
  classical
  exact ∑ go : Fin n × β,
    if 0 < downwardCompLaw H b_v L go then
      (∑ v : Fin n, ∑ z : Fin n,
        if z ≠ v ∧ z ∉ J v go.1 ∧ Good X go.1 go.2 ∧ Good X' go.1 go.2 then
          ((S.TScore X) ^ (-(α / 2)) * H.transP X v * H.transP v go.1 * L v go.2) *
          ((S.TScore X') ^ (-(α / 2)) * H.transP X' z * H.transP z go.1 * L z go.2)
        else 0) / downwardCompLaw H b_v L go
    else 0

/-- **§5.3 Paired downward branch bound:**
at two fixed centres `X, X'` on side `!b_v`, the paired sum over allowed pairs `(v, z)` and
shared observations `(g, o)` weighted by `T(X)^{-α/2} T(X')^{-α/2}` and divided by
`ρ_d(g, o) = σ_1(o) ν(g) R_o(g)` is at most `2 * C_flow * C_d` (`powers.tex`, lines 911–929). -/
theorem downward_branch_paired_bound {n q : ℕ} {β : Type*} [Fintype β]
    (H : PrunedHost n) (S : ScoreSystem H q) (b_v : Bool)
    {L : Fin n → β → ℝ} (hL : ∀ v, IsProb (L v))
    (α : ℝ) (J : Fin n → Fin n → Finset (Fin n))
    {C_flow C_d : ℝ} (hCflow : 0 ≤ C_flow) (hCd : 0 ≤ C_d)
    (hflow : ∀ v z : Fin n, z ≠ v →
      ∑ g : Fin n,
        (if z ∉ J v g then
          H.transP v g * H.transP z g / (H.nu g * (S.DeltaScore g) ^ (gamma q))
        else 0) ≤ C_flow)
    (Good : Fin n → Fin n → β → Prop)
    (hdown : ∀ u g o, Good u g o →
      (S.DeltaScore g) ^ (gamma q) / branchSmoothRatio H b_v L o g ≤
        C_d * ((S.TScore u) ^ α / branchSmoothRatio H b_v L o u))
    (X X' : Fin n) (hX_side : H.hostG.side X = !b_v) (hX'_side : H.hostG.side X' = !b_v) :
    downwardPairedSum H S b_v L α J Good X X' ≤ 2 * C_flow * C_d := by
  classical
  unfold downwardPairedSum
  have hTX_pos : 0 < S.TScore X := S.TScore_pos X
  have hTX'_pos : 0 < S.TScore X' := S.TScore_pos X'
  have hTX_half : ((S.TScore X) ^ (-(α / 2))) ^ 2 = (S.TScore X) ^ (-α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hTX_pos)]
    congr 1; push_cast; ring
  have hTX'_half : ((S.TScore X') ^ (-(α / 2))) ^ 2 = (S.TScore X') ^ (-α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hTX'_pos)]
    congr 1; push_cast; ring
  -- Rewrite outer sum as `∑ o, ∑ v, ∑ z, ∑ g`.
  have hrewrite :
      ∑ go : Fin n × β,
        (if 0 < downwardCompLaw H b_v L go then
          (∑ v : Fin n, ∑ z : Fin n,
            if z ≠ v ∧ z ∉ J v go.1 ∧ Good X go.1 go.2 ∧ Good X' go.1 go.2 then
              ((S.TScore X) ^ (-(α / 2)) * H.transP X v * H.transP v go.1 * L v go.2) *
              ((S.TScore X') ^ (-(α / 2)) * H.transP X' z * H.transP z go.1 * L z go.2)
            else 0) / downwardCompLaw H b_v L go
        else 0) =
      ∑ o : β,
        if 0 < branchSigma1 H b_v L o then
          (branchSigma1 H b_v L o)⁻¹ *
            ∑ v : Fin n, ∑ z : Fin n,
              (H.transP X v * L v o) * (H.transP X' z * L z o) *
                if z ≠ v then
                  ∑ g : Fin n,
                    if z ∉ J v g ∧ Good X g o ∧ Good X' g o ∧ 0 < H.nuClass (!b_v) g then
                      ((S.TScore X) ^ (-(α / 2)) * (S.TScore X') ^ (-(α / 2))) *
                        (H.transP v g * H.transP z g /
                          (H.nuClass (!b_v) g * branchSmoothRatio H b_v L o g))
                    else 0
                else 0
        else 0 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun o _ => ?_
    by_cases hσ : 0 < branchSigma1 H b_v L o
    · simp only [hσ, ↓reduceIte]
      have hpos_iff : ∀ g : Fin n,
          0 < downwardCompLaw H b_v L (g, o) ↔ 0 < H.nuClass (!b_v) g := by
        intro g
        unfold downwardCompLaw
        have hRg : 0 < branchSmoothRatio H b_v L o g :=
          lt_of_lt_of_le (by norm_num) (half_le_branchSmoothRatio H b_v (fun w o' => (hL w).1 o') o g)
        constructor
        · intro h
          by_contra hnu
          have h0 : H.nuClass (!b_v) g = 0 := le_antisymm (not_lt.mp hnu) (H.nuClass_nonneg _ _)
          rw [h0, mul_zero, zero_mul] at h
          exact lt_irrefl 0 h
        · intro hnu; exact mul_pos (mul_pos hσ hnu) hRg
      simp_rw [hpos_iff]
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      trans (∑ v : Fin n, ∑ g : Fin n, ∑ z : Fin n,
        (if 0 < H.nuClass (!b_v) g then
          (if z ≠ v ∧ z ∉ J v g ∧ Good X g o ∧ Good X' g o then
            ((S.TScore X) ^ (-(α / 2)) * H.transP X v * H.transP v g * L v o) *
            ((S.TScore X') ^ (-(α / 2)) * H.transP X' z * H.transP z g * L z o)
          else 0) / downwardCompLaw H b_v L (g, o)
        else 0))
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun g _ => ?_
        by_cases hnu : 0 < H.nuClass (!b_v) g
        · simp only [hnu, ↓reduceIte]
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_div]
        · simp [hnu]
      · refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hzv : z ≠ v
        · have hite : (if z ≠ v then
              ∑ g : Fin n,
                if z ∉ J v g ∧ Good X g o ∧ Good X' g o ∧ 0 < H.nuClass (!b_v) g then
                  ((S.TScore X) ^ (-(α / 2)) * (S.TScore X') ^ (-(α / 2))) *
                    (H.transP v g * H.transP z g /
                      (H.nuClass (!b_v) g * branchSmoothRatio H b_v L o g))
                else 0
            else 0) =
              ∑ g : Fin n,
                if z ∉ J v g ∧ Good X g o ∧ Good X' g o ∧ 0 < H.nuClass (!b_v) g then
                  ((S.TScore X) ^ (-(α / 2)) * (S.TScore X') ^ (-(α / 2))) *
                    (H.transP v g * H.transP z g /
                      (H.nuClass (!b_v) g * branchSmoothRatio H b_v L o g))
                else 0 := by split_ifs; rfl
          rw [hite, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun g _ => ?_
          split_ifs
          all_goals try tauto
          · unfold downwardCompLaw; dsimp only; ring
          all_goals simp only [zero_div, mul_zero]
        · have hite : (if z ≠ v then
              ∑ g : Fin n,
                if z ∉ J v g ∧ Good X g o ∧ Good X' g o ∧ 0 < H.nuClass (!b_v) g then
                  ((S.TScore X) ^ (-(α / 2)) * (S.TScore X') ^ (-(α / 2))) *
                    (H.transP v g * H.transP z g /
                      (H.nuClass (!b_v) g * branchSmoothRatio H b_v L o g))
                else 0
            else 0) = 0 := by split_ifs; rfl
          rw [hite, mul_zero, mul_zero]
          refine Finset.sum_eq_zero fun g _ => ?_
          split_ifs
          all_goals try tauto
          all_goals simp only [zero_div]
    · simp only [hσ, ↓reduceIte]
      have hσ0 : branchSigma1 H b_v L o = 0 :=
        le_antisymm (not_lt.mp hσ) (branchSigma1_nonneg H b_v (fun w o' => (hL w).1 o') o)
      refine Finset.sum_eq_zero fun g _ => ?_
      have h0 : ¬(0 < downwardCompLaw H b_v L (g, o)) := by
        unfold downwardCompLaw; simp [hσ0]
      simp [h0]
  rw [hrewrite]
  -- Bound the inner `g`-sum for each `(o, v, z)` with `z ≠ v` and `H.hostG.side v = b_v`.
  have hg_bound : ∀ o v z, H.hostG.side v = b_v → z ≠ v →
      ∑ g : Fin n,
        (if z ∉ J v g ∧ Good X g o ∧ Good X' g o ∧ 0 < H.nuClass (!b_v) g then
          ((S.TScore X) ^ (-(α / 2)) * (S.TScore X') ^ (-(α / 2))) *
            (H.transP v g * H.transP z g /
              (H.nuClass (!b_v) g * branchSmoothRatio H b_v L o g))
        else 0) ≤
      C_flow * C_d / Real.sqrt (branchSmoothRatio H b_v L o X * branchSmoothRatio H b_v L o X') := by
    intro o v z hv_side hzv
    have hRX_pos : 0 < branchSmoothRatio H b_v L o X :=
      lt_of_lt_of_le (by norm_num) (half_le_branchSmoothRatio H b_v (fun w o' => (hL w).1 o') o X)
    have hRX'_pos : 0 < branchSmoothRatio H b_v L o X' :=
      lt_of_lt_of_le (by norm_num) (half_le_branchSmoothRatio H b_v (fun w o' => (hL w).1 o') o X')
    have hpt : ∀ g : Fin n,
        (if z ∉ J v g ∧ Good X g o ∧ Good X' g o ∧ 0 < H.nuClass (!b_v) g then
          ((S.TScore X) ^ (-(α / 2)) * (S.TScore X') ^ (-(α / 2))) *
            (H.transP v g * H.transP z g /
              (H.nuClass (!b_v) g * branchSmoothRatio H b_v L o g))
        else 0) ≤
        (C_d / Real.sqrt (branchSmoothRatio H b_v L o X * branchSmoothRatio H b_v L o X')) *
          (if z ∉ J v g then
            H.transP v g * H.transP z g / (H.nuClass (!b_v) g * (S.DeltaScore g) ^ (gamma q))
          else 0) := by
      intro g
      by_cases hcond : z ∉ J v g ∧ Good X g o ∧ Good X' g o ∧ 0 < H.nuClass (!b_v) g
      · rcases hcond with ⟨hnot, hGX, hGX', hnu⟩
        simp only [hnot, hGX, hGX', hnu, and_self]
        have hd1 := hdown X g o hGX
        have hd2 := hdown X' g o hGX'
        have hRg_pos : 0 < branchSmoothRatio H b_v L o g :=
          lt_of_lt_of_le (by norm_num)
            (half_le_branchSmoothRatio H b_v (fun w o' => (hL w).1 o') o g)
        have hΔγ_pos : 0 < (S.DeltaScore g) ^ (gamma q) :=
          Real.rpow_pos_of_pos (S.DeltaScore_pos g) _
        have hsq1 :
            (S.TScore X) ^ (-α) * ((S.DeltaScore g) ^ (gamma q) / branchSmoothRatio H b_v L o g) ≤
              C_d / branchSmoothRatio H b_v L o X := by
          calc (S.TScore X) ^ (-α) * ((S.DeltaScore g) ^ (gamma q) / branchSmoothRatio H b_v L o g)
              ≤ (S.TScore X) ^ (-α) * (C_d * ((S.TScore X) ^ α / branchSmoothRatio H b_v L o X)) :=
                mul_le_mul_of_nonneg_left hd1 (by positivity)
            _ = C_d * (((S.TScore X) ^ (-α) * (S.TScore X) ^ α) / branchSmoothRatio H b_v L o X) := by
                ring
            _ = C_d / branchSmoothRatio H b_v L o X := by
                rw [← Real.rpow_add hTX_pos, neg_add_cancel, Real.rpow_zero, one_div, div_eq_mul_inv]
        have hsq2 :
            (S.TScore X') ^ (-α) * ((S.DeltaScore g) ^ (gamma q) / branchSmoothRatio H b_v L o g) ≤
              C_d / branchSmoothRatio H b_v L o X' := by
          calc (S.TScore X') ^ (-α) * ((S.DeltaScore g) ^ (gamma q) / branchSmoothRatio H b_v L o g)
              ≤ (S.TScore X') ^ (-α) *
                  (C_d * ((S.TScore X') ^ α / branchSmoothRatio H b_v L o X')) :=
                mul_le_mul_of_nonneg_left hd2 (by positivity)
            _ = C_d * (((S.TScore X') ^ (-α) * (S.TScore X') ^ α) /
                  branchSmoothRatio H b_v L o X') := by ring
            _ = C_d / branchSmoothRatio H b_v L o X' := by
                rw [← Real.rpow_add hTX'_pos, neg_add_cancel, Real.rpow_zero, one_div, div_eq_mul_inv]
        have hprod_sq :
            (((S.TScore X) ^ (-(α / 2)) * (S.TScore X') ^ (-(α / 2))) *
              ((S.DeltaScore g) ^ (gamma q) / branchSmoothRatio H b_v L o g)) ^ 2 ≤
            (C_d / Real.sqrt (branchSmoothRatio H b_v L o X * branchSmoothRatio H b_v L o X')) ^ 2 := by
          have hlhs_sq :
              (((S.TScore X) ^ (-(α / 2)) * (S.TScore X') ^ (-(α / 2))) *
                ((S.DeltaScore g) ^ (gamma q) / branchSmoothRatio H b_v L o g)) ^ 2 =
              ((S.TScore X) ^ (-α) * ((S.DeltaScore g) ^ (gamma q) / branchSmoothRatio H b_v L o g)) *
              ((S.TScore X') ^ (-α) * ((S.DeltaScore g) ^ (gamma q) / branchSmoothRatio H b_v L o g)) := by
            rw [mul_pow, mul_pow, hTX_half, hTX'_half]; ring
          have hrhs_sq :
              (C_d / Real.sqrt (branchSmoothRatio H b_v L o X * branchSmoothRatio H b_v L o X')) ^ 2 =
              (C_d / branchSmoothRatio H b_v L o X) * (C_d / branchSmoothRatio H b_v L o X') := by
            rw [div_pow, Real.sq_sqrt (mul_nonneg (le_of_lt hRX_pos) (le_of_lt hRX'_pos))]
            ring
          rw [hlhs_sq, hrhs_sq]
          exact mul_le_mul hsq1 hsq2 (by positivity) (by positivity)
        have hsqrt_le :
            ((S.TScore X) ^ (-(α / 2)) * (S.TScore X') ^ (-(α / 2))) *
              ((S.DeltaScore g) ^ (gamma q) / branchSmoothRatio H b_v L o g) ≤
            C_d / Real.sqrt (branchSmoothRatio H b_v L o X * branchSmoothRatio H b_v L o X') := by
          have h := Real.sqrt_le_sqrt hprod_sq
          rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at h
        have hbase_nn :
            0 ≤ H.transP v g * H.transP z g / (H.nuClass (!b_v) g * (S.DeltaScore g) ^ (gamma q)) :=
          div_nonneg (mul_nonneg (H.transP_nonneg _ _) (H.transP_nonneg _ _))
            (mul_nonneg (le_of_lt hnu) (le_of_lt hΔγ_pos))
        calc ((S.TScore X) ^ (-(α / 2)) * (S.TScore X') ^ (-(α / 2))) *
                (H.transP v g * H.transP z g /
                  (H.nuClass (!b_v) g * branchSmoothRatio H b_v L o g))
            = (((S.TScore X) ^ (-(α / 2)) * (S.TScore X') ^ (-(α / 2))) *
                ((S.DeltaScore g) ^ (gamma q) / branchSmoothRatio H b_v L o g)) *
                (H.transP v g * H.transP z g / (H.nuClass (!b_v) g * (S.DeltaScore g) ^ (gamma q))) := by
              field_simp [ne_of_gt hnu, ne_of_gt hRg_pos, ne_of_gt hΔγ_pos]
          _ ≤ (C_d / Real.sqrt (branchSmoothRatio H b_v L o X * branchSmoothRatio H b_v L o X')) *
                (H.transP v g * H.transP z g / (H.nuClass (!b_v) g * (S.DeltaScore g) ^ (gamma q))) :=
              mul_le_mul_of_nonneg_right hsqrt_le hbase_nn
      · simp only [hcond, ↓reduceIte]
        have hfac : 0 ≤ C_d / Real.sqrt (branchSmoothRatio H b_v L o X * branchSmoothRatio H b_v L o X') :=
          by positivity
        split_ifs
        · rw [mul_zero]
        · exact mul_nonneg hfac (div_nonneg (mul_nonneg (H.transP_nonneg _ _) (H.transP_nonneg _ _))
            (mul_nonneg (H.nuClass_nonneg _ _) (Real.rpow_nonneg (le_of_lt (S.DeltaScore_pos g)) _)))
    calc ∑ g : Fin n,
            (if z ∉ J v g ∧ Good X g o ∧ Good X' g o ∧ 0 < H.nuClass (!b_v) g then
              ((S.TScore X) ^ (-(α / 2)) * (S.TScore X') ^ (-(α / 2))) *
                (H.transP v g * H.transP z g /
                  (H.nuClass (!b_v) g * branchSmoothRatio H b_v L o g))
            else 0)
        ≤ ∑ g : Fin n,
            (C_d / Real.sqrt (branchSmoothRatio H b_v L o X * branchSmoothRatio H b_v L o X')) *
              (if z ∉ J v g then
                H.transP v g * H.transP z g / (H.nuClass (!b_v) g * (S.DeltaScore g) ^ (gamma q))
              else 0) := Finset.sum_le_sum fun g _ => hpt g
      _ = (C_d / Real.sqrt (branchSmoothRatio H b_v L o X * branchSmoothRatio H b_v L o X')) *
            ∑ g : Fin n,
              (if z ∉ J v g then
                H.transP v g * H.transP z g / (H.nuClass (!b_v) g * (S.DeltaScore g) ^ (gamma q))
              else 0) := (Finset.mul_sum _ _ _).symm
      _ ≤ (C_d / Real.sqrt (branchSmoothRatio H b_v L o X * branchSmoothRatio H b_v L o X')) *
            C_flow :=
          mul_le_mul_of_nonneg_left (flow_sum_nuClass_le H S hflow hv_side hzv) (by positivity)
      _ = C_flow * C_d /
            Real.sqrt (branchSmoothRatio H b_v L o X * branchSmoothRatio H b_v L o X') := by ring
  -- Bound each `o` term by `2 * C_flow * C_d * σ_1(o) * √(r_o(X) * r_o(X'))`.
  have ho_bound : ∀ o : β,
      (if 0 < branchSigma1 H b_v L o then
        (branchSigma1 H b_v L o)⁻¹ *
          ∑ v : Fin n, ∑ z : Fin n,
            (H.transP X v * L v o) * (H.transP X' z * L z o) *
              if z ≠ v then
                ∑ g : Fin n,
                  if z ∉ J v g ∧ Good X g o ∧ Good X' g o ∧ 0 < H.nuClass (!b_v) g then
                    ((S.TScore X) ^ (-(α / 2)) * (S.TScore X') ^ (-(α / 2))) *
                      (H.transP v g * H.transP z g /
                        (H.nuClass (!b_v) g * branchSmoothRatio H b_v L o g))
                  else 0
              else 0
      else 0) ≤
      (2 * C_flow * C_d) *
        (branchSigma1 H b_v L o *
          Real.sqrt (branchLikRatio H b_v L o X * branchLikRatio H b_v L o X')) := by
    intro o
    by_cases hσ : 0 < branchSigma1 H b_v L o
    · simp only [hσ, ↓reduceIte]
      have hRX_pos : 0 < branchSmoothRatio H b_v L o X :=
        lt_of_lt_of_le (by norm_num) (half_le_branchSmoothRatio H b_v (fun w o' => (hL w).1 o') o X)
      have hRX'_pos : 0 < branchSmoothRatio H b_v L o X' :=
        lt_of_lt_of_le (by norm_num) (half_le_branchSmoothRatio H b_v (fun w o' => (hL w).1 o') o X')
      have hsum_vz :
          ∑ v : Fin n, ∑ z : Fin n,
            (H.transP X v * L v o) * (H.transP X' z * L z o) *
              (if z ≠ v then
                ∑ g : Fin n,
                  if z ∉ J v g ∧ Good X g o ∧ Good X' g o ∧ 0 < H.nuClass (!b_v) g then
                    ((S.TScore X) ^ (-(α / 2)) * (S.TScore X') ^ (-(α / 2))) *
                      (H.transP v g * H.transP z g /
                        (H.nuClass (!b_v) g * branchSmoothRatio H b_v L o g))
                  else 0
              else 0) ≤
          (∑ v : Fin n, H.transP X v * L v o) * (∑ z : Fin n, H.transP X' z * L z o) *
            (C_flow * C_d /
              Real.sqrt (branchSmoothRatio H b_v L o X * branchSmoothRatio H b_v L o X')) := by
        have hstep_vz : ∀ v z : Fin n,
            (H.transP X v * L v o) * (H.transP X' z * L z o) *
              (if z ≠ v then
                ∑ g : Fin n,
                  if z ∉ J v g ∧ Good X g o ∧ Good X' g o ∧ 0 < H.nuClass (!b_v) g then
                    ((S.TScore X) ^ (-(α / 2)) * (S.TScore X') ^ (-(α / 2))) *
                      (H.transP v g * H.transP z g /
                        (H.nuClass (!b_v) g * branchSmoothRatio H b_v L o g))
                  else 0
              else 0) ≤
            (H.transP X v * L v o) * (H.transP X' z * L z o) *
              (C_flow * C_d /
                Real.sqrt (branchSmoothRatio H b_v L o X * branchSmoothRatio H b_v L o X')) := by
          intro v z
          have hwt_nn : 0 ≤ (H.transP X v * L v o) * (H.transP X' z * L z o) :=
            mul_nonneg (mul_nonneg (H.transP_nonneg _ _) ((hL v).1 o))
              (mul_nonneg (H.transP_nonneg _ _) ((hL z).1 o))
          by_cases hXv : H.subH.Adj X v
          · have hv_side : H.hostG.side v = b_v := side_eq_of_adj_not H hX_side hXv
            refine mul_le_mul_of_nonneg_left ?_ hwt_nn
            split_ifs with hzv
            · exact hg_bound o v z hv_side hzv
            · positivity
          · have hP0 : H.transP X v = 0 := by simp [PrunedHost.transP, hXv]
            rw [hP0, zero_mul, zero_mul, zero_mul, zero_mul]
        calc ∑ v : Fin n, ∑ z : Fin n, _
            ≤ ∑ v : Fin n, ∑ z : Fin n,
                (H.transP X v * L v o) * (H.transP X' z * L z o) *
                  (C_flow * C_d /
                    Real.sqrt (branchSmoothRatio H b_v L o X * branchSmoothRatio H b_v L o X')) :=
              Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun z _ => hstep_vz v z
          _ = (∑ v : Fin n, H.transP X v * L v o) * (∑ z : Fin n, H.transP X' z * L z o) *
                (C_flow * C_d /
                  Real.sqrt (branchSmoothRatio H b_v L o X * branchSmoothRatio H b_v L o X')) := by
              simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
              rw [← Finset.sum_mul]
      have hlik_X : ∑ v : Fin n, H.transP X v * L v o =
          branchSigma1 H b_v L o * branchLikRatio H b_v L o X := by
        unfold branchLikRatio; rw [mul_div_cancel₀ _ (ne_of_gt hσ)]
      have hlik_X' : ∑ z : Fin n, H.transP X' z * L z o =
          branchSigma1 H b_v L o * branchLikRatio H b_v L o X' := by
        unfold branchLikRatio; rw [mul_div_cancel₀ _ (ne_of_gt hσ)]
      have hrX_nn : 0 ≤ branchLikRatio H b_v L o X :=
        branchLikRatio_nonneg H b_v (fun w o' => (hL w).1 o') o X
      have hrX'_nn : 0 ≤ branchLikRatio H b_v L o X' :=
        branchLikRatio_nonneg H b_v (fun w o' => (hL w).1 o') o X'
      have hratio_le :
          (branchLikRatio H b_v L o X * branchLikRatio H b_v L o X') /
            Real.sqrt (branchSmoothRatio H b_v L o X * branchSmoothRatio H b_v L o X') ≤
          2 * Real.sqrt (branchLikRatio H b_v L o X * branchLikRatio H b_v L o X') := by
        have hsq :
            ((branchLikRatio H b_v L o X * branchLikRatio H b_v L o X') /
              Real.sqrt (branchSmoothRatio H b_v L o X * branchSmoothRatio H b_v L o X')) ^ 2 ≤
            (2 * Real.sqrt (branchLikRatio H b_v L o X * branchLikRatio H b_v L o X')) ^ 2 := by
          rw [div_pow, mul_pow, mul_pow,
            Real.sq_sqrt (mul_nonneg (le_of_lt hRX_pos) (le_of_lt hRX'_pos)),
            Real.sq_sqrt (mul_nonneg hrX_nn hrX'_nn)]
          rw [div_le_iff₀ (mul_pos hRX_pos hRX'_pos)]
          have h1 := branchLikRatio_le_two_mul_smooth H b_v L o X
          have h2 := branchLikRatio_le_two_mul_smooth H b_v L o X'
          have h12 : branchLikRatio H b_v L o X * branchLikRatio H b_v L o X' ≤
              (2 * branchSmoothRatio H b_v L o X) * (2 * branchSmoothRatio H b_v L o X') :=
            mul_le_mul h1 h2 hrX'_nn (by linarith)
          have hmul := mul_le_mul_of_nonneg_left h12 (mul_nonneg hrX_nn hrX'_nn)
          nlinarith
        have h := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at h
      calc (branchSigma1 H b_v L o)⁻¹ *
              ∑ v : Fin n, ∑ z : Fin n,
                (H.transP X v * L v o) * (H.transP X' z * L z o) *
                  (if z ≠ v then
                    ∑ g : Fin n,
                      if z ∉ J v g ∧ Good X g o ∧ Good X' g o ∧ 0 < H.nuClass (!b_v) g then
                        ((S.TScore X) ^ (-(α / 2)) * (S.TScore X') ^ (-(α / 2))) *
                          (H.transP v g * H.transP z g /
                            (H.nuClass (!b_v) g * branchSmoothRatio H b_v L o g))
                      else 0
                  else 0)
          ≤ (branchSigma1 H b_v L o)⁻¹ *
              ((∑ v : Fin n, H.transP X v * L v o) * (∑ z : Fin n, H.transP X' z * L z o) *
                (C_flow * C_d /
                  Real.sqrt (branchSmoothRatio H b_v L o X * branchSmoothRatio H b_v L o X'))) :=
            mul_le_mul_of_nonneg_left hsum_vz (inv_nonneg.mpr (le_of_lt hσ))
        _ = (C_flow * C_d) * branchSigma1 H b_v L o *
              ((branchLikRatio H b_v L o X * branchLikRatio H b_v L o X') /
                Real.sqrt (branchSmoothRatio H b_v L o X * branchSmoothRatio H b_v L o X')) := by
            rw [hlik_X, hlik_X']
            field_simp [ne_of_gt hσ]
        _ ≤ (C_flow * C_d) * branchSigma1 H b_v L o *
              (2 * Real.sqrt (branchLikRatio H b_v L o X * branchLikRatio H b_v L o X')) :=
            mul_le_mul_of_nonneg_left hratio_le (by positivity)
        _ = (2 * C_flow * C_d) *
              (branchSigma1 H b_v L o *
                Real.sqrt (branchLikRatio H b_v L o X * branchLikRatio H b_v L o X')) := by ring
    · simp only [hσ, ↓reduceIte]
      exact mul_nonneg (by positivity)
        (mul_nonneg (branchSigma1_nonneg H b_v (fun w o' => (hL w).1 o') o) (Real.sqrt_nonneg _))
  -- Helper: `∑ o, σ_1(o) r_o(u) ≤ 1` for any `u` on side `!b_v`.
  have hsum_lik_le_one : ∀ u : Fin n, H.hostG.side u = !b_v →
      ∑ o : β, branchSigma1 H b_v L o * branchLikRatio H b_v L o u ≤ 1 := by
    intro u hu_side
    by_cases hu_deg : 0 < H.degH u
    · exact le_of_eq (sum_branchSigma1_mul_branchLikRatio_eq_one H b_v hL hu_deg hu_side)
    · have hzero : ∀ o : β, branchLikRatio H b_v L o u = 0 := by
        intro o
        unfold branchLikRatio
        have hnum : ∑ v : Fin n, H.transP u v * L v o = 0 := by
          refine Finset.sum_eq_zero fun v _ => ?_
          have hnot : ¬H.subH.Adj u v := fun hadj => hu_deg (H.degH_pos_of_adj hadj)
          have hP0 : H.transP u v = 0 := by simp [PrunedHost.transP, hnot]
          rw [hP0, zero_mul]
        rw [hnum, zero_div]
      simp [hzero]
  have hcs := sum_mul_sqrt_le (Finset.univ : Finset β)
    (w := fun o => branchSigma1 H b_v L o)
    (f := fun o => branchLikRatio H b_v L o X)
    (g := fun o => branchLikRatio H b_v L o X')
    (fun o _ => branchSigma1_nonneg H b_v (fun w o' => (hL w).1 o') o)
    (fun o _ => branchLikRatio_nonneg H b_v (fun w o' => (hL w).1 o') o X)
    (fun o _ => branchLikRatio_nonneg H b_v (fun w o' => (hL w).1 o') o X')
  have hcs_le1 :
      ∑ o : β, branchSigma1 H b_v L o *
          Real.sqrt (branchLikRatio H b_v L o X * branchLikRatio H b_v L o X') ≤ 1 := by
    calc ∑ o : β, branchSigma1 H b_v L o *
            Real.sqrt (branchLikRatio H b_v L o X * branchLikRatio H b_v L o X')
        ≤ Real.sqrt (∑ o : β, branchSigma1 H b_v L o * branchLikRatio H b_v L o X) *
            Real.sqrt (∑ o : β, branchSigma1 H b_v L o * branchLikRatio H b_v L o X') := hcs
      _ ≤ Real.sqrt 1 * Real.sqrt 1 :=
          mul_le_mul (Real.sqrt_le_sqrt (hsum_lik_le_one X hX_side))
            (Real.sqrt_le_sqrt (hsum_lik_le_one X' hX'_side))
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = 1 := by norm_num
  calc ∑ o : β, _
      ≤ ∑ o : β, (2 * C_flow * C_d) *
          (branchSigma1 H b_v L o *
            Real.sqrt (branchLikRatio H b_v L o X * branchLikRatio H b_v L o X')) :=
        Finset.sum_le_sum fun o _ => ho_bound o
    _ = (2 * C_flow * C_d) *
          ∑ o : β, branchSigma1 H b_v L o *
            Real.sqrt (branchLikRatio H b_v L o X * branchLikRatio H b_v L o X') :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (2 * C_flow * C_d) * 1 := mul_le_mul_of_nonneg_left hcs_le1 (by positivity)
    _ = 2 * C_flow * C_d := mul_one _

/-- Upward branch comparison law `ρ_u(g, o) = σ_1(o) ν(g)` (`powers.tex`, §5.4). -/
noncomputable def upwardCompLaw {n : ℕ} {β : Type*} (H : PrunedHost n) (b_v : Bool)
    (L : Fin n → β → ℝ) (go : Fin n × β) : ℝ :=
  branchSigma1 H b_v L go.2 * H.nuClass (!b_v) go.1

lemma upwardCompLaw_nonneg {n : ℕ} {β : Type*} (H : PrunedHost n) (b_v : Bool)
    {L : Fin n → β → ℝ} (hL : ∀ v o, 0 ≤ L v o) (go : Fin n × β) :
    0 ≤ upwardCompLaw H b_v L go :=
  mul_nonneg (branchSigma1_nonneg H b_v hL go.2) (H.nuClass_nonneg (!b_v) go.1)

theorem upwardCompLaw_isProb {n : ℕ} {β : Type*} [Fintype β] (H : PrunedHost n) (b_v : Bool)
    {L : Fin n → β → ℝ} (hL : ∀ v, IsProb (L v)) :
    IsProb (upwardCompLaw H b_v L) := by
  refine ⟨upwardCompLaw_nonneg H b_v (fun v o => (hL v).1 o), ?_⟩
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  unfold upwardCompLaw
  simp_rw [← Finset.mul_sum, (H.nuClass_isProb (!b_v)).2, mul_one]
  exact sum_branchSigma1_eq_one H b_v hL

/-- Paired weighted sum for an upward branch at fixed centres `X, X'` (`powers.tex`, §5.4). -/
noncomputable def upwardPairedSum {n q : ℕ} {β : Type*} [Fintype β]
    (H : PrunedHost n) (S : ScoreSystem H q) (b_v : Bool) (L : Fin n → β → ℝ)
    (J : Fin n → Fin n → Finset (Fin n)) (Good : Fin n → Fin n → β → Prop)
    (X X' : Fin n) : ℝ := by
  classical
  exact ∑ go : Fin n × β,
    if 0 < upwardCompLaw H b_v L go then
      (∑ v : Fin n, ∑ z : Fin n,
        if z ≠ v ∧ z ∉ J v go.1 ∧ Good X go.1 go.2 ∧ Good X' go.1 go.2 then
          ((max (S.DeltaScore X) (S.DeltaScore go.1)) ^ (-gamma q) *
            H.transP X v * H.transP v go.1 * L v go.2) *
          ((max (S.DeltaScore X') (S.DeltaScore go.1)) ^ (-gamma q) *
            H.transP X' z * H.transP z go.1 * L z go.2)
        else 0) / upwardCompLaw H b_v L go
    else 0

/-- **§5.4 Paired upward branch bound:**
at two fixed centres `X, X'` on side `!b_v`, the paired sum over allowed pairs `(v, z)` and
shared observations `(g, o)` weighted by `A(X, g)^{-γ} A(X', g)^{-γ}` (where
`A(u, g) = max(Δ(u), Δ(g))`) and divided by `ρ_u(g, o) = σ_1(o) ν(g)` is at most
`C_flow * C_e` (`powers.tex`, lines 932–940). -/
theorem upward_branch_paired_bound {n q : ℕ} {β : Type*} [Fintype β]
    (H : PrunedHost n) (S : ScoreSystem H q) (b_v : Bool)
    {L : Fin n → β → ℝ} (hL : ∀ v, IsProb (L v))
    (J : Fin n → Fin n → Finset (Fin n))
    {C_flow C_e : ℝ} (hCflow : 0 ≤ C_flow) (hCe : 0 ≤ C_e)
    (hflow : ∀ v z : Fin n, z ≠ v →
      ∑ g : Fin n,
        (if z ∉ J v g then
          H.transP v g * H.transP z g / (H.nu g * (S.DeltaScore g) ^ (gamma q))
        else 0) ≤ C_flow)
    (Good : Fin n → Fin n → β → Prop)
    (heither : ∀ u g o, Good u g o →
      branchLikRatio H b_v L o u ≤ C_e * (max (S.DeltaScore u) (S.DeltaScore g)) ^ (gamma q))
    (X X' : Fin n) (hX_side : H.hostG.side X = !b_v) (hX'_side : H.hostG.side X' = !b_v) :
    upwardPairedSum H S b_v L J Good X X' ≤ C_flow * C_e := by
  classical
  unfold upwardPairedSum
  have hγ_pos : 0 < gamma q := gamma_pos S.q_ge_two
  -- Rewrite outer sum as `∑ o, ∑ v, ∑ z, ∑ g`.
  have hrewrite :
      ∑ go : Fin n × β,
        (if 0 < upwardCompLaw H b_v L go then
          (∑ v : Fin n, ∑ z : Fin n,
            if z ≠ v ∧ z ∉ J v go.1 ∧ Good X go.1 go.2 ∧ Good X' go.1 go.2 then
              ((max (S.DeltaScore X) (S.DeltaScore go.1)) ^ (-gamma q) *
                H.transP X v * H.transP v go.1 * L v go.2) *
              ((max (S.DeltaScore X') (S.DeltaScore go.1)) ^ (-gamma q) *
                H.transP X' z * H.transP z go.1 * L z go.2)
            else 0) / upwardCompLaw H b_v L go
        else 0) =
      ∑ o : β,
        if 0 < branchSigma1 H b_v L o then
          (branchSigma1 H b_v L o)⁻¹ *
            ∑ v : Fin n, ∑ z : Fin n,
              (H.transP X v * L v o) * (H.transP X' z * L z o) *
                if z ≠ v then
                  ∑ g : Fin n,
                    if z ∉ J v g ∧ Good X g o ∧ Good X' g o ∧ 0 < H.nuClass (!b_v) g then
                      ((max (S.DeltaScore X) (S.DeltaScore g)) ^ (-gamma q) *
                        (max (S.DeltaScore X') (S.DeltaScore g)) ^ (-gamma q)) *
                        (H.transP v g * H.transP z g / H.nuClass (!b_v) g)
                    else 0
                else 0
        else 0 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun o _ => ?_
    by_cases hσ : 0 < branchSigma1 H b_v L o
    · simp only [hσ, ↓reduceIte]
      have hpos_iff : ∀ g : Fin n,
          0 < upwardCompLaw H b_v L (g, o) ↔ 0 < H.nuClass (!b_v) g := by
        intro g
        unfold upwardCompLaw
        constructor
        · intro h
          by_contra hnu
          have h0 : H.nuClass (!b_v) g = 0 := le_antisymm (not_lt.mp hnu) (H.nuClass_nonneg _ _)
          rw [h0, mul_zero] at h
          exact lt_irrefl 0 h
        · intro hnu; exact mul_pos hσ hnu
      simp_rw [hpos_iff]
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      trans (∑ v : Fin n, ∑ g : Fin n, ∑ z : Fin n,
        (if 0 < H.nuClass (!b_v) g then
          (if z ≠ v ∧ z ∉ J v g ∧ Good X g o ∧ Good X' g o then
            ((max (S.DeltaScore X) (S.DeltaScore g)) ^ (-gamma q) *
              H.transP X v * H.transP v g * L v o) *
            ((max (S.DeltaScore X') (S.DeltaScore g)) ^ (-gamma q) *
              H.transP X' z * H.transP z g * L z o)
          else 0) / upwardCompLaw H b_v L (g, o)
        else 0))
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun g _ => ?_
        by_cases hnu : 0 < H.nuClass (!b_v) g
        · simp only [hnu, ↓reduceIte]
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_div]
        · simp [hnu]
      · refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hzv : z ≠ v
        · have hite : (if z ≠ v then
              ∑ g : Fin n,
                if z ∉ J v g ∧ Good X g o ∧ Good X' g o ∧ 0 < H.nuClass (!b_v) g then
                  ((max (S.DeltaScore X) (S.DeltaScore g)) ^ (-gamma q) *
                    (max (S.DeltaScore X') (S.DeltaScore g)) ^ (-gamma q)) *
                    (H.transP v g * H.transP z g / H.nuClass (!b_v) g)
                else 0
            else 0) =
              ∑ g : Fin n,
                if z ∉ J v g ∧ Good X g o ∧ Good X' g o ∧ 0 < H.nuClass (!b_v) g then
                  ((max (S.DeltaScore X) (S.DeltaScore g)) ^ (-gamma q) *
                    (max (S.DeltaScore X') (S.DeltaScore g)) ^ (-gamma q)) *
                    (H.transP v g * H.transP z g / H.nuClass (!b_v) g)
                else 0 := by split_ifs; rfl
          rw [hite, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun g _ => ?_
          split_ifs
          all_goals try tauto
          · unfold upwardCompLaw; dsimp only; ring
          all_goals simp only [zero_div, mul_zero]
        · have hite : (if z ≠ v then
              ∑ g : Fin n,
                if z ∉ J v g ∧ Good X g o ∧ Good X' g o ∧ 0 < H.nuClass (!b_v) g then
                  ((max (S.DeltaScore X) (S.DeltaScore g)) ^ (-gamma q) *
                    (max (S.DeltaScore X') (S.DeltaScore g)) ^ (-gamma q)) *
                    (H.transP v g * H.transP z g / H.nuClass (!b_v) g)
                else 0
            else 0) = 0 := by split_ifs; rfl
          rw [hite, mul_zero, mul_zero]
          refine Finset.sum_eq_zero fun g _ => ?_
          split_ifs
          all_goals try tauto
          all_goals simp only [zero_div]
    · simp only [hσ, ↓reduceIte]
      have hσ0 : branchSigma1 H b_v L o = 0 :=
        le_antisymm (not_lt.mp hσ) (branchSigma1_nonneg H b_v (fun w o' => (hL w).1 o') o)
      refine Finset.sum_eq_zero fun g _ => ?_
      have h0 : ¬(0 < upwardCompLaw H b_v L (g, o)) := by
        unfold upwardCompLaw; simp [hσ0]
      simp [h0]
  rw [hrewrite]
  -- Pointwise bound on `A(u, g)^{-γ}` when `Good u g o` and `0 < r_o(u)`:
  -- `A(u, g)^{-γ} ≤ √C_e * Δ(g)^{-γ/2} / √r_o(u)`.
  have hweight_sq : ∀ u g o, Good u g o → 0 < branchLikRatio H b_v L o u →
      ((max (S.DeltaScore u) (S.DeltaScore g)) ^ (-gamma q)) ^ 2 ≤
        C_e / (branchLikRatio H b_v L o u * (S.DeltaScore g) ^ (gamma q)) := by
    intro u g o hGood hr_pos
    set A : ℝ := max (S.DeltaScore u) (S.DeltaScore g)
    have hA_pos : 0 < A := lt_of_lt_of_le (S.DeltaScore_pos u) (le_max_left _ _)
    have hΔg_pos : 0 < S.DeltaScore g := S.DeltaScore_pos g
    have hΔg_le_A : (S.DeltaScore g) ^ (gamma q) ≤ A ^ (gamma q) :=
      Real.rpow_le_rpow (le_of_lt hΔg_pos) (le_max_right _ _) (le_of_lt hγ_pos)
    have hr_le : branchLikRatio H b_v L o u ≤ C_e * A ^ (gamma q) := heither u g o hGood
    have hAγ_pos : 0 < A ^ (gamma q) := Real.rpow_pos_of_pos hA_pos _
    have h1 : A ^ (-gamma q) ≤ (S.DeltaScore g) ^ (-gamma q) := by
      rw [Real.rpow_neg (le_of_lt hA_pos), Real.rpow_neg (le_of_lt hΔg_pos)]
      exact inv_anti₀ (Real.rpow_pos_of_pos hΔg_pos _) hΔg_le_A
    have h2 : A ^ (-gamma q) ≤ C_e / branchLikRatio H b_v L o u := by
      rw [Real.rpow_neg (le_of_lt hA_pos), le_div_iff₀ hr_pos, inv_mul_le_iff₀ hAγ_pos]
      simpa [mul_comm] using hr_le
    calc (A ^ (-gamma q)) ^ 2
        = A ^ (-gamma q) * A ^ (-gamma q) := sq _
      _ ≤ (C_e / branchLikRatio H b_v L o u) * (S.DeltaScore g) ^ (-gamma q) :=
          mul_le_mul h2 h1 (by positivity) (by positivity)
      _ = C_e / (branchLikRatio H b_v L o u * (S.DeltaScore g) ^ (gamma q)) := by
          rw [Real.rpow_neg (le_of_lt hΔg_pos)]
          field_simp [ne_of_gt hr_pos, ne_of_gt (Real.rpow_pos_of_pos hΔg_pos (gamma q))]
  -- Bound each `o` term by `C_flow * C_e * σ_1(o) * √(r_o(X) * r_o(X'))`.
  have ho_bound : ∀ o : β,
      (if 0 < branchSigma1 H b_v L o then
        (branchSigma1 H b_v L o)⁻¹ *
          ∑ v : Fin n, ∑ z : Fin n,
            (H.transP X v * L v o) * (H.transP X' z * L z o) *
              if z ≠ v then
                ∑ g : Fin n,
                  if z ∉ J v g ∧ Good X g o ∧ Good X' g o ∧ 0 < H.nuClass (!b_v) g then
                    ((max (S.DeltaScore X) (S.DeltaScore g)) ^ (-gamma q) *
                      (max (S.DeltaScore X') (S.DeltaScore g)) ^ (-gamma q)) *
                      (H.transP v g * H.transP z g / H.nuClass (!b_v) g)
                  else 0
              else 0
      else 0) ≤
      (C_flow * C_e) *
        (branchSigma1 H b_v L o *
          Real.sqrt (branchLikRatio H b_v L o X * branchLikRatio H b_v L o X')) := by
    intro o
    by_cases hσ : 0 < branchSigma1 H b_v L o
    · simp only [hσ, ↓reduceIte]
      have hlik_X : ∑ v : Fin n, H.transP X v * L v o =
          branchSigma1 H b_v L o * branchLikRatio H b_v L o X := by
        unfold branchLikRatio; rw [mul_div_cancel₀ _ (ne_of_gt hσ)]
      have hlik_X' : ∑ z : Fin n, H.transP X' z * L z o =
          branchSigma1 H b_v L o * branchLikRatio H b_v L o X' := by
        unfold branchLikRatio; rw [mul_div_cancel₀ _ (ne_of_gt hσ)]
      have hrX_nn : 0 ≤ branchLikRatio H b_v L o X :=
        branchLikRatio_nonneg H b_v (fun w o' => (hL w).1 o') o X
      have hrX'_nn : 0 ≤ branchLikRatio H b_v L o X' :=
        branchLikRatio_nonneg H b_v (fun w o' => (hL w).1 o') o X'
      by_cases hpos_r : 0 < branchLikRatio H b_v L o X ∧ 0 < branchLikRatio H b_v L o X'
      · rcases hpos_r with ⟨hrX_pos, hrX'_pos⟩
        have hg_bound : ∀ v z, H.hostG.side v = b_v → z ≠ v →
            ∑ g : Fin n,
              (if z ∉ J v g ∧ Good X g o ∧ Good X' g o ∧ 0 < H.nuClass (!b_v) g then
                ((max (S.DeltaScore X) (S.DeltaScore g)) ^ (-gamma q) *
                  (max (S.DeltaScore X') (S.DeltaScore g)) ^ (-gamma q)) *
                  (H.transP v g * H.transP z g / H.nuClass (!b_v) g)
              else 0) ≤
            C_flow * C_e /
              Real.sqrt (branchLikRatio H b_v L o X * branchLikRatio H b_v L o X') := by
          intro v z hv_side hzv
          have hpt : ∀ g : Fin n,
              (if z ∉ J v g ∧ Good X g o ∧ Good X' g o ∧ 0 < H.nuClass (!b_v) g then
                ((max (S.DeltaScore X) (S.DeltaScore g)) ^ (-gamma q) *
                  (max (S.DeltaScore X') (S.DeltaScore g)) ^ (-gamma q)) *
                  (H.transP v g * H.transP z g / H.nuClass (!b_v) g)
              else 0) ≤
              (C_e / Real.sqrt (branchLikRatio H b_v L o X * branchLikRatio H b_v L o X')) *
                (if z ∉ J v g then
                  H.transP v g * H.transP z g /
                    (H.nuClass (!b_v) g * (S.DeltaScore g) ^ (gamma q))
                else 0) := by
            intro g
            by_cases hcond : z ∉ J v g ∧ Good X g o ∧ Good X' g o ∧ 0 < H.nuClass (!b_v) g
            · rcases hcond with ⟨hnot, hGX, hGX', hnu⟩
              simp only [hnot, hGX, hGX', hnu, and_self]
              have hΔγ_pos : 0 < (S.DeltaScore g) ^ (gamma q) :=
                Real.rpow_pos_of_pos (S.DeltaScore_pos g) _
              have hw1 := hweight_sq X g o hGX hrX_pos
              have hw2 := hweight_sq X' g o hGX' hrX'_pos
              have hsq :
                  ((max (S.DeltaScore X) (S.DeltaScore g)) ^ (-gamma q) *
                    (max (S.DeltaScore X') (S.DeltaScore g)) ^ (-gamma q)) ^ 2 ≤
                  (C_e / (Real.sqrt (branchLikRatio H b_v L o X * branchLikRatio H b_v L o X') *
                    (S.DeltaScore g) ^ (gamma q))) ^ 2 := by
                rw [mul_pow, div_pow, mul_pow,
                  Real.sq_sqrt (mul_nonneg hrX_nn hrX'_nn)]
                have hprod := mul_le_mul hw1 hw2 (sq_nonneg _) (by positivity)
                calc ((max (S.DeltaScore X) (S.DeltaScore g)) ^ (-gamma q)) ^ 2 *
                        ((max (S.DeltaScore X') (S.DeltaScore g)) ^ (-gamma q)) ^ 2
                    ≤ (C_e / (branchLikRatio H b_v L o X * (S.DeltaScore g) ^ (gamma q))) *
                        (C_e / (branchLikRatio H b_v L o X' * (S.DeltaScore g) ^ (gamma q))) := hprod
                  _ = C_e ^ 2 / ((branchLikRatio H b_v L o X * branchLikRatio H b_v L o X') *
                        ((S.DeltaScore g) ^ (gamma q)) ^ 2) := by
                      field_simp [ne_of_gt hrX_pos, ne_of_gt hrX'_pos, ne_of_gt hΔγ_pos]
              have hw_nn :
                  0 ≤ (max (S.DeltaScore X) (S.DeltaScore g)) ^ (-gamma q) *
                    (max (S.DeltaScore X') (S.DeltaScore g)) ^ (-gamma q) :=
                mul_nonneg
                  (Real.rpow_nonneg (le_trans (le_of_lt (S.DeltaScore_pos X)) (le_max_left _ _)) _)
                  (Real.rpow_nonneg (le_trans (le_of_lt (S.DeltaScore_pos X')) (le_max_left _ _)) _)
              have hw_le :
                  (max (S.DeltaScore X) (S.DeltaScore g)) ^ (-gamma q) *
                    (max (S.DeltaScore X') (S.DeltaScore g)) ^ (-gamma q) ≤
                  C_e / (Real.sqrt (branchLikRatio H b_v L o X * branchLikRatio H b_v L o X') *
                    (S.DeltaScore g) ^ (gamma q)) := by
                have h := Real.sqrt_le_sqrt hsq
                rwa [Real.sqrt_sq hw_nn, Real.sqrt_sq (by positivity)] at h
              have hbase_nn : 0 ≤ H.transP v g * H.transP z g / H.nuClass (!b_v) g :=
                div_nonneg (mul_nonneg (H.transP_nonneg _ _) (H.transP_nonneg _ _)) (le_of_lt hnu)
              calc ((max (S.DeltaScore X) (S.DeltaScore g)) ^ (-gamma q) *
                      (max (S.DeltaScore X') (S.DeltaScore g)) ^ (-gamma q)) *
                      (H.transP v g * H.transP z g / H.nuClass (!b_v) g)
                  ≤ (C_e / (Real.sqrt (branchLikRatio H b_v L o X * branchLikRatio H b_v L o X') *
                      (S.DeltaScore g) ^ (gamma q))) *
                      (H.transP v g * H.transP z g / H.nuClass (!b_v) g) :=
                    mul_le_mul_of_nonneg_right hw_le hbase_nn
                _ = (C_e / Real.sqrt (branchLikRatio H b_v L o X * branchLikRatio H b_v L o X')) *
                      (H.transP v g * H.transP z g /
                        (H.nuClass (!b_v) g * (S.DeltaScore g) ^ (gamma q))) := by ring
            · simp only [hcond, ↓reduceIte]
              have hfac : 0 ≤ C_e / Real.sqrt (branchLikRatio H b_v L o X * branchLikRatio H b_v L o X') :=
                by positivity
              split_ifs
              · rw [mul_zero]
              · exact mul_nonneg hfac
                  (div_nonneg (mul_nonneg (H.transP_nonneg _ _) (H.transP_nonneg _ _))
                    (mul_nonneg (H.nuClass_nonneg _ _)
                      (Real.rpow_nonneg (le_of_lt (S.DeltaScore_pos g)) _)))
          calc ∑ g : Fin n, _
              ≤ ∑ g : Fin n,
                  (C_e / Real.sqrt (branchLikRatio H b_v L o X * branchLikRatio H b_v L o X')) *
                    (if z ∉ J v g then
                      H.transP v g * H.transP z g /
                        (H.nuClass (!b_v) g * (S.DeltaScore g) ^ (gamma q))
                    else 0) := Finset.sum_le_sum fun g _ => hpt g
            _ = (C_e / Real.sqrt (branchLikRatio H b_v L o X * branchLikRatio H b_v L o X')) *
                  ∑ g : Fin n,
                    (if z ∉ J v g then
                      H.transP v g * H.transP z g /
                        (H.nuClass (!b_v) g * (S.DeltaScore g) ^ (gamma q))
                    else 0) := (Finset.mul_sum _ _ _).symm
            _ ≤ (C_e / Real.sqrt (branchLikRatio H b_v L o X * branchLikRatio H b_v L o X')) *
                  C_flow :=
                mul_le_mul_of_nonneg_left (flow_sum_nuClass_le H S hflow hv_side hzv) (by positivity)
            _ = C_flow * C_e /
                  Real.sqrt (branchLikRatio H b_v L o X * branchLikRatio H b_v L o X') := by ring
        have hsum_vz :
            ∑ v : Fin n, ∑ z : Fin n,
              (H.transP X v * L v o) * (H.transP X' z * L z o) *
                (if z ≠ v then
                  ∑ g : Fin n,
                    if z ∉ J v g ∧ Good X g o ∧ Good X' g o ∧ 0 < H.nuClass (!b_v) g then
                      ((max (S.DeltaScore X) (S.DeltaScore g)) ^ (-gamma q) *
                        (max (S.DeltaScore X') (S.DeltaScore g)) ^ (-gamma q)) *
                        (H.transP v g * H.transP z g / H.nuClass (!b_v) g)
                    else 0
                else 0) ≤
            (∑ v : Fin n, H.transP X v * L v o) * (∑ z : Fin n, H.transP X' z * L z o) *
              (C_flow * C_e /
                Real.sqrt (branchLikRatio H b_v L o X * branchLikRatio H b_v L o X')) := by
          have hstep_vz : ∀ v z : Fin n,
              (H.transP X v * L v o) * (H.transP X' z * L z o) *
                (if z ≠ v then
                  ∑ g : Fin n,
                    if z ∉ J v g ∧ Good X g o ∧ Good X' g o ∧ 0 < H.nuClass (!b_v) g then
                      ((max (S.DeltaScore X) (S.DeltaScore g)) ^ (-gamma q) *
                        (max (S.DeltaScore X') (S.DeltaScore g)) ^ (-gamma q)) *
                        (H.transP v g * H.transP z g / H.nuClass (!b_v) g)
                    else 0
                else 0) ≤
              (H.transP X v * L v o) * (H.transP X' z * L z o) *
                (C_flow * C_e /
                  Real.sqrt (branchLikRatio H b_v L o X * branchLikRatio H b_v L o X')) := by
            intro v z
            have hwt_nn : 0 ≤ (H.transP X v * L v o) * (H.transP X' z * L z o) :=
              mul_nonneg (mul_nonneg (H.transP_nonneg _ _) ((hL v).1 o))
                (mul_nonneg (H.transP_nonneg _ _) ((hL z).1 o))
            by_cases hXv : H.subH.Adj X v
            · have hv_side : H.hostG.side v = b_v := side_eq_of_adj_not H hX_side hXv
              refine mul_le_mul_of_nonneg_left ?_ hwt_nn
              split_ifs with hzv
              · exact hg_bound v z hv_side hzv
              · positivity
            · have hP0 : H.transP X v = 0 := by simp [PrunedHost.transP, hXv]
              rw [hP0, zero_mul, zero_mul, zero_mul, zero_mul]
          calc ∑ v : Fin n, ∑ z : Fin n, _
              ≤ ∑ v : Fin n, ∑ z : Fin n,
                  (H.transP X v * L v o) * (H.transP X' z * L z o) *
                    (C_flow * C_e /
                      Real.sqrt (branchLikRatio H b_v L o X * branchLikRatio H b_v L o X')) :=
                Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun z _ => hstep_vz v z
            _ = (∑ v : Fin n, H.transP X v * L v o) * (∑ z : Fin n, H.transP X' z * L z o) *
                  (C_flow * C_e /
                    Real.sqrt (branchLikRatio H b_v L o X * branchLikRatio H b_v L o X')) := by
                simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
                rw [← Finset.sum_mul]
        calc (branchSigma1 H b_v L o)⁻¹ *
                ∑ v : Fin n, ∑ z : Fin n, _
            ≤ (branchSigma1 H b_v L o)⁻¹ *
                ((∑ v : Fin n, H.transP X v * L v o) * (∑ z : Fin n, H.transP X' z * L z o) *
                  (C_flow * C_e /
                    Real.sqrt (branchLikRatio H b_v L o X * branchLikRatio H b_v L o X'))) :=
              mul_le_mul_of_nonneg_left hsum_vz (inv_nonneg.mpr (le_of_lt hσ))
          _ = (C_flow * C_e) *
                (branchSigma1 H b_v L o *
                  Real.sqrt (branchLikRatio H b_v L o X * branchLikRatio H b_v L o X')) := by
              rw [hlik_X, hlik_X']
              have hprod_pos : 0 < branchLikRatio H b_v L o X * branchLikRatio H b_v L o X' :=
                mul_pos hrX_pos hrX'_pos
              have hsqrt_ne :
                  Real.sqrt (branchLikRatio H b_v L o X * branchLikRatio H b_v L o X') ≠ 0 :=
                ne_of_gt (Real.sqrt_pos.mpr hprod_pos)
              have hsq : Real.sqrt (branchLikRatio H b_v L o X * branchLikRatio H b_v L o X') ^ 2 =
                  branchLikRatio H b_v L o X * branchLikRatio H b_v L o X' :=
                Real.sq_sqrt (le_of_lt hprod_pos)
              field_simp [ne_of_gt hσ, hsqrt_ne]
              rw [hsq]
              ring
      · -- At least one of `r_o(X), r_o(X')` vanishes, so the entire double sum is 0.
        have hzero_sum :
            ∑ v : Fin n, ∑ z : Fin n,
              (H.transP X v * L v o) * (H.transP X' z * L z o) *
                (if z ≠ v then
                  ∑ g : Fin n,
                    if z ∉ J v g ∧ Good X g o ∧ Good X' g o ∧ 0 < H.nuClass (!b_v) g then
                      ((max (S.DeltaScore X) (S.DeltaScore g)) ^ (-gamma q) *
                        (max (S.DeltaScore X') (S.DeltaScore g)) ^ (-gamma q)) *
                        (H.transP v g * H.transP z g / H.nuClass (!b_v) g)
                    else 0
                else 0) = 0 := by
          have h0 : branchLikRatio H b_v L o X = 0 ∨ branchLikRatio H b_v L o X' = 0 := by
            by_cases h1 : 0 < branchLikRatio H b_v L o X
            · right; exact le_antisymm (not_lt.mp fun h2 => hpos_r ⟨h1, h2⟩) hrX'_nn
            · left; exact le_antisymm (not_lt.mp h1) hrX_nn
          rcases h0 with hr0 | hr0
          · rw [hr0, mul_zero] at hlik_X
            have hall : ∀ v : Fin n, H.transP X v * L v o = 0 := by
              intro v
              have hle : H.transP X v * L v o ≤ ∑ w : Fin n, H.transP X w * L w o :=
                Finset.single_le_sum
                  (f := fun w : Fin n => H.transP X w * L w o)
                  (fun w _ => mul_nonneg (H.transP_nonneg _ _) ((hL w).1 o))
                  (Finset.mem_univ v)
              have hge : 0 ≤ H.transP X v * L v o := mul_nonneg (H.transP_nonneg _ _) ((hL v).1 o)
              linarith
            refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun z _ => ?_
            rw [hall v, zero_mul, zero_mul]
          · rw [hr0, mul_zero] at hlik_X'
            have hall : ∀ z : Fin n, H.transP X' z * L z o = 0 := by
              intro z
              have hle : H.transP X' z * L z o ≤ ∑ w : Fin n, H.transP X' w * L w o :=
                Finset.single_le_sum
                  (f := fun w : Fin n => H.transP X' w * L w o)
                  (fun w _ => mul_nonneg (H.transP_nonneg _ _) ((hL w).1 o))
                  (Finset.mem_univ z)
              have hge : 0 ≤ H.transP X' z * L z o := mul_nonneg (H.transP_nonneg _ _) ((hL z).1 o)
              linarith
            refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun z _ => ?_
            rw [hall z, mul_zero, zero_mul]
        rw [hzero_sum, mul_zero]
        exact mul_nonneg (mul_nonneg hCflow hCe)
          (mul_nonneg (le_of_lt hσ) (Real.sqrt_nonneg _))
    · simp only [hσ, ↓reduceIte]
      exact mul_nonneg (mul_nonneg hCflow hCe)
        (mul_nonneg (branchSigma1_nonneg H b_v (fun w o' => (hL w).1 o') o) (Real.sqrt_nonneg _))
  have hsum_lik_le_one : ∀ u : Fin n, H.hostG.side u = !b_v →
      ∑ o : β, branchSigma1 H b_v L o * branchLikRatio H b_v L o u ≤ 1 := by
    intro u hu_side
    by_cases hu_deg : 0 < H.degH u
    · exact le_of_eq (sum_branchSigma1_mul_branchLikRatio_eq_one H b_v hL hu_deg hu_side)
    · have hzero : ∀ o : β, branchLikRatio H b_v L o u = 0 := by
        intro o
        unfold branchLikRatio
        have hnum : ∑ v : Fin n, H.transP u v * L v o = 0 := by
          refine Finset.sum_eq_zero fun v _ => ?_
          have hnot : ¬H.subH.Adj u v := fun hadj => hu_deg (H.degH_pos_of_adj hadj)
          have hP0 : H.transP u v = 0 := by simp [PrunedHost.transP, hnot]
          rw [hP0, zero_mul]
        rw [hnum, zero_div]
      simp [hzero]
  have hcs := sum_mul_sqrt_le (Finset.univ : Finset β)
    (w := fun o => branchSigma1 H b_v L o)
    (f := fun o => branchLikRatio H b_v L o X)
    (g := fun o => branchLikRatio H b_v L o X')
    (fun o _ => branchSigma1_nonneg H b_v (fun w o' => (hL w).1 o') o)
    (fun o _ => branchLikRatio_nonneg H b_v (fun w o' => (hL w).1 o') o X)
    (fun o _ => branchLikRatio_nonneg H b_v (fun w o' => (hL w).1 o') o X')
  have hcs_le1 :
      ∑ o : β, branchSigma1 H b_v L o *
          Real.sqrt (branchLikRatio H b_v L o X * branchLikRatio H b_v L o X') ≤ 1 := by
    calc ∑ o : β, branchSigma1 H b_v L o *
            Real.sqrt (branchLikRatio H b_v L o X * branchLikRatio H b_v L o X')
        ≤ Real.sqrt (∑ o : β, branchSigma1 H b_v L o * branchLikRatio H b_v L o X) *
            Real.sqrt (∑ o : β, branchSigma1 H b_v L o * branchLikRatio H b_v L o X') := hcs
      _ ≤ Real.sqrt 1 * Real.sqrt 1 :=
          mul_le_mul (Real.sqrt_le_sqrt (hsum_lik_le_one X hX_side))
            (Real.sqrt_le_sqrt (hsum_lik_le_one X' hX'_side))
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = 1 := by norm_num
  calc ∑ o : β, _
      ≤ ∑ o : β, (C_flow * C_e) *
          (branchSigma1 H b_v L o *
            Real.sqrt (branchLikRatio H b_v L o X * branchLikRatio H b_v L o X')) :=
        Finset.sum_le_sum fun o _ => ho_bound o
    _ = (C_flow * C_e) *
          ∑ o : β, branchSigma1 H b_v L o *
            Real.sqrt (branchLikRatio H b_v L o X * branchLikRatio H b_v L o X') :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (C_flow * C_e) * 1 := mul_le_mul_of_nonneg_left hcs_le1 (by positivity)
    _ = C_flow * C_e := mul_one _

end BranchSides

/-! ## §5.5 Combining the Branches (`eq:energy`) -/

section CombiningBranches

/-- Helper: double sum of a product over dependent function spaces factors into a product of
double sums (`Fintype.prod_sum` applied to paired coordinates). -/
lemma sum_sum_prod_pi {ι : Type*} [Fintype ι] [DecidableEq ι] {α β : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, Fintype (β i)] (F : ∀ i, α i → β i → ℝ) :
    ∑ a : ∀ i, α i, ∑ b : ∀ i, β i, ∏ i : ι, F i (a i) (b i) =
      ∏ i : ι, ∑ x : α i, ∑ y : β i, F i x y := by
  let e : (∀ i, α i × β i) ≃ ((∀ i, α i) × (∀ i, β i)) :=
    { toFun := fun p => (fun i => (p i).1, fun i => (p i).2)
      invFun := fun ab i => (ab.1 i, ab.2 i)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.sum_prod_type (fun ab : (∀ i, α i) × (∀ i, β i) => ∏ i : ι, F i (ab.1 i) (ab.2 i))]
  rw [← Fintype.sum_equiv e (fun p => ∏ i : ι, F i (p i).1 (p i).2)
    (fun ab => ∏ i : ι, F i (ab.1 i) (ab.2 i)) (fun _ => rfl)]
  rw [← Fintype.prod_sum (fun i (xy : α i × β i) => F i xy.1 xy.2)]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact Fintype.sum_prod_type (fun xy : α i × β i => F i xy.1 xy.2)

/-- Helper: if `x ≤ a - k` for all `k < t`, then `x^t ≤ a.descFactorial t`. -/
lemma pow_le_descFactorial_of_sub_ge {a t : ℕ} {x : ℝ} (hx : 0 ≤ x)
    (h : ∀ k < t, x ≤ ((a - k : ℕ) : ℝ)) :
    x ^ t ≤ (a.descFactorial t : ℝ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', Nat.descFactorial_succ, Nat.cast_mul]
    have h1 := ih (fun k hk => h k (Nat.lt_succ_of_lt hk))
    have h2 := h t (Nat.lt_succ_self t)
    exact mul_le_mul h2 h1 (pow_nonneg hx t) (Nat.cast_nonneg _)

/-- Exponent `κ = (m / t) * (1 + α * k_d + 2 * γ * k_u)` from Lemma 7 (`powers.tex`, eq. (10)). -/
noncomputable def comparisonKappa (q : ℕ) (α : ℝ) (m t k_d k_u : ℕ) : ℝ :=
  ((m : ℝ) / (t : ℝ)) * (1 + α * (k_d : ℝ) + 2 * gamma q * (k_u : ℝ))

lemma comparisonKappa_nonneg {q m t k_d k_u : ℕ} {α : ℝ} (hq : 2 ≤ q) (hα : 0 ≤ α) :
    0 ≤ comparisonKappa q α m t k_d k_u := by
  unfold comparisonKappa
  have hγ : 0 ≤ gamma q := le_of_lt (gamma_pos hq)
  positivity

/-- Specification of the unrestricted marginal experiment around a centre `X` on host side
`b_X` (`powers.tex`, Section 5, lines 779–802). Depends ONLY on the unrestricted laws,
never on `E`, `τ`, or the loss tolerance. -/
structure ComparisonCfg (n q r₀ m t k_d k_u : ℕ) where
  H : PrunedHost n
  S : ScoreSystem H q
  b_X : Bool
  hr_t : r₀ + t = q
  hm_pos : 1 ≤ m
  hm_le_t : m ≤ t
  β_d : Fin k_d → Type*
  [fintype_d : ∀ i, Fintype (β_d i)]
  L_d : ∀ i : Fin k_d, Fin n → β_d i → ℝ
  hL_d : ∀ i v, IsProb (L_d i v)
  β_u : Fin k_u → Type*
  [fintype_u : ∀ i, Fintype (β_u i)]
  L_u : ∀ i : Fin k_u, Fin n → β_u i → ℝ
  hL_u : ∀ i v, IsProb (L_u i v)

attribute [instance] ComparisonCfg.fintype_d ComparisonCfg.fintype_u

variable {n q r₀ m t k_d k_u : ℕ}

/-- Observation `Ω`-record: `r₀` direct steps, `k_d` downward branch records `(g_i, o_i)`,
and `k_u` upward branch records `(g_i, o_i)`. -/
abbrev OmegaRec (cfg : ComparisonCfg n q r₀ m t k_d k_u) :=
  (Fin r₀ → Fin n) ×
  (∀ i : Fin k_d, Fin n × cfg.β_d i) ×
  (∀ i : Fin k_u, Fin n × cfg.β_u i)

/-- Complete observation record `O = (Ω, Y)` with `m` distinguished direct steps `Y`. -/
abbrev ObsRec (cfg : ComparisonCfg n q r₀ m t k_d k_u) :=
  OmegaRec cfg × (Fin m → Fin n)

/-- Marginal state `(X, v_d, v_u, (Ω, Y))` of the Section 5 experiment. -/
abbrev MargState (cfg : ComparisonCfg n q r₀ m t k_d k_u) :=
  Fin n × (Fin k_d → Fin n) × (Fin k_u → Fin n) × ObsRec cfg

/-- Distinctness of the `r₀ + m` direct values `(f_dir, Y)`. -/
def DirectDistinct {n r₀ m : ℕ} (f_dir : Fin r₀ → Fin n) (Y : Fin m → Fin n) : Prop :=
  Function.Injective f_dir ∧ Function.Injective Y ∧ ∀ i j, f_dir i ≠ Y j

instance decidableDirectDistinct {n r₀ m : ℕ} (f_dir : Fin r₀ → Fin n) (Y : Fin m → Fin n) :
    Decidable (DirectDistinct f_dir Y) := by
  unfold DirectDistinct
  infer_instance

/-- Unrestricted joint weight of `(X, v_d, v_u, ω)` before drawing the `m` distinguished steps `Y`. -/
noncomputable def margOmegaWeight (cfg : ComparisonCfg n q r₀ m t k_d k_u)
    (X : Fin n) (v_d : Fin k_d → Fin n) (v_u : Fin k_u → Fin n) (ω : OmegaRec cfg) : ℝ :=
  cfg.H.nuClass cfg.b_X X *
  (∏ j : Fin r₀, cfg.H.transP X (ω.1 j)) *
  (∏ i : Fin k_d,
    cfg.H.transP X (v_d i) * cfg.H.transP (v_d i) (ω.2.1 i).1 * cfg.L_d i (v_d i) (ω.2.1 i).2) *
  (∏ i : Fin k_u,
    cfg.H.transP X (v_u i) * cfg.H.transP (v_u i) (ω.2.2 i).1 * cfg.L_u i (v_u i) (ω.2.2 i).2)

/-- Unrestricted joint law of `(X, v_d, v_u, (ω, Y))` in the Section 5 marginal experiment. -/
noncomputable def margJointLaw (cfg : ComparisonCfg n q r₀ m t k_d k_u)
    (st : MargState cfg) : ℝ :=
  margOmegaWeight cfg st.1 st.2.1 st.2.2.1 st.2.2.2.1 *
    ∏ j : Fin m, cfg.H.transP st.1 (st.2.2.2.2 j)

/-- Unrestricted marginal `σ_Ω(ω)` of `Ω`. -/
noncomputable def sigmaOmega (cfg : ComparisonCfg n q r₀ m t k_d k_u)
    (ω : OmegaRec cfg) : ℝ :=
  ∑ X : Fin n, ∑ v_d : Fin k_d → Fin n, ∑ v_u : Fin k_u → Fin n,
    margOmegaWeight cfg X v_d v_u ω

/-- Unrestricted marginal `σ(obs)` of `O = (Ω, Y)`. -/
noncomputable def sigmaObs (cfg : ComparisonCfg n q r₀ m t k_d k_u)
    (obs : ObsRec cfg) : ℝ :=
  ∑ X : Fin n, ∑ v_d : Fin k_d → Fin n, ∑ v_u : Fin k_u → Fin n,
    margJointLaw cfg (X, v_d, v_u, obs)

/-- Product comparison law `ρ_0` on `Ω` (`powers.tex`, §5.5). -/
noncomputable def rho0 (cfg : ComparisonCfg n q r₀ m t k_d k_u)
    (ω : OmegaRec cfg) : ℝ :=
  (∏ j : Fin r₀, cfg.H.nuClass (!cfg.b_X) (ω.1 j)) *
  (∏ i : Fin k_d, downwardCompLaw cfg.H (!cfg.b_X) (cfg.L_d i) (ω.2.1 i)) *
  (∏ i : Fin k_u, upwardCompLaw cfg.H (!cfg.b_X) (cfg.L_u i) (ω.2.2 i))

/-- Comparison law `μ` on `Ω`: equals the product law `ρ_0` when `m = t`, and the mixture
`(ρ_0 + σ_Ω) / 2` when `m < t` (`powers.tex`, §5.5). -/
noncomputable def muComp (cfg : ComparisonCfg n q r₀ m t k_d k_u)
    (ω : OmegaRec cfg) : ℝ :=
  if m = t then rho0 cfg ω else (rho0 cfg ω + sigmaOmega cfg ω) / 2

/-- Reference law `ρ_ref = μ ⊗ ν^{⊗ m}` on `O = (Ω, Y)` (`powers.tex`, §5.5). -/
noncomputable def rhoRef (cfg : ComparisonCfg n q r₀ m t k_d k_u)
    (obs : ObsRec cfg) : ℝ :=
  muComp cfg obs.1 * ∏ j : Fin m, cfg.H.nuClass (!cfg.b_X) (obs.2 j)

/-- Local weight `Z(X, up_obs) = Δ(X)^{-1/2} T(X)^{-α k_d / 2} ∏_{up} A(X, g)^{-γ}`
(`powers.tex`, §5.5). -/
noncomputable def localWeight (cfg : ComparisonCfg n q r₀ m t k_d k_u) (α : ℝ)
    (X : Fin n) (up_obs : ∀ i : Fin k_u, Fin n × cfg.β_u i) : ℝ :=
  (cfg.S.DeltaScore X) ^ (-(1 / 2 : ℝ)) *
  (cfg.S.TScore X) ^ (-(α * (k_d : ℝ) / 2)) *
  ∏ i : Fin k_u, (max (cfg.S.DeltaScore X) (cfg.S.DeltaScore (up_obs i).1)) ^ (-gamma q)

/-- Allowed-pair predicate on all `k_d` downward and `k_u` upward branches (`powers.tex`, §5.2). -/
def AllowedPairs (cfg : ComparisonCfg n q r₀ m t k_d k_u)
    (J : Fin n → Fin n → Finset (Fin n))
    (v_d₁ : Fin k_d → Fin n) (v_u₁ : Fin k_u → Fin n)
    (v_d₂ : Fin k_d → Fin n) (v_u₂ : Fin k_u → Fin n) (ω : OmegaRec cfg) : Prop :=
  (∀ i : Fin k_d, v_d₂ i ≠ v_d₁ i ∧ v_d₂ i ∉ J (v_d₁ i) (ω.2.1 i).1) ∧
  (∀ i : Fin k_u, v_u₂ i ≠ v_u₁ i ∧ v_u₂ i ∉ J (v_u₁ i) (ω.2.2 i).1)

/-- Local branch test predicate on all `k_d` downward and `k_u` upward branches. -/
def LocalGood (cfg : ComparisonCfg n q r₀ m t k_d k_u)
    (Good_d : ∀ i : Fin k_d, Fin n → Fin n → cfg.β_d i → Prop)
    (Good_u : ∀ i : Fin k_u, Fin n → Fin n → cfg.β_u i → Prop)
    (X : Fin n) (ω : OmegaRec cfg) : Prop :=
  (∀ i : Fin k_d, Good_d i X (ω.2.1 i).1 (ω.2.1 i).2) ∧
  (∀ i : Fin k_u, Good_u i X (ω.2.2 i).1 (ω.2.2 i).2)

/-- Basic nonnegativity and probability lemmas for `margOmegaWeight`, `sigmaOmega`, `rho0`,
`muComp`, `rhoRef`, and `localWeight`. -/
lemma margOmegaWeight_nonneg (cfg : ComparisonCfg n q r₀ m t k_d k_u)
    (X : Fin n) (v_d : Fin k_d → Fin n) (v_u : Fin k_u → Fin n) (ω : OmegaRec cfg) :
    0 ≤ margOmegaWeight cfg X v_d v_u ω := by
  unfold margOmegaWeight
  refine mul_nonneg (mul_nonneg (mul_nonneg (cfg.H.nuClass_nonneg _ _) ?_) ?_) ?_
  · exact Finset.prod_nonneg fun _ _ => cfg.H.transP_nonneg _ _
  · exact Finset.prod_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (cfg.H.transP_nonneg _ _) (cfg.H.transP_nonneg _ _))
        ((cfg.hL_d i _).1 _)
  · exact Finset.prod_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (cfg.H.transP_nonneg _ _) (cfg.H.transP_nonneg _ _))
        ((cfg.hL_u i _).1 _)

lemma margJointLaw_nonneg (cfg : ComparisonCfg n q r₀ m t k_d k_u) (st : MargState cfg) :
    0 ≤ margJointLaw cfg st :=
  mul_nonneg (margOmegaWeight_nonneg cfg _ _ _ _)
    (Finset.prod_nonneg fun _ _ => cfg.H.transP_nonneg _ _)

lemma sigmaOmega_nonneg (cfg : ComparisonCfg n q r₀ m t k_d k_u) (ω : OmegaRec cfg) :
    0 ≤ sigmaOmega cfg ω :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    margOmegaWeight_nonneg cfg _ _ _ _

lemma sigmaObs_nonneg (cfg : ComparisonCfg n q r₀ m t k_d k_u) (obs : ObsRec cfg) :
    0 ≤ sigmaObs cfg obs :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    margJointLaw_nonneg cfg _

/-- Helper: summing a single branch kernel `P(X, v) P(v, g) L v o` over `(v, g, o)` gives `1`
whenever `0 < degH X`. -/
lemma sum_single_branch_eq_one {n : ℕ} {β : Type*} [Fintype β] (H : PrunedHost n)
    {L : Fin n → β → ℝ} (hL : ∀ v, IsProb (L v)) {X : Fin n} (hX : 0 < H.degH X) :
    ∑ v : Fin n, ∑ go : Fin n × β, H.transP X v * H.transP v go.1 * L v go.2 = 1 := by
  have hinner : ∀ v : Fin n,
      ∑ go : Fin n × β, H.transP X v * H.transP v go.1 * L v go.2 = H.transP X v := by
    intro v
    rw [Fintype.sum_prod_type]
    have h1 : ∀ g : Fin n, ∑ o : β, H.transP X v * H.transP v g * L v o =
        H.transP X v * H.transP v g := fun g => by
      rw [← Finset.mul_sum, (hL v).2, mul_one]
    simp_rw [h1, ← Finset.mul_sum]
    by_cases hv : 0 < H.degH v
    · rw [(H.transP_isProb_of_degH_pos hv).2, mul_one]
    · have hP0 : H.transP X v = 0 := by
        classical
        have hnot : ¬H.subH.Adj X v := fun hadj =>
          hv (H.degH_pos_of_adj (H.subH.symm.symm _ _ hadj))
        simp [PrunedHost.transP, hnot]
      rw [hP0, zero_mul]
  simp_rw [hinner]
  exact (H.transP_isProb_of_degH_pos hX).2

lemma sum_prod_transP_eq_one {n k : ℕ} (H : PrunedHost n) {X : Fin n} (hX : 0 < H.degH X) :
    ∑ f : Fin k → Fin n, ∏ j : Fin k, H.transP X (f j) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin k) (y : Fin n) => H.transP X y)]
  exact Finset.prod_eq_one fun _ _ => (H.transP_isProb_of_degH_pos hX).2

lemma sum_margJointLaw_Y (cfg : ComparisonCfg n q r₀ m t k_d k_u)
    (X : Fin n) (v_d : Fin k_d → Fin n) (v_u : Fin k_u → Fin n) (ω : OmegaRec cfg) :
    ∑ Y : Fin m → Fin n, margJointLaw cfg (X, v_d, v_u, (ω, Y)) =
      margOmegaWeight cfg X v_d v_u ω := by
  unfold margJointLaw
  dsimp only
  rw [← Finset.mul_sum]
  by_cases hX : 0 < cfg.H.degH X
  · rw [sum_prod_transP_eq_one cfg.H hX, mul_one]
  · have hnu0 : cfg.H.nuClass cfg.b_X X = 0 := by
      unfold PrunedHost.nuClass PrunedHost.nu
      have hd0 : cfg.H.degH X = 0 := by omega
      simp [hd0]
    have hw0 : margOmegaWeight cfg X v_d v_u ω = 0 := by
      unfold margOmegaWeight; simp [hnu0]
    rw [hw0, zero_mul]

theorem sigmaOmega_isProb (cfg : ComparisonCfg n q r₀ m t k_d k_u) :
    IsProb (sigmaOmega cfg) := by
  refine ⟨sigmaOmega_nonneg cfg, ?_⟩
  unfold sigmaOmega
  rw [Finset.sum_comm]
  trans (∑ X : Fin n, cfg.H.nuClass cfg.b_X X)
  · refine Finset.sum_congr rfl fun X _ => ?_
    by_cases hX : 0 < cfg.H.degH X
    · rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      unfold margOmegaWeight
      have hfactor :
          ∑ f_dir : Fin r₀ → Fin n,
            ∑ down_obs : ∀ i : Fin k_d, Fin n × cfg.β_d i,
              ∑ up_obs : ∀ i : Fin k_u, Fin n × cfg.β_u i,
                ∑ v_d : Fin k_d → Fin n, ∑ v_u : Fin k_u → Fin n,
                  cfg.H.nuClass cfg.b_X X * (∏ j : Fin r₀, cfg.H.transP X (f_dir j)) *
                    (∏ i : Fin k_d, cfg.H.transP X (v_d i) * cfg.H.transP (v_d i) (down_obs i).1 *
                      cfg.L_d i (v_d i) (down_obs i).2) *
                    (∏ i : Fin k_u, cfg.H.transP X (v_u i) * cfg.H.transP (v_u i) (up_obs i).1 *
                      cfg.L_u i (v_u i) (up_obs i).2) =
          cfg.H.nuClass cfg.b_X X *
            (∑ f_dir : Fin r₀ → Fin n, ∏ j : Fin r₀, cfg.H.transP X (f_dir j)) *
            (∑ down_obs : ∀ i : Fin k_d, Fin n × cfg.β_d i, ∑ v_d : Fin k_d → Fin n,
              ∏ i : Fin k_d, cfg.H.transP X (v_d i) * cfg.H.transP (v_d i) (down_obs i).1 *
                cfg.L_d i (v_d i) (down_obs i).2) *
            (∑ up_obs : ∀ i : Fin k_u, Fin n × cfg.β_u i, ∑ v_u : Fin k_u → Fin n,
              ∏ i : Fin k_u, cfg.H.transP X (v_u i) * cfg.H.transP (v_u i) (up_obs i).1 *
                cfg.L_u i (v_u i) (up_obs i).2) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        rw [← Finset.mul_sum]
      rw [hfactor, sum_prod_transP_eq_one cfg.H hX, mul_one]
      have hd_one :
          (∑ down_obs : ∀ i : Fin k_d, Fin n × cfg.β_d i, ∑ v_d : Fin k_d → Fin n,
            ∏ i : Fin k_d, cfg.H.transP X (v_d i) * cfg.H.transP (v_d i) (down_obs i).1 *
              cfg.L_d i (v_d i) (down_obs i).2) = 1 := by
        rw [Finset.sum_comm, sum_sum_prod_pi
          (fun (i : Fin k_d) (v : Fin n) (go : Fin n × cfg.β_d i) =>
            cfg.H.transP X v * cfg.H.transP v go.1 * cfg.L_d i v go.2)]
        exact Finset.prod_eq_one fun i _ => sum_single_branch_eq_one cfg.H (cfg.hL_d i) hX
      have hu_one :
          (∑ up_obs : ∀ i : Fin k_u, Fin n × cfg.β_u i, ∑ v_u : Fin k_u → Fin n,
            ∏ i : Fin k_u, cfg.H.transP X (v_u i) * cfg.H.transP (v_u i) (up_obs i).1 *
              cfg.L_u i (v_u i) (up_obs i).2) = 1 := by
        rw [Finset.sum_comm, sum_sum_prod_pi
          (fun (i : Fin k_u) (v : Fin n) (go : Fin n × cfg.β_u i) =>
            cfg.H.transP X v * cfg.H.transP v go.1 * cfg.L_u i v go.2)]
        exact Finset.prod_eq_one fun i _ => sum_single_branch_eq_one cfg.H (cfg.hL_u i) hX
      rw [hd_one, hu_one, mul_one, mul_one]
    · have hnu0 : cfg.H.nuClass cfg.b_X X = 0 := by
        unfold PrunedHost.nuClass PrunedHost.nu
        have hd0 : cfg.H.degH X = 0 := by omega
        simp [hd0]
      simp [margOmegaWeight, hnu0]
  · exact (cfg.H.nuClass_isProb cfg.b_X).2

theorem rho0_isProb (cfg : ComparisonCfg n q r₀ m t k_d k_u) :
    IsProb (rho0 cfg) := by
  refine ⟨fun ω => ?_, ?_⟩
  · unfold rho0
    exact mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => cfg.H.nuClass_nonneg _ _)
      (Finset.prod_nonneg fun i _ =>
        downwardCompLaw_nonneg cfg.H (!cfg.b_X) (fun v o => (cfg.hL_d i v).1 o) _))
      (Finset.prod_nonneg fun i _ =>
        upwardCompLaw_nonneg cfg.H (!cfg.b_X) (fun v o => (cfg.hL_u i v).1 o) _)
  · rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    unfold rho0
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have h1 : ∑ f_dir : Fin r₀ → Fin n, ∏ j : Fin r₀, cfg.H.nuClass (!cfg.b_X) (f_dir j) = 1 := by
      rw [← Fintype.prod_sum (fun (_ : Fin r₀) (y : Fin n) => cfg.H.nuClass (!cfg.b_X) y)]
      exact Finset.prod_eq_one fun _ _ => (cfg.H.nuClass_isProb (!cfg.b_X)).2
    have h2 : ∑ down_obs : ∀ i : Fin k_d, Fin n × cfg.β_d i,
        ∏ i : Fin k_d, downwardCompLaw cfg.H (!cfg.b_X) (cfg.L_d i) (down_obs i) = 1 := by
      rw [← Fintype.prod_sum (fun i go => downwardCompLaw cfg.H (!cfg.b_X) (cfg.L_d i) go)]
      exact Finset.prod_eq_one fun i _ => (downwardCompLaw_isProb cfg.H (!cfg.b_X) (cfg.hL_d i)).2
    have h3 : ∑ up_obs : ∀ i : Fin k_u, Fin n × cfg.β_u i,
        ∏ i : Fin k_u, upwardCompLaw cfg.H (!cfg.b_X) (cfg.L_u i) (up_obs i) = 1 := by
      rw [← Fintype.prod_sum (fun i go => upwardCompLaw cfg.H (!cfg.b_X) (cfg.L_u i) go)]
      exact Finset.prod_eq_one fun i _ => (upwardCompLaw_isProb cfg.H (!cfg.b_X) (cfg.hL_u i)).2
    rw [h1, h2, h3, one_mul, mul_one]

theorem muComp_isProb (cfg : ComparisonCfg n q r₀ m t k_d k_u) :
    IsProb (muComp cfg) := by
  by_cases hmt : m = t
  · have heq : muComp cfg = rho0 cfg := by funext ω; simp [muComp, hmt]
    rw [heq]; exact rho0_isProb cfg
  · have heq : muComp cfg = mixLaw (1 / 2) (rho0 cfg) (sigmaOmega cfg) := by
      funext ω; unfold muComp mixLaw; simp only [hmt, ↓reduceIte]; ring
    rw [heq]
    exact IsProb.mixLaw (by norm_num) (by norm_num) (rho0_isProb cfg) (sigmaOmega_isProb cfg)

theorem rhoRef_isProb (cfg : ComparisonCfg n q r₀ m t k_d k_u) :
    IsProb (rhoRef cfg) := by
  have hY : IsProb (fun Y : Fin m → Fin n => ∏ j : Fin m, cfg.H.nuClass (!cfg.b_X) (Y j)) := by
    refine ⟨fun Y => Finset.prod_nonneg fun _ _ => cfg.H.nuClass_nonneg _ _, ?_⟩
    rw [← Fintype.prod_sum (fun (_ : Fin m) (y : Fin n) => cfg.H.nuClass (!cfg.b_X) y)]
    exact Finset.prod_eq_one fun _ _ => (cfg.H.nuClass_isProb (!cfg.b_X)).2
  exact IsProb.prodLaw (muComp_isProb cfg) hY

lemma muComp_eq_rho0_of_eq (cfg : ComparisonCfg n q r₀ m t k_d k_u) (hmt : m = t) :
    muComp cfg = rho0 cfg := by
  funext ω; simp [muComp, hmt]

/-- Positivity on the support: whenever `margJointLaw cfg (X, v_d, v_u, obs) > 0`, both
`rho0 cfg obs.1 > 0` and `∏ j, ν(Y j) > 0` and `rhoRef cfg obs > 0`. -/
lemma rho0_pos_of_margOmegaWeight_pos (cfg : ComparisonCfg n q r₀ m t k_d k_u)
    {X : Fin n} {v_d : Fin k_d → Fin n} {v_u : Fin k_u → Fin n} {ω : OmegaRec cfg}
    (hpos : 0 < margOmegaWeight cfg X v_d v_u ω) :
    0 < cfg.H.nuClass cfg.b_X X ∧ 0 < cfg.H.degH X ∧ cfg.H.hostG.side X = cfg.b_X ∧
      0 < rho0 cfg ω := by
  unfold margOmegaWeight at hpos
  have hnuX_pos : 0 < cfg.H.nuClass cfg.b_X X := by
    by_contra h0
    have heq : cfg.H.nuClass cfg.b_X X = 0 := le_antisymm (not_lt.mp h0) (cfg.H.nuClass_nonneg _ _)
    rw [heq, zero_mul, zero_mul, zero_mul] at hpos
    exact lt_irrefl 0 hpos
  have ⟨hdegX, hsideX⟩ := cfg.H.degH_pos_of_nuClass_pos hnuX_pos
  have h1_pos : 0 < ∏ j : Fin r₀, cfg.H.transP X (ω.1 j) := by
    by_contra h0
    have heq : ∏ j : Fin r₀, cfg.H.transP X (ω.1 j) = 0 :=
      le_antisymm (not_lt.mp h0) (Finset.prod_nonneg fun _ _ => cfg.H.transP_nonneg _ _)
    rw [heq, mul_zero, zero_mul, zero_mul] at hpos
    exact lt_irrefl 0 hpos
  have h2_pos : 0 < ∏ i : Fin k_d,
      cfg.H.transP X (v_d i) * cfg.H.transP (v_d i) (ω.2.1 i).1 * cfg.L_d i (v_d i) (ω.2.1 i).2 := by
    by_contra h0
    have heq : ∏ i : Fin k_d,
        cfg.H.transP X (v_d i) * cfg.H.transP (v_d i) (ω.2.1 i).1 *
          cfg.L_d i (v_d i) (ω.2.1 i).2 = 0 :=
      le_antisymm (not_lt.mp h0) (Finset.prod_nonneg fun i _ =>
        mul_nonneg (mul_nonneg (cfg.H.transP_nonneg _ _) (cfg.H.transP_nonneg _ _))
          ((cfg.hL_d i _).1 _))
    rw [heq, mul_zero, zero_mul] at hpos
    exact lt_irrefl 0 hpos
  have h3_pos : 0 < ∏ i : Fin k_u,
      cfg.H.transP X (v_u i) * cfg.H.transP (v_u i) (ω.2.2 i).1 * cfg.L_u i (v_u i) (ω.2.2 i).2 := by
    by_contra h0
    have heq : ∏ i : Fin k_u,
        cfg.H.transP X (v_u i) * cfg.H.transP (v_u i) (ω.2.2 i).1 *
          cfg.L_u i (v_u i) (ω.2.2 i).2 = 0 :=
      le_antisymm (not_lt.mp h0) (Finset.prod_nonneg fun i _ =>
        mul_nonneg (mul_nonneg (cfg.H.transP_nonneg _ _) (cfg.H.transP_nonneg _ _))
          ((cfg.hL_u i _).1 _))
    rw [heq, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  refine ⟨hnuX_pos, hdegX, hsideX, ?_⟩
  unfold rho0
  have hdir_pos : 0 < ∏ j : Fin r₀, cfg.H.nuClass (!cfg.b_X) (ω.1 j) := by
    refine Finset.prod_pos fun j _ => ?_
    have hPj : 0 < cfg.H.transP X (ω.1 j) := by
      by_contra h0
      have heq : cfg.H.transP X (ω.1 j) = 0 := le_antisymm (not_lt.mp h0) (cfg.H.transP_nonneg _ _)
      have hp0 := Finset.prod_eq_zero (f := fun j' : Fin r₀ => cfg.H.transP X (ω.1 j'))
        (Finset.mem_univ j) heq
      linarith
    have hadj := cfg.H.adj_of_transP_pos hPj
    have hside_j : cfg.H.hostG.side (ω.1 j) = !cfg.b_X :=
      side_eq_of_adj_not cfg.H (by simpa using hsideX) hadj
    have hdeg_j : 0 < cfg.H.degH (ω.1 j) := cfg.H.degH_pos_of_adj (cfg.H.subH.symm.symm _ _ hadj)
    unfold PrunedHost.nuClass PrunedHost.nu
    simp only [hside_j, ↓reduceIte]
    exact div_pos (Nat.cast_pos.mpr hdeg_j) (Nat.cast_pos.mpr cfg.H.edgeCountH_pos)
  have hdown_pos : 0 < ∏ i : Fin k_d, downwardCompLaw cfg.H (!cfg.b_X) (cfg.L_d i) (ω.2.1 i) := by
    refine Finset.prod_pos fun i _ => ?_
    have hterm_pos :
        0 < cfg.H.transP X (v_d i) * cfg.H.transP (v_d i) (ω.2.1 i).1 *
          cfg.L_d i (v_d i) (ω.2.1 i).2 := by
      by_contra h0
      have heq : cfg.H.transP X (v_d i) * cfg.H.transP (v_d i) (ω.2.1 i).1 *
          cfg.L_d i (v_d i) (ω.2.1 i).2 = 0 :=
        le_antisymm (not_lt.mp h0)
          (mul_nonneg (mul_nonneg (cfg.H.transP_nonneg _ _) (cfg.H.transP_nonneg _ _))
            ((cfg.hL_d i _).1 _))
      have hp0 := Finset.prod_eq_zero
        (f := fun i' : Fin k_d => cfg.H.transP X (v_d i') * cfg.H.transP (v_d i') (ω.2.1 i').1 *
          cfg.L_d i' (v_d i') (ω.2.1 i').2)
        (Finset.mem_univ i) heq
      linarith
    have hPXv : 0 < cfg.H.transP X (v_d i) := by
      by_contra h0
      have heq : cfg.H.transP X (v_d i) = 0 := le_antisymm (not_lt.mp h0) (cfg.H.transP_nonneg _ _)
      rw [heq, zero_mul, zero_mul] at hterm_pos; exact lt_irrefl 0 hterm_pos
    have hPvg : 0 < cfg.H.transP (v_d i) (ω.2.1 i).1 := by
      by_contra h0
      have heq : cfg.H.transP (v_d i) (ω.2.1 i).1 = 0 :=
        le_antisymm (not_lt.mp h0) (cfg.H.transP_nonneg _ _)
      rw [heq, mul_zero, zero_mul] at hterm_pos; exact lt_irrefl 0 hterm_pos
    have hLi : 0 < cfg.L_d i (v_d i) (ω.2.1 i).2 := by
      by_contra h0
      have heq : cfg.L_d i (v_d i) (ω.2.1 i).2 = 0 :=
        le_antisymm (not_lt.mp h0) ((cfg.hL_d i _).1 _)
      rw [heq, mul_zero] at hterm_pos; exact lt_irrefl 0 hterm_pos
    have hadjXv := cfg.H.adj_of_transP_pos hPXv
    have hadjvg := cfg.H.adj_of_transP_pos hPvg
    have hside_v : cfg.H.hostG.side (v_d i) = !cfg.b_X :=
      side_eq_of_adj_not cfg.H (by simpa using hsideX) hadjXv
    have hside_g : cfg.H.hostG.side (ω.2.1 i).1 = !(!cfg.b_X) := by
      rw [Bool.not_not]
      exact side_eq_of_adj_not cfg.H hside_v hadjvg
    have hnu_v : 0 < cfg.H.nuClass (!cfg.b_X) (v_d i) := by
      unfold PrunedHost.nuClass PrunedHost.nu
      simp only [hside_v, ↓reduceIte]
      exact div_pos (Nat.cast_pos.mpr (cfg.H.degH_pos_of_adj hadjvg))
        (Nat.cast_pos.mpr cfg.H.edgeCountH_pos)
    have hnu_g : 0 < cfg.H.nuClass (!(!cfg.b_X)) (ω.2.1 i).1 := by
      unfold PrunedHost.nuClass PrunedHost.nu
      simp only [hside_g, ↓reduceIte]
      exact div_pos (Nat.cast_pos.mpr (cfg.H.degH_pos_of_adj (cfg.H.subH.symm.symm _ _ hadjvg)))
        (Nat.cast_pos.mpr cfg.H.edgeCountH_pos)
    have hσ1 : 0 < branchSigma1 cfg.H (!cfg.b_X) (cfg.L_d i) (ω.2.1 i).2 := by
      unfold branchSigma1
      exact lt_of_lt_of_le (mul_pos hnu_v hLi)
        (Finset.single_le_sum
          (f := fun w : Fin n => cfg.H.nuClass (!cfg.b_X) w * cfg.L_d i w (ω.2.1 i).2)
          (fun w _ => mul_nonneg (cfg.H.nuClass_nonneg _ _) ((cfg.hL_d i w).1 _))
          (Finset.mem_univ (v_d i)))
    have hR : 0 < branchSmoothRatio cfg.H (!cfg.b_X) (cfg.L_d i) (ω.2.1 i).2 (ω.2.1 i).1 :=
      lt_of_lt_of_le (by norm_num)
        (half_le_branchSmoothRatio cfg.H (!cfg.b_X) (fun w o => (cfg.hL_d i w).1 o) _ _)
    unfold downwardCompLaw
    exact mul_pos (mul_pos hσ1 hnu_g) hR
  have hup_pos : 0 < ∏ i : Fin k_u, upwardCompLaw cfg.H (!cfg.b_X) (cfg.L_u i) (ω.2.2 i) := by
    refine Finset.prod_pos fun i _ => ?_
    have hterm_pos :
        0 < cfg.H.transP X (v_u i) * cfg.H.transP (v_u i) (ω.2.2 i).1 *
          cfg.L_u i (v_u i) (ω.2.2 i).2 := by
      by_contra h0
      have heq : cfg.H.transP X (v_u i) * cfg.H.transP (v_u i) (ω.2.2 i).1 *
          cfg.L_u i (v_u i) (ω.2.2 i).2 = 0 :=
        le_antisymm (not_lt.mp h0)
          (mul_nonneg (mul_nonneg (cfg.H.transP_nonneg _ _) (cfg.H.transP_nonneg _ _))
            ((cfg.hL_u i _).1 _))
      have hp0 := Finset.prod_eq_zero
        (f := fun i' : Fin k_u => cfg.H.transP X (v_u i') * cfg.H.transP (v_u i') (ω.2.2 i').1 *
          cfg.L_u i' (v_u i') (ω.2.2 i').2)
        (Finset.mem_univ i) heq
      linarith
    have hPXv : 0 < cfg.H.transP X (v_u i) := by
      by_contra h0
      have heq : cfg.H.transP X (v_u i) = 0 := le_antisymm (not_lt.mp h0) (cfg.H.transP_nonneg _ _)
      rw [heq, zero_mul, zero_mul] at hterm_pos; exact lt_irrefl 0 hterm_pos
    have hPvg : 0 < cfg.H.transP (v_u i) (ω.2.2 i).1 := by
      by_contra h0
      have heq : cfg.H.transP (v_u i) (ω.2.2 i).1 = 0 :=
        le_antisymm (not_lt.mp h0) (cfg.H.transP_nonneg _ _)
      rw [heq, mul_zero, zero_mul] at hterm_pos; exact lt_irrefl 0 hterm_pos
    have hLi : 0 < cfg.L_u i (v_u i) (ω.2.2 i).2 := by
      by_contra h0
      have heq : cfg.L_u i (v_u i) (ω.2.2 i).2 = 0 :=
        le_antisymm (not_lt.mp h0) ((cfg.hL_u i _).1 _)
      rw [heq, mul_zero] at hterm_pos; exact lt_irrefl 0 hterm_pos
    have hadjXv := cfg.H.adj_of_transP_pos hPXv
    have hadjvg := cfg.H.adj_of_transP_pos hPvg
    have hside_v : cfg.H.hostG.side (v_u i) = !cfg.b_X :=
      side_eq_of_adj_not cfg.H (by simpa using hsideX) hadjXv
    have hside_g : cfg.H.hostG.side (ω.2.2 i).1 = !(!cfg.b_X) := by
      rw [Bool.not_not]
      exact side_eq_of_adj_not cfg.H hside_v hadjvg
    have hnu_v : 0 < cfg.H.nuClass (!cfg.b_X) (v_u i) := by
      unfold PrunedHost.nuClass PrunedHost.nu
      simp only [hside_v, ↓reduceIte]
      exact div_pos (Nat.cast_pos.mpr (cfg.H.degH_pos_of_adj hadjvg))
        (Nat.cast_pos.mpr cfg.H.edgeCountH_pos)
    have hnu_g : 0 < cfg.H.nuClass (!(!cfg.b_X)) (ω.2.2 i).1 := by
      unfold PrunedHost.nuClass PrunedHost.nu
      simp only [hside_g, ↓reduceIte]
      exact div_pos (Nat.cast_pos.mpr (cfg.H.degH_pos_of_adj (cfg.H.subH.symm.symm _ _ hadjvg)))
        (Nat.cast_pos.mpr cfg.H.edgeCountH_pos)
    have hσ1 : 0 < branchSigma1 cfg.H (!cfg.b_X) (cfg.L_u i) (ω.2.2 i).2 := by
      unfold branchSigma1
      exact lt_of_lt_of_le (mul_pos hnu_v hLi)
        (Finset.single_le_sum
          (f := fun w : Fin n => cfg.H.nuClass (!cfg.b_X) w * cfg.L_u i w (ω.2.2 i).2)
          (fun w _ => mul_nonneg (cfg.H.nuClass_nonneg _ _) ((cfg.hL_u i w).1 _))
          (Finset.mem_univ (v_u i)))
    unfold upwardCompLaw
    exact mul_pos hσ1 hnu_g
  exact mul_pos (mul_pos hdir_pos hdown_pos) hup_pos

lemma rhoRef_pos_of_sigmaObs_pos (cfg : ComparisonCfg n q r₀ m t k_d k_u)
    {obs : ObsRec cfg} (hpos : 0 < sigmaObs cfg obs) :
    0 < rho0 cfg obs.1 ∧ 0 < sigmaOmega cfg obs.1 ∧
      0 < (∏ j : Fin m, cfg.H.nuClass (!cfg.b_X) (obs.2 j)) ∧ 0 < rhoRef cfg obs := by
  have hex : ∃ X v_d v_u, 0 < margJointLaw cfg (X, v_d, v_u, obs) := by
    by_contra hall
    push Not at hall
    have h0 : sigmaObs cfg obs = 0 := by
      unfold sigmaObs
      refine Finset.sum_eq_zero fun X _ => Finset.sum_eq_zero fun v_d _ =>
        Finset.sum_eq_zero fun v_u _ =>
          le_antisymm (hall X v_d v_u) (margJointLaw_nonneg cfg _)
    linarith
  rcases hex with ⟨X, v_d, v_u, hmj⟩
  unfold margJointLaw at hmj
  have hw_pos : 0 < margOmegaWeight cfg X v_d v_u obs.1 := by
    by_contra h0
    have heq : margOmegaWeight cfg X v_d v_u obs.1 = 0 :=
      le_antisymm (not_lt.mp h0) (margOmegaWeight_nonneg cfg _ _ _ _)
    rw [heq, zero_mul] at hmj
    exact lt_irrefl 0 hmj
  have hY_prod_pos : 0 < ∏ j : Fin m, cfg.H.transP X (obs.2 j) := by
    by_contra h0
    have heq : ∏ j : Fin m, cfg.H.transP X (obs.2 j) = 0 :=
      le_antisymm (not_lt.mp h0) (Finset.prod_nonneg fun _ _ => cfg.H.transP_nonneg _ _)
    rw [heq, mul_zero] at hmj
    exact lt_irrefl 0 hmj
  have ⟨_, _, hsideX, hrho0⟩ := rho0_pos_of_margOmegaWeight_pos cfg hw_pos
  have hσΩ : 0 < sigmaOmega cfg obs.1 := by
    unfold sigmaOmega
    refine lt_of_lt_of_le hw_pos ?_
    have h1 : margOmegaWeight cfg X v_d v_u obs.1 ≤
        ∑ v_u' : Fin k_u → Fin n, margOmegaWeight cfg X v_d v_u' obs.1 :=
      Finset.single_le_sum
        (f := fun v_u' : Fin k_u → Fin n => margOmegaWeight cfg X v_d v_u' obs.1)
        (fun _ _ => margOmegaWeight_nonneg cfg _ _ _ _) (Finset.mem_univ v_u)
    have h2 : ∑ v_u' : Fin k_u → Fin n, margOmegaWeight cfg X v_d v_u' obs.1 ≤
        ∑ v_d' : Fin k_d → Fin n, ∑ v_u' : Fin k_u → Fin n, margOmegaWeight cfg X v_d' v_u' obs.1 :=
      Finset.single_le_sum
        (f := fun v_d' : Fin k_d → Fin n => ∑ v_u' : Fin k_u → Fin n, margOmegaWeight cfg X v_d' v_u' obs.1)
        (fun _ _ => Finset.sum_nonneg fun _ _ =>
        margOmegaWeight_nonneg cfg _ _ _ _) (Finset.mem_univ v_d)
    have h3 : (∑ v_d' : Fin k_d → Fin n, ∑ v_u' : Fin k_u → Fin n,
          margOmegaWeight cfg X v_d' v_u' obs.1) ≤
        ∑ X' : Fin n, ∑ v_d' : Fin k_d → Fin n, ∑ v_u' : Fin k_u → Fin n,
          margOmegaWeight cfg X' v_d' v_u' obs.1 :=
      Finset.single_le_sum
        (f := fun X' : Fin n => ∑ v_d' : Fin k_d → Fin n, ∑ v_u' : Fin k_u → Fin n,
          margOmegaWeight cfg X' v_d' v_u' obs.1)
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        margOmegaWeight_nonneg cfg _ _ _ _) (Finset.mem_univ X)
    linarith
  have hY_nu : 0 < ∏ j : Fin m, cfg.H.nuClass (!cfg.b_X) (obs.2 j) := by
    refine Finset.prod_pos fun j _ => ?_
    have hPj : 0 < cfg.H.transP X (obs.2 j) := by
      by_contra h0
      have heq : cfg.H.transP X (obs.2 j) = 0 := le_antisymm (not_lt.mp h0) (cfg.H.transP_nonneg _ _)
      have hp0 := Finset.prod_eq_zero (f := fun j' : Fin m => cfg.H.transP X (obs.2 j'))
        (Finset.mem_univ j) heq
      linarith
    have hadj := cfg.H.adj_of_transP_pos hPj
    have hside_j : cfg.H.hostG.side (obs.2 j) = !cfg.b_X :=
      side_eq_of_adj_not cfg.H (by simpa using hsideX) hadj
    have hdeg_j : 0 < cfg.H.degH (obs.2 j) := cfg.H.degH_pos_of_adj (cfg.H.subH.symm.symm _ _ hadj)
    unfold PrunedHost.nuClass PrunedHost.nu
    simp only [hside_j, ↓reduceIte]
    exact div_pos (Nat.cast_pos.mpr hdeg_j) (Nat.cast_pos.mpr cfg.H.edgeCountH_pos)
  have hmu : 0 < muComp cfg obs.1 := by
    unfold muComp
    split_ifs
    · exact hrho0
    · linarith
  exact ⟨hrho0, hσΩ, hY_nu, mul_pos hmu hY_nu⟩

lemma localWeight_pos (cfg : ComparisonCfg n q r₀ m t k_d k_u) (α : ℝ)
    (X : Fin n) (up_obs : ∀ i : Fin k_u, Fin n × cfg.β_u i) :
    0 < localWeight cfg α X up_obs := by
  unfold localWeight
  refine mul_pos (mul_pos (Real.rpow_pos_of_pos (cfg.S.DeltaScore_pos X) _)
    (Real.rpow_pos_of_pos (cfg.S.TScore_pos X) _)) ?_
  exact Finset.prod_pos fun i _ =>
    Real.rpow_pos_of_pos (lt_of_lt_of_le (cfg.S.DeltaScore_pos X) (le_max_left _ _)) _

lemma localWeight_le_one (cfg : ComparisonCfg n q r₀ m t k_d k_u) {α : ℝ} (hα : 0 ≤ α)
    (X : Fin n) (up_obs : ∀ i : Fin k_u, Fin n × cfg.β_u i) :
    localWeight cfg α X up_obs ≤ 1 := by
  unfold localWeight
  have h1 : (cfg.S.DeltaScore X) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
    calc (cfg.S.DeltaScore X) ^ (-(1 / 2 : ℝ))
        ≤ (cfg.S.DeltaScore X) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (cfg.S.one_le_DeltaScore X) (by norm_num)
      _ = 1 := Real.rpow_zero _
  have h2 : (cfg.S.TScore X) ^ (-(α * (k_d : ℝ) / 2)) ≤ 1 := by
    have hexp : -(α * (k_d : ℝ) / 2) ≤ 0 := by
      have : 0 ≤ α * (k_d : ℝ) / 2 := by positivity
      linarith
    calc (cfg.S.TScore X) ^ (-(α * (k_d : ℝ) / 2))
        ≤ (cfg.S.TScore X) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [cfg.S.two_le_TScore X]) hexp
      _ = 1 := Real.rpow_zero _
  have h3 : ∏ i : Fin k_u, (max (cfg.S.DeltaScore X) (cfg.S.DeltaScore (up_obs i).1)) ^ (-gamma q) ≤ 1 := by
    have hγ_pos : 0 < gamma q := gamma_pos cfg.S.q_ge_two
    calc ∏ i : Fin k_u, (max (cfg.S.DeltaScore X) (cfg.S.DeltaScore (up_obs i).1)) ^ (-gamma q)
        ≤ ∏ _i : Fin k_u, (1 : ℝ) := by
          refine prod_le_prod_of_nonneg (fun i _ => Real.rpow_nonneg
            (le_trans (le_of_lt (cfg.S.DeltaScore_pos X)) (le_max_left _ _)) _) fun i _ => ?_
          calc (max (cfg.S.DeltaScore X) (cfg.S.DeltaScore (up_obs i).1)) ^ (-gamma q)
              ≤ (max (cfg.S.DeltaScore X) (cfg.S.DeltaScore (up_obs i).1)) ^ (0 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le
                  (le_trans (cfg.S.one_le_DeltaScore X) (le_max_left _ _)) (by linarith)
            _ = 1 := Real.rpow_zero _
      _ = 1 := by simp
  have h12 : (cfg.S.DeltaScore X) ^ (-(1 / 2 : ℝ)) * (cfg.S.TScore X) ^ (-(α * (k_d : ℝ) / 2)) ≤ 1 := by
    calc (cfg.S.DeltaScore X) ^ (-(1 / 2 : ℝ)) * (cfg.S.TScore X) ^ (-(α * (k_d : ℝ) / 2))
        ≤ 1 * 1 := mul_le_mul h1 h2 (Real.rpow_nonneg (le_of_lt (cfg.S.TScore_pos X)) _) zero_le_one
      _ = 1 := one_mul 1
  have h3_nn : 0 ≤ ∏ i : Fin k_u,
      (max (cfg.S.DeltaScore X) (cfg.S.DeltaScore (up_obs i).1)) ^ (-gamma q) :=
    Finset.prod_nonneg fun i _ =>
      Real.rpow_nonneg (le_trans (le_of_lt (cfg.S.DeltaScore_pos X)) (le_max_left _ _)) _
  calc (cfg.S.DeltaScore X) ^ (-(1 / 2 : ℝ)) * (cfg.S.TScore X) ^ (-(α * (k_d : ℝ) / 2)) *
        ∏ i : Fin k_u, (max (cfg.S.DeltaScore X) (cfg.S.DeltaScore (up_obs i).1)) ^ (-gamma q)
      ≤ 1 * 1 := mul_le_mul h12 h3 h3_nn zero_le_one
    _ = 1 := one_mul 1

/-- Lower bound `Z^{m/t} ≥ 2^{-(m/t) α k_d / 2} * τ^{-κ / 2}` when `1 ≤ τ`, `Δ(X) ≤ τ`, and
`∀ i, Δ(g_i) ≤ τ` on upward branches (`powers.tex`, lines 965–966). -/
lemma localWeight_rpow_ge_of_tau (cfg : ComparisonCfg n q r₀ m t k_d k_u) {α τ : ℝ}
    (hα : 0 ≤ α) (hτ1 : 1 ≤ τ)
    {X : Fin n} {up_obs : ∀ i : Fin k_u, Fin n × cfg.β_u i}
    (hΔX : cfg.S.DeltaScore X ≤ τ)
    (hΔu : ∀ i : Fin k_u, cfg.S.DeltaScore (up_obs i).1 ≤ τ) :
    (2 : ℝ) ^ (-(((m : ℝ) / (t : ℝ)) * (α * (k_d : ℝ) / 2))) *
      τ ^ (-(comparisonKappa q α m t k_d k_u / 2)) ≤
    (localWeight cfg α X up_obs) ^ ((m : ℝ) / (t : ℝ)) := by
  have hτ_pos : 0 < τ := lt_of_lt_of_le zero_lt_one hτ1
  have hγ_pos : 0 < gamma q := gamma_pos cfg.S.q_ge_two
  have hmt_pos : 0 < (m : ℝ) / (t : ℝ) := by
    have hm : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by have := cfg.hm_pos; omega)
    have ht : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by have := cfg.hm_pos; have := cfg.hm_le_t; omega)
    exact div_pos hm ht
  have h1 : τ ^ (-(1 / 2 : ℝ)) ≤ (cfg.S.DeltaScore X) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg (le_of_lt hτ_pos), Real.rpow_neg (le_of_lt (cfg.S.DeltaScore_pos X))]
    exact inv_anti₀ (Real.rpow_pos_of_pos (cfg.S.DeltaScore_pos X) _)
      (Real.rpow_le_rpow (le_of_lt (cfg.S.DeltaScore_pos X)) hΔX (by norm_num))
  have hTX_le : cfg.S.TScore X ≤ 2 * τ := by
    unfold ScoreSystem.TScore
    exact max_le (by linarith) (by linarith)
  have h2 : (2 : ℝ) ^ (-(α * (k_d : ℝ) / 2)) * τ ^ (-(α * (k_d : ℝ) / 2)) ≤
      (cfg.S.TScore X) ^ (-(α * (k_d : ℝ) / 2)) := by
    rw [← Real.mul_rpow (by norm_num) (le_of_lt hτ_pos),
      Real.rpow_neg (by positivity), Real.rpow_neg (le_of_lt (cfg.S.TScore_pos X))]
    exact inv_anti₀ (Real.rpow_pos_of_pos (cfg.S.TScore_pos X) _)
      (Real.rpow_le_rpow (le_of_lt (cfg.S.TScore_pos X)) hTX_le (by positivity))
  have h3 : τ ^ (-(gamma q * (k_u : ℝ))) ≤
      ∏ i : Fin k_u, (max (cfg.S.DeltaScore X) (cfg.S.DeltaScore (up_obs i).1)) ^ (-gamma q) := by
    have hprod : ∏ _i : Fin k_u, τ ^ (-gamma q) = τ ^ (-(gamma q * (k_u : ℝ))) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
        ← Real.rpow_mul (le_of_lt hτ_pos)]
      congr 1; ring
    rw [← hprod]
    refine prod_le_prod_of_nonneg (fun _ _ => Real.rpow_nonneg (le_of_lt hτ_pos) _) fun i _ => ?_
    have hA_pos : 0 < max (cfg.S.DeltaScore X) (cfg.S.DeltaScore (up_obs i).1) :=
      lt_of_lt_of_le (cfg.S.DeltaScore_pos X) (le_max_left _ _)
    have hA_le : max (cfg.S.DeltaScore X) (cfg.S.DeltaScore (up_obs i).1) ≤ τ :=
      max_le hΔX (hΔu i)
    rw [Real.rpow_neg (le_of_lt hτ_pos), Real.rpow_neg (le_of_lt hA_pos)]
    exact inv_anti₀ (Real.rpow_pos_of_pos hA_pos _)
      (Real.rpow_le_rpow (le_of_lt hA_pos) hA_le (le_of_lt hγ_pos))
  have hZ_ge :
      (2 : ℝ) ^ (-(α * (k_d : ℝ) / 2)) *
        τ ^ (-((1 + α * (k_d : ℝ) + 2 * gamma q * (k_u : ℝ)) / 2)) ≤
      localWeight cfg α X up_obs := by
    have h12 :
        τ ^ (-(1 / 2 : ℝ)) * ((2 : ℝ) ^ (-(α * (k_d : ℝ) / 2)) * τ ^ (-(α * (k_d : ℝ) / 2))) ≤
        (cfg.S.DeltaScore X) ^ (-(1 / 2 : ℝ)) * (cfg.S.TScore X) ^ (-(α * (k_d : ℝ) / 2)) :=
      mul_le_mul h1 h2 (by positivity) (Real.rpow_nonneg (le_of_lt (cfg.S.DeltaScore_pos X)) _)
    have h123 := mul_le_mul h12 h3 (Real.rpow_nonneg (le_of_lt hτ_pos) _)
      (mul_nonneg (Real.rpow_nonneg (le_of_lt (cfg.S.DeltaScore_pos X)) _)
        (Real.rpow_nonneg (le_of_lt (cfg.S.TScore_pos X)) _))
    have hcomb :
        (2 : ℝ) ^ (-(α * (k_d : ℝ) / 2)) *
          τ ^ (-((1 + α * (k_d : ℝ) + 2 * gamma q * (k_u : ℝ)) / 2)) =
        τ ^ (-(1 / 2 : ℝ)) * ((2 : ℝ) ^ (-(α * (k_d : ℝ) / 2)) * τ ^ (-(α * (k_d : ℝ) / 2))) *
          τ ^ (-(gamma q * (k_u : ℝ))) := by
      have hτ_comb :
          τ ^ (-(1 / 2 : ℝ)) * τ ^ (-(α * (k_d : ℝ) / 2)) * τ ^ (-(gamma q * (k_u : ℝ))) =
            τ ^ (-((1 + α * (k_d : ℝ) + 2 * gamma q * (k_u : ℝ)) / 2)) := by
        rw [← Real.rpow_add hτ_pos, ← Real.rpow_add hτ_pos]
        congr 1; ring
      rw [← hτ_comb]; ring
    rw [hcomb]
    exact h123
  have hpow := Real.rpow_le_rpow (by positivity) hZ_ge (le_of_lt hmt_pos)
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (le_of_lt hτ_pos) _),
    ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (le_of_lt hτ_pos)] at hpow
  have he1 : -(α * (k_d : ℝ) / 2) * ((m : ℝ) / (t : ℝ)) =
      -(((m : ℝ) / (t : ℝ)) * (α * (k_d : ℝ) / 2)) := by ring
  have he2 : -((1 + α * (k_d : ℝ) + 2 * gamma q * (k_u : ℝ)) / 2) * ((m : ℝ) / (t : ℝ)) =
      -(comparisonKappa q α m t k_d k_u / 2) := by
    unfold comparisonKappa; ring
  rw [he1, he2] at hpow
  exact hpow

/-- Single-branch marginal projection from `margJointLaw` for any downward branch `i`. -/
lemma margJointLaw_marginal_down (cfg : ComparisonCfg n q r₀ m t k_d k_u)
    (i₀ : Fin k_d) (x v g : Fin n) (o : cfg.β_d i₀) :
    marginal (margJointLaw cfg)
      (fun st => (st.1, st.2.1 i₀, (st.2.2.2.1.2.1 i₀).1, (st.2.2.2.1.2.1 i₀).2)) (x, v, g, o) =
    branchJointLaw cfg.H (!cfg.b_X) (cfg.L_d i₀) (x, v, g, o) := by
  classical
  have hmarg_eq :
      marginal (margJointLaw cfg)
        (fun st => (st.1, st.2.1 i₀, (st.2.2.2.1.2.1 i₀).1, (st.2.2.2.1.2.1 i₀).2)) (x, v, g, o) =
      ∑ st : MargState cfg,
        if (st.1, st.2.1 i₀, (st.2.2.2.1.2.1 i₀).1, (st.2.2.2.1.2.1 i₀).2) = (x, v, g, o) then
          margJointLaw cfg st
        else 0 := by
    unfold marginal
    exact Finset.sum_congr rfl fun _ _ => by congr 1
  rw [hmarg_eq]
  -- Unpack `MargState` into `(X, v_d, v_u, ω, Y)` (stopping at `ω : OmegaRec cfg`) and sum out `Y` first.
  rw [Fintype.sum_prod_type]
  conv_lhs =>
    arg 2; ext X
    rw [Fintype.sum_prod_type]
    arg 2; ext v_d
    rw [Fintype.sum_prod_type]
    arg 2; ext v_u
    rw [Fintype.sum_prod_type]
  have hY : ∀ X v_d v_u ω,
      ∑ Y : Fin m → Fin n,
        (if (X, v_d i₀, (ω.2.1 i₀).1, (ω.2.1 i₀).2) = (x, v, g, o) then
          margJointLaw cfg (X, v_d, v_u, (ω, Y))
        else 0) =
      if (X, v_d i₀, (ω.2.1 i₀).1, (ω.2.1 i₀).2) = (x, v, g, o) then
        margOmegaWeight cfg X v_d v_u ω
      else 0 := by
    intro X v_d v_u ω
    by_cases h : (X, v_d i₀, (ω.2.1 i₀).1, (ω.2.1 i₀).2) = (x, v, g, o)
    · simp only [h, ↓reduceIte, sum_margJointLaw_Y]
    · simp [h]
  simp_rw [hY]
  -- Collapse the `X` sum to `X = x`.
  have hX_coll : ∀ X : Fin n,
      (∑ v_d : Fin k_d → Fin n, ∑ v_u : Fin k_u → Fin n, ∑ ω : OmegaRec cfg,
        if (X, v_d i₀, (ω.2.1 i₀).1, (ω.2.1 i₀).2) = (x, v, g, o) then
          margOmegaWeight cfg X v_d v_u ω
        else 0) =
      if X = x then
        ∑ v_d : Fin k_d → Fin n, ∑ v_u : Fin k_u → Fin n, ∑ ω : OmegaRec cfg,
          if (v_d i₀, ω.2.1 i₀) = (v, (g, o)) then
            margOmegaWeight cfg x v_d v_u ω
          else 0
      else 0 := by
    intro X
    by_cases hXx : X = x
    · subst hXx
      simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun v_d _ => Finset.sum_congr rfl fun v_u _ =>
        Finset.sum_congr rfl fun ω _ => ?_
      have hiff : (X, v_d i₀, (ω.2.1 i₀).1, (ω.2.1 i₀).2) = (X, v, g, o) ↔
          (v_d i₀, ω.2.1 i₀) = (v, (g, o)) := by
        simp [Prod.mk.injEq]
      by_cases h : (v_d i₀, ω.2.1 i₀) = (v, (g, o))
      · simp only [eq_true h, eq_true (hiff.mpr h), ↓reduceIte]
      · simp only [eq_false h, eq_false (mt hiff.mp h), ↓reduceIte]
    · simp only [hXx, ↓reduceIte]
      refine Finset.sum_eq_zero fun v_d _ => Finset.sum_eq_zero fun v_u _ =>
        Finset.sum_eq_zero fun ω _ => ?_
      have hne : (X, v_d i₀, (ω.2.1 i₀).1, (ω.2.1 i₀).2) ≠ (x, v, g, o) := by
        intro h; exact hXx (Prod.mk.inj h).1
      simp [hne]
  simp only [hX_coll, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  -- Handle `degH x = 0` vs `0 < degH x`.
  by_cases hx : 0 < cfg.H.degH x
  · -- Factor out `f_dir`, `up_obs`, `v_u`, and all downward coordinates `i ≠ i₀`.
    simp_rw [Fintype.sum_prod_type]
    unfold margOmegaWeight
    have hfactor :
        ∑ v_d : Fin k_d → Fin n, ∑ v_u : Fin k_u → Fin n,
          ∑ f_dir : Fin r₀ → Fin n,
            ∑ down_obs : ∀ i : Fin k_d, Fin n × cfg.β_d i,
              ∑ up_obs : ∀ i : Fin k_u, Fin n × cfg.β_u i,
                (if (v_d i₀, down_obs i₀) = (v, (g, o)) then
                  cfg.H.nuClass cfg.b_X x * (∏ j : Fin r₀, cfg.H.transP x (f_dir j)) *
                    (∏ i : Fin k_d, cfg.H.transP x (v_d i) * cfg.H.transP (v_d i) (down_obs i).1 *
                      cfg.L_d i (v_d i) (down_obs i).2) *
                    (∏ i : Fin k_u, cfg.H.transP x (v_u i) * cfg.H.transP (v_u i) (up_obs i).1 *
                      cfg.L_u i (v_u i) (up_obs i).2)
                else 0) =
        cfg.H.nuClass cfg.b_X x *
          (∑ f_dir : Fin r₀ → Fin n, ∏ j : Fin r₀, cfg.H.transP x (f_dir j)) *
          (∑ v_u : Fin k_u → Fin n, ∑ up_obs : ∀ i : Fin k_u, Fin n × cfg.β_u i,
            ∏ i : Fin k_u, cfg.H.transP x (v_u i) * cfg.H.transP (v_u i) (up_obs i).1 *
              cfg.L_u i (v_u i) (up_obs i).2) *
          (∑ v_d : Fin k_d → Fin n, ∑ down_obs : ∀ i : Fin k_d, Fin n × cfg.β_d i,
            ∏ i : Fin k_d,
              (if i = i₀ then
                if v_d i = v ∧ (down_obs i).1 = g ∧ HEq (down_obs i).2 o then (1 : ℝ) else 0
              else 1) *
                (cfg.H.transP x (v_d i) * cfg.H.transP (v_d i) (down_obs i).1 *
                  cfg.L_d i (v_d i) (down_obs i).2)) := by
      have hind : ∀ (v_d : Fin k_d → Fin n) (down_obs : ∀ i : Fin k_d, Fin n × cfg.β_d i),
          (∏ i : Fin k_d,
            (if i = i₀ then
              if v_d i = v ∧ (down_obs i).1 = g ∧ HEq (down_obs i).2 o then (1 : ℝ) else 0
            else 1) *
              (cfg.H.transP x (v_d i) * cfg.H.transP (v_d i) (down_obs i).1 *
                cfg.L_d i (v_d i) (down_obs i).2)) =
          if (v_d i₀, down_obs i₀) = (v, (g, o)) then
            ∏ i : Fin k_d, cfg.H.transP x (v_d i) * cfg.H.transP (v_d i) (down_obs i).1 *
              cfg.L_d i (v_d i) (down_obs i).2
          else 0 := by
        intro v_d down_obs
        rw [Finset.prod_mul_distrib]
        have hp : (∏ i : Fin k_d,
            if i = i₀ then
              if v_d i = v ∧ (down_obs i).1 = g ∧ HEq (down_obs i).2 o then (1 : ℝ) else 0
            else 1) =
            if (v_d i₀, down_obs i₀) = (v, (g, o)) then 1 else 0 := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
          simp only [↓reduceIte]
          have hrest : ∏ i ∈ Finset.univ.erase i₀,
              (if i = i₀ then
                if v_d i = v ∧ (down_obs i).1 = g ∧ HEq (down_obs i).2 o then (1 : ℝ) else 0
              else 1) = 1 :=
            Finset.prod_eq_one fun i hi => by simp [(Finset.mem_erase.mp hi).1]
          rw [hrest, mul_one]
          have hiff : (v_d i₀ = v ∧ (down_obs i₀).1 = g ∧ HEq (down_obs i₀).2 o) ↔
              (v_d i₀, down_obs i₀) = (v, (g, o)) := by
            simp only [heq_eq_eq, Prod.ext_iff]
          by_cases h : (v_d i₀, down_obs i₀) = (v, (g, o))
          · simp only [eq_true h, eq_true (hiff.mpr h), ↓reduceIte]
          · simp only [eq_false h, eq_false (mt hiff.mp h), ↓reduceIte]
        rw [hp]
        by_cases h : (v_d i₀, down_obs i₀) = (v, (g, o)) <;> simp [h]
      simp_rw [hind]
      trans (∑ v_d : Fin k_d → Fin n, ∑ v_u : Fin k_u → Fin n, ∑ f_dir : Fin r₀ → Fin n,
          ∑ down_obs : ∀ i : Fin k_d, Fin n × cfg.β_d i,
            ∑ up_obs : ∀ i : Fin k_u, Fin n × cfg.β_u i,
              (cfg.H.nuClass cfg.b_X x * (∏ j : Fin r₀, cfg.H.transP x (f_dir j))) *
              (if (v_d i₀, down_obs i₀) = (v, (g, o)) then
                ∏ i : Fin k_d, cfg.H.transP x (v_d i) * cfg.H.transP (v_d i) (down_obs i).1 *
                  cfg.L_d i (v_d i) (down_obs i).2 else 0) *
              (∏ i : Fin k_u, cfg.H.transP x (v_u i) * cfg.H.transP (v_u i) (up_obs i).1 *
                cfg.L_u i (v_u i) (up_obs i).2))
      · refine Finset.sum_congr rfl fun v_d _ => Finset.sum_congr rfl fun v_u _ =>
          Finset.sum_congr rfl fun f_dir _ => Finset.sum_congr rfl fun down_obs _ =>
            Finset.sum_congr rfl fun up_obs _ => ?_
        by_cases h : (v_d i₀, down_obs i₀) = (v, (g, o)) <;> simp [h, mul_assoc]
      · simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        simp_rw [← Finset.mul_sum]
        ring
    rw [hfactor, sum_prod_transP_eq_one cfg.H hx, mul_one]
    have hu_one :
        (∑ v_u : Fin k_u → Fin n, ∑ up_obs : ∀ i : Fin k_u, Fin n × cfg.β_u i,
          ∏ i : Fin k_u, cfg.H.transP x (v_u i) * cfg.H.transP (v_u i) (up_obs i).1 *
            cfg.L_u i (v_u i) (up_obs i).2) = 1 := by
      rw [sum_sum_prod_pi
        (fun (i : Fin k_u) (v' : Fin n) (go' : Fin n × cfg.β_u i) =>
          cfg.H.transP x v' * cfg.H.transP v' go'.1 * cfg.L_u i v' go'.2)]
      exact Finset.prod_eq_one fun i _ => sum_single_branch_eq_one cfg.H (cfg.hL_u i) hx
    rw [hu_one, mul_one,
      sum_sum_prod_pi (fun (i : Fin k_d) (v' : Fin n) (go' : Fin n × cfg.β_d i) =>
        (if i = i₀ then
          if v' = v ∧ go'.1 = g ∧ HEq go'.2 o then (1 : ℝ) else 0
        else 1) *
          (cfg.H.transP x v' * cfg.H.transP v' go'.1 * cfg.L_d i v' go'.2)),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hrest_one :
        ∏ i ∈ Finset.univ.erase i₀,
          ∑ v' : Fin n, ∑ go' : Fin n × cfg.β_d i,
            (if i = i₀ then
              if v' = v ∧ go'.1 = g ∧ HEq go'.2 o then (1 : ℝ) else 0
            else 1) *
              (cfg.H.transP x v' * cfg.H.transP v' go'.1 * cfg.L_d i v' go'.2) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      simp only [hne, ↓reduceIte, one_mul]
      exact sum_single_branch_eq_one cfg.H (cfg.hL_d i) hx
    rw [hrest_one, mul_one]
    have hi₀_eq :
        ∑ v' : Fin n, ∑ go' : Fin n × cfg.β_d i₀,
          (if i₀ = i₀ then
            if v' = v ∧ go'.1 = g ∧ HEq go'.2 o then (1 : ℝ) else 0
          else 1) *
            (cfg.H.transP x v' * cfg.H.transP v' go'.1 * cfg.L_d i₀ v' go'.2) =
        cfg.H.transP x v * cfg.H.transP v g * cfg.L_d i₀ v o := by
      simp only [↓reduceIte, heq_eq_eq]
      have h1 : ∀ v' : Fin n,
          (∑ go' : Fin n × cfg.β_d i₀,
            (if v' = v ∧ go'.1 = g ∧ go'.2 = o then (1 : ℝ) else 0) *
              (cfg.H.transP x v' * cfg.H.transP v' go'.1 * cfg.L_d i₀ v' go'.2)) =
          if v' = v then cfg.H.transP x v' * cfg.H.transP v' g * cfg.L_d i₀ v' o else 0 := by
        intro v'
        by_cases hv' : v' = v
        · subst hv'
          simp only [↓reduceIte, true_and]
          have h2 : ∀ go' : Fin n × cfg.β_d i₀,
              (if go'.1 = g ∧ go'.2 = o then (1 : ℝ) else 0) *
                (cfg.H.transP x v' * cfg.H.transP v' go'.1 * cfg.L_d i₀ v' go'.2) =
              if go' = (g, o) then
                cfg.H.transP x v' * cfg.H.transP v' g * cfg.L_d i₀ v' o else 0 := by
            intro go'
            by_cases hgo : go' = (g, o)
            · subst hgo; simp
            · have hne : ¬(go'.1 = g ∧ go'.2 = o) := fun ⟨h1, h2⟩ => hgo (Prod.ext h1 h2)
              simp only [eq_false hgo, eq_false hne, ↓reduceIte, zero_mul]
          simp_rw [h2]
          simp
        · simp only [hv', ↓reduceIte]
          refine Finset.sum_eq_zero fun go' _ => ?_
          simp only [false_and, ↓reduceIte, zero_mul]
      simp_rw [h1]
      simp
    rw [hi₀_eq]
    unfold branchJointLaw
    have hrev := cfg.H.nuClass_mul_transP_symm cfg.b_X x v
    calc cfg.H.nuClass cfg.b_X x * (cfg.H.transP x v * cfg.H.transP v g * cfg.L_d i₀ v o)
        = (cfg.H.nuClass cfg.b_X x * cfg.H.transP x v) * cfg.H.transP v g * cfg.L_d i₀ v o := by ring
      _ = cfg.H.nuClass (!cfg.b_X) v * cfg.H.transP v x * cfg.H.transP v g * cfg.L_d i₀ v o := by
          rw [hrev]
  · -- `degH x = 0`: both sides vanish identically.
    have hnu0 : cfg.H.nuClass cfg.b_X x = 0 := by
      unfold PrunedHost.nuClass PrunedHost.nu
      have hd0 : cfg.H.degH x = 0 := by omega
      simp [hd0]
    have hPvx : cfg.H.transP v x = 0 := by
      have hnot : ¬cfg.H.subH.Adj v x := fun hadj =>
        hx (cfg.H.degH_pos_of_adj (cfg.H.subH.symm.symm _ _ hadj))
      simp [PrunedHost.transP, hnot]
    simp [margOmegaWeight, branchJointLaw, hnu0, hPvx]

/-- Single-branch marginal projection from `margJointLaw` for any upward branch `i`. -/
lemma margJointLaw_marginal_up (cfg : ComparisonCfg n q r₀ m t k_d k_u)
    (i₀ : Fin k_u) (x v g : Fin n) (o : cfg.β_u i₀) :
    marginal (margJointLaw cfg)
      (fun st => (st.1, st.2.2.1 i₀, (st.2.2.2.1.2.2 i₀).1, (st.2.2.2.1.2.2 i₀).2)) (x, v, g, o) =
    branchJointLaw cfg.H (!cfg.b_X) (cfg.L_u i₀) (x, v, g, o) := by
  classical
  have hmarg_eq :
      marginal (margJointLaw cfg)
        (fun st => (st.1, st.2.2.1 i₀, (st.2.2.2.1.2.2 i₀).1, (st.2.2.2.1.2.2 i₀).2)) (x, v, g, o) =
      ∑ st : MargState cfg,
        if (st.1, st.2.2.1 i₀, (st.2.2.2.1.2.2 i₀).1, (st.2.2.2.1.2.2 i₀).2) = (x, v, g, o) then
          margJointLaw cfg st
        else 0 := by
    unfold marginal
    exact Finset.sum_congr rfl fun _ _ => by congr 1
  rw [hmarg_eq]
  rw [Fintype.sum_prod_type]
  conv_lhs =>
    arg 2; ext X
    rw [Fintype.sum_prod_type]
    arg 2; ext v_d
    rw [Fintype.sum_prod_type]
    arg 2; ext v_u
    rw [Fintype.sum_prod_type]
  have hY : ∀ X v_d v_u ω,
      ∑ Y : Fin m → Fin n,
        (if (X, v_u i₀, (ω.2.2 i₀).1, (ω.2.2 i₀).2) = (x, v, g, o) then
          margJointLaw cfg (X, v_d, v_u, (ω, Y))
        else 0) =
      if (X, v_u i₀, (ω.2.2 i₀).1, (ω.2.2 i₀).2) = (x, v, g, o) then
        margOmegaWeight cfg X v_d v_u ω
      else 0 := by
    intro X v_d v_u ω
    by_cases h : (X, v_u i₀, (ω.2.2 i₀).1, (ω.2.2 i₀).2) = (x, v, g, o)
    · simp only [h, ↓reduceIte, sum_margJointLaw_Y]
    · simp [h]
  simp_rw [hY]
  have hX_coll : ∀ X : Fin n,
      (∑ v_d : Fin k_d → Fin n, ∑ v_u : Fin k_u → Fin n, ∑ ω : OmegaRec cfg,
        if (X, v_u i₀, (ω.2.2 i₀).1, (ω.2.2 i₀).2) = (x, v, g, o) then
          margOmegaWeight cfg X v_d v_u ω
        else 0) =
      if X = x then
        ∑ v_d : Fin k_d → Fin n, ∑ v_u : Fin k_u → Fin n, ∑ ω : OmegaRec cfg,
          if (v_u i₀, ω.2.2 i₀) = (v, (g, o)) then
            margOmegaWeight cfg x v_d v_u ω
          else 0
      else 0 := by
    intro X
    by_cases hXx : X = x
    · subst hXx
      simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun v_d _ => Finset.sum_congr rfl fun v_u _ =>
        Finset.sum_congr rfl fun ω _ => ?_
      have hiff : (X, v_u i₀, (ω.2.2 i₀).1, (ω.2.2 i₀).2) = (X, v, g, o) ↔
          (v_u i₀, ω.2.2 i₀) = (v, (g, o)) := by
        simp [Prod.mk.injEq]
      by_cases h : (v_u i₀, ω.2.2 i₀) = (v, (g, o))
      · simp only [eq_true h, eq_true (hiff.mpr h), ↓reduceIte]
      · simp only [eq_false h, eq_false (mt hiff.mp h), ↓reduceIte]
    · simp only [hXx, ↓reduceIte]
      refine Finset.sum_eq_zero fun v_d _ => Finset.sum_eq_zero fun v_u _ =>
        Finset.sum_eq_zero fun ω _ => ?_
      have hne : (X, v_u i₀, (ω.2.2 i₀).1, (ω.2.2 i₀).2) ≠ (x, v, g, o) := by
        intro h; exact hXx (Prod.mk.inj h).1
      simp [hne]
  simp only [hX_coll, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hx : 0 < cfg.H.degH x
  · simp_rw [Fintype.sum_prod_type]
    unfold margOmegaWeight
    have hfactor :
        ∑ v_d : Fin k_d → Fin n, ∑ v_u : Fin k_u → Fin n,
          ∑ f_dir : Fin r₀ → Fin n,
            ∑ down_obs : ∀ i : Fin k_d, Fin n × cfg.β_d i,
              ∑ up_obs : ∀ i : Fin k_u, Fin n × cfg.β_u i,
                (if (v_u i₀, up_obs i₀) = (v, (g, o)) then
                  cfg.H.nuClass cfg.b_X x * (∏ j : Fin r₀, cfg.H.transP x (f_dir j)) *
                    (∏ i : Fin k_d, cfg.H.transP x (v_d i) * cfg.H.transP (v_d i) (down_obs i).1 *
                      cfg.L_d i (v_d i) (down_obs i).2) *
                    (∏ i : Fin k_u, cfg.H.transP x (v_u i) * cfg.H.transP (v_u i) (up_obs i).1 *
                      cfg.L_u i (v_u i) (up_obs i).2)
                else 0) =
        cfg.H.nuClass cfg.b_X x *
          (∑ f_dir : Fin r₀ → Fin n, ∏ j : Fin r₀, cfg.H.transP x (f_dir j)) *
          (∑ v_d : Fin k_d → Fin n, ∑ down_obs : ∀ i : Fin k_d, Fin n × cfg.β_d i,
            ∏ i : Fin k_d, cfg.H.transP x (v_d i) * cfg.H.transP (v_d i) (down_obs i).1 *
              cfg.L_d i (v_d i) (down_obs i).2) *
          (∑ v_u : Fin k_u → Fin n, ∑ up_obs : ∀ i : Fin k_u, Fin n × cfg.β_u i,
            ∏ i : Fin k_u,
              (if i = i₀ then
                if v_u i = v ∧ (up_obs i).1 = g ∧ HEq (up_obs i).2 o then (1 : ℝ) else 0
              else 1) *
                (cfg.H.transP x (v_u i) * cfg.H.transP (v_u i) (up_obs i).1 *
                  cfg.L_u i (v_u i) (up_obs i).2)) := by
      have hind : ∀ (v_u : Fin k_u → Fin n) (up_obs : ∀ i : Fin k_u, Fin n × cfg.β_u i),
          (∏ i : Fin k_u,
            (if i = i₀ then
              if v_u i = v ∧ (up_obs i).1 = g ∧ HEq (up_obs i).2 o then (1 : ℝ) else 0
            else 1) *
              (cfg.H.transP x (v_u i) * cfg.H.transP (v_u i) (up_obs i).1 *
                cfg.L_u i (v_u i) (up_obs i).2)) =
          if (v_u i₀, up_obs i₀) = (v, (g, o)) then
            ∏ i : Fin k_u, cfg.H.transP x (v_u i) * cfg.H.transP (v_u i) (up_obs i).1 *
              cfg.L_u i (v_u i) (up_obs i).2
          else 0 := by
        intro v_u up_obs
        rw [Finset.prod_mul_distrib]
        have hp : (∏ i : Fin k_u,
            if i = i₀ then
              if v_u i = v ∧ (up_obs i).1 = g ∧ HEq (up_obs i).2 o then (1 : ℝ) else 0
            else 1) =
            if (v_u i₀, up_obs i₀) = (v, (g, o)) then 1 else 0 := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
          simp only [↓reduceIte]
          have hrest : ∏ i ∈ Finset.univ.erase i₀,
              (if i = i₀ then
                if v_u i = v ∧ (up_obs i).1 = g ∧ HEq (up_obs i).2 o then (1 : ℝ) else 0
              else 1) = 1 :=
            Finset.prod_eq_one fun i hi => by simp [(Finset.mem_erase.mp hi).1]
          rw [hrest, mul_one]
          have hiff : (v_u i₀ = v ∧ (up_obs i₀).1 = g ∧ HEq (up_obs i₀).2 o) ↔
              (v_u i₀, up_obs i₀) = (v, (g, o)) := by
            simp only [heq_eq_eq, Prod.ext_iff]
          by_cases h : (v_u i₀, up_obs i₀) = (v, (g, o))
          · simp only [eq_true h, eq_true (hiff.mpr h), ↓reduceIte]
          · simp only [eq_false h, eq_false (mt hiff.mp h), ↓reduceIte]
        rw [hp]
        by_cases h : (v_u i₀, up_obs i₀) = (v, (g, o)) <;> simp [h]
      simp_rw [hind]
      trans (∑ v_d : Fin k_d → Fin n, ∑ v_u : Fin k_u → Fin n, ∑ f_dir : Fin r₀ → Fin n,
          ∑ down_obs : ∀ i : Fin k_d, Fin n × cfg.β_d i,
            ∑ up_obs : ∀ i : Fin k_u, Fin n × cfg.β_u i,
              (cfg.H.nuClass cfg.b_X x * (∏ j : Fin r₀, cfg.H.transP x (f_dir j))) *
              (∏ i : Fin k_d, cfg.H.transP x (v_d i) * cfg.H.transP (v_d i) (down_obs i).1 *
                cfg.L_d i (v_d i) (down_obs i).2) *
              (if (v_u i₀, up_obs i₀) = (v, (g, o)) then
                ∏ i : Fin k_u, cfg.H.transP x (v_u i) * cfg.H.transP (v_u i) (up_obs i).1 *
                  cfg.L_u i (v_u i) (up_obs i).2 else 0))
      · refine Finset.sum_congr rfl fun v_d _ => Finset.sum_congr rfl fun v_u _ =>
          Finset.sum_congr rfl fun f_dir _ => Finset.sum_congr rfl fun down_obs _ =>
            Finset.sum_congr rfl fun up_obs _ => ?_
        by_cases h : (v_u i₀, up_obs i₀) = (v, (g, o)) <;> simp [h, mul_assoc]
      · simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        simp_rw [← Finset.mul_sum]
    rw [hfactor, sum_prod_transP_eq_one cfg.H hx, mul_one]
    have hd_one :
        (∑ v_d : Fin k_d → Fin n, ∑ down_obs : ∀ i : Fin k_d, Fin n × cfg.β_d i,
          ∏ i : Fin k_d, cfg.H.transP x (v_d i) * cfg.H.transP (v_d i) (down_obs i).1 *
            cfg.L_d i (v_d i) (down_obs i).2) = 1 := by
      rw [sum_sum_prod_pi
        (fun (i : Fin k_d) (v' : Fin n) (go' : Fin n × cfg.β_d i) =>
          cfg.H.transP x v' * cfg.H.transP v' go'.1 * cfg.L_d i v' go'.2)]
      exact Finset.prod_eq_one fun i _ => sum_single_branch_eq_one cfg.H (cfg.hL_d i) hx
    rw [hd_one, mul_one,
      sum_sum_prod_pi (fun (i : Fin k_u) (v' : Fin n) (go' : Fin n × cfg.β_u i) =>
        (if i = i₀ then
          if v' = v ∧ go'.1 = g ∧ HEq go'.2 o then (1 : ℝ) else 0
        else 1) *
          (cfg.H.transP x v' * cfg.H.transP v' go'.1 * cfg.L_u i v' go'.2)),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hrest_one :
        ∏ i ∈ Finset.univ.erase i₀,
          ∑ v' : Fin n, ∑ go' : Fin n × cfg.β_u i,
            (if i = i₀ then
              if v' = v ∧ go'.1 = g ∧ HEq go'.2 o then (1 : ℝ) else 0
            else 1) *
              (cfg.H.transP x v' * cfg.H.transP v' go'.1 * cfg.L_u i v' go'.2) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      simp only [hne, ↓reduceIte, one_mul]
      exact sum_single_branch_eq_one cfg.H (cfg.hL_u i) hx
    rw [hrest_one, mul_one]
    have hi₀_eq :
        ∑ v' : Fin n, ∑ go' : Fin n × cfg.β_u i₀,
          (if i₀ = i₀ then
            if v' = v ∧ go'.1 = g ∧ HEq go'.2 o then (1 : ℝ) else 0
          else 1) *
            (cfg.H.transP x v' * cfg.H.transP v' go'.1 * cfg.L_u i₀ v' go'.2) =
        cfg.H.transP x v * cfg.H.transP v g * cfg.L_u i₀ v o := by
      simp only [↓reduceIte, heq_eq_eq]
      have h1 : ∀ v' : Fin n,
          (∑ go' : Fin n × cfg.β_u i₀,
            (if v' = v ∧ go'.1 = g ∧ go'.2 = o then (1 : ℝ) else 0) *
              (cfg.H.transP x v' * cfg.H.transP v' go'.1 * cfg.L_u i₀ v' go'.2)) =
          if v' = v then cfg.H.transP x v' * cfg.H.transP v' g * cfg.L_u i₀ v' o else 0 := by
        intro v'
        by_cases hv' : v' = v
        · subst hv'
          simp only [↓reduceIte, true_and]
          have h2 : ∀ go' : Fin n × cfg.β_u i₀,
              (if go'.1 = g ∧ go'.2 = o then (1 : ℝ) else 0) *
                (cfg.H.transP x v' * cfg.H.transP v' go'.1 * cfg.L_u i₀ v' go'.2) =
              if go' = (g, o) then
                cfg.H.transP x v' * cfg.H.transP v' g * cfg.L_u i₀ v' o else 0 := by
            intro go'
            by_cases hgo : go' = (g, o)
            · subst hgo; simp
            · have hne : ¬(go'.1 = g ∧ go'.2 = o) := fun ⟨h1, h2⟩ => hgo (Prod.ext h1 h2)
              simp only [eq_false hgo, eq_false hne, ↓reduceIte, zero_mul]
          simp_rw [h2]
          simp
        · simp only [hv', ↓reduceIte]
          refine Finset.sum_eq_zero fun go' _ => ?_
          simp only [false_and, ↓reduceIte, zero_mul]
      simp_rw [h1]
      simp
    rw [hi₀_eq]
    unfold branchJointLaw
    have hrev := cfg.H.nuClass_mul_transP_symm cfg.b_X x v
    calc cfg.H.nuClass cfg.b_X x * (cfg.H.transP x v * cfg.H.transP v g * cfg.L_u i₀ v o)
        = (cfg.H.nuClass cfg.b_X x * cfg.H.transP x v) * cfg.H.transP v g * cfg.L_u i₀ v o := by ring
      _ = cfg.H.nuClass (!cfg.b_X) v * cfg.H.transP v x * cfg.H.transP v g * cfg.L_u i₀ v o := by
          rw [hrev]
  · have hnu0 : cfg.H.nuClass cfg.b_X x = 0 := by
      unfold PrunedHost.nuClass PrunedHost.nu
      have hd0 : cfg.H.degH x = 0 := by omega
      simp [hd0]
    have hPvx : cfg.H.transP v x = 0 := by
      have hnot : ¬cfg.H.subH.Adj v x := fun hadj =>
        hx (cfg.H.degH_pos_of_adj (cfg.H.subH.symm.symm _ _ hadj))
      simp [PrunedHost.transP, hnot]
    simp [margOmegaWeight, branchJointLaw, hnu0, hPvx]

/-- Full `t`-step energy sum (using `r₀ + t = q` distinct steps, weights `Z` and `Z'`,
and product reference divisor `ρ_0 ⊗ ν^{⊗ t}`). Used directly for `m = t` and for the
`> 4q` common-neighbour regime of `m < t` (`powers.tex`, §5.5). -/
noncomputable def fullStepEnergySum (cfg : ComparisonCfg n q r₀ m t k_d k_u) (α : ℝ)
    (J : Fin n → Fin n → Finset (Fin n))
    (Good_d : ∀ i : Fin k_d, Fin n → Fin n → cfg.β_d i → Prop)
    (Good_u : ∀ i : Fin k_u, Fin n → Fin n → cfg.β_u i → Prop) : ℝ := by
  classical
  exact ∑ ω : OmegaRec cfg,
    if 0 < rho0 cfg ω then
      ∑ Y : Fin t → Fin n,
        if DirectDistinct ω.1 Y ∧ ∀ j : Fin t, 0 < cfg.H.nuClass (!cfg.b_X) (Y j) then
          (∑ X₁ : Fin n, ∑ X₂ : Fin n,
            ∑ v_d₁ : Fin k_d → Fin n, ∑ v_d₂ : Fin k_d → Fin n,
            ∑ v_u₁ : Fin k_u → Fin n, ∑ v_u₂ : Fin k_u → Fin n,
              if LocalGood cfg Good_d Good_u X₁ ω ∧ LocalGood cfg Good_d Good_u X₂ ω ∧
                  AllowedPairs cfg J v_d₁ v_u₁ v_d₂ v_u₂ ω then
                (margOmegaWeight cfg X₁ v_d₁ v_u₁ ω *
                  (∏ j : Fin t, cfg.H.transP X₁ (Y j)) * localWeight cfg α X₁ ω.2.2) *
                (margOmegaWeight cfg X₂ v_d₂ v_u₂ ω *
                  (∏ j : Fin t, cfg.H.transP X₂ (Y j)) * localWeight cfg α X₂ ω.2.2)
              else 0) /
            (rho0 cfg ω * ∏ j : Fin t, cfg.H.nuClass (!cfg.b_X) (Y j))
        else 0
    else 0

/-- Explicit energy bound constant for `fullStepEnergySum` (`m = t`). -/
noncomputable def fullStepEnergyConst {n : ℕ} (H : PrunedHost n) (q k_d k_u : ℕ)
    (C_flow C_d C_e : ℝ) : ℝ :=
  (2 * C_flow * C_d) ^ k_d * (C_flow * C_e) ^ k_u *
    (2 * (H.c_hi / H.c_edge) * (H.c_hi / H.c_lo ^ 2) ^ q)

/-- Standalone `q`-step Cauchy–Schwarz + `eq:delta` energy core (`powers.tex`, lines 987–994). -/
private lemma fullStepEnergy_core_sum_le {n q : ℕ} (H : PrunedHost n) (S : ScoreSystem H q)
    (b_X : Bool) :
    let a_f : (Fin q → Fin n) → Fin n → ℝ := fun f X =>
      H.nuClass b_X X * ∏ k : Fin q, H.transP X (f k)
    ∑ f ∈ Finset.univ.filter (fun f : Fin q → Fin n => Function.Injective f),
      (if ∀ k : Fin q, 0 < H.nuClass (!b_X) (f k) then
        (∑ X : Fin n, a_f f X / Real.sqrt (S.DeltaScore X)) ^ 2 /
          ∏ k : Fin q, H.nuClass (!b_X) (f k)
      else 0) ≤
    2 * (H.c_hi / H.c_edge) * (H.c_hi / H.c_lo ^ 2) ^ q := by
  classical
  intro a_f
  have hq2 : 2 ≤ q := S.q_ge_two
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr H.n_pos
  have hd_pos : 0 < H.d := H.d_pos
  have hp_pos : 0 < H.p := H.p_pos
  have hch_pos : 0 < H.c_hi := H.c_hi_pos
  have hcl_pos : 0 < H.c_lo := H.c_lo_pos
  have hce_pos : 0 < H.c_edge := H.c_edge_pos
  have hper_f : ∀ f ∈ Finset.univ.filter (fun f : Fin q → Fin n => Function.Injective f),
      (if ∀ k : Fin q, 0 < H.nuClass (!b_X) (f k) then
        (∑ X : Fin n, a_f f X / Real.sqrt (S.DeltaScore X)) ^ 2 /
          ∏ k : Fin q, H.nuClass (!b_X) (f k)
      else 0) ≤
      (2 * (H.c_hi / H.c_edge) * (H.c_hi / H.c_lo ^ 2) ^ q) *
        ∑ X : Fin n, a_f f X := by
    intro f hf
    have hfinj : Function.Injective f := (Finset.mem_filter.mp hf).2
    have ha_nn : ∀ X : Fin n, 0 ≤ a_f f X := fun X =>
      mul_nonneg (H.nuClass_nonneg _ _) (Finset.prod_nonneg fun _ _ => H.transP_nonneg _ _)
    by_cases hpos_f : ∀ k : Fin q, 0 < H.nuClass (!b_X) (f k)
    · simp only [hpos_f, implies_true, ↓reduceIte]
      have hcs := cauchy_schwarz_div_sqrt (Finset.univ : Finset (Fin n))
        (fun X _ => ha_nn X) (fun X _ => S.DeltaScore_pos X)
      have hsum_div :
          ∑ X : Fin n, a_f f X / S.DeltaScore X ≤
            (2 * (H.c_hi / H.c_edge) * (H.c_hi / H.c_lo ^ 2) ^ q) *
              ∏ k : Fin q, H.nuClass (!b_X) (f k) := by
        have hpt : ∀ X : Fin n,
            a_f f X / S.DeltaScore X ≤
              (((H.c_hi / H.c_edge) / (n : ℝ)) *
                ((H.c_hi / H.c_lo ^ 2) ^ q * (H.p ^ q)⁻¹) *
                ∏ k : Fin q, H.nuClass (!b_X) (f k)) *
                (if X ∈ commonNbrs H.hostG.graph f then 1 / S.DeltaScore X else 0) := by
          intro X
          by_cases hX_pos : 0 < a_f f X
          · have hnuX_pos : 0 < H.nuClass b_X X := by
              by_contra h0
              have heq : H.nuClass b_X X = 0 :=
                le_antisymm (not_lt.mp h0) (H.nuClass_nonneg _ _)
              dsimp only [a_f] at hX_pos; rw [heq, zero_mul] at hX_pos; exact lt_irrefl 0 hX_pos
            have ⟨hdegX, hsideX⟩ := H.degH_pos_of_nuClass_pos hnuX_pos
            have hadj_all : ∀ k : Fin q, H.subH.Adj X (f k) := by
              intro k
              have hPk : 0 < H.transP X (f k) := by
                by_contra h0
                have heq : H.transP X (f k) = 0 :=
                  le_antisymm (not_lt.mp h0) (H.transP_nonneg _ _)
                have hp0 := Finset.prod_eq_zero (f := fun k' : Fin q => H.transP X (f k'))
                  (Finset.mem_univ k) heq
                dsimp only [a_f] at hX_pos; rw [hp0, mul_zero] at hX_pos; exact lt_irrefl 0 hX_pos
              exact H.adj_of_transP_pos hPk
            have hmem : X ∈ commonNbrs H.hostG.graph f := by
              unfold commonNbrs
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k => H.subH_le (hadj_all k)⟩
            simp only [hmem, ↓reduceIte]
            have hnuX_le : H.nuClass b_X X ≤ (H.c_hi / H.c_edge) / (n : ℝ) := by
              unfold PrunedHost.nuClass PrunedHost.nu
              simp only [hsideX, ↓reduceIte]
              have hd_hi : (H.degH X : ℝ) ≤ H.c_hi * H.d := (H.degH_bounds X hdegX).2
              have he_lo : H.c_edge * (n : ℝ) * H.d ≤ (H.edgeCountH : ℝ) := H.edgeCountH_ge
              calc (H.degH X : ℝ) / (H.edgeCountH : ℝ)
                  ≤ (H.c_hi * H.d) / (H.c_edge * (n : ℝ) * H.d) :=
                    div_le_div₀ (by positivity) hd_hi (by positivity) he_lo
                _ = (H.c_hi / H.c_edge) / (n : ℝ) := by
                    field_simp [ne_of_gt hd_pos, ne_of_gt hce_pos, ne_of_gt hn_pos]
            have hprodP_le :
                ∏ k : Fin q, H.transP X (f k) ≤
                  ((H.c_hi / H.c_lo ^ 2) ^ q * (H.p ^ q)⁻¹) *
                    ∏ k : Fin q, H.nuClass (!b_X) (f k) := by
              calc ∏ k : Fin q, H.transP X (f k)
                  ≤ ∏ k : Fin q,
                      ((H.c_hi / H.c_lo ^ 2) * H.p⁻¹ * H.nuClass (!b_X) (f k)) := by
                    refine prod_le_prod_of_nonneg (fun k _ => H.transP_nonneg _ _) fun k _ => ?_
                    have hside_k : H.hostG.side (f k) = !b_X :=
                      side_eq_of_adj_not H (by simpa using hsideX) (hadj_all k)
                    have hnu_eq : H.nuClass (!b_X) (f k) = H.nu (f k) := by
                      simp [PrunedHost.nuClass, hside_k]
                    rw [hnu_eq]
                    exact H.transP_le_inv_p_mul_nu X (f k)
                _ = ((H.c_hi / H.c_lo ^ 2) ^ q * (H.p ^ q)⁻¹) *
                      ∏ k : Fin q, H.nuClass (!b_X) (f k) := by
                    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
                      Fintype.card_fin, mul_pow, inv_pow]
            have ha_le : a_f f X ≤
                ((H.c_hi / H.c_edge) / (n : ℝ)) *
                  (((H.c_hi / H.c_lo ^ 2) ^ q * (H.p ^ q)⁻¹) *
                    ∏ k : Fin q, H.nuClass (!b_X) (f k)) :=
              mul_le_mul hnuX_le hprodP_le
                (Finset.prod_nonneg fun _ _ => H.transP_nonneg _ _) (by positivity)
            calc a_f f X / S.DeltaScore X
                ≤ (((H.c_hi / H.c_edge) / (n : ℝ)) *
                    (((H.c_hi / H.c_lo ^ 2) ^ q * (H.p ^ q)⁻¹) *
                      ∏ k : Fin q, H.nuClass (!b_X) (f k))) / S.DeltaScore X :=
                  div_le_div_of_nonneg_right ha_le (le_of_lt (S.DeltaScore_pos X))
              _ = (((H.c_hi / H.c_edge) / (n : ℝ)) *
                    ((H.c_hi / H.c_lo ^ 2) ^ q * (H.p ^ q)⁻¹) *
                    ∏ k : Fin q, H.nuClass (!b_X) (f k)) *
                    (1 / S.DeltaScore X) := by ring
          · have ha0 : a_f f X = 0 := le_antisymm (not_lt.mp hX_pos) (ha_nn X)
            rw [ha0, zero_div]
            have hprod_nn : 0 ≤ ∏ k : Fin q, H.nuClass (!b_X) (f k) :=
              Finset.prod_nonneg fun _ _ => H.nuClass_nonneg _ _
            refine mul_nonneg (mul_nonneg (by positivity) hprod_nn) ?_
            split_ifs
            · exact div_nonneg zero_le_one (le_of_lt (S.DeltaScore_pos X))
            · exact le_rfl
        have hprod_nn : 0 ≤ ∏ k : Fin q, H.nuClass (!b_X) (f k) :=
          Finset.prod_nonneg fun _ _ => H.nuClass_nonneg _ _
        calc ∑ X : Fin n, a_f f X / S.DeltaScore X
            ≤ ∑ X : Fin n,
                (((H.c_hi / H.c_edge) / (n : ℝ)) *
                  ((H.c_hi / H.c_lo ^ 2) ^ q * (H.p ^ q)⁻¹) *
                  ∏ k : Fin q, H.nuClass (!b_X) (f k)) *
                  (if X ∈ commonNbrs H.hostG.graph f then 1 / S.DeltaScore X else 0) :=
              Finset.sum_le_sum fun X _ => hpt X
          _ = (((H.c_hi / H.c_edge) / (n : ℝ)) *
                ((H.c_hi / H.c_lo ^ 2) ^ q * (H.p ^ q)⁻¹) *
                ∏ k : Fin q, H.nuClass (!b_X) (f k)) *
                ∑ X ∈ commonNbrs H.hostG.graph f, 1 / S.DeltaScore X := by
              rw [← Finset.mul_sum, ← Finset.sum_filter]
              congr 2; ext X; simp
          _ ≤ (((H.c_hi / H.c_edge) / (n : ℝ)) *
                ((H.c_hi / H.c_lo ^ 2) ^ q * (H.p ^ q)⁻¹) *
                ∏ k : Fin q, H.nuClass (!b_X) (f k)) *
                (2 * (n : ℝ) * H.p ^ q) :=
              mul_le_mul_of_nonneg_left (S.eq_delta_DScore hq2 le_rfl hfinj)
                (mul_nonneg (by positivity) hprod_nn)
          _ = (2 * (H.c_hi / H.c_edge) * (H.c_hi / H.c_lo ^ 2) ^ q) *
                ∏ k : Fin q, H.nuClass (!b_X) (f k) := by
              have hpq : H.p ^ q ≠ 0 := pow_ne_zero q (ne_of_gt hp_pos)
              field_simp [ne_of_gt hn_pos, hpq]
      have hden_pos : 0 < ∏ k : Fin q, H.nuClass (!b_X) (f k) :=
        Finset.prod_pos fun k _ => hpos_f k
      calc (∑ X : Fin n, a_f f X / Real.sqrt (S.DeltaScore X)) ^ 2 /
              ∏ k : Fin q, H.nuClass (!b_X) (f k)
          ≤ ((∑ X : Fin n, a_f f X) * (∑ X : Fin n, a_f f X / S.DeltaScore X)) /
              ∏ k : Fin q, H.nuClass (!b_X) (f k) :=
            div_le_div_of_nonneg_right hcs (le_of_lt hden_pos)
        _ ≤ ((∑ X : Fin n, a_f f X) *
              ((2 * (H.c_hi / H.c_edge) * (H.c_hi / H.c_lo ^ 2) ^ q) *
                ∏ k : Fin q, H.nuClass (!b_X) (f k))) /
              ∏ k : Fin q, H.nuClass (!b_X) (f k) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsum_div (Finset.sum_nonneg fun X _ => ha_nn X))
              (le_of_lt hden_pos)
        _ = (2 * (H.c_hi / H.c_edge) * (H.c_hi / H.c_lo ^ 2) ^ q) *
              ∑ X : Fin n, a_f f X := by
            rw [← mul_assoc, mul_div_cancel_right₀ _ (ne_of_gt hden_pos), mul_comm]
    · simp only [eq_false hpos_f, ↓reduceIte]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun X _ => ha_nn X)
  calc ∑ f ∈ Finset.univ.filter (fun f : Fin q → Fin n => Function.Injective f), _
      ≤ ∑ f ∈ Finset.univ.filter (fun f : Fin q → Fin n => Function.Injective f),
          (2 * (H.c_hi / H.c_edge) * (H.c_hi / H.c_lo ^ 2) ^ q) *
            ∑ X : Fin n, a_f f X := Finset.sum_le_sum hper_f
    _ = (2 * (H.c_hi / H.c_edge) * (H.c_hi / H.c_lo ^ 2) ^ q) *
          ∑ f ∈ Finset.univ.filter (fun f : Fin q → Fin n => Function.Injective f),
            ∑ X : Fin n, a_f f X := (Finset.mul_sum _ _ _).symm
    _ ≤ (2 * (H.c_hi / H.c_edge) * (H.c_hi / H.c_lo ^ 2) ^ q) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc ∑ f ∈ Finset.univ.filter (fun f : Fin q → Fin n => Function.Injective f),
                ∑ X : Fin n, a_f f X
            ≤ ∑ f : Fin q → Fin n, ∑ X : Fin n, a_f f X :=
              Finset.sum_le_univ_sum_of_nonneg fun f =>
                Finset.sum_nonneg fun X _ => mul_nonneg (H.nuClass_nonneg _ _)
                  (Finset.prod_nonneg fun _ _ => H.transP_nonneg _ _)
          _ = ∑ X : Fin n, H.nuClass b_X X *
                ∑ f : Fin q → Fin n, ∏ k : Fin q, H.transP X (f k) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun X _ => (Finset.mul_sum _ _ _).symm
          _ = ∑ X : Fin n, H.nuClass b_X X := by
              refine Finset.sum_congr rfl fun X _ => ?_
              by_cases hX : 0 < H.degH X
              · rw [sum_prod_transP_eq_one H hX, mul_one]
              · have hnu0 : H.nuClass b_X X = 0 := by
                  unfold PrunedHost.nuClass PrunedHost.nu
                  have hd0 : H.degH X = 0 := by omega
                  simp [hd0]
                simp [hnu0]
          _ = 1 := (H.nuClass_isProb b_X).2
    _ = 2 * (H.c_hi / H.c_edge) * (H.c_hi / H.c_lo ^ 2) ^ q := mul_one _

/-- **§5.5 Core `q`-step Cauchy–Schwarz + `eq:delta` energy bound (`powers.tex`, lines 980–994):**
for any `cfg` (independent of `m`), `fullStepEnergySum ≤ fullStepEnergyConst`. -/
theorem fullStepEnergySum_le (cfg : ComparisonCfg n q r₀ m t k_d k_u) (α : ℝ)
    (J : Fin n → Fin n → Finset (Fin n))
    {C_flow C_d C_e : ℝ} (hCflow : 0 ≤ C_flow) (hCd : 0 ≤ C_d) (hCe : 0 ≤ C_e)
    (hflow : ∀ v z : Fin n, z ≠ v →
      ∑ g : Fin n,
        (if z ∉ J v g then
          cfg.H.transP v g * cfg.H.transP z g / (cfg.H.nu g * (cfg.S.DeltaScore g) ^ (gamma q))
        else 0) ≤ C_flow)
    (Good_d : ∀ i : Fin k_d, Fin n → Fin n → cfg.β_d i → Prop)
    (hdown : ∀ i u g o, Good_d i u g o →
      (cfg.S.DeltaScore g) ^ (gamma q) / branchSmoothRatio cfg.H (!cfg.b_X) (cfg.L_d i) o g ≤
        C_d * ((cfg.S.TScore u) ^ α / branchSmoothRatio cfg.H (!cfg.b_X) (cfg.L_d i) o u))
    (Good_u : ∀ i : Fin k_u, Fin n → Fin n → cfg.β_u i → Prop)
    (heither : ∀ i u g o, Good_u i u g o →
      branchLikRatio cfg.H (!cfg.b_X) (cfg.L_u i) o u ≤
        C_e * (max (cfg.S.DeltaScore u) (cfg.S.DeltaScore g)) ^ (gamma q)) :
    fullStepEnergySum cfg α J Good_d Good_u ≤
      fullStepEnergyConst cfg.H q k_d k_u C_flow C_d C_e := by
  classical
  unfold fullStepEnergySum
  -- Step 1: for fixed `(f_dir, Y, X₁, X₂)`, factor out the `k_d` downward and `k_u` upward
  -- paired sums using `sum_sum_prod_pi` and `Fintype.prod_sum`.
  have hT_pow_eq : ∀ u : Fin n,
      (cfg.S.TScore u) ^ (-(α * (k_d : ℝ) / 2)) =
        ∏ _i : Fin k_d, (cfg.S.TScore u) ^ (-(α / 2)) := by
    intro u
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
      ← Real.rpow_mul (le_of_lt (cfg.S.TScore_pos u))]
    congr 1; ring
  have hbranch_factor : ∀ (X₁ X₂ : Fin n),
      cfg.H.hostG.side X₁ = cfg.b_X → cfg.H.hostG.side X₂ = cfg.b_X →
      (∑ down_obs : ∀ i : Fin k_d, Fin n × cfg.β_d i,
        ∑ up_obs : ∀ i : Fin k_u, Fin n × cfg.β_u i,
          if (∀ i : Fin k_d, 0 < downwardCompLaw cfg.H (!cfg.b_X) (cfg.L_d i) (down_obs i)) ∧
              (∀ i : Fin k_u, 0 < upwardCompLaw cfg.H (!cfg.b_X) (cfg.L_u i) (up_obs i)) then
            (∑ v_d₁ : Fin k_d → Fin n, ∑ v_d₂ : Fin k_d → Fin n,
              ∑ v_u₁ : Fin k_u → Fin n, ∑ v_u₂ : Fin k_u → Fin n,
                if (∀ i : Fin k_d, v_d₂ i ≠ v_d₁ i ∧ v_d₂ i ∉ J (v_d₁ i) (down_obs i).1 ∧
                      Good_d i X₁ (down_obs i).1 (down_obs i).2 ∧
                      Good_d i X₂ (down_obs i).1 (down_obs i).2) ∧
                    (∀ i : Fin k_u, v_u₂ i ≠ v_u₁ i ∧ v_u₂ i ∉ J (v_u₁ i) (up_obs i).1 ∧
                      Good_u i X₁ (up_obs i).1 (up_obs i).2 ∧
                      Good_u i X₂ (up_obs i).1 (up_obs i).2) then
                  (∏ i : Fin k_d,
                    ((cfg.S.TScore X₁) ^ (-(α / 2)) * cfg.H.transP X₁ (v_d₁ i) *
                      cfg.H.transP (v_d₁ i) (down_obs i).1 * cfg.L_d i (v_d₁ i) (down_obs i).2) *
                    ((cfg.S.TScore X₂) ^ (-(α / 2)) * cfg.H.transP X₂ (v_d₂ i) *
                      cfg.H.transP (v_d₂ i) (down_obs i).1 * cfg.L_d i (v_d₂ i) (down_obs i).2)) *
                  (∏ i : Fin k_u,
                    ((max (cfg.S.DeltaScore X₁) (cfg.S.DeltaScore (up_obs i).1)) ^ (-gamma q) *
                      cfg.H.transP X₁ (v_u₁ i) * cfg.H.transP (v_u₁ i) (up_obs i).1 *
                      cfg.L_u i (v_u₁ i) (up_obs i).2) *
                    ((max (cfg.S.DeltaScore X₂) (cfg.S.DeltaScore (up_obs i).1)) ^ (-gamma q) *
                      cfg.H.transP X₂ (v_u₂ i) * cfg.H.transP (v_u₂ i) (up_obs i).1 *
                      cfg.L_u i (v_u₂ i) (up_obs i).2))
                else 0) /
              ((∏ i : Fin k_d, downwardCompLaw cfg.H (!cfg.b_X) (cfg.L_d i) (down_obs i)) *
                (∏ i : Fin k_u, upwardCompLaw cfg.H (!cfg.b_X) (cfg.L_u i) (up_obs i)))
          else 0) ≤
      (2 * C_flow * C_d) ^ k_d * (C_flow * C_e) ^ k_u := by
    intro X₁ X₂ hX₁_side hX₂_side
    have hside₁ : cfg.H.hostG.side X₁ = !(!cfg.b_X) := by simpa using hX₁_side
    have hside₂ : cfg.H.hostG.side X₂ = !(!cfg.b_X) := by simpa using hX₂_side
    -- Separate the inner product over `v_d` and `v_u` into a product of downward and upward sums.
    have heq :
        (∑ down_obs : ∀ i : Fin k_d, Fin n × cfg.β_d i,
          ∑ up_obs : ∀ i : Fin k_u, Fin n × cfg.β_u i,
            if (∀ i : Fin k_d, 0 < downwardCompLaw cfg.H (!cfg.b_X) (cfg.L_d i) (down_obs i)) ∧
                (∀ i : Fin k_u, 0 < upwardCompLaw cfg.H (!cfg.b_X) (cfg.L_u i) (up_obs i)) then
              (∑ v_d₁ : Fin k_d → Fin n, ∑ v_d₂ : Fin k_d → Fin n,
                ∑ v_u₁ : Fin k_u → Fin n, ∑ v_u₂ : Fin k_u → Fin n,
                  if (∀ i : Fin k_d, v_d₂ i ≠ v_d₁ i ∧ v_d₂ i ∉ J (v_d₁ i) (down_obs i).1 ∧
                        Good_d i X₁ (down_obs i).1 (down_obs i).2 ∧
                        Good_d i X₂ (down_obs i).1 (down_obs i).2) ∧
                      (∀ i : Fin k_u, v_u₂ i ≠ v_u₁ i ∧ v_u₂ i ∉ J (v_u₁ i) (up_obs i).1 ∧
                        Good_u i X₁ (up_obs i).1 (up_obs i).2 ∧
                        Good_u i X₂ (up_obs i).1 (up_obs i).2) then
                    (∏ i : Fin k_d,
                      ((cfg.S.TScore X₁) ^ (-(α / 2)) * cfg.H.transP X₁ (v_d₁ i) *
                        cfg.H.transP (v_d₁ i) (down_obs i).1 * cfg.L_d i (v_d₁ i) (down_obs i).2) *
                      ((cfg.S.TScore X₂) ^ (-(α / 2)) * cfg.H.transP X₂ (v_d₂ i) *
                        cfg.H.transP (v_d₂ i) (down_obs i).1 * cfg.L_d i (v_d₂ i) (down_obs i).2)) *
                    (∏ i : Fin k_u,
                      ((max (cfg.S.DeltaScore X₁) (cfg.S.DeltaScore (up_obs i).1)) ^ (-gamma q) *
                        cfg.H.transP X₁ (v_u₁ i) * cfg.H.transP (v_u₁ i) (up_obs i).1 *
                        cfg.L_u i (v_u₁ i) (up_obs i).2) *
                      ((max (cfg.S.DeltaScore X₂) (cfg.S.DeltaScore (up_obs i).1)) ^ (-gamma q) *
                        cfg.H.transP X₂ (v_u₂ i) * cfg.H.transP (v_u₂ i) (up_obs i).1 *
                        cfg.L_u i (v_u₂ i) (up_obs i).2))
                  else 0) /
                ((∏ i : Fin k_d, downwardCompLaw cfg.H (!cfg.b_X) (cfg.L_d i) (down_obs i)) *
                  (∏ i : Fin k_u, upwardCompLaw cfg.H (!cfg.b_X) (cfg.L_u i) (up_obs i)))
            else 0) =
        (∏ i : Fin k_d, downwardPairedSum cfg.H cfg.S (!cfg.b_X) (cfg.L_d i) α J (Good_d i) X₁ X₂) *
        (∏ i : Fin k_u, upwardPairedSum cfg.H cfg.S (!cfg.b_X) (cfg.L_u i) J (Good_u i) X₁ X₂) := by
      have hinner_d : ∀ (down_obs : ∀ i : Fin k_d, Fin n × cfg.β_d i),
          (if ∀ i : Fin k_d, 0 < downwardCompLaw cfg.H (!cfg.b_X) (cfg.L_d i) (down_obs i) then
            (∑ v_d₁ : Fin k_d → Fin n, ∑ v_d₂ : Fin k_d → Fin n,
              if ∀ i : Fin k_d, v_d₂ i ≠ v_d₁ i ∧ v_d₂ i ∉ J (v_d₁ i) (down_obs i).1 ∧
                  Good_d i X₁ (down_obs i).1 (down_obs i).2 ∧
                  Good_d i X₂ (down_obs i).1 (down_obs i).2 then
                ∏ i : Fin k_d,
                  ((cfg.S.TScore X₁) ^ (-(α / 2)) * cfg.H.transP X₁ (v_d₁ i) *
                    cfg.H.transP (v_d₁ i) (down_obs i).1 * cfg.L_d i (v_d₁ i) (down_obs i).2) *
                  ((cfg.S.TScore X₂) ^ (-(α / 2)) * cfg.H.transP X₂ (v_d₂ i) *
                    cfg.H.transP (v_d₂ i) (down_obs i).1 * cfg.L_d i (v_d₂ i) (down_obs i).2)
              else 0) /
            ∏ i : Fin k_d, downwardCompLaw cfg.H (!cfg.b_X) (cfg.L_d i) (down_obs i)
          else 0) =
          ∏ i : Fin k_d,
            if 0 < downwardCompLaw cfg.H (!cfg.b_X) (cfg.L_d i) (down_obs i) then
              (∑ v₁ : Fin n, ∑ v₂ : Fin n,
                if v₂ ≠ v₁ ∧ v₂ ∉ J v₁ (down_obs i).1 ∧
                    Good_d i X₁ (down_obs i).1 (down_obs i).2 ∧
                    Good_d i X₂ (down_obs i).1 (down_obs i).2 then
                  ((cfg.S.TScore X₁) ^ (-(α / 2)) * cfg.H.transP X₁ v₁ *
                    cfg.H.transP v₁ (down_obs i).1 * cfg.L_d i v₁ (down_obs i).2) *
                  ((cfg.S.TScore X₂) ^ (-(α / 2)) * cfg.H.transP X₂ v₂ *
                    cfg.H.transP v₂ (down_obs i).1 * cfg.L_d i v₂ (down_obs i).2)
                else 0) / downwardCompLaw cfg.H (!cfg.b_X) (cfg.L_d i) (down_obs i)
            else 0 := by
        intro down_obs
        by_cases hall : ∀ i : Fin k_d, 0 < downwardCompLaw cfg.H (!cfg.b_X) (cfg.L_d i) (down_obs i)
        · simp only [hall, implies_true, ↓reduceIte]
          rw [Finset.prod_div_distrib]
          congr 1
          rw [← sum_sum_prod_pi (fun (i : Fin k_d) (v₁ v₂ : Fin n) =>
            if v₂ ≠ v₁ ∧ v₂ ∉ J v₁ (down_obs i).1 ∧
                Good_d i X₁ (down_obs i).1 (down_obs i).2 ∧
                Good_d i X₂ (down_obs i).1 (down_obs i).2 then
              ((cfg.S.TScore X₁) ^ (-(α / 2)) * cfg.H.transP X₁ v₁ *
                cfg.H.transP v₁ (down_obs i).1 * cfg.L_d i v₁ (down_obs i).2) *
              ((cfg.S.TScore X₂) ^ (-(α / 2)) * cfg.H.transP X₂ v₂ *
                cfg.H.transP v₂ (down_obs i).1 * cfg.L_d i v₂ (down_obs i).2)
            else 0)]
          refine Finset.sum_congr rfl fun v_d₁ _ => Finset.sum_congr rfl fun v_d₂ _ => ?_
          by_cases hgood : ∀ i : Fin k_d, v_d₂ i ≠ v_d₁ i ∧ v_d₂ i ∉ J (v_d₁ i) (down_obs i).1 ∧
              Good_d i X₁ (down_obs i).1 (down_obs i).2 ∧ Good_d i X₂ (down_obs i).1 (down_obs i).2
          · simp only [eq_true hgood, ↓reduceIte]
            refine Finset.prod_congr rfl fun i _ => ?_
            simp only [eq_true (hgood i), ↓reduceIte]
          · simp only [eq_false hgood, ↓reduceIte]
            push Not at hgood
            rcases hgood with ⟨i₀, hi₀⟩
            symm
            refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
            have hneg : ¬(v_d₂ i₀ ≠ v_d₁ i₀ ∧ v_d₂ i₀ ∉ J (v_d₁ i₀) (down_obs i₀).1 ∧
                Good_d i₀ X₁ (down_obs i₀).1 (down_obs i₀).2 ∧
                Good_d i₀ X₂ (down_obs i₀).1 (down_obs i₀).2) := by
              intro ⟨h1, h2, h3, h4⟩; exact hi₀ h1 h2 h3 h4
            simp only [eq_false hneg, ↓reduceIte]
        · simp only [eq_false hall, ↓reduceIte]
          push Not at hall
          rcases hall with ⟨i₀, hi₀⟩
          symm
          refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
          have hnot : ¬(0 < downwardCompLaw cfg.H (!cfg.b_X) (cfg.L_d i₀) (down_obs i₀)) :=
            not_lt.mpr hi₀
          simp only [eq_false hnot, ↓reduceIte]
      have hinner_u : ∀ (up_obs : ∀ i : Fin k_u, Fin n × cfg.β_u i),
          (if ∀ i : Fin k_u, 0 < upwardCompLaw cfg.H (!cfg.b_X) (cfg.L_u i) (up_obs i) then
            (∑ v_u₁ : Fin k_u → Fin n, ∑ v_u₂ : Fin k_u → Fin n,
              if ∀ i : Fin k_u, v_u₂ i ≠ v_u₁ i ∧ v_u₂ i ∉ J (v_u₁ i) (up_obs i).1 ∧
                  Good_u i X₁ (up_obs i).1 (up_obs i).2 ∧
                  Good_u i X₂ (up_obs i).1 (up_obs i).2 then
                ∏ i : Fin k_u,
                  ((max (cfg.S.DeltaScore X₁) (cfg.S.DeltaScore (up_obs i).1)) ^ (-gamma q) *
                    cfg.H.transP X₁ (v_u₁ i) * cfg.H.transP (v_u₁ i) (up_obs i).1 *
                    cfg.L_u i (v_u₁ i) (up_obs i).2) *
                  ((max (cfg.S.DeltaScore X₂) (cfg.S.DeltaScore (up_obs i).1)) ^ (-gamma q) *
                    cfg.H.transP X₂ (v_u₂ i) * cfg.H.transP (v_u₂ i) (up_obs i).1 *
                    cfg.L_u i (v_u₂ i) (up_obs i).2)
              else 0) /
            ∏ i : Fin k_u, upwardCompLaw cfg.H (!cfg.b_X) (cfg.L_u i) (up_obs i)
          else 0) =
          ∏ i : Fin k_u,
            if 0 < upwardCompLaw cfg.H (!cfg.b_X) (cfg.L_u i) (up_obs i) then
              (∑ v₁ : Fin n, ∑ v₂ : Fin n,
                if v₂ ≠ v₁ ∧ v₂ ∉ J v₁ (up_obs i).1 ∧
                    Good_u i X₁ (up_obs i).1 (up_obs i).2 ∧
                    Good_u i X₂ (up_obs i).1 (up_obs i).2 then
                  ((max (cfg.S.DeltaScore X₁) (cfg.S.DeltaScore (up_obs i).1)) ^ (-gamma q) *
                    cfg.H.transP X₁ v₁ * cfg.H.transP v₁ (up_obs i).1 * cfg.L_u i v₁ (up_obs i).2) *
                  ((max (cfg.S.DeltaScore X₂) (cfg.S.DeltaScore (up_obs i).1)) ^ (-gamma q) *
                    cfg.H.transP X₂ v₂ * cfg.H.transP v₂ (up_obs i).1 * cfg.L_u i v₂ (up_obs i).2)
                else 0) / upwardCompLaw cfg.H (!cfg.b_X) (cfg.L_u i) (up_obs i)
            else 0 := by
        intro up_obs
        by_cases hall : ∀ i : Fin k_u, 0 < upwardCompLaw cfg.H (!cfg.b_X) (cfg.L_u i) (up_obs i)
        · simp only [hall, implies_true, ↓reduceIte]
          rw [Finset.prod_div_distrib]
          congr 1
          rw [← sum_sum_prod_pi (fun (i : Fin k_u) (v₁ v₂ : Fin n) =>
            if v₂ ≠ v₁ ∧ v₂ ∉ J v₁ (up_obs i).1 ∧
                Good_u i X₁ (up_obs i).1 (up_obs i).2 ∧
                Good_u i X₂ (up_obs i).1 (up_obs i).2 then
              ((max (cfg.S.DeltaScore X₁) (cfg.S.DeltaScore (up_obs i).1)) ^ (-gamma q) *
                cfg.H.transP X₁ v₁ * cfg.H.transP v₁ (up_obs i).1 * cfg.L_u i v₁ (up_obs i).2) *
              ((max (cfg.S.DeltaScore X₂) (cfg.S.DeltaScore (up_obs i).1)) ^ (-gamma q) *
                cfg.H.transP X₂ v₂ * cfg.H.transP v₂ (up_obs i).1 * cfg.L_u i v₂ (up_obs i).2)
            else 0)]
          refine Finset.sum_congr rfl fun v_u₁ _ => Finset.sum_congr rfl fun v_u₂ _ => ?_
          by_cases hgood : ∀ i : Fin k_u, v_u₂ i ≠ v_u₁ i ∧ v_u₂ i ∉ J (v_u₁ i) (up_obs i).1 ∧
              Good_u i X₁ (up_obs i).1 (up_obs i).2 ∧ Good_u i X₂ (up_obs i).1 (up_obs i).2
          · simp only [eq_true hgood, ↓reduceIte]
            refine Finset.prod_congr rfl fun i _ => ?_
            simp only [eq_true (hgood i), ↓reduceIte]
          · simp only [eq_false hgood, ↓reduceIte]
            push Not at hgood
            rcases hgood with ⟨i₀, hi₀⟩
            symm
            refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
            have hneg : ¬(v_u₂ i₀ ≠ v_u₁ i₀ ∧ v_u₂ i₀ ∉ J (v_u₁ i₀) (up_obs i₀).1 ∧
                Good_u i₀ X₁ (up_obs i₀).1 (up_obs i₀).2 ∧
                Good_u i₀ X₂ (up_obs i₀).1 (up_obs i₀).2) := by
              intro ⟨h1, h2, h3, h4⟩; exact hi₀ h1 h2 h3 h4
            simp only [eq_false hneg, ↓reduceIte]
        · simp only [eq_false hall, ↓reduceIte]
          push Not at hall
          rcases hall with ⟨i₀, hi₀⟩
          symm
          refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
          have hnot : ¬(0 < upwardCompLaw cfg.H (!cfg.b_X) (cfg.L_u i₀) (up_obs i₀)) :=
            not_lt.mpr hi₀
          simp only [eq_false hnot, ↓reduceIte]
      trans ((∑ down_obs : ∀ i : Fin k_d, Fin n × cfg.β_d i,
            ∏ i : Fin k_d,
              if 0 < downwardCompLaw cfg.H (!cfg.b_X) (cfg.L_d i) (down_obs i) then
                (∑ v₁ : Fin n, ∑ v₂ : Fin n,
                  if v₂ ≠ v₁ ∧ v₂ ∉ J v₁ (down_obs i).1 ∧
                      Good_d i X₁ (down_obs i).1 (down_obs i).2 ∧
                      Good_d i X₂ (down_obs i).1 (down_obs i).2 then
                    ((cfg.S.TScore X₁) ^ (-(α / 2)) * cfg.H.transP X₁ v₁ *
                      cfg.H.transP v₁ (down_obs i).1 * cfg.L_d i v₁ (down_obs i).2) *
                    ((cfg.S.TScore X₂) ^ (-(α / 2)) * cfg.H.transP X₂ v₂ *
                      cfg.H.transP v₂ (down_obs i).1 * cfg.L_d i v₂ (down_obs i).2)
                  else 0) / downwardCompLaw cfg.H (!cfg.b_X) (cfg.L_d i) (down_obs i)
              else 0) *
          (∑ up_obs : ∀ i : Fin k_u, Fin n × cfg.β_u i,
            ∏ i : Fin k_u,
              if 0 < upwardCompLaw cfg.H (!cfg.b_X) (cfg.L_u i) (up_obs i) then
                (∑ v₁ : Fin n, ∑ v₂ : Fin n,
                  if v₂ ≠ v₁ ∧ v₂ ∉ J v₁ (up_obs i).1 ∧
                      Good_u i X₁ (up_obs i).1 (up_obs i).2 ∧
                      Good_u i X₂ (up_obs i).1 (up_obs i).2 then
                    ((max (cfg.S.DeltaScore X₁) (cfg.S.DeltaScore (up_obs i).1)) ^ (-gamma q) *
                      cfg.H.transP X₁ v₁ * cfg.H.transP v₁ (up_obs i).1 *
                      cfg.L_u i v₁ (up_obs i).2) *
                    ((max (cfg.S.DeltaScore X₂) (cfg.S.DeltaScore (up_obs i).1)) ^ (-gamma q) *
                      cfg.H.transP X₂ v₂ * cfg.H.transP v₂ (up_obs i).1 *
                      cfg.L_u i v₂ (up_obs i).2)
                  else 0) / upwardCompLaw cfg.H (!cfg.b_X) (cfg.L_u i) (up_obs i)
              else 0))
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun down_obs _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun up_obs _ => ?_
        rw [← hinner_d down_obs, ← hinner_u up_obs]
        by_cases hd : ∀ i : Fin k_d, 0 < downwardCompLaw cfg.H (!cfg.b_X) (cfg.L_d i) (down_obs i)
        · by_cases hu : ∀ i : Fin k_u, 0 < upwardCompLaw cfg.H (!cfg.b_X) (cfg.L_u i) (up_obs i)
          · simp only [eq_true (And.intro hd hu), ↓reduceIte]
            simp only [eq_true hd, eq_true hu, ↓reduceIte]
            rw [div_mul_div_comm]
            congr 1
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun v_d₁ _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun v_d₂ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v_u₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v_u₂ _ => ?_
            by_cases hgd : ∀ i : Fin k_d, v_d₂ i ≠ v_d₁ i ∧ v_d₂ i ∉ J (v_d₁ i) (down_obs i).1 ∧
                Good_d i X₁ (down_obs i).1 (down_obs i).2 ∧
                Good_d i X₂ (down_obs i).1 (down_obs i).2
            · by_cases hgu : ∀ i : Fin k_u, v_u₂ i ≠ v_u₁ i ∧ v_u₂ i ∉ J (v_u₁ i) (up_obs i).1 ∧
                  Good_u i X₁ (up_obs i).1 (up_obs i).2 ∧
                  Good_u i X₂ (up_obs i).1 (up_obs i).2
              · simp only [eq_true (And.intro hgd hgu), ↓reduceIte]
                simp only [eq_true hgd, eq_true hgu, ↓reduceIte]
              · have hnot : ¬((∀ i : Fin k_d, v_d₂ i ≠ v_d₁ i ∧ v_d₂ i ∉ J (v_d₁ i) (down_obs i).1 ∧
                    Good_d i X₁ (down_obs i).1 (down_obs i).2 ∧
                    Good_d i X₂ (down_obs i).1 (down_obs i).2) ∧
                  ∀ i : Fin k_u, v_u₂ i ≠ v_u₁ i ∧ v_u₂ i ∉ J (v_u₁ i) (up_obs i).1 ∧
                    Good_u i X₁ (up_obs i).1 (up_obs i).2 ∧
                    Good_u i X₂ (up_obs i).1 (up_obs i).2) := fun h => hgu h.2
                simp only [eq_false hnot, ↓reduceIte]
                simp only [eq_false hgu, ↓reduceIte, mul_zero]
            · have hnot : ¬((∀ i : Fin k_d, v_d₂ i ≠ v_d₁ i ∧ v_d₂ i ∉ J (v_d₁ i) (down_obs i).1 ∧
                  Good_d i X₁ (down_obs i).1 (down_obs i).2 ∧
                  Good_d i X₂ (down_obs i).1 (down_obs i).2) ∧
                ∀ i : Fin k_u, v_u₂ i ≠ v_u₁ i ∧ v_u₂ i ∉ J (v_u₁ i) (up_obs i).1 ∧
                  Good_u i X₁ (up_obs i).1 (up_obs i).2 ∧
                  Good_u i X₂ (up_obs i).1 (up_obs i).2) := fun h => hgd h.1
              simp only [eq_false hnot, ↓reduceIte]
              simp only [eq_false hgd, ↓reduceIte, zero_mul]
          · have hnot : ¬((∀ i : Fin k_d, 0 < downwardCompLaw cfg.H (!cfg.b_X) (cfg.L_d i) (down_obs i)) ∧
                ∀ i : Fin k_u, 0 < upwardCompLaw cfg.H (!cfg.b_X) (cfg.L_u i) (up_obs i)) :=
              fun h => hu h.2
            simp only [eq_false hnot, ↓reduceIte]
            simp only [eq_false hu, ↓reduceIte, mul_zero]
        · have hnot : ¬((∀ i : Fin k_d, 0 < downwardCompLaw cfg.H (!cfg.b_X) (cfg.L_d i) (down_obs i)) ∧
              ∀ i : Fin k_u, 0 < upwardCompLaw cfg.H (!cfg.b_X) (cfg.L_u i) (up_obs i)) :=
            fun h => hd h.1
          simp only [eq_false hnot, ↓reduceIte]
          simp only [eq_false hd, ↓reduceIte, zero_mul]
      · congr 1
        · rw [← Fintype.prod_sum (fun (i : Fin k_d) (go : Fin n × cfg.β_d i) =>
            if 0 < downwardCompLaw cfg.H (!cfg.b_X) (cfg.L_d i) go then
              (∑ v₁ : Fin n, ∑ v₂ : Fin n,
                if v₂ ≠ v₁ ∧ v₂ ∉ J v₁ go.1 ∧ Good_d i X₁ go.1 go.2 ∧ Good_d i X₂ go.1 go.2 then
                  ((cfg.S.TScore X₁) ^ (-(α / 2)) * cfg.H.transP X₁ v₁ *
                    cfg.H.transP v₁ go.1 * cfg.L_d i v₁ go.2) *
                  ((cfg.S.TScore X₂) ^ (-(α / 2)) * cfg.H.transP X₂ v₂ *
                    cfg.H.transP v₂ go.1 * cfg.L_d i v₂ go.2)
                else 0) / downwardCompLaw cfg.H (!cfg.b_X) (cfg.L_d i) go
            else 0)]
          refine Finset.prod_congr rfl fun i _ => ?_
          unfold downwardPairedSum
          exact Finset.sum_congr rfl fun _ _ => by congr 1
        · rw [← Fintype.prod_sum (fun (i : Fin k_u) (go : Fin n × cfg.β_u i) =>
            if 0 < upwardCompLaw cfg.H (!cfg.b_X) (cfg.L_u i) go then
              (∑ v₁ : Fin n, ∑ v₂ : Fin n,
                if v₂ ≠ v₁ ∧ v₂ ∉ J v₁ go.1 ∧ Good_u i X₁ go.1 go.2 ∧ Good_u i X₂ go.1 go.2 then
                  ((max (cfg.S.DeltaScore X₁) (cfg.S.DeltaScore go.1)) ^ (-gamma q) *
                    cfg.H.transP X₁ v₁ * cfg.H.transP v₁ go.1 * cfg.L_u i v₁ go.2) *
                  ((max (cfg.S.DeltaScore X₂) (cfg.S.DeltaScore go.1)) ^ (-gamma q) *
                    cfg.H.transP X₂ v₂ * cfg.H.transP v₂ go.1 * cfg.L_u i v₂ go.2)
                else 0) / upwardCompLaw cfg.H (!cfg.b_X) (cfg.L_u i) go
            else 0)]
          refine Finset.prod_congr rfl fun i _ => ?_
          unfold upwardPairedSum
          exact Finset.sum_congr rfl fun _ _ => by congr 1
    rw [heq]
    have hd_nn : ∀ i : Fin k_d,
        0 ≤ downwardPairedSum cfg.H cfg.S (!cfg.b_X) (cfg.L_d i) α J (Good_d i) X₁ X₂ := by
      intro i
      unfold downwardPairedSum
      refine Finset.sum_nonneg fun go _ => ?_
      by_cases hpos : 0 < downwardCompLaw cfg.H (!cfg.b_X) (cfg.L_d i) go
      · simp only [hpos, ↓reduceIte]
        refine div_nonneg (Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun z _ => ?_)
          (le_of_lt hpos)
        split_ifs
        · exact mul_nonneg
            (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt (cfg.S.TScore_pos _)) _)
              (cfg.H.transP_nonneg _ _)) (cfg.H.transP_nonneg _ _)) ((cfg.hL_d i _).1 _))
            (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt (cfg.S.TScore_pos _)) _)
              (cfg.H.transP_nonneg _ _)) (cfg.H.transP_nonneg _ _)) ((cfg.hL_d i _).1 _))
        · exact le_rfl
      · simp [hpos]
    have hu_nn : ∀ i : Fin k_u,
        0 ≤ upwardPairedSum cfg.H cfg.S (!cfg.b_X) (cfg.L_u i) J (Good_u i) X₁ X₂ := by
      intro i
      unfold upwardPairedSum
      refine Finset.sum_nonneg fun go _ => ?_
      by_cases hpos : 0 < upwardCompLaw cfg.H (!cfg.b_X) (cfg.L_u i) go
      · simp only [hpos, ↓reduceIte]
        refine div_nonneg (Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun z _ => ?_)
          (le_of_lt hpos)
        split_ifs
        · exact mul_nonneg
            (mul_nonneg (mul_nonneg (mul_nonneg
              (Real.rpow_nonneg (le_trans (le_of_lt (cfg.S.DeltaScore_pos _)) (le_max_left _ _)) _)
              (cfg.H.transP_nonneg _ _)) (cfg.H.transP_nonneg _ _)) ((cfg.hL_u i _).1 _))
            (mul_nonneg (mul_nonneg (mul_nonneg
              (Real.rpow_nonneg (le_trans (le_of_lt (cfg.S.DeltaScore_pos _)) (le_max_left _ _)) _)
              (cfg.H.transP_nonneg _ _)) (cfg.H.transP_nonneg _ _)) ((cfg.hL_u i _).1 _))
        · exact le_rfl
      · simp [hpos]
    have hpd :
        ∏ i : Fin k_d, downwardPairedSum cfg.H cfg.S (!cfg.b_X) (cfg.L_d i) α J (Good_d i) X₁ X₂ ≤
          (2 * C_flow * C_d) ^ k_d := by
      calc ∏ i : Fin k_d, downwardPairedSum cfg.H cfg.S (!cfg.b_X) (cfg.L_d i) α J (Good_d i) X₁ X₂
          ≤ ∏ _i : Fin k_d, (2 * C_flow * C_d) :=
            prod_le_prod_of_nonneg (fun i _ => hd_nn i) (fun i _ =>
              downward_branch_paired_bound cfg.H cfg.S (!cfg.b_X) (cfg.hL_d i) α J
                hCflow hCd hflow (Good_d i) (hdown i) X₁ X₂ hside₁ hside₂)
        _ = (2 * C_flow * C_d) ^ k_d := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hpu :
        ∏ i : Fin k_u, upwardPairedSum cfg.H cfg.S (!cfg.b_X) (cfg.L_u i) J (Good_u i) X₁ X₂ ≤
          (C_flow * C_e) ^ k_u := by
      calc ∏ i : Fin k_u, upwardPairedSum cfg.H cfg.S (!cfg.b_X) (cfg.L_u i) J (Good_u i) X₁ X₂
          ≤ ∏ _i : Fin k_u, (C_flow * C_e) :=
            prod_le_prod_of_nonneg (fun i _ => hu_nn i) (fun i _ =>
              upward_branch_paired_bound cfg.H cfg.S (!cfg.b_X) (cfg.hL_u i) J
                hCflow hCe hflow (Good_u i) (heither i) X₁ X₂ hside₁ hside₂)
        _ = (C_flow * C_e) ^ k_u := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul hpd hpu (Finset.prod_nonneg fun i _ => hu_nn i) (by positivity)
  -- Step 2: swap `(f_dir, Y, X₁, X₂)` outside `(down_obs, up_obs)` and apply `hbranch_factor`.
  let a_f : (Fin q → Fin n) → Fin n → ℝ := fun f X =>
    cfg.H.nuClass cfg.b_X X * ∏ k : Fin q, cfg.H.transP X (f k)
  have hstep2 :
      (∑ ω : OmegaRec cfg,
        if 0 < rho0 cfg ω then
          ∑ Y : Fin t → Fin n,
            if DirectDistinct ω.1 Y ∧ ∀ j : Fin t, 0 < cfg.H.nuClass (!cfg.b_X) (Y j) then
              (∑ X₁ : Fin n, ∑ X₂ : Fin n,
                ∑ v_d₁ : Fin k_d → Fin n, ∑ v_d₂ : Fin k_d → Fin n,
                ∑ v_u₁ : Fin k_u → Fin n, ∑ v_u₂ : Fin k_u → Fin n,
                  if LocalGood cfg Good_d Good_u X₁ ω ∧ LocalGood cfg Good_d Good_u X₂ ω ∧
                      AllowedPairs cfg J v_d₁ v_u₁ v_d₂ v_u₂ ω then
                    (margOmegaWeight cfg X₁ v_d₁ v_u₁ ω *
                      (∏ j : Fin t, cfg.H.transP X₁ (Y j)) * localWeight cfg α X₁ ω.2.2) *
                    (margOmegaWeight cfg X₂ v_d₂ v_u₂ ω *
                      (∏ j : Fin t, cfg.H.transP X₂ (Y j)) * localWeight cfg α X₂ ω.2.2)
                  else 0) /
                (rho0 cfg ω * ∏ j : Fin t, cfg.H.nuClass (!cfg.b_X) (Y j))
            else 0
        else 0) ≤
      ((2 * C_flow * C_d) ^ k_d * (C_flow * C_e) ^ k_u) *
        ∑ f ∈ Finset.univ.filter (fun f : Fin q → Fin n => Function.Injective f),
          if ∀ k : Fin q, 0 < cfg.H.nuClass (!cfg.b_X) (f k) then
            (∑ X : Fin n, a_f f X / Real.sqrt (cfg.S.DeltaScore X)) ^ 2 /
              ∏ k : Fin q, cfg.H.nuClass (!cfg.b_X) (f k)
          else 0 := by
    -- Unpack `ω = (f_dir, down_obs, up_obs)`, pair `(f_dir, Y)` via `appendFinEquiv cfg.hr_t`.
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hreidx :
        ∑ f ∈ Finset.univ.filter (fun f : Fin q → Fin n => Function.Injective f),
          (if ∀ k : Fin q, 0 < cfg.H.nuClass (!cfg.b_X) (f k) then
            (∑ X : Fin n, a_f f X / Real.sqrt (cfg.S.DeltaScore X)) ^ 2 /
              ∏ k : Fin q, cfg.H.nuClass (!cfg.b_X) (f k)
          else 0) =
        ∑ f_dir : Fin r₀ → Fin n, ∑ Y : Fin t → Fin n,
          if DirectDistinct f_dir Y ∧
              (∀ j : Fin r₀, 0 < cfg.H.nuClass (!cfg.b_X) (f_dir j)) ∧
              (∀ j : Fin t, 0 < cfg.H.nuClass (!cfg.b_X) (Y j)) then
            (∑ X₁ : Fin n, ∑ X₂ : Fin n,
              (a_f (appendFin cfg.hr_t f_dir Y) X₁ / Real.sqrt (cfg.S.DeltaScore X₁)) *
              (a_f (appendFin cfg.hr_t f_dir Y) X₂ / Real.sqrt (cfg.S.DeltaScore X₂))) /
              ((∏ j : Fin r₀, cfg.H.nuClass (!cfg.b_X) (f_dir j)) *
                (∏ j : Fin t, cfg.H.nuClass (!cfg.b_X) (Y j)))
          else 0 := by
      rw [Finset.sum_filter, ← Fintype.sum_prod_type' (fun f_dir Y => _)]
      rw [← Fintype.sum_equiv (appendFinEquiv cfg.hr_t)
        (fun p => if DirectDistinct p.1 p.2 ∧
            (∀ j : Fin r₀, 0 < cfg.H.nuClass (!cfg.b_X) (p.1 j)) ∧
            (∀ j : Fin t, 0 < cfg.H.nuClass (!cfg.b_X) (p.2 j)) then
          (∑ X₁ : Fin n, ∑ X₂ : Fin n,
            (a_f (appendFin cfg.hr_t p.1 p.2) X₁ / Real.sqrt (cfg.S.DeltaScore X₁)) *
            (a_f (appendFin cfg.hr_t p.1 p.2) X₂ / Real.sqrt (cfg.S.DeltaScore X₂))) /
            ((∏ j : Fin r₀, cfg.H.nuClass (!cfg.b_X) (p.1 j)) *
              (∏ j : Fin t, cfg.H.nuClass (!cfg.b_X) (p.2 j)))
        else 0)
        (fun f => if Function.Injective f then
          if ∀ k : Fin q, 0 < cfg.H.nuClass (!cfg.b_X) (f k) then
            (∑ X : Fin n, a_f f X / Real.sqrt (cfg.S.DeltaScore X)) ^ 2 /
              ∏ k : Fin q, cfg.H.nuClass (!cfg.b_X) (f k)
          else 0
        else 0)]
      intro ⟨f_dir, Y⟩
      have happ : appendFinEquiv cfg.hr_t (f_dir, Y) = appendFin cfg.hr_t f_dir Y := rfl
      simp only [happ]
      have hinj_iff : Function.Injective (appendFin cfg.hr_t f_dir Y) ↔ DirectDistinct f_dir Y :=
        appendFin_injective_iff cfg.hr_t f_dir Y
      have hpos_iff : (∀ k : Fin q, 0 < cfg.H.nuClass (!cfg.b_X) (appendFin cfg.hr_t f_dir Y k)) ↔
          (∀ j : Fin r₀, 0 < cfg.H.nuClass (!cfg.b_X) (f_dir j)) ∧
          (∀ j : Fin t, 0 < cfg.H.nuClass (!cfg.b_X) (Y j)) := by
        have hrt := cfg.hr_t
        constructor
        · intro h
          refine ⟨fun j => ?_, fun j => ?_⟩
          · simpa [appendFin, j.2] using h ⟨j.1, by omega⟩
          · have hnot : ¬(r₀ + j.1 < r₀) := by omega
            simpa [appendFin, hnot] using h ⟨r₀ + j.1, by omega⟩
        · rintro ⟨h1, h2⟩ k
          dsimp [appendFin]
          split_ifs with hk
          · exact h1 ⟨k.1, hk⟩
          · exact h2 ⟨k.1 - r₀, by omega⟩
      by_cases hdd : DirectDistinct f_dir Y
      · by_cases hp : (∀ j : Fin r₀, 0 < cfg.H.nuClass (!cfg.b_X) (f_dir j)) ∧
            (∀ j : Fin t, 0 < cfg.H.nuClass (!cfg.b_X) (Y j))
        · have hlhs : DirectDistinct f_dir Y ∧
              (∀ j : Fin r₀, 0 < cfg.H.nuClass (!cfg.b_X) (f_dir j)) ∧
              (∀ j : Fin t, 0 < cfg.H.nuClass (!cfg.b_X) (Y j)) := ⟨hdd, hp⟩
          simp only [eq_true hlhs, eq_true (hinj_iff.mpr hdd), eq_true (hpos_iff.mpr hp), ↓reduceIte]
          rw [prod_appendFin cfg.hr_t f_dir Y (fun y => cfg.H.nuClass (!cfg.b_X) y), sq,
            Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun X₁ _ => (Finset.mul_sum _ _ _).symm
        · have hlhs : ¬(DirectDistinct f_dir Y ∧
              (∀ j : Fin r₀, 0 < cfg.H.nuClass (!cfg.b_X) (f_dir j)) ∧
              (∀ j : Fin t, 0 < cfg.H.nuClass (!cfg.b_X) (Y j))) := fun h => hp h.2
          simp only [eq_false hlhs, eq_true (hinj_iff.mpr hdd), eq_false (mt hpos_iff.mp hp), ↓reduceIte]
      · have hlhs : ¬(DirectDistinct f_dir Y ∧
            (∀ j : Fin r₀, 0 < cfg.H.nuClass (!cfg.b_X) (f_dir j)) ∧
            (∀ j : Fin t, 0 < cfg.H.nuClass (!cfg.b_X) (Y j))) := fun h => hdd h.1
        simp only [eq_false hlhs, eq_false (mt hinj_iff.mp hdd), ↓reduceIte]
    rw [hreidx, Finset.mul_sum]
    refine Finset.sum_le_sum fun f_dir _ => ?_
    rw [Finset.mul_sum]
    -- Move `∑ Y` outside `∑ down_obs, ∑ up_obs` on LHS.
    have hswapY :
        (∑ down_obs : ∀ i : Fin k_d, Fin n × cfg.β_d i,
          ∑ up_obs : ∀ i : Fin k_u, Fin n × cfg.β_u i,
            if 0 < rho0 cfg (f_dir, down_obs, up_obs) then
              ∑ Y : Fin t → Fin n,
                if DirectDistinct f_dir Y ∧ ∀ j : Fin t, 0 < cfg.H.nuClass (!cfg.b_X) (Y j) then
                  (∑ X₁ : Fin n, ∑ X₂ : Fin n,
                    ∑ v_d₁ : Fin k_d → Fin n, ∑ v_d₂ : Fin k_d → Fin n,
                    ∑ v_u₁ : Fin k_u → Fin n, ∑ v_u₂ : Fin k_u → Fin n,
                      if LocalGood cfg Good_d Good_u X₁ (f_dir, down_obs, up_obs) ∧
                          LocalGood cfg Good_d Good_u X₂ (f_dir, down_obs, up_obs) ∧
                          AllowedPairs cfg J v_d₁ v_u₁ v_d₂ v_u₂ (f_dir, down_obs, up_obs) then
                        (margOmegaWeight cfg X₁ v_d₁ v_u₁ (f_dir, down_obs, up_obs) *
                          (∏ j : Fin t, cfg.H.transP X₁ (Y j)) * localWeight cfg α X₁ up_obs) *
                        (margOmegaWeight cfg X₂ v_d₂ v_u₂ (f_dir, down_obs, up_obs) *
                          (∏ j : Fin t, cfg.H.transP X₂ (Y j)) * localWeight cfg α X₂ up_obs)
                      else 0) /
                    (rho0 cfg (f_dir, down_obs, up_obs) *
                      ∏ j : Fin t, cfg.H.nuClass (!cfg.b_X) (Y j))
                else 0
            else 0) =
        ∑ Y : Fin t → Fin n,
          ∑ down_obs : ∀ i : Fin k_d, Fin n × cfg.β_d i,
            ∑ up_obs : ∀ i : Fin k_u, Fin n × cfg.β_u i,
              if 0 < rho0 cfg (f_dir, down_obs, up_obs) ∧
                  DirectDistinct f_dir Y ∧ ∀ j : Fin t, 0 < cfg.H.nuClass (!cfg.b_X) (Y j) then
                (∑ X₁ : Fin n, ∑ X₂ : Fin n,
                  ∑ v_d₁ : Fin k_d → Fin n, ∑ v_d₂ : Fin k_d → Fin n,
                  ∑ v_u₁ : Fin k_u → Fin n, ∑ v_u₂ : Fin k_u → Fin n,
                    if LocalGood cfg Good_d Good_u X₁ (f_dir, down_obs, up_obs) ∧
                        LocalGood cfg Good_d Good_u X₂ (f_dir, down_obs, up_obs) ∧
                        AllowedPairs cfg J v_d₁ v_u₁ v_d₂ v_u₂ (f_dir, down_obs, up_obs) then
                      (margOmegaWeight cfg X₁ v_d₁ v_u₁ (f_dir, down_obs, up_obs) *
                        (∏ j : Fin t, cfg.H.transP X₁ (Y j)) * localWeight cfg α X₁ up_obs) *
                      (margOmegaWeight cfg X₂ v_d₂ v_u₂ (f_dir, down_obs, up_obs) *
                        (∏ j : Fin t, cfg.H.transP X₂ (Y j)) * localWeight cfg α X₂ up_obs)
                    else 0) /
                  (rho0 cfg (f_dir, down_obs, up_obs) *
                    ∏ j : Fin t, cfg.H.nuClass (!cfg.b_X) (Y j))
              else 0 := by
      have hite : ∀ (down_obs : ∀ i : Fin k_d, Fin n × cfg.β_d i)
          (up_obs : ∀ i : Fin k_u, Fin n × cfg.β_u i),
          (if 0 < rho0 cfg (f_dir, down_obs, up_obs) then
            ∑ Y : Fin t → Fin n,
              if DirectDistinct f_dir Y ∧ ∀ j : Fin t, 0 < cfg.H.nuClass (!cfg.b_X) (Y j) then
                (∑ X₁ : Fin n, ∑ X₂ : Fin n,
                  ∑ v_d₁ : Fin k_d → Fin n, ∑ v_d₂ : Fin k_d → Fin n,
                  ∑ v_u₁ : Fin k_u → Fin n, ∑ v_u₂ : Fin k_u → Fin n,
                    if LocalGood cfg Good_d Good_u X₁ (f_dir, down_obs, up_obs) ∧
                        LocalGood cfg Good_d Good_u X₂ (f_dir, down_obs, up_obs) ∧
                        AllowedPairs cfg J v_d₁ v_u₁ v_d₂ v_u₂ (f_dir, down_obs, up_obs) then
                      (margOmegaWeight cfg X₁ v_d₁ v_u₁ (f_dir, down_obs, up_obs) *
                        (∏ j : Fin t, cfg.H.transP X₁ (Y j)) * localWeight cfg α X₁ up_obs) *
                      (margOmegaWeight cfg X₂ v_d₂ v_u₂ (f_dir, down_obs, up_obs) *
                        (∏ j : Fin t, cfg.H.transP X₂ (Y j)) * localWeight cfg α X₂ up_obs)
                    else 0) /
                  (rho0 cfg (f_dir, down_obs, up_obs) *
                    ∏ j : Fin t, cfg.H.nuClass (!cfg.b_X) (Y j))
              else 0
          else 0) =
          ∑ Y : Fin t → Fin n,
            if 0 < rho0 cfg (f_dir, down_obs, up_obs) ∧
                DirectDistinct f_dir Y ∧ ∀ j : Fin t, 0 < cfg.H.nuClass (!cfg.b_X) (Y j) then
              (∑ X₁ : Fin n, ∑ X₂ : Fin n,
                ∑ v_d₁ : Fin k_d → Fin n, ∑ v_d₂ : Fin k_d → Fin n,
                ∑ v_u₁ : Fin k_u → Fin n, ∑ v_u₂ : Fin k_u → Fin n,
                  if LocalGood cfg Good_d Good_u X₁ (f_dir, down_obs, up_obs) ∧
                      LocalGood cfg Good_d Good_u X₂ (f_dir, down_obs, up_obs) ∧
                      AllowedPairs cfg J v_d₁ v_u₁ v_d₂ v_u₂ (f_dir, down_obs, up_obs) then
                    (margOmegaWeight cfg X₁ v_d₁ v_u₁ (f_dir, down_obs, up_obs) *
                      (∏ j : Fin t, cfg.H.transP X₁ (Y j)) * localWeight cfg α X₁ up_obs) *
                    (margOmegaWeight cfg X₂ v_d₂ v_u₂ (f_dir, down_obs, up_obs) *
                      (∏ j : Fin t, cfg.H.transP X₂ (Y j)) * localWeight cfg α X₂ up_obs)
                  else 0) /
                (rho0 cfg (f_dir, down_obs, up_obs) *
                  ∏ j : Fin t, cfg.H.nuClass (!cfg.b_X) (Y j))
            else 0 := by
        intro down_obs up_obs
        by_cases hr : 0 < rho0 cfg (f_dir, down_obs, up_obs)
        · simp only [hr, true_and, ↓reduceIte]
        · simp only [hr, false_and, ↓reduceIte, Finset.sum_const_zero]
      simp_rw [hite]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (∀ i : Fin k_u, Fin n × cfg.β_u i)))]
      exact Finset.sum_comm
    rw [hswapY]
    refine Finset.sum_le_sum fun Y _ => ?_
    by_cases hcond : DirectDistinct f_dir Y ∧
        (∀ j : Fin r₀, 0 < cfg.H.nuClass (!cfg.b_X) (f_dir j)) ∧
        (∀ j : Fin t, 0 < cfg.H.nuClass (!cfg.b_X) (Y j))
    · simp only [eq_true hcond, ↓reduceIte]
      rcases hcond with ⟨hdd, hf_pos, hY_pos⟩
      have hrho_iff : ∀ (down_obs : ∀ i : Fin k_d, Fin n × cfg.β_d i)
          (up_obs : ∀ i : Fin k_u, Fin n × cfg.β_u i),
          0 < rho0 cfg (f_dir, down_obs, up_obs) ↔
            (∀ i : Fin k_d, 0 < downwardCompLaw cfg.H (!cfg.b_X) (cfg.L_d i) (down_obs i)) ∧
            (∀ i : Fin k_u, 0 < upwardCompLaw cfg.H (!cfg.b_X) (cfg.L_u i) (up_obs i)) := by
        intro down_obs up_obs
        unfold rho0
        have hfp : 0 < ∏ j : Fin r₀, cfg.H.nuClass (!cfg.b_X) (f_dir j) :=
          Finset.prod_pos fun j _ => hf_pos j
        constructor
        · intro h
          refine ⟨fun i => ?_, fun i => ?_⟩
          · by_contra h0
            have heq : downwardCompLaw cfg.H (!cfg.b_X) (cfg.L_d i) (down_obs i) = 0 :=
              le_antisymm (not_lt.mp h0)
                (downwardCompLaw_nonneg cfg.H (!cfg.b_X) (fun v o => (cfg.hL_d i v).1 o) _)
            have hp0 := Finset.prod_eq_zero
              (f := fun i' : Fin k_d => downwardCompLaw cfg.H (!cfg.b_X) (cfg.L_d i') (down_obs i'))
              (Finset.mem_univ i) heq
            rw [hp0, mul_zero, zero_mul] at h
            exact lt_irrefl 0 h
          · by_contra h0
            have heq : upwardCompLaw cfg.H (!cfg.b_X) (cfg.L_u i) (up_obs i) = 0 :=
              le_antisymm (not_lt.mp h0)
                (upwardCompLaw_nonneg cfg.H (!cfg.b_X) (fun v o => (cfg.hL_u i v).1 o) _)
            have hp0 := Finset.prod_eq_zero
              (f := fun i' : Fin k_u => upwardCompLaw cfg.H (!cfg.b_X) (cfg.L_u i') (up_obs i'))
              (Finset.mem_univ i) heq
            rw [hp0, mul_zero] at h
            exact lt_irrefl 0 h
        · rintro ⟨hd, hu⟩
          exact mul_pos (mul_pos hfp (Finset.prod_pos fun i _ => hd i))
            (Finset.prod_pos fun i _ => hu i)
      -- Pull `∑ X₁, ∑ X₂` to the outside using compact `let` abbreviations (fast elaboration).
      let D_dir : ℝ := (∏ j : Fin r₀, cfg.H.nuClass (!cfg.b_X) (f_dir j)) *
        (∏ j : Fin t, cfg.H.nuClass (!cfg.b_X) (Y j))
      let A_coef : Fin n → Fin n → ℝ := fun X₁ X₂ =>
        (a_f (appendFin cfg.hr_t f_dir Y) X₁ / Real.sqrt (cfg.S.DeltaScore X₁)) *
        (a_f (appendFin cfg.hr_t f_dir Y) X₂ / Real.sqrt (cfg.S.DeltaScore X₂))
      let P_du : (∀ i : Fin k_d, Fin n × cfg.β_d i) → (∀ i : Fin k_u, Fin n × cfg.β_u i) → Prop :=
        fun down_obs up_obs =>
          (∀ i : Fin k_d, 0 < downwardCompLaw cfg.H (!cfg.b_X) (cfg.L_d i) (down_obs i)) ∧
          (∀ i : Fin k_u, 0 < upwardCompLaw cfg.H (!cfg.b_X) (cfg.L_u i) (up_obs i))
      let D_du : (∀ i : Fin k_d, Fin n × cfg.β_d i) → (∀ i : Fin k_u, Fin n × cfg.β_u i) → ℝ :=
        fun down_obs up_obs =>
          (∏ i : Fin k_d, downwardCompLaw cfg.H (!cfg.b_X) (cfg.L_d i) (down_obs i)) *
          (∏ i : Fin k_u, upwardCompLaw cfg.H (!cfg.b_X) (cfg.L_u i) (up_obs i))
      let B_du : Fin n → Fin n → (∀ i : Fin k_d, Fin n × cfg.β_d i) →
          (∀ i : Fin k_u, Fin n × cfg.β_u i) → ℝ :=
        fun X₁ X₂ down_obs up_obs =>
          ∑ v_d₁ : Fin k_d → Fin n, ∑ v_d₂ : Fin k_d → Fin n,
          ∑ v_u₁ : Fin k_u → Fin n, ∑ v_u₂ : Fin k_u → Fin n,
            if (∀ i : Fin k_d, v_d₂ i ≠ v_d₁ i ∧ v_d₂ i ∉ J (v_d₁ i) (down_obs i).1 ∧
                  Good_d i X₁ (down_obs i).1 (down_obs i).2 ∧
                  Good_d i X₂ (down_obs i).1 (down_obs i).2) ∧
                (∀ i : Fin k_u, v_u₂ i ≠ v_u₁ i ∧ v_u₂ i ∉ J (v_u₁ i) (up_obs i).1 ∧
                  Good_u i X₁ (up_obs i).1 (up_obs i).2 ∧
                  Good_u i X₂ (up_obs i).1 (up_obs i).2) then
              (∏ i : Fin k_d,
                ((cfg.S.TScore X₁) ^ (-(α / 2)) * cfg.H.transP X₁ (v_d₁ i) *
                  cfg.H.transP (v_d₁ i) (down_obs i).1 *
                  cfg.L_d i (v_d₁ i) (down_obs i).2) *
                ((cfg.S.TScore X₂) ^ (-(α / 2)) * cfg.H.transP X₂ (v_d₂ i) *
                  cfg.H.transP (v_d₂ i) (down_obs i).1 *
                  cfg.L_d i (v_d₂ i) (down_obs i).2)) *
              (∏ i : Fin k_u,
                ((max (cfg.S.DeltaScore X₁) (cfg.S.DeltaScore (up_obs i).1)) ^ (-gamma q) *
                  cfg.H.transP X₁ (v_u₁ i) * cfg.H.transP (v_u₁ i) (up_obs i).1 *
                  cfg.L_u i (v_u₁ i) (up_obs i).2) *
                ((max (cfg.S.DeltaScore X₂) (cfg.S.DeltaScore (up_obs i).1)) ^ (-gamma q) *
                  cfg.H.transP X₂ (v_u₂ i) * cfg.H.transP (v_u₂ i) (up_obs i).1 *
                  cfg.L_u i (v_u₂ i) (up_obs i).2))
            else 0
      have hinv_sqrt : ∀ u : Fin n,
          (cfg.S.DeltaScore u) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (cfg.S.DeltaScore u))⁻¹ := by
        intro u
        rw [Real.rpow_neg (le_of_lt (cfg.S.DeltaScore_pos u)), Real.sqrt_eq_rpow]
      have hmul_num : ∀ (X₁ X₂ : Fin n) (down_obs : ∀ i : Fin k_d, Fin n × cfg.β_d i)
          (up_obs : ∀ i : Fin k_u, Fin n × cfg.β_u i),
          (∑ v_d₁ : Fin k_d → Fin n, ∑ v_d₂ : Fin k_d → Fin n,
            ∑ v_u₁ : Fin k_u → Fin n, ∑ v_u₂ : Fin k_u → Fin n,
              if LocalGood cfg Good_d Good_u X₁ (f_dir, down_obs, up_obs) ∧
                  LocalGood cfg Good_d Good_u X₂ (f_dir, down_obs, up_obs) ∧
                  AllowedPairs cfg J v_d₁ v_u₁ v_d₂ v_u₂ (f_dir, down_obs, up_obs) then
                (margOmegaWeight cfg X₁ v_d₁ v_u₁ (f_dir, down_obs, up_obs) *
                  (∏ j : Fin t, cfg.H.transP X₁ (Y j)) * localWeight cfg α X₁ up_obs) *
                (margOmegaWeight cfg X₂ v_d₂ v_u₂ (f_dir, down_obs, up_obs) *
                  (∏ j : Fin t, cfg.H.transP X₂ (Y j)) * localWeight cfg α X₂ up_obs)
              else 0) =
          A_coef X₁ X₂ * B_du X₁ X₂ down_obs up_obs := by
        intro X₁ X₂ down_obs up_obs
        dsimp only [B_du]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v_d₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v_d₂ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v_u₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v_u₂ _ => ?_
        have hcond_iff :
            (LocalGood cfg Good_d Good_u X₁ (f_dir, down_obs, up_obs) ∧
              LocalGood cfg Good_d Good_u X₂ (f_dir, down_obs, up_obs) ∧
              AllowedPairs cfg J v_d₁ v_u₁ v_d₂ v_u₂ (f_dir, down_obs, up_obs)) ↔
            ((∀ i : Fin k_d, v_d₂ i ≠ v_d₁ i ∧ v_d₂ i ∉ J (v_d₁ i) (down_obs i).1 ∧
                Good_d i X₁ (down_obs i).1 (down_obs i).2 ∧
                Good_d i X₂ (down_obs i).1 (down_obs i).2) ∧
              (∀ i : Fin k_u, v_u₂ i ≠ v_u₁ i ∧ v_u₂ i ∉ J (v_u₁ i) (up_obs i).1 ∧
                Good_u i X₁ (up_obs i).1 (up_obs i).2 ∧
                Good_u i X₂ (up_obs i).1 (up_obs i).2)) := by
          unfold LocalGood AllowedPairs
          simp only [forall_and]
          tauto
        by_cases hc :
            (∀ i : Fin k_d, v_d₂ i ≠ v_d₁ i ∧ v_d₂ i ∉ J (v_d₁ i) (down_obs i).1 ∧
                Good_d i X₁ (down_obs i).1 (down_obs i).2 ∧
                Good_d i X₂ (down_obs i).1 (down_obs i).2) ∧
            (∀ i : Fin k_u, v_u₂ i ≠ v_u₁ i ∧ v_u₂ i ∉ J (v_u₁ i) (up_obs i).1 ∧
                Good_u i X₁ (up_obs i).1 (up_obs i).2 ∧
                Good_u i X₂ (up_obs i).1 (up_obs i).2)
        · simp only [eq_true hc, eq_true (hcond_iff.mpr hc), ↓reduceIte]
          unfold margOmegaWeight localWeight
          dsimp only [A_coef, a_f]
          rw [prod_appendFin cfg.hr_t f_dir Y (fun y => cfg.H.transP X₁ y),
            prod_appendFin cfg.hr_t f_dir Y (fun y => cfg.H.transP X₂ y),
            hinv_sqrt X₁, hinv_sqrt X₂, hT_pow_eq X₁, hT_pow_eq X₂]
          simp_rw [Finset.prod_mul_distrib, div_eq_mul_inv]
          ring
        · simp only [eq_false hc, eq_false (mt hcond_iff.mp hc), ↓reduceIte, mul_zero]
      have hfactor_X :
          (∑ down_obs : ∀ i : Fin k_d, Fin n × cfg.β_d i,
            ∑ up_obs : ∀ i : Fin k_u, Fin n × cfg.β_u i,
              if 0 < rho0 cfg (f_dir, down_obs, up_obs) ∧
                  DirectDistinct f_dir Y ∧ ∀ j : Fin t, 0 < cfg.H.nuClass (!cfg.b_X) (Y j) then
                (∑ X₁ : Fin n, ∑ X₂ : Fin n,
                  ∑ v_d₁ : Fin k_d → Fin n, ∑ v_d₂ : Fin k_d → Fin n,
                  ∑ v_u₁ : Fin k_u → Fin n, ∑ v_u₂ : Fin k_u → Fin n,
                    if LocalGood cfg Good_d Good_u X₁ (f_dir, down_obs, up_obs) ∧
                        LocalGood cfg Good_d Good_u X₂ (f_dir, down_obs, up_obs) ∧
                        AllowedPairs cfg J v_d₁ v_u₁ v_d₂ v_u₂ (f_dir, down_obs, up_obs) then
                      (margOmegaWeight cfg X₁ v_d₁ v_u₁ (f_dir, down_obs, up_obs) *
                        (∏ j : Fin t, cfg.H.transP X₁ (Y j)) * localWeight cfg α X₁ up_obs) *
                      (margOmegaWeight cfg X₂ v_d₂ v_u₂ (f_dir, down_obs, up_obs) *
                        (∏ j : Fin t, cfg.H.transP X₂ (Y j)) * localWeight cfg α X₂ up_obs)
                    else 0) /
                  (rho0 cfg (f_dir, down_obs, up_obs) *
                    ∏ j : Fin t, cfg.H.nuClass (!cfg.b_X) (Y j))
              else 0) =
          (∑ X₁ : Fin n, ∑ X₂ : Fin n,
            A_coef X₁ X₂ *
            (∑ down_obs : ∀ i : Fin k_d, Fin n × cfg.β_d i,
              ∑ up_obs : ∀ i : Fin k_u, Fin n × cfg.β_u i,
                if P_du down_obs up_obs then
                  B_du X₁ X₂ down_obs up_obs / D_du down_obs up_obs
                else 0)) / D_dir := by
        have hlhs_eq :
            (∑ down_obs : ∀ i : Fin k_d, Fin n × cfg.β_d i,
              ∑ up_obs : ∀ i : Fin k_u, Fin n × cfg.β_u i,
                if 0 < rho0 cfg (f_dir, down_obs, up_obs) ∧
                    DirectDistinct f_dir Y ∧ ∀ j : Fin t, 0 < cfg.H.nuClass (!cfg.b_X) (Y j) then
                  (∑ X₁ : Fin n, ∑ X₂ : Fin n,
                    ∑ v_d₁ : Fin k_d → Fin n, ∑ v_d₂ : Fin k_d → Fin n,
                    ∑ v_u₁ : Fin k_u → Fin n, ∑ v_u₂ : Fin k_u → Fin n,
                      if LocalGood cfg Good_d Good_u X₁ (f_dir, down_obs, up_obs) ∧
                          LocalGood cfg Good_d Good_u X₂ (f_dir, down_obs, up_obs) ∧
                          AllowedPairs cfg J v_d₁ v_u₁ v_d₂ v_u₂ (f_dir, down_obs, up_obs) then
                        (margOmegaWeight cfg X₁ v_d₁ v_u₁ (f_dir, down_obs, up_obs) *
                          (∏ j : Fin t, cfg.H.transP X₁ (Y j)) * localWeight cfg α X₁ up_obs) *
                        (margOmegaWeight cfg X₂ v_d₂ v_u₂ (f_dir, down_obs, up_obs) *
                          (∏ j : Fin t, cfg.H.transP X₂ (Y j)) * localWeight cfg α X₂ up_obs)
                      else 0) /
                    (rho0 cfg (f_dir, down_obs, up_obs) *
                      ∏ j : Fin t, cfg.H.nuClass (!cfg.b_X) (Y j))
                else 0) =
            ∑ down_obs : ∀ i : Fin k_d, Fin n × cfg.β_d i,
              ∑ up_obs : ∀ i : Fin k_u, Fin n × cfg.β_u i,
                ∑ X₁ : Fin n, ∑ X₂ : Fin n,
                  (A_coef X₁ X₂ *
                    if P_du down_obs up_obs then
                      B_du X₁ X₂ down_obs up_obs / D_du down_obs up_obs
                    else 0) / D_dir := by
          refine Finset.sum_congr rfl fun down_obs _ => Finset.sum_congr rfl fun up_obs _ => ?_
          have hiff : (0 < rho0 cfg (f_dir, down_obs, up_obs) ∧
              DirectDistinct f_dir Y ∧ ∀ j : Fin t, 0 < cfg.H.nuClass (!cfg.b_X) (Y j)) ↔
              P_du down_obs up_obs := by
            dsimp only [P_du]
            exact ⟨fun h => (hrho_iff down_obs up_obs).mp h.1,
              fun h => ⟨(hrho_iff down_obs up_obs).mpr h, hdd, hY_pos⟩⟩
          by_cases hdu : P_du down_obs up_obs
          · simp only [eq_true hdu, eq_true (hiff.mpr hdu), ↓reduceIte]
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun X₁ _ => ?_
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun X₂ _ => ?_
            rw [hmul_num X₁ X₂ down_obs up_obs]
            dsimp only [D_dir, D_du]
            unfold rho0
            dsimp only
            ring
          · simp only [eq_false hdu, eq_false (mt hiff.mp hdu), ↓reduceIte, mul_zero, zero_div,
              Finset.sum_const_zero]
        rw [hlhs_eq]
        -- Swap `(down_obs, up_obs)` with `(X₁, X₂)` cleanly via `Fintype.sum_prod_type`.
        let DU := (∀ i : Fin k_d, Fin n × cfg.β_d i) × (∀ i : Fin k_u, Fin n × cfg.β_u i)
        let XX := Fin n × Fin n
        have hswap :
            (∑ p : DU, ∑ q : XX,
              (A_coef q.1 q.2 *
                if P_du p.1 p.2 then B_du q.1 q.2 p.1 p.2 / D_du p.1 p.2 else 0) / D_dir) =
            ∑ q : XX, ∑ p : DU,
              (A_coef q.1 q.2 *
                if P_du p.1 p.2 then B_du q.1 q.2 p.1 p.2 / D_du p.1 p.2 else 0) / D_dir :=
          Finset.sum_comm
        dsimp only [DU, XX] at hswap
        simp_rw [Fintype.sum_prod_type] at hswap
        rw [hswap]
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun X₁ _ => ?_
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun X₂ _ => ?_
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun down_obs _ => ?_
        rw [Finset.mul_sum, Finset.sum_div]
      rw [hfactor_X, ← mul_div_assoc, Finset.mul_sum]
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun X₁ _ => ?_)
        (mul_nonneg (Finset.prod_nonneg fun _ _ => cfg.H.nuClass_nonneg _ _)
          (Finset.prod_nonneg fun _ _ => cfg.H.nuClass_nonneg _ _))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun X₂ _ => ?_
      by_cases hX₁ : cfg.H.hostG.side X₁ = cfg.b_X
      · by_cases hX₂ : cfg.H.hostG.side X₂ = cfg.b_X
        · rw [mul_comm]
          have hcoef_nn : 0 ≤ A_coef X₁ X₂ :=
            mul_nonneg
              (div_nonneg (mul_nonneg (cfg.H.nuClass_nonneg _ _)
                (Finset.prod_nonneg fun _ _ => cfg.H.transP_nonneg _ _)) (Real.sqrt_nonneg _))
              (div_nonneg (mul_nonneg (cfg.H.nuClass_nonneg _ _)
                (Finset.prod_nonneg fun _ _ => cfg.H.transP_nonneg _ _)) (Real.sqrt_nonneg _))
          exact mul_le_mul_of_nonneg_right (hbranch_factor X₁ X₂ hX₁ hX₂) hcoef_nn
        · have h0 : a_f (appendFin cfg.hr_t f_dir Y) X₂ = 0 := by
            dsimp only [a_f]; unfold PrunedHost.nuClass; simp [hX₂]
          have hA0 : A_coef X₁ X₂ = 0 := by dsimp only [A_coef]; rw [h0]; ring
          rw [hA0, zero_mul, h0, zero_div, mul_zero, mul_zero]
      · have h0 : a_f (appendFin cfg.hr_t f_dir Y) X₁ = 0 := by
          dsimp only [a_f]; unfold PrunedHost.nuClass; simp [hX₁]
        have hA0 : A_coef X₁ X₂ = 0 := by dsimp only [A_coef]; rw [h0]; ring
        rw [hA0, zero_mul, h0, zero_div, zero_mul, mul_zero]
    · simp only [eq_false hcond, ↓reduceIte, mul_zero]
      refine le_of_eq (Finset.sum_eq_zero fun down_obs _ => Finset.sum_eq_zero fun up_obs _ => ?_)
      have hneg : ¬(0 < rho0 cfg (f_dir, down_obs, up_obs) ∧
          DirectDistinct f_dir Y ∧ ∀ j : Fin t, 0 < cfg.H.nuClass (!cfg.b_X) (Y j)) := by
        intro ⟨hrho, hdd, hY_pos⟩
        apply hcond
        refine ⟨hdd, fun j => ?_, hY_pos⟩
        unfold rho0 at hrho
        by_contra h0
        have heq : cfg.H.nuClass (!cfg.b_X) (f_dir j) = 0 :=
          le_antisymm (not_lt.mp h0) (cfg.H.nuClass_nonneg _ _)
        have hp0 := Finset.prod_eq_zero (f := fun j' : Fin r₀ => cfg.H.nuClass (!cfg.b_X) (f_dir j'))
          (Finset.mem_univ j) heq
        rw [hp0, zero_mul, zero_mul] at hrho
        exact lt_irrefl 0 hrho
      simp only [eq_false hneg, ↓reduceIte]
  -- Step 3: apply standalone `q`-step Cauchy–Schwarz + `eq:delta` bound.
  have hstep3 := fullStepEnergy_core_sum_le cfg.H cfg.S cfg.b_X
  refine le_trans hstep2 ?_
  unfold fullStepEnergyConst
  exact mul_le_mul_of_nonneg_left hstep3 (by positivity)

/-- Marginal paired weighted mass `A_marg(obs)` at observation `obs = (ω, Y)` with weights
`Z^{m/t} (Z')^{m/t}`, local branch tests, and allowed pairs (`powers.tex`, §5.5). -/
noncomputable def margPairedMass (cfg : ComparisonCfg n q r₀ m t k_d k_u) (α : ℝ)
    (J : Fin n → Fin n → Finset (Fin n))
    (Good_d : ∀ i : Fin k_d, Fin n → Fin n → cfg.β_d i → Prop)
    (Good_u : ∀ i : Fin k_u, Fin n → Fin n → cfg.β_u i → Prop)
    (obs : ObsRec cfg) : ℝ := by
  classical
  exact ∑ X₁ : Fin n, ∑ X₂ : Fin n,
    ∑ v_d₁ : Fin k_d → Fin n, ∑ v_d₂ : Fin k_d → Fin n,
    ∑ v_u₁ : Fin k_u → Fin n, ∑ v_u₂ : Fin k_u → Fin n,
      if LocalGood cfg Good_d Good_u X₁ obs.1 ∧ LocalGood cfg Good_d Good_u X₂ obs.1 ∧
          AllowedPairs cfg J v_d₁ v_u₁ v_d₂ v_u₂ obs.1 then
        (margJointLaw cfg (X₁, v_d₁, v_u₁, obs) *
          (localWeight cfg α X₁ obs.1.2.2) ^ ((m : ℝ) / (t : ℝ))) *
        (margJointLaw cfg (X₂, v_d₂, v_u₂, obs) *
          (localWeight cfg α X₂ obs.1.2.2) ^ ((m : ℝ) / (t : ℝ)))
      else 0

/-- **§5.5 Energy bound for `m = t` (`energy_bound_eq_t`, `powers.tex`, lines 980–994).** -/
theorem energy_bound_eq_t (cfg : ComparisonCfg n q r₀ m t k_d k_u) (hmt : m = t) (α : ℝ)
    (J : Fin n → Fin n → Finset (Fin n))
    {C_flow C_d C_e : ℝ} (hCflow : 0 ≤ C_flow) (hCd : 0 ≤ C_d) (hCe : 0 ≤ C_e)
    (hflow : ∀ v z : Fin n, z ≠ v →
      ∑ g : Fin n,
        (if z ∉ J v g then
          cfg.H.transP v g * cfg.H.transP z g / (cfg.H.nu g * (cfg.S.DeltaScore g) ^ (gamma q))
        else 0) ≤ C_flow)
    (Good_d : ∀ i : Fin k_d, Fin n → Fin n → cfg.β_d i → Prop)
    (hdown : ∀ i u g o, Good_d i u g o →
      (cfg.S.DeltaScore g) ^ (gamma q) / branchSmoothRatio cfg.H (!cfg.b_X) (cfg.L_d i) o g ≤
        C_d * ((cfg.S.TScore u) ^ α / branchSmoothRatio cfg.H (!cfg.b_X) (cfg.L_d i) o u))
    (Good_u : ∀ i : Fin k_u, Fin n → Fin n → cfg.β_u i → Prop)
    (heither : ∀ i u g o, Good_u i u g o →
      branchLikRatio cfg.H (!cfg.b_X) (cfg.L_u i) o u ≤
        C_e * (max (cfg.S.DeltaScore u) (cfg.S.DeltaScore g)) ^ (gamma q)) :
    ∑ obs : ObsRec cfg,
      (if 0 < sigmaObs cfg obs ∧ DirectDistinct obs.1.1 obs.2 then
        margPairedMass cfg α J Good_d Good_u obs / rhoRef cfg obs
      else 0) ≤
    fullStepEnergyConst cfg.H q k_d k_u C_flow C_d C_e := by
  classical
  subst hmt
  have ht_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by have := cfg.hm_pos; omega)
  have hdiv1 : (m : ℝ) / (m : ℝ) = 1 := div_self (ne_of_gt ht_pos)
  refine le_trans ?_ (fullStepEnergySum_le cfg α J hCflow hCd hCe hflow Good_d hdown Good_u heither)
  unfold fullStepEnergySum
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hrho : 0 < rho0 cfg ω
  · simp only [hrho, ↓reduceIte]
    refine Finset.sum_le_sum fun Y _ => ?_
    by_cases hcond : 0 < sigmaObs cfg (ω, Y) ∧ DirectDistinct ω.1 Y
    · have ⟨_, _, hY_pos, _⟩ := rhoRef_pos_of_sigmaObs_pos cfg hcond.1
      have hY_all : ∀ j : Fin m, 0 < cfg.H.nuClass (!cfg.b_X) (Y j) := by
        intro j
        by_contra h0
        have heq : cfg.H.nuClass (!cfg.b_X) (Y j) = 0 :=
          le_antisymm (not_lt.mp h0) (cfg.H.nuClass_nonneg _ _)
        have hp0 := Finset.prod_eq_zero (f := fun j' : Fin m => cfg.H.nuClass (!cfg.b_X) (Y j'))
          (Finset.mem_univ j) heq
        linarith
      simp only [eq_true hcond, eq_true (And.intro hcond.2 hY_all), ↓reduceIte]
      unfold margPairedMass margJointLaw rhoRef muComp
      simp only [↓reduceIte, hdiv1, Real.rpow_one]
      exact le_rfl
    · simp only [eq_false hcond, ↓reduceIte]
      split_ifs with h2
      · refine div_nonneg ?_ (mul_nonneg (le_of_lt hrho)
          (Finset.prod_nonneg fun _ _ => cfg.H.nuClass_nonneg _ _))
        refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
        split_ifs
        · exact mul_nonneg
            (mul_nonneg (mul_nonneg (margOmegaWeight_nonneg cfg _ _ _ _)
              (Finset.prod_nonneg fun _ _ => cfg.H.transP_nonneg _ _))
              (le_of_lt (localWeight_pos cfg α _ _)))
            (mul_nonneg (mul_nonneg (margOmegaWeight_nonneg cfg _ _ _ _)
              (Finset.prod_nonneg fun _ _ => cfg.H.transP_nonneg _ _))
              (le_of_lt (localWeight_pos cfg α _ _)))
        · exact le_rfl
      · exact le_rfl
  · simp only [eq_false hrho, ↓reduceIte]
    refine le_of_eq (Finset.sum_eq_zero fun Y _ => ?_)
    have hnot : ¬(0 < sigmaObs cfg (ω, Y) ∧ DirectDistinct ω.1 Y) := by
      intro ⟨hσ, _⟩
      exact hrho (rhoRef_pos_of_sigmaObs_pos cfg hσ).1
    simp only [eq_false hnot, ↓reduceIte]

/-- Explicit energy bound constant for `m < t` (`powers.tex`, lines 1002–1023). -/
noncomputable def energyBoundLtConst {n : ℕ} (H : PrunedHost n) (q m t k_d k_u : ℕ)
    (C_flow C_d C_e c_np2 : ℝ) : ℝ :=
  (H.c_hi / H.c_lo ^ 3) ^ m * (2 : ℝ) ^ (1 - (m : ℝ) / (t : ℝ)) *
    (2 * ((4 * (q : ℝ)) / c_np2) ^ t +
      2 * (2 * H.c_hi ^ 3 / H.c_edge) ^ t * fullStepEnergyConst H q k_d k_u C_flow C_d C_e) ^
      ((m : ℝ) / (t : ℝ))

/-- Lower bound `P(X₁, y) P(X₂, y) / ν_{!b_X}(y) ≥ (c_edge / c_hi^3) / (n p^2)` on any common
`H`-neighbour `y` of `X₁, X₂` on side `b_X` (`powers.tex`, §5.5). -/
lemma transP_mul_transP_div_nuClass_ge {n : ℕ} (H : PrunedHost n) {b_X : Bool}
    {X₁ X₂ y : Fin n} (hX₁_side : H.hostG.side X₁ = b_X)
    (h1 : H.subH.Adj X₁ y) (h2 : H.subH.Adj X₂ y) :
    (H.c_edge / H.c_hi ^ 3) / ((n : ℝ) * H.p ^ 2) ≤
      H.transP X₁ y * H.transP X₂ y / H.nuClass (!b_X) y := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr H.n_pos
  have hd_pos : 0 < H.d := H.d_pos
  have hch_pos : 0 < H.c_hi := H.c_hi_pos
  have hce_pos : 0 < H.c_edge := H.c_edge_pos
  have hd1 : 0 < H.degH X₁ := H.degH_pos_of_adj h1
  have hd2 : 0 < H.degH X₂ := H.degH_pos_of_adj h2
  have hdy : 0 < H.degH y := H.degH_pos_of_adj (H.subH.symm.symm _ _ h1)
  have hside_y : H.hostG.side y = !b_X := side_eq_of_adj_not H (by simpa using hX₁_side) h1
  have h1_hi : (H.degH X₁ : ℝ) ≤ H.c_hi * H.d := (H.degH_bounds X₁ hd1).2
  have h2_hi : (H.degH X₂ : ℝ) ≤ H.c_hi * H.d := (H.degH_bounds X₂ hd2).2
  have hy_hi : (H.degH y : ℝ) ≤ H.c_hi * H.d := (H.degH_bounds y hdy).2
  have he_lo : H.c_edge * (n : ℝ) * H.d ≤ (H.edgeCountH : ℝ) := H.edgeCountH_ge
  unfold PrunedHost.transP PrunedHost.nuClass PrunedHost.nu PrunedHost.p
  simp only [h1, h2, hside_y, ↓reduceIte]
  have hd1R : (0 : ℝ) < (H.degH X₁ : ℝ) := Nat.cast_pos.mpr hd1
  have hd2R : (0 : ℝ) < (H.degH X₂ : ℝ) := Nat.cast_pos.mpr hd2
  have hdyR : (0 : ℝ) < (H.degH y : ℝ) := Nat.cast_pos.mpr hdy
  have heR : (0 : ℝ) < (H.edgeCountH : ℝ) := Nat.cast_pos.mpr H.edgeCountH_pos
  have hprod_hi : (H.degH X₁ : ℝ) * (H.degH X₂ : ℝ) * (H.degH y : ℝ) ≤ (H.c_hi * H.d) ^ 3 := by
    have h12 : (H.degH X₁ : ℝ) * (H.degH X₂ : ℝ) ≤ (H.c_hi * H.d) * (H.c_hi * H.d) :=
      mul_le_mul h1_hi h2_hi (le_of_lt hd2R) (by positivity)
    have h123 := mul_le_mul h12 hy_hi (le_of_lt hdyR) (by positivity)
    linarith [show (H.c_hi * H.d) * (H.c_hi * H.d) * (H.c_hi * H.d) = (H.c_hi * H.d) ^ 3 by ring]
  have hrhs :
      1 / (H.degH X₁ : ℝ) * (1 / (H.degH X₂ : ℝ)) / ((H.degH y : ℝ) / (H.edgeCountH : ℝ)) =
        (H.edgeCountH : ℝ) / ((H.degH X₁ : ℝ) * (H.degH X₂ : ℝ) * (H.degH y : ℝ)) := by
    field_simp [ne_of_gt hd1R, ne_of_gt hd2R, ne_of_gt hdyR, ne_of_gt heR]
  have hlhs :
      (H.c_edge / H.c_hi ^ 3) / ((n : ℝ) * (H.d / (n : ℝ)) ^ 2) =
        (H.c_edge * (n : ℝ) * H.d) / (H.c_hi * H.d) ^ 3 := by
    field_simp [ne_of_gt hch_pos, ne_of_gt hd_pos, ne_of_gt hn_pos]
  rw [hlhs, hrhs]
  exact div_le_div₀ (by positivity) he_lo (by positivity) hprod_hi

/-- **§5.5 Energy bound for `m < t` (`energy_bound_lt_t`, `powers.tex`, lines 996–1023):**
uses `Prob.holder_rpow_weighted` with `θ = m / t`, `B = |N_H(X₁) ∩ N_H(X₂)| / (n p^2)`,
splits on `|N_H(X₁) ∩ N_H(X₂)| ≤ 4q` vs `> 4q`, and dominates the `> 4q` part by inserting
`t` distinct common neighbours avoiding `ω.1` and applying `fullStepEnergySum_le`. -/
theorem energy_bound_lt_t (cfg : ComparisonCfg n q r₀ m t k_d k_u) (hmt : m < t)
    {α : ℝ} (hα : 0 ≤ α)
    (J : Fin n → Fin n → Finset (Fin n))
    {C_flow C_d C_e c_np2 : ℝ} (hCflow : 0 ≤ C_flow) (hCd : 0 ≤ C_d) (hCe : 0 ≤ C_e)
    (hc_np2 : 0 < c_np2) (hnp2 : c_np2 ≤ (n : ℝ) * cfg.H.p ^ 2)
    (hflow : ∀ v z : Fin n, z ≠ v →
      ∑ g : Fin n,
        (if z ∉ J v g then
          cfg.H.transP v g * cfg.H.transP z g / (cfg.H.nu g * (cfg.S.DeltaScore g) ^ (gamma q))
        else 0) ≤ C_flow)
    (Good_d : ∀ i : Fin k_d, Fin n → Fin n → cfg.β_d i → Prop)
    (hdown : ∀ i u g o, Good_d i u g o →
      (cfg.S.DeltaScore g) ^ (gamma q) / branchSmoothRatio cfg.H (!cfg.b_X) (cfg.L_d i) o g ≤
        C_d * ((cfg.S.TScore u) ^ α / branchSmoothRatio cfg.H (!cfg.b_X) (cfg.L_d i) o u))
    (Good_u : ∀ i : Fin k_u, Fin n → Fin n → cfg.β_u i → Prop)
    (heither : ∀ i u g o, Good_u i u g o →
      branchLikRatio cfg.H (!cfg.b_X) (cfg.L_u i) o u ≤
        C_e * (max (cfg.S.DeltaScore u) (cfg.S.DeltaScore g)) ^ (gamma q)) :
    ∑ obs : ObsRec cfg,
      (if 0 < sigmaObs cfg obs ∧ Function.Injective obs.1.1 then
        margPairedMass cfg α J Good_d Good_u obs / rhoRef cfg obs
      else 0) ≤
    energyBoundLtConst cfg.H q m t k_d k_u C_flow C_d C_e c_np2 := by
  classical
  have hne_mt : m ≠ t := Nat.ne_of_lt hmt
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by have := cfg.hm_pos; omega)
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by have := cfg.hm_pos; omega)
  have hθ0 : 0 < (m : ℝ) / (t : ℝ) := div_pos hm_pos ht_pos
  have hθ1 : (m : ℝ) / (t : ℝ) < 1 := (div_lt_one ht_pos).mpr (by exact_mod_cast hmt)
  set θ : ℝ := (m : ℝ) / (t : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr cfg.H.n_pos
  have hp_pos : 0 < cfg.H.p := cfg.H.p_pos
  have hch_pos : 0 < cfg.H.c_hi := cfg.H.c_hi_pos
  have hcl_pos : 0 < cfg.H.c_lo := cfg.H.c_lo_pos
  have hce_pos : 0 < cfg.H.c_edge := cfg.H.c_edge_pos
  -- Common `H`-neighbours of `(X₁, X₂)` and normalized count `B(X₁, X₂)`.
  let CN : Fin n → Fin n → Finset (Fin n) := fun X₁ X₂ =>
    Finset.univ.filter (fun y : Fin n => cfg.H.subH.Adj X₁ y ∧ cfg.H.subH.Adj X₂ y)
  let Bfn : Fin n → Fin n → ℝ := fun X₁ X₂ =>
    ((CN X₁ X₂).card : ℝ) / ((n : ℝ) * cfg.H.p ^ 2)
  have hB_nn : ∀ X₁ X₂, 0 ≤ Bfn X₁ X₂ := fun _ _ => by positivity
  -- Index type `Idx` for the measure `D` over `(ω, X₁, X₂, v_d₁, v_d₂, v_u₁, v_u₂)`.
  let Idx := OmegaRec cfg × Fin n × Fin n × (Fin k_d → Fin n) × (Fin k_d → Fin n) ×
    (Fin k_u → Fin n) × (Fin k_u → Fin n)
  let D : Idx → ℝ := fun idx =>
    let ω := idx.1
    let X₁ := idx.2.1
    let X₂ := idx.2.2.1
    let v_d₁ := idx.2.2.2.1
    let v_d₂ := idx.2.2.2.2.1
    let v_u₁ := idx.2.2.2.2.2.1
    let v_u₂ := idx.2.2.2.2.2.2
    if 0 < sigmaOmega cfg ω ∧ Function.Injective ω.1 ∧
        LocalGood cfg Good_d Good_u X₁ ω ∧ LocalGood cfg Good_d Good_u X₂ ω ∧
        AllowedPairs cfg J v_d₁ v_u₁ v_d₂ v_u₂ ω then
      margOmegaWeight cfg X₁ v_d₁ v_u₁ ω * margOmegaWeight cfg X₂ v_d₂ v_u₂ ω / muComp cfg ω
    else 0
  have hD_nn : ∀ idx : Idx, 0 ≤ D idx := by
    intro idx
    dsimp only [D]
    split_ifs
    · exact div_nonneg (mul_nonneg (margOmegaWeight_nonneg cfg _ _ _ _)
        (margOmegaWeight_nonneg cfg _ _ _ _)) ((muComp_isProb cfg).1 _)
    · exact le_rfl
  -- Total mass bound `∑ idx, D idx ≤ 2` (since `muComp ω ≥ sigmaOmega ω / 2`).
  have hD_sum_le_two : ∑ idx : Idx, D idx ≤ 2 := by
    have hmu_ge : ∀ ω, sigmaOmega cfg ω / 2 ≤ muComp cfg ω := by
      intro ω
      unfold muComp
      simp only [hne_mt, ↓reduceIte]
      linarith [(rho0_isProb cfg).1 ω]
    have h1 : ∑ idx : Idx, D idx ≤
        ∑ ω : OmegaRec cfg,
          if 0 < sigmaOmega cfg ω then
            (sigmaOmega cfg ω) ^ 2 / muComp cfg ω
          else 0 := by
      dsimp only [Idx]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun ω _ => ?_
      by_cases hσ : 0 < sigmaOmega cfg ω
      · simp only [hσ, ↓reduceIte]
        have hmu_pos : 0 < muComp cfg ω := lt_of_lt_of_le (by linarith) (hmu_ge ω)
        simp_rw [Fintype.sum_prod_type]
        calc ∑ X₁ : Fin n, ∑ X₂ : Fin n, ∑ v_d₁ : Fin k_d → Fin n, ∑ v_d₂ : Fin k_d → Fin n,
              ∑ v_u₁ : Fin k_u → Fin n, ∑ v_u₂ : Fin k_u → Fin n,
                D (ω, X₁, X₂, v_d₁, v_d₂, v_u₁, v_u₂)
            ≤ ∑ X₁ : Fin n, ∑ X₂ : Fin n, ∑ v_d₁ : Fin k_d → Fin n, ∑ v_d₂ : Fin k_d → Fin n,
                ∑ v_u₁ : Fin k_u → Fin n, ∑ v_u₂ : Fin k_u → Fin n,
                  margOmegaWeight cfg X₁ v_d₁ v_u₁ ω * margOmegaWeight cfg X₂ v_d₂ v_u₂ ω /
                    muComp cfg ω := by
              refine Finset.sum_le_sum fun X₁ _ => Finset.sum_le_sum fun X₂ _ =>
                Finset.sum_le_sum fun v_d₁ _ => Finset.sum_le_sum fun v_d₂ _ =>
                  Finset.sum_le_sum fun v_u₁ _ => Finset.sum_le_sum fun v_u₂ _ => ?_
              dsimp only [D]
              split_ifs
              · exact le_rfl
              · exact div_nonneg (mul_nonneg (margOmegaWeight_nonneg cfg _ _ _ _)
                  (margOmegaWeight_nonneg cfg _ _ _ _)) (le_of_lt hmu_pos)
          _ = (sigmaOmega cfg ω) ^ 2 / muComp cfg ω := by
              simp_rw [← Finset.sum_div]
              congr 1
              unfold sigmaOmega
              rw [sq]
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
              -- Reorder sums cleanly using explicit `trans`.
              trans (∑ X₁ : Fin n, ∑ v_d₁ : Fin k_d → Fin n, ∑ v_u₁ : Fin k_u → Fin n,
                  ∑ X₂ : Fin n, ∑ v_d₂ : Fin k_d → Fin n, ∑ v_u₂ : Fin k_u → Fin n,
                    margOmegaWeight cfg X₁ v_d₁ v_u₁ ω * margOmegaWeight cfg X₂ v_d₂ v_u₂ ω)
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun X₁ _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun v_d₁ _ => ?_
                trans (∑ X₂ : Fin n, ∑ v_u₁ : Fin k_u → Fin n, ∑ v_d₂ : Fin k_d → Fin n,
                    ∑ v_u₂ : Fin k_u → Fin n,
                      margOmegaWeight cfg X₁ v_d₁ v_u₁ ω * margOmegaWeight cfg X₂ v_d₂ v_u₂ ω)
                · refine Finset.sum_congr rfl fun X₂ _ => Finset.sum_comm
                · exact Finset.sum_comm
              · rfl
      · simp only [hσ, ↓reduceIte]
        simp_rw [Fintype.sum_prod_type]
        refine le_of_eq (Finset.sum_eq_zero fun X₁ _ => Finset.sum_eq_zero fun X₂ _ =>
          Finset.sum_eq_zero fun v_d₁ _ => Finset.sum_eq_zero fun v_d₂ _ =>
            Finset.sum_eq_zero fun v_u₁ _ => Finset.sum_eq_zero fun v_u₂ _ => ?_)
        dsimp only [D]
        simp [hσ]
    refine le_trans h1 ?_
    calc ∑ ω : OmegaRec cfg,
            (if 0 < sigmaOmega cfg ω then (sigmaOmega cfg ω) ^ 2 / muComp cfg ω else 0)
        ≤ ∑ ω : OmegaRec cfg, 2 * sigmaOmega cfg ω := by
          refine Finset.sum_le_sum fun ω _ => ?_
          by_cases hσ : 0 < sigmaOmega cfg ω
          · simp only [hσ, ↓reduceIte]
            have hmu_pos : 0 < muComp cfg ω := lt_of_lt_of_le (by linarith) (hmu_ge ω)
            rw [div_le_iff₀ hmu_pos]
            nlinarith [hmu_ge ω]
          · simp only [hσ, ↓reduceIte]
            linarith [sigmaOmega_nonneg cfg ω]
      _ = 2 * ∑ ω : OmegaRec cfg, sigmaOmega cfg ω := (Finset.mul_sum _ _ _).symm
      _ = 2 := by rw [(sigmaOmega_isProb cfg).2, mul_one]
  -- Step 1: restoring the `m` shared steps `Y` costs at most `(c_hi / c_lo^3)^m * B^m`.
  have hrestore_m : ∀ (X₁ X₂ : Fin n),
      cfg.H.hostG.side X₁ = cfg.b_X →
      ∑ Y : Fin m → Fin n,
        (if ∀ j : Fin m, 0 < cfg.H.nuClass (!cfg.b_X) (Y j) then
          (∏ j : Fin m, cfg.H.transP X₁ (Y j)) * (∏ j : Fin m, cfg.H.transP X₂ (Y j)) /
            ∏ j : Fin m, cfg.H.nuClass (!cfg.b_X) (Y j)
        else 0) ≤
      (cfg.H.c_hi / cfg.H.c_lo ^ 3) ^ m * (Bfn X₁ X₂) ^ m := by
    intro X₁ X₂ hX₁_side
    have hfactor :
        (∑ Y : Fin m → Fin n,
          if ∀ j : Fin m, 0 < cfg.H.nuClass (!cfg.b_X) (Y j) then
            (∏ j : Fin m, cfg.H.transP X₁ (Y j)) * (∏ j : Fin m, cfg.H.transP X₂ (Y j)) /
              ∏ j : Fin m, cfg.H.nuClass (!cfg.b_X) (Y j)
          else 0) =
        (∑ y : Fin n,
          if 0 < cfg.H.nuClass (!cfg.b_X) y then
            cfg.H.transP X₁ y * cfg.H.transP X₂ y / cfg.H.nuClass (!cfg.b_X) y
          else 0) ^ m := by
      have hpow :
          (∑ y : Fin n,
            if 0 < cfg.H.nuClass (!cfg.b_X) y then
              cfg.H.transP X₁ y * cfg.H.transP X₂ y / cfg.H.nuClass (!cfg.b_X) y
            else 0) ^ m =
          ∏ _j : Fin m,
            ∑ y : Fin n,
              if 0 < cfg.H.nuClass (!cfg.b_X) y then
                cfg.H.transP X₁ y * cfg.H.transP X₂ y / cfg.H.nuClass (!cfg.b_X) y
              else 0 := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hpow, Fintype.prod_sum (fun (_ : Fin m) (y : Fin n) =>
        if 0 < cfg.H.nuClass (!cfg.b_X) y then
          cfg.H.transP X₁ y * cfg.H.transP X₂ y / cfg.H.nuClass (!cfg.b_X) y
        else 0)]
      refine Finset.sum_congr rfl fun Y _ => ?_
      by_cases hall : ∀ j : Fin m, 0 < cfg.H.nuClass (!cfg.b_X) (Y j)
      · simp only [hall, implies_true, ↓reduceIte]
        rw [← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
      · simp only [eq_false hall, ↓reduceIte]
        push Not at hall
        rcases hall with ⟨j₀, hj₀⟩
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        have hnot : ¬(0 < cfg.H.nuClass (!cfg.b_X) (Y j₀)) := not_lt.mpr hj₀
        simp only [eq_false hnot, ↓reduceIte]
    rw [hfactor, ← mul_pow]
    have h1step :
        (∑ y : Fin n,
          if 0 < cfg.H.nuClass (!cfg.b_X) y then
            cfg.H.transP X₁ y * cfg.H.transP X₂ y / cfg.H.nuClass (!cfg.b_X) y
          else 0) ≤
        (cfg.H.c_hi / cfg.H.c_lo ^ 3) * Bfn X₁ X₂ := by
      have hle :
          (∑ y : Fin n,
            if 0 < cfg.H.nuClass (!cfg.b_X) y then
              cfg.H.transP X₁ y * cfg.H.transP X₂ y / cfg.H.nuClass (!cfg.b_X) y
            else 0) ≤
          ∑ y ∈ CN X₁ X₂, ((cfg.H.c_hi / cfg.H.c_lo ^ 3) / ((n : ℝ) * cfg.H.p ^ 2)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun y _ => ?_
        by_cases hcn : cfg.H.subH.Adj X₁ y ∧ cfg.H.subH.Adj X₂ y
        · simp only [eq_true hcn, ↓reduceIte]
          by_cases hnu : 0 < cfg.H.nuClass (!cfg.b_X) y
          · simp only [hnu, ↓reduceIte]
            have hside_y : cfg.H.hostG.side y = !cfg.b_X :=
              side_eq_of_adj_not cfg.H (by simpa using hX₁_side) hcn.1
            have hnu_eq : cfg.H.nuClass (!cfg.b_X) y = cfg.H.nu y := by
              simp [PrunedHost.nuClass, hside_y]
            rw [hnu_eq]
            exact transP_mul_transP_div_nu_le cfg.H X₁ X₂ y
          · simp only [hnu, ↓reduceIte]
            positivity
        · simp only [eq_false hcn, ↓reduceIte]
          have h0 : cfg.H.transP X₁ y * cfg.H.transP X₂ y = 0 := by
            by_cases h1 : cfg.H.subH.Adj X₁ y
            · have h2 : ¬cfg.H.subH.Adj X₂ y := fun h => hcn ⟨h1, h⟩
              simp [PrunedHost.transP, h2]
            · simp [PrunedHost.transP, h1]
          simp [h0]
      refine le_trans hle ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      dsimp only [Bfn]; ring_nf; exact le_rfl
    have hsum_nn :
        0 ≤ ∑ y : Fin n,
          if 0 < cfg.H.nuClass (!cfg.b_X) y then
            cfg.H.transP X₁ y * cfg.H.transP X₂ y / cfg.H.nuClass (!cfg.b_X) y
          else 0 := by
      refine Finset.sum_nonneg fun y _ => ?_
      split_ifs with h
      · exact div_nonneg (mul_nonneg (cfg.H.transP_nonneg _ _) (cfg.H.transP_nonneg _ _))
          (le_of_lt h)
      · exact le_rfl
    exact pow_le_pow_left₀ hsum_nn h1step m
  -- Step 2: rewrite the LHS bounded by `(c_hi / c_lo^3)^m * ∑ idx, D idx * (B^t Z Z')^θ`.
  let Fval : Idx → ℝ := fun idx =>
    (Bfn idx.2.1 idx.2.2.1) ^ t *
      (localWeight cfg α idx.2.1 idx.1.2.2 * localWeight cfg α idx.2.2.1 idx.1.2.2)
  have hF_nn : ∀ idx : Idx, 0 ≤ Fval idx := fun idx =>
    mul_nonneg (pow_nonneg (hB_nn _ _) t)
      (mul_nonneg (le_of_lt (localWeight_pos cfg α _ _)) (le_of_lt (localWeight_pos cfg α _ _)))
  have hstep_to_D :
      (∑ obs : ObsRec cfg,
        if 0 < sigmaObs cfg obs ∧ Function.Injective obs.1.1 then
          margPairedMass cfg α J Good_d Good_u obs / rhoRef cfg obs
        else 0) ≤
      (cfg.H.c_hi / cfg.H.c_lo ^ 3) ^ m * ∑ idx : Idx, D idx * (Fval idx) ^ θ := by
    rw [Fintype.sum_prod_type]
    have hF_rpow : ∀ idx : Idx,
        (Fval idx) ^ θ =
          (Bfn idx.2.1 idx.2.2.1) ^ m *
            ((localWeight cfg α idx.2.1 idx.1.2.2) ^ θ *
              (localWeight cfg α idx.2.2.1 idx.1.2.2) ^ θ) := by
      intro idx
      dsimp only [Fval]
      rw [Real.mul_rpow (pow_nonneg (hB_nn _ _) t)
        (mul_nonneg (le_of_lt (localWeight_pos cfg α _ _)) (le_of_lt (localWeight_pos cfg α _ _))),
        Real.mul_rpow (le_of_lt (localWeight_pos cfg α _ _)) (le_of_lt (localWeight_pos cfg α _ _)),
        ← Real.rpow_natCast (Bfn idx.2.1 idx.2.2.1) t,
        ← Real.rpow_mul (hB_nn _ _)]
      congr 1
      have hexp : (t : ℝ) * θ = (m : ℝ) := by
        dsimp only [θ]; exact mul_div_cancel₀ _ (ne_of_gt ht_pos)
      rw [hexp, Real.rpow_natCast]
    simp_rw [hF_rpow]
    dsimp only [Idx]
    conv_rhs => rw [Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ => ?_
    simp_rw [Fintype.sum_prod_type]
    -- Compare the `Y`-sum at fixed `ω` with the `Idx`-sum at fixed `ω`.
    have hper_ω :
        (∑ Y : Fin m → Fin n,
          if 0 < sigmaObs cfg (ω, Y) ∧ Function.Injective ω.1 then
            margPairedMass cfg α J Good_d Good_u (ω, Y) / rhoRef cfg (ω, Y)
          else 0) ≤
        ∑ X₁ : Fin n, ∑ X₂ : Fin n, ∑ v_d₁ : Fin k_d → Fin n, ∑ v_d₂ : Fin k_d → Fin n,
          ∑ v_u₁ : Fin k_u → Fin n, ∑ v_u₂ : Fin k_u → Fin n,
            D (ω, X₁, X₂, v_d₁, v_d₂, v_u₁, v_u₂) *
              ((localWeight cfg α X₁ ω.2.2) ^ θ * (localWeight cfg α X₂ ω.2.2) ^ θ) *
              ∑ Y : Fin m → Fin n,
                if ∀ j : Fin m, 0 < cfg.H.nuClass (!cfg.b_X) (Y j) then
                  (∏ j : Fin m, cfg.H.transP X₁ (Y j)) * (∏ j : Fin m, cfg.H.transP X₂ (Y j)) /
                    ∏ j : Fin m, cfg.H.nuClass (!cfg.b_X) (Y j)
                else 0 := by
      -- Pull `∑ Y` inside on the RHS and compare each `Y` term!
      trans (∑ Y : Fin m → Fin n,
        ∑ X₁ : Fin n, ∑ X₂ : Fin n, ∑ v_d₁ : Fin k_d → Fin n, ∑ v_d₂ : Fin k_d → Fin n,
          ∑ v_u₁ : Fin k_u → Fin n, ∑ v_u₂ : Fin k_u → Fin n,
            D (ω, X₁, X₂, v_d₁, v_d₂, v_u₁, v_u₂) *
              ((localWeight cfg α X₁ ω.2.2) ^ θ * (localWeight cfg α X₂ ω.2.2) ^ θ) *
              if ∀ j : Fin m, 0 < cfg.H.nuClass (!cfg.b_X) (Y j) then
                (∏ j : Fin m, cfg.H.transP X₁ (Y j)) * (∏ j : Fin m, cfg.H.transP X₂ (Y j)) /
                  ∏ j : Fin m, cfg.H.nuClass (!cfg.b_X) (Y j)
              else 0)
      · refine Finset.sum_le_sum fun Y _ => ?_
        by_cases hcond : 0 < sigmaObs cfg (ω, Y) ∧ Function.Injective ω.1
        · have ⟨_, hσΩ, hY_prod, _⟩ := rhoRef_pos_of_sigmaObs_pos cfg hcond.1
          have hY_all : ∀ j : Fin m, 0 < cfg.H.nuClass (!cfg.b_X) (Y j) := by
            intro j
            by_contra h0
            have heq : cfg.H.nuClass (!cfg.b_X) (Y j) = 0 :=
              le_antisymm (not_lt.mp h0) (cfg.H.nuClass_nonneg _ _)
            have hp0 := Finset.prod_eq_zero (f := fun j' : Fin m => cfg.H.nuClass (!cfg.b_X) (Y j'))
              (Finset.mem_univ j) heq
            linarith
          simp only [eq_true hcond, eq_true hY_all, ↓reduceIte]
          unfold margPairedMass margJointLaw rhoRef
          simp_rw [Finset.sum_div]
          refine Finset.sum_le_sum fun X₁ _ => Finset.sum_le_sum fun X₂ _ =>
            Finset.sum_le_sum fun v_d₁ _ => Finset.sum_le_sum fun v_d₂ _ =>
              Finset.sum_le_sum fun v_u₁ _ => Finset.sum_le_sum fun v_u₂ _ => ?_
          dsimp only [D]
          by_cases hlg : LocalGood cfg Good_d Good_u X₁ ω ∧ LocalGood cfg Good_d Good_u X₂ ω ∧
              AllowedPairs cfg J v_d₁ v_u₁ v_d₂ v_u₂ ω
          · have hDcond : 0 < sigmaOmega cfg ω ∧ Function.Injective ω.1 ∧
                LocalGood cfg Good_d Good_u X₁ ω ∧ LocalGood cfg Good_d Good_u X₂ ω ∧
                AllowedPairs cfg J v_d₁ v_u₁ v_d₂ v_u₂ ω := ⟨hσΩ, hcond.2, hlg⟩
            simp only [eq_true hDcond, ↓reduceIte]
            simp only [eq_true hlg, ↓reduceIte]
            dsimp only [θ]
            exact le_of_eq (by ring)
          · have hDnot : ¬(0 < sigmaOmega cfg ω ∧ Function.Injective ω.1 ∧
                LocalGood cfg Good_d Good_u X₁ ω ∧ LocalGood cfg Good_d Good_u X₂ ω ∧
                AllowedPairs cfg J v_d₁ v_u₁ v_d₂ v_u₂ ω) := fun h => hlg h.2.2
            simp only [eq_false hDnot, ↓reduceIte]
            simp only [eq_false hlg, ↓reduceIte, zero_div, zero_mul, le_rfl]
        · simp only [eq_false hcond, ↓reduceIte]
          refine Finset.sum_nonneg fun X₁ _ => Finset.sum_nonneg fun X₂ _ =>
            Finset.sum_nonneg fun v_d₁ _ => Finset.sum_nonneg fun v_d₂ _ =>
              Finset.sum_nonneg fun v_u₁ _ => Finset.sum_nonneg fun v_u₂ _ => ?_
          refine mul_nonneg (mul_nonneg (hD_nn _)
            (mul_nonneg (Real.rpow_nonneg (le_of_lt (localWeight_pos cfg α _ _)) _)
              (Real.rpow_nonneg (le_of_lt (localWeight_pos cfg α _ _)) _))) ?_
          split_ifs with h
          · exact div_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => cfg.H.transP_nonneg _ _)
              (Finset.prod_nonneg fun _ _ => cfg.H.transP_nonneg _ _))
              (Finset.prod_nonneg fun _ _ => cfg.H.nuClass_nonneg _ _)
          · exact le_rfl
      · -- Move `∑ Y` all the way inside and factor out `D * Z₁^θ * Z₂^θ`.
        refine le_of_eq ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun X₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun X₂ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v_d₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v_d₂ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v_u₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v_u₂ _ => (Finset.mul_sum _ _ _).symm
    refine le_trans hper_ω ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun X₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun X₂ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v_d₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v_d₂ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v_u₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v_u₂ _ => ?_
    by_cases hX₁ : cfg.H.hostG.side X₁ = cfg.b_X
    · have hcoef_nn :
          0 ≤ D (ω, X₁, X₂, v_d₁, v_d₂, v_u₁, v_u₂) *
            ((localWeight cfg α X₁ ω.2.2) ^ θ * (localWeight cfg α X₂ ω.2.2) ^ θ) :=
        mul_nonneg (hD_nn _)
          (mul_nonneg (Real.rpow_nonneg (le_of_lt (localWeight_pos cfg α _ _)) _)
            (Real.rpow_nonneg (le_of_lt (localWeight_pos cfg α _ _)) _))
      calc D (ω, X₁, X₂, v_d₁, v_d₂, v_u₁, v_u₂) *
              ((localWeight cfg α X₁ ω.2.2) ^ θ * (localWeight cfg α X₂ ω.2.2) ^ θ) *
              ∑ Y : Fin m → Fin n, _
          ≤ D (ω, X₁, X₂, v_d₁, v_d₂, v_u₁, v_u₂) *
              ((localWeight cfg α X₁ ω.2.2) ^ θ * (localWeight cfg α X₂ ω.2.2) ^ θ) *
              ((cfg.H.c_hi / cfg.H.c_lo ^ 3) ^ m * (Bfn X₁ X₂) ^ m) :=
            mul_le_mul_of_nonneg_left (hrestore_m X₁ X₂ hX₁) hcoef_nn
        _ = (cfg.H.c_hi / cfg.H.c_lo ^ 3) ^ m *
              (D (ω, X₁, X₂, v_d₁, v_d₂, v_u₁, v_u₂) *
                ((Bfn X₁ X₂) ^ m *
                  ((localWeight cfg α X₁ ω.2.2) ^ θ * (localWeight cfg α X₂ ω.2.2) ^ θ))) := by ring
    · have hD0 : D (ω, X₁, X₂, v_d₁, v_d₂, v_u₁, v_u₂) = 0 := by
        dsimp only [D]
        have hw0 : margOmegaWeight cfg X₁ v_d₁ v_u₁ ω = 0 := by
          unfold margOmegaWeight PrunedHost.nuClass; simp [hX₁]
        simp [hw0]
      simp [hD0]
  -- Step 3: apply `Prob.holder_rpow_weighted`, then split `∑ D * Fval` on `|CN| ≤ 4q` vs `> 4q`.
  have hholder := holder_rpow_weighted (Finset.univ : Finset Idx) hθ0 hθ1
    (fun idx _ => hD_nn idx) (fun idx _ => hF_nn idx)
  have hpart1 :
      ∑ idx ∈ Finset.univ.filter (fun idx : Idx => (CN idx.2.1 idx.2.2.1).card ≤ 4 * q),
        D idx * Fval idx ≤
      2 * ((4 * (q : ℝ)) / c_np2) ^ t := by
    have hpt : ∀ idx ∈ Finset.univ.filter (fun idx : Idx => (CN idx.2.1 idx.2.2.1).card ≤ 4 * q),
        D idx * Fval idx ≤ D idx * ((4 * (q : ℝ)) / c_np2) ^ t := by
      intro idx hidx
      have hcard : (CN idx.2.1 idx.2.2.1).card ≤ 4 * q := (Finset.mem_filter.mp hidx).2
      have hB_le : Bfn idx.2.1 idx.2.2.1 ≤ (4 * (q : ℝ)) / c_np2 := by
        dsimp only [Bfn]
        have hcast : ((CN idx.2.1 idx.2.2.1).card : ℝ) ≤ 4 * (q : ℝ) := by
          exact_mod_cast hcard
        exact div_le_div₀ (by positivity) hcast hc_np2 hnp2
      have hF_le : Fval idx ≤ ((4 * (q : ℝ)) / c_np2) ^ t := by
        dsimp only [Fval]
        have hZ1 := localWeight_le_one cfg hα idx.2.1 idx.1.2.2
        have hZ2 := localWeight_le_one cfg hα idx.2.2.1 idx.1.2.2
        have hZ12 : localWeight cfg α idx.2.1 idx.1.2.2 * localWeight cfg α idx.2.2.1 idx.1.2.2 ≤ 1 := by
          calc localWeight cfg α idx.2.1 idx.1.2.2 * localWeight cfg α idx.2.2.1 idx.1.2.2
              ≤ 1 * 1 := mul_le_mul hZ1 hZ2 (le_of_lt (localWeight_pos cfg α _ _)) zero_le_one
            _ = 1 := one_mul 1
        calc (Bfn idx.2.1 idx.2.2.1) ^ t *
                (localWeight cfg α idx.2.1 idx.1.2.2 * localWeight cfg α idx.2.2.1 idx.1.2.2)
            ≤ (Bfn idx.2.1 idx.2.2.1) ^ t * 1 :=
              mul_le_mul_of_nonneg_left hZ12 (pow_nonneg (hB_nn _ _) t)
          _ = (Bfn idx.2.1 idx.2.2.1) ^ t := mul_one _
          _ ≤ ((4 * (q : ℝ)) / c_np2) ^ t := pow_le_pow_left₀ (hB_nn _ _) hB_le t
      exact mul_le_mul_of_nonneg_left hF_le (hD_nn idx)
    calc ∑ idx ∈ Finset.univ.filter (fun idx : Idx => (CN idx.2.1 idx.2.2.1).card ≤ 4 * q),
            D idx * Fval idx
        ≤ ∑ idx ∈ Finset.univ.filter (fun idx : Idx => (CN idx.2.1 idx.2.2.1).card ≤ 4 * q),
            D idx * ((4 * (q : ℝ)) / c_np2) ^ t := Finset.sum_le_sum hpt
      _ = (∑ idx ∈ Finset.univ.filter (fun idx : Idx => (CN idx.2.1 idx.2.2.1).card ≤ 4 * q),
            D idx) * ((4 * (q : ℝ)) / c_np2) ^ t := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ idx : Idx, D idx) * ((4 * (q : ℝ)) / c_np2) ^ t :=
          mul_le_mul_of_nonneg_right (Finset.sum_le_univ_sum_of_nonneg hD_nn) (by positivity)
      _ ≤ 2 * ((4 * (q : ℝ)) / c_np2) ^ t :=
          mul_le_mul_of_nonneg_right hD_sum_le_two (by positivity)
  have hpart2 :
      ∑ idx ∈ Finset.univ.filter (fun idx : Idx => ¬((CN idx.2.1 idx.2.2.1).card ≤ 4 * q)),
        D idx * Fval idx ≤
      2 * (2 * cfg.H.c_hi ^ 3 / cfg.H.c_edge) ^ t *
        fullStepEnergyConst cfg.H q k_d k_u C_flow C_d C_e := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (fullStepEnergySum_le cfg α J hCflow hCd hCe hflow Good_d hdown Good_u heither)
      (by positivity))
    -- Dominate `B^t` on `4q < |CN|` by inserting `t` distinct common neighbours avoiding `ω.1`.
    have hB_dom : ∀ (f_dir : Fin r₀ → Fin n) (X₁ X₂ : Fin n),
        cfg.H.hostG.side X₁ = cfg.b_X → Function.Injective f_dir → 4 * q < (CN X₁ X₂).card →
        (Bfn X₁ X₂) ^ t ≤
          (2 * cfg.H.c_hi ^ 3 / cfg.H.c_edge) ^ t *
            ∑ Y : Fin t → Fin n,
              if DirectDistinct f_dir Y ∧ ∀ j : Fin t, 0 < cfg.H.nuClass (!cfg.b_X) (Y j) then
                (∏ j : Fin t, cfg.H.transP X₁ (Y j)) * (∏ j : Fin t, cfg.H.transP X₂ (Y j)) /
                  ∏ j : Fin t, cfg.H.nuClass (!cfg.b_X) (Y j)
              else 0 := by
      intro f_dir X₁ X₂ hX₁_side hfinj hbig
      let Avail : Finset (Fin n) := CN X₁ X₂ \ Finset.univ.image f_dir
      let GoodY : Finset (Fin t → Fin n) :=
        Finset.univ.filter (fun Y : Fin t → Fin n => Function.Injective Y ∧ ∀ j, Y j ∈ Avail)
      have hAvail_card : (CN X₁ X₂).card - r₀ ≤ Avail.card := by
        have himg : (Finset.univ.image f_dir).card ≤ r₀ := by
          calc (Finset.univ.image f_dir).card ≤ (Finset.univ : Finset (Fin r₀)).card :=
                Finset.card_image_le
            _ = r₀ := by simp
        have hsdiff := Finset.le_card_sdiff (Finset.univ.image f_dir) (CN X₁ X₂)
        dsimp only [Avail]
        omega
      have hdesc_ge : (((CN X₁ X₂).card : ℝ) / 2) ^ t ≤ (GoodY.card : ℝ) := by
        rw [card_injective_fin_maps_into]
        refine pow_le_descFactorial_of_sub_ge (by positivity) fun k hk => ?_
        have hnat : (CN X₁ X₂).card ≤ 2 * (Avail.card - k) := by
          have := cfg.hr_t; omega
        have hR : ((CN X₁ X₂).card : ℝ) ≤ 2 * ((Avail.card - k : ℕ) : ℝ) := by
          exact_mod_cast hnat
        linarith
      have hterm_ge : ∀ Y ∈ GoodY,
          ((cfg.H.c_edge / cfg.H.c_hi ^ 3) / ((n : ℝ) * cfg.H.p ^ 2)) ^ t ≤
            if DirectDistinct f_dir Y ∧ ∀ j : Fin t, 0 < cfg.H.nuClass (!cfg.b_X) (Y j) then
              (∏ j : Fin t, cfg.H.transP X₁ (Y j)) * (∏ j : Fin t, cfg.H.transP X₂ (Y j)) /
                ∏ j : Fin t, cfg.H.nuClass (!cfg.b_X) (Y j)
            else 0 := by
        intro Y hY
        rcases (Finset.mem_filter.mp hY).2 with ⟨hYinj, hYAv⟩
        have hdd : DirectDistinct f_dir Y := by
          refine ⟨hfinj, hYinj, fun i j heq => ?_⟩
          have hnot : Y j ∉ Finset.univ.image f_dir := (Finset.mem_sdiff.mp (hYAv j)).2
          exact hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq⟩)
        have hcn_all : ∀ j : Fin t, cfg.H.subH.Adj X₁ (Y j) ∧ cfg.H.subH.Adj X₂ (Y j) := fun j =>
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hYAv j)).1).2
        have hnu_all : ∀ j : Fin t, 0 < cfg.H.nuClass (!cfg.b_X) (Y j) := by
          intro j
          have hside_y : cfg.H.hostG.side (Y j) = !cfg.b_X :=
            side_eq_of_adj_not cfg.H (by simpa using hX₁_side) (hcn_all j).1
          have hdeg_y : 0 < cfg.H.degH (Y j) :=
            cfg.H.degH_pos_of_adj (cfg.H.subH.symm.symm _ _ (hcn_all j).1)
          unfold PrunedHost.nuClass PrunedHost.nu
          simp only [hside_y, ↓reduceIte]
          exact div_pos (Nat.cast_pos.mpr hdeg_y) (Nat.cast_pos.mpr cfg.H.edgeCountH_pos)
        simp only [eq_true (And.intro hdd hnu_all), ↓reduceIte]
        rw [← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
        calc ((cfg.H.c_edge / cfg.H.c_hi ^ 3) / ((n : ℝ) * cfg.H.p ^ 2)) ^ t
            = ∏ _j : Fin t, ((cfg.H.c_edge / cfg.H.c_hi ^ 3) / ((n : ℝ) * cfg.H.p ^ 2)) := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          _ ≤ ∏ j : Fin t, (cfg.H.transP X₁ (Y j) * cfg.H.transP X₂ (Y j) /
                cfg.H.nuClass (!cfg.b_X) (Y j)) :=
              prod_le_prod_of_nonneg (fun _ _ => by positivity) fun j _ =>
                transP_mul_transP_div_nuClass_ge cfg.H hX₁_side (hcn_all j).1 (hcn_all j).2
      have hsum_ge :
          (GoodY.card : ℝ) * ((cfg.H.c_edge / cfg.H.c_hi ^ 3) / ((n : ℝ) * cfg.H.p ^ 2)) ^ t ≤
          ∑ Y : Fin t → Fin n,
            if DirectDistinct f_dir Y ∧ ∀ j : Fin t, 0 < cfg.H.nuClass (!cfg.b_X) (Y j) then
              (∏ j : Fin t, cfg.H.transP X₁ (Y j)) * (∏ j : Fin t, cfg.H.transP X₂ (Y j)) /
                ∏ j : Fin t, cfg.H.nuClass (!cfg.b_X) (Y j)
            else 0 := by
        calc (GoodY.card : ℝ) * ((cfg.H.c_edge / cfg.H.c_hi ^ 3) / ((n : ℝ) * cfg.H.p ^ 2)) ^ t
            = ∑ _Y ∈ GoodY, ((cfg.H.c_edge / cfg.H.c_hi ^ 3) / ((n : ℝ) * cfg.H.p ^ 2)) ^ t := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ Y ∈ GoodY,
                if DirectDistinct f_dir Y ∧ ∀ j : Fin t, 0 < cfg.H.nuClass (!cfg.b_X) (Y j) then
                  (∏ j : Fin t, cfg.H.transP X₁ (Y j)) * (∏ j : Fin t, cfg.H.transP X₂ (Y j)) /
                    ∏ j : Fin t, cfg.H.nuClass (!cfg.b_X) (Y j)
                else 0 := Finset.sum_le_sum hterm_ge
          _ ≤ ∑ Y : Fin t → Fin n, _ :=
              Finset.sum_le_univ_sum_of_nonneg fun Y => by
                split_ifs with h
                · exact div_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => cfg.H.transP_nonneg _ _)
                    (Finset.prod_nonneg fun _ _ => cfg.H.transP_nonneg _ _))
                    (Finset.prod_nonneg fun _ _ => cfg.H.nuClass_nonneg _ _)
                · exact le_rfl
      have hlow :
          (cfg.H.c_edge / (2 * cfg.H.c_hi ^ 3)) ^ t * (Bfn X₁ X₂) ^ t ≤
          ∑ Y : Fin t → Fin n,
            if DirectDistinct f_dir Y ∧ ∀ j : Fin t, 0 < cfg.H.nuClass (!cfg.b_X) (Y j) then
              (∏ j : Fin t, cfg.H.transP X₁ (Y j)) * (∏ j : Fin t, cfg.H.transP X₂ (Y j)) /
                ∏ j : Fin t, cfg.H.nuClass (!cfg.b_X) (Y j)
            else 0 := by
        calc (cfg.H.c_edge / (2 * cfg.H.c_hi ^ 3)) ^ t * (Bfn X₁ X₂) ^ t
            = (((CN X₁ X₂).card : ℝ) / 2) ^ t *
                ((cfg.H.c_edge / cfg.H.c_hi ^ 3) / ((n : ℝ) * cfg.H.p ^ 2)) ^ t := by
              dsimp only [Bfn]; rw [← mul_pow, ← mul_pow]; congr 1; ring
          _ ≤ (GoodY.card : ℝ) * ((cfg.H.c_edge / cfg.H.c_hi ^ 3) / ((n : ℝ) * cfg.H.p ^ 2)) ^ t :=
              mul_le_mul_of_nonneg_right hdesc_ge (by positivity)
          _ ≤ _ := hsum_ge
      have hmul := mul_le_mul_of_nonneg_left hlow
        (pow_nonneg (by positivity : 0 ≤ 2 * cfg.H.c_hi ^ 3 / cfg.H.c_edge) t)
      have hcancel :
          (2 * cfg.H.c_hi ^ 3 / cfg.H.c_edge) ^ t * (cfg.H.c_edge / (2 * cfg.H.c_hi ^ 3)) ^ t = 1 := by
        rw [← mul_pow]
        have h1 : (2 * cfg.H.c_hi ^ 3 / cfg.H.c_edge) * (cfg.H.c_edge / (2 * cfg.H.c_hi ^ 3)) = 1 := by
          field_simp [ne_of_gt hce_pos, ne_of_gt hch_pos]
        rw [h1, one_pow]
      rw [← mul_assoc, hcancel, one_mul] at hmul
      exact hmul
    -- Sum over `idx` and bound by `2 * (2 c_hi^3 / c_edge)^t * fullStepEnergySum`.
    rw [Finset.sum_filter]
    dsimp only [Idx]
    rw [Fintype.sum_prod_type]
    unfold fullStepEnergySum
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ => ?_
    simp_rw [Fintype.sum_prod_type]
    by_cases hrho : 0 < rho0 cfg ω
    · simp only [hrho, ↓reduceIte]
      have hmu_ge : rho0 cfg ω / 2 ≤ muComp cfg ω := by
        unfold muComp; simp only [hne_mt, ↓reduceIte]; linarith [sigmaOmega_nonneg cfg ω]
      have hmu_pos : 0 < muComp cfg ω := lt_of_lt_of_le (by linarith) hmu_ge
      -- Pull the `Y`-sum outside `∑ X₁, X₂, v_d₁, v_d₂, v_u₁, v_u₂` on the RHS and compare!
      have hrhs_rew :
          (2 * (2 * cfg.H.c_hi ^ 3 / cfg.H.c_edge) ^ t) *
            ∑ Y : Fin t → Fin n,
              (if DirectDistinct ω.1 Y ∧ ∀ j : Fin t, 0 < cfg.H.nuClass (!cfg.b_X) (Y j) then
                (∑ X₁ : Fin n, ∑ X₂ : Fin n,
                  ∑ v_d₁ : Fin k_d → Fin n, ∑ v_d₂ : Fin k_d → Fin n,
                  ∑ v_u₁ : Fin k_u → Fin n, ∑ v_u₂ : Fin k_u → Fin n,
                    if LocalGood cfg Good_d Good_u X₁ ω ∧ LocalGood cfg Good_d Good_u X₂ ω ∧
                        AllowedPairs cfg J v_d₁ v_u₁ v_d₂ v_u₂ ω then
                      (margOmegaWeight cfg X₁ v_d₁ v_u₁ ω *
                        (∏ j : Fin t, cfg.H.transP X₁ (Y j)) * localWeight cfg α X₁ ω.2.2) *
                      (margOmegaWeight cfg X₂ v_d₂ v_u₂ ω *
                        (∏ j : Fin t, cfg.H.transP X₂ (Y j)) * localWeight cfg α X₂ ω.2.2)
                    else 0) /
                  (rho0 cfg ω * ∏ j : Fin t, cfg.H.nuClass (!cfg.b_X) (Y j))
              else 0) =
          ∑ X₁ : Fin n, ∑ X₂ : Fin n,
            ∑ v_d₁ : Fin k_d → Fin n, ∑ v_d₂ : Fin k_d → Fin n,
            ∑ v_u₁ : Fin k_u → Fin n, ∑ v_u₂ : Fin k_u → Fin n,
              if LocalGood cfg Good_d Good_u X₁ ω ∧ LocalGood cfg Good_d Good_u X₂ ω ∧
                  AllowedPairs cfg J v_d₁ v_u₁ v_d₂ v_u₂ ω then
                (2 * (margOmegaWeight cfg X₁ v_d₁ v_u₁ ω * margOmegaWeight cfg X₂ v_d₂ v_u₂ ω /
                  rho0 cfg ω)) *
                (localWeight cfg α X₁ ω.2.2 * localWeight cfg α X₂ ω.2.2) *
                ((2 * cfg.H.c_hi ^ 3 / cfg.H.c_edge) ^ t *
                  ∑ Y : Fin t → Fin n,
                    if DirectDistinct ω.1 Y ∧ ∀ j : Fin t, 0 < cfg.H.nuClass (!cfg.b_X) (Y j) then
                      (∏ j : Fin t, cfg.H.transP X₁ (Y j)) * (∏ j : Fin t, cfg.H.transP X₂ (Y j)) /
                        ∏ j : Fin t, cfg.H.nuClass (!cfg.b_X) (Y j)
                    else 0)
              else 0 := by
        rw [Finset.mul_sum]
        trans (∑ Y : Fin t → Fin n,
          ∑ X₁ : Fin n, ∑ X₂ : Fin n,
            ∑ v_d₁ : Fin k_d → Fin n, ∑ v_d₂ : Fin k_d → Fin n,
            ∑ v_u₁ : Fin k_u → Fin n, ∑ v_u₂ : Fin k_u → Fin n,
              if LocalGood cfg Good_d Good_u X₁ ω ∧ LocalGood cfg Good_d Good_u X₂ ω ∧
                  AllowedPairs cfg J v_d₁ v_u₁ v_d₂ v_u₂ ω then
                (2 * (margOmegaWeight cfg X₁ v_d₁ v_u₁ ω * margOmegaWeight cfg X₂ v_d₂ v_u₂ ω /
                  rho0 cfg ω)) *
                (localWeight cfg α X₁ ω.2.2 * localWeight cfg α X₂ ω.2.2) *
                ((2 * cfg.H.c_hi ^ 3 / cfg.H.c_edge) ^ t *
                  if DirectDistinct ω.1 Y ∧ ∀ j : Fin t, 0 < cfg.H.nuClass (!cfg.b_X) (Y j) then
                    (∏ j : Fin t, cfg.H.transP X₁ (Y j)) * (∏ j : Fin t, cfg.H.transP X₂ (Y j)) /
                      ∏ j : Fin t, cfg.H.nuClass (!cfg.b_X) (Y j)
                  else 0)
              else 0)
        · refine Finset.sum_congr rfl fun Y _ => ?_
          by_cases hY : DirectDistinct ω.1 Y ∧ ∀ j : Fin t, 0 < cfg.H.nuClass (!cfg.b_X) (Y j)
          · simp only [eq_true hY, ↓reduceIte]
            simp_rw [Finset.sum_div, Finset.mul_sum]
            refine Finset.sum_congr rfl fun X₁ _ => Finset.sum_congr rfl fun X₂ _ =>
              Finset.sum_congr rfl fun v_d₁ _ => Finset.sum_congr rfl fun v_d₂ _ =>
                Finset.sum_congr rfl fun v_u₁ _ => Finset.sum_congr rfl fun v_u₂ _ => ?_
            by_cases hlg : LocalGood cfg Good_d Good_u X₁ ω ∧ LocalGood cfg Good_d Good_u X₂ ω ∧
                AllowedPairs cfg J v_d₁ v_u₁ v_d₂ v_u₂ ω
            · simp only [eq_true hlg, ↓reduceIte]
              ring
            · simp only [eq_false hlg, ↓reduceIte, zero_div, mul_zero]
          · simp only [eq_false hY, ↓reduceIte, mul_zero]
            refine (Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
              Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
                Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_).symm
            split_ifs <;> ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun X₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun X₂ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v_d₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v_d₂ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v_u₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v_u₂ _ => ?_
          by_cases hlg : LocalGood cfg Good_d Good_u X₁ ω ∧ LocalGood cfg Good_d Good_u X₂ ω ∧
              AllowedPairs cfg J v_d₁ v_u₁ v_d₂ v_u₂ ω
          · simp only [eq_true hlg, ↓reduceIte]
            simp_rw [← Finset.mul_sum]
          · simp only [eq_false hlg, ↓reduceIte, Finset.sum_const_zero]
      rw [hrhs_rew]
      refine Finset.sum_le_sum fun X₁ _ => Finset.sum_le_sum fun X₂ _ =>
        Finset.sum_le_sum fun v_d₁ _ => Finset.sum_le_sum fun v_d₂ _ =>
          Finset.sum_le_sum fun v_u₁ _ => Finset.sum_le_sum fun v_u₂ _ => ?_
      by_cases hbig : ¬((CN X₁ X₂).card ≤ 4 * q)
      · simp only [eq_true hbig, ↓reduceIte]
        have hgt : 4 * q < (CN X₁ X₂).card := Nat.lt_of_not_ge hbig
        dsimp only [D, Fval]
        by_cases hcond : 0 < sigmaOmega cfg ω ∧ Function.Injective ω.1 ∧
            LocalGood cfg Good_d Good_u X₁ ω ∧ LocalGood cfg Good_d Good_u X₂ ω ∧
            AllowedPairs cfg J v_d₁ v_u₁ v_d₂ v_u₂ ω
        · simp only [eq_true hcond, ↓reduceIte]
          simp only [eq_true hcond.2.2, ↓reduceIte]
          rcases hcond with ⟨hσ, hfinj, hlg1, hlg2, hall⟩
          by_cases hX₁ : cfg.H.hostG.side X₁ = cfg.b_X
          · have hD_le :
                margOmegaWeight cfg X₁ v_d₁ v_u₁ ω * margOmegaWeight cfg X₂ v_d₂ v_u₂ ω /
                  muComp cfg ω ≤
                2 * (margOmegaWeight cfg X₁ v_d₁ v_u₁ ω * margOmegaWeight cfg X₂ v_d₂ v_u₂ ω /
                  rho0 cfg ω) := by
              have hinv : (muComp cfg ω)⁻¹ ≤ 2 * (rho0 cfg ω)⁻¹ := by
                have h1 := inv_anti₀ (by linarith : 0 < rho0 cfg ω / 2) hmu_ge
                rwa [inv_div, div_eq_mul_inv] at h1
              calc margOmegaWeight cfg X₁ v_d₁ v_u₁ ω * margOmegaWeight cfg X₂ v_d₂ v_u₂ ω /
                      muComp cfg ω
                  = (margOmegaWeight cfg X₁ v_d₁ v_u₁ ω * margOmegaWeight cfg X₂ v_d₂ v_u₂ ω) *
                      (muComp cfg ω)⁻¹ := div_eq_mul_inv _ _
                _ ≤ (margOmegaWeight cfg X₁ v_d₁ v_u₁ ω * margOmegaWeight cfg X₂ v_d₂ v_u₂ ω) *
                      (2 * (rho0 cfg ω)⁻¹) :=
                    mul_le_mul_of_nonneg_left hinv
                      (mul_nonneg (margOmegaWeight_nonneg cfg _ _ _ _)
                        (margOmegaWeight_nonneg cfg _ _ _ _))
                _ = 2 * (margOmegaWeight cfg X₁ v_d₁ v_u₁ ω * margOmegaWeight cfg X₂ v_d₂ v_u₂ ω /
                      rho0 cfg ω) := by ring
            have hB := hB_dom ω.1 X₁ X₂ hX₁ hfinj hgt
            have hZ_nn : 0 ≤ localWeight cfg α X₁ ω.2.2 * localWeight cfg α X₂ ω.2.2 :=
              mul_nonneg (le_of_lt (localWeight_pos cfg α _ _))
                (le_of_lt (localWeight_pos cfg α _ _))
            have h1 := mul_le_mul_of_nonneg_right hD_le hZ_nn
            have h2 := mul_le_mul h1 hB (pow_nonneg (hB_nn _ _) t)
              (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg
                (mul_nonneg (margOmegaWeight_nonneg cfg _ _ _ _)
                  (margOmegaWeight_nonneg cfg _ _ _ _)) (le_of_lt hrho))) hZ_nn)
            linarith [show
              (margOmegaWeight cfg X₁ v_d₁ v_u₁ ω * margOmegaWeight cfg X₂ v_d₂ v_u₂ ω /
                muComp cfg ω) *
                ((Bfn X₁ X₂) ^ t * (localWeight cfg α X₁ ω.2.2 * localWeight cfg α X₂ ω.2.2)) =
              (margOmegaWeight cfg X₁ v_d₁ v_u₁ ω * margOmegaWeight cfg X₂ v_d₂ v_u₂ ω /
                muComp cfg ω * (localWeight cfg α X₁ ω.2.2 * localWeight cfg α X₂ ω.2.2)) *
                (Bfn X₁ X₂) ^ t by ring]
          · have hw0 : margOmegaWeight cfg X₁ v_d₁ v_u₁ ω = 0 := by
              unfold margOmegaWeight PrunedHost.nuClass; simp [hX₁]
            simp [hw0]
        · simp only [eq_false hcond, ↓reduceIte, zero_mul]
          split_ifs
          · refine mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg
              (mul_nonneg (margOmegaWeight_nonneg cfg _ _ _ _)
                (margOmegaWeight_nonneg cfg _ _ _ _)) (le_of_lt hrho)))
              (mul_nonneg (le_of_lt (localWeight_pos cfg α _ _))
                (le_of_lt (localWeight_pos cfg α _ _)))) (mul_nonneg (by positivity)
              (Finset.sum_nonneg fun Y _ => ?_))
            split_ifs
            · exact div_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => cfg.H.transP_nonneg _ _)
                (Finset.prod_nonneg fun _ _ => cfg.H.transP_nonneg _ _))
                (Finset.prod_nonneg fun _ _ => cfg.H.nuClass_nonneg _ _)
            · exact le_rfl
          · exact le_rfl
      · simp only [hbig, ↓reduceIte]
        split_ifs
        · refine mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg
            (mul_nonneg (margOmegaWeight_nonneg cfg _ _ _ _)
              (margOmegaWeight_nonneg cfg _ _ _ _)) (le_of_lt hrho)))
            (mul_nonneg (le_of_lt (localWeight_pos cfg α _ _))
              (le_of_lt (localWeight_pos cfg α _ _)))) (mul_nonneg (by positivity)
            (Finset.sum_nonneg fun Y _ => ?_))
          split_ifs
          · exact div_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => cfg.H.transP_nonneg _ _)
              (Finset.prod_nonneg fun _ _ => cfg.H.transP_nonneg _ _))
              (Finset.prod_nonneg fun _ _ => cfg.H.nuClass_nonneg _ _)
          · exact le_rfl
        · exact le_rfl
    · -- `rho0 cfg ω = 0`: every `margOmegaWeight cfg X₁ v_d₁ v_u₁ ω = 0`, so LHS = 0!
      simp only [hrho, ↓reduceIte, mul_zero]
      refine le_of_eq (Finset.sum_eq_zero fun X₁ _ => Finset.sum_eq_zero fun X₂ _ =>
        Finset.sum_eq_zero fun v_d₁ _ => Finset.sum_eq_zero fun v_d₂ _ =>
          Finset.sum_eq_zero fun v_u₁ _ => Finset.sum_eq_zero fun v_u₂ _ => ?_)
      have hw0 : margOmegaWeight cfg X₁ v_d₁ v_u₁ ω = 0 := by
        by_contra hne
        have hw_pos : 0 < margOmegaWeight cfg X₁ v_d₁ v_u₁ ω :=
          lt_of_le_of_ne (margOmegaWeight_nonneg cfg _ _ _ _) (Ne.symm hne)
        exact hrho (rho0_pos_of_margOmegaWeight_pos cfg hw_pos).2.2.2
      dsimp only [D]
      simp [hw0]
  -- Combine `hstep_to_D`, `hholder`, `hD_sum_le_two`, `hpart1`, `hpart2`.
  have hDF_sum :
      ∑ idx : Idx, D idx * Fval idx ≤
        2 * ((4 * (q : ℝ)) / c_np2) ^ t +
          2 * (2 * cfg.H.c_hi ^ 3 / cfg.H.c_edge) ^ t *
            fullStepEnergyConst cfg.H q k_d k_u C_flow C_d C_e := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun idx : Idx => (CN idx.2.1 idx.2.2.1).card ≤ 4 * q) (fun idx => D idx * Fval idx)]
    exact add_le_add hpart1 hpart2
  have hD_pow : (∑ idx : Idx, D idx) ^ (1 - θ) ≤ (2 : ℝ) ^ (1 - θ) :=
    Real.rpow_le_rpow (Finset.sum_nonneg fun idx _ => hD_nn idx) hD_sum_le_two (by linarith)
  have hDF_pow :
      (∑ idx : Idx, D idx * Fval idx) ^ θ ≤
        (2 * ((4 * (q : ℝ)) / c_np2) ^ t +
          2 * (2 * cfg.H.c_hi ^ 3 / cfg.H.c_edge) ^ t *
            fullStepEnergyConst cfg.H q k_d k_u C_flow C_d C_e) ^ θ :=
    Real.rpow_le_rpow
      (Finset.sum_nonneg fun idx _ => mul_nonneg (hD_nn idx) (hF_nn idx))
      hDF_sum (le_of_lt hθ0)
  refine le_trans hstep_to_D ?_
  unfold energyBoundLtConst
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ∑ idx : Idx, D idx * (Fval idx) ^ θ
      ≤ (∑ idx : Idx, D idx) ^ (1 - θ) * (∑ idx : Idx, D idx * Fval idx) ^ θ := hholder
    _ ≤ (2 : ℝ) ^ (1 - θ) *
          (2 * ((4 * (q : ℝ)) / c_np2) ^ t +
            2 * (2 * cfg.H.c_hi ^ 3 / cfg.H.c_edge) ^ t *
              fullStepEnergyConst cfg.H q k_d k_u C_flow C_d C_e) ^ θ :=
        mul_le_mul hD_pow hDF_pow
          (Real.rpow_nonneg (Finset.sum_nonneg fun idx _ => mul_nonneg (hD_nn idx) (hF_nn idx)) _)
          (by positivity)

/-- Ambient paired weighted mass `A_0(obs)` on an arbitrary probability space `(Ω_amb, p)`
extending the Section 5 marginal experiment (`powers.tex`, §5.5, lines 970–978). -/
noncomputable def ambientPairedMass {Ω_amb : Type*} [Fintype Ω_amb]
    (cfg : ComparisonCfg n q r₀ m t k_d k_u) (p : Ω_amb → ℝ) (E₁ : Ω_amb → Prop)
    (X : Ω_amb → Fin n) (v_d : Ω_amb → Fin k_d → Fin n) (v_u : Ω_amb → Fin k_u → Fin n)
    (O : Ω_amb → ObsRec cfg) (α : ℝ) (J : Fin n → Fin n → Finset (Fin n))
    (obs : ObsRec cfg) : ℝ := by
  classical
  exact ∑ a₁ : Ω_amb, ∑ a₂ : Ω_amb,
    if E₁ a₁ ∧ E₁ a₂ ∧ O a₁ = obs ∧ O a₂ = obs ∧
        AllowedPairs cfg J (v_d a₁) (v_u a₁) (v_d a₂) (v_u a₂) obs.1 then
      p a₁ * p a₂ *
        ((localWeight cfg α (X a₁) obs.1.2.2) ^ ((m : ℝ) / (t : ℝ)) *
          (localWeight cfg α (X a₂) obs.1.2.2) ^ ((m : ℝ) / (t : ℝ)))
    else 0

/-- Ambient-to-marginal comparison: `A_0(obs) ≤ A_marg(obs)` whenever `E₁` enforces the local
branch tests `LocalGood` and the marginal of `(X, v_d, v_u, O)` is `margJointLaw cfg`. -/
lemma ambientPairedMass_le_margPairedMass {Ω_amb : Type*} [Fintype Ω_amb]
    (cfg : ComparisonCfg n q r₀ m t k_d k_u) {p : Ω_amb → ℝ} (hp : ∀ a, 0 ≤ p a)
    (E₁ : Ω_amb → Prop) (X : Ω_amb → Fin n) (v_d : Ω_amb → Fin k_d → Fin n)
    (v_u : Ω_amb → Fin k_u → Fin n) (O : Ω_amb → ObsRec cfg)
    (hmarg : marginal p (fun a => (X a, v_d a, v_u a, O a)) = margJointLaw cfg)
    (α : ℝ) (J : Fin n → Fin n → Finset (Fin n))
    (Good_d : ∀ i : Fin k_d, Fin n → Fin n → cfg.β_d i → Prop)
    (Good_u : ∀ i : Fin k_u, Fin n → Fin n → cfg.β_u i → Prop)
    (hlocal : ∀ a, E₁ a → LocalGood cfg Good_d Good_u (X a) (O a).1)
    (obs : ObsRec cfg) :
    ambientPairedMass cfg p E₁ X v_d v_u O α J obs ≤
      margPairedMass cfg α J Good_d Good_u obs := by
  classical
  unfold ambientPairedMass margPairedMass
  -- Partition `a₁` by `(X₁, v_d₁, v_u₁)` and `a₂` by `(X₂, v_d₂, v_u₂)`.
  have hpart :
      (∑ a₁ : Ω_amb, ∑ a₂ : Ω_amb,
        if E₁ a₁ ∧ E₁ a₂ ∧ O a₁ = obs ∧ O a₂ = obs ∧
            AllowedPairs cfg J (v_d a₁) (v_u a₁) (v_d a₂) (v_u a₂) obs.1 then
          p a₁ * p a₂ *
            ((localWeight cfg α (X a₁) obs.1.2.2) ^ ((m : ℝ) / (t : ℝ)) *
              (localWeight cfg α (X a₂) obs.1.2.2) ^ ((m : ℝ) / (t : ℝ)))
        else 0) =
      ∑ X₁ : Fin n, ∑ X₂ : Fin n,
        ∑ v_d₁ : Fin k_d → Fin n, ∑ v_d₂ : Fin k_d → Fin n,
        ∑ v_u₁ : Fin k_u → Fin n, ∑ v_u₂ : Fin k_u → Fin n,
          ∑ a₁ : Ω_amb, ∑ a₂ : Ω_amb,
            if (X a₁, v_d a₁, v_u a₁) = (X₁, v_d₁, v_u₁) ∧
                (X a₂, v_d a₂, v_u a₂) = (X₂, v_d₂, v_u₂) ∧
                E₁ a₁ ∧ E₁ a₂ ∧ O a₁ = obs ∧ O a₂ = obs ∧
                AllowedPairs cfg J v_d₁ v_u₁ v_d₂ v_u₂ obs.1 then
              p a₁ * p a₂ *
                ((localWeight cfg α X₁ obs.1.2.2) ^ ((m : ℝ) / (t : ℝ)) *
                  (localWeight cfg α X₂ obs.1.2.2) ^ ((m : ℝ) / (t : ℝ)))
            else 0 := by
    let g := fun (a₁ a₂ : Ω_amb) (X₁ X₂ : Fin n) (v_d₁ v_d₂ : Fin k_d → Fin n)
        (v_u₁ v_u₂ : Fin k_u → Fin n) =>
      if (X a₁, v_d a₁, v_u a₁) = (X₁, v_d₁, v_u₁) ∧
          (X a₂, v_d a₂, v_u a₂) = (X₂, v_d₂, v_u₂) ∧
          E₁ a₁ ∧ E₁ a₂ ∧ O a₁ = obs ∧ O a₂ = obs ∧
          AllowedPairs cfg J v_d₁ v_u₁ v_d₂ v_u₂ obs.1 then
        p a₁ * p a₂ *
          ((localWeight cfg α X₁ obs.1.2.2) ^ ((m : ℝ) / (t : ℝ)) *
            (localWeight cfg α X₂ obs.1.2.2) ^ ((m : ℝ) / (t : ℝ)))
      else 0
    have hinner : ∀ a₁ a₂ : Ω_amb,
        (if E₁ a₁ ∧ E₁ a₂ ∧ O a₁ = obs ∧ O a₂ = obs ∧
            AllowedPairs cfg J (v_d a₁) (v_u a₁) (v_d a₂) (v_u a₂) obs.1 then
          p a₁ * p a₂ *
            ((localWeight cfg α (X a₁) obs.1.2.2) ^ ((m : ℝ) / (t : ℝ)) *
              (localWeight cfg α (X a₂) obs.1.2.2) ^ ((m : ℝ) / (t : ℝ)))
        else 0) =
        ∑ X₁ : Fin n, ∑ X₂ : Fin n, ∑ v_d₁ : Fin k_d → Fin n, ∑ v_d₂ : Fin k_d → Fin n,
          ∑ v_u₁ : Fin k_u → Fin n, ∑ v_u₂ : Fin k_u → Fin n, g a₁ a₂ X₁ X₂ v_d₁ v_d₂ v_u₁ v_u₂ := by
      intro a₁ a₂
      have h1 : ∀ X₁ X₂ v_d₁ v_d₂ v_u₁,
          (∑ v_u₂ : Fin k_u → Fin n, g a₁ a₂ X₁ X₂ v_d₁ v_d₂ v_u₁ v_u₂) =
          g a₁ a₂ X₁ X₂ v_d₁ v_d₂ v_u₁ (v_u a₂) := by
        intro X₁ X₂ v_d₁ v_d₂ v_u₁
        rw [Finset.sum_eq_single (v_u a₂)]
        · intro w _ hne; dsimp only [g]
          have : ¬((X a₂, v_d a₂, v_u a₂) = (X₂, v_d₂, w)) := fun h =>
            hne (Prod.mk.inj (Prod.mk.inj h).2).2.symm
          simp [this]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      have h2 : ∀ X₁ X₂ v_d₁ v_d₂,
          (∑ v_u₁ : Fin k_u → Fin n, g a₁ a₂ X₁ X₂ v_d₁ v_d₂ v_u₁ (v_u a₂)) =
          g a₁ a₂ X₁ X₂ v_d₁ v_d₂ (v_u a₁) (v_u a₂) := by
        intro X₁ X₂ v_d₁ v_d₂
        rw [Finset.sum_eq_single (v_u a₁)]
        · intro w _ hne; dsimp only [g]
          have : ¬((X a₁, v_d a₁, v_u a₁) = (X₁, v_d₁, w)) := fun h =>
            hne (Prod.mk.inj (Prod.mk.inj h).2).2.symm
          simp [this]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      have h3 : ∀ X₁ X₂ v_d₁,
          (∑ v_d₂ : Fin k_d → Fin n, g a₁ a₂ X₁ X₂ v_d₁ v_d₂ (v_u a₁) (v_u a₂)) =
          g a₁ a₂ X₁ X₂ v_d₁ (v_d a₂) (v_u a₁) (v_u a₂) := by
        intro X₁ X₂ v_d₁
        rw [Finset.sum_eq_single (v_d a₂)]
        · intro w _ hne; dsimp only [g]
          have : ¬((X a₂, v_d a₂, v_u a₂) = (X₂, w, v_u a₂)) := fun h =>
            hne (Prod.mk.inj (Prod.mk.inj h).2).1.symm
          simp [this]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      have h4 : ∀ X₁ X₂,
          (∑ v_d₁ : Fin k_d → Fin n, g a₁ a₂ X₁ X₂ v_d₁ (v_d a₂) (v_u a₁) (v_u a₂)) =
          g a₁ a₂ X₁ X₂ (v_d a₁) (v_d a₂) (v_u a₁) (v_u a₂) := by
        intro X₁ X₂
        rw [Finset.sum_eq_single (v_d a₁)]
        · intro w _ hne; dsimp only [g]
          have : ¬((X a₁, v_d a₁, v_u a₁) = (X₁, w, v_u a₁)) := fun h =>
            hne (Prod.mk.inj (Prod.mk.inj h).2).1.symm
          simp [this]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      have h5 : ∀ X₁,
          (∑ X₂ : Fin n, g a₁ a₂ X₁ X₂ (v_d a₁) (v_d a₂) (v_u a₁) (v_u a₂)) =
          g a₁ a₂ X₁ (X a₂) (v_d a₁) (v_d a₂) (v_u a₁) (v_u a₂) := by
        intro X₁
        rw [Finset.sum_eq_single (X a₂)]
        · intro w _ hne; dsimp only [g]
          have : ¬((X a₂, v_d a₂, v_u a₂) = (w, v_d a₂, v_u a₂)) := fun h =>
            hne (Prod.mk.inj h).1.symm
          simp [this]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      have h6 :
          (∑ X₁ : Fin n, g a₁ a₂ X₁ (X a₂) (v_d a₁) (v_d a₂) (v_u a₁) (v_u a₂)) =
          g a₁ a₂ (X a₁) (X a₂) (v_d a₁) (v_d a₂) (v_u a₁) (v_u a₂) := by
        rw [Finset.sum_eq_single (X a₁)]
        · intro w _ hne; dsimp only [g]
          have : ¬((X a₁, v_d a₁, v_u a₁) = (w, v_d a₁, v_u a₁)) := fun h =>
            hne (Prod.mk.inj h).1.symm
          simp [this]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      simp_rw [h1, h2, h3, h4, h5, h6]
      dsimp only [g]
      simp
    simp_rw [hinner]
    -- Swap `(a₁, a₂)` inside `(X₁, X₂, v_d₁, v_d₂, v_u₁, v_u₂)`.
    let T := Fin n × Fin n × (Fin k_d → Fin n) × (Fin k_d → Fin n) ×
      (Fin k_u → Fin n) × (Fin k_u → Fin n)
    have hswap :
        (∑ a₁ : Ω_amb, ∑ a₂ : Ω_amb, ∑ t : T,
          g a₁ a₂ t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2) =
        ∑ t : T, ∑ a₁ : Ω_amb, ∑ a₂ : Ω_amb,
          g a₁ a₂ t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2 := by
      rw [← Fintype.sum_prod_type (fun p : Ω_amb × Ω_amb => ∑ t : T,
        g p.1 p.2 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2), Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => Fintype.sum_prod_type (fun p : Ω_amb × Ω_amb =>
        g p.1 p.2 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2)
    dsimp only [T] at hswap
    simp_rw [Fintype.sum_prod_type] at hswap
    exact hswap
  refine le_trans (le_of_eq (by
    refine Eq.trans ?_ hpart
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by congr 1)) ?_
  refine Finset.sum_le_sum fun X₁ _ => Finset.sum_le_sum fun X₂ _ =>
    Finset.sum_le_sum fun v_d₁ _ => Finset.sum_le_sum fun v_d₂ _ =>
      Finset.sum_le_sum fun v_u₁ _ => Finset.sum_le_sum fun v_u₂ _ => ?_
  by_cases hcond : LocalGood cfg Good_d Good_u X₁ obs.1 ∧ LocalGood cfg Good_d Good_u X₂ obs.1 ∧
      AllowedPairs cfg J v_d₁ v_u₁ v_d₂ v_u₂ obs.1
  · simp only [eq_true hcond, ↓reduceIte]
    have hfactor :
        (∑ a₁ : Ω_amb, ∑ a₂ : Ω_amb,
          if (X a₁, v_d a₁, v_u a₁) = (X₁, v_d₁, v_u₁) ∧
              (X a₂, v_d a₂, v_u a₂) = (X₂, v_d₂, v_u₂) ∧
              E₁ a₁ ∧ E₁ a₂ ∧ O a₁ = obs ∧ O a₂ = obs ∧
              AllowedPairs cfg J v_d₁ v_u₁ v_d₂ v_u₂ obs.1 then
            p a₁ * p a₂ *
              ((localWeight cfg α X₁ obs.1.2.2) ^ ((m : ℝ) / (t : ℝ)) *
                (localWeight cfg α X₂ obs.1.2.2) ^ ((m : ℝ) / (t : ℝ)))
          else 0) ≤
        (marginal p (fun a => (X a, v_d a, v_u a, O a)) (X₁, v_d₁, v_u₁, obs) *
          (localWeight cfg α X₁ obs.1.2.2) ^ ((m : ℝ) / (t : ℝ))) *
        (marginal p (fun a => (X a, v_d a, v_u a, O a)) (X₂, v_d₂, v_u₂, obs) *
          (localWeight cfg α X₂ obs.1.2.2) ^ ((m : ℝ) / (t : ℝ))) := by
      have hle :
          (∑ a₁ : Ω_amb, ∑ a₂ : Ω_amb,
            if (X a₁, v_d a₁, v_u a₁) = (X₁, v_d₁, v_u₁) ∧
                (X a₂, v_d a₂, v_u a₂) = (X₂, v_d₂, v_u₂) ∧
                E₁ a₁ ∧ E₁ a₂ ∧ O a₁ = obs ∧ O a₂ = obs ∧
                AllowedPairs cfg J v_d₁ v_u₁ v_d₂ v_u₂ obs.1 then
              p a₁ * p a₂ *
                ((localWeight cfg α X₁ obs.1.2.2) ^ ((m : ℝ) / (t : ℝ)) *
                  (localWeight cfg α X₂ obs.1.2.2) ^ ((m : ℝ) / (t : ℝ)))
            else 0) ≤
          ∑ a₁ : Ω_amb, ∑ a₂ : Ω_amb,
            (if (X a₁, v_d a₁, v_u a₁, O a₁) = (X₁, v_d₁, v_u₁, obs) then p a₁ else 0) *
            (if (X a₂, v_d a₂, v_u a₂, O a₂) = (X₂, v_d₂, v_u₂, obs) then p a₂ else 0) *
            ((localWeight cfg α X₁ obs.1.2.2) ^ ((m : ℝ) / (t : ℝ)) *
              (localWeight cfg α X₂ obs.1.2.2) ^ ((m : ℝ) / (t : ℝ))) := by
        refine Finset.sum_le_sum fun a₁ _ => Finset.sum_le_sum fun a₂ _ => ?_
        have hZ_nn :
            0 ≤ (localWeight cfg α X₁ obs.1.2.2) ^ ((m : ℝ) / (t : ℝ)) *
              (localWeight cfg α X₂ obs.1.2.2) ^ ((m : ℝ) / (t : ℝ)) :=
          mul_nonneg (Real.rpow_nonneg (le_of_lt (localWeight_pos cfg α _ _)) _)
            (Real.rpow_nonneg (le_of_lt (localWeight_pos cfg α _ _)) _)
        by_cases h : (X a₁, v_d a₁, v_u a₁) = (X₁, v_d₁, v_u₁) ∧
            (X a₂, v_d a₂, v_u a₂) = (X₂, v_d₂, v_u₂) ∧
            E₁ a₁ ∧ E₁ a₂ ∧ O a₁ = obs ∧ O a₂ = obs ∧
            AllowedPairs cfg J v_d₁ v_u₁ v_d₂ v_u₂ obs.1
        · have h1' : (X a₁, v_d a₁, v_u a₁, O a₁) = (X₁, v_d₁, v_u₁, obs) := by
            rcases Prod.mk.inj h.1 with ⟨hx, hvu⟩
            rcases Prod.mk.inj hvu with ⟨hvd, hvu'⟩
            simp [hx, hvd, hvu', h.2.2.2.2.1]
          have h2' : (X a₂, v_d a₂, v_u a₂, O a₂) = (X₂, v_d₂, v_u₂, obs) := by
            rcases Prod.mk.inj h.2.1 with ⟨hx, hvu⟩
            rcases Prod.mk.inj hvu with ⟨hvd, hvu'⟩
            simp [hx, hvd, hvu', h.2.2.2.2.2.1]
          simp only [eq_true h, eq_true h1', eq_true h2', ↓reduceIte, le_rfl]
        · simp only [eq_false h, ↓reduceIte]
          refine mul_nonneg (mul_nonneg ?_ ?_) hZ_nn
          · split_ifs <;> [exact hp a₁; exact le_rfl]
          · split_ifs <;> [exact hp a₂; exact le_rfl]
      refine le_trans hle (le_of_eq ?_)
      have hmarg_eq1 :
          (∑ a₁ : Ω_amb, if (X a₁, v_d a₁, v_u a₁, O a₁) = (X₁, v_d₁, v_u₁, obs) then p a₁ else 0) =
            marginal p (fun a => (X a, v_d a, v_u a, O a)) (X₁, v_d₁, v_u₁, obs) := by
        unfold marginal; exact Finset.sum_congr rfl fun _ _ => by congr 1
      have hmarg_eq2 :
          (∑ a₂ : Ω_amb, if (X a₂, v_d a₂, v_u a₂, O a₂) = (X₂, v_d₂, v_u₂, obs) then p a₂ else 0) =
            marginal p (fun a => (X a, v_d a, v_u a, O a)) (X₂, v_d₂, v_u₂, obs) := by
        unfold marginal; exact Finset.sum_congr rfl fun _ _ => by congr 1
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
      rw [← Finset.sum_mul, hmarg_eq1, hmarg_eq2]
      ring
    rwa [hmarg] at hfactor
  · simp only [eq_false hcond, ↓reduceIte]
    refine le_of_eq (Finset.sum_eq_zero fun a₁ _ => Finset.sum_eq_zero fun a₂ _ => ?_)
    have hneg : ¬((X a₁, v_d a₁, v_u a₁) = (X₁, v_d₁, v_u₁) ∧
        (X a₂, v_d a₂, v_u a₂) = (X₂, v_d₂, v_u₂) ∧
        E₁ a₁ ∧ E₁ a₂ ∧ O a₁ = obs ∧ O a₂ = obs ∧
        AllowedPairs cfg J v_d₁ v_u₁ v_d₂ v_u₂ obs.1) := by
      rintro ⟨h1, h2, hE1, hE2, ho1, ho2, hall⟩
      apply hcond
      have hX1 : X a₁ = X₁ := (Prod.mk.inj h1).1
      have hX2 : X a₂ = X₂ := (Prod.mk.inj h2).1
      refine ⟨?_, ?_, hall⟩
      · have hl := hlocal a₁ hE1; rwa [hX1, ho1] at hl
      · have hl := hlocal a₂ hE2; rwa [hX2, ho2] at hl
    simp only [eq_false hneg, ↓reduceIte]

end CombiningBranches

/-! ## §5.6 Returning to the Unrestricted Law (`eq:quantile` → Lemma 7 `lemma_comparison`) -/

section ReturningToUnrestricted

variable {n q r₀ m t k_d k_u : ℕ}

/-- Unrestricted marginal of `O` under an ambient law whose joint marginal is `margJointLaw`. -/
lemma marginal_O_eq_sigmaObs {Ω_amb : Type*} [Fintype Ω_amb]
    (cfg : ComparisonCfg n q r₀ m t k_d k_u)
    {p : Ω_amb → ℝ}
    (X : Ω_amb → Fin n) (v_d : Ω_amb → Fin k_d → Fin n) (v_u : Ω_amb → Fin k_u → Fin n)
    (O : Ω_amb → ObsRec cfg)
    (hmarg : marginal p (fun a => (X a, v_d a, v_u a, O a)) = margJointLaw cfg)
    (obs : ObsRec cfg) :
    marginal p O obs = sigmaObs cfg obs := by
  classical
  have hcomp := marginal_comp_eq_sum p (fun a => (X a, v_d a, v_u a, O a))
    (fun st : MargState cfg => st.2.2.2) obs
  dsimp only at hcomp
  rw [hcomp, hmarg]
  unfold sigmaObs
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun vd _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun vu _ => ?_
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Single downward-branch marginal `(X, v_d i, g_i, o_i)` under an ambient law with joint
marginal `margJointLaw`. -/
lemma marginal_down_branch_eq {Ω_amb : Type*} [Fintype Ω_amb]
    (cfg : ComparisonCfg n q r₀ m t k_d k_u)
    {p : Ω_amb → ℝ}
    (X : Ω_amb → Fin n) (v_d : Ω_amb → Fin k_d → Fin n) (v_u : Ω_amb → Fin k_u → Fin n)
    (O : Ω_amb → ObsRec cfg)
    (hmarg : marginal p (fun a => (X a, v_d a, v_u a, O a)) = margJointLaw cfg)
    (i₀ : Fin k_d) :
    marginal p (fun a => (X a, v_d a i₀, ((O a).1.2.1 i₀).1, ((O a).1.2.1 i₀).2)) =
      branchJointLaw cfg.H (!cfg.b_X) (cfg.L_d i₀) := by
  classical
  funext ⟨x, v, g, o⟩
  have hcomp := marginal_comp_eq_sum p (fun a => (X a, v_d a, v_u a, O a))
    (fun st : MargState cfg =>
      (st.1, st.2.1 i₀, (st.2.2.2.1.2.1 i₀).1, (st.2.2.2.1.2.1 i₀).2)) (x, v, g, o)
  dsimp only at hcomp
  rw [hcomp, hmarg]
  rw [← margJointLaw_marginal_down cfg i₀ x v g o]
  unfold marginal
  exact Finset.sum_congr rfl fun _ _ => by congr 1

/-- Single upward-branch marginal `(X, v_u i, g_i, o_i)` under an ambient law with joint
marginal `margJointLaw`. -/
lemma marginal_up_branch_eq {Ω_amb : Type*} [Fintype Ω_amb]
    (cfg : ComparisonCfg n q r₀ m t k_d k_u)
    {p : Ω_amb → ℝ}
    (X : Ω_amb → Fin n) (v_d : Ω_amb → Fin k_d → Fin n) (v_u : Ω_amb → Fin k_u → Fin n)
    (O : Ω_amb → ObsRec cfg)
    (hmarg : marginal p (fun a => (X a, v_d a, v_u a, O a)) = margJointLaw cfg)
    (i₀ : Fin k_u) :
    marginal p (fun a => (X a, v_u a i₀, ((O a).1.2.2 i₀).1, ((O a).1.2.2 i₀).2)) =
      branchJointLaw cfg.H (!cfg.b_X) (cfg.L_u i₀) := by
  classical
  funext ⟨x, v, g, o⟩
  have hcomp := marginal_comp_eq_sum p (fun a => (X a, v_d a, v_u a, O a))
    (fun st : MargState cfg =>
      (st.1, st.2.2.1 i₀, (st.2.2.2.1.2.2 i₀).1, (st.2.2.2.1.2.2 i₀).2)) (x, v, g, o)
  dsimp only at hcomp
  rw [hcomp, hmarg]
  rw [← margJointLaw_marginal_up cfg i₀ x v g o]
  unfold marginal
  exact Finset.sum_congr rfl fun _ _ => by congr 1

/-- Core §5.6 lower bound on the paired weighted mass `A_0(obs)` at any good observation record
(`powers.tex`, lines 1044–1052):
when `Pr(E₁, τ ≤ s₀ | O = obs) ≥ δ` and every branch's maximum conditional atom on `E₁` given
`O = obs` is at most `α_br` with `(k_d + k_u) * (2 q + 1) * α_br ≤ δ^2 / 2`, we have
`1 ≤ s₀` and `A_0(obs) ≥ c_Z^2 * (δ^2 / 2) * σ(obs)^2 / s₀^κ`. -/
lemma ambientPairedMass_ge_of_goodObs {Ω_amb : Type*} [Fintype Ω_amb]
    (cfg : ComparisonCfg n q r₀ m t k_d k_u)
    {p : Ω_amb → ℝ} (hp : ∀ a, 0 ≤ p a)
    (E₁ : Ω_amb → Prop)
    (X : Ω_amb → Fin n) (v_d : Ω_amb → Fin k_d → Fin n) (v_u : Ω_amb → Fin k_u → Fin n)
    (O : Ω_amb → ObsRec cfg) (tau : Ω_amb → ℝ)
    {α δ α_br s₀ : ℝ} (hα : 0 ≤ α) (hδ : 0 < δ) (hα_br : 0 ≤ α_br)
    (J : Fin n → Fin n → Finset (Fin n)) (hJ_card : ∀ v g, (J v g).card ≤ 2 * q)
    (obs : ObsRec cfg)
    (hΔX : ∀ a, E₁ a → cfg.S.DeltaScore (X a) ≤ tau a)
    (hΔu : ∀ a, E₁ a → ∀ i : Fin k_u, cfg.S.DeltaScore ((O a).1.2.2 i).1 ≤ tau a)
    (hs₀_att : ∃ a, E₁ a ∧ O a = obs ∧ tau a = s₀)
    (hs₀_q : δ ≤ condProb p (fun a => E₁ a ∧ tau a ≤ s₀) O obs)
    (hatom_d : ∀ i : Fin k_d, maxCondAtom p E₁ (fun a => v_d a i) O obs ≤ α_br)
    (hatom_u : ∀ i : Fin k_u, maxCondAtom p E₁ (fun a => v_u a i) O obs ≤ α_br)
    (hsmall : ((k_d : ℝ) + (k_u : ℝ)) * (((2 * q + 1 : ℕ) : ℝ) * α_br) ≤ δ ^ 2 / 2) :
    1 ≤ s₀ ∧
      ((2 : ℝ) ^ (-(((m : ℝ) / (t : ℝ)) * (α * (k_d : ℝ) / 2)))) ^ 2 * (δ ^ 2 / 2) *
        (marginal p O obs ^ 2 / s₀ ^ (comparisonKappa q α m t k_d k_u)) ≤
      ambientPairedMass cfg p E₁ X v_d v_u O α J obs := by
  classical
  -- Step 1: `1 ≤ s₀` because `1 ≤ Δ(X) ≤ τ = s₀` at the attaining witness.
  rcases hs₀_att with ⟨a₀, hE₁_0, _, hτ0⟩
  have hs₀_ge1 : 1 ≤ s₀ := by
    calc (1 : ℝ) ≤ cfg.S.DeltaScore (X a₀) := cfg.S.one_le_DeltaScore (X a₀)
      _ ≤ tau a₀ := hΔX a₀ hE₁_0
      _ = s₀ := hτ0
  have hs₀_pos : 0 < s₀ := lt_of_lt_of_le zero_lt_one hs₀_ge1
  refine ⟨hs₀_ge1, ?_⟩
  set c_Z : ℝ := (2 : ℝ) ^ (-(((m : ℝ) / (t : ℝ)) * (α * (k_d : ℝ) / 2)))
  set κ : ℝ := comparisonKappa q α m t k_d k_u
  set σ : ℝ := marginal p O obs
  have hσ_nn : 0 ≤ σ := marginal_nonneg hp O obs
  have hcZ_pos : 0 < c_Z := Real.rpow_pos_of_pos (by norm_num) _
  -- Step 2: define the restricted event `F a := E₁ a ∧ O a = obs ∧ tau a ≤ s₀`.
  let F : Ω_amb → Prop := fun a => E₁ a ∧ O a = obs ∧ tau a ≤ s₀
  have hprobF_ge : δ * σ ≤ prob p F := by
    have hmul := marginal_mul_condProb hp (fun a => E₁ a ∧ tau a ≤ s₀) O obs
    have heq : prob p (fun a => (E₁ a ∧ tau a ≤ s₀) ∧ O a = obs) = prob p F :=
      prob_congr (fun _ => rfl) fun a => by dsimp only [F]; tauto
    rw [heq] at hmul
    calc δ * σ = σ * δ := mul_comm _ _
      _ ≤ σ * condProb p (fun a => E₁ a ∧ tau a ≤ s₀) O obs :=
          mul_le_mul_of_nonneg_left hs₀_q hσ_nn
      _ = prob p F := hmul
  have hprobF_le : prob p F ≤ σ := by
    rw [show σ = prob p (fun a => O a = obs) from marginal_eq_prob p O obs]
    exact prob_mono hp fun _ h => h.2.1
  -- Step 3: pointwise lower bound on the weight product on `F a₁ ∧ F a₂ ∧ AllowedPairs`.
  have hwt_pair : ∀ a₁ a₂ : Ω_amb, F a₁ → F a₂ →
      c_Z ^ 2 / s₀ ^ κ ≤
        (localWeight cfg α (X a₁) obs.1.2.2) ^ ((m : ℝ) / (t : ℝ)) *
        (localWeight cfg α (X a₂) obs.1.2.2) ^ ((m : ℝ) / (t : ℝ)) := by
    intro a₁ a₂ hF1 hF2
    have h1 : c_Z * s₀ ^ (-(κ / 2)) ≤
        (localWeight cfg α (X a₁) obs.1.2.2) ^ ((m : ℝ) / (t : ℝ)) := by
      refine localWeight_rpow_ge_of_tau cfg hα hs₀_ge1
        (le_trans (hΔX a₁ hF1.1) hF1.2.2) (fun i => ?_)
      have h := hΔu a₁ hF1.1 i
      rw [hF1.2.1] at h
      exact le_trans h hF1.2.2
    have h2 : c_Z * s₀ ^ (-(κ / 2)) ≤
        (localWeight cfg α (X a₂) obs.1.2.2) ^ ((m : ℝ) / (t : ℝ)) := by
      refine localWeight_rpow_ge_of_tau cfg hα hs₀_ge1
        (le_trans (hΔX a₂ hF2.1) hF2.2.2) (fun i => ?_)
      have h := hΔu a₂ hF2.1 i
      rw [hF2.2.1] at h
      exact le_trans h hF2.2.2
    have hprod := mul_le_mul h1 h2 (by positivity)
      (Real.rpow_nonneg (le_of_lt (localWeight_pos cfg α _ _)) _)
    have hlhs : (c_Z * s₀ ^ (-(κ / 2))) * (c_Z * s₀ ^ (-(κ / 2))) = c_Z ^ 2 / s₀ ^ κ := by
      have hexp : s₀ ^ (-(κ / 2)) * s₀ ^ (-(κ / 2)) = (s₀ ^ κ)⁻¹ := by
        rw [← Real.rpow_add hs₀_pos, ← Real.rpow_neg (le_of_lt hs₀_pos)]
        congr 1; ring
      calc (c_Z * s₀ ^ (-(κ / 2))) * (c_Z * s₀ ^ (-(κ / 2)))
          = c_Z ^ 2 * (s₀ ^ (-(κ / 2)) * s₀ ^ (-(κ / 2))) := by ring
        _ = c_Z ^ 2 * (s₀ ^ κ)⁻¹ := by rw [hexp]
        _ = c_Z ^ 2 / s₀ ^ κ := (div_eq_mul_inv _ _).symm
    rwa [hlhs] at hprod
  -- Step 4: lower-bound `ambientPairedMass` by `(c_Z^2 / s₀^κ) * M_ok`.
  let M_ok : ℝ := ∑ a₁ : Ω_amb, ∑ a₂ : Ω_amb,
    if F a₁ ∧ F a₂ ∧ AllowedPairs cfg J (v_d a₁) (v_u a₁) (v_d a₂) (v_u a₂) obs.1 then
      p a₁ * p a₂
    else 0
  have hA0_ge : (c_Z ^ 2 / s₀ ^ κ) * M_ok ≤ ambientPairedMass cfg p E₁ X v_d v_u O α J obs := by
    unfold ambientPairedMass
    dsimp only [M_ok]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a₂ _ => ?_
    by_cases hFok : F a₁ ∧ F a₂ ∧ AllowedPairs cfg J (v_d a₁) (v_u a₁) (v_d a₂) (v_u a₂) obs.1
    · have hEok : E₁ a₁ ∧ E₁ a₂ ∧ O a₁ = obs ∧ O a₂ = obs ∧
          AllowedPairs cfg J (v_d a₁) (v_u a₁) (v_d a₂) (v_u a₂) obs.1 :=
        ⟨hFok.1.1, hFok.2.1.1, hFok.1.2.1, hFok.2.1.2.1, hFok.2.2⟩
      simp only [eq_true hFok, eq_true hEok, ↓reduceIte]
      have hmul := mul_le_mul_of_nonneg_left (hwt_pair a₁ a₂ hFok.1 hFok.2.1)
        (mul_nonneg (hp a₁) (hp a₂))
      linarith
    · simp only [eq_false hFok, ↓reduceIte, mul_zero]
      split_ifs
      · exact mul_nonneg (mul_nonneg (hp a₁) (hp a₂))
          (mul_nonneg (Real.rpow_nonneg (le_of_lt (localWeight_pos cfg α _ _)) _)
            (Real.rpow_nonneg (le_of_lt (localWeight_pos cfg α _ _)) _))
      · exact le_rfl
  -- Step 5: lower-bound `M_ok` via `M_ok = (prob p F)^2 - M_bad` and the branch atom union bound.
  let M_bad : ℝ := ∑ a₁ : Ω_amb, ∑ a₂ : Ω_amb,
    if F a₁ ∧ F a₂ ∧ ¬AllowedPairs cfg J (v_d a₁) (v_u a₁) (v_d a₂) (v_u a₂) obs.1 then
      p a₁ * p a₂
    else 0
  have hM_split : M_ok + M_bad = (prob p F) ^ 2 := by
    dsimp only [M_ok, M_bad]
    rw [← Finset.sum_add_distrib]
    have hadd :
        (∑ a₁ : Ω_amb,
          ((∑ a₂ : Ω_amb,
              if F a₁ ∧ F a₂ ∧ AllowedPairs cfg J (v_d a₁) (v_u a₁) (v_d a₂) (v_u a₂) obs.1 then
                p a₁ * p a₂ else 0) +
           (∑ a₂ : Ω_amb,
              if F a₁ ∧ F a₂ ∧ ¬AllowedPairs cfg J (v_d a₁) (v_u a₁) (v_d a₂) (v_u a₂) obs.1 then
                p a₁ * p a₂ else 0))) =
        ∑ a₁ : Ω_amb, (if F a₁ then p a₁ else 0) * ∑ a₂ : Ω_amb, (if F a₂ then p a₂ else 0) := by
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      by_cases h1 : F a₁
      · by_cases h2 : F a₂
        · by_cases ha : AllowedPairs cfg J (v_d a₁) (v_u a₁) (v_d a₂) (v_u a₂) obs.1
          · simp only [eq_true (And.intro h1 (And.intro h2 ha)),
              eq_false (show ¬(F a₁ ∧ F a₂ ∧ ¬AllowedPairs cfg J (v_d a₁) (v_u a₁) (v_d a₂) (v_u a₂) obs.1)
                from fun h => h.2.2 ha), ↓reduceIte, add_zero]
            simp only [eq_true h1, eq_true h2, ↓reduceIte]
          · simp only [
              eq_false (show ¬(F a₁ ∧ F a₂ ∧ AllowedPairs cfg J (v_d a₁) (v_u a₁) (v_d a₂) (v_u a₂) obs.1)
                from fun h => ha h.2.2),
              eq_true (And.intro h1 (And.intro h2 ha)), ↓reduceIte, zero_add]
            simp only [eq_true h1, eq_true h2, ↓reduceIte]
        · have hn1 : ¬(F a₁ ∧ F a₂ ∧ AllowedPairs cfg J (v_d a₁) (v_u a₁) (v_d a₂) (v_u a₂) obs.1) :=
            fun h => h2 h.2.1
          have hn2 : ¬(F a₁ ∧ F a₂ ∧ ¬AllowedPairs cfg J (v_d a₁) (v_u a₁) (v_d a₂) (v_u a₂) obs.1) :=
            fun h => h2 h.2.1
          simp only [eq_false hn1, eq_false hn2, ↓reduceIte, add_zero]
          simp only [eq_false h2, ↓reduceIte, mul_zero]
      · have hn1 : ¬(F a₁ ∧ F a₂ ∧ AllowedPairs cfg J (v_d a₁) (v_u a₁) (v_d a₂) (v_u a₂) obs.1) :=
          fun h => h1 h.1
        have hn2 : ¬(F a₁ ∧ F a₂ ∧ ¬AllowedPairs cfg J (v_d a₁) (v_u a₁) (v_d a₂) (v_u a₂) obs.1) :=
          fun h => h1 h.1
        simp only [eq_false hn1, eq_false hn2, ↓reduceIte, add_zero]
        simp only [eq_false h1, ↓reduceIte, zero_mul]
    rw [hadd, ← Finset.sum_mul, sq]
    have hF_eq : (∑ a : Ω_amb, if F a then p a else 0) = prob p F := by
      unfold prob; exact Finset.sum_congr rfl fun _ _ => by congr 1
    rw [hF_eq]
  -- Helper: union bound over any bounded excluded set `S` on one coordinate `V`.
  have hbad_coord : ∀ (V : Ω_amb → Fin n) (S : Finset (Fin n)),
      S.card ≤ 2 * q + 1 → maxCondAtom p E₁ V O obs ≤ α_br →
      prob p (fun a₂ => F a₂ ∧ V a₂ ∈ S) ≤ (((2 * q + 1 : ℕ) : ℝ) * α_br) * σ := by
    intro V S hScard hmax
    have hrew : prob p (fun a₂ => F a₂ ∧ V a₂ ∈ S) =
        prob p (fun a₂ => ∃ z ∈ S, F a₂ ∧ V a₂ = z) :=
      prob_congr (fun _ => rfl) fun a₂ => ⟨fun ⟨hF, hS⟩ => ⟨V a₂, hS, hF, rfl⟩,
        fun ⟨z, hz, hF, hVz⟩ => ⟨hF, hVz ▸ hz⟩⟩
    rw [hrew]
    calc prob p (fun a₂ => ∃ z ∈ S, F a₂ ∧ V a₂ = z)
        ≤ ∑ z ∈ S, prob p (fun a₂ => F a₂ ∧ V a₂ = z) := prob_exists_finset_le hp S _
      _ ≤ ∑ z ∈ S, (σ * α_br) := by
          refine Finset.sum_le_sum fun z _ => ?_
          have hle1 : prob p (fun a₂ => F a₂ ∧ V a₂ = z) ≤
              prob p (fun a₂ => (E₁ a₂ ∧ V a₂ = z) ∧ O a₂ = obs) :=
            prob_mono hp fun a₂ ⟨hF, hVz⟩ => ⟨⟨hF.1, hVz⟩, hF.2.1⟩
          have hmul := marginal_mul_condProb hp (fun a₂ => E₁ a₂ ∧ V a₂ = z) O obs
          have hatom : condProb p (fun a₂ => E₁ a₂ ∧ V a₂ = z) O obs ≤ α_br :=
            le_trans (condAtom_le_maxCondAtom p E₁ V O obs z) hmax
          calc prob p (fun a₂ => F a₂ ∧ V a₂ = z)
              ≤ σ * condProb p (fun a₂ => E₁ a₂ ∧ V a₂ = z) O obs := by rw [hmul]; exact hle1
            _ ≤ σ * α_br := mul_le_mul_of_nonneg_left hatom hσ_nn
      _ = (S.card : ℝ) * (σ * α_br) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 * q + 1 : ℕ) : ℝ) * (σ * α_br) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hScard) (mul_nonneg hσ_nn hα_br)
      _ = (((2 * q + 1 : ℕ) : ℝ) * α_br) * σ := by ring
  -- Inner bound on `a₂` for fixed `a₁`.
  have hbad_inner : ∀ a₁ : Ω_amb,
      prob p (fun a₂ => F a₂ ∧ ¬AllowedPairs cfg J (v_d a₁) (v_u a₁) (v_d a₂) (v_u a₂) obs.1) ≤
        (δ ^ 2 / 2) * σ := by
    intro a₁
    have hsub :
        prob p (fun a₂ => F a₂ ∧ ¬AllowedPairs cfg J (v_d a₁) (v_u a₁) (v_d a₂) (v_u a₂) obs.1) ≤
        prob p (fun a₂ =>
          (∃ i ∈ (Finset.univ : Finset (Fin k_d)),
              F a₂ ∧ v_d a₂ i ∈ insert (v_d a₁ i) (J (v_d a₁ i) (obs.1.2.1 i).1)) ∨
          (∃ i ∈ (Finset.univ : Finset (Fin k_u)),
              F a₂ ∧ v_u a₂ i ∈ insert (v_u a₁ i) (J (v_u a₁ i) (obs.1.2.2 i).1))) := by
      refine prob_mono hp fun a₂ ⟨hF2, hnot⟩ => ?_
      unfold AllowedPairs at hnot
      rw [not_and_or] at hnot
      rcases hnot with hd | hu
      · left
        push Not at hd
        rcases hd with ⟨i, hi⟩
        refine ⟨i, Finset.mem_univ i, hF2, ?_⟩
        rw [Finset.mem_insert]
        by_cases heq : v_d a₂ i = v_d a₁ i
        · exact Or.inl heq
        · exact Or.inr (hi heq)
      · right
        push Not at hu
        rcases hu with ⟨i, hi⟩
        refine ⟨i, Finset.mem_univ i, hF2, ?_⟩
        rw [Finset.mem_insert]
        by_cases heq : v_u a₂ i = v_u a₁ i
        · exact Or.inl heq
        · exact Or.inr (hi heq)
    have hd_sum :
        prob p (fun a₂ => ∃ i ∈ (Finset.univ : Finset (Fin k_d)),
            F a₂ ∧ v_d a₂ i ∈ insert (v_d a₁ i) (J (v_d a₁ i) (obs.1.2.1 i).1)) ≤
        (k_d : ℝ) * ((((2 * q + 1 : ℕ) : ℝ) * α_br) * σ) := by
      calc prob p (fun a₂ => ∃ i ∈ (Finset.univ : Finset (Fin k_d)),
              F a₂ ∧ v_d a₂ i ∈ insert (v_d a₁ i) (J (v_d a₁ i) (obs.1.2.1 i).1))
          ≤ ∑ i : Fin k_d, prob p (fun a₂ =>
              F a₂ ∧ v_d a₂ i ∈ insert (v_d a₁ i) (J (v_d a₁ i) (obs.1.2.1 i).1)) :=
            prob_exists_finset_le hp Finset.univ _
        _ ≤ ∑ _i : Fin k_d, ((((2 * q + 1 : ℕ) : ℝ) * α_br) * σ) := by
            refine Finset.sum_le_sum fun i _ => hbad_coord (fun a => v_d a i) _ ?_ (hatom_d i)
            exact le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right (hJ_card _ _) 1)
        _ = (k_d : ℝ) * ((((2 * q + 1 : ℕ) : ℝ) * α_br) * σ) := by simp
    have hu_sum :
        prob p (fun a₂ => ∃ i ∈ (Finset.univ : Finset (Fin k_u)),
            F a₂ ∧ v_u a₂ i ∈ insert (v_u a₁ i) (J (v_u a₁ i) (obs.1.2.2 i).1)) ≤
        (k_u : ℝ) * ((((2 * q + 1 : ℕ) : ℝ) * α_br) * σ) := by
      calc prob p (fun a₂ => ∃ i ∈ (Finset.univ : Finset (Fin k_u)),
              F a₂ ∧ v_u a₂ i ∈ insert (v_u a₁ i) (J (v_u a₁ i) (obs.1.2.2 i).1))
          ≤ ∑ i : Fin k_u, prob p (fun a₂ =>
              F a₂ ∧ v_u a₂ i ∈ insert (v_u a₁ i) (J (v_u a₁ i) (obs.1.2.2 i).1)) :=
            prob_exists_finset_le hp Finset.univ _
        _ ≤ ∑ _i : Fin k_u, ((((2 * q + 1 : ℕ) : ℝ) * α_br) * σ) := by
            refine Finset.sum_le_sum fun i _ => hbad_coord (fun a => v_u a i) _ ?_ (hatom_u i)
            exact le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right (hJ_card _ _) 1)
        _ = (k_u : ℝ) * ((((2 * q + 1 : ℕ) : ℝ) * α_br) * σ) := by simp
    calc prob p (fun a₂ => F a₂ ∧ ¬AllowedPairs cfg J (v_d a₁) (v_u a₁) (v_d a₂) (v_u a₂) obs.1)
        ≤ prob p (fun a₂ => ∃ i ∈ (Finset.univ : Finset (Fin k_d)),
              F a₂ ∧ v_d a₂ i ∈ insert (v_d a₁ i) (J (v_d a₁ i) (obs.1.2.1 i).1)) +
          prob p (fun a₂ => ∃ i ∈ (Finset.univ : Finset (Fin k_u)),
              F a₂ ∧ v_u a₂ i ∈ insert (v_u a₁ i) (J (v_u a₁ i) (obs.1.2.2 i).1)) :=
          le_trans hsub (prob_or_le hp _ _)
      _ ≤ (k_d : ℝ) * ((((2 * q + 1 : ℕ) : ℝ) * α_br) * σ) +
          (k_u : ℝ) * ((((2 * q + 1 : ℕ) : ℝ) * α_br) * σ) := add_le_add hd_sum hu_sum
      _ = (((k_d : ℝ) + (k_u : ℝ)) * (((2 * q + 1 : ℕ) : ℝ) * α_br)) * σ := by ring
      _ ≤ (δ ^ 2 / 2) * σ := mul_le_mul_of_nonneg_right hsmall hσ_nn
  have hM_bad_le : M_bad ≤ (δ ^ 2 / 2) * σ ^ 2 := by
    dsimp only [M_bad]
    have hfactor :
        (∑ a₁ : Ω_amb, ∑ a₂ : Ω_amb,
          if F a₁ ∧ F a₂ ∧ ¬AllowedPairs cfg J (v_d a₁) (v_u a₁) (v_d a₂) (v_u a₂) obs.1 then
            p a₁ * p a₂
          else 0) =
        ∑ a₁ : Ω_amb, (if F a₁ then p a₁ else 0) *
          prob p (fun a₂ => F a₂ ∧ ¬AllowedPairs cfg J (v_d a₁) (v_u a₁) (v_d a₂) (v_u a₂) obs.1) := by
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      unfold prob
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      by_cases h1 : F a₁
      · by_cases h2 : F a₂ ∧ ¬AllowedPairs cfg J (v_d a₁) (v_u a₁) (v_d a₂) (v_u a₂) obs.1
        · simp only [eq_true (And.intro h1 h2), ↓reduceIte]
          simp only [eq_true h1, eq_true h2, ↓reduceIte]
        · have hn : ¬(F a₁ ∧ F a₂ ∧ ¬AllowedPairs cfg J (v_d a₁) (v_u a₁) (v_d a₂) (v_u a₂) obs.1) :=
            fun h => h2 h.2
          simp only [eq_false hn, ↓reduceIte]
          simp only [eq_true h1, eq_false h2, ↓reduceIte, mul_zero]
      · have hn : ¬(F a₁ ∧ F a₂ ∧ ¬AllowedPairs cfg J (v_d a₁) (v_u a₁) (v_d a₂) (v_u a₂) obs.1) :=
          fun h => h1 h.1
        simp only [eq_false hn, ↓reduceIte]
        simp only [eq_false h1, ↓reduceIte, zero_mul]
    rw [hfactor]
    calc ∑ a₁ : Ω_amb, (if F a₁ then p a₁ else 0) *
            prob p (fun a₂ => F a₂ ∧ ¬AllowedPairs cfg J (v_d a₁) (v_u a₁) (v_d a₂) (v_u a₂) obs.1)
        ≤ ∑ a₁ : Ω_amb, (if F a₁ then p a₁ else 0) * ((δ ^ 2 / 2) * σ) := by
          refine Finset.sum_le_sum fun a₁ _ => ?_
          have hnn : 0 ≤ (if F a₁ then p a₁ else 0) := by split_ifs <;> [exact hp a₁; exact le_rfl]
          exact mul_le_mul_of_nonneg_left (hbad_inner a₁) hnn
      _ = prob p F * ((δ ^ 2 / 2) * σ) := by
          rw [← Finset.sum_mul]
          congr 1
          unfold prob; exact Finset.sum_congr rfl fun _ _ => by congr 1
      _ ≤ σ * ((δ ^ 2 / 2) * σ) := mul_le_mul_of_nonneg_right hprobF_le (by positivity)
      _ = (δ ^ 2 / 2) * σ ^ 2 := by ring
  have hM_ok_ge : (δ ^ 2 / 2) * σ ^ 2 ≤ M_ok := by
    have hsq : δ ^ 2 * σ ^ 2 ≤ (prob p F) ^ 2 := by
      calc δ ^ 2 * σ ^ 2 = (δ * σ) ^ 2 := by ring
        _ ≤ (prob p F) ^ 2 := pow_le_pow_left₀ (mul_nonneg (le_of_lt hδ) hσ_nn) hprobF_ge 2
    linarith
  calc c_Z ^ 2 * (δ ^ 2 / 2) * (σ ^ 2 / s₀ ^ κ)
      = (c_Z ^ 2 / s₀ ^ κ) * ((δ ^ 2 / 2) * σ ^ 2) := by ring
    _ ≤ (c_Z ^ 2 / s₀ ^ κ) * M_ok :=
        mul_le_mul_of_nonneg_left hM_ok_ge (div_nonneg (sq_nonneg _) (Real.rpow_nonneg (le_of_lt hs₀_pos) _))
    _ ≤ ambientPairedMass cfg p E₁ X v_d v_u O α J obs := hA0_ge

/-- Uniform bound on `fullStepEnergyConst` from host regularity bounds. -/
private lemma fullStepEnergyConst_le_uniform {n q k_d k_u : ℕ} (H : PrunedHost n)
    {c_lo₀ c_hi₀ c_edge₀ C_flow C_d C_e : ℝ}
    (hc_lo₀ : 0 < c_lo₀) (hc_hi₀ : 0 < c_hi₀) (hc_edge₀ : 0 < c_edge₀)
    (hlo : c_lo₀ ≤ H.c_lo) (hhi : H.c_hi ≤ c_hi₀) (hedge : c_edge₀ ≤ H.c_edge)
    (hCflow : 0 ≤ C_flow) (hCd : 0 ≤ C_d) (hCe : 0 ≤ C_e) :
    fullStepEnergyConst H q k_d k_u C_flow C_d C_e ≤
      (2 * C_flow * C_d) ^ k_d * (C_flow * C_e) ^ k_u *
        (2 * (c_hi₀ / c_edge₀) * (c_hi₀ / c_lo₀ ^ 2) ^ q) := by
  unfold fullStepEnergyConst
  have h1 : H.c_hi / H.c_edge ≤ c_hi₀ / c_edge₀ :=
    div_le_div₀ (le_of_lt hc_hi₀) hhi hc_edge₀ hedge
  have h2 : (H.c_hi / H.c_lo ^ 2) ^ q ≤ (c_hi₀ / c_lo₀ ^ 2) ^ q :=
    pow_le_pow_left₀ (div_nonneg (le_of_lt H.c_hi_pos) (sq_nonneg _))
      (div_le_div₀ (le_of_lt hc_hi₀) hhi (sq_pos_of_pos hc_lo₀)
        (pow_le_pow_left₀ (le_of_lt hc_lo₀) hlo 2)) q
  have h12 : 2 * (H.c_hi / H.c_edge) * (H.c_hi / H.c_lo ^ 2) ^ q ≤
      2 * (c_hi₀ / c_edge₀) * (c_hi₀ / c_lo₀ ^ 2) ^ q :=
    mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2
      (pow_nonneg (div_nonneg (le_of_lt H.c_hi_pos) (sq_nonneg _)) q) (by positivity)
  exact mul_le_mul_of_nonneg_left h12 (by positivity)

/-- **§5.6 Quantile comparison bound (`eq:quantile`):**
for every loss tolerance `ε₀ > 0`, there exist a uniform constant `C > 0`, an index `j₀`, and
conditional quantile thresholds `s₀ j : ObsRec (cfg j) → ℝ` such that for all `j ≥ j₀`,
outside loss at most `ε₀` on `E j`, we have
`σ(O) ≤ C * s₀(O)^κ * ρ_ref(O)` and `1 ≤ s₀(O) ≤ τ` (`powers.tex`, lines 1025–1065). -/
theorem eq_quantile_bound {q r₀ m t k_d k_u : ℕ} {n : ℕ → ℕ}
    (cfg : ∀ j, ComparisonCfg (n j) q r₀ m t k_d k_u)
    {c_lo₀ c_hi₀ c_edge₀ : ℝ}
    (hc_lo₀ : 0 < c_lo₀) (hc_hi₀ : 0 < c_hi₀) (hc_edge₀ : 0 < c_edge₀)
    (hH_lo : ∀ j, c_lo₀ ≤ (cfg j).H.c_lo)
    (hH_hi : ∀ j, (cfg j).H.c_hi ≤ c_hi₀)
    (hH_edge : ∀ j, c_edge₀ ≤ (cfg j).H.c_edge)
    (hnp2 : m < t → ∃ c_np2 : ℝ, 0 < c_np2 ∧ ∃ j_np : ℕ,
      ∀ j ≥ j_np, c_np2 ≤ (n j : ℝ) * (cfg j).H.p ^ 2)
    {ξ : ℝ} (hξ : 0 ≤ ξ)
    (PS : ProbSeq)
    (X : ∀ j, PS.Ω j → Fin (n j))
    (v_d : ∀ j, PS.Ω j → Fin k_d → Fin (n j))
    (v_u : ∀ j, PS.Ω j → Fin k_u → Fin (n j))
    (O : ∀ j, PS.Ω j → ObsRec (cfg j))
    (hmarg : ∀ j, marginal (PS.law j) (fun a => (X j a, v_d j a, v_u j a, O j a)) =
      margJointLaw (cfg j))
    (E : ∀ j, PS.Ω j → Prop)
    (tau : ∀ j, PS.Ω j → ℝ)
    (hdistinct : ∀ j a, E j a → DirectDistinct (O j a).1.1 (O j a).2)
    (hΔX : ∀ j a, E j a → (cfg j).S.DeltaScore (X j a) ≤ tau j a)
    (hdown_sort : ∀ j a, E j a → ∀ i : Fin k_d,
      (cfg j).S.DeltaScore ((O j a).1.2.1 i).1 ≤ (cfg j).S.DeltaScore (X j a) ∧
      branchLogSlope (cfg j).H (cfg j).S (!(cfg j).b_X) ((cfg j).L_d i) ((O j a).1.2.1 i).2 (X j a) - ξ ≤
        branchLogSlope (cfg j).H (cfg j).S (!(cfg j).b_X) ((cfg j).L_d i) ((O j a).1.2.1 i).2
          ((O j a).1.2.1 i).1)
    (hup_Δ : ∀ j a, E j a → ∀ i : Fin k_u,
      (cfg j).S.DeltaScore ((O j a).1.2.2 i).1 ≤ tau j a)
    (hdiff_d : ∀ i : Fin k_d, IsDiffuse PS E (fun j a => v_d j a i) O)
    (hdiff_u : ∀ i : Fin k_u, IsDiffuse PS E (fun j a => v_u j a i) O)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ (C : ℝ) (j₀ : ℕ) (s₀ : ∀ j, ObsRec (cfg j) → ℝ),
      0 < C ∧ ∀ j ≥ j₀,
        prob (PS.law j) (fun a =>
          E j a ∧ ¬(marginal (PS.law j) (O j) (O j a) ≤
            C * ((s₀ j (O j a)) ^ (comparisonKappa q (gamma q + ξ) m t k_d k_u) *
              rhoRef (cfg j) (O j a)) ∧
            1 ≤ s₀ j (O j a) ∧ s₀ j (O j a) ≤ tau j a)) ≤ ε₀ := by
  classical
  have hq2 : 2 ≤ q := (cfg 0).S.q_ge_two
  have hγ_pos : 0 < gamma q := gamma_pos hq2
  set α : ℝ := gamma q + ξ
  have hα : 0 ≤ α := by dsimp only [α]; linarith
  set κ : ℝ := comparisonKappa q α m t k_d k_u
  set δ : ℝ := ε₀ / 5
  have hδ : 0 < δ := by positivity
  set K_br : ℝ := (k_d : ℝ) + (k_u : ℝ) + 1
  have hKbr_pos : 0 < K_br := by positivity
  have hδ_br : 0 < δ / K_br := div_pos hδ hKbr_pos
  -- Step 1: apply §5.1 `likelihood_either_side` to every downward and upward branch.
  have heither_d : ∀ i : Fin k_d, ∃ C_i : ℝ, 0 < C_i ∧ ∃ j_i : ℕ, ∀ j ≥ j_i,
      prob (PS.law j) (fun a => E j a ∧
        ¬(branchLikRatio (cfg j).H (!(cfg j).b_X) ((cfg j).L_d i) ((O j a).1.2.1 i).2 (X j a) ≤
          C_i * (max ((cfg j).S.DeltaScore (X j a))
            ((cfg j).S.DeltaScore ((O j a).1.2.1 i).1)) ^ (gamma q))) ≤ δ / K_br := by
    intro i
    have hdiff_i : IsDiffuse PS E (fun j a => v_d j a i)
        (fun j a => (((O j a).1.2.1 i).2, ((O j a).1.2.1 i).1)) :=
      (hdiff_d i).of_factor (fun j => ⟨fun obs => ((obs.1.2.1 i).2, (obs.1.2.1 i).1), fun _ _ => rfl⟩)
    exact likelihood_either_side (fun j => (cfg j).H) (fun j => (cfg j).S) hc_lo₀ hc_hi₀
      hH_lo hH_hi (fun j => !(cfg j).b_X) (fun j => (cfg j).L_d i) (fun j => (cfg j).hL_d i)
      PS X (fun j a => v_d j a i) (fun j a => ((O j a).1.2.1 i).1)
      (fun j a => ((O j a).1.2.1 i).2)
      (fun j => marginal_down_branch_eq (cfg j) (X j) (v_d j) (v_u j) (O j) (hmarg j) i)
      E hdiff_i (δ / K_br) hδ_br
  have heither_u : ∀ i : Fin k_u, ∃ C_i : ℝ, 0 < C_i ∧ ∃ j_i : ℕ, ∀ j ≥ j_i,
      prob (PS.law j) (fun a => E j a ∧
        ¬(branchLikRatio (cfg j).H (!(cfg j).b_X) ((cfg j).L_u i) ((O j a).1.2.2 i).2 (X j a) ≤
          C_i * (max ((cfg j).S.DeltaScore (X j a))
            ((cfg j).S.DeltaScore ((O j a).1.2.2 i).1)) ^ (gamma q))) ≤ δ / K_br := by
    intro i
    have hdiff_i : IsDiffuse PS E (fun j a => v_u j a i)
        (fun j a => (((O j a).1.2.2 i).2, ((O j a).1.2.2 i).1)) :=
      (hdiff_u i).of_factor (fun j => ⟨fun obs => ((obs.1.2.2 i).2, (obs.1.2.2 i).1), fun _ _ => rfl⟩)
    exact likelihood_either_side (fun j => (cfg j).H) (fun j => (cfg j).S) hc_lo₀ hc_hi₀
      hH_lo hH_hi (fun j => !(cfg j).b_X) (fun j => (cfg j).L_u i) (fun j => (cfg j).hL_u i)
      PS X (fun j a => v_u j a i) (fun j a => ((O j a).1.2.2 i).1)
      (fun j a => ((O j a).1.2.2 i).2)
      (fun j => marginal_up_branch_eq (cfg j) (X j) (v_d j) (v_u j) (O j) (hmarg j) i)
      E hdiff_i (δ / K_br) hδ_br
  choose C_ed hC_ed_pos j_ed hj_ed using heither_d
  choose C_eu hC_eu_pos j_eu hj_eu using heither_u
  set C_e : ℝ := 1 + (∑ i : Fin k_d, C_ed i) + (∑ i : Fin k_u, C_eu i)
  have hCe_pos : 0 < C_e := by
    dsimp only [C_e]
    have h1 : 0 ≤ ∑ i : Fin k_d, C_ed i := Finset.sum_nonneg fun i _ => le_of_lt (hC_ed_pos i)
    have h2 : 0 ≤ ∑ i : Fin k_u, C_eu i := Finset.sum_nonneg fun i _ => le_of_lt (hC_eu_pos i)
    linarith
  have hCed_le : ∀ i : Fin k_d, C_ed i ≤ C_e := by
    intro i
    dsimp only [C_e]
    have h1 : C_ed i ≤ ∑ i' : Fin k_d, C_ed i' :=
      Finset.single_le_sum (f := C_ed) (fun i' _ => le_of_lt (hC_ed_pos i')) (Finset.mem_univ i)
    have h2 : 0 ≤ ∑ i' : Fin k_u, C_eu i' := Finset.sum_nonneg fun i' _ => le_of_lt (hC_eu_pos i')
    linarith
  have hCeu_le : ∀ i : Fin k_u, C_eu i ≤ C_e := by
    intro i
    dsimp only [C_e]
    have h1 : 0 ≤ ∑ i' : Fin k_d, C_ed i' := Finset.sum_nonneg fun i' _ => le_of_lt (hC_ed_pos i')
    have h2 : C_eu i ≤ ∑ i' : Fin k_u, C_eu i' :=
      Finset.single_le_sum (f := C_eu) (fun i' _ => le_of_lt (hC_eu_pos i')) (Finset.mem_univ i)
    linarith
  set j₁ : ℕ := (Finset.univ.sup j_ed) ⊔ (Finset.univ.sup j_eu)
  -- Step 2: define local branch tests `Good_d`, `Good_u` and trimmed event `E₁ ⊆ E` with loss `≤ δ`.
  let Good_d : ∀ j (i : Fin k_d), Fin (n j) → Fin (n j) → (cfg j).β_d i → Prop :=
    fun j i u g o =>
      (cfg j).S.DeltaScore g ≤ (cfg j).S.DeltaScore u ∧
      branchLogSlope (cfg j).H (cfg j).S (!(cfg j).b_X) ((cfg j).L_d i) o u - ξ ≤
        branchLogSlope (cfg j).H (cfg j).S (!(cfg j).b_X) ((cfg j).L_d i) o g ∧
      branchLikRatio (cfg j).H (!(cfg j).b_X) ((cfg j).L_d i) o u ≤
        C_e * (max ((cfg j).S.DeltaScore u) ((cfg j).S.DeltaScore g)) ^ (gamma q)
  let Good_u : ∀ j (i : Fin k_u), Fin (n j) → Fin (n j) → (cfg j).β_u i → Prop :=
    fun j i u g o =>
      branchLikRatio (cfg j).H (!(cfg j).b_X) ((cfg j).L_u i) o u ≤
        C_e * (max ((cfg j).S.DeltaScore u) ((cfg j).S.DeltaScore g)) ^ (gamma q)
  let E₁ : ∀ j, PS.Ω j → Prop := fun j a =>
    E j a ∧ LocalGood (cfg j) (Good_d j) (Good_u j) (X j a) (O j a).1
  have hloss1 : ∀ j ≥ j₁, prob (PS.law j) (fun a => E j a ∧ ¬E₁ j a) ≤ δ := by
    intro j hj
    have hsub : prob (PS.law j) (fun a => E j a ∧ ¬E₁ j a) ≤
        prob (PS.law j) (fun a =>
          (∃ i ∈ (Finset.univ : Finset (Fin k_d)), E j a ∧
            ¬(branchLikRatio (cfg j).H (!(cfg j).b_X) ((cfg j).L_d i) ((O j a).1.2.1 i).2 (X j a) ≤
              C_ed i * (max ((cfg j).S.DeltaScore (X j a))
                ((cfg j).S.DeltaScore ((O j a).1.2.1 i).1)) ^ (gamma q))) ∨
          (∃ i ∈ (Finset.univ : Finset (Fin k_u)), E j a ∧
            ¬(branchLikRatio (cfg j).H (!(cfg j).b_X) ((cfg j).L_u i) ((O j a).1.2.2 i).2 (X j a) ≤
              C_eu i * (max ((cfg j).S.DeltaScore (X j a))
                ((cfg j).S.DeltaScore ((O j a).1.2.2 i).1)) ^ (gamma q)))) := by
      refine prob_mono (PS.isProb j).1 fun a ⟨hE, hnotE1⟩ => ?_
      have hnotlg : ¬LocalGood (cfg j) (Good_d j) (Good_u j) (X j a) (O j a).1 :=
        fun hlg => hnotE1 ⟨hE, hlg⟩
      unfold LocalGood at hnotlg
      rw [not_and_or] at hnotlg
      rcases hnotlg with hd | hu
      · left
        push Not at hd
        rcases hd with ⟨i, hi⟩
        refine ⟨i, Finset.mem_univ i, hE, fun hle => hi ?_⟩
        have hsort := hdown_sort j a hE i
        refine ⟨hsort.1, hsort.2, le_trans hle (mul_le_mul_of_nonneg_right (hCed_le i)
          (Real.rpow_nonneg (le_trans (le_of_lt ((cfg j).S.DeltaScore_pos _)) (le_max_left _ _)) _))⟩
      · right
        push Not at hu
        rcases hu with ⟨i, hi⟩
        refine ⟨i, Finset.mem_univ i, hE, fun hle => hi ?_⟩
        exact le_trans hle (mul_le_mul_of_nonneg_right (hCeu_le i)
          (Real.rpow_nonneg (le_trans (le_of_lt ((cfg j).S.DeltaScore_pos _)) (le_max_left _ _)) _))
    have hd_le :
        prob (PS.law j) (fun a => ∃ i ∈ (Finset.univ : Finset (Fin k_d)), E j a ∧
          ¬(branchLikRatio (cfg j).H (!(cfg j).b_X) ((cfg j).L_d i) ((O j a).1.2.1 i).2 (X j a) ≤
            C_ed i * (max ((cfg j).S.DeltaScore (X j a))
              ((cfg j).S.DeltaScore ((O j a).1.2.1 i).1)) ^ (gamma q))) ≤
        (k_d : ℝ) * (δ / K_br) := by
      calc _ ≤ ∑ i : Fin k_d, prob (PS.law j) (fun a => E j a ∧
              ¬(branchLikRatio (cfg j).H (!(cfg j).b_X) ((cfg j).L_d i) ((O j a).1.2.1 i).2 (X j a) ≤
                C_ed i * (max ((cfg j).S.DeltaScore (X j a))
                  ((cfg j).S.DeltaScore ((O j a).1.2.1 i).1)) ^ (gamma q))) :=
            prob_exists_finset_le (PS.isProb j).1 Finset.univ _
        _ ≤ ∑ _i : Fin k_d, (δ / K_br) := by
            refine Finset.sum_le_sum fun i _ => hj_ed i j ?_
            exact le_trans (le_trans (Finset.le_sup (Finset.mem_univ i)) le_sup_left) hj
        _ = (k_d : ℝ) * (δ / K_br) := by simp
    have hu_le :
        prob (PS.law j) (fun a => ∃ i ∈ (Finset.univ : Finset (Fin k_u)), E j a ∧
          ¬(branchLikRatio (cfg j).H (!(cfg j).b_X) ((cfg j).L_u i) ((O j a).1.2.2 i).2 (X j a) ≤
            C_eu i * (max ((cfg j).S.DeltaScore (X j a))
              ((cfg j).S.DeltaScore ((O j a).1.2.2 i).1)) ^ (gamma q))) ≤
        (k_u : ℝ) * (δ / K_br) := by
      calc _ ≤ ∑ i : Fin k_u, prob (PS.law j) (fun a => E j a ∧
              ¬(branchLikRatio (cfg j).H (!(cfg j).b_X) ((cfg j).L_u i) ((O j a).1.2.2 i).2 (X j a) ≤
                C_eu i * (max ((cfg j).S.DeltaScore (X j a))
                  ((cfg j).S.DeltaScore ((O j a).1.2.2 i).1)) ^ (gamma q))) :=
            prob_exists_finset_le (PS.isProb j).1 Finset.univ _
        _ ≤ ∑ _i : Fin k_u, (δ / K_br) := by
            refine Finset.sum_le_sum fun i _ => hj_eu i j ?_
            exact le_trans (le_trans (Finset.le_sup (Finset.mem_univ i)) le_sup_right) hj
        _ = (k_u : ℝ) * (δ / K_br) := by simp
    calc prob (PS.law j) (fun a => E j a ∧ ¬E₁ j a)
        ≤ (k_d : ℝ) * (δ / K_br) + (k_u : ℝ) * (δ / K_br) :=
          le_trans (le_trans hsub (prob_or_le (PS.isProb j).1 _ _)) (add_le_add hd_le hu_le)
      _ = (((k_d : ℝ) + (k_u : ℝ)) / K_br) * δ := by ring
      _ ≤ 1 * δ := by
          refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hδ)
          rw [div_le_one hKbr_pos]; dsimp only [K_br]; linarith
      _ = δ := one_mul δ
  -- Step 3: §5.2 bounded exclusion sets `J j` and uniform §5.5 energy bound `C_energy`.
  have hflow_all : ∀ j, ∃ J : Fin (n j) → Fin (n j) → Finset (Fin (n j)),
      (∀ v g, (J v g).card ≤ 2 * q) ∧
      ∀ v z : Fin (n j), z ≠ v →
        ∑ g : Fin (n j),
          (if z ∉ J v g then
            (cfg j).H.transP v g * (cfg j).H.transP z g /
              ((cfg j).H.nu g * ((cfg j).S.DeltaScore g) ^ (gamma q))
          else 0) ≤ 4 * (c_hi₀ / c_lo₀ ^ 3) * max 1 c_hi₀ := by
    intro j
    obtain ⟨J, hcard, hsum⟩ := bounded_alternatives_flow (cfg j).H (cfg j).S
    refine ⟨J, hcard, fun v z hzv => le_trans (hsum v z hzv)
      (flowBoundConst_le_uniform hq2 (cfg j).H hc_lo₀ hc_hi₀ (hH_lo j) (hH_hi j))⟩
  choose J hJ_card hJ_flow using hflow_all
  set C_flow_u : ℝ := 4 * (c_hi₀ / c_lo₀ ^ 3) * max 1 c_hi₀
  have hCflow_nn : 0 ≤ C_flow_u :=
    mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (le_of_lt hc_hi₀) (pow_nonneg (le_of_lt hc_lo₀) 3)))
      (le_trans zero_le_one (le_max_left 1 c_hi₀))
  set C_d : ℝ := 2 * max 1 ((1 + C_e) / 2)
  have hCd_nn : 0 ≤ C_d := by
    dsimp only [C_d]; linarith [le_max_left (1 : ℝ) ((1 + C_e) / 2)]
  have hdown_all : ∀ j (i : Fin k_d) u g o, Good_d j i u g o →
      ((cfg j).S.DeltaScore g) ^ (gamma q) /
        branchSmoothRatio (cfg j).H (!(cfg j).b_X) ((cfg j).L_d i) o g ≤
      C_d * (((cfg j).S.TScore u) ^ α /
        branchSmoothRatio (cfg j).H (!(cfg j).b_X) ((cfg j).L_d i) o u) :=
    fun j i u g o hG => eq_down (cfg j).H (cfg j).S (!(cfg j).b_X)
      (fun v o' => ((cfg j).hL_d i v).1 o') (le_of_lt hCe_pos) o u g hG.1 hG.2.1 hG.2.2
  have heither_all : ∀ j (i : Fin k_u) u g o, Good_u j i u g o →
      branchLikRatio (cfg j).H (!(cfg j).b_X) ((cfg j).L_u i) o u ≤
        C_e * (max ((cfg j).S.DeltaScore u) ((cfg j).S.DeltaScore g)) ^ (gamma q) :=
    fun _ _ _ _ _ hG => hG
  -- Uniform energy bound for both `m = t` and `m < t`.
  have henergy : ∃ C_en : ℝ, 0 ≤ C_en ∧ ∃ j_en : ℕ, ∀ j ≥ j_en,
      ∑ obs : ObsRec (cfg j),
        (if 0 < sigmaObs (cfg j) obs ∧ DirectDistinct obs.1.1 obs.2 then
          margPairedMass (cfg j) α (J j) (Good_d j) (Good_u j) obs / rhoRef (cfg j) obs
        else 0) ≤ C_en := by
    set F_unif : ℝ := (2 * C_flow_u * C_d) ^ k_d * (C_flow_u * C_e) ^ k_u *
      (2 * (c_hi₀ / c_edge₀) * (c_hi₀ / c_lo₀ ^ 2) ^ q)
    have hF_unif_nn : 0 ≤ F_unif := by positivity
    by_cases hmt : m = t
    · refine ⟨F_unif, hF_unif_nn, 0, fun j _ => ?_⟩
      exact le_trans
        (energy_bound_eq_t (cfg j) hmt α (J j) hCflow_nn hCd_nn (le_of_lt hCe_pos)
          (hJ_flow j) (Good_d j) (hdown_all j) (Good_u j) (heither_all j))
        (fullStepEnergyConst_le_uniform (cfg j).H hc_lo₀ hc_hi₀ hc_edge₀
          (hH_lo j) (hH_hi j) (hH_edge j) hCflow_nn hCd_nn (le_of_lt hCe_pos))
    · have hmlt : m < t := lt_of_le_of_ne (cfg 0).hm_le_t hmt
      obtain ⟨c_np2, hc_np2, j_np, hj_np⟩ := hnp2 hmlt
      set C_lt : ℝ := (c_hi₀ / c_lo₀ ^ 3) ^ m * (2 : ℝ) ^ (1 - (m : ℝ) / (t : ℝ)) *
        (2 * ((4 * (q : ℝ)) / c_np2) ^ t +
          2 * (2 * c_hi₀ ^ 3 / c_edge₀) ^ t * F_unif) ^ ((m : ℝ) / (t : ℝ))
      refine ⟨C_lt, by positivity, j_np, fun j hj => ?_⟩
      have hle_dd :
          (∑ obs : ObsRec (cfg j),
            if 0 < sigmaObs (cfg j) obs ∧ DirectDistinct obs.1.1 obs.2 then
              margPairedMass (cfg j) α (J j) (Good_d j) (Good_u j) obs / rhoRef (cfg j) obs
            else 0) ≤
          ∑ obs : ObsRec (cfg j),
            if 0 < sigmaObs (cfg j) obs ∧ Function.Injective obs.1.1 then
              margPairedMass (cfg j) α (J j) (Good_d j) (Good_u j) obs / rhoRef (cfg j) obs
            else 0 := by
        refine Finset.sum_le_sum fun obs _ => ?_
        by_cases h1 : 0 < sigmaObs (cfg j) obs ∧ DirectDistinct obs.1.1 obs.2
        · have h2 : 0 < sigmaObs (cfg j) obs ∧ Function.Injective obs.1.1 := ⟨h1.1, h1.2.1⟩
          simp only [eq_true h1, eq_true h2, ↓reduceIte, le_rfl]
        · simp only [eq_false h1, ↓reduceIte]
          split_ifs with h2
          · refine div_nonneg ?_ (le_of_lt (rhoRef_pos_of_sigmaObs_pos (cfg j) h2.1).2.2.2)
            unfold margPairedMass
            refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
              Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
            split_ifs
            · exact mul_nonneg
                (mul_nonneg (margJointLaw_nonneg (cfg j) _)
                  (Real.rpow_nonneg (le_of_lt (localWeight_pos (cfg j) α _ _)) _))
                (mul_nonneg (margJointLaw_nonneg (cfg j) _)
                  (Real.rpow_nonneg (le_of_lt (localWeight_pos (cfg j) α _ _)) _))
            · exact le_rfl
          · exact le_rfl
      have hlt_j := energy_bound_lt_t (cfg j) hmlt hα (J j) hCflow_nn hCd_nn (le_of_lt hCe_pos)
        hc_np2 (hj_np j hj) (hJ_flow j) (Good_d j) (hdown_all j) (Good_u j) (heither_all j)
      have hconst_le :
          energyBoundLtConst (cfg j).H q m t k_d k_u C_flow_u C_d C_e c_np2 ≤ C_lt := by
        unfold energyBoundLtConst
        dsimp only [C_lt]
        have hA : ((cfg j).H.c_hi / (cfg j).H.c_lo ^ 3) ^ m ≤ (c_hi₀ / c_lo₀ ^ 3) ^ m :=
          pow_le_pow_left₀ (div_nonneg (le_of_lt (cfg j).H.c_hi_pos) (pow_nonneg (le_of_lt (cfg j).H.c_lo_pos) 3))
            (div_le_div₀ (le_of_lt hc_hi₀) (hH_hi j) (pow_pos hc_lo₀ 3)
              (pow_le_pow_left₀ (le_of_lt hc_lo₀) (hH_lo j) 3)) m
        have hB : (2 * (cfg j).H.c_hi ^ 3 / (cfg j).H.c_edge) ^ t ≤ (2 * c_hi₀ ^ 3 / c_edge₀) ^ t :=
          pow_le_pow_left₀ (by have := (cfg j).H.c_hi_pos; have := (cfg j).H.c_edge_pos; positivity)
            (div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt (cfg j).H.c_hi_pos) (hH_hi j) 3) (by norm_num))
              hc_edge₀ (hH_edge j)) t
        have hF_le := fullStepEnergyConst_le_uniform (q := q) (k_d := k_d) (k_u := k_u) (cfg j).H
          hc_lo₀ hc_hi₀ hc_edge₀ (hH_lo j) (hH_hi j) (hH_edge j) hCflow_nn hCd_nn (le_of_lt hCe_pos)
        have hF_nn : 0 ≤ fullStepEnergyConst (cfg j).H q k_d k_u C_flow_u C_d C_e := by
          unfold fullStepEnergyConst
          have := (cfg j).H.c_hi_pos; have := (cfg j).H.c_lo_pos; have := (cfg j).H.c_edge_pos
          positivity
        have hbase_le :
            2 * ((4 * (q : ℝ)) / c_np2) ^ t +
              2 * (2 * (cfg j).H.c_hi ^ 3 / (cfg j).H.c_edge) ^ t *
                fullStepEnergyConst (cfg j).H q k_d k_u C_flow_u C_d C_e ≤
            2 * ((4 * (q : ℝ)) / c_np2) ^ t +
              2 * (2 * c_hi₀ ^ 3 / c_edge₀) ^ t * F_unif := by
          refine add_le_add le_rfl ?_
          exact mul_le_mul (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℝ) ≤ 2))
            hF_le hF_nn (by positivity)
        have hpow_le :
            (2 * ((4 * (q : ℝ)) / c_np2) ^ t +
              2 * (2 * (cfg j).H.c_hi ^ 3 / (cfg j).H.c_edge) ^ t *
                fullStepEnergyConst (cfg j).H q k_d k_u C_flow_u C_d C_e) ^ ((m : ℝ) / (t : ℝ)) ≤
            (2 * ((4 * (q : ℝ)) / c_np2) ^ t +
              2 * (2 * c_hi₀ ^ 3 / c_edge₀) ^ t * F_unif) ^ ((m : ℝ) / (t : ℝ)) :=
          Real.rpow_le_rpow
            (add_nonneg (by positivity) (mul_nonneg (mul_nonneg (by norm_num)
              (pow_nonneg (by have := (cfg j).H.c_hi_pos; have := (cfg j).H.c_edge_pos; positivity) t)) hF_nn))
            hbase_le (by positivity)
        have h12 :
            ((cfg j).H.c_hi / (cfg j).H.c_lo ^ 3) ^ m * (2 : ℝ) ^ (1 - (m : ℝ) / (t : ℝ)) ≤
            (c_hi₀ / c_lo₀ ^ 3) ^ m * (2 : ℝ) ^ (1 - (m : ℝ) / (t : ℝ)) :=
          mul_le_mul_of_nonneg_right hA (by positivity)
        exact mul_le_mul h12 hpow_le (Real.rpow_nonneg
          (add_nonneg (by positivity) (mul_nonneg (mul_nonneg (by norm_num)
            (pow_nonneg (by have := (cfg j).H.c_hi_pos; have := (cfg j).H.c_edge_pos; positivity) t)) hF_nn)) _)
          (by positivity)
      exact le_trans (le_trans hle_dd hlt_j) hconst_le
  obtain ⟨C_en, hCen_nn, j_en, hj_en⟩ := henergy
  -- Step 4: global conditional quantile `s₀ j` on `E₁ j` (loss `≤ δ`).
  have hquant : ∀ j, ∃ s₀_j : ObsRec (cfg j) → ℝ,
      (∀ obs, δ ≤ condProb (PS.law j) (E₁ j) (O j) obs →
        (∃ a, E₁ j a ∧ O j a = obs ∧ tau j a = s₀_j obs) ∧
        δ ≤ condProb (PS.law j) (fun a => E₁ j a ∧ tau j a ≤ s₀_j obs) (O j) obs ∧
        condProb (PS.law j) (fun a => E₁ j a ∧ tau j a < s₀_j obs) (O j) obs < δ) ∧
      prob (PS.law j) (fun a => E₁ j a ∧
        (condProb (PS.law j) (E₁ j) (O j) (O j a) < δ ∨ tau j a < s₀_j (O j a))) ≤ δ := by
    intro j
    obtain ⟨s₀_j, hspec, hloss⟩ := cond_quantile_global (PS.isProb j).1 (E₁ j) (tau j) (O j) hδ
    rw [(PS.isProb j).2, mul_one] at hloss
    exact ⟨s₀_j, hspec, hloss⟩
  choose s₀ hs₀_spec hloss2 using hquant
  -- Step 5: uniform vanishing conditional atom bound on `E₁` for all `k_d + k_u` branches (loss `≤ δ`).
  set α_br : ℝ := δ ^ 2 / (2 * (K_br * ((2 * q + 1 : ℕ) : ℝ)))
  have hα_br_pos : 0 < α_br := by positivity
  have hsmall_α : ((k_d : ℝ) + (k_u : ℝ)) * (((2 * q + 1 : ℕ) : ℝ) * α_br) ≤ δ ^ 2 / 2 := by
    dsimp only [α_br]
    have hqR_pos : (0 : ℝ) < ((2 * q + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmul : ((k_d : ℝ) + (k_u : ℝ)) * (((2 * q + 1 : ℕ) : ℝ) *
        (δ ^ 2 / (2 * (K_br * ((2 * q + 1 : ℕ) : ℝ))))) =
        (((k_d : ℝ) + (k_u : ℝ)) / K_br) * (δ ^ 2 / 2) := by
      field_simp [ne_of_gt hKbr_pos, ne_of_gt hqR_pos]
    rw [hmul]
    calc (((k_d : ℝ) + (k_u : ℝ)) / K_br) * (δ ^ 2 / 2)
        ≤ 1 * (δ ^ 2 / 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_le_one hKbr_pos]; dsimp only [K_br]; linarith
      _ = δ ^ 2 / 2 := one_mul _
  have hatom_bound_d : ∀ i : Fin k_d, ∃ j_i : ℕ, ∀ j ≥ j_i,
      prob (PS.law j) (fun a => α_br < maxCondAtom (PS.law j) (E₁ j) (fun a' => v_d j a' i) (O j) (O j a)) ≤
        δ / K_br := by
    intro i
    have hd_E1 : IsDiffuse PS E₁ (fun j a => v_d j a i) O :=
      (hdiff_d i).mono_event (fun _ _ h => h.1)
    obtain ⟨δ_seq, hδs_pos, hδs_tend, hbad_tend⟩ := hd_E1.uniform_atom_bound
    rw [Metric.tendsto_atTop] at hδs_tend hbad_tend
    obtain ⟨N₁, hN₁⟩ := hδs_tend α_br hα_br_pos
    obtain ⟨N₂, hN₂⟩ := hbad_tend (δ / K_br) hδ_br
    refine ⟨max N₁ N₂, fun j hj => ?_⟩
    have hδ_lt : δ_seq j < α_br := by
      have hd := hN₁ j (le_trans (le_max_left _ _) hj)
      rw [Real.dist_eq, sub_zero, abs_of_pos (hδs_pos j)] at hd
      exact hd
    have hbad_lt : prob (PS.law j) (fun a => δ_seq j ≤
        maxCondAtom (PS.law j) (E₁ j) (fun a' => v_d j a' i) (O j) (O j a)) < δ / K_br := by
      have hd := hN₂ j (le_trans (le_max_right _ _) hj)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (prob_nonneg (PS.isProb j).1 _)] at hd
      exact hd
    exact le_trans (prob_mono (PS.isProb j).1 fun a h => le_of_lt (lt_trans hδ_lt h)) (le_of_lt hbad_lt)
  have hatom_bound_u : ∀ i : Fin k_u, ∃ j_i : ℕ, ∀ j ≥ j_i,
      prob (PS.law j) (fun a => α_br < maxCondAtom (PS.law j) (E₁ j) (fun a' => v_u j a' i) (O j) (O j a)) ≤
        δ / K_br := by
    intro i
    have hu_E1 : IsDiffuse PS E₁ (fun j a => v_u j a i) O :=
      (hdiff_u i).mono_event (fun _ _ h => h.1)
    obtain ⟨δ_seq, hδs_pos, hδs_tend, hbad_tend⟩ := hu_E1.uniform_atom_bound
    rw [Metric.tendsto_atTop] at hδs_tend hbad_tend
    obtain ⟨N₁, hN₁⟩ := hδs_tend α_br hα_br_pos
    obtain ⟨N₂, hN₂⟩ := hbad_tend (δ / K_br) hδ_br
    refine ⟨max N₁ N₂, fun j hj => ?_⟩
    have hδ_lt : δ_seq j < α_br := by
      have hd := hN₁ j (le_trans (le_max_left _ _) hj)
      rw [Real.dist_eq, sub_zero, abs_of_pos (hδs_pos j)] at hd
      exact hd
    have hbad_lt : prob (PS.law j) (fun a => δ_seq j ≤
        maxCondAtom (PS.law j) (E₁ j) (fun a' => v_u j a' i) (O j) (O j a)) < δ / K_br := by
      have hd := hN₂ j (le_trans (le_max_right _ _) hj)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (prob_nonneg (PS.isProb j).1 _)] at hd
      exact hd
    exact le_trans (prob_mono (PS.isProb j).1 fun a h => le_of_lt (lt_trans hδ_lt h)) (le_of_lt hbad_lt)
  choose j_ad hj_ad using hatom_bound_d
  choose j_au hj_au using hatom_bound_u
  set j₂ : ℕ := (Finset.univ.sup j_ad) ⊔ (Finset.univ.sup j_au)
  let GoodObs : ∀ j, ObsRec (cfg j) → Prop := fun j obs =>
    δ ≤ condProb (PS.law j) (E₁ j) (O j) obs ∧
    (∀ i : Fin k_d, maxCondAtom (PS.law j) (E₁ j) (fun a => v_d j a i) (O j) obs ≤ α_br) ∧
    (∀ i : Fin k_u, maxCondAtom (PS.law j) (E₁ j) (fun a => v_u j a i) (O j) obs ≤ α_br)
  have hloss3 : ∀ j ≥ j₂, prob (PS.law j) (fun a =>
      (∃ i : Fin k_d, α_br < maxCondAtom (PS.law j) (E₁ j) (fun a' => v_d j a' i) (O j) (O j a)) ∨
      (∃ i : Fin k_u, α_br < maxCondAtom (PS.law j) (E₁ j) (fun a' => v_u j a' i) (O j) (O j a))) ≤ δ := by
    intro j hj
    have hd_le :
        prob (PS.law j) (fun a => ∃ i : Fin k_d,
          α_br < maxCondAtom (PS.law j) (E₁ j) (fun a' => v_d j a' i) (O j) (O j a)) ≤
        (k_d : ℝ) * (δ / K_br) := by
      have hrew : prob (PS.law j) (fun a => ∃ i : Fin k_d,
            α_br < maxCondAtom (PS.law j) (E₁ j) (fun a' => v_d j a' i) (O j) (O j a)) =
          prob (PS.law j) (fun a => ∃ i ∈ (Finset.univ : Finset (Fin k_d)),
            α_br < maxCondAtom (PS.law j) (E₁ j) (fun a' => v_d j a' i) (O j) (O j a)) :=
        prob_congr (fun _ => rfl) fun a => by simp
      rw [hrew]
      calc _ ≤ ∑ i : Fin k_d, prob (PS.law j) (fun a =>
              α_br < maxCondAtom (PS.law j) (E₁ j) (fun a' => v_d j a' i) (O j) (O j a)) :=
            prob_exists_finset_le (PS.isProb j).1 Finset.univ _
        _ ≤ ∑ _i : Fin k_d, (δ / K_br) := by
            refine Finset.sum_le_sum fun i _ => hj_ad i j ?_
            exact le_trans (le_trans (Finset.le_sup (Finset.mem_univ i)) le_sup_left) hj
        _ = (k_d : ℝ) * (δ / K_br) := by simp
    have hu_le :
        prob (PS.law j) (fun a => ∃ i : Fin k_u,
          α_br < maxCondAtom (PS.law j) (E₁ j) (fun a' => v_u j a' i) (O j) (O j a)) ≤
        (k_u : ℝ) * (δ / K_br) := by
      have hrew : prob (PS.law j) (fun a => ∃ i : Fin k_u,
            α_br < maxCondAtom (PS.law j) (E₁ j) (fun a' => v_u j a' i) (O j) (O j a)) =
          prob (PS.law j) (fun a => ∃ i ∈ (Finset.univ : Finset (Fin k_u)),
            α_br < maxCondAtom (PS.law j) (E₁ j) (fun a' => v_u j a' i) (O j) (O j a)) :=
        prob_congr (fun _ => rfl) fun a => by simp
      rw [hrew]
      calc _ ≤ ∑ i : Fin k_u, prob (PS.law j) (fun a =>
              α_br < maxCondAtom (PS.law j) (E₁ j) (fun a' => v_u j a' i) (O j) (O j a)) :=
            prob_exists_finset_le (PS.isProb j).1 Finset.univ _
        _ ≤ ∑ _i : Fin k_u, (δ / K_br) := by
            refine Finset.sum_le_sum fun i _ => hj_au i j ?_
            exact le_trans (le_trans (Finset.le_sup (Finset.mem_univ i)) le_sup_right) hj
        _ = (k_u : ℝ) * (δ / K_br) := by simp
    calc prob (PS.law j) _
        ≤ (k_d : ℝ) * (δ / K_br) + (k_u : ℝ) * (δ / K_br) :=
          le_trans (prob_or_le (PS.isProb j).1 _ _) (add_le_add hd_le hu_le)
      _ = (((k_d : ℝ) + (k_u : ℝ)) / K_br) * δ := by ring
      _ ≤ 1 * δ := by
          refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hδ)
          rw [div_le_one hKbr_pos]; dsimp only [K_br]; linarith
      _ = δ := one_mul δ
  -- Step 6: integrate `σ(obs) / (s₀(obs)^κ * rhoRef(obs))` over `GoodObs j` and apply Markov.
  set c_Z : ℝ := (2 : ℝ) ^ (-(((m : ℝ) / (t : ℝ)) * (α * (k_d : ℝ) / 2)))
  have hcZ_pos : 0 < c_Z := Real.rpow_pos_of_pos (by norm_num) _
  set K_low : ℝ := c_Z ^ 2 * (δ ^ 2 / 2)
  have hKlow_pos : 0 < K_low := by positivity
  set C_final : ℝ := (C_en / K_low + 1) / δ
  have hCfinal_pos : 0 < C_final := div_pos (by positivity) hδ
  set j₀ : ℕ := max (max j₁ j₂) j_en
  refine ⟨C_final, j₀, s₀, hCfinal_pos, fun j hj => ?_⟩
  have hj1 : j₁ ≤ j := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hj
  have hj2 : j₂ ≤ j := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hj
  have hjen : j_en ≤ j := le_trans (le_max_right _ _) hj
  -- Integral bound on `GoodObs j`:
  let ratio : ObsRec (cfg j) → ℝ := fun obs =>
    if GoodObs j obs then
      marginal (PS.law j) (O j) obs / ((s₀ j obs) ^ κ * rhoRef (cfg j) obs)
    else 0
  have hratio_nn : ∀ obs : ObsRec (cfg j), 0 ≤ ratio obs := by
    intro obs
    dsimp only [ratio]
    split_ifs with hg
    · have hspec := hs₀_spec j obs hg.1
      have ⟨hs1, _⟩ := ambientPairedMass_ge_of_goodObs (cfg j) (PS.isProb j).1 (E₁ j)
        (X j) (v_d j) (v_u j) (O j) (tau j) hα hδ (le_of_lt hα_br_pos) (J j) (hJ_card j) obs
        (fun a h => hΔX j a h.1) (fun a h => hup_Δ j a h.1)
        hspec.1 hspec.2.1 hg.2.1 hg.2.2 hsmall_α
      have hs_pos : 0 < s₀ j obs := lt_of_lt_of_le zero_lt_one hs1
      refine div_nonneg (marginal_nonneg (PS.isProb j).1 (O j) obs)
        (mul_nonneg (Real.rpow_nonneg (le_of_lt hs_pos) _) ?_)
      unfold rhoRef
      exact mul_nonneg ((muComp_isProb (cfg j)).1 obs.1)
        (Finset.prod_nonneg fun _ _ => (cfg j).H.nuClass_nonneg _ _)
    · exact le_rfl
  have hexp_ratio : expect (marginal (PS.law j) (O j)) ratio ≤ C_en / K_low := by
    unfold expect
    have hpt : ∀ obs : ObsRec (cfg j),
        marginal (PS.law j) (O j) obs * ratio obs ≤
          K_low⁻¹ * (if 0 < sigmaObs (cfg j) obs ∧ DirectDistinct obs.1.1 obs.2 then
            margPairedMass (cfg j) α (J j) (Good_d j) (Good_u j) obs / rhoRef (cfg j) obs
          else 0) := by
      intro obs
      dsimp only [ratio]
      by_cases hg : GoodObs j obs
      · simp only [eq_true hg, ↓reduceIte]
        have hspec := hs₀_spec j obs hg.1
        have hσ_eq : marginal (PS.law j) (O j) obs = sigmaObs (cfg j) obs :=
          marginal_O_eq_sigmaObs (cfg j) (X j) (v_d j) (v_u j) (O j) (hmarg j) obs
        have hσ_pos : 0 < sigmaObs (cfg j) obs := by
          rw [← hσ_eq]
          by_contra h0
          have heq : marginal (PS.law j) (O j) obs = 0 :=
            le_antisymm (not_lt.mp h0) (marginal_nonneg (PS.isProb j).1 (O j) obs)
          have hcp0 : condProb (PS.law j) (E₁ j) (O j) obs = 0 := by
            unfold condProb; rw [heq, div_zero]
          linarith [hg.1]
        have hdd : DirectDistinct obs.1.1 obs.2 := by
          rcases hspec.1 with ⟨a₀, hE1_0, hOa₀, _⟩
          have hd := hdistinct j a₀ hE1_0.1
          rwa [hOa₀] at hd
        have hcond_en : 0 < sigmaObs (cfg j) obs ∧ DirectDistinct obs.1.1 obs.2 := ⟨hσ_pos, hdd⟩
        simp only [eq_true hcond_en, ↓reduceIte]
        have hrho_pos : 0 < rhoRef (cfg j) obs := (rhoRef_pos_of_sigmaObs_pos (cfg j) hσ_pos).2.2.2
        have ⟨_, hA0_ge⟩ := ambientPairedMass_ge_of_goodObs (cfg j) (PS.isProb j).1 (E₁ j)
          (X j) (v_d j) (v_u j) (O j) (tau j) hα hδ (le_of_lt hα_br_pos) (J j) (hJ_card j) obs
          (fun a h => hΔX j a h.1) (fun a h => hup_Δ j a h.1)
          hspec.1 hspec.2.1 hg.2.1 hg.2.2 hsmall_α
        have hA0_le : ambientPairedMass (cfg j) (PS.law j) (E₁ j) (X j) (v_d j) (v_u j) (O j)
            α (J j) obs ≤ margPairedMass (cfg j) α (J j) (Good_d j) (Good_u j) obs :=
          ambientPairedMass_le_margPairedMass (cfg j) (PS.isProb j).1 (E₁ j)
            (X j) (v_d j) (v_u j) (O j) (hmarg j) α (J j) (Good_d j) (Good_u j)
            (fun _ h => h.2) obs
        have hcomb : K_low * (marginal (PS.law j) (O j) obs ^ 2 / (s₀ j obs) ^ κ) ≤
            margPairedMass (cfg j) α (J j) (Good_d j) (Good_u j) obs :=
          le_trans hA0_ge hA0_le
        have hdiv_K : marginal (PS.law j) (O j) obs ^ 2 / (s₀ j obs) ^ κ ≤
            K_low⁻¹ * margPairedMass (cfg j) α (J j) (Good_d j) (Good_u j) obs := by
          have hm := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr (le_of_lt hKlow_pos))
          rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hKlow_pos), one_mul] at hm
        have hdiv_rho := div_le_div_of_nonneg_right hdiv_K (le_of_lt hrho_pos)
        calc marginal (PS.law j) (O j) obs *
                (marginal (PS.law j) (O j) obs / ((s₀ j obs) ^ κ * rhoRef (cfg j) obs))
            = (marginal (PS.law j) (O j) obs ^ 2 / (s₀ j obs) ^ κ) / rhoRef (cfg j) obs := by ring
          _ ≤ (K_low⁻¹ * margPairedMass (cfg j) α (J j) (Good_d j) (Good_u j) obs) /
                rhoRef (cfg j) obs := hdiv_rho
          _ = K_low⁻¹ * (margPairedMass (cfg j) α (J j) (Good_d j) (Good_u j) obs /
                rhoRef (cfg j) obs) := by ring
      · simp only [eq_false hg, ↓reduceIte, mul_zero]
        refine mul_nonneg (inv_nonneg.mpr (le_of_lt hKlow_pos)) ?_
        split_ifs with hcond
        · refine div_nonneg ?_ (le_of_lt (rhoRef_pos_of_sigmaObs_pos (cfg j) hcond.1).2.2.2)
          unfold margPairedMass
          refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
              Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
          split_ifs
          · exact mul_nonneg
              (mul_nonneg (margJointLaw_nonneg (cfg j) _)
                (Real.rpow_nonneg (le_of_lt (localWeight_pos (cfg j) α _ _)) _))
              (mul_nonneg (margJointLaw_nonneg (cfg j) _)
                (Real.rpow_nonneg (le_of_lt (localWeight_pos (cfg j) α _ _)) _))
          · exact le_rfl
        · exact le_rfl
    calc ∑ obs : ObsRec (cfg j), marginal (PS.law j) (O j) obs * ratio obs
        ≤ ∑ obs : ObsRec (cfg j), K_low⁻¹ *
            (if 0 < sigmaObs (cfg j) obs ∧ DirectDistinct obs.1.1 obs.2 then
              margPairedMass (cfg j) α (J j) (Good_d j) (Good_u j) obs / rhoRef (cfg j) obs
            else 0) := Finset.sum_le_sum fun obs _ => hpt obs
      _ = K_low⁻¹ * ∑ obs : ObsRec (cfg j),
            (if 0 < sigmaObs (cfg j) obs ∧ DirectDistinct obs.1.1 obs.2 then
              margPairedMass (cfg j) α (J j) (Good_d j) (Good_u j) obs / rhoRef (cfg j) obs
            else 0) := (Finset.mul_sum _ _ _).symm
      _ ≤ K_low⁻¹ * C_en := mul_le_mul_of_nonneg_left (hj_en j hjen) (inv_nonneg.mpr (le_of_lt hKlow_pos))
      _ = C_en / K_low := by rw [div_eq_mul_inv, mul_comm]
  have hloss4 : prob (PS.law j) (fun a => C_final ≤ ratio (O j a)) ≤ δ := by
    rw [prob_comp_eq_prob_marginal (PS.law j) (O j) (fun obs => C_final ≤ ratio obs)]
    have hmk := markov_subprob_div ((PS.isProb j).marginal (O j)).1 hratio_nn hCfinal_pos
    calc prob (marginal (PS.law j) (O j)) (fun obs => C_final ≤ ratio obs)
        ≤ expect (marginal (PS.law j) (O j)) ratio / C_final := hmk
      _ ≤ (C_en / K_low) / C_final := div_le_div_of_nonneg_right hexp_ratio (le_of_lt hCfinal_pos)
      _ ≤ (C_en / K_low + 1) / C_final :=
          div_le_div_of_nonneg_right (by linarith) (le_of_lt hCfinal_pos)
      _ = δ := by
          dsimp only [C_final]
          have hnum : (C_en / K_low + 1) ≠ 0 := ne_of_gt (by positivity)
          field_simp [hnum, ne_of_gt hδ]
  -- Step 7: combine the 4 bad events (`≤ 4 * δ ≤ ε₀`).
  have hcover :
      prob (PS.law j) (fun a =>
        E j a ∧ ¬(marginal (PS.law j) (O j) (O j a) ≤
          C_final * ((s₀ j (O j a)) ^ κ * rhoRef (cfg j) (O j a)) ∧
          1 ≤ s₀ j (O j a) ∧ s₀ j (O j a) ≤ tau j a)) ≤
      prob (PS.law j) (fun a => E j a ∧ ¬E₁ j a) +
      prob (PS.law j) (fun a => E₁ j a ∧
        (condProb (PS.law j) (E₁ j) (O j) (O j a) < δ ∨ tau j a < s₀ j (O j a))) +
      prob (PS.law j) (fun a =>
        (∃ i : Fin k_d, α_br < maxCondAtom (PS.law j) (E₁ j) (fun a' => v_d j a' i) (O j) (O j a)) ∨
        (∃ i : Fin k_u, α_br < maxCondAtom (PS.law j) (E₁ j) (fun a' => v_u j a' i) (O j) (O j a))) +
      prob (PS.law j) (fun a => C_final ≤ ratio (O j a)) := by
    have hsub :
        prob (PS.law j) (fun a =>
          E j a ∧ ¬(marginal (PS.law j) (O j) (O j a) ≤
            C_final * ((s₀ j (O j a)) ^ κ * rhoRef (cfg j) (O j a)) ∧
            1 ≤ s₀ j (O j a) ∧ s₀ j (O j a) ≤ tau j a)) ≤
        prob (PS.law j) (fun a =>
          (((E j a ∧ ¬E₁ j a) ∨
            (E₁ j a ∧ (condProb (PS.law j) (E₁ j) (O j) (O j a) < δ ∨ tau j a < s₀ j (O j a)))) ∨
            ((∃ i : Fin k_d, α_br < maxCondAtom (PS.law j) (E₁ j) (fun a' => v_d j a' i) (O j) (O j a)) ∨
             (∃ i : Fin k_u, α_br < maxCondAtom (PS.law j) (E₁ j) (fun a' => v_u j a' i) (O j) (O j a)))) ∨
          (C_final ≤ ratio (O j a))) := by
      refine prob_mono (PS.isProb j).1 fun a ⟨hE, hfail⟩ => ?_
      by_cases hE1 : E₁ j a
      · by_cases hq_bad : condProb (PS.law j) (E₁ j) (O j) (O j a) < δ ∨ tau j a < s₀ j (O j a)
        · exact Or.inl (Or.inl (Or.inr ⟨hE1, hq_bad⟩))
        · push Not at hq_bad
          rcases hq_bad with ⟨hcp_ge, hs₀_le_τ⟩
          by_cases ha_bad :
              (∃ i : Fin k_d, α_br < maxCondAtom (PS.law j) (E₁ j) (fun a' => v_d j a' i) (O j) (O j a)) ∨
              (∃ i : Fin k_u, α_br < maxCondAtom (PS.law j) (E₁ j) (fun a' => v_u j a' i) (O j) (O j a))
          · exact Or.inl (Or.inr ha_bad)
          · push Not at ha_bad
            right
            have hg : GoodObs j (O j a) := ⟨hcp_ge, ha_bad.1, ha_bad.2⟩
            have hspec := hs₀_spec j (O j a) hcp_ge
            have hs₀_ge1 : 1 ≤ s₀ j (O j a) := by
              rcases hspec.1 with ⟨a', hE1', _, hτ'⟩
              calc (1 : ℝ) ≤ (cfg j).S.DeltaScore (X j a') := (cfg j).S.one_le_DeltaScore _
                _ ≤ tau j a' := hΔX j a' hE1'.1
                _ = s₀ j (O j a) := hτ'
            have hσ_pos : 0 < sigmaObs (cfg j) (O j a) := by
              rw [← marginal_O_eq_sigmaObs (cfg j) (X j) (v_d j) (v_u j) (O j) (hmarg j) (O j a)]
              by_contra h0
              have heq : marginal (PS.law j) (O j) (O j a) = 0 :=
                le_antisymm (not_lt.mp h0) (marginal_nonneg (PS.isProb j).1 (O j) (O j a))
              have hcp0 : condProb (PS.law j) (E₁ j) (O j) (O j a) = 0 := by
                unfold condProb; rw [heq, div_zero]
              linarith
            have hrho_pos : 0 < rhoRef (cfg j) (O j a) :=
              (rhoRef_pos_of_sigmaObs_pos (cfg j) hσ_pos).2.2.2
            have hden_pos : 0 < (s₀ j (O j a)) ^ κ * rhoRef (cfg j) (O j a) :=
              mul_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hs₀_ge1) _) hrho_pos
            have hgt : C_final * ((s₀ j (O j a)) ^ κ * rhoRef (cfg j) (O j a)) <
                marginal (PS.law j) (O j) (O j a) := by
              by_contra hle; push Not at hle
              exact hfail ⟨hle, hs₀_ge1, hs₀_le_τ⟩
            dsimp only [ratio]
            simp only [eq_true hg, ↓reduceIte]
            exact le_of_lt ((lt_div_iff₀ hden_pos).mpr hgt)
      · exact Or.inl (Or.inl (Or.inl ⟨hE, hE1⟩))
    have h1 := prob_or_le (PS.isProb j).1
      (fun a => ((E j a ∧ ¬E₁ j a) ∨
          (E₁ j a ∧ (condProb (PS.law j) (E₁ j) (O j) (O j a) < δ ∨ tau j a < s₀ j (O j a)))) ∨
        ((∃ i : Fin k_d, α_br < maxCondAtom (PS.law j) (E₁ j) (fun a' => v_d j a' i) (O j) (O j a)) ∨
         (∃ i : Fin k_u, α_br < maxCondAtom (PS.law j) (E₁ j) (fun a' => v_u j a' i) (O j) (O j a))))
      (fun a => C_final ≤ ratio (O j a))
    have h2 := prob_or_le (PS.isProb j).1
      (fun a => (E j a ∧ ¬E₁ j a) ∨
        (E₁ j a ∧ (condProb (PS.law j) (E₁ j) (O j) (O j a) < δ ∨ tau j a < s₀ j (O j a))))
      (fun a => (∃ i : Fin k_d, α_br < maxCondAtom (PS.law j) (E₁ j) (fun a' => v_d j a' i) (O j) (O j a)) ∨
        (∃ i : Fin k_u, α_br < maxCondAtom (PS.law j) (E₁ j) (fun a' => v_u j a' i) (O j) (O j a)))
    have h3 := prob_or_le (PS.isProb j).1
      (fun a => E j a ∧ ¬E₁ j a)
      (fun a => E₁ j a ∧ (condProb (PS.law j) (E₁ j) (O j) (O j a) < δ ∨ tau j a < s₀ j (O j a)))
    linarith
  have h1 := hloss1 j hj1
  have h2 := hloss2 j
  have h3 := hloss3 j hj2
  have h4 := hloss4
  have h4δ : 4 * δ ≤ ε₀ := by dsimp only [δ]; linarith
  linarith

/-- **Lemma 7 (Comparison, `powers.tex`, eq. (10) `eq:comparison`):**
under the Section 5 marginal experiment around a centre `X` with `r₀` direct steps in `Ω`,
`m` distinguished direct steps `Y` (`1 ≤ m ≤ t = q - r₀`), `k_d` downward branches, and `k_u`
upward branches:
- `muComp (cfg j)` is a probability law on `Ω` depending ONLY on the unrestricted laws `cfg j`
  (independent of `E`, `tau`, and the loss tolerance);
- when `m = t`, `muComp (cfg j) = rho0 (cfg j)` is the product law with stationary `ν` on each
  of the `r₀` steps and one probability (`downwardCompLaw` / `upwardCompLaw`) per branch;
- outside arbitrarily small fixed loss on `E`,
  `σ(O) ≲ τ^κ * μ(Ω) * ∏_{i=1}^m ν(Y_i)` with `κ = (m / t) * (1 + α * k_d + 2 * γ * k_u)`. -/
theorem lemma_comparison {q r₀ m t k_d k_u : ℕ} {n : ℕ → ℕ}
    (cfg : ∀ j, ComparisonCfg (n j) q r₀ m t k_d k_u)
    {c_lo₀ c_hi₀ c_edge₀ : ℝ}
    (hc_lo₀ : 0 < c_lo₀) (hc_hi₀ : 0 < c_hi₀) (hc_edge₀ : 0 < c_edge₀)
    (hH_lo : ∀ j, c_lo₀ ≤ (cfg j).H.c_lo)
    (hH_hi : ∀ j, (cfg j).H.c_hi ≤ c_hi₀)
    (hH_edge : ∀ j, c_edge₀ ≤ (cfg j).H.c_edge)
    (hnp2 : m < t → ∃ c_np2 : ℝ, 0 < c_np2 ∧ ∃ j_np : ℕ,
      ∀ j ≥ j_np, c_np2 ≤ (n j : ℝ) * (cfg j).H.p ^ 2)
    {ξ : ℝ} (hξ : 0 ≤ ξ)
    (PS : ProbSeq)
    (X : ∀ j, PS.Ω j → Fin (n j))
    (v_d : ∀ j, PS.Ω j → Fin k_d → Fin (n j))
    (v_u : ∀ j, PS.Ω j → Fin k_u → Fin (n j))
    (O : ∀ j, PS.Ω j → ObsRec (cfg j))
    (hmarg : ∀ j, marginal (PS.law j) (fun a => (X j a, v_d j a, v_u j a, O j a)) =
      margJointLaw (cfg j))
    (E : ∀ j, PS.Ω j → Prop)
    (tau : ∀ j, PS.Ω j → ℝ)
    (hdistinct : ∀ j a, E j a → DirectDistinct (O j a).1.1 (O j a).2)
    (hΔX : ∀ j a, E j a → (cfg j).S.DeltaScore (X j a) ≤ tau j a)
    (hdown_sort : ∀ j a, E j a → ∀ i : Fin k_d,
      (cfg j).S.DeltaScore ((O j a).1.2.1 i).1 ≤ (cfg j).S.DeltaScore (X j a) ∧
      branchLogSlope (cfg j).H (cfg j).S (!(cfg j).b_X) ((cfg j).L_d i) ((O j a).1.2.1 i).2 (X j a) - ξ ≤
        branchLogSlope (cfg j).H (cfg j).S (!(cfg j).b_X) ((cfg j).L_d i) ((O j a).1.2.1 i).2
          ((O j a).1.2.1 i).1)
    (hup_Δ : ∀ j a, E j a → ∀ i : Fin k_u,
      (cfg j).S.DeltaScore ((O j a).1.2.2 i).1 ≤ tau j a)
    (hdiff_d : ∀ i : Fin k_d, IsDiffuse PS E (fun j a => v_d j a i) O)
    (hdiff_u : ∀ i : Fin k_u, IsDiffuse PS E (fun j a => v_u j a i) O) :
    (∀ j, IsProb (muComp (cfg j))) ∧
    (m = t → ∀ j, muComp (cfg j) = rho0 (cfg j)) ∧
    ArbitrarilySmallLoss PS E
      (fun j a => marginal (PS.law j) (O j) (O j a))
      (fun j a => (tau j a) ^ (comparisonKappa q (gamma q + ξ) m t k_d k_u) *
        (muComp (cfg j) (O j a).1 *
          ∏ i : Fin m, (cfg j).H.nuClass (!(cfg j).b_X) ((O j a).2 i))) := by
  refine ⟨fun j => muComp_isProb (cfg j), fun hmt j => muComp_eq_rho0_of_eq (cfg j) hmt, ?_⟩
  intro ε₀ hε₀
  obtain ⟨C, j₀, s₀, hC, hj₀⟩ := eq_quantile_bound cfg hc_lo₀ hc_hi₀ hc_edge₀
    hH_lo hH_hi hH_edge hnp2 hξ PS X v_d v_u O hmarg E tau
    hdistinct hΔX hdown_sort hup_Δ hdiff_d hdiff_u hε₀
  have hq2 : 2 ≤ q := (cfg 0).S.q_ge_two
  have hκ_nn : 0 ≤ comparisonKappa q (gamma q + ξ) m t k_d k_u :=
    comparisonKappa_nonneg hq2 (by linarith [gamma_pos hq2])
  refine ⟨C, hC, j₀, fun j hj => le_trans ?_ (hj₀ j hj)⟩
  refine prob_mono (PS.isProb j).1 fun a ⟨hE, hnot⟩ => ⟨hE, fun ⟨hle, hs1, hsle⟩ => hnot ?_⟩
  have hpow : (s₀ j (O j a)) ^ (comparisonKappa q (gamma q + ξ) m t k_d k_u) ≤
      (tau j a) ^ (comparisonKappa q (gamma q + ξ) m t k_d k_u) :=
    Real.rpow_le_rpow (le_trans zero_le_one hs1) hsle hκ_nn
  have hrho_nn : 0 ≤ rhoRef (cfg j) (O j a) := (rhoRef_isProb (cfg j)).1 (O j a)
  exact le_trans hle (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hrho_nn)
    (le_of_lt hC))

end ReturningToUnrestricted

end BalancedTreePowers
