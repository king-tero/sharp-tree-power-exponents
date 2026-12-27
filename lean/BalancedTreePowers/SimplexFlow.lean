import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Simplex Log-Coverage Maximizer and Bipartite Incidence Weight-Splitting

Self-contained analytical and combinatorial optimization engines for *One root neighbour
suffices for powers of balanced trees* (`powers.tex`):

* **Part A (§3.1, `eq:delta`):** Existence of a probability distribution `μ` on lists maximizing
  the coverage product `∏ x, W_μ(x)` (equivalently `∑ x, log W_μ(x)`) over the finite probability
  simplex, giving the directional-derivative inequality `∑_{cov x f} (W_μ(x))⁻¹ ≤ |C|`, together
  with the equal-mixture corollary (`μ_j = (μ* + unif)/2`) yielding `eq:delta`.
* **Part B (§5.2, `eq:flow`):** Continuous fractional splitting of nonnegative bipartite edge
  weights under the cut condition (proved via geometric Hahn–Banach separation on `U × Z → ℝ`
  plus a peeling induction on positive threshold values), integral rounding doubling capacities,
  the bounded-alternatives incidence splitting theorem, and the §5.2 Hölder cut inequality.
-/

namespace BalancedTreePowers

open Finset

/-! ### Part A: Finite-Simplex Log-Coverage Maximizer (§3.1) -/

/-- Coverage of `x : C` under a weight function `μ : L → ℝ` with respect to incidence `cov`. -/
def coverage {C L : Type*} [Fintype L] (cov : C → L → Prop) [DecidableRel cov]
    (μ : L → ℝ) (x : C) : ℝ :=
  ∑ f ∈ Finset.univ.filter (cov x), μ f

/-- The uniform probability distribution on a finite type `L`. -/
noncomputable def uniformDist (L : Type*) [Fintype L] : L → ℝ :=
  fun _ => (Fintype.card L : ℝ)⁻¹

lemma uniformDist_nonneg (L : Type*) [Fintype L] (f : L) : 0 ≤ uniformDist L f := by
  unfold uniformDist
  positivity

lemma uniformDist_sum (L : Type*) [Fintype L] [Nonempty L] :
    ∑ f : L, uniformDist L f = 1 := by
  unfold uniformDist
  have hL : (Fintype.card L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hL]

lemma coverage_uniformDist_pos {C L : Type*} [Fintype L] [Nonempty L]
    (cov : C → L → Prop) [DecidableRel cov] {x : C} (hx : ∃ f : L, cov x f) :
    0 < coverage cov (uniformDist L) x := by
  unfold coverage uniformDist
  rcases hx with ⟨f₀, hf₀⟩
  have hmem : f₀ ∈ Finset.univ.filter (cov x) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf₀⟩
  have hcard : 0 < (Finset.univ.filter (cov x)).card := Finset.card_pos.mpr ⟨f₀, hmem⟩
  have hL : 0 < (Fintype.card L : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [Finset.sum_const, nsmul_eq_mul]
  positivity

/-- Quadratic remainder bound for a finite product `∏ x ∈ s, (1 + t * a x)` on `t ∈ [0, 1]`. -/
private lemma prod_one_add_mul_approx {C : Type*} (s : Finset C) (a : C → ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      |∏ x ∈ s, (1 + t * a x) - (1 + t * ∑ x ∈ s, a x)| ≤ B * t ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty =>
    exact ⟨0, le_rfl, fun t _ _ => by simp⟩
  | @insert x s hx ih =>
    rcases ih with ⟨B, hB, hbound⟩
    let S : ℝ := ∑ y ∈ s, a y
    refine ⟨(1 + |a x|) * B + |a x * S|, by positivity, fun t ht0 ht1 => ?_⟩
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    set P : ℝ := ∏ y ∈ s, (1 + t * a y)
    have hsplit :
        (1 + t * a x) * P - (1 + t * (a x + S)) =
          (1 + t * a x) * (P - (1 + t * S)) + (a x * S) * t ^ 2 := by ring
    rw [hsplit]
    have h1 : |1 + t * a x| ≤ 1 + |a x| := by
      calc |1 + t * a x| ≤ |1| + |t * a x| := abs_add_le _ _
        _ = 1 + t * |a x| := by rw [abs_one, abs_mul, abs_of_nonneg ht0]
        _ ≤ 1 + 1 * |a x| := by gcongr
        _ = 1 + |a x| := by ring
    calc |(1 + t * a x) * (P - (1 + t * S)) + (a x * S) * t ^ 2|
        ≤ |(1 + t * a x) * (P - (1 + t * S))| + |(a x * S) * t ^ 2| := abs_add_le _ _
      _ = |1 + t * a x| * |P - (1 + t * S)| + |a x * S| * t ^ 2 := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg t)]
      _ ≤ (1 + |a x|) * (B * t ^ 2) + |a x * S| * t ^ 2 := by
            gcongr
            exact hbound t ht0 ht1
      _ = ((1 + |a x|) * B + |a x * S|) * t ^ 2 := by ring

/-- First-order optimality: if `∏ x ∈ s, (1 + t * a x) ≤ 1` for all `t ∈ [0, 1]`,
then `∑ x ∈ s, a x ≤ 0`. -/
private lemma sum_nonpos_of_prod_one_add_mul_le_one {C : Type*} (s : Finset C) (a : C → ℝ)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∏ x ∈ s, (1 + t * a x) ≤ 1) :
    ∑ x ∈ s, a x ≤ 0 := by
  by_contra hpos
  push Not at hpos
  set S : ℝ := ∑ x ∈ s, a x
  rcases prod_one_add_mul_approx s a with ⟨B, hB, hbound⟩
  let t : ℝ := min 1 (S / (2 * (B + 1)))
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hpos (by linarith))
  have ht1 : t ≤ 1 := min_le_left _ _
  have ht2 : t ≤ S / (2 * (B + 1)) := min_le_right _ _
  have hBt : B * t ≤ S / 2 := by
    have hmul : (2 * (B + 1)) * t ≤ S := by
      have hden : 0 < 2 * (B + 1) := by linarith
      exact (le_div_iff₀' hden).mp ht2
    nlinarith
  have hlow : 1 + t * S - B * t ^ 2 ≤ ∏ x ∈ s, (1 + t * a x) := by
    have hb := hbound t ht_pos.le ht1
    linarith [(abs_le.mp hb).1]
  have hup := h t ht_pos.le ht1
  have hBt2 : B * t ^ 2 ≤ (S / 2) * t := by
    calc B * t ^ 2 = (B * t) * t := by ring
      _ ≤ (S / 2) * t := mul_le_mul_of_nonneg_right hBt ht_pos.le
  nlinarith

/-- Finite-simplex log-coverage maximizer (`powers.tex` §3.1): given finite nonempty `C`, `L`
and an incidence `cov : C → L → Prop` covering every `x : C`, there exists a probability
distribution `μ` on `L` with strictly positive coverage everywhere such that every `f : L`
satisfies `∑_{cov x f} (W_μ(x))⁻¹ ≤ |C|`. -/
theorem exists_log_coverage_maximizer
    {C L : Type*} [Fintype C] [Nonempty C] [Fintype L] [Nonempty L]
    (cov : C → L → Prop) [DecidableRel cov]
    (hcov : ∀ x : C, ∃ f : L, cov x f) :
    ∃ μ : L → ℝ,
      (∀ f, 0 ≤ μ f) ∧
      (∑ f, μ f = 1) ∧
      (∀ x, 0 < coverage cov μ x) ∧
      (∀ f, ∑ x ∈ Finset.univ.filter (fun x => cov x f), (coverage cov μ x)⁻¹ ≤
        (Fintype.card C : ℝ)) := by
  classical
  let Δ : Set (L → ℝ) := {μ | (∀ f, 0 ≤ μ f) ∧ ∑ f, μ f = 1}
  have hΔ_sub : Δ ⊆ Set.univ.pi (fun _ : L => Set.Icc (0 : ℝ) 1) := by
    intro μ hμ f _
    refine ⟨hμ.1 f, ?_⟩
    calc μ f ≤ ∑ f' : L, μ f' :=
          Finset.single_le_sum (fun f' _ => hμ.1 f') (Finset.mem_univ f)
      _ = 1 := hμ.2
  have hΔ_closed : IsClosed Δ := by
    have h1 : IsClosed {μ : L → ℝ | ∀ f, 0 ≤ μ f} := by
      simpa only [Set.ofPred_forall] using
        isClosed_iInter fun f => isClosed_le continuous_const (continuous_apply f)
    have h2 : IsClosed {μ : L → ℝ | ∑ f : L, μ f = 1} :=
      isClosed_eq (continuous_finsetSum _ fun f _ => continuous_apply f) continuous_const
    exact h1.inter h2
  have hΔ_compact : IsCompact Δ :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hΔ_closed hΔ_sub
  have hunif_mem : uniformDist L ∈ Δ := ⟨uniformDist_nonneg L, uniformDist_sum L⟩
  let Φ : (L → ℝ) → ℝ := fun μ => ∏ x : C, coverage cov μ x
  have hΦ_cont : Continuous Φ :=
    continuous_finsetProd _ fun x _ =>
      continuous_finsetSum _ fun f _ => continuous_apply f
  obtain ⟨μ, hμ_mem, hμ_max⟩ := hΔ_compact.exists_isMaxOn ⟨uniformDist L, hunif_mem⟩
    hΦ_cont.continuousOn
  have hΦ_unif_pos : 0 < Φ (uniformDist L) :=
    Finset.prod_pos fun x _ => coverage_uniformDist_pos cov (hcov x)
  have hΦ_pos : 0 < Φ μ := lt_of_lt_of_le hΦ_unif_pos (hμ_max hunif_mem)
  have hW_pos : ∀ x : C, 0 < coverage cov μ x := by
    intro x
    have hnn : 0 ≤ coverage cov μ x :=
      Finset.sum_nonneg fun f _ => hμ_mem.1 f
    rcases lt_or_eq_of_le hnn with hpos | hzero
    · exact hpos
    · exfalso
      have hprod_zero : Φ μ = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ x) hzero.symm
      linarith
  refine ⟨μ, hμ_mem.1, hμ_mem.2, hW_pos, fun f => ?_⟩
  let a : C → ℝ := fun x => (if cov x f then (coverage cov μ x)⁻¹ else 0) - 1
  have hprod_le : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∏ x : C, (1 + t * a x) ≤ 1 := by
    intro t ht0 ht1
    let μt : L → ℝ := fun f' => (1 - t) * μ f' + t * (if f' = f then 1 else 0)
    have hμt_mem : μt ∈ Δ := by
      refine ⟨fun f' => ?_, ?_⟩
      · have h1 : 0 ≤ (1 - t) * μ f' := mul_nonneg (by linarith) (hμ_mem.1 f')
        have h2 : 0 ≤ t * (if f' = f then (1 : ℝ) else 0) := by
          split_ifs <;> positivity
        linarith
      · simp only [μt, Finset.sum_add_distrib, ← Finset.mul_sum, hμ_mem.2, mul_ite, mul_one,
          mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
    have hWt : ∀ x : C, coverage cov μt x = coverage cov μ x * (1 + t * a x) := by
      intro x
      have hWx_ne : coverage cov μ x ≠ 0 := (hW_pos x).ne'
      have hcov_μt : coverage cov μt x =
          (1 - t) * coverage cov μ x + t * (if cov x f then 1 else 0) := by
        unfold coverage
        simp only [μt, Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 2
        rw [Finset.sum_ite_eq']
        simp [Finset.mem_filter]
      rw [hcov_μt]
      simp only [a]
      by_cases hxf : cov x f <;> simp [hxf] <;> field_simp [hWx_ne] <;> ring
    have hΦt : Φ μt = Φ μ * ∏ x : C, (1 + t * a x) := by
      simp only [Φ, hWt, Finset.prod_mul_distrib]
    have hle : Φ μt ≤ Φ μ := hμ_max hμt_mem
    rw [hΦt] at hle
    nlinarith
  have hsum_nonpos : ∑ x : C, a x ≤ 0 :=
    sum_nonpos_of_prod_one_add_mul_le_one Finset.univ a hprod_le
  have hsum_eq :
      ∑ x : C, a x =
        (∑ x ∈ Finset.univ.filter (fun x => cov x f), (coverage cov μ x)⁻¹) -
          (Fintype.card C : ℝ) := by
    simp only [a, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, Finset.sum_filter]
  linarith

/-- Equal mixture of the log-coverage maximizer with the uniform law (`powers.tex` §3.1,
`eq:delta`): yields simultaneously the uniform coverage lower bound `W_unif(x) / 2 ≤ W_{μ_j}(x)`,
the reciprocal score bound `∑_{cov x f} (D_j x)⁻¹ ≤ 2 |C| p^j`, and the conditioned-list
denominator comparison. -/
theorem exists_mixed_coverage_law
    {C L : Type*} [Fintype C] [Nonempty C] [Fintype L] [Nonempty L]
    (cov : C → L → Prop) [DecidableRel cov]
    (hcov : ∀ x : C, ∃ f : L, cov x f)
    (p : ℝ) (hp : 0 < p) (j : ℕ) :
    ∃ μ : L → ℝ,
      (∀ f, 0 ≤ μ f) ∧
      (∑ f, μ f = 1) ∧
      (∀ x, coverage cov (uniformDist L) x / 2 ≤ coverage cov μ x) ∧
      (∀ x, 0 < coverage cov μ x) ∧
      (∀ f, ∑ x ∈ Finset.univ.filter (fun x => cov x f),
        (max (1 : ℝ) (coverage cov μ x / p ^ j))⁻¹ ≤ 2 * (Fintype.card C : ℝ) * p ^ j) := by
  obtain ⟨μstar, hμ_nn, hμ_sum, hμ_pos, hμ_opt⟩ := exists_log_coverage_maximizer cov hcov
  let μ : L → ℝ := fun f => (μstar f + uniformDist L f) / 2
  have hW_mix : ∀ x : C,
      coverage cov μ x = (coverage cov μstar x + coverage cov (uniformDist L) x) / 2 := by
    intro x
    unfold coverage
    simp only [μ, ← Finset.sum_div, Finset.sum_add_distrib]
  have hW_unif_nn : ∀ x : C, 0 ≤ coverage cov (uniformDist L) x :=
    fun x => (coverage_uniformDist_pos cov (hcov x)).le
  refine ⟨μ, ?_, ?_, ?_, ?_, ?_⟩
  · intro f
    dsimp only [μ]
    have h1 := hμ_nn f
    have h2 := uniformDist_nonneg L f
    linarith
  · simp only [μ, ← Finset.sum_div, Finset.sum_add_distrib, hμ_sum, uniformDist_sum L]
    norm_num
  · intro x
    rw [hW_mix x]
    linarith [(hμ_pos x).le]
  · intro x
    rw [hW_mix x]
    linarith [hμ_pos x, hW_unif_nn x]
  · intro f
    have hpj : 0 < p ^ j := pow_pos hp j
    calc ∑ x ∈ Finset.univ.filter (fun x => cov x f),
            (max (1 : ℝ) (coverage cov μ x / p ^ j))⁻¹
        ≤ ∑ x ∈ Finset.univ.filter (fun x => cov x f),
            (2 * p ^ j) * (coverage cov μstar x)⁻¹ := by
          refine Finset.sum_le_sum fun x _ => ?_
          have hWx : coverage cov μstar x / 2 ≤ coverage cov μ x := by
            rw [hW_mix x]; linarith [hW_unif_nn x]
          have hD : coverage cov μstar x / (2 * p ^ j) ≤
              max (1 : ℝ) (coverage cov μ x / p ^ j) := by
            calc coverage cov μstar x / (2 * p ^ j)
                = (coverage cov μstar x / 2) / p ^ j := by ring
              _ ≤ coverage cov μ x / p ^ j := div_le_div_of_nonneg_right hWx hpj.le
              _ ≤ max 1 (coverage cov μ x / p ^ j) := le_max_right _ _
          have hpos_lhs : 0 < coverage cov μstar x / (2 * p ^ j) :=
            div_pos (hμ_pos x) (by positivity)
          calc (max (1 : ℝ) (coverage cov μ x / p ^ j))⁻¹
              ≤ (coverage cov μstar x / (2 * p ^ j))⁻¹ :=
                inv_anti₀ hpos_lhs hD
            _ = (2 * p ^ j) * (coverage cov μstar x)⁻¹ := by
                rw [inv_div, div_eq_mul_inv]
      _ = (2 * p ^ j) * ∑ x ∈ Finset.univ.filter (fun x => cov x f),
            (coverage cov μstar x)⁻¹ := by rw [← Finset.mul_sum]
      _ ≤ (2 * p ^ j) * (Fintype.card C : ℝ) := by
            gcongr
            exact hμ_opt f
      _ = 2 * (Fintype.card C : ℝ) * p ^ j := by ring

/-- Conditioned-list mass upper bound (`powers.tex` §3.1): if `W_unif(x) ≥ c₀ p^j` with
`0 < c₀ ≤ 1` and `W_μ(x) ≥ W_unif(x) / 2`, then
`μ(f) / W_μ(x) ≤ (2 / c₀) * (p^j)⁻¹ * μ(f) / max 1 (W_μ(x) / p^j)`. -/
lemma conditioned_list_mass_le
    {w_unif w_mu mu_f p c₀ : ℝ} {j : ℕ}
    (hp : 0 < p) (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ 1)
    (hmu_nn : 0 ≤ mu_f)
    (hunif_ge : c₀ * p ^ j ≤ w_unif)
    (hmix_ge : w_unif / 2 ≤ w_mu) :
    mu_f / w_mu ≤ (2 / c₀) * (p ^ j)⁻¹ * mu_f / max (1 : ℝ) (w_mu / p ^ j) := by
  have hpj : 0 < p ^ j := pow_pos hp j
  have hD_pos : 0 < max (1 : ℝ) (w_mu / p ^ j) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hlow : (c₀ / 2) * p ^ j * max (1 : ℝ) (w_mu / p ^ j) ≤ w_mu := by
    rcases le_total (1 : ℝ) (w_mu / p ^ j) with h1 | h1
    · rw [max_eq_right h1]
      have hhalf : c₀ / 2 ≤ 1 := by linarith
      have hw_nn : 0 ≤ w_mu := by nlinarith
      calc (c₀ / 2) * p ^ j * (w_mu / p ^ j)
          = (c₀ / 2) * w_mu := by field_simp [hpj.ne']
        _ ≤ 1 * w_mu := by nlinarith
        _ = w_mu := one_mul _
    · rw [max_eq_left h1]
      linarith
  have hw_pos : 0 < w_mu := lt_of_lt_of_le (by positivity) hlow
  have hinv : w_mu⁻¹ ≤ ((c₀ / 2) * p ^ j * max (1 : ℝ) (w_mu / p ^ j))⁻¹ :=
    inv_anti₀ (by positivity) hlow
  calc mu_f / w_mu = mu_f * w_mu⁻¹ := div_eq_mul_inv _ _
    _ ≤ mu_f * ((c₀ / 2) * p ^ j * max (1 : ℝ) (w_mu / p ^ j))⁻¹ :=
          mul_le_mul_of_nonneg_left hinv hmu_nn
    _ = (2 / c₀) * (p ^ j)⁻¹ * mu_f / max (1 : ℝ) (w_mu / p ^ j) := by
          field_simp [hc₀_pos.ne', hpj.ne', hD_pos.ne']

/-! ### Part B: Bipartite Incidence Weight-Splitting (§5.2, `eq:flow`) -/

/-- Discrete peeling (layer-cake) bound: the bipartite 0–1 cut condition implies the
continuous min-weight inequality for all nonnegative potentials `α : U → ℝ`, `β : Z → ℝ`. -/
private lemma bipartite_layer_cake_bound
    {U Z : Type*} [Fintype U] [Fintype Z]
    (w : U → Z → ℝ) (capU : U → ℝ) (capZ : Z → ℝ)
    (hcut : ∀ (U' : Finset U) (Z' : Finset Z),
      ∑ g ∈ U', ∑ z ∈ Z', w g z ≤ (∑ g ∈ U', capU g) + (∑ z ∈ Z', capZ z)) :
    ∀ (n : ℕ) (α : U → ℝ) (β : Z → ℝ),
      (∀ g, 0 ≤ α g) → (∀ z, 0 ≤ β z) →
      ((Finset.univ.image α ∪ Finset.univ.image β).filter (fun r => 0 < r)).card ≤ n →
      ∑ g : U, ∑ z : Z, min (α g) (β z) * w g z ≤
        (∑ g : U, capU g * α g) + (∑ z : Z, capZ z * β z) := by
  classical
  intro n
  induction n with
  | zero =>
    intro α β hα hβ hcard
    have hP_empty :
        (Finset.univ.image α ∪ Finset.univ.image β).filter (fun r => 0 < r) = ∅ :=
      Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    have hα0 : ∀ g, α g = 0 := by
      intro g
      rcases lt_or_eq_of_le (hα g) with hpos | heq
      · exfalso
        have : α g ∈ (Finset.univ.image α ∪ Finset.univ.image β).filter (fun r => 0 < r) := by
          simp [hpos]
        rw [hP_empty] at this
        exact Finset.notMem_empty _ this
      · exact heq.symm
    have hβ0 : ∀ z, β z = 0 := by
      intro z
      rcases lt_or_eq_of_le (hβ z) with hpos | heq
      · exfalso
        have : β z ∈ (Finset.univ.image α ∪ Finset.univ.image β).filter (fun r => 0 < r) := by
          simp [hpos]
        rw [hP_empty] at this
        exact Finset.notMem_empty _ this
      · exact heq.symm
    simp [hα0, hβ0]
  | succ n ih =>
    intro α β hα hβ hcard
    let P : Finset ℝ := (Finset.univ.image α ∪ Finset.univ.image β).filter (fun r => 0 < r)
    by_cases hP : P.Nonempty
    · let t : ℝ := P.min' hP
      have ht_mem : t ∈ P := Finset.min'_mem P hP
      have ht_pos : 0 < t := (Finset.mem_filter.mp ht_mem).2
      have ht_le_α : ∀ g, 0 < α g → t ≤ α g := fun g hg =>
        Finset.min'_le P (α g) (by simp [P, hg])
      have ht_le_β : ∀ z, 0 < β z → t ≤ β z := fun z hz =>
        Finset.min'_le P (β z) (by simp [P, hz])
      let U' : Finset U := Finset.univ.filter (fun g => 0 < α g)
      let Z' : Finset Z := Finset.univ.filter (fun z => 0 < β z)
      let α' : U → ℝ := fun g => if 0 < α g then α g - t else 0
      let β' : Z → ℝ := fun z => if 0 < β z then β z - t else 0
      have hα' : ∀ g, 0 ≤ α' g := fun g => by
        dsimp [α']
        split_ifs with hg
        · linarith [ht_le_α g hg]
        · exact le_rfl
      have hβ' : ∀ z, 0 ≤ β' z := fun z => by
        dsimp [β']
        split_ifs with hz
        · linarith [ht_le_β z hz]
        · exact le_rfl
      let P' : Finset ℝ := (Finset.univ.image α' ∪ Finset.univ.image β').filter (fun r => 0 < r)
      have hP'_sub : P'.image (fun r => r + t) ⊆ P.erase t := by
        intro s hs
        rcases Finset.mem_image.mp hs with ⟨r, hr, rfl⟩
        rcases Finset.mem_filter.mp hr with ⟨hr_mem, hr_pos⟩
        refine Finset.mem_erase.mpr ⟨by linarith, ?_⟩
        rcases Finset.mem_union.mp hr_mem with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨g, _, hα'g⟩
          have hg_pos : 0 < α g := by
            by_contra hng
            simp only [α', hng, ↓reduceIte] at hα'g
            linarith
          have heq : r + t = α g := by
            simp only [α', hg_pos, ↓reduceIte] at hα'g
            linarith
          rw [heq]
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem α (Finset.mem_univ g)), hg_pos⟩
        · rcases Finset.mem_image.mp h2 with ⟨z, _, hβ'z⟩
          have hz_pos : 0 < β z := by
            by_contra hnz
            simp only [β', hnz, ↓reduceIte] at hβ'z
            linarith
          have heq : r + t = β z := by
            simp only [β', hz_pos, ↓reduceIte] at hβ'z
            linarith
          rw [heq]
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem β (Finset.mem_univ z)), hz_pos⟩
      have hP'_card : P'.card ≤ n := by
        have hPcard : P.card ≤ n + 1 := hcard
        have hinj : Function.Injective (fun r : ℝ => r + t) := fun _ _ h => add_right_cancel h
        have h1 : P'.card = (P'.image (fun r => r + t)).card :=
          (Finset.card_image_of_injective P' hinj).symm
        have h2 : (P'.image (fun r => r + t)).card ≤ (P.erase t).card :=
          Finset.card_le_card hP'_sub
        have h3 : (P.erase t).card = P.card - 1 := Finset.card_erase_of_mem ht_mem
        omega
      have hIH := ih α' β' hα' hβ' hP'_card
      have hcut_t :
          t * (∑ g ∈ U', ∑ z ∈ Z', w g z) ≤
            t * ((∑ g ∈ U', capU g) + (∑ z ∈ Z', capZ z)) :=
        mul_le_mul_of_nonneg_left (hcut U' Z') ht_pos.le
      have hmin_eq : ∀ g z,
          min (α g) (β z) = min (α' g) (β' z) + if g ∈ U' ∧ z ∈ Z' then t else 0 := by
        intro g z
        by_cases hg : 0 < α g <;> by_cases hz : 0 < β z
        · have hU' : g ∈ U' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩
          have hZ' : z ∈ Z' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
          simp only [α', β', hg, hz, hU', hZ', and_self, ↓reduceIte]
          rw [min_sub_sub_right]
          ring
        · have hβ0 : β z = 0 := le_antisymm (not_lt.mp hz) (hβ z)
          have hZ' : z ∉ Z' := by simp [Z', hz]
          simp only [α', β', hg, hz, hZ', and_false, ↓reduceIte, add_zero]
          rw [hβ0, min_eq_right (hα g), min_eq_right (by linarith [ht_le_α g hg])]
        · have hα0 : α g = 0 := le_antisymm (not_lt.mp hg) (hα g)
          have hU' : g ∉ U' := by simp [U', hg]
          simp only [α', β', hg, hz, hU', false_and, ↓reduceIte, add_zero]
          rw [hα0, min_eq_left (hβ z), min_eq_left (by linarith [ht_le_β z hz])]
        · have hα0 : α g = 0 := le_antisymm (not_lt.mp hg) (hα g)
          have hβ0 : β z = 0 := le_antisymm (not_lt.mp hz) (hβ z)
          have hU' : g ∉ U' := by simp [U', hg]
          simp only [α', β', hg, hz, hU', false_and, ↓reduceIte, add_zero]
          rw [hα0, hβ0]
      have hα_eq : ∀ g, α g = α' g + if g ∈ U' then t else 0 := by
        intro g
        by_cases hg : 0 < α g
        · have hU' : g ∈ U' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩
          simp only [α', hg, hU', ↓reduceIte]
          ring
        · have hα0 : α g = 0 := le_antisymm (not_lt.mp hg) (hα g)
          have hU' : g ∉ U' := by simp [U', hg]
          simp only [α', hg, hU', ↓reduceIte, add_zero]
          exact hα0
      have hβ_eq : ∀ z, β z = β' z + if z ∈ Z' then t else 0 := by
        intro z
        by_cases hz : 0 < β z
        · have hZ' : z ∈ Z' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
          simp only [β', hz, hZ', ↓reduceIte]
          ring
        · have hβ0 : β z = 0 := le_antisymm (not_lt.mp hz) (hβ z)
          have hZ' : z ∉ Z' := by simp [Z', hz]
          simp only [β', hz, hZ', ↓reduceIte, add_zero]
          exact hβ0
      have hlhs :
          ∑ g : U, ∑ z : Z, min (α g) (β z) * w g z =
            (∑ g : U, ∑ z : Z, min (α' g) (β' z) * w g z) +
              t * (∑ g ∈ U', ∑ z ∈ Z', w g z) := by
        calc ∑ g : U, ∑ z : Z, min (α g) (β z) * w g z
            = ∑ g : U, ∑ z : Z,
                (min (α' g) (β' z) * w g z + (if g ∈ U' ∧ z ∈ Z' then t * w g z else 0)) := by
              refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun z _ => ?_
              rw [hmin_eq g z, add_mul]
              split_ifs <;> ring
          _ = (∑ g : U, ∑ z : Z, min (α' g) (β' z) * w g z) +
                ∑ g : U, ∑ z : Z, (if g ∈ U' ∧ z ∈ Z' then t * w g z else 0) := by
              simp only [Finset.sum_add_distrib]
          _ = (∑ g : U, ∑ z : Z, min (α' g) (β' z) * w g z) +
                t * (∑ g ∈ U', ∑ z ∈ Z', w g z) := by
              congr 1
              rw [Finset.mul_sum]
              have hinner : ∀ g : U,
                  ∑ z : Z, (if g ∈ U' ∧ z ∈ Z' then t * w g z else 0) =
                    if g ∈ U' then t * ∑ z ∈ Z', w g z else 0 := by
                intro g
                by_cases hg : g ∈ U'
                · simp [hg, Finset.mul_sum]
                · simp [hg]
              simp only [hinner, Finset.sum_ite_mem, Finset.univ_inter]
      have hrhsU :
          ∑ g : U, capU g * α g = (∑ g : U, capU g * α' g) + t * (∑ g ∈ U', capU g) := by
        calc ∑ g : U, capU g * α g
            = ∑ g : U, (capU g * α' g + if g ∈ U' then t * capU g else 0) := by
              refine Finset.sum_congr rfl fun g _ => ?_
              rw [hα_eq g, mul_add]
              split_ifs <;> ring
          _ = (∑ g : U, capU g * α' g) + ∑ g : U, (if g ∈ U' then t * capU g else 0) :=
              Finset.sum_add_distrib
          _ = (∑ g : U, capU g * α' g) + t * (∑ g ∈ U', capU g) := by
              simp [Finset.mul_sum, Finset.sum_ite_mem]
      have hrhsZ :
          ∑ z : Z, capZ z * β z = (∑ z : Z, capZ z * β' z) + t * (∑ z ∈ Z', capZ z) := by
        calc ∑ z : Z, capZ z * β z
            = ∑ z : Z, (capZ z * β' z + if z ∈ Z' then t * capZ z else 0) := by
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [hβ_eq z, mul_add]
              split_ifs <;> ring
          _ = (∑ z : Z, capZ z * β' z) + ∑ z : Z, (if z ∈ Z' then t * capZ z else 0) :=
              Finset.sum_add_distrib
          _ = (∑ z : Z, capZ z * β' z) + t * (∑ z ∈ Z', capZ z) := by
              simp [Finset.mul_sum, Finset.sum_ite_mem]
      linarith
    · have hP0 : P.card ≤ n := by
        rw [Finset.not_nonempty_iff_eq_empty.mp hP, Finset.card_empty]
        exact Nat.zero_le n
      exact ih α β hα hβ hP0

/-- Helper: nonnegative maximum of a finite family of reals, attained either at `0` or at some
element of the index type. -/
private lemma exists_nonneg_max {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ i, c i ≤ M) ∧ (M = 0 ∨ ∃ i, c i = M) := by
  by_cases h : (Finset.univ : Finset ι).Nonempty
  · let m : ℝ := Finset.univ.sup' h c
    by_cases hm : 0 ≤ m
    · refine ⟨m, hm, fun i => Finset.le_sup' c (Finset.mem_univ i), Or.inr ?_⟩
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' h c
      exact ⟨i, hi.symm⟩
    · refine ⟨0, le_rfl, fun i => le_trans (Finset.le_sup' c (Finset.mem_univ i)) (le_of_not_ge hm),
        Or.inl rfl⟩
  · refine ⟨0, le_rfl, fun i => False.elim (h ⟨i, Finset.mem_univ i⟩), Or.inl rfl⟩

/-- Continuous fractional splitting of nonnegative bipartite edge weights (`powers.tex` §5.2):
under the cut condition `∀ U' Z', ∑_{g ∈ U', z ∈ Z'} w g z ≤ ∑_{g ∈ U'} capU g + ∑_{z ∈ Z'} capZ z`,
each weight `w g z` splits as `x g z + y g z` with `x, y ≥ 0`, row sums `≤ capU g`, and
column sums `≤ capZ z`. -/
theorem exists_bipartite_fractional_split
    {U Z : Type*} [Fintype U] [Fintype Z]
    (w : U → Z → ℝ) (capU : U → ℝ) (capZ : Z → ℝ)
    (hw : ∀ g z, 0 ≤ w g z) (hcapU : ∀ g, 0 ≤ capU g) (hcapZ : ∀ z, 0 ≤ capZ z)
    (hcut : ∀ (U' : Finset U) (Z' : Finset Z),
      ∑ g ∈ U', ∑ z ∈ Z', w g z ≤ (∑ g ∈ U', capU g) + (∑ z ∈ Z', capZ z)) :
    ∃ x y : U → Z → ℝ,
      (∀ g z, 0 ≤ x g z) ∧
      (∀ g z, 0 ≤ y g z) ∧
      (∀ g z, x g z + y g z = w g z) ∧
      (∀ g, ∑ z, x g z ≤ capU g) ∧
      (∀ z, ∑ g, y g z ≤ capZ z) := by
  classical
  let E := U × Z → ℝ
  let wVec : E := fun p => w p.1 p.2
  let Xset : Set E := {x | (∀ p, 0 ≤ x p) ∧ (∀ g, ∑ z : Z, x (g, z) ≤ capU g)}
  let Yset : Set E := {y | (∀ p, 0 ≤ y p) ∧ (∀ z, ∑ g : U, y (g, z) ≤ capZ z)}
  let Kset : Set E := (fun pq : E × E => pq.1 + pq.2) '' (Xset ×ˢ Yset)
  suffices hwK : wVec ∈ Kset by
    rcases hwK with ⟨⟨x, y⟩, ⟨hx, hy⟩, hxy⟩
    refine ⟨fun g z => x (g, z), fun g z => y (g, z),
      fun g z => hx.1 (g, z), fun g z => hy.1 (g, z), ?_, hx.2, hy.2⟩
    intro g z
    exact congrFun hxy (g, z)
  have hX_conv : Convex ℝ Xset := by
    intro x₁ hx₁ x₂ hx₂ a b ha hb hab
    refine ⟨fun p => add_nonneg (mul_nonneg ha (hx₁.1 p)) (mul_nonneg hb (hx₂.1 p)), fun g => ?_⟩
    have hsum :
        ∑ z : Z, (a • x₁ + b • x₂) (g, z) =
          a * (∑ z : Z, x₁ (g, z)) + b * (∑ z : Z, x₂ (g, z)) := by
      change ∑ z : Z, (a * x₁ (g, z) + b * x₂ (g, z)) = _
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hsum]
    calc a * (∑ z : Z, x₁ (g, z)) + b * (∑ z : Z, x₂ (g, z))
        ≤ a * capU g + b * capU g :=
          add_le_add (mul_le_mul_of_nonneg_left (hx₁.2 g) ha)
            (mul_le_mul_of_nonneg_left (hx₂.2 g) hb)
      _ = (a + b) * capU g := by ring
      _ = capU g := by rw [hab, one_mul]
  have hY_conv : Convex ℝ Yset := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    refine ⟨fun p => add_nonneg (mul_nonneg ha (hy₁.1 p)) (mul_nonneg hb (hy₂.1 p)), fun z => ?_⟩
    have hsum :
        ∑ g : U, (a • y₁ + b • y₂) (g, z) =
          a * (∑ g : U, y₁ (g, z)) + b * (∑ g : U, y₂ (g, z)) := by
      change ∑ g : U, (a * y₁ (g, z) + b * y₂ (g, z)) = _
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hsum]
    calc a * (∑ g : U, y₁ (g, z)) + b * (∑ g : U, y₂ (g, z))
        ≤ a * capZ z + b * capZ z :=
          add_le_add (mul_le_mul_of_nonneg_left (hy₁.2 z) ha)
            (mul_le_mul_of_nonneg_left (hy₂.2 z) hb)
      _ = (a + b) * capZ z := by ring
      _ = capZ z := by rw [hab, one_mul]
  have hK_conv : Convex ℝ Kset := by
    rw [show Kset = ((LinearMap.fst ℝ E E) + (LinearMap.snd ℝ E E)) '' (Xset ×ˢ Yset) from rfl]
    exact (hX_conv.prod hY_conv).linear_image _
  have hX_compact : IsCompact Xset := by
    have hclosed : IsClosed Xset := by
      have h1 : IsClosed {x : E | ∀ p, 0 ≤ x p} := by
        simpa only [Set.ofPred_forall] using
          isClosed_iInter fun p => isClosed_le continuous_const (continuous_apply p)
      have h2 : IsClosed {x : E | ∀ g, ∑ z : Z, x (g, z) ≤ capU g} := by
        simpa only [Set.ofPred_forall] using
          isClosed_iInter fun g =>
            isClosed_le (continuous_finsetSum _ fun z _ => continuous_apply (g, z)) continuous_const
      exact h1.inter h2
    have hsub : Xset ⊆ Set.univ.pi (fun p : U × Z => Set.Icc (0 : ℝ) (capU p.1)) := by
      intro x hx p _
      refine ⟨hx.1 p, ?_⟩
      calc x (p.1, p.2) ≤ ∑ z : Z, x (p.1, z) :=
            Finset.single_le_sum (fun z _ => hx.1 (p.1, z)) (Finset.mem_univ p.2)
        _ ≤ capU p.1 := hx.2 p.1
    exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub
  have hY_compact : IsCompact Yset := by
    have hclosed : IsClosed Yset := by
      have h1 : IsClosed {y : E | ∀ p, 0 ≤ y p} := by
        simpa only [Set.ofPred_forall] using
          isClosed_iInter fun p => isClosed_le continuous_const (continuous_apply p)
      have h2 : IsClosed {y : E | ∀ z, ∑ g : U, y (g, z) ≤ capZ z} := by
        simpa only [Set.ofPred_forall] using
          isClosed_iInter fun z =>
            isClosed_le (continuous_finsetSum _ fun g _ => continuous_apply (g, z)) continuous_const
      exact h1.inter h2
    have hsub : Yset ⊆ Set.univ.pi (fun p : U × Z => Set.Icc (0 : ℝ) (capZ p.2)) := by
      intro y hy p _
      refine ⟨hy.1 p, ?_⟩
      calc y (p.1, p.2) ≤ ∑ g : U, y (g, p.2) :=
            Finset.single_le_sum (fun g _ => hy.1 (g, p.2)) (Finset.mem_univ p.1)
        _ ≤ capZ p.2 := hy.2 p.2
    exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub
  have hK_closed : IsClosed Kset :=
    ((hX_compact.prod hY_compact).image continuous_add).isClosed
  by_contra hnot
  obtain ⟨f, u, hfK, hfw⟩ := geometric_hahn_banach_closed_point hK_conv hK_closed hnot
  let c : U → Z → ℝ := fun g z => f (Pi.single (g, z) (1 : ℝ))
  have hf_eval : ∀ v : E, f v = ∑ g : U, ∑ z : Z, c g z * v (g, z) := by
    intro v
    have hv : v = ∑ p : U × Z, v p • Pi.single p (1 : ℝ) := by
      ext q
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun z _ => ?_
    ring
  have hα_ex : ∀ g : U, ∃ M : ℝ, 0 ≤ M ∧ (∀ z : Z, c g z ≤ M) ∧ (M = 0 ∨ ∃ z, c g z = M) :=
    fun g => exists_nonneg_max (c g)
  choose α hα_nn hα_ge hα_att using hα_ex
  have hβ_ex : ∀ z : Z, ∃ M : ℝ, 0 ≤ M ∧ (∀ g : U, c g z ≤ M) ∧ (M = 0 ∨ ∃ g, c g z = M) :=
    fun z => exists_nonneg_max (fun g => c g z)
  choose β hβ_nn hβ_ge hβ_att using hβ_ex
  have hx0_ex : ∃ x₀ : E, x₀ ∈ Xset ∧
      ∑ g : U, ∑ z : Z, c g z * x₀ (g, z) = ∑ g : U, capU g * α g := by
    have hrow : ∀ g : U, ∃ r : Z → ℝ,
        (∀ z, 0 ≤ r z) ∧ (∑ z, r z ≤ capU g) ∧ (∑ z, c g z * r z = capU g * α g) := by
      intro g
      rcases hα_att g with h0 | ⟨z₀, hz₀⟩
      · exact ⟨fun _ => 0, fun _ => le_rfl, by simp [hcapU g], by simp [h0]⟩
      · refine ⟨fun z => if z = z₀ then capU g else 0,
          fun z => by dsimp only; split_ifs <;> [exact hcapU g; exact le_rfl],
          by simp, ?_⟩
        simp [hz₀, mul_comm]
    choose r hr_nn hr_sum hr_val using hrow
    refine ⟨fun p => r p.1 p.2, ⟨fun p => hr_nn p.1 p.2, hr_sum⟩, ?_⟩
    exact Finset.sum_congr rfl fun g _ => hr_val g
  have hy0_ex : ∃ y₀ : E, y₀ ∈ Yset ∧
      ∑ g : U, ∑ z : Z, c g z * y₀ (g, z) = ∑ z : Z, capZ z * β z := by
    have hcol : ∀ z : Z, ∃ s : U → ℝ,
        (∀ g, 0 ≤ s g) ∧ (∑ g, s g ≤ capZ z) ∧ (∑ g, c g z * s g = capZ z * β z) := by
      intro z
      rcases hβ_att z with h0 | ⟨g₀, hg₀⟩
      · exact ⟨fun _ => 0, fun _ => le_rfl, by simp [hcapZ z], by simp [h0]⟩
      · refine ⟨fun g => if g = g₀ then capZ z else 0,
          fun g => by dsimp only; split_ifs <;> [exact hcapZ z; exact le_rfl],
          by simp, ?_⟩
        simp [hg₀, mul_comm]
    choose s hs_nn hs_sum hs_val using hcol
    refine ⟨fun p => s p.2 p.1, ⟨fun p => hs_nn p.2 p.1, hs_sum⟩, ?_⟩
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ => hs_val z
  rcases hx0_ex with ⟨x₀, hx₀, hx₀_val⟩
  rcases hy0_ex with ⟨y₀, hy₀, hy₀_val⟩
  have hlt : (∑ g : U, capU g * α g) + (∑ z : Z, capZ z * β z) <
      ∑ g : U, ∑ z : Z, c g z * w g z := by
    have hmem : x₀ + y₀ ∈ Kset := ⟨(x₀, y₀), ⟨hx₀, hy₀⟩, rfl⟩
    have hsep : f (x₀ + y₀) < f wVec := lt_trans (hfK _ hmem) hfw
    rw [map_add, hf_eval x₀, hf_eval y₀, hf_eval wVec, hx₀_val, hy₀_val] at hsep
    exact hsep
  have hle_min : ∑ g : U, ∑ z : Z, c g z * w g z ≤
      ∑ g : U, ∑ z : Z, min (α g) (β z) * w g z :=
    Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun z _ =>
      mul_le_mul_of_nonneg_right (le_min (hα_ge g z) (hβ_ge z g)) (hw g z)
  have hle_cap : ∑ g : U, ∑ z : Z, min (α g) (β z) * w g z ≤
      (∑ g : U, capU g * α g) + (∑ z : Z, capZ z * β z) :=
    bipartite_layer_cake_bound w capU capZ hcut _ α β hα_nn hβ_nn le_rfl
  linarith

/-- Integral rounding of bipartite weight splitting: assigning each pair `(g, z)` to whichever
endpoint received at least half of its fractional weight doubles the row and column capacities. -/
theorem exists_bipartite_integral_split
    {U Z : Type*} [Fintype U] [Fintype Z] [DecidableEq Z]
    (w : U → Z → ℝ) (capU : U → ℝ) (capZ : Z → ℝ)
    (hw : ∀ g z, 0 ≤ w g z) (hcapU : ∀ g, 0 ≤ capU g) (hcapZ : ∀ z, 0 ≤ capZ z)
    (hcut : ∀ (U' : Finset U) (Z' : Finset Z),
      ∑ g ∈ U', ∑ z ∈ Z', w g z ≤ (∑ g ∈ U', capU g) + (∑ z ∈ Z', capZ z)) :
    ∃ J : U → Finset Z,
      (∀ g, ∑ z ∈ J g, w g z ≤ 2 * capU g) ∧
      (∀ z, ∑ g ∈ Finset.univ.filter (fun g => z ∉ J g), w g z ≤ 2 * capZ z) := by
  classical
  obtain ⟨x, y, hx_nn, hy_nn, hxy, hx_cap, hy_cap⟩ :=
    exists_bipartite_fractional_split w capU capZ hw hcapU hcapZ hcut
  let J : U → Finset Z := fun g => Finset.univ.filter (fun z => y g z ≤ x g z)
  refine ⟨J, fun g => ?_, fun z => ?_⟩
  · calc ∑ z ∈ J g, w g z
        ≤ ∑ z ∈ J g, (2 * x g z) := by
          refine Finset.sum_le_sum fun z hz => ?_
          have hle : y g z ≤ x g z := (Finset.mem_filter.mp hz).2
          linarith [hxy g z]
      _ = 2 * ∑ z ∈ J g, x g z := by rw [← Finset.mul_sum]
      _ ≤ 2 * ∑ z : Z, x g z :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg (hx_nn g)) (by norm_num)
      _ ≤ 2 * capU g := by gcongr; exact hx_cap g
  · calc ∑ g ∈ Finset.univ.filter (fun g => z ∉ J g), w g z
        ≤ ∑ g ∈ Finset.univ.filter (fun g => z ∉ J g), (2 * y g z) := by
          refine Finset.sum_le_sum fun g hg => ?_
          have hnot : z ∉ J g := (Finset.mem_filter.mp hg).2
          have hlt : x g z < y g z := by
            simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
            exact hnot
          linarith [hxy g z]
      _ = 2 * ∑ g ∈ Finset.univ.filter (fun g => z ∉ J g), y g z := by rw [← Finset.mul_sum]
      _ ≤ 2 * ∑ g : U, y g z :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg (fun g => hy_nn g z))
            (by norm_num)
      _ ≤ 2 * capZ z := by gcongr; exact hy_cap z

/-- Bipartite incidence weight-splitting (`powers.tex` §5.2): splits all incident pairs `(g, z)`
into row-assigned (`z ∈ J g`) and column-assigned (`z ∉ J g`), doubling row and column
capacities. -/
theorem exists_bipartite_incidence_split
    {U Z : Type*} [Fintype U] [Fintype Z] [DecidableEq Z]
    (adj : U → Z → Prop) [DecidableRel adj]
    (a capU : U → ℝ) (capZ : ℝ)
    (ha : ∀ g, 0 ≤ a g) (hcapU : ∀ g, 0 ≤ capU g) (hcapZ : 0 ≤ capZ)
    (hcut : ∀ (U' : Finset U) (Z' : Finset Z),
      ∑ g ∈ U', a g * ((Z'.filter (adj g)).card : ℝ) ≤
        (∑ g ∈ U', capU g) + capZ * (Z'.card : ℝ)) :
    ∃ J : U → Finset Z,
      (∀ g, ∀ z ∈ J g, adj g z) ∧
      (∀ g, ∑ _z ∈ J g, a g ≤ 2 * capU g) ∧
      (∀ z, ∑ g ∈ Finset.univ.filter (fun g => adj g z ∧ z ∉ J g), a g ≤ 2 * capZ) := by
  let w : U → Z → ℝ := fun g z => if adj g z then a g else 0
  have hw : ∀ g z, 0 ≤ w g z := fun g z => by
    dsimp [w]; split_ifs <;> [exact ha g; exact le_rfl]
  have hcut' : ∀ (U' : Finset U) (Z' : Finset Z),
      ∑ g ∈ U', ∑ z ∈ Z', w g z ≤ (∑ g ∈ U', capU g) + (∑ _z ∈ Z', capZ) := by
    intro U' Z'
    have hlhs : ∑ g ∈ U', ∑ z ∈ Z', w g z = ∑ g ∈ U', a g * ((Z'.filter (adj g)).card : ℝ) := by
      refine Finset.sum_congr rfl fun g _ => ?_
      dsimp only [w]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hrhs : ∑ _z ∈ Z', capZ = capZ * (Z'.card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hlhs, hrhs]
    exact hcut U' Z'
  obtain ⟨J₀, hJ₀U, hJ₀Z⟩ :=
    exists_bipartite_integral_split w capU (fun _ => capZ) hw hcapU (fun _ => hcapZ) hcut'
  let J : U → Finset Z := fun g => (J₀ g).filter (adj g)
  refine ⟨J, fun g z hz => (Finset.mem_filter.mp hz).2, fun g => ?_, fun z => ?_⟩
  · have hsum_eq : ∑ z ∈ J g, a g = ∑ z ∈ J₀ g, w g z := by
      dsimp only [J, w]
      rw [Finset.sum_filter]
    rw [hsum_eq]
    exact hJ₀U g
  · have hsum_eq :
        ∑ g ∈ Finset.univ.filter (fun g => adj g z ∧ z ∉ J g), a g =
          ∑ g ∈ Finset.univ.filter (fun g => z ∉ J₀ g), w g z := by
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun g _ => ?_
      by_cases hadj : adj g z
      · have hmem : z ∈ J g ↔ z ∈ J₀ g := by simp [J, hadj]
        simp [w, hadj, hmem]
      · simp [w, hadj]
    rw [hsum_eq]
    exact hJ₀Z z

/-- Bounded list of alternatives (`powers.tex` §5.2, `eq:flow`): when row capacities take the
form `capU g = C_row * a g` with `a g > 0`, every row receives at most `2 * C_row` assigned
columns `J g`, while every column receives residual weight at most `2 * C_col`. -/
theorem exists_bounded_alternatives_split
    {U Z : Type*} [Fintype U] [Fintype Z] [DecidableEq Z]
    (adj : U → Z → Prop) [DecidableRel adj]
    (a : U → ℝ) (C_row C_col : ℝ)
    (ha : ∀ g, 0 < a g) (hCrow : 0 ≤ C_row) (hCcol : 0 ≤ C_col)
    (hcut : ∀ (U' : Finset U) (Z' : Finset Z),
      ∑ g ∈ U', a g * ((Z'.filter (adj g)).card : ℝ) ≤
        C_row * (∑ g ∈ U', a g) + C_col * (Z'.card : ℝ)) :
    ∃ J : U → Finset Z,
      (∀ g, ∀ z ∈ J g, adj g z) ∧
      (∀ g, ((J g).card : ℝ) ≤ 2 * C_row) ∧
      (∀ z, ∑ g ∈ Finset.univ.filter (fun g => adj g z ∧ z ∉ J g), a g ≤ 2 * C_col) := by
  have hcut' : ∀ (U' : Finset U) (Z' : Finset Z),
      ∑ g ∈ U', a g * ((Z'.filter (adj g)).card : ℝ) ≤
        (∑ g ∈ U', C_row * a g) + C_col * (Z'.card : ℝ) := by
    intro U' Z'
    rw [← Finset.mul_sum]
    exact hcut U' Z'
  obtain ⟨J, hJ_adj, hJ_row, hJ_col⟩ :=
    exists_bipartite_incidence_split adj a (fun g => C_row * a g) C_col
      (fun g => (ha g).le) (fun g => mul_nonneg hCrow (ha g).le) hCcol hcut'
  refine ⟨J, hJ_adj, fun g => ?_, hJ_col⟩
  have hrow := hJ_row g
  rw [Finset.sum_const, nsmul_eq_mul] at hrow
  have hpos : 0 < a g := ha g
  nlinarith

/-- Elementary binomial root bound used in `powers.tex` §5.2:
for `m ≥ 1` and `u : ℕ`, `(u : ℝ) ≤ (m + 1 : ℝ) + ((m! * u.choose m : ℕ) : ℝ) ^ (1 / (m : ℝ))`. -/
lemma nat_le_add_choose_rpow {m : ℕ} (hm : 1 ≤ m) (u : ℕ) :
    (u : ℝ) ≤ (m + 1 : ℝ) + ((m.factorial * u.choose m : ℕ) : ℝ) ^ (1 / (m : ℝ)) := by
  by_cases hu : u ≤ m + 1
  · have h1 : (u : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast hu
    have h2 : (0 : ℝ) ≤ ((m.factorial * u.choose m : ℕ) : ℝ) ^ (1 / (m : ℝ)) := by positivity
    linarith
  · push Not at hu
    have hdesc : (u - m) ^ m ≤ u.descFactorial m := by
      have haux : ∀ k : ℕ, k ≤ m → (u - m) ^ k ≤ u.descFactorial k := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', Nat.descFactorial_succ]
          have hstep : u - m ≤ u - k := by omega
          exact Nat.mul_le_mul hstep (ih (by omega))
      exact haux m le_rfl
    have hfac : u.descFactorial m = m.factorial * u.choose m :=
      Nat.descFactorial_eq_factorial_mul_choose u m
    rw [hfac] at hdesc
    have hdescR : ((u - m : ℕ) : ℝ) ^ (m : ℝ) ≤ ((m.factorial * u.choose m : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hdesc
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpow := Real.rpow_le_rpow (by positivity) hdescR (by positivity : 0 ≤ 1 / (m : ℝ))
    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hm_pos.ne', Real.rpow_one] at hpow
    have hsub : (u : ℝ) - (m : ℝ) = ((u - m : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
    linarith

/-- Hölder cut-condition deduction (`powers.tex` §5.2, lines 866–882):
from `∑_{g ∈ U'} C(u_g, q - 1) / Δ(g) ≤ B * |Z'|^(q - 1)` with `q ≥ 2`, `γ = 1 / (q - 1)`,
`a(g) = Δ(g)^(-γ)`, and `|U| ≤ M`, deduce the bipartite cut condition
`∑_{g ∈ U'} a(g) u_g ≤ q ∑_{g ∈ U'} a(g) + ((q - 1)!)^γ M^(1 - γ) B^γ |Z'|`. -/
theorem bipartite_cut_of_choose_bound
    {U Z : Type*} [Fintype U] [Fintype Z]
    (adj : U → Z → Prop) [DecidableRel adj]
    {q : ℕ} (hq : 2 ≤ q)
    (Δ : U → ℝ) (hΔ : ∀ g, 0 < Δ g)
    (B M : ℝ) (hB : 0 ≤ B) (hM : (Fintype.card U : ℝ) ≤ M)
    (hchoose : ∀ (U' : Finset U) (Z' : Finset Z),
      ∑ g ∈ U', (((Z'.filter (adj g)).card.choose (q - 1) : ℕ) : ℝ) / Δ g ≤
        B * (Z'.card : ℝ) ^ (q - 1)) :
    ∀ (U' : Finset U) (Z' : Finset Z),
      let γ : ℝ := 1 / ((q : ℝ) - 1)
      let a : U → ℝ := fun g => (Δ g) ^ (-γ)
      ∑ g ∈ U', a g * ((Z'.filter (adj g)).card : ℝ) ≤
        (q : ℝ) * (∑ g ∈ U', a g) +
          (((q - 1).factorial : ℝ) ^ γ * M ^ (1 - γ) * B ^ γ) * (Z'.card : ℝ) := by
  intro U' Z'
  dsimp only
  set m : ℕ := q - 1
  have hm : 1 ≤ m := by omega
  have hm_cast : (m : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  set γ : ℝ := 1 / (m : ℝ)
  have hγ_eq : 1 / ((q : ℝ) - 1) = γ := by rw [← hm_cast]
  rw [hγ_eq]
  have hγ_pos : 0 < γ := by positivity
  have hγ_le1 : γ ≤ 1 := by
    rw [show γ = 1 / (m : ℝ) from rfl, div_le_one hm_pos]
    exact_mod_cast hm
  have hM_nn : 0 ≤ M := le_trans (Nat.cast_nonneg _) hM
  let a : U → ℝ := fun g => (Δ g) ^ (-γ)
  have ha_nn : ∀ g, 0 ≤ a g := fun g => Real.rpow_nonneg (hΔ g).le _
  have hfac_pos : (0 : ℝ) < ((m.factorial : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hterm : ∀ g ∈ U',
      a g * ((Z'.filter (adj g)).card : ℝ) ≤
        (q : ℝ) * a g +
          ((m.factorial : ℝ) ^ γ) *
            (((Z'.filter (adj g)).card.choose m : ℝ) / Δ g) ^ γ := by
    intro g _
    have hnat := nat_le_add_choose_rpow hm (Z'.filter (adj g)).card
    have hq_eq : (m : ℝ) + 1 = (q : ℝ) := by linarith [hm_cast]
    rw [hq_eq] at hnat
    have hmul := mul_le_mul_of_nonneg_left hnat (ha_nn g)
    have hrew :
        a g * (((m.factorial * (Z'.filter (adj g)).card.choose m : ℕ) : ℝ) ^ γ) =
          (m.factorial : ℝ) ^ γ * (((Z'.filter (adj g)).card.choose m : ℝ) / Δ g) ^ γ := by
      have hcast : ((m.factorial * (Z'.filter (adj g)).card.choose m : ℕ) : ℝ) =
          (m.factorial : ℝ) * ((Z'.filter (adj g)).card.choose m : ℝ) := by push_cast; rfl
      rw [hcast, Real.mul_rpow hfac_pos.le (Nat.cast_nonneg _),
        Real.div_rpow (Nat.cast_nonneg _) (hΔ g).le]
      simp only [a, Real.rpow_neg (hΔ g).le, div_eq_mul_inv]
      ring
    linarith [mul_add (a g) (q : ℝ)
      (((m.factorial * (Z'.filter (adj g)).card.choose m : ℕ) : ℝ) ^ γ)]
  have hstep1 :
      ∑ g ∈ U', a g * ((Z'.filter (adj g)).card : ℝ) ≤
        (q : ℝ) * (∑ g ∈ U', a g) +
          (m.factorial : ℝ) ^ γ *
            ∑ g ∈ U', (((Z'.filter (adj g)).card.choose m : ℝ) / Δ g) ^ γ := by
    calc ∑ g ∈ U', a g * ((Z'.filter (adj g)).card : ℝ)
        ≤ ∑ g ∈ U', ((q : ℝ) * a g +
            (m.factorial : ℝ) ^ γ *
              (((Z'.filter (adj g)).card.choose m : ℝ) / Δ g) ^ γ) :=
          Finset.sum_le_sum hterm
      _ = (q : ℝ) * (∑ g ∈ U', a g) +
            (m.factorial : ℝ) ^ γ *
              ∑ g ∈ U', (((Z'.filter (adj g)).card.choose m : ℝ) / Δ g) ^ γ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hholder :
      ∑ g ∈ U', (((Z'.filter (adj g)).card.choose m : ℝ) / Δ g) ^ γ ≤
        M ^ (1 - γ) * B ^ γ * (Z'.card : ℝ) := by
    have hU'_le_M : (U'.card : ℝ) ≤ M :=
      le_trans (by exact_mod_cast Finset.card_le_univ U') hM
    have hch := hchoose U' Z'
    have hsum_pow :
        ∑ g ∈ U', (((Z'.filter (adj g)).card.choose m : ℝ) / Δ g) ^ γ ≤
          (U'.card : ℝ) ^ (1 - γ) *
            (∑ g ∈ U', (((Z'.filter (adj g)).card.choose m : ℝ) / Δ g)) ^ γ := by
      by_cases hm1 : m = 1
      · have hγ1 : γ = 1 := by simp [γ, hm1]
        simp [hγ1]
      · have hm2 : 2 ≤ m := by omega
        have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
          linarith
        have hconj : Real.HolderConjugate ((m : ℝ) / ((m : ℝ) - 1)) (m : ℝ) := by
          refine Real.holderConjugate_iff.mpr ⟨?_, ?_⟩
          · rw [one_lt_div hm1_pos]
            linarith
          · field_simp [hm_pos.ne', hm1_pos.ne']
            ring
        have hinner := Real.inner_le_Lp_mul_Lq U'
          (fun _ : U => (1 : ℝ))
          (fun g : U => (((Z'.filter (adj g)).card.choose m : ℝ) / Δ g) ^ γ) hconj
        have hlhs_eq :
            ∑ g ∈ U', (1 : ℝ) * (((Z'.filter (adj g)).card.choose m : ℝ) / Δ g) ^ γ =
              ∑ g ∈ U', (((Z'.filter (adj g)).card.choose m : ℝ) / Δ g) ^ γ := by
          simp
        rw [hlhs_eq] at hinner
        have hexp1 : 1 / ((m : ℝ) / ((m : ℝ) - 1)) = 1 - γ := by
          dsimp [γ]
          field_simp [hm_pos.ne', hm1_pos.ne']
        have hfirst :
            (∑ _g ∈ U', |(1 : ℝ)| ^ ((m : ℝ) / ((m : ℝ) - 1))) ^ (1 / ((m : ℝ) / ((m : ℝ) - 1))) =
              (U'.card : ℝ) ^ (1 - γ) := by
          rw [hexp1]
          simp [Finset.sum_const, nsmul_eq_mul]
        have hsecond :
            (∑ g ∈ U', |(((Z'.filter (adj g)).card.choose m : ℝ) / Δ g) ^ γ| ^ (m : ℝ)) ^
                (1 / (m : ℝ)) =
              (∑ g ∈ U', (((Z'.filter (adj g)).card.choose m : ℝ) / Δ g)) ^ γ := by
          congr 1
          refine Finset.sum_congr rfl fun g _ => ?_
          have hnn : 0 ≤ (((Z'.filter (adj g)).card.choose m : ℝ) / Δ g) :=
            div_nonneg (Nat.cast_nonneg _) (hΔ g).le
          rw [abs_of_nonneg (Real.rpow_nonneg hnn _), ← Real.rpow_mul hnn,
            show γ * (m : ℝ) = 1 from one_div_mul_cancel hm_pos.ne', Real.rpow_one]
        rw [hfirst, hsecond] at hinner
        exact hinner
    have hMpow : (U'.card : ℝ) ^ (1 - γ) ≤ M ^ (1 - γ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hU'_le_M (by linarith)
    have hBpow :
        (∑ g ∈ U', (((Z'.filter (adj g)).card.choose m : ℝ) / Δ g)) ^ γ ≤
          B ^ γ * (Z'.card : ℝ) := by
      have hsum_nn : 0 ≤ ∑ g ∈ U', (((Z'.filter (adj g)).card.choose m : ℝ) / Δ g) :=
        Finset.sum_nonneg fun g _ => div_nonneg (Nat.cast_nonneg _) (hΔ g).le
      calc (∑ g ∈ U', (((Z'.filter (adj g)).card.choose m : ℝ) / Δ g)) ^ γ
          ≤ (B * (Z'.card : ℝ) ^ m) ^ γ :=
            Real.rpow_le_rpow hsum_nn hch hγ_pos.le
        _ = B ^ γ * ((Z'.card : ℝ) ^ m) ^ γ :=
            Real.mul_rpow hB (pow_nonneg (Nat.cast_nonneg _) m)
        _ = B ^ γ * (Z'.card : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
              show (m : ℝ) * γ = 1 from mul_one_div_cancel hm_pos.ne', Real.rpow_one]
    calc ∑ g ∈ U', (((Z'.filter (adj g)).card.choose m : ℝ) / Δ g) ^ γ
        ≤ (U'.card : ℝ) ^ (1 - γ) *
            (∑ g ∈ U', (((Z'.filter (adj g)).card.choose m : ℝ) / Δ g)) ^ γ := hsum_pow
      _ ≤ M ^ (1 - γ) * (B ^ γ * (Z'.card : ℝ)) :=
            mul_le_mul hMpow hBpow (Real.rpow_nonneg
              (Finset.sum_nonneg fun g _ => div_nonneg (Nat.cast_nonneg _) (hΔ g).le) _)
              (Real.rpow_nonneg hM_nn _)
      _ = M ^ (1 - γ) * B ^ γ * (Z'.card : ℝ) := by ring
  have hfac_pow_nn : 0 ≤ (m.factorial : ℝ) ^ γ := Real.rpow_nonneg hfac_pos.le _
  calc ∑ g ∈ U', a g * ((Z'.filter (adj g)).card : ℝ)
      ≤ (q : ℝ) * (∑ g ∈ U', a g) +
          (m.factorial : ℝ) ^ γ *
            ∑ g ∈ U', (((Z'.filter (adj g)).card.choose m : ℝ) / Δ g) ^ γ := hstep1
    _ ≤ (q : ℝ) * (∑ g ∈ U', a g) +
          (m.factorial : ℝ) ^ γ * (M ^ (1 - γ) * B ^ γ * (Z'.card : ℝ)) := by
        gcongr
    _ = (q : ℝ) * (∑ g ∈ U', a g) +
          ((m.factorial : ℝ) ^ γ * M ^ (1 - γ) * B ^ γ) * (Z'.card : ℝ) := by ring

end BalancedTreePowers
