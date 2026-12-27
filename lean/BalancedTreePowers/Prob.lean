import BalancedTreePowers.Defs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Support Probability Algebra and Asymptotic Tools

Reusable finite-support probability/subprobability toolkit for *One root neighbour suffices
for powers of balanced trees* (`powers.tex`, Sections 2–8 and Appendix A). All sums are
finite sums over `Fintype` in `ℝ` (no measure theory).

## Main Definitions and Theorems

* `IsSubProb`, `IsProb`, `prob`, `restrict`, `expect`, `marginal`, `prodLaw`, `mixLaw`,
  `kernelBind`.
* `condProb`, `condAtom`, `maxCondAtom`, `bestPredSuccess`, with exact deterministic
  predictor characterization (`prob_predict_le_bestPredSuccess`,
  `exists_predictor_eq_bestPredSuccess`), factor monotonicity (`bestPredSuccess_le_of_factor`),
  and randomized predictor derandomization (`exists_det_predictor_of_rand`).
* `markov_subprob`, `markov_subprob_div`, `markov_subprob_lt`, `markov_subprob_restrict`.
* `tail_observation_upper`, `tail_observation_lower`, `tail_observation_lower_binned` (§3.3, §4.1).
* `cond_quantile_exists`, `cond_quantile_global` (§5.6).
* `holder_finite_sum`, `holder_rpow_weighted`, `cauchy_schwarz_finite_sum`,
  `cauchy_schwarz_div_sqrt`, `sum_mul_sqrt_le` (§5.2, §5.3, §5.5).
* `subseq_of_finite_choice`, `subseq_of_fin_choice`, `exists_maximal_along_subseq`.
* Elementary comparisons from §6.1: `expect_inv_likelihoodRatio_le_one`,
  `expect_comparison_ratio_le_one`, `sum_ratio_le_sum`, `prune_low_cond_mass_loss`,
  `marginal_le_inv_mul_prob_of_condProb_ge`.
* Asymptotic sequence framework: `GraphSeq`, `ProbSeq`, `PositiveEvent`, `IsDiffuse`,
  `HoldsOutsideSmallLoss`, `ArbitrarilySmallLoss`, with subsequence and failure-extraction
  lemmas.
-/

namespace BalancedTreePowers

open Finset Filter

/-! ### Finite-Support Subprobabilities, Probabilities, Expectations, and Marginals -/

/-- A nonnegative real-valued weight on a finite type with total mass at most `1`. -/
def IsSubProb {α : Type*} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ ∑ a, p a ≤ 1

/-- A nonnegative real-valued probability distribution on a finite type (total mass `1`). -/
def IsProb {α : Type*} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

lemma IsProb.isSubProb {α : Type*} [Fintype α] {p : α → ℝ} (hp : IsProb p) : IsSubProb p :=
  ⟨hp.1, le_of_eq hp.2⟩

lemma IsSubProb.nonneg {α : Type*} [Fintype α] {p : α → ℝ} (hp : IsSubProb p) (a : α) :
    0 ≤ p a := hp.1 a

lemma IsSubProb.sum_le_one {α : Type*} [Fintype α] {p : α → ℝ} (hp : IsSubProb p) :
    ∑ a, p a ≤ 1 := hp.2

lemma IsProb.nonneg {α : Type*} [Fintype α] {p : α → ℝ} (hp : IsProb p) (a : α) :
    0 ≤ p a := hp.1 a

lemma IsProb.sum_eq_one {α : Type*} [Fintype α] {p : α → ℝ} (hp : IsProb p) :
    ∑ a, p a = 1 := hp.2

/-- Total mass of an event `E` under a finite-support weight `p`. -/
noncomputable def prob {α : Type*} [Fintype α] (p : α → ℝ) (E : α → Prop) : ℝ := by
  classical exact ∑ a, if E a then p a else 0

/-- Restriction of a weight `p` to an event `E` without renormalizing. -/
noncomputable def restrict {α : Type*} (p : α → ℝ) (E : α → Prop) : α → ℝ := by
  classical exact fun a => if E a then p a else 0

/-- Expectation of `f` under a finite-support weight `p`. -/
def expect {α : Type*} [Fintype α] (p : α → ℝ) (f : α → ℝ) : ℝ :=
  ∑ a, p a * f a

/-- Pushforward (marginal law) of `p` along `W : α → β`. -/
noncomputable def marginal {α β : Type*} [Fintype α] (p : α → ℝ) (W : α → β) : β → ℝ := by
  classical exact fun w => ∑ a, if W a = w then p a else 0

/-- Independent product of two finite-support laws. -/
def prodLaw {α β : Type*} (p : α → ℝ) (q : β → ℝ) : α × β → ℝ :=
  fun x => p x.1 * q x.2

/-- Convex combination `(1 - t) * p + t * q` of two laws. -/
def mixLaw {α : Type*} (t : ℝ) (p q : α → ℝ) : α → ℝ :=
  fun a => (1 - t) * p a + t * q a

/-- Joint law obtained by drawing `a ~ p` and then `b ~ K a`. -/
def kernelBind {α β : Type*} (p : α → ℝ) (K : α → β → ℝ) : α × β → ℝ :=
  fun x => p x.1 * K x.1 x.2

lemma prob_eq_sum_filter {α : Type*} [Fintype α] (p : α → ℝ) (E : α → Prop)
    [DecidablePred E] :
    prob p E = ∑ a ∈ Finset.univ.filter E, p a := by
  classical
  rw [Finset.sum_filter]
  unfold prob
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hE : E a <;> simp [hE]

lemma prob_congr {α : Type*} [Fintype α] {p q : α → ℝ} {E F : α → Prop}
    (hpq : ∀ a, p a = q a) (hEF : ∀ a, E a ↔ F a) :
    prob p E = prob q F := by
  classical
  unfold prob
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hE : E a
  · simp [hE, (hEF a).mp hE, hpq a]
  · simp [hE, mt (hEF a).mpr hE]

lemma prob_nonneg {α : Type*} [Fintype α] {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) (E : α → Prop) :
    0 ≤ prob p E := by
  classical
  unfold prob
  exact Finset.sum_nonneg fun a _ => by split_ifs <;> [exact hp a; exact le_rfl]

lemma prob_mono {α : Type*} [Fintype α] {p : α → ℝ} (hp : ∀ a, 0 ≤ p a)
    {E F : α → Prop} (hEF : ∀ a, E a → F a) :
    prob p E ≤ prob p F := by
  classical
  unfold prob
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases hE : E a
  · simp [hE, hEF a hE]
  · by_cases hF : F a <;> simp [hE, hF, hp a]

lemma prob_le_sum {α : Type*} [Fintype α] {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) (E : α → Prop) :
    prob p E ≤ ∑ a, p a := by
  classical
  unfold prob
  refine Finset.sum_le_sum fun a _ => ?_
  split_ifs
  · exact le_rfl
  · exact hp a

lemma prob_le_one {α : Type*} [Fintype α] {p : α → ℝ} (hp : IsSubProb p) (E : α → Prop) :
    prob p E ≤ 1 :=
  le_trans (prob_le_sum hp.1 E) hp.2

lemma prob_false {α : Type*} [Fintype α] (p : α → ℝ) :
    prob p (fun _ => False) = 0 := by
  classical simp [prob]

lemma prob_true {α : Type*} [Fintype α] (p : α → ℝ) :
    prob p (fun _ => True) = ∑ a, p a := by
  classical simp [prob]

lemma prob_and_le_left {α : Type*} [Fintype α] {p : α → ℝ} (hp : ∀ a, 0 ≤ p a)
    (E F : α → Prop) : prob p (fun a => E a ∧ F a) ≤ prob p E :=
  prob_mono hp (fun _ h => h.1)

lemma prob_and_le_right {α : Type*} [Fintype α] {p : α → ℝ} (hp : ∀ a, 0 ≤ p a)
    (E F : α → Prop) : prob p (fun a => E a ∧ F a) ≤ prob p F :=
  prob_mono hp (fun _ h => h.2)

lemma prob_or_le {α : Type*} [Fintype α] {p : α → ℝ} (hp : ∀ a, 0 ≤ p a)
    (E F : α → Prop) : prob p (fun a => E a ∨ F a) ≤ prob p E + prob p F := by
  classical
  unfold prob
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases hE : E a <;> by_cases hF : F a <;> simp [hE, hF, hp a]

lemma prob_add_prob_and_not {α : Type*} [Fintype α] (p : α → ℝ) (E F : α → Prop) :
    prob p (fun a => E a ∧ F a) + prob p (fun a => E a ∧ ¬F a) = prob p E := by
  classical
  unfold prob
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hE : E a <;> by_cases hF : F a <;> simp [hE, hF]

lemma prob_le_prob_and_add_prob_and_not {α : Type*} [Fintype α] (p : α → ℝ)
    (E F : α → Prop) :
    prob p E - prob p (fun a => E a ∧ ¬F a) = prob p (fun a => E a ∧ F a) := by
  linarith [prob_add_prob_and_not p E F]

lemma prob_exists_finset_le {α ι : Type*} [Fintype α] {p : α → ℝ} (hp : ∀ a, 0 ≤ p a)
    (s : Finset ι) (E : ι → α → Prop) :
    prob p (fun a => ∃ i ∈ s, E i a) ≤ ∑ i ∈ s, prob p (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [prob_false]
  | @insert j s hjs ih =>
    calc
      prob p (fun a => ∃ i ∈ insert j s, E i a)
          = prob p (fun a => E j a ∨ ∃ i ∈ s, E i a) := by
              refine prob_congr (fun _ => rfl) fun a => ?_
              simp
      _ ≤ prob p (E j) + prob p (fun a => ∃ i ∈ s, E i a) := prob_or_le hp _ _
      _ ≤ prob p (E j) + ∑ i ∈ s, prob p (E i) := add_le_add le_rfl ih
      _ = ∑ i ∈ insert j s, prob p (E i) := by rw [Finset.sum_insert hjs]

lemma restrict_nonneg {α : Type*} {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) (E : α → Prop) (a : α) :
    0 ≤ restrict p E a := by
  classical
  unfold restrict
  split_ifs
  · exact hp a
  · exact le_rfl

lemma sum_restrict_eq_prob {α : Type*} [Fintype α] (p : α → ℝ) (E : α → Prop) :
    ∑ a, restrict p E a = prob p E := by
  classical rfl

lemma IsSubProb.restrict {α : Type*} [Fintype α] {p : α → ℝ} (hp : IsSubProb p)
    (E : α → Prop) : IsSubProb (restrict p E) :=
  ⟨restrict_nonneg hp.1 E, by rw [sum_restrict_eq_prob]; exact prob_le_one hp E⟩

lemma prob_restrict {α : Type*} [Fintype α] (p : α → ℝ) (E F : α → Prop) :
    prob (restrict p E) F = prob p (fun a => E a ∧ F a) := by
  classical
  unfold prob restrict
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hE : E a <;> by_cases hF : F a <;> simp [hE, hF]

lemma expect_nonneg {α : Type*} [Fintype α] {p f : α → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hf : ∀ a, 0 ≤ f a) : 0 ≤ expect p f :=
  Finset.sum_nonneg fun a _ => mul_nonneg (hp a) (hf a)

lemma expect_mono {α : Type*} [Fintype α] {p f g : α → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hfg : ∀ a, f a ≤ g a) : expect p f ≤ expect p g :=
  Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hfg a) (hp a)

lemma expect_add {α : Type*} [Fintype α] (p f g : α → ℝ) :
    expect p (fun a => f a + g a) = expect p f + expect p g := by
  simp [expect, mul_add, Finset.sum_add_distrib]

lemma expect_const_mul {α : Type*} [Fintype α] (p f : α → ℝ) (c : ℝ) :
    expect p (fun a => c * f a) = c * expect p f := by
  simp only [expect, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => by ring

lemma expect_le_const {α : Type*} [Fintype α] {p f : α → ℝ} {c : ℝ}
    (hp : ∀ a, 0 ≤ p a) (hf : ∀ a, f a ≤ c) :
    expect p f ≤ c * ∑ a, p a := by
  calc
    expect p f ≤ ∑ a, p a * c := Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (hf a) (hp a)
    _ = c * ∑ a, p a := by rw [← Finset.sum_mul, mul_comm]

lemma marginal_eq_prob {α β : Type*} [Fintype α] (p : α → ℝ) (W : α → β) (w : β) :
    marginal p W w = prob p (fun a => W a = w) := by
  classical rfl

lemma marginal_nonneg {α β : Type*} [Fintype α] {p : α → ℝ} (hp : ∀ a, 0 ≤ p a)
    (W : α → β) (w : β) : 0 ≤ marginal p W w :=
  prob_nonneg hp _

lemma sum_marginal {α β : Type*} [Fintype α] [Fintype β] (p : α → ℝ) (W : α → β) :
    ∑ w : β, marginal p W w = ∑ a : α, p a := by
  classical
  unfold marginal
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp

lemma IsProb.marginal {α β : Type*} [Fintype α] [Fintype β] {p : α → ℝ} (hp : IsProb p)
    (W : α → β) : IsProb (marginal p W) :=
  ⟨marginal_nonneg hp.1 W, by rw [sum_marginal, hp.2]⟩

lemma IsSubProb.marginal {α β : Type*} [Fintype α] [Fintype β] {p : α → ℝ} (hp : IsSubProb p)
    (W : α → β) : IsSubProb (marginal p W) :=
  ⟨marginal_nonneg hp.1 W, by rw [sum_marginal]; exact hp.2⟩

lemma expect_comp_eq_expect_marginal {α β : Type*} [Fintype α] [Fintype β]
    (p : α → ℝ) (W : α → β) (g : β → ℝ) :
    expect p (fun a => g (W a)) = expect (marginal p W) g := by
  classical
  unfold expect marginal
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp

lemma prob_comp_eq_prob_marginal {α β : Type*} [Fintype α] [Fintype β]
    (p : α → ℝ) (W : α → β) (E : β → Prop) :
    prob p (fun a => E (W a)) = prob (marginal p W) E := by
  classical
  unfold prob marginal
  have h1 : ∀ w : β, (if E w then ∑ a, if W a = w then p a else 0 else 0) =
      ∑ a, if W a = w ∧ E w then p a else 0 := by
    intro w
    by_cases hw : E w <;> simp [hw]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h2 : ∑ w : β, (if W a = w ∧ E w then p a else 0) =
      ∑ w : β, if w = W a then (if E (W a) then p a else 0) else 0 := by
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hEq : w = W a
    · subst hEq; simp
    · have hne : W a ≠ w := fun h => hEq h.symm
      simp [hEq, hne]
  rw [h2]
  simp

lemma sum_prob_and_eq {α β : Type*} [Fintype α] [Fintype β]
    (p : α → ℝ) (E : α → Prop) (W : α → β) :
    ∑ w : β, prob p (fun a => E a ∧ W a = w) = prob p E := by
  classical
  unfold prob
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  trans (∑ w : β, if w = W a then (if E a then p a else 0) else 0)
  · refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hEq : w = W a
    · subst hEq; by_cases hE : E a <;> simp [hE]
    · have hne : W a ≠ w := fun h => hEq h.symm
      simp [hEq, hne]
  · simp

lemma IsProb.prodLaw {α β : Type*} [Fintype α] [Fintype β] {p : α → ℝ} {q : β → ℝ}
    (hp : IsProb p) (hq : IsProb q) : IsProb (prodLaw p q) := by
  refine ⟨fun x => mul_nonneg (hp.1 x.1) (hq.1 x.2), ?_⟩
  dsimp only [BalancedTreePowers.prodLaw]
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, hq.2, mul_one]
  exact hp.2

lemma IsSubProb.prodLaw {α β : Type*} [Fintype α] [Fintype β] {p : α → ℝ} {q : β → ℝ}
    (hp : IsSubProb p) (hq : IsSubProb q) : IsSubProb (prodLaw p q) := by
  refine ⟨fun x => mul_nonneg (hp.1 x.1) (hq.1 x.2), ?_⟩
  dsimp only [BalancedTreePowers.prodLaw]
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  calc
    ∑ a, p a * ∑ b, q b ≤ ∑ a, p a * 1 :=
      Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left hq.2 (hp.1 a)
    _ = ∑ a, p a := by simp
    _ ≤ 1 := hp.2

lemma IsProb.mixLaw {α : Type*} [Fintype α] {p q : α → ℝ} {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hp : IsProb p) (hq : IsProb q) :
    IsProb (mixLaw t p q) := by
  refine ⟨fun a => add_nonneg (mul_nonneg (by linarith) (hp.1 a)) (mul_nonneg ht0 (hq.1 a)), ?_⟩
  dsimp only [BalancedTreePowers.mixLaw]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp.2, hq.2]
  ring

lemma IsProb.kernelBind {α β : Type*} [Fintype α] [Fintype β]
    {p : α → ℝ} {K : α → β → ℝ} (hp : IsProb p) (hK : ∀ a, IsProb (K a)) :
    IsProb (kernelBind p K) := by
  refine ⟨fun x => mul_nonneg (hp.1 x.1) ((hK x.1).1 x.2), ?_⟩
  dsimp only [BalancedTreePowers.kernelBind]
  rw [Fintype.sum_prod_type]
  have hsum : ∀ a, ∑ b, K a b = 1 := fun a => (hK a).2
  simp_rw [← Finset.mul_sum, hsum, mul_one]
  exact hp.2

/-! ### Conditional Probabilities, Conditional Atoms, and Predictors -/

/-- Conditional probability `Pr(E | W = w)` under `p` (equals `0` when `Pr(W = w) = 0`). -/
noncomputable def condProb {α β : Type*} [Fintype α] (p : α → ℝ) (E : α → Prop)
    (W : α → β) (w : β) : ℝ :=
  prob p (fun a => E a ∧ W a = w) / marginal p W w

/-- Conditional event atom `Pr(E, X = x | W = w)`. -/
noncomputable def condAtom {α β γ : Type*} [Fintype α] (p : α → ℝ) (E : α → Prop)
    (X : α → γ) (W : α → β) (w : β) (x : γ) : ℝ :=
  condProb p (fun a => E a ∧ X a = x) W w

/-- Maximum conditional atom `max_x Pr(E, X = x | W = w)`. -/
noncomputable def maxCondAtom {α β γ : Type*} [Fintype α] [Fintype γ]
    (p : α → ℝ) (E : α → Prop) (X : α → γ) (W : α → β) (w : β) : ℝ := by
  classical
  exact if h : (Finset.univ : Finset γ).Nonempty then
    Finset.univ.sup' h (condAtom p E X W w)
  else 0

/-- Expected maximum conditional atom `E[max_x Pr(E, X = x | W)]`, equal to the best
success probability of predicting `X` from `W` on `E` (`powers.tex`, Section 2.4). -/
noncomputable def bestPredSuccess {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (p : α → ℝ) (E : α → Prop) (X : α → γ) (W : α → β) : ℝ :=
  ∑ w : β, marginal p W w * maxCondAtom p E X W w

lemma prob_and_eq_zero_of_marginal_eq_zero {α β : Type*} [Fintype α] {p : α → ℝ}
    (hp : ∀ a, 0 ≤ p a) (E : α → Prop) (W : α → β) {w : β} (hw : marginal p W w = 0) :
    prob p (fun a => E a ∧ W a = w) = 0 := by
  have hle : prob p (fun a => E a ∧ W a = w) ≤ marginal p W w :=
    prob_and_le_right hp E (fun a => W a = w)
  have hge : 0 ≤ prob p (fun a => E a ∧ W a = w) := prob_nonneg hp _
  linarith

lemma marginal_mul_condProb {α β : Type*} [Fintype α] {p : α → ℝ} (hp : ∀ a, 0 ≤ p a)
    (E : α → Prop) (W : α → β) (w : β) :
    marginal p W w * condProb p E W w = prob p (fun a => E a ∧ W a = w) := by
  unfold condProb
  by_cases hw : marginal p W w = 0
  · rw [hw, zero_mul, prob_and_eq_zero_of_marginal_eq_zero hp E W hw]
  · exact mul_div_cancel₀ _ hw

lemma condProb_nonneg {α β : Type*} [Fintype α] {p : α → ℝ} (hp : ∀ a, 0 ≤ p a)
    (E : α → Prop) (W : α → β) (w : β) : 0 ≤ condProb p E W w :=
  div_nonneg (prob_nonneg hp _) (marginal_nonneg hp W w)

lemma condProb_le_one {α β : Type*} [Fintype α] {p : α → ℝ} (hp : ∀ a, 0 ≤ p a)
    (E : α → Prop) (W : α → β) (w : β) : condProb p E W w ≤ 1 := by
  unfold condProb
  by_cases hw : marginal p W w = 0
  · simp [hw]
  · have hpos : 0 < marginal p W w := lt_of_le_of_ne (marginal_nonneg hp W w) (Ne.symm hw)
    rw [div_le_one hpos]
    exact prob_and_le_right hp E (fun a => W a = w)

lemma condProb_mono {α β : Type*} [Fintype α] {p : α → ℝ} (hp : ∀ a, 0 ≤ p a)
    {E F : α → Prop} (hEF : ∀ a, E a → F a) (W : α → β) (w : β) :
    condProb p E W w ≤ condProb p F W w :=
  div_le_div_of_nonneg_right (prob_mono hp fun a ⟨h1, h2⟩ => ⟨hEF a h1, h2⟩)
    (marginal_nonneg hp W w)

lemma sum_marginal_mul_condProb {α β : Type*} [Fintype α] [Fintype β] {p : α → ℝ}
    (hp : ∀ a, 0 ≤ p a) (E : α → Prop) (W : α → β) :
    ∑ w : β, marginal p W w * condProb p E W w = prob p E := by
  simp_rw [marginal_mul_condProb hp]
  exact sum_prob_and_eq p E W

lemma sum_condAtom_eq_condProb {α β γ : Type*} [Fintype α] [Fintype γ]
    (p : α → ℝ) (E : α → Prop) (X : α → γ) (W : α → β) (w : β) :
    ∑ x : γ, condAtom p E X W w x = condProb p E W w := by
  unfold condAtom condProb
  rw [← Finset.sum_div]
  congr 1
  have h1 : ∀ x : γ, prob p (fun a => (E a ∧ X a = x) ∧ W a = w) =
      prob p (fun a => (E a ∧ W a = w) ∧ X a = x) := fun x =>
    prob_congr (fun _ => rfl) (fun a => by tauto)
  simp_rw [h1]
  exact sum_prob_and_eq p (fun a => E a ∧ W a = w) X

lemma condAtom_le_maxCondAtom {α β γ : Type*} [Fintype α] [Fintype γ]
    (p : α → ℝ) (E : α → Prop) (X : α → γ) (W : α → β) (w : β) (x : γ) :
    condAtom p E X W w x ≤ maxCondAtom p E X W w := by
  classical
  have hne : (Finset.univ : Finset γ).Nonempty := ⟨x, Finset.mem_univ x⟩
  unfold maxCondAtom
  simp only [hne, ↓reduceDIte]
  exact Finset.le_sup' (condAtom p E X W w) (Finset.mem_univ x)

lemma maxCondAtom_nonneg {α β γ : Type*} [Fintype α] [Fintype γ] {p : α → ℝ}
    (hp : ∀ a, 0 ≤ p a) (E : α → Prop) (X : α → γ) (W : α → β) (w : β) :
    0 ≤ maxCondAtom p E X W w := by
  classical
  unfold maxCondAtom
  split_ifs with hne
  · rcases hne with ⟨x, hx⟩
    exact le_trans (condProb_nonneg hp _ W w) (Finset.le_sup' (condAtom p E X W w) hx)
  · exact le_rfl

lemma maxCondAtom_le_condProb {α β γ : Type*} [Fintype α] [Fintype γ] {p : α → ℝ}
    (hp : ∀ a, 0 ≤ p a) (E : α → Prop) (X : α → γ) (W : α → β) (w : β) :
    maxCondAtom p E X W w ≤ condProb p E W w := by
  classical
  unfold maxCondAtom
  split_ifs with hne
  · rw [Finset.sup'_le_iff]
    intro x _
    exact condProb_mono hp (fun _ h => h.1) W w
  · exact condProb_nonneg hp E W w

lemma maxCondAtom_le_one {α β γ : Type*} [Fintype α] [Fintype γ] {p : α → ℝ}
    (hp : ∀ a, 0 ≤ p a) (E : α → Prop) (X : α → γ) (W : α → β) (w : β) :
    maxCondAtom p E X W w ≤ 1 :=
  le_trans (maxCondAtom_le_condProb hp E X W w) (condProb_le_one hp E W w)

lemma exists_eq_maxCondAtom {α β γ : Type*} [Fintype α] [Fintype γ] [Nonempty γ]
    (p : α → ℝ) (E : α → Prop) (X : α → γ) (W : α → β) (w : β) :
    ∃ x : γ, condAtom p E X W w x = maxCondAtom p E X W w := by
  classical
  have hne : (Finset.univ : Finset γ).Nonempty := Finset.univ_nonempty
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup' hne (condAtom p E X W w)
  refine ⟨x, ?_⟩
  unfold maxCondAtom
  simp only [hne, ↓reduceDIte]
  exact hx.symm

lemma bestPredSuccess_nonneg {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) (E : α → Prop) (X : α → γ) (W : α → β) :
    0 ≤ bestPredSuccess p E X W :=
  Finset.sum_nonneg fun w _ =>
    mul_nonneg (marginal_nonneg hp W w) (maxCondAtom_nonneg hp E X W w)

lemma bestPredSuccess_le_prob {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) (E : α → Prop) (X : α → γ) (W : α → β) :
    bestPredSuccess p E X W ≤ prob p E := by
  calc
    bestPredSuccess p E X W
        ≤ ∑ w : β, marginal p W w * condProb p E W w :=
          Finset.sum_le_sum fun w _ =>
            mul_le_mul_of_nonneg_left (maxCondAtom_le_condProb hp E X W w) (marginal_nonneg hp W w)
    _ = prob p E := sum_marginal_mul_condProb hp E W

/-- Every deterministic predictor `g : β → γ` has success probability at most
`bestPredSuccess p E X W`. -/
theorem prob_predict_le_bestPredSuccess {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) (E : α → Prop) (X : α → γ) (W : α → β) (g : β → γ) :
    prob p (fun a => E a ∧ X a = g (W a)) ≤ bestPredSuccess p E X W := by
  rw [← sum_prob_and_eq p (fun a => E a ∧ X a = g (W a)) W]
  unfold bestPredSuccess
  refine Finset.sum_le_sum fun w _ => ?_
  have heq : prob p (fun a => (E a ∧ X a = g (W a)) ∧ W a = w) =
      prob p (fun a => (E a ∧ X a = g w) ∧ W a = w) := by
    refine prob_congr (fun _ => rfl) fun a => ?_
    constructor
    · rintro ⟨⟨hE, hX⟩, hW⟩; exact ⟨⟨hE, by rwa [← hW]⟩, hW⟩
    · rintro ⟨⟨hE, hX⟩, hW⟩; exact ⟨⟨hE, by rwa [hW]⟩, hW⟩
  rw [heq, ← marginal_mul_condProb hp (fun a => E a ∧ X a = g w) W w]
  exact mul_le_mul_of_nonneg_left (condAtom_le_maxCondAtom p E X W w (g w))
    (marginal_nonneg hp W w)

/-- For nonempty target type `γ`, there exists a deterministic predictor achieving
`bestPredSuccess p E X W` exactly. -/
theorem exists_predictor_eq_bestPredSuccess {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Nonempty γ] {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) (E : α → Prop) (X : α → γ) (W : α → β) :
    ∃ g : β → γ, prob p (fun a => E a ∧ X a = g (W a)) = bestPredSuccess p E X W := by
  choose g hg using fun w => exists_eq_maxCondAtom p E X W w
  refine ⟨g, ?_⟩
  rw [← sum_prob_and_eq p (fun a => E a ∧ X a = g (W a)) W]
  unfold bestPredSuccess
  refine Finset.sum_congr rfl fun w _ => ?_
  have heq : prob p (fun a => (E a ∧ X a = g (W a)) ∧ W a = w) =
      prob p (fun a => (E a ∧ X a = g w) ∧ W a = w) := by
    refine prob_congr (fun _ => rfl) fun a => ?_
    constructor
    · rintro ⟨⟨hE, hX⟩, hW⟩; exact ⟨⟨hE, by rwa [← hW]⟩, hW⟩
    · rintro ⟨⟨hE, hX⟩, hW⟩; exact ⟨⟨hE, by rwa [hW]⟩, hW⟩
  rw [heq, ← marginal_mul_condProb hp (fun a => E a ∧ X a = g w) W w]
  exact congrArg (marginal p W w * ·) (hg w)

lemma bestPredSuccess_mono_event {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) {E' E : α → Prop} (hsub : ∀ a, E' a → E a)
    (X : α → γ) (W : α → β) :
    bestPredSuccess p E' X W ≤ bestPredSuccess p E X W := by
  by_cases hne : Nonempty γ
  · have : Nonempty γ := hne
    obtain ⟨g, hg⟩ := exists_predictor_eq_bestPredSuccess hp E' X W
    rw [← hg]
    exact le_trans (prob_mono hp fun a ⟨h1, h2⟩ => ⟨hsub a h1, h2⟩)
      (prob_predict_le_bestPredSuccess hp E X W g)
  · have hemp : ¬(Finset.univ : Finset γ).Nonempty := by
      intro ⟨x, _⟩; exact hne ⟨x⟩
    classical
    simp [bestPredSuccess, maxCondAtom, hemp]

/-- If `W'` is a function of `W` on `E`, then predicting `X` from `W'` is no better than
predicting `X` from `W` (`powers.tex`, Section 2.4). -/
theorem bestPredSuccess_le_of_factor {α β β' γ : Type*} [Fintype α] [Fintype β] [Fintype β']
    [Fintype γ] {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) (E : α → Prop) (X : α → γ)
    (W : α → β) (W' : α → β') (φ : β → β') (hfac : ∀ a, E a → W' a = φ (W a)) :
    bestPredSuccess p E X W' ≤ bestPredSuccess p E X W := by
  by_cases hne : Nonempty γ
  · have : Nonempty γ := hne
    obtain ⟨g', hg'⟩ := exists_predictor_eq_bestPredSuccess hp E X W'
    rw [← hg']
    have heq : prob p (fun a => E a ∧ X a = g' (W' a)) =
        prob p (fun a => E a ∧ X a = g' (φ (W a))) := by
      refine prob_congr (fun _ => rfl) fun a => ?_
      constructor
      · rintro ⟨hE, hX⟩; exact ⟨hE, by rwa [← hfac a hE]⟩
      · rintro ⟨hE, hX⟩; exact ⟨hE, by rwa [hfac a hE]⟩
    rw [heq]
    exact prob_predict_le_bestPredSuccess hp E X W (g' ∘ φ)
  · have hemp : ¬(Finset.univ : Finset γ).Nonempty := by
      intro ⟨x, _⟩; exact hne ⟨x⟩
    classical
    simp [bestPredSuccess, maxCondAtom, hemp]

/-- Independent randomization cannot improve the best prediction probability: some fixed
seed `s₀` achieves at least the expected success probability (`powers.tex`, §§2.4, 8.3, App. A). -/
theorem exists_det_predictor_of_rand {α β γ σ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype σ] {p : α → ℝ} {q : σ → ℝ} (hp : ∀ a, 0 ≤ p a) (hq : IsProb q)
    (E : α → Prop) (X : α → γ) (W : α → β) (g : β → σ → γ) :
    (∑ s : σ, q s * prob p (fun a => E a ∧ X a = g (W a) s) ≤ bestPredSuccess p E X W) ∧
    (∃ s₀ : σ, ∑ s : σ, q s * prob p (fun a => E a ∧ X a = g (W a) s) ≤
      prob p (fun a => E a ∧ X a = g (W a) s₀)) := by
  have h1 : ∑ s : σ, q s * prob p (fun a => E a ∧ X a = g (W a) s) ≤
      bestPredSuccess p E X W := by
    calc
      ∑ s : σ, q s * prob p (fun a => E a ∧ X a = g (W a) s)
          ≤ ∑ s : σ, q s * bestPredSuccess p E X W :=
            Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
              (prob_predict_le_bestPredSuccess hp E X W (fun w => g w s)) (hq.1 s)
      _ = (∑ s : σ, q s) * bestPredSuccess p E X W := (Finset.sum_mul _ _ _).symm
      _ = bestPredSuccess p E X W := by rw [hq.2, one_mul]
  refine ⟨h1, ?_⟩
  have hne : (Finset.univ : Finset σ).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : ∑ s : σ, q s = 0 := by simp [hemp]
    linarith [hq.2]
  obtain ⟨s₀, _, hs₀⟩ := Finset.exists_max_image Finset.univ
    (fun s => prob p (fun a => E a ∧ X a = g (W a) s)) hne
  refine ⟨s₀, ?_⟩
  calc
    ∑ s : σ, q s * prob p (fun a => E a ∧ X a = g (W a) s)
        ≤ ∑ s : σ, q s * prob p (fun a => E a ∧ X a = g (W a) s₀) :=
          Finset.sum_le_sum fun s _ =>
            mul_le_mul_of_nonneg_left (hs₀ s (Finset.mem_univ s)) (hq.1 s)
    _ = (∑ s : σ, q s) * prob p (fun a => E a ∧ X a = g (W a) s₀) := (Finset.sum_mul _ _ _).symm
    _ = prob p (fun a => E a ∧ X a = g (W a) s₀) := by rw [hq.2, one_mul]

/-! ### Markov's Inequality for Finite Sums and Subprobabilities -/

/-- Markov's inequality for nonnegative finite-support weights (including subprobabilities). -/
theorem markov_subprob {α : Type*} [Fintype α] {p f : α → ℝ} {t : ℝ}
    (hp : ∀ a, 0 ≤ p a) (hf : ∀ a, 0 ≤ f a) :
    t * prob p (fun a => t ≤ f a) ≤ expect p f := by
  classical
  unfold prob expect
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases h : t ≤ f a
  · simp only [h, ↓reduceIte]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left h (hp a)
  · simp only [h, ↓reduceIte, mul_zero]
    exact mul_nonneg (hp a) (hf a)

theorem markov_subprob_div {α : Type*} [Fintype α] {p f : α → ℝ} {t : ℝ}
    (hp : ∀ a, 0 ≤ p a) (hf : ∀ a, 0 ≤ f a) (ht : 0 < t) :
    prob p (fun a => t ≤ f a) ≤ expect p f / t := by
  rw [le_div_iff₀ ht, mul_comm]
  exact markov_subprob hp hf

theorem markov_subprob_lt {α : Type*} [Fintype α] {p f : α → ℝ} {t : ℝ}
    (hp : ∀ a, 0 ≤ p a) (hf : ∀ a, 0 ≤ f a) (ht : 0 < t) :
    prob p (fun a => t < f a) ≤ expect p f / t :=
  le_trans (prob_mono hp fun _ h => le_of_lt h) (markov_subprob_div hp hf ht)

theorem markov_subprob_restrict {α : Type*} [Fintype α] {p f : α → ℝ} {t : ℝ}
    (E : α → Prop) (hp : ∀ a, 0 ≤ p a) (hf : ∀ a, E a → 0 ≤ f a) (ht : 0 < t) :
    prob p (fun a => E a ∧ t ≤ f a) ≤ expect (restrict p E) f / t := by
  classical
  have h1 : prob p (fun a => E a ∧ t ≤ f a) =
      prob (restrict p E) (fun a => t ≤ if E a then f a else 0) := by
    rw [prob_restrict]
    refine prob_congr (fun _ => rfl) fun a => ?_
    by_cases hE : E a <;> simp [hE]
  rw [h1]
  have h2 : expect (restrict p E) (fun a => if E a then f a else 0) = expect (restrict p E) f := by
    unfold expect restrict
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hE : E a <;> simp [hE]
  rw [← h2]
  exact markov_subprob_div (restrict_nonneg hp E)
    (fun a => by split_ifs with hE; exact hf a hE; exact le_rfl) ht

/-! ### Tail Observations (`powers.tex`, Section 3.3 and Section 4.1) -/

/-- Non-strict upper tail `Pr(val ≥ t)` under weight `p`. -/
noncomputable def upperTail {α : Type*} [Fintype α] (p : α → ℝ) (val : α → ℝ) (t : ℝ) : ℝ :=
  prob p (fun x => t ≤ val x)

/-- Non-strict lower tail `Pr(val ≤ t)` under weight `p`. -/
noncomputable def lowerTail {α : Type*} [Fintype α] (p : α → ℝ) (val : α → ℝ) (t : ℝ) : ℝ :=
  prob p (fun x => val x ≤ t)

/-- Tail observation (upper tail, `powers.tex`, Section 3.3): for any finitely supported
nonnegative measure on `ℝ` (including subprobabilities with atoms), the points whose
non-strict upper tail has mass `< a` have total mass at most `a`. -/
theorem tail_observation_upper {α : Type*} [Fintype α] {p : α → ℝ} (val : α → ℝ) {a : ℝ}
    (hp : ∀ x, 0 ≤ p x) (ha : 0 ≤ a) :
    prob p (fun x => upperTail p val (val x) < a) ≤ a := by
  classical
  let S := Finset.univ.filter (fun x : α => upperTail p val (val x) < a)
  rw [prob_eq_sum_filter]
  by_cases hS : S.Nonempty
  · obtain ⟨x₀, hx₀S, hmin⟩ := Finset.exists_min_image S val hS
    have hsub : S ⊆ Finset.univ.filter (fun x : α => val x₀ ≤ val x) := by
      intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hmin x hx⟩
    have hsum_le : ∑ x ∈ S, p x ≤ upperTail p val (val x₀) := by
      unfold upperTail
      rw [prob_eq_sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hp x)
    have hlt : upperTail p val (val x₀) < a := (Finset.mem_filter.mp hx₀S).2
    exact le_of_lt (lt_of_le_of_lt hsum_le hlt)
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    simp [S, hS, ha]

/-- Tail observation (lower tail, `powers.tex`, Section 3.3): for any finitely supported
nonnegative measure on `ℝ` (including subprobabilities with atoms), the points whose
non-strict lower tail has mass `< a` have total mass at most `a`. -/
theorem tail_observation_lower {α : Type*} [Fintype α] {p : α → ℝ} (val : α → ℝ) {a : ℝ}
    (hp : ∀ x, 0 ≤ p x) (ha : 0 ≤ a) :
    prob p (fun x => lowerTail p val (val x) < a) ≤ a := by
  classical
  let S := Finset.univ.filter (fun x : α => lowerTail p val (val x) < a)
  rw [prob_eq_sum_filter]
  by_cases hS : S.Nonempty
  · obtain ⟨x₀, hx₀S, hmax⟩ := Finset.exists_max_image S val hS
    have hsub : S ⊆ Finset.univ.filter (fun x : α => val x ≤ val x₀) := by
      intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hmax x hx⟩
    have hsum_le : ∑ x ∈ S, p x ≤ lowerTail p val (val x₀) := by
      unfold lowerTail
      rw [prob_eq_sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hp x)
    have hlt : lowerTail p val (val x₀) < a := (Finset.mem_filter.mp hx₀S).2
    exact le_of_lt (lt_of_le_of_lt hsum_le hlt)
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    simp [S, hS, ha]

/-- Binned lower-tail observation (`powers.tex`, Section 4.1): partitioning outcomes into `N`
bins `bin : α → Fin N`, the total mass of outcomes whose lower tail within their own bin is
`< δ` is at most `N * δ`. -/
theorem tail_observation_lower_binned {α : Type*} [Fintype α] {N : ℕ}
    {p : α → ℝ} (val : α → ℝ) (bin : α → Fin N) {δ : ℝ}
    (hp : ∀ x, 0 ≤ p x) (hδ : 0 ≤ δ) :
    prob p (fun x => lowerTail (restrict p (fun y => bin y = bin x)) val (val x) < δ) ≤
      (N : ℝ) * δ := by
  rw [← sum_prob_and_eq p _ bin]
  calc
    ∑ i : Fin N,
        prob p (fun x => lowerTail (restrict p (fun y => bin y = bin x)) val (val x) < δ ∧
          bin x = i)
        = ∑ i : Fin N,
            prob (restrict p (fun y => bin y = i))
              (fun x => lowerTail (restrict p (fun y => bin y = i)) val (val x) < δ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [prob_restrict]
          refine prob_congr (fun _ => rfl) fun x => ?_
          constructor
          · rintro ⟨hlt, hbi⟩; exact ⟨hbi, by rwa [← hbi]⟩
          · rintro ⟨hbi, hlt⟩; exact ⟨by rwa [hbi], hbi⟩
    _ ≤ ∑ _i : Fin N, δ :=
          Finset.sum_le_sum fun i _ =>
            tail_observation_lower val (restrict_nonneg hp _) hδ
    _ = (N : ℝ) * δ := by simp

/-! ### Conditional Quantile (`powers.tex`, Section 5.6) -/

/-- Existence of the least conditional quantile threshold `s₀` (`powers.tex`, Section 5.6):
whenever `Pr(E | O = o) ≥ δ > 0`, there is a least `s₀` (attained at some `a` with
`E a ∧ O a = o`) such that `Pr(E, τ ≤ s₀ | O = o) ≥ δ`, and discarding `τ < s₀` loses
strictly less than `δ` conditional mass (including at atoms). -/
theorem cond_quantile_exists {α β : Type*} [Fintype α] {p : α → ℝ}
    (E : α → Prop) (τ : α → ℝ) (O : α → β) {δ : ℝ} (hδ : 0 < δ) {o : β}
    (hge : δ ≤ condProb p E O o) :
    ∃ s₀ : ℝ,
      (∃ a, E a ∧ O a = o ∧ τ a = s₀) ∧
      δ ≤ condProb p (fun a => E a ∧ τ a ≤ s₀) O o ∧
      (∀ s < s₀, condProb p (fun a => E a ∧ τ a ≤ s) O o < δ) ∧
      condProb p (fun a => E a ∧ τ a < s₀) O o < δ := by
  classical
  let A := Finset.univ.filter (fun a : α => E a ∧ O a = o)
  have hAne : A.Nonempty := by
    by_contra hA
    rw [Finset.not_nonempty_iff_eq_empty] at hA
    have h0 : prob p (fun a => E a ∧ O a = o) = 0 := by
      rw [prob_eq_sum_filter]; simp [A, hA]
    have hc0 : condProb p E O o = 0 := by unfold condProb; rw [h0, zero_div]
    linarith
  let S := A.image τ
  have hSne : S.Nonempty := hAne.image τ
  let smax := S.max' hSne
  have hsmax_ge : δ ≤ condProb p (fun a => E a ∧ τ a ≤ smax) O o := by
    have heq : prob p (fun a => (E a ∧ τ a ≤ smax) ∧ O a = o) =
        prob p (fun a => E a ∧ O a = o) := by
      refine prob_congr (fun _ => rfl) fun a => ?_
      constructor
      · rintro ⟨⟨hE, _⟩, hO⟩; exact ⟨hE, hO⟩
      · rintro ⟨hE, hO⟩
        have hmem : τ a ∈ S := Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hE, hO⟩, rfl⟩
        exact ⟨⟨hE, Finset.le_max' S (τ a) hmem⟩, hO⟩
    unfold condProb at hge ⊢
    rwa [heq]
  let T := S.filter (fun s => δ ≤ condProb p (fun a => E a ∧ τ a ≤ s) O o)
  have hTne : T.Nonempty := ⟨smax, Finset.mem_filter.mpr ⟨Finset.max'_mem S hSne, hsmax_ge⟩⟩
  let s₀ := T.min' hTne
  have hs₀T : s₀ ∈ T := Finset.min'_mem T hTne
  have hs₀S : s₀ ∈ S := (Finset.mem_filter.mp hs₀T).1
  have hs₀_ge : δ ≤ condProb p (fun a => E a ∧ τ a ≤ s₀) O o := (Finset.mem_filter.mp hs₀T).2
  obtain ⟨a₀, ha₀A, ha₀τ⟩ := Finset.mem_image.mp hs₀S
  have ha₀ : E a₀ ∧ O a₀ = o := (Finset.mem_filter.mp ha₀A).2
  have hlt_all : ∀ s < s₀, condProb p (fun a => E a ∧ τ a ≤ s) O o < δ := by
    intro s hs
    let S' := S.filter (fun t => t ≤ s)
    by_cases hS' : S'.Nonempty
    · let s' := S'.max' hS'
      have hs'S' : s' ∈ S' := Finset.max'_mem S' hS'
      have hs'S : s' ∈ S := (Finset.mem_filter.mp hs'S').1
      have hs'le : s' ≤ s := (Finset.mem_filter.mp hs'S').2
      have hs'lt : s' < s₀ := lt_of_le_of_lt hs'le hs
      have hs'notT : s' ∉ T := fun hmem => not_le_of_gt hs'lt (Finset.min'_le T s' hmem)
      have hs'ltδ : condProb p (fun a => E a ∧ τ a ≤ s') O o < δ := by
        by_contra hnot
        push Not at hnot
        exact hs'notT (Finset.mem_filter.mpr ⟨hs'S, hnot⟩)
      have heq : prob p (fun a => (E a ∧ τ a ≤ s) ∧ O a = o) =
          prob p (fun a => (E a ∧ τ a ≤ s') ∧ O a = o) := by
        refine prob_congr (fun _ => rfl) fun a => ?_
        constructor
        · rintro ⟨⟨hE, hτ⟩, hO⟩
          have hmem : τ a ∈ S' := Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hE, hO⟩, rfl⟩, hτ⟩
          exact ⟨⟨hE, Finset.le_max' S' (τ a) hmem⟩, hO⟩
        · rintro ⟨⟨hE, hτ⟩, hO⟩
          exact ⟨⟨hE, le_trans hτ hs'le⟩, hO⟩
      unfold condProb at hs'ltδ ⊢
      rwa [heq]
    · rw [Finset.not_nonempty_iff_eq_empty] at hS'
      have h0 : prob p (fun a => (E a ∧ τ a ≤ s) ∧ O a = o) = 0 := by
        rw [prob_eq_sum_filter]
        refine Finset.sum_eq_zero fun a ha => ?_
        exfalso
        rcases (Finset.mem_filter.mp ha).2 with ⟨⟨hE, hτ⟩, hO⟩
        have hmem : τ a ∈ S' := Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hE, hO⟩, rfl⟩, hτ⟩
        rw [hS'] at hmem
        exact Finset.notMem_empty _ hmem
      unfold condProb
      rw [h0, zero_div]
      exact hδ
  have hstrict : condProb p (fun a => E a ∧ τ a < s₀) O o < δ := by
    let S' := S.filter (fun t => t < s₀)
    by_cases hS' : S'.Nonempty
    · let s' := S'.max' hS'
      have hs'lt : s' < s₀ := (Finset.mem_filter.mp (Finset.max'_mem S' hS')).2
      have hle : prob p (fun a => (E a ∧ τ a < s₀) ∧ O a = o) =
          prob p (fun a => (E a ∧ τ a ≤ s') ∧ O a = o) := by
        refine prob_congr (fun _ => rfl) fun a => ?_
        constructor
        · rintro ⟨⟨hE, hτ⟩, hO⟩
          have hmem : τ a ∈ S' := Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hE, hO⟩, rfl⟩, hτ⟩
          exact ⟨⟨hE, Finset.le_max' S' (τ a) hmem⟩, hO⟩
        · rintro ⟨⟨hE, hτ⟩, hO⟩
          exact ⟨⟨hE, lt_of_le_of_lt hτ hs'lt⟩, hO⟩
      have := hlt_all s' hs'lt
      unfold condProb at this ⊢
      rwa [hle]
    · rw [Finset.not_nonempty_iff_eq_empty] at hS'
      have h0 : prob p (fun a => (E a ∧ τ a < s₀) ∧ O a = o) = 0 := by
        rw [prob_eq_sum_filter]
        refine Finset.sum_eq_zero fun a ha => ?_
        exfalso
        rcases (Finset.mem_filter.mp ha).2 with ⟨⟨hE, hτ⟩, hO⟩
        have hmem : τ a ∈ S' := Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hE, hO⟩, rfl⟩, hτ⟩
        rw [hS'] at hmem
        exact Finset.notMem_empty _ hmem
      unfold condProb
      rw [h0, zero_div]
      exact hδ
  exact ⟨s₀, ⟨a₀, ha₀.1, ha₀.2, ha₀τ⟩, hs₀_ge, hlt_all, hstrict⟩

/-- Global conditional quantile function `s₀ : β → ℝ` (`powers.tex`, Section 5.6): discarding
observations with `Pr(E | O = o) < δ` and outcomes with `τ < s₀(O)` loses total mass at most
`δ * ∑ a, p a` (at most `δ` for any subprobability). -/
theorem cond_quantile_global {α β : Type*} [Fintype α] [Fintype β] {p : α → ℝ}
    (hp : ∀ a, 0 ≤ p a) (E : α → Prop) (τ : α → ℝ) (O : α → β) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s₀ : β → ℝ,
      (∀ o, δ ≤ condProb p E O o →
        (∃ a, E a ∧ O a = o ∧ τ a = s₀ o) ∧
        δ ≤ condProb p (fun a => E a ∧ τ a ≤ s₀ o) O o ∧
        condProb p (fun a => E a ∧ τ a < s₀ o) O o < δ) ∧
      prob p (fun a => E a ∧ (condProb p E O (O a) < δ ∨ τ a < s₀ (O a))) ≤ δ * ∑ a, p a := by
  classical
  let s₀ : β → ℝ := fun o =>
    if h : δ ≤ condProb p E O o then
      (cond_quantile_exists (p := p) E τ O hδ h).choose
    else 0
  refine ⟨s₀, ?_, ?_⟩
  · intro o ho
    have hspec := (cond_quantile_exists (p := p) E τ O hδ ho).choose_spec
    have hs : s₀ o = (cond_quantile_exists (p := p) E τ O hδ ho).choose := by
      dsimp only [s₀]; simp only [ho, ↓reduceDIte]
    rw [hs]
    exact ⟨hspec.1, hspec.2.1, hspec.2.2.2⟩
  · rw [← sum_prob_and_eq p _ O, ← sum_marginal p O, Finset.mul_sum]
    refine Finset.sum_le_sum fun o _ => ?_
    by_cases ho : δ ≤ condProb p E O o
    · have hspec := (cond_quantile_exists (p := p) E τ O hδ ho).choose_spec
      have hs : s₀ o = (cond_quantile_exists (p := p) E τ O hδ ho).choose := by
        dsimp only [s₀]; simp only [ho, ↓reduceDIte]
      have heq : prob p (fun a => (E a ∧ (condProb p E O (O a) < δ ∨ τ a < s₀ (O a))) ∧ O a = o) =
          prob p (fun a => (E a ∧ τ a < s₀ o) ∧ O a = o) := by
        refine prob_congr (fun _ => rfl) fun a => ?_
        constructor
        · rintro ⟨⟨hE, hlt | hτ⟩, hO⟩
          · exfalso; rw [hO] at hlt; linarith
          · exact ⟨⟨hE, by rwa [← hO]⟩, hO⟩
        · rintro ⟨⟨hE, hτ⟩, hO⟩
          exact ⟨⟨hE, Or.inr (by rwa [hO])⟩, hO⟩
      rw [heq, ← marginal_mul_condProb hp (fun a => E a ∧ τ a < s₀ o) O o, mul_comm]
      exact mul_le_mul_of_nonneg_right (le_of_lt (by rw [hs]; exact hspec.2.2.2))
        (marginal_nonneg hp O o)
    · push Not at ho
      have hle : prob p (fun a => (E a ∧ (condProb p E O (O a) < δ ∨ τ a < s₀ (O a))) ∧ O a = o) ≤
          prob p (fun a => E a ∧ O a = o) :=
        prob_mono hp fun _ ⟨⟨hE, _⟩, hO⟩ => ⟨hE, hO⟩
      rw [← marginal_mul_condProb hp E O o] at hle
      calc
        prob p (fun a => (E a ∧ (condProb p E O (O a) < δ ∨ τ a < s₀ (O a))) ∧ O a = o)
            ≤ marginal p O o * condProb p E O o := hle
        _ ≤ marginal p O o * δ :=
            mul_le_mul_of_nonneg_left (le_of_lt ho) (marginal_nonneg hp O o)
        _ = δ * marginal p O o := mul_comm _ _

/-! ### Finite-Sum Hölder and Cauchy–Schwarz Inequalities (`powers.tex`, §§5.2, 5.3, 5.5) -/

/-- Finite-sum Hölder inequality for nonnegative real functions. -/
theorem holder_finite_sum {ι : Type*} (s : Finset ι) {f g : ι → ℝ} {p q : ℝ}
    (hpq : p.HolderConjugate q) (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i) :
    ∑ i ∈ s, f i * g i ≤
      (∑ i ∈ s, f i ^ p) ^ (1 / p) * (∑ i ∈ s, g i ^ q) ^ (1 / q) :=
  Real.inner_le_Lp_mul_Lq_of_nonneg s hpq hf hg

/-- Weighted fractional-power Hölder inequality (`powers.tex`, Section 5.5):
`∑ w_i f_i^θ ≤ (∑ w_i)^{1 - θ} (∑ w_i f_i)^θ` for `0 < θ < 1`, `w_i ≥ 0`, `f_i ≥ 0`. -/
theorem holder_rpow_weighted {ι : Type*} (s : Finset ι) {w f : ι → ℝ} {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hw : ∀ i ∈ s, 0 ≤ w i) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, w i * (f i) ^ θ ≤
      (∑ i ∈ s, w i) ^ (1 - θ) * (∑ i ∈ s, w i * f i) ^ θ := by
  have h1θ : 0 < 1 - θ := by linarith
  set p : ℝ := 1 / (1 - θ)
  set q : ℝ := 1 / θ
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · rw [one_lt_div h1θ]; linarith
    · simp only [p, q, one_div, inv_inv]; ring
  have hA : ∀ i ∈ s, 0 ≤ (w i) ^ (1 - θ) := fun i hi => Real.rpow_nonneg (hw i hi) _
  have hB : ∀ i ∈ s, 0 ≤ (w i * f i) ^ θ := fun i hi =>
    Real.rpow_nonneg (mul_nonneg (hw i hi) (hf i hi)) _
  have hmul : ∑ i ∈ s, w i * (f i) ^ θ = ∑ i ∈ s, (w i) ^ (1 - θ) * (w i * f i) ^ θ := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Real.mul_rpow (hw i hi) (hf i hi), ← mul_assoc]
    congr 1
    rcases eq_or_lt_of_le (hw i hi) with h0 | hpos
    · rw [← h0, Real.zero_rpow (ne_of_gt h1θ), zero_mul]
    · rw [← Real.rpow_add hpos]
      have hexp : (1 - θ) + θ = 1 := by ring
      rw [hexp, Real.rpow_one]
  have hAp : ∑ i ∈ s, ((w i) ^ (1 - θ)) ^ p = ∑ i ∈ s, w i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Real.rpow_mul (hw i hi)]
    have hexp : (1 - θ) * p = 1 := by simp [p, ne_of_gt h1θ]
    rw [hexp, Real.rpow_one]
  have hBq : ∑ i ∈ s, ((w i * f i) ^ θ) ^ q = ∑ i ∈ s, w i * f i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Real.rpow_mul (mul_nonneg (hw i hi) (hf i hi))]
    have hexp : θ * q = 1 := by simp [q, ne_of_gt hθ0]
    rw [hexp, Real.rpow_one]
  have h1p : 1 / p = 1 - θ := by simp [p]
  have h1q : 1 / q = θ := by simp [q]
  rw [hmul]
  calc
    ∑ i ∈ s, (w i) ^ (1 - θ) * (w i * f i) ^ θ
        ≤ (∑ i ∈ s, ((w i) ^ (1 - θ)) ^ p) ^ (1 / p) *
            (∑ i ∈ s, ((w i * f i) ^ θ) ^ q) ^ (1 / q) :=
          holder_finite_sum s hpq hA hB
    _ = (∑ i ∈ s, w i) ^ (1 - θ) * (∑ i ∈ s, w i * f i) ^ θ := by
          rw [hAp, hBq, h1p, h1q]

/-- Finite-sum Cauchy–Schwarz inequality. -/
theorem cauchy_schwarz_finite_sum {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    (∑ i ∈ s, f i * g i) ^ 2 ≤ (∑ i ∈ s, f i ^ 2) * (∑ i ∈ s, g i ^ 2) :=
  Finset.sum_mul_sq_le_sq_mul_sq s f g

/-- Weighted square-root Cauchy–Schwarz inequality (`powers.tex`, Section 5.5):
`(∑ a_i / √b_i)^2 ≤ (∑ a_i) * (∑ a_i / b_i)` for `a_i ≥ 0`, `b_i > 0`. -/
theorem cauchy_schwarz_div_sqrt {ι : Type*} (s : Finset ι) {a b : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 < b i) :
    (∑ i ∈ s, a i / Real.sqrt (b i)) ^ 2 ≤ (∑ i ∈ s, a i) * (∑ i ∈ s, a i / b i) := by
  have hcs := cauchy_schwarz_finite_sum s (fun i => Real.sqrt (a i))
    (fun i => Real.sqrt (a i) / Real.sqrt (b i))
  have h1 : ∑ i ∈ s, Real.sqrt (a i) * (Real.sqrt (a i) / Real.sqrt (b i)) =
      ∑ i ∈ s, a i / Real.sqrt (b i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mul_div_assoc', Real.mul_self_sqrt (ha i hi)]
  have h2 : ∑ i ∈ s, (Real.sqrt (a i)) ^ 2 = ∑ i ∈ s, a i :=
    Finset.sum_congr rfl fun i hi => Real.sq_sqrt (ha i hi)
  have h3 : ∑ i ∈ s, (Real.sqrt (a i) / Real.sqrt (b i)) ^ 2 = ∑ i ∈ s, a i / b i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [div_pow, Real.sq_sqrt (ha i hi), Real.sq_sqrt (le_of_lt (hb i hi))]
  rwa [h1, h2, h3] at hcs

/-- Weighted geometric-mean Cauchy–Schwarz inequality (`powers.tex`, Section 5.3):
`∑ w_i √(f_i g_i) ≤ √(∑ w_i f_i) * √(∑ w_i g_i)`. -/
theorem sum_mul_sqrt_le {ι : Type*} (s : Finset ι) {w f g : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i) :
    ∑ i ∈ s, w i * Real.sqrt (f i * g i) ≤
      Real.sqrt (∑ i ∈ s, w i * f i) * Real.sqrt (∑ i ∈ s, w i * g i) := by
  have hcs := cauchy_schwarz_finite_sum s
    (fun i => Real.sqrt (w i * f i)) (fun i => Real.sqrt (w i * g i))
  have h1 : ∑ i ∈ s, Real.sqrt (w i * f i) * Real.sqrt (w i * g i) =
      ∑ i ∈ s, w i * Real.sqrt (f i * g i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Real.sqrt_mul (hw i hi), Real.sqrt_mul (hw i hi), Real.sqrt_mul (hf i hi)]
    have hsq : Real.sqrt (w i) * Real.sqrt (w i) = w i := Real.mul_self_sqrt (hw i hi)
    calc
      Real.sqrt (w i) * Real.sqrt (f i) * (Real.sqrt (w i) * Real.sqrt (g i))
          = (Real.sqrt (w i) * Real.sqrt (w i)) * (Real.sqrt (f i) * Real.sqrt (g i)) := by ring
      _ = w i * (Real.sqrt (f i) * Real.sqrt (g i)) := by rw [hsq]
  have h2 : ∑ i ∈ s, (Real.sqrt (w i * f i)) ^ 2 = ∑ i ∈ s, w i * f i :=
    Finset.sum_congr rfl fun i hi => Real.sq_sqrt (mul_nonneg (hw i hi) (hf i hi))
  have h3 : ∑ i ∈ s, (Real.sqrt (w i * g i)) ^ 2 = ∑ i ∈ s, w i * g i :=
    Finset.sum_congr rfl fun i hi => Real.sq_sqrt (mul_nonneg (hw i hi) (hg i hi))
  rw [h1, h2, h3] at hcs
  have hwf : 0 ≤ ∑ i ∈ s, w i * f i := Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (hf i hi)
  rw [← Real.sqrt_mul hwf]
  exact Real.le_sqrt_of_sq_le hcs

/-! ### Pigeonhole Subsequence Extraction and Maximality Along Subsequences -/

/-- Infinite pigeonhole principle: any sequence into a finite type is constant along a
strictly increasing subsequence (`powers.tex`, Section 6.1). -/
theorem subseq_of_finite_choice {ι : Type*} [Finite ι] (c : ℕ → ι) :
    ∃ (i₀ : ι) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ n, c (φ n) = i₀ := by
  have hex : ∃ i₀ : ι, ({ n : ℕ | c n = i₀ }).Infinite := by
    by_contra hall
    push Not at hall
    have huniv : (Set.univ : Set ℕ).Finite := by
      have heq : (Set.univ : Set ℕ) = ⋃ i : ι, { n : ℕ | c n = i } := by
        ext n; simp
      rw [heq]
      exact Set.finite_iUnion hall
    exact Set.infinite_univ huniv
  obtain ⟨i₀, hi₀⟩ := hex
  refine ⟨i₀, Nat.nth (fun n => c n = i₀), Nat.nth_strictMono hi₀, fun n => ?_⟩
  exact Nat.nth_mem_of_infinite hi₀ n

/-- Specialization of `subseq_of_finite_choice` to `Fin M`. -/
theorem subseq_of_fin_choice {M : ℕ} (c : ℕ → Fin M) :
    ∃ (i₀ : Fin M) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ n, c (φ n) = i₀ :=
  subseq_of_finite_choice c

/-- Helper: extract a strictly increasing subsequence on which `ε ≤ u (φ n)` from
`∀ N, ∃ j ≥ N, ε ≤ u j`. -/
theorem exists_strictMono_subseq_of_frequently {P : ℕ → Prop}
    (h : ∀ N : ℕ, ∃ j ≥ N, P j) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, P (φ n) := by
  classical
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (h 0))
    (fun _ prev => Classical.choose (h (prev + 1)))
  have hstep : ∀ n, φ n < φ (n + 1) := by
    intro n
    have hge := (Classical.choose_spec (h (φ n + 1))).1
    exact Nat.lt_of_succ_le hge
  have hP : ∀ n, P (φ n) := by
    intro n
    cases n with
    | zero => exact (Classical.choose_spec (h 0)).2
    | succ m => exact (Classical.choose_spec (h (φ m + 1))).2
  exact ⟨φ, strictMono_nat_of_lt_succ hstep, hP⟩

/-- Maximal subset along subsequences (`powers.tex`, §§3.2, 6.3, 8.3, Appendix A):
given a subsequence-hereditary property `P S φ` on subsets of a finite type `ι` holding at
`∅`, there exist a subset `S` and a strictly increasing subsequence `φ` with `P S φ` such
that no strict superset `T ⊃ S` satisfies `P T (φ ∘ ψ)` along any further subsequence `ψ`. -/
theorem exists_maximal_along_subseq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Finset ι → (ℕ → ℕ) → Prop)
    (hbase : P ∅ id) :
    ∃ (S : Finset ι) (φ : ℕ → ℕ), StrictMono φ ∧ P S φ ∧
      ∀ T : Finset ι, S ⊂ T → ∀ ψ : ℕ → ℕ, StrictMono ψ → ¬P T (φ ∘ ψ) := by
  suffices h : ∀ k : ℕ, ∀ (S : Finset ι) (φ : ℕ → ℕ),
      StrictMono φ → P S φ → Fintype.card ι - S.card ≤ k →
      ∃ (S' : Finset ι) (φ' : ℕ → ℕ), StrictMono φ' ∧ P S' φ' ∧
        ∀ T : Finset ι, S' ⊂ T → ∀ ψ : ℕ → ℕ, StrictMono ψ → ¬P T (φ' ∘ ψ) by
    exact h (Fintype.card ι) ∅ id strictMono_id hbase (by simp)
  intro k
  induction k with
  | zero =>
    intro S φ hφ hPS hcard
    refine ⟨S, φ, hφ, hPS, ?_⟩
    intro T hST _ _ _
    have hlt : S.card < T.card := Finset.card_lt_card hST
    have hle : T.card ≤ Fintype.card ι := Finset.card_le_univ T
    omega
  | succ k ih =>
    intro S φ hφ hPS hcard
    by_cases hmax : ∀ T : Finset ι, S ⊂ T → ∀ ψ : ℕ → ℕ, StrictMono ψ → ¬P T (φ ∘ ψ)
    · exact ⟨S, φ, hφ, hPS, hmax⟩
    · push Not at hmax
      rcases hmax with ⟨T, hST, ψ, hψ, hPT⟩
      have hlt : S.card < T.card := Finset.card_lt_card hST
      exact ih T (φ ∘ ψ) (hφ.comp hψ) hPT (by omega)

/-! ### Three Elementary Comparisons (`powers.tex`, Section 6.1) -/

/-- Likelihood ratio `R_F(c, w) = Pr(W = w | C = c) / Pr(W = w)` under `p`
(`powers.tex`, Section 6). -/
noncomputable def likelihoodRatio {α β γ : Type*} [Fintype α]
    (p : α → ℝ) (C : α → γ) (W : α → β) (c : γ) (w : β) : ℝ :=
  (marginal p (fun a => (C a, W a)) (c, w) / marginal p C c) / marginal p W w

lemma marginal_pair_le_left {α β γ : Type*} [Fintype α] {p : α → ℝ} (hp : ∀ a, 0 ≤ p a)
    (C : α → γ) (W : α → β) (c : γ) (w : β) :
    marginal p (fun a => (C a, W a)) (c, w) ≤ marginal p C c := by
  rw [marginal_eq_prob, marginal_eq_prob]
  exact prob_mono hp fun a h => (Prod.mk.inj h).1

lemma marginal_pair_le_right {α β γ : Type*} [Fintype α] {p : α → ℝ} (hp : ∀ a, 0 ≤ p a)
    (C : α → γ) (W : α → β) (c : γ) (w : β) :
    marginal p (fun a => (C a, W a)) (c, w) ≤ marginal p W w := by
  rw [marginal_eq_prob, marginal_eq_prob]
  exact prob_mono hp fun a h => (Prod.mk.inj h).2

/-- Elementary comparison 1 (`powers.tex`, Section 6.1): `E[1 / R_F(C, W)] ≤ 1`. -/
theorem expect_inv_likelihoodRatio_le_one {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {p : α → ℝ} (hp : IsProb p) (C : α → γ) (W : α → β) :
    expect p (fun a => (likelihoodRatio p C W (C a) (W a))⁻¹) ≤ 1 := by
  have hcomp := expect_comp_eq_expect_marginal p (fun a => (C a, W a))
    (fun x : γ × β => (likelihoodRatio p C W x.1 x.2)⁻¹)
  rw [hcomp]
  unfold expect
  rw [Fintype.sum_prod_type]
  have hterm : ∀ c : γ, ∀ w : β,
      marginal p (fun a => (C a, W a)) (c, w) * (likelihoodRatio p C W c w)⁻¹ ≤
        marginal p C c * marginal p W w := by
    intro c w
    set j := marginal p (fun a => (C a, W a)) (c, w)
    set ν := marginal p C c
    set σ := marginal p W w
    have hj0 : 0 ≤ j := marginal_nonneg hp.1 _ _
    have hν0 : 0 ≤ ν := marginal_nonneg hp.1 _ _
    have hσ0 : 0 ≤ σ := marginal_nonneg hp.1 _ _
    rcases eq_or_lt_of_le hj0 with hj_eq | hj_pos
    · rw [← hj_eq, zero_mul]
      exact mul_nonneg hν0 hσ0
    · have hν_pos : 0 < ν := lt_of_lt_of_le hj_pos (marginal_pair_le_left hp.1 C W c w)
      have hσ_pos : 0 < σ := lt_of_lt_of_le hj_pos (marginal_pair_le_right hp.1 C W c w)
      unfold likelihoodRatio
      change j * ((j / ν) / σ)⁻¹ ≤ ν * σ
      have heq : j * ((j / ν) / σ)⁻¹ = ν * σ := by
        field_simp [ne_of_gt hj_pos, ne_of_gt hν_pos, ne_of_gt hσ_pos]
      exact le_of_eq heq
  calc
    ∑ c : γ, ∑ w : β,
        marginal p (fun a => (C a, W a)) (c, w) * (likelihoodRatio p C W c w)⁻¹
        ≤ ∑ c : γ, ∑ w : β, marginal p C c * marginal p W w :=
          Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun w _ => hterm c w
    _ = (∑ c : γ, marginal p C c) * (∑ w : β, marginal p W w) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ = 1 := by rw [(hp.marginal C).2, (hp.marginal W).2, mul_one]

/-- Elementary comparison 2 (`powers.tex`, Section 6.1): for any deterministic subprobability
`Q₀` on the observation space, `E[Q₀(W) / σ(W)] ≤ 1`. -/
theorem expect_comparison_ratio_le_one {α β : Type*} [Fintype α] [Fintype β]
    {p : α → ℝ} (W : α → β) {Q₀ : β → ℝ} (hQ : IsSubProb Q₀) :
    expect p (fun a => Q₀ (W a) / marginal p W (W a)) ≤ 1 := by
  rw [expect_comp_eq_expect_marginal p W (fun w => Q₀ w / marginal p W w)]
  unfold expect
  calc
    ∑ w : β, marginal p W w * (Q₀ w / marginal p W w)
        ≤ ∑ w : β, Q₀ w := by
          refine Finset.sum_le_sum fun w _ => ?_
          by_cases hw : marginal p W w = 0
          · rw [hw, zero_mul]; exact hQ.1 w
          · rw [mul_div_cancel₀ _ hw]
    _ ≤ 1 := hQ.2

/-- Conditional expectation ratio bound (`powers.tex`, Section 6.4):
`∑ d, K(d) * (q(d) / K(d)) ≤ ∑ d, q(d)` for nonnegative `K, q`. -/
theorem sum_ratio_le_sum {ι : Type*} [Fintype ι] {K q : ι → ℝ}
    (hq : ∀ d, 0 ≤ q d) :
    ∑ d : ι, K d * (q d / K d) ≤ ∑ d : ι, q d := by
  refine Finset.sum_le_sum fun d _ => ?_
  by_cases hK : K d = 0
  · rw [hK, zero_mul]; exact hq d
  · rw [mul_div_cancel₀ _ hK]

/-- Elementary comparison 3, part (a) (`powers.tex`, Section 6.1): discarding records `w` with
`Pr(G₀ | W = w) < η` loses at most `η * ∑ a, p a` (at most `η` for a subprobability) from `G₀`. -/
theorem prune_low_cond_mass_loss {α β : Type*} [Fintype α] [Fintype β]
    {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) (G₀ : α → Prop) (W : α → β) {η : ℝ} (hη : 0 ≤ η) :
    prob p (fun a => G₀ a ∧ condProb p G₀ W (W a) < η) ≤ η * ∑ a, p a := by
  rw [← sum_prob_and_eq p _ W, ← sum_marginal p W, Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  by_cases hw : condProb p G₀ W w < η
  · have hle : prob p (fun a => (G₀ a ∧ condProb p G₀ W (W a) < η) ∧ W a = w) ≤
        prob p (fun a => G₀ a ∧ W a = w) :=
      prob_mono hp fun _ ⟨⟨hG, _⟩, hW⟩ => ⟨hG, hW⟩
    rw [← marginal_mul_condProb hp G₀ W w] at hle
    calc
      prob p (fun a => (G₀ a ∧ condProb p G₀ W (W a) < η) ∧ W a = w)
          ≤ marginal p W w * condProb p G₀ W w := hle
      _ ≤ marginal p W w * η :=
          mul_le_mul_of_nonneg_left (le_of_lt hw) (marginal_nonneg hp W w)
      _ = η * marginal p W w := mul_comm _ _
  · have h0 : prob p (fun a => (G₀ a ∧ condProb p G₀ W (W a) < η) ∧ W a = w) = 0 := by
      classical
      rw [prob_eq_sum_filter]
      refine Finset.sum_eq_zero fun a ha => ?_
      exfalso
      rcases (Finset.mem_filter.mp ha).2 with ⟨⟨_, hlt⟩, hW⟩
      rw [hW] at hlt
      exact hw hlt
    rw [h0]
    exact mul_nonneg hη (marginal_nonneg hp W w)

/-- Elementary comparison 3, part (b) (`powers.tex`, Section 6.1): on any retained record `w`
with `η ≤ Pr(G₀ | W = w)`, we have `Pr(W = w) ≤ η⁻¹ * Pr(G₀, W = w)`. -/
theorem marginal_le_inv_mul_prob_of_condProb_ge {α β : Type*} [Fintype α]
    {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) (G₀ : α → Prop) (W : α → β) {η : ℝ} (hη : 0 < η)
    {w : β} (hw : η ≤ condProb p G₀ W w) :
    marginal p W w ≤ η⁻¹ * prob p (fun a => G₀ a ∧ W a = w) := by
  have hmul : η * marginal p W w ≤ prob p (fun a => G₀ a ∧ W a = w) := by
    rw [← marginal_mul_condProb hp G₀ W w, mul_comm]
    exact mul_le_mul_of_nonneg_left hw (marginal_nonneg hp W w)
  have h1 := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr (le_of_lt hη))
  rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hη), one_mul] at h1

/-! ### Asymptotic Sequence Framework (`GraphSeq`, `ProbSeq`, `PositiveEvent`, `IsDiffuse`) -/

/-- A sequence of finite bipartite host graphs on `Fin (n j)` vertices. -/
structure GraphSeq where
  n : ℕ → ℕ
  host : ∀ j, BipartiteHost (n j)

/-- Restrict a `GraphSeq` to a subsequence `φ : ℕ → ℕ`. -/
def GraphSeq.subseq (G : GraphSeq) (φ : ℕ → ℕ) : GraphSeq where
  n := fun j => G.n (φ j)
  host := fun j => G.host (φ j)

/-- A sequence of finite probability spaces `(Ω j, law j)`. -/
structure ProbSeq where
  Ω : ℕ → Type*
  [fintype : ∀ j, Fintype (Ω j)]
  law : ∀ j, Ω j → ℝ
  isProb : ∀ j, IsProb (law j)

attribute [instance] ProbSeq.fintype

/-- Restrict a `ProbSeq` to a subsequence `φ : ℕ → ℕ`. -/
def ProbSeq.subseq (S : ProbSeq) (φ : ℕ → ℕ) : ProbSeq where
  Ω := fun j => S.Ω (φ j)
  fintype := fun j => S.fintype (φ j)
  law := fun j => S.law (φ j)
  isProb := fun j => S.isProb (φ j)

/-- An event sequence has positive probability along the sequence (`powers.tex`, Section 2.2):
`∃ ε > 0, ∀ j, ε ≤ Pr(E j)`. -/
def PositiveEvent (S : ProbSeq) (E : ∀ j, S.Ω j → Prop) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ j, ε ≤ prob (S.law j) (E j)

lemma PositiveEvent.subseq {S : ProbSeq} {E : ∀ j, S.Ω j → Prop}
    (hE : PositiveEvent S E) (φ : ℕ → ℕ) :
    PositiveEvent (S.subseq φ) (fun j => E (φ j)) := by
  rcases hE with ⟨ε, hε, hbound⟩
  exact ⟨ε, hε, fun j => hbound (φ j)⟩

lemma PositiveEvent.mono {S : ProbSeq} {E₁ E₂ : ∀ j, S.Ω j → Prop}
    (hE₁ : PositiveEvent S E₁) (hsub : ∀ j a, E₁ j a → E₂ j a) :
    PositiveEvent S E₂ := by
  rcases hE₁ with ⟨ε, hε, hbound⟩
  exact ⟨ε, hε, fun j => le_trans (hbound j) (prob_mono (S.isProb j).1 (hsub j))⟩

/-- `X` is diffuse given `W` on `E` along the sequence (`powers.tex`, eq. (3)):
`E[max_a Pr(E_j, X_j = a | W_j)] → 0` as `j → ∞`. -/
def IsDiffuse (S : ProbSeq) {β γ : ℕ → Type*} [∀ j, Fintype (β j)] [∀ j, Fintype (γ j)]
    (E : ∀ j, S.Ω j → Prop) (X : ∀ j, S.Ω j → γ j) (W : ∀ j, S.Ω j → β j) : Prop :=
  Tendsto (fun j => bestPredSuccess (S.law j) (E j) (X j) (W j)) atTop (nhds 0)

lemma IsDiffuse.subseq {S : ProbSeq} {β γ : ℕ → Type*}
    [∀ j, Fintype (β j)] [∀ j, Fintype (γ j)]
    {E : ∀ j, S.Ω j → Prop} {X : ∀ j, S.Ω j → γ j} {W : ∀ j, S.Ω j → β j}
    (hd : IsDiffuse S E X W) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    IsDiffuse (S.subseq φ) (fun j => E (φ j)) (fun j => X (φ j)) (fun j => W (φ j)) :=
  hd.comp hφ.tendsto_atTop

lemma IsDiffuse.mono_event {S : ProbSeq} {β γ : ℕ → Type*}
    [∀ j, Fintype (β j)] [∀ j, Fintype (γ j)]
    {E' E : ∀ j, S.Ω j → Prop} {X : ∀ j, S.Ω j → γ j} {W : ∀ j, S.Ω j → β j}
    (hd : IsDiffuse S E X W) (hsub : ∀ j a, E' j a → E j a) :
    IsDiffuse S E' X W :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd
    (fun j => bestPredSuccess_nonneg (S.isProb j).1 (E' j) (X j) (W j))
    (fun j => bestPredSuccess_mono_event (S.isProb j).1 (hsub j) (X j) (W j))

lemma IsDiffuse.of_factor {S : ProbSeq} {β β' γ : ℕ → Type*}
    [∀ j, Fintype (β j)] [∀ j, Fintype (β' j)] [∀ j, Fintype (γ j)]
    {E : ∀ j, S.Ω j → Prop} {X : ∀ j, S.Ω j → γ j}
    {W : ∀ j, S.Ω j → β j} {W' : ∀ j, S.Ω j → β' j}
    (hd : IsDiffuse S E X W)
    (hfac : ∀ j, ∃ φ : β j → β' j, ∀ a, E j a → W' j a = φ (W j a)) :
    IsDiffuse S E X W' := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd
    (fun j => bestPredSuccess_nonneg (S.isProb j).1 (E j) (X j) (W' j)) ?_
  intro j
  obtain ⟨φ, hφ⟩ := hfac j
  exact bestPredSuccess_le_of_factor (S.isProb j).1 (E j) (X j) (W j) (W' j) φ hφ

/-- Failure of diffuseness is equivalent to the existence of a deterministic predictor
succeeding on a positive event along a strictly increasing subsequence. -/
theorem not_isDiffuse_iff_exists_predictor_subseq {S : ProbSeq} {β γ : ℕ → Type*}
    [∀ j, Fintype (β j)] [∀ j, Fintype (γ j)] [∀ j, Nonempty (γ j)]
    {E : ∀ j, S.Ω j → Prop} {X : ∀ j, S.Ω j → γ j} {W : ∀ j, S.Ω j → β j} :
    ¬IsDiffuse S E X W ↔
      ∃ (φ : ℕ → ℕ) (ε : ℝ) (g : ∀ j, β (φ j) → γ (φ j)),
        StrictMono φ ∧ 0 < ε ∧
        ∀ j, ε ≤ prob (S.law (φ j)) (fun a => E (φ j) a ∧ X (φ j) a = g j (W (φ j) a)) := by
  constructor
  · intro hnd
    unfold IsDiffuse at hnd
    rw [Metric.tendsto_atTop] at hnd
    push Not at hnd
    rcases hnd with ⟨ε, hε, hfreq⟩
    have hfreq' : ∀ N : ℕ, ∃ j ≥ N, ε ≤ bestPredSuccess (S.law j) (E j) (X j) (W j) := by
      intro N
      obtain ⟨j, hjN, hdist⟩ := hfreq N
      refine ⟨j, hjN, ?_⟩
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (bestPredSuccess_nonneg (S.isProb j).1 (E j) (X j) (W j))] at hdist
      exact hdist
    obtain ⟨φ, hφ, hge⟩ := exists_strictMono_subseq_of_frequently hfreq'
    choose g hg using fun j =>
      exists_predictor_eq_bestPredSuccess (S.isProb (φ j)).1 (E (φ j)) (X (φ j)) (W (φ j))
    refine ⟨φ, ε, g, hφ, hε, fun j => ?_⟩
    rw [hg j]
    exact hge j
  · rintro ⟨φ, ε, g, hφ, hε, hge⟩ hd
    have hsub : Tendsto (fun j => bestPredSuccess (S.law (φ j)) (E (φ j)) (X (φ j)) (W (φ j)))
        atTop (nhds 0) := hd.comp hφ.tendsto_atTop
    rw [Metric.tendsto_atTop] at hsub
    obtain ⟨N, hN⟩ := hsub ε hε
    have hdist := hN N le_rfl
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (bestPredSuccess_nonneg (S.isProb (φ N)).1 (E (φ N)) (X (φ N)) (W (φ N)))]
      at hdist
    have hle := prob_predict_le_bestPredSuccess (S.isProb (φ N)).1
      (E (φ N)) (X (φ N)) (W (φ N)) (g N)
    linarith [hge N]

/-- Uniform vanishing atom bound from diffuseness (`powers.tex`, §§2.4, 3.1, 5.6):
if `X` is diffuse given `W` on `E`, then there exists `δ j → 0` (`δ j > 0`) such that
the mass of outcomes with `maxCondAtom(W) ≥ δ j` tends to `0`. -/
theorem IsDiffuse.uniform_atom_bound {S : ProbSeq} {β γ : ℕ → Type*}
    [∀ j, Fintype (β j)] [∀ j, Fintype (γ j)]
    {E : ∀ j, S.Ω j → Prop} {X : ∀ j, S.Ω j → γ j} {W : ∀ j, S.Ω j → β j}
    (hd : IsDiffuse S E X W) :
    ∃ δ : ℕ → ℝ, (∀ j, 0 < δ j) ∧ Tendsto δ atTop (nhds 0) ∧
      Tendsto (fun j => prob (S.law j)
        (fun a => δ j ≤ maxCondAtom (S.law j) (E j) (X j) (W j) (W j a)))
        atTop (nhds 0) := by
  let b : ℕ → ℝ := fun j => bestPredSuccess (S.law j) (E j) (X j) (W j)
  let δ : ℕ → ℝ := fun j => Real.sqrt (b j) + 1 / ((j : ℝ) + 1)
  have hb0 : ∀ j, 0 ≤ b j := fun j => bestPredSuccess_nonneg (S.isProb j).1 _ _ _
  have hδpos : ∀ j, 0 < δ j := fun j => by
    have h1 : 0 ≤ Real.sqrt (b j) := Real.sqrt_nonneg _
    have h2 : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    linarith
  have hδ0 : Tendsto δ atTop (nhds 0) := by
    have h1 : Tendsto (fun j => Real.sqrt (b j)) atTop (nhds 0) := by
      have hcomp := (Real.continuous_sqrt.tendsto 0).comp hd
      simpa [b, Function.comp_def, Real.sqrt_zero] using hcomp
    have h2 : Tendsto (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hadd := h1.add h2
    simpa [δ] using hadd
  refine ⟨δ, hδpos, hδ0, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ0
    (fun j => prob_nonneg (S.isProb j).1 _) ?_
  intro j
  have hmarkov := markov_subprob_div (S.isProb j).1
    (f := fun a => maxCondAtom (S.law j) (E j) (X j) (W j) (W j a))
    (fun a => maxCondAtom_nonneg (S.isProb j).1 _ _ _ _) (hδpos j)
  have hexp : expect (S.law j)
      (fun a => maxCondAtom (S.law j) (E j) (X j) (W j) (W j a)) = b j :=
    expect_comp_eq_expect_marginal (S.law j) (W j) (maxCondAtom (S.law j) (E j) (X j) (W j))
  rw [hexp] at hmarkov
  refine le_trans hmarkov ?_
  rw [div_le_iff₀ (hδpos j)]
  have hle : Real.sqrt (b j) ≤ δ j := by
    dsimp [δ]
    have h2 : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    linarith
  calc
    b j = Real.sqrt (b j) * Real.sqrt (b j) := (Real.mul_self_sqrt (hb0 j)).symm
    _ ≤ δ j * δ j := mul_le_mul hle hle (Real.sqrt_nonneg _) (le_of_lt (hδpos j))

/-- A `C`-parameterized condition `P C` holds on `E` outside arbitrarily small fixed loss
(`powers.tex`, Section 3.1): for every `η > 0`, there exist `C > 0` and `j₀` such that for
all `j ≥ j₀`, the `E`-mass failing `P C` is at most `η`. -/
def HoldsOutsideSmallLoss (S : ProbSeq) (E : ∀ j, S.Ω j → Prop)
    (P : ℝ → ∀ j, S.Ω j → Prop) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∃ j₀ : ℕ, ∀ j ≥ j₀,
    prob (S.law j) (fun a => E j a ∧ ¬P C j a) ≤ η

/-- `f ≤ C * g` holds on `E` outside arbitrarily small fixed loss (`powers.tex`, Section 3.1). -/
def ArbitrarilySmallLoss (S : ProbSeq) (E : ∀ j, S.Ω j → Prop)
    (f g : ∀ j, S.Ω j → ℝ) : Prop :=
  HoldsOutsideSmallLoss S E (fun C j a => f j a ≤ C * g j a)

lemma ArbitrarilySmallLoss.subseq {S : ProbSeq} {E : ∀ j, S.Ω j → Prop}
    {f g : ∀ j, S.Ω j → ℝ} (h : ArbitrarilySmallLoss S E f g)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ArbitrarilySmallLoss (S.subseq φ) (fun j => E (φ j)) (fun j => f (φ j)) (fun j => g (φ j)) := by
  intro η hη
  obtain ⟨C, hC, j₀, hj₀⟩ := h η hη
  refine ⟨C, hC, j₀, fun j hj => ?_⟩
  exact hj₀ (φ j) (le_trans hj (hφ.id_le j))

lemma ArbitrarilySmallLoss.mono_event {S : ProbSeq} {E' E : ∀ j, S.Ω j → Prop}
    {f g : ∀ j, S.Ω j → ℝ} (h : ArbitrarilySmallLoss S E f g)
    (hsub : ∀ j a, E' j a → E j a) :
    ArbitrarilySmallLoss S E' f g := by
  intro η hη
  obtain ⟨C, hC, j₀, hj₀⟩ := h η hη
  refine ⟨C, hC, j₀, fun j hj => ?_⟩
  exact le_trans (prob_mono (S.isProb j).1 fun a ⟨h1, h2⟩ => ⟨hsub j a h1, h2⟩) (hj₀ j hj)

/-- Uniformly bounded expectation of `f / g` on `E` yields `f ≲ g` outside arbitrarily small
fixed loss by Markov's inequality. -/
theorem ArbitrarilySmallLoss.of_bounded_expect {S : ProbSeq} {E : ∀ j, S.Ω j → Prop}
    {f g : ∀ j, S.Ω j → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ j a, E j a → 0 ≤ f j a) (hg : ∀ j a, E j a → 0 < g j a)
    (hexp : ∀ j, expect (restrict (S.law j) (E j)) (fun a => f j a / g j a) ≤ B) :
    ArbitrarilySmallLoss S E f g := by
  intro η hη
  let C : ℝ := (B + 1) / η
  have hC : 0 < C := div_pos (by linarith) hη
  refine ⟨C, hC, 0, fun j _ => ?_⟩
  have hsub : prob (S.law j) (fun a => E j a ∧ ¬(f j a ≤ C * g j a)) ≤
      prob (S.law j) (fun a => E j a ∧ C ≤ f j a / g j a) := by
    refine prob_mono (S.isProb j).1 fun a ⟨hE, hnot⟩ => ?_
    refine ⟨hE, ?_⟩
    push Not at hnot
    exact le_of_lt ((lt_div_iff₀ (hg j a hE)).mpr hnot)
  have hm := markov_subprob_restrict (E j) (S.isProb j).1
    (f := fun a => f j a / g j a)
    (fun a hE => div_nonneg (hf j a hE) (le_of_lt (hg j a hE))) hC
  calc
    prob (S.law j) (fun a => E j a ∧ ¬(f j a ≤ C * g j a))
        ≤ expect (restrict (S.law j) (E j)) (fun a => f j a / g j a) / C := le_trans hsub hm
    _ ≤ B / C := div_le_div_of_nonneg_right (hexp j) (le_of_lt hC)
    _ ≤ (B + 1) / C := div_le_div_of_nonneg_right (by linarith) (le_of_lt hC)
    _ = η := by simp [C, ne_of_gt (show (0 : ℝ) < B + 1 by linarith)]

/-- Failure of `ArbitrarilySmallLoss` yields `η₀ > 0` and a strictly increasing subsequence
on whose `j`-th term `f > (j + 1) * g` on an `E`-subset of mass at least `η₀`
(`powers.tex`, Section 6.1). -/
theorem not_arbitrarilySmallLoss_exists_subseq {S : ProbSeq} {E : ∀ j, S.Ω j → Prop}
    {f g : ∀ j, S.Ω j → ℝ} (hnot : ¬ArbitrarilySmallLoss S E f g) :
    ∃ (η₀ : ℝ) (φ : ℕ → ℕ), 0 < η₀ ∧ StrictMono φ ∧
      ∀ j : ℕ, η₀ ≤ prob (S.law (φ j))
        (fun a => E (φ j) a ∧ ((j : ℝ) + 1) * g (φ j) a < f (φ j) a) := by
  classical
  unfold ArbitrarilySmallLoss HoldsOutsideSmallLoss at hnot
  push Not at hnot
  rcases hnot with ⟨η₀, hη₀, hfail⟩
  obtain ⟨φ, hφ0, hφs⟩ : ∃ φ : ℕ → ℕ,
      φ 0 = Classical.choose (hfail 1 zero_lt_one 0) ∧
      ∀ n, φ (n + 1) = Classical.choose (hfail ((n : ℝ) + 2) (by positivity) (φ n + 1)) :=
    ⟨Nat.rec (Classical.choose (hfail 1 zero_lt_one 0))
        (fun n prev => Classical.choose (hfail ((n : ℝ) + 2) (by positivity) (prev + 1))),
      rfl, fun _ => rfl⟩
  have hstep : ∀ n, φ n < φ (n + 1) := by
    intro n
    rw [hφs n]
    exact Nat.lt_of_succ_le (Classical.choose_spec (hfail ((n : ℝ) + 2) (by positivity) (φ n + 1))).1
  have hbound : ∀ j : ℕ, η₀ ≤ prob (S.law (φ j))
      (fun a => E (φ j) a ∧ ((j : ℝ) + 1) * g (φ j) a < f (φ j) a) := by
    intro j
    cases j with
    | zero =>
      have hspec := (Classical.choose_spec (hfail 1 zero_lt_one 0)).2
      rw [← hφ0] at hspec
      refine le_trans (le_of_lt hspec) (le_of_eq (prob_congr (fun _ => rfl) fun a => ?_))
      simp
    | succ m =>
      have hspec := (Classical.choose_spec (hfail ((m : ℝ) + 2) (by positivity) (φ m + 1))).2
      rw [← hφs m] at hspec
      refine le_trans (le_of_lt hspec) (le_of_eq (prob_congr (fun _ => rfl) fun a => ?_))
      have hcast : ((Nat.succ m : ℕ) : ℝ) + 1 = (m : ℝ) + 2 := by push_cast; ring
      rw [hcast]
  exact ⟨η₀, φ, hη₀, strictMono_nat_of_lt_succ hstep, hbound⟩

end BalancedTreePowers
