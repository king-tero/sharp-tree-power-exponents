import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Pure Numerical and Tree-Weight Inequalities

Self-contained algebraic, counting, and weight inequalities from `powers.tex`:
- Section 6.2: Truncation superadditivity (`b_y + ∑ β(J') ≥ β(J)`).
- Section 6.4: Determinant integer inequality (`eq:determinant`).
- Section 7: High-density branch counting (`eq:position`), branch comparison,
  and residual bounds for `q ≥ 4`, including the integer endpoint `(q, ε) = (4, 1)`.
- Section 8: Density `3 ≤ λ < 4` strong/weak branch comparisons (`eq:strong`, `eq:weak`),
  two-child bound (§8.2), and remaining one-child bound (`eq:final`, `eq:residual`, §8.4).
- Appendix A: Low-density subset inequality (`eq:subsets`, `1 < λ < 2`).
-/

namespace BalancedTreePowers

/-! ## Basic weight and parameter definitions -/

/-- Tree vertex weight sum `w(U) = ∑_{z ∈ U} (1 + r_z - λ)`. -/
noncomputable def treeWeight {α : Type*} (lam : ℝ) (r : α → ℕ) (U : Finset α) : ℝ :=
  ∑ z ∈ U, (1 + (r z : ℝ) - lam)

/-- Local conditioned-list gain `b_z` from Section 4:
`1` on `A`-positions with `r_z = q` (and `0` otherwise), and `max(0, r_z - 2)` on `B`-positions. -/
def bVertex (q : ℕ) (isA : Bool) (r : ℕ) : ℕ :=
  if isA then (if r = q then 1 else 0) else r - 2

/-- Subtree gain sum `b(U) = ∑_{z ∈ U} b_z`. -/
def bCount {α : Type*} (q : ℕ) (isA : α → Bool) (r : α → ℕ) (U : Finset α) : ℕ :=
  ∑ z ∈ U, bVertex q (isA z) (r z)

/-- Count `N_1(U)` of positions in `U` with exactly one root. -/
def n1Count {α : Type*} (r : α → ℕ) (U : Finset α) : ℕ :=
  (U.filter (fun z => r z = 1)).card

/-- Score exponent `γ = 1 / (q - 1)`. -/
noncomputable def gamma (q : ℕ) : ℝ :=
  1 / ((q : ℝ) - 1)

/-- Slope slack `ξ` from `eq:slope` (`1/10` for `3 ≤ λ ≤ 4`, else `(q - 3 - ε)/(2(q-1)(q+1))`). -/
noncomputable def xi (q : ℕ) (eps : ℝ) : ℝ :=
  if q = 3 ∨ (q = 4 ∧ eps = 1) then (1 / 10 : ℝ)
  else ((q : ℝ) - 3 - eps) / (2 * ((q : ℝ) - 1) * ((q : ℝ) + 1))

/-- Comparison slope `α = γ + ξ` from `eq:slope`. -/
noncomputable def alpha (q : ℕ) (eps : ℝ) : ℝ :=
  gamma q + xi q eps

/-- Section 7 coefficients `a = 2/(q - 1)`, `c_1 = 1 - a ε`, `c_0 = 1 - a`. -/
noncomputable def highA (q : ℕ) : ℝ :=
  2 / ((q : ℝ) - 1)

noncomputable def highC1 (q : ℕ) (eps : ℝ) : ℝ :=
  1 - highA q * eps

noncomputable def highC0 (q : ℕ) : ℝ :=
  1 - highA q

/-- Section 8 truncation threshold `K = 1 + (3/5)(1 + z)` for `q = 3`. -/
noncomputable def threeK (z : ℝ) : ℝ :=
  1 + (3 / 5 : ℝ) * (1 + z)

/-- Section 8 truncated gain `β(U) = min(b(U), K)` for `q = 3, h > 0`. -/
noncomputable def betaThree (z : ℝ) (b : ℕ) : ℝ :=
  min (b : ℝ) (threeK z)

/-- Full piecewise gain `β(F)` from Section 6. -/
noncomputable def betaVal (q : ℕ) (h lam : ℝ) (b : ℕ) : ℝ :=
  if q = 3 ∧ 0 < h then betaThree ((lam - 3) / h) b else (b : ℝ)

/-! ## Elementary parameter identities and bounds -/

lemma treeWeight_eq {α : Type*} (lam : ℝ) (r : α → ℕ) (U : Finset α) :
    treeWeight lam r U = (1 - lam) * (U.card : ℝ) + ((∑ z ∈ U, r z : ℕ) : ℝ) := by
  unfold treeWeight
  have hrew : ∀ z ∈ U, (1 + (r z : ℝ) - lam) = (1 - lam) + (r z : ℝ) := fun z _ => by ring
  rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    Nat.cast_sum]
  ring

lemma gamma_pos {q : ℕ} (hq : 2 ≤ q) : 0 < gamma q := by
  unfold gamma
  have hq' : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hden : 0 < (q : ℝ) - 1 := by linarith
  positivity

lemma xi_pos {q : ℕ} {eps : ℝ} (hq : 3 ≤ q) (heps_le : eps ≤ 1) : 0 < xi q eps := by
  unfold xi
  split_ifs with h
  · norm_num
  · have hq4 : 4 ≤ q := by omega
    have hnum : 0 < (q : ℝ) - 3 - eps := by
      by_cases hq4eq : q = 4
      · subst hq4eq
        have hne : eps ≠ 1 := fun h1 => h (Or.inr ⟨rfl, h1⟩)
        have hlt : eps < 1 := lt_of_le_of_ne heps_le hne
        norm_num
        linarith
      · have hq5 : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 5 ≤ q by omega)
        linarith
    have hden1 : 0 < (q : ℝ) - 1 := by
      have : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq4
      linarith
    have hden2 : 0 < (q : ℝ) + 1 := by positivity
    positivity

lemma alpha_pos {q : ℕ} {eps : ℝ} (hq : 3 ≤ q) (heps_le : eps ≤ 1) : 0 < alpha q eps := by
  unfold alpha
  have h1 := gamma_pos (show 2 ≤ q by omega)
  have h2 := xi_pos hq heps_le
  linarith

lemma alpha_three (eps : ℝ) : alpha 3 eps = 3 / 5 := by
  unfold alpha gamma xi
  simp only [true_or, ↓reduceIte]
  norm_num

lemma alpha_four_one : alpha 4 1 = 13 / 30 := by
  unfold alpha gamma xi
  simp only [and_self, or_true, ↓reduceIte]
  norm_num

lemma highA_eq_two_gamma (q : ℕ) : highA q = 2 * gamma q := by
  unfold highA gamma
  ring

lemma highC0_pos {q : ℕ} (hq : 4 ≤ q) : 0 < highC0 q := by
  unfold highC0 highA
  have hq' : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hden : 0 < (q : ℝ) - 1 := by linarith
  rw [sub_pos, div_lt_one hden]
  linarith

lemma highC1_pos {q : ℕ} {eps : ℝ} (hq : 4 ≤ q) (heps_le : eps ≤ 1) : 0 < highC1 q eps := by
  unfold highC1 highA
  have hq' : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hden : 0 < (q : ℝ) - 1 := by linarith
  have ha_pos : 0 < 2 / ((q : ℝ) - 1) := by positivity
  have h1 : 2 / ((q : ℝ) - 1) * eps ≤ 2 / ((q : ℝ) - 1) * 1 :=
    mul_le_mul_of_nonneg_left heps_le (le_of_lt ha_pos)
  have h2 : 2 / ((q : ℝ) - 1) < 1 := (div_lt_one hden).2 (by linarith)
  linarith

lemma highC0_ge_gamma {q : ℕ} (hq : 4 ≤ q) : gamma q ≤ highC0 q := by
  unfold highC0 highA gamma
  have hq' : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hden : 0 < (q : ℝ) - 1 := by linarith
  rw [le_sub_iff_add_le, ← add_div, div_le_one hden]
  linarith

lemma threeK_ge_eight_fifths {z : ℝ} (hz : 0 ≤ z) : (8 / 5 : ℝ) ≤ threeK z := by
  unfold threeK
  linarith

lemma threeK_ge_one {z : ℝ} (hz : 0 ≤ z) : (1 : ℝ) ≤ threeK z := by
  linarith [threeK_ge_eight_fifths hz]

/-- Section 6.3 and Section 7.3 upward branch bound: `1 + 2 γ k_u ≤ m`. -/
lemma upward_branch_bound {q m e k_u : ℕ} (hq : 3 ≤ q) (he : e ≤ 1)
    (hme : 2 ≤ m + e) (hku : k_u + e ≤ 1) :
    1 + 2 * gamma q * (k_u : ℝ) ≤ (m : ℝ) := by
  unfold gamma
  have hq' : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hden : (2 : ℝ) ≤ (q : ℝ) - 1 := by linarith
  have hden_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  by_cases he1 : e = 1
  · have hku0 : k_u = 0 := by omega
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    subst hku0
    simp only [Nat.cast_zero, mul_zero, add_zero]
    exact hm1
  · have he0 : e = 0 := by omega
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
    have hku1 : (k_u : ℝ) ≤ 1 := by exact_mod_cast (show k_u ≤ 1 by omega)
    have h2g : 2 * (1 / ((q : ℝ) - 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one hden_pos]
      exact hden
    have h2g_nonneg : 0 ≤ 2 * (1 / ((q : ℝ) - 1)) := by positivity
    nlinarith

lemma upward_branch_bound_le_t {q m e t k_u : ℕ} (hq : 3 ≤ q) (he : e ≤ 1)
    (hme : 2 ≤ m + e) (hmt : m ≤ t) (hku : k_u + e ≤ 1) :
    1 + 2 * gamma q * (k_u : ℝ) ≤ (t : ℝ) := by
  have hm : (m : ℝ) ≤ (t : ℝ) := by exact_mod_cast hmt
  linarith [upward_branch_bound hq he hme hku]

/-! ## 5. Truncation superadditivity (Section 6.2) -/

/-- Section 6.2 truncation superadditivity for arbitrary nonnegative real gains:
if `b(J) = b_y + ∑ b(J')` and `K ≥ 0`, then `min(b(J), K) ≤ b_y + ∑ min(b(J'), K)`. -/
theorem truncation_superadd {ι : Type*} (K b_y b_J : ℝ) (S : Finset ι) (b_child : ι → ℝ)
    (hK : 0 ≤ K) (hby : 0 ≤ b_y) (hbc : ∀ j ∈ S, 0 ≤ b_child j)
    (hadd : b_J = b_y + ∑ j ∈ S, b_child j) :
    min b_J K ≤ b_y + ∑ j ∈ S, min (b_child j) K := by
  by_cases hcap : ∃ j ∈ S, K ≤ b_child j
  · rcases hcap with ⟨j0, hj0, hK_le⟩
    have hnonneg : ∀ j ∈ S, 0 ≤ min (b_child j) K := fun j hj => le_min (hbc j hj) hK
    have hsingle : min (b_child j0) K ≤ ∑ j ∈ S, min (b_child j) K :=
      Finset.single_le_sum hnonneg hj0
    rw [min_eq_right hK_le] at hsingle
    exact le_trans (min_le_right b_J K) (by linarith)
  · have hlt : ∀ j ∈ S, b_child j ≤ K := by
      intro j hj
      by_contra hnot
      exact hcap ⟨j, hj, le_of_not_ge hnot⟩
    have hsum_eq : ∑ j ∈ S, min (b_child j) K = ∑ j ∈ S, b_child j :=
      Finset.sum_congr rfl (fun j hj => min_eq_left (hlt j hj))
    rw [hsum_eq, ← hadd]
    exact min_le_left b_J K

/-- Natural-number specialization of `truncation_superadd`. -/
theorem truncation_superadd_nat {ι : Type*} (K : ℝ) (hK : 0 ≤ K)
    (b_y b_J : ℕ) (S : Finset ι) (b_child : ι → ℕ)
    (hadd : b_J = b_y + ∑ j ∈ S, b_child j) :
    min (b_J : ℝ) K ≤ (b_y : ℝ) + ∑ j ∈ S, min (b_child j : ℝ) K := by
  apply truncation_superadd K (b_y : ℝ) (b_J : ℝ) S (fun j => (b_child j : ℝ)) hK
  · exact Nat.cast_nonneg b_y
  · intro j _
    exact Nat.cast_nonneg (b_child j)
  · rw [hadd, Nat.cast_add, Nat.cast_sum]

/-- Superadditivity of the full piecewise gain `β(F)` from Section 6.2. -/
theorem betaVal_superadd {ι : Type*} (q : ℕ) (h lam : ℝ)
    (b_y b_J : ℕ) (S : Finset ι) (b_child : ι → ℕ)
    (hlam : q = 3 → 3 ≤ lam)
    (hadd : b_J = b_y + ∑ j ∈ S, b_child j) :
    betaVal q h lam b_J ≤ (b_y : ℝ) + ∑ j ∈ S, betaVal q h lam (b_child j) := by
  unfold betaVal
  split_ifs with hcond
  · rcases hcond with ⟨hq3, hh⟩
    unfold betaThree
    have hz : 0 ≤ (lam - 3) / h := div_nonneg (by linarith [hlam hq3]) (le_of_lt hh)
    have hK : 0 ≤ threeK ((lam - 3) / h) := by linarith [threeK_ge_one hz]
    exact truncation_superadd_nat (threeK ((lam - 3) / h)) hK b_y b_J S b_child hadd
  · rw [hadd, Nat.cast_add, Nat.cast_sum]

/-! ## 1. Determinant integer inequality (`eq:determinant`, Section 6.4) -/

/-- Section 6.4 `eq:determinant` (pure algebraic form):
for `w_J = (1 - λ)|J| + R_J`, `w_L = (1 - λ)|L| + R_L`, `δ = 1 - w_J ≥ 0`,
`w_L > 0`, and `|J| ≥ 1`, the `(1 - λ)` terms cancel to leave a positive integer,
hence `δ |L| + w_L |J| ≥ 1`. -/
theorem determinant_ineq {lam wJ wL δ : ℝ} {cardJ cardL R_J R_L : ℕ}
    (hJ : 0 < cardJ)
    (hwJ : wJ = (1 - lam) * (cardJ : ℝ) + (R_J : ℝ))
    (hwL : wL = (1 - lam) * (cardL : ℝ) + (R_L : ℝ))
    (hδ_eq : δ = 1 - wJ)
    (hδ : 0 ≤ δ) (hwL_pos : 0 < wL) :
    1 ≤ δ * (cardL : ℝ) + wL * (cardJ : ℝ) := by
  let n : ℤ := (cardL : ℤ) - (R_J : ℤ) * (cardL : ℤ) + (R_L : ℤ) * (cardJ : ℤ)
  have hident : δ * (cardL : ℝ) + wL * (cardJ : ℝ) = (n : ℝ) := by
    rw [hδ_eq, hwJ, hwL]
    push_cast [n]
    ring
  have hJ_pos : (0 : ℝ) < (cardJ : ℝ) := by exact_mod_cast hJ
  have hpos : (0 : ℝ) < (n : ℝ) := by
    rw [← hident]
    have h1 : 0 ≤ δ * (cardL : ℝ) := mul_nonneg hδ (Nat.cast_nonneg cardL)
    have h2 : 0 < wL * (cardJ : ℝ) := mul_pos hwL_pos hJ_pos
    linarith
  have hn_pos : (0 : ℤ) < n := Int.cast_pos.mp hpos
  have hn_ge : (1 : ℤ) ≤ n := by omega
  rw [hident]
  exact_mod_cast hn_ge

/-- Section 6.4 `eq:determinant` directly on finite sets `J, L` with `treeWeight`. -/
theorem determinant_ineq_finset {α : Type*} {lam : ℝ} {r : α → ℕ} {J L : Finset α}
    (hJ : J.Nonempty)
    (hδ : 0 ≤ 1 - treeWeight lam r J)
    (hwL : 0 < treeWeight lam r L) :
    1 ≤ (1 - treeWeight lam r J) * (L.card : ℝ) + treeWeight lam r L * (J.card : ℝ) := by
  exact determinant_ineq (Finset.card_pos.mpr hJ)
    (treeWeight_eq lam r J) (treeWeight_eq lam r L) rfl hδ hwL

/-! ## 2. High-density branch counting and comparison (Section 7, `q ≥ 4`) -/

private lemma position_term_ge {q r : ℕ} (hq : 3 ≤ q) (isA : Bool) (hr : r ≤ q) :
    (if isA = false then ((q : ℤ) - 3) else 0) +
      (if isA = true ∧ r ≠ q then -((q : ℤ) - 3) else 0)
    ≤ 2 * ((q : ℤ) - (r : ℤ)) - ((q : ℤ) - 1) * (1 - (bVertex q isA r : ℤ)) := by
  cases isA
  · unfold bVertex
    simp only [Bool.false_eq_true, false_and, ↓reduceIte, add_zero]
    by_cases hr2 : r ≤ 2
    · have hb : r - 2 = 0 := by omega
      rw [hb]
      omega
    · have hb : ((r - 2 : ℕ) : ℤ) = (r : ℤ) - 2 := by omega
      rw [hb]
      have hident : 2 * ((q : ℤ) - (r : ℤ)) - ((q : ℤ) - 1) * (1 - ((r : ℤ) - 2)) =
          ((q : ℤ) - 3) * ((r : ℤ) - 1) := by ring
      rw [hident]
      have hq3 : (0 : ℤ) ≤ (q : ℤ) - 3 := by omega
      have hr1 : (1 : ℤ) ≤ (r : ℤ) - 1 := by omega
      nlinarith
  · unfold bVertex
    simp only [Bool.true_eq_false, ↓reduceIte, zero_add, true_and]
    by_cases hrq : r = q
    · subst hrq
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, sub_self, mul_zero, Nat.cast_one]
      exact le_refl 0
    · simp only [hrq, ↓reduceIte, Nat.cast_zero]
      omega

/-- Section 7.1 `eq:position`: for `q ≥ 3`, `ε = q + 1 - λ`, and any branch `L` with
`r_z ≤ q` and `#(non-q-root A-vertices) + 1 ≤ #(B-vertices)`, we have
`b(L) ≥ c_1 |L| + c_0 + a w(L)`. -/
theorem position_count_ineq {α : Type*} {q : ℕ} {lam eps : ℝ}
    {isA : α → Bool} {r : α → ℕ} {L : Finset α}
    (hq : 3 ≤ q) (heps : eps = (q : ℝ) + 1 - lam)
    (hr : ∀ z ∈ L, r z ≤ q)
    (hstruct : (L.filter (fun z => isA z = true ∧ r z ≠ q)).card + 1 ≤
      (L.filter (fun z => isA z = false)).card) :
    highC1 q eps * (L.card : ℝ) + highC0 q + highA q * treeWeight lam r L
      ≤ (bCount q isA r L : ℝ) := by
  have hsum_int :
      ((q : ℤ) - 3) ≤
        ∑ z ∈ L, (2 * ((q : ℤ) - (r z : ℤ)) -
          ((q : ℤ) - 1) * (1 - (bVertex q (isA z) (r z) : ℤ))) := by
    have h1 :
        ∑ z ∈ L, ((if isA z = false then ((q : ℤ) - 3) else 0) +
          (if isA z = true ∧ r z ≠ q then -((q : ℤ) - 3) else 0))
        ≤ ∑ z ∈ L, (2 * ((q : ℤ) - (r z : ℤ)) -
          ((q : ℤ) - 1) * (1 - (bVertex q (isA z) (r z) : ℤ))) :=
      Finset.sum_le_sum (fun z hz => position_term_ge hq (isA z) (hr z hz))
    have h2 :
        ∑ z ∈ L, ((if isA z = false then ((q : ℤ) - 3) else 0) +
          (if isA z = true ∧ r z ≠ q then -((q : ℤ) - 3) else 0))
        = (((L.filter (fun z => isA z = false)).card : ℤ) -
            ((L.filter (fun z => isA z = true ∧ r z ≠ q)).card : ℤ)) * ((q : ℤ) - 3) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
        Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      ring
    have hdiff : (1 : ℤ) ≤
        ((L.filter (fun z => isA z = false)).card : ℤ) -
          ((L.filter (fun z => isA z = true ∧ r z ≠ q)).card : ℤ) := by omega
    have hq3 : (0 : ℤ) ≤ (q : ℤ) - 3 := by omega
    have h3 : ((q : ℤ) - 3) ≤
        (((L.filter (fun z => isA z = false)).card : ℤ) -
          ((L.filter (fun z => isA z = true ∧ r z ≠ q)).card : ℤ)) * ((q : ℤ) - 3) := by
      nlinarith
    linarith
  have hsum_real :
      ((q : ℝ) - 3) ≤
        ∑ z ∈ L, (2 * ((q : ℝ) - (r z : ℝ)) -
          ((q : ℝ) - 1) * (1 - (bVertex q (isA z) (r z) : ℝ))) := by
    have hcast : (((q : ℤ) - 3 : ℤ) : ℝ) ≤
        ((∑ z ∈ L, (2 * ((q : ℤ) - (r z : ℤ)) -
          ((q : ℤ) - 1) * (1 - (bVertex q (isA z) (r z) : ℤ))) : ℤ) : ℝ) := by
      exact_mod_cast hsum_int
    push_cast at hcast
    exact hcast
  have hrew :
      ∑ z ∈ L, (2 * ((q : ℝ) - (r z : ℝ)) -
          ((q : ℝ) - 1) * (1 - (bVertex q (isA z) (r z) : ℝ)))
      = 2 * eps * (L.card : ℝ) - 2 * treeWeight lam r L
          - ((q : ℝ) - 1) * (L.card : ℝ) + ((q : ℝ) - 1) * (bCount q isA r L : ℝ) := by
    unfold treeWeight bCount
    have hpt : ∀ z ∈ L,
        2 * ((q : ℝ) - (r z : ℝ)) - ((q : ℝ) - 1) * (1 - (bVertex q (isA z) (r z) : ℝ))
        = (2 * eps - ((q : ℝ) - 1)) + (-2 * (1 + (r z : ℝ) - lam))
            + (((q : ℝ) - 1) * (bVertex q (isA z) (r z) : ℝ)) := by
      intro z _
      rw [heps]
      ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum, Nat.cast_sum]
    ring
  rw [hrew] at hsum_real
  have hden : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  unfold highC1 highC0 highA
  have hmul :
      ((q : ℝ) - 1) * ((1 - 2 / ((q : ℝ) - 1) * eps) * (L.card : ℝ) +
        (1 - 2 / ((q : ℝ) - 1)) + 2 / ((q : ℝ) - 1) * treeWeight lam r L)
      ≤ ((q : ℝ) - 1) * (bCount q isA r L : ℝ) := by
    have hsimp :
        ((q : ℝ) - 1) * ((1 - 2 / ((q : ℝ) - 1) * eps) * (L.card : ℝ) +
          (1 - 2 / ((q : ℝ) - 1)) + 2 / ((q : ℝ) - 1) * treeWeight lam r L)
        = (((q : ℝ) - 1) - 2 * eps) * (L.card : ℝ) + ((q : ℝ) - 3) + 2 * treeWeight lam r L := by
      field_simp [ne_of_gt hden]
      ring
    rw [hsimp]
    linarith
  exact le_of_mul_le_mul_left hmul hden

/-- Section 7.2 pairwise branch comparison: `w(L) * (H_i - 1) ≥ c_1 + c_0 δ_i`. -/
theorem high_branch_compare_pair {q : ℕ} {eps h wJ wL δ bJ bL H : ℝ} {cardJ cardL : ℕ}
    (hq : 4 ≤ q) (heps_le : eps ≤ 1)
    (hδ_def : δ = 1 - wJ) (hδ : 0 ≤ δ) (hwL : 0 < wL)
    (hH : H = bJ + δ / h)
    (hposJ : highC1 q eps * (cardJ : ℝ) + highC0 q + highA q * wJ ≤ bJ)
    (hposL : highC1 q eps * (cardL : ℝ) + highC0 q + highA q * wL ≤ bL)
    (hwhL : bL ≤ wL / h)
    (hdet : 1 ≤ δ * (cardL : ℝ) + wL * (cardJ : ℝ)) :
    highC1 q eps + highC0 q * δ ≤ wL * (H - 1) := by
  have hc1_nonneg : 0 ≤ highC1 q eps := le_of_lt (highC1_pos hq heps_le)
  have hbJ1 : highC1 q eps * (cardJ : ℝ) - highA q * δ ≤ bJ - 1 := by
    have : highC0 q + highA q * wJ - 1 = -highA q * δ := by
      unfold highC0
      rw [hδ_def]
      ring
    linarith
  have hstep1 :
      wL * (highC1 q eps * (cardJ : ℝ) - highA q * δ) + δ * bL ≤ wL * (H - 1) := by
    have hrew : wL * (H - 1) = wL * (bJ - 1) + δ * (wL / h) := by
      rw [hH]
      ring
    rw [hrew]
    have h1 : wL * (highC1 q eps * (cardJ : ℝ) - highA q * δ) ≤ wL * (bJ - 1) :=
      mul_le_mul_of_nonneg_left hbJ1 (le_of_lt hwL)
    have h2 : δ * bL ≤ δ * (wL / h) := mul_le_mul_of_nonneg_left hwhL hδ
    linarith
  have hstep2 :
      highC1 q eps * (wL * (cardJ : ℝ) + δ * (cardL : ℝ)) + highC0 q * δ
        ≤ wL * (highC1 q eps * (cardJ : ℝ) - highA q * δ) + δ * bL := by
    have h2 : δ * (highC1 q eps * (cardL : ℝ) + highC0 q + highA q * wL) ≤ δ * bL :=
      mul_le_mul_of_nonneg_left hposL hδ
    linarith
  have hstep3 :
      highC1 q eps + highC0 q * δ
        ≤ highC1 q eps * (wL * (cardJ : ℝ) + δ * (cardL : ℝ)) + highC0 q * δ := by
    nlinarith
  linarith

/-- Section 7.2 single-branch lower bound `H_i - 1 ≥ c_1 + c_0 δ_i`. -/
theorem high_H_sub_one_ge {q : ℕ} {eps h wJ δ bJ H : ℝ} {cardJ : ℕ}
    (hq : 4 ≤ q) (heps_le : eps ≤ 1)
    (hh_pos : 0 < h) (hh_le : h ≤ 1)
    (hδ_def : δ = 1 - wJ) (hδ : 0 ≤ δ) (hcardJ : 1 ≤ cardJ)
    (hH : H = bJ + δ / h)
    (hposJ : highC1 q eps * (cardJ : ℝ) + highC0 q + highA q * wJ ≤ bJ) :
    highC1 q eps + highC0 q * δ ≤ H - 1 := by
  have hc1_nonneg : 0 ≤ highC1 q eps := le_of_lt (highC1_pos hq heps_le)
  have hcard_real : (1 : ℝ) ≤ (cardJ : ℝ) := by exact_mod_cast hcardJ
  have hδh : δ ≤ δ / h := by
    rw [le_div_iff₀ hh_pos]
    nlinarith
  have hident : highC0 q + highA q * wJ - 1 + δ = highC0 q * δ := by
    unfold highC0
    rw [hδ_def]
    ring
  nlinarith

/-- Section 7.2 averaged bound `R ≥ C_* > 0`. -/
theorem high_R_ge_Cstar_pos {ι : Type*} {q : ℕ} {eps : ℝ}
    {I_sel : Finset ι} {δ H : ι → ℝ}
    (hq : 4 ≤ q) (heps_le : eps ≤ 1) (hI : I_sel.Nonempty)
    (hδ : ∀ i ∈ I_sel, 0 ≤ δ i)
    (hH : ∀ i ∈ I_sel, highC1 q eps + highC0 q * δ i ≤ H i - 1) :
    let m : ℝ := (I_sel.card : ℝ)
    let S0 : ℝ := ∑ i ∈ I_sel, δ i
    let R : ℝ := (∑ i ∈ I_sel, H i) / m - 1
    let Cstar : ℝ := highC1 q eps + highC0 q * (S0 / m)
    0 < Cstar ∧ Cstar ≤ R := by
  intro m S0 R Cstar
  have hm_pos : 0 < m := by
    have : 0 < I_sel.card := Finset.card_pos.mpr hI
    change (0 : ℝ) < (I_sel.card : ℝ)
    exact_mod_cast this
  have hS0_nonneg : 0 ≤ S0 := Finset.sum_nonneg hδ
  have hc1_pos : 0 < highC1 q eps := highC1_pos hq heps_le
  have hc0_pos : 0 < highC0 q := highC0_pos hq
  have hCstar_pos : 0 < Cstar := by
    have : 0 ≤ highC0 q * (S0 / m) := mul_nonneg (le_of_lt hc0_pos) (div_nonneg hS0_nonneg (le_of_lt hm_pos))
    linarith
  have hsum : ∑ i ∈ I_sel, (highC1 q eps + highC0 q * δ i) ≤ ∑ i ∈ I_sel, (H i - 1) :=
    Finset.sum_le_sum hH
  have hlhs : ∑ i ∈ I_sel, (highC1 q eps + highC0 q * δ i) = m * Cstar := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    change m * highC1 q eps + highC0 q * S0 = m * (highC1 q eps + highC0 q * (S0 / m))
    field_simp [ne_of_gt hm_pos]
  have hrhs : ∑ i ∈ I_sel, (H i - 1) = m * R := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    change (∑ i ∈ I_sel, H i) - m * 1 = m * ((∑ i ∈ I_sel, H i) / m - 1)
    field_simp [ne_of_gt hm_pos]
  rw [hlhs, hrhs] at hsum
  exact ⟨hCstar_pos, le_of_mul_le_mul_left hsum hm_pos⟩

/-- Section 7.2 weight balance identity: `∑_L w(L) ≤ B_* = t + 1 + e - ε - m + S_0`. -/
theorem high_sum_wL_le_Bstar {ι κ : Type*} {q r e t : ℕ} {lam eps : ℝ}
    {I_sel : Finset ι} {I_add : Finset κ} {wJ δ : ι → ℝ} {wL : κ → ℝ}
    (htre : t + r + e = q) (heps : eps = (q : ℝ) + 1 - lam)
    (hδ : ∀ i ∈ I_sel, δ i = 1 - wJ i)
    (hbal : (1 + (r : ℝ) - lam) + (∑ i ∈ I_sel, wJ i) + (∑ L ∈ I_add, wL L) ≤ 1) :
    ∑ L ∈ I_add, wL L ≤
      (t : ℝ) + 1 + (e : ℝ) - eps - (I_sel.card : ℝ) + (∑ i ∈ I_sel, δ i) := by
  have hsumJ : ∑ i ∈ I_sel, wJ i = (I_sel.card : ℝ) - ∑ i ∈ I_sel, δ i := by
    have hpt : ∀ i ∈ I_sel, wJ i = 1 - δ i := fun i hi => by linarith [hδ i hi]
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hq_real : (t : ℝ) + (r : ℝ) + (e : ℝ) = (q : ℝ) := by exact_mod_cast htre
  linarith

/-- Section 7.2 summed comparison `ℓ * C_* ≤ B_* * R` (holds also when `ℓ = 0`). -/
theorem high_ell_Cstar_le_Bstar_R {ι κ : Type*} {q : ℕ} {eps Bstar : ℝ}
    {I_sel : Finset ι} {I_add : Finset κ} {δ H : ι → ℝ} {wL : κ → ℝ}
    (hI : I_sel.Nonempty)
    (hR_nonneg : 0 ≤ (∑ i ∈ I_sel, H i) / (I_sel.card : ℝ) - 1)
    (hpair : ∀ i ∈ I_sel, ∀ L ∈ I_add, highC1 q eps + highC0 q * δ i ≤ wL L * (H i - 1))
    (hsumW : ∑ L ∈ I_add, wL L ≤ Bstar) :
    let m : ℝ := (I_sel.card : ℝ)
    let S0 : ℝ := ∑ i ∈ I_sel, δ i
    let R : ℝ := (∑ i ∈ I_sel, H i) / m - 1
    let Cstar : ℝ := highC1 q eps + highC0 q * (S0 / m)
    (I_add.card : ℝ) * Cstar ≤ Bstar * R := by
  intro m S0 R Cstar
  have hm_pos : 0 < m := by
    have : 0 < I_sel.card := Finset.card_pos.mpr hI
    change (0 : ℝ) < (I_sel.card : ℝ)
    exact_mod_cast this
  have hperL : ∀ L ∈ I_add, Cstar ≤ wL L * R := by
    intro L hL
    have hsum := Finset.sum_le_sum (fun i hi => hpair i hi L hL)
    have hlhs : ∑ i ∈ I_sel, (highC1 q eps + highC0 q * δ i) = m * Cstar := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      change m * highC1 q eps + highC0 q * S0 = m * (highC1 q eps + highC0 q * (S0 / m))
      field_simp [ne_of_gt hm_pos]
    have hrhs : ∑ i ∈ I_sel, wL L * (H i - 1) = m * (wL L * R) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      change wL L * ((∑ i ∈ I_sel, H i) - m * 1) = m * (wL L * ((∑ i ∈ I_sel, H i) / m - 1))
      field_simp [ne_of_gt hm_pos]
    rw [hlhs, hrhs] at hsum
    exact le_of_mul_le_mul_left hsum hm_pos
  have hsumL : ∑ _L ∈ I_add, Cstar ≤ ∑ L ∈ I_add, wL L * R :=
    Finset.sum_le_sum hperL
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul] at hsumL
  exact le_trans hsumL (mul_le_mul_of_nonneg_right hsumW hR_nonneg)

/-- Section 7.3 core linear inequality: `t C_* - γ B_* ≥ (q - 3 - ε) / (q - 1)`. -/
theorem high_t_Cstar_sub_gamma_Bstar {q m e t : ℕ} {eps S0 : ℝ}
    (hq : 4 ≤ q) (heps_le : eps ≤ 1) (hS0 : 0 ≤ S0)
    (he : e ≤ 1) (hme : 2 ≤ m + e) (hmt : m ≤ t) :
    let Cstar : ℝ := highC1 q eps + highC0 q * (S0 / (m : ℝ))
    let Bstar : ℝ := (t : ℝ) + 1 + (e : ℝ) - eps - (m : ℝ) + S0
    ((q : ℝ) - 3 - eps) / ((q : ℝ) - 1) ≤ (t : ℝ) * Cstar - gamma q * Bstar := by
  intro Cstar Bstar
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm_le_t : (m : ℝ) ≤ (t : ℝ) := by exact_mod_cast hmt
  have hq_real : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hden_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hS0_term : 0 ≤ ((t : ℝ) * highC0 q / (m : ℝ) - gamma q) * S0 := by
    have hc0_ge : gamma q ≤ highC0 q := highC0_ge_gamma hq
    have htm_ge : highC0 q ≤ (t : ℝ) * highC0 q / (m : ℝ) := by
      rw [le_div_iff₀ hm_pos]
      have hc0_pos : 0 ≤ highC0 q := le_of_lt (highC0_pos hq)
      nlinarith
    exact mul_nonneg (by linarith) hS0
  have hsplit :
      (t : ℝ) * Cstar - gamma q * Bstar =
        ((t : ℝ) * (1 - gamma q - 2 * gamma q * eps)
          - gamma q * (1 + (e : ℝ) - eps - (m : ℝ)))
        + ((t : ℝ) * highC0 q / (m : ℝ) - gamma q) * S0 := by
    change (t : ℝ) * (highC1 q eps + highC0 q * (S0 / (m : ℝ)))
        - gamma q * ((t : ℝ) + 1 + (e : ℝ) - eps - (m : ℝ) + S0) = _
    rw [highC1, highA_eq_two_gamma]
    ring
  rw [hsplit]
  have hcoeff_t : 0 ≤ 1 - gamma q - 2 * gamma q * eps := by
    unfold gamma
    have : 1 - 1 / ((q : ℝ) - 1) - 2 * (1 / ((q : ℝ) - 1)) * eps =
        ((q : ℝ) - 2 - 2 * eps) / ((q : ℝ) - 1) := by
      field_simp [ne_of_gt hden_pos]
      ring
    rw [this]
    exact div_nonneg (by linarith) (le_of_lt hden_pos)
  have hstep_t :
      (m : ℝ) * (1 - 2 * gamma q * eps) - gamma q * (1 + (e : ℝ) - eps) ≤
        (t : ℝ) * (1 - gamma q - 2 * gamma q * eps)
          - gamma q * (1 + (e : ℝ) - eps - (m : ℝ)) := by
    nlinarith
  have hcoeff_m : 0 ≤ 1 - 2 * gamma q * eps := by
    rw [← highA_eq_two_gamma]
    exact le_of_lt (highC1_pos hq heps_le)
  have hme_real : (2 : ℝ) - (e : ℝ) ≤ (m : ℝ) := by
    have : (2 : ℝ) ≤ (m : ℝ) + (e : ℝ) := by exact_mod_cast hme
    linarith
  have hstep_m :
      (2 - (e : ℝ)) * (1 - 2 * gamma q * eps) - gamma q * (1 + (e : ℝ) - eps) ≤
        (m : ℝ) * (1 - 2 * gamma q * eps) - gamma q * (1 + (e : ℝ) - eps) := by
    nlinarith
  have hcoeff_e : 0 ≤ 1 + gamma q - 2 * gamma q * eps := by
    unfold gamma
    have : 1 + 1 / ((q : ℝ) - 1) - 2 * (1 / ((q : ℝ) - 1)) * eps =
        ((q : ℝ) - 2 * eps) / ((q : ℝ) - 1) := by
      field_simp [ne_of_gt hden_pos]
      ring
    rw [this]
    exact div_nonneg (by linarith) (le_of_lt hden_pos)
  have he_real : (e : ℝ) ≤ 1 := by exact_mod_cast he
  have hstep_e :
      ((q : ℝ) - 3 - eps) / ((q : ℝ) - 1) ≤
        (2 - (e : ℝ)) * (1 - 2 * gamma q * eps) - gamma q * (1 + (e : ℝ) - eps) := by
    have hat1 :
        (2 - (1 : ℝ)) * (1 - 2 * gamma q * eps) - gamma q * (1 + 1 - eps) =
          ((q : ℝ) - 3 - eps) / ((q : ℝ) - 1) := by
      unfold gamma
      field_simp [ne_of_gt hden_pos]
      ring
    have hdiff :
        ((2 - (e : ℝ)) * (1 - 2 * gamma q * eps) - gamma q * (1 + (e : ℝ) - eps)) -
          ((2 - (1 : ℝ)) * (1 - 2 * gamma q * eps) - gamma q * (1 + 1 - eps))
        = (1 - (e : ℝ)) * (1 + gamma q - 2 * gamma q * eps) := by ring
    nlinarith
  linarith

/-- Section 7.3 upper bound `B_* ≤ q + 1` (in fact `B_* ≤ q`). -/
theorem high_Bstar_le {q r m e t : ℕ} {eps S0 : ℝ}
    (hr : 1 ≤ r) (htre : t + r + e = q) (heps : 0 ≤ eps) (hS0_le : S0 ≤ (m : ℝ)) :
    (t : ℝ) + 1 + (e : ℝ) - eps - (m : ℝ) + S0 ≤ (q : ℝ) + 1 := by
  have hte : (t : ℝ) + (e : ℝ) ≤ (q : ℝ) - 1 := by
    have : t + e + 1 ≤ q := by omega
    have hcast : (t : ℝ) + (e : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast this
    linarith
  linarith

/-- Section 7.3 comparison `t C_* ≥ α B_*` for `q ≥ 4`, `(q, ε) ≠ (4, 1)`. -/
theorem high_t_Cstar_ge_alpha_Bstar {q r m e t : ℕ} {eps S0 : ℝ}
    (hq : 4 ≤ q) (heps_nonneg : 0 ≤ eps) (heps_le : eps ≤ 1)
    (hne : ¬(q = 4 ∧ eps = 1))
    (hr : 1 ≤ r) (htre : t + r + e = q)
    (he : e ≤ 1) (hme : 2 ≤ m + e) (hmt : m ≤ t)
    (hS0 : 0 ≤ S0) (hS0_le : S0 ≤ (m : ℝ)) :
    let Cstar : ℝ := highC1 q eps + highC0 q * (S0 / (m : ℝ))
    let Bstar : ℝ := (t : ℝ) + 1 + (e : ℝ) - eps - (m : ℝ) + S0
    alpha q eps * Bstar ≤ (t : ℝ) * Cstar := by
  intro Cstar Bstar
  have hbase := high_t_Cstar_sub_gamma_Bstar hq heps_le hS0 he hme hmt
  have hB_le : Bstar ≤ (q : ℝ) + 1 := high_Bstar_le hr htre heps_nonneg hS0_le
  have hxi_eq : xi q eps = ((q : ℝ) - 3 - eps) / (2 * ((q : ℝ) - 1) * ((q : ℝ) + 1)) := by
    unfold xi
    have hnot : ¬(q = 3 ∨ (q = 4 ∧ eps = 1)) := by
      rintro (h3 | h41)
      · omega
      · exact hne h41
    simp [hnot]
  have hxi_pos : 0 < xi q eps := xi_pos (by omega) heps_le
  have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hqsub_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hxiB : xi q eps * Bstar ≤ ((q : ℝ) - 3 - eps) / ((q : ℝ) - 1) := by
    have h1 : xi q eps * Bstar ≤ xi q eps * ((q : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hB_le (le_of_lt hxi_pos)
    have h2 : xi q eps * ((q : ℝ) + 1) = ((q : ℝ) - 3 - eps) / (2 * ((q : ℝ) - 1)) := by
      rw [hxi_eq]
      field_simp [ne_of_gt hq1_pos, ne_of_gt hqsub_pos]
    have hnum_nonneg : 0 ≤ (q : ℝ) - 3 - eps := by
      have : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith
    have h3 : ((q : ℝ) - 3 - eps) / (2 * ((q : ℝ) - 1)) ≤ ((q : ℝ) - 3 - eps) / ((q : ℝ) - 1) := by
      rw [div_le_div_iff₀ (by positivity) hqsub_pos]
      nlinarith
    linarith
  unfold alpha
  linarith

/-- Section 7.3 deduction `α ℓ ≤ t R` from `ℓ C_* ≤ B_* R` and `α B_* ≤ t C_*`. -/
theorem high_alpha_ell_le_t_R {q t ell : ℕ} {eps Cstar Bstar R : ℝ}
    (hq : 3 ≤ q) (heps_le : eps ≤ 1)
    (hCstar : 0 < Cstar) (hR : 0 ≤ R)
    (hell : (ell : ℝ) * Cstar ≤ Bstar * R)
    (htC : alpha q eps * Bstar ≤ (t : ℝ) * Cstar) :
    alpha q eps * (ell : ℝ) ≤ (t : ℝ) * R := by
  have hα_pos : 0 < alpha q eps := alpha_pos hq heps_le
  have h1 : (alpha q eps * (ell : ℝ)) * Cstar ≤ (alpha q eps * Bstar) * R := by
    have := mul_le_mul_of_nonneg_left hell (le_of_lt hα_pos)
    linarith
  have h2 : (alpha q eps * Bstar) * R ≤ ((t : ℝ) * Cstar) * R :=
    mul_le_mul_of_nonneg_right htC hR
  have h3 : (alpha q eps * (ell : ℝ)) * Cstar ≤ ((t : ℝ) * R) * Cstar := by linarith
  exact le_of_mul_le_mul_right h3 hCstar

/-- Section 7.3 main conclusion `P_* ≤ ∑ H_i` (i.e. `R_* ≤ 0`) for `q ≥ 4`, `(q, ε) ≠ (4, 1)`. -/
theorem high_density_Rstar_le_zero {ι : Type*} {q r e t k_u ell : ℕ} {eps Bstar : ℝ}
    {I_sel : Finset ι} {δ H : ι → ℝ}
    (hq : 4 ≤ q) (heps_nonneg : 0 ≤ eps) (heps_le : eps ≤ 1)
    (hne : ¬(q = 4 ∧ eps = 1))
    (hr : 1 ≤ r) (htre : t + r + e = q)
    (he : e ≤ 1) (hme : 2 ≤ I_sel.card + e) (hmt : I_sel.card ≤ t) (hku : k_u + e ≤ 1)
    (hδ_nonneg : ∀ i ∈ I_sel, 0 ≤ δ i)
    (hδ_le_one : ∀ i ∈ I_sel, δ i ≤ 1)
    (hH_ge : ∀ i ∈ I_sel, highC1 q eps + highC0 q * δ i ≤ H i - 1)
    (hBstar_def : Bstar = (t : ℝ) + 1 + (e : ℝ) - eps - (I_sel.card : ℝ) + (∑ i ∈ I_sel, δ i))
    (hell_bound :
      (ell : ℝ) * (highC1 q eps + highC0 q * ((∑ i ∈ I_sel, δ i) / (I_sel.card : ℝ)))
        ≤ Bstar * ((∑ i ∈ I_sel, H i) / (I_sel.card : ℝ) - 1)) :
    ((I_sel.card : ℝ) / (t : ℝ)) *
        (1 + alpha q eps * (ell : ℝ) + 2 * gamma q * (k_u : ℝ))
      - ∑ i ∈ I_sel, H i ≤ 0 := by
  have hm_pos_nat : 0 < I_sel.card := by omega
  have hI : I_sel.Nonempty := Finset.card_pos.mp hm_pos_nat
  have hm_pos : (0 : ℝ) < (I_sel.card : ℝ) := by exact_mod_cast hm_pos_nat
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hRC := high_R_ge_Cstar_pos hq heps_le hI hδ_nonneg hH_ge
  rcases hRC with ⟨hC_pos, hC_le_R⟩
  have hS0_nonneg : 0 ≤ ∑ i ∈ I_sel, δ i := Finset.sum_nonneg hδ_nonneg
  have hS0_le : ∑ i ∈ I_sel, δ i ≤ (I_sel.card : ℝ) := by
    have := Finset.sum_le_sum hδ_le_one
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at this
    exact this
  have htC := high_t_Cstar_ge_alpha_Bstar hq heps_nonneg heps_le hne hr htre he hme hmt
    hS0_nonneg hS0_le
  rw [← hBstar_def] at htC
  have hαell := high_alpha_ell_le_t_R (by omega) heps_le hC_pos (le_trans (le_of_lt hC_pos) hC_le_R)
    hell_bound htC
  have hup := upward_branch_bound_le_t (q := q) (by omega) he hme hmt hku
  set R : ℝ := (∑ i ∈ I_sel, H i) / (I_sel.card : ℝ) - 1
  have hinner :
      1 + alpha q eps * (ell : ℝ) + 2 * gamma q * (k_u : ℝ) ≤ (t : ℝ) * (1 + R) := by
    linarith
  have hP :
      ((I_sel.card : ℝ) / (t : ℝ)) *
          (1 + alpha q eps * (ell : ℝ) + 2 * gamma q * (k_u : ℝ))
        ≤ (I_sel.card : ℝ) * (1 + R) := by
    have hmul := mul_le_mul_of_nonneg_left hinner (div_nonneg (le_of_lt hm_pos) (le_of_lt ht_pos))
    have hsimp : ((I_sel.card : ℝ) / (t : ℝ)) * ((t : ℝ) * (1 + R)) = (I_sel.card : ℝ) * (1 + R) := by
      field_simp [ne_of_gt ht_pos]
    linarith
  have hmR : (I_sel.card : ℝ) * (1 + R) = ∑ i ∈ I_sel, H i := by
    dsimp only [R]
    field_simp [ne_of_gt hm_pos]
    ring
  linarith

/-! ### Section 7.3 Integer endpoint `q = 4, ε = 1` (`λ = 4`, `ξ = 1/10`) -/

/-- At `λ = 4`, every subtree weight `w(U) ∈ (0, 1]` equals `1`. -/
theorem endpoint_q4_weight_eq_one {α : Type*} {r : α → ℕ} {U : Finset α}
    (hw_pos : 0 < treeWeight 4 r U) (hw_le : treeWeight 4 r U ≤ 1) :
    treeWeight 4 r U = 1 := by
  let n : ℤ := ∑ z ∈ U, ((r z : ℤ) - 3)
  have hcast : treeWeight 4 r U = (n : ℝ) := by
    unfold treeWeight
    dsimp only [n]
    push_cast
    apply Finset.sum_congr rfl
    intro z _
    ring
  rw [hcast] at hw_pos hw_le ⊢
  have hn_pos : (0 : ℤ) < n := Int.cast_pos.mp hw_pos
  have hn_le : n ≤ (1 : ℤ) := Int.cast_le.mp (by simpa using hw_le)
  have hn_eq : n = 1 := by omega
  rw [hn_eq]
  norm_num

/-- At `q = 4, λ = 4`, a branch `J` starting at `y` with `r_y ≤ 2`, `r_z ≤ 4`, and `w(J) > 0`
has `b(J) ≥ 2`. -/
theorem endpoint_q4_b_ge_two {α : Type*} [DecidableEq α] {isA : α → Bool} {r : α → ℕ}
    {J : Finset α} {y : α}
    (hy : y ∈ J) (hry : r y ≤ 2) (hr : ∀ z ∈ J, r z ≤ 4)
    (hw_pos : 0 < treeWeight 4 r J) :
    2 ≤ bCount 4 isA r J := by
  have hw_ge_one : (1 : ℝ) ≤ treeWeight 4 r J := by
    let n : ℤ := ∑ z ∈ J, ((r z : ℤ) - 3)
    have hcast : treeWeight 4 r J = (n : ℝ) := by
      unfold treeWeight
      dsimp only [n]
      push_cast
      apply Finset.sum_congr rfl
      intro z _
      ring
    rw [hcast] at hw_pos ⊢
    have hn_pos : (0 : ℤ) < n := Int.cast_pos.mp hw_pos
    have hn_ge : (1 : ℤ) ≤ n := by omega
    exact_mod_cast hn_ge
  have hpt : ∀ z ∈ J.erase y, (1 + (r z : ℝ) - 4) ≤ (bVertex 4 (isA z) (r z) : ℝ) := by
    intro z hz
    have hrz : r z ≤ 4 := hr z (Finset.mem_of_mem_erase hz)
    cases hA : isA z <;> unfold bVertex <;> simp only [↓reduceIte, Bool.false_eq_true]
    · have : ((r z : ℤ) - 3) ≤ ((r z - 2 : ℕ) : ℤ) := by omega
      have hreal : ((r z : ℝ) - 3) ≤ ((r z - 2 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    · by_cases h4 : r z = 4
      · rw [h4]
        norm_num
      · simp only [h4, ↓reduceIte, Nat.cast_zero]
        have : (r z : ℝ) ≤ 3 := by exact_mod_cast (show r z ≤ 3 by omega)
        linarith
  have hsum_erase :
      ∑ z ∈ J.erase y, (1 + (r z : ℝ) - 4) ≤ ∑ z ∈ J.erase y, (bVertex 4 (isA z) (r z) : ℝ) :=
    Finset.sum_le_sum hpt
  have hsplit_w : treeWeight 4 r J = (1 + (r y : ℝ) - 4) + ∑ z ∈ J.erase y, (1 + (r z : ℝ) - 4) := by
    unfold treeWeight
    rw [← Finset.add_sum_erase _ _ hy]
  have hsplit_b : (bCount 4 isA r J : ℝ) =
      (bVertex 4 (isA y) (r y) : ℝ) + ∑ z ∈ J.erase y, (bVertex 4 (isA z) (r z) : ℝ) := by
    unfold bCount
    rw [← Finset.add_sum_erase _ _ hy, Nat.cast_add, Nat.cast_sum]
  have hry_real : (r y : ℝ) ≤ 2 := by exact_mod_cast hry
  have hby_nonneg : (0 : ℝ) ≤ (bVertex 4 (isA y) (r y) : ℝ) := Nat.cast_nonneg _
  have hb_real : (2 : ℝ) ≤ (bCount 4 isA r J : ℝ) := by linarith
  exact_mod_cast hb_real

/-- Section 7.3 endpoint `q = 4, ε = 1`: `ℓ ≤ t + e - m ≤ t`. -/
theorem endpoint_q4_ell_le_t {κ : Type*} {m e t : ℕ} {I_add : Finset κ} {wL : κ → ℝ}
    (he : e ≤ 1) (hme : 2 ≤ m + e)
    (hwL : ∀ L ∈ I_add, wL L = 1)
    (hsumW : ∑ L ∈ I_add, wL L ≤ (t : ℝ) + (e : ℝ) - (m : ℝ)) :
    I_add.card ≤ t := by
  have hsum_eq : ∑ L ∈ I_add, wL L = (I_add.card : ℝ) := by
    rw [Finset.sum_congr rfl hwL, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum_eq] at hsumW
  have hem : (e : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show e ≤ m by omega)
  have hreal : (I_add.card : ℝ) ≤ (t : ℝ) := by linarith
  exact_mod_cast hreal

/-- Section 7.3 endpoint `q = 4, ε = 1` (`λ = 4`, `ξ = 1/10`): `P_* ≤ 2 m ≤ ∑ H_i`, so `R_* ≤ 0`. -/
theorem high_density_endpoint_q4_Rstar_le_zero {ι : Type*} {e t k_u ell : ℕ}
    {I_sel : Finset ι} {H : ι → ℝ}
    (he : e ≤ 1) (hme : 2 ≤ I_sel.card + e) (hmt : I_sel.card ≤ t) (hku : k_u + e ≤ 1)
    (hell : ell ≤ t)
    (hH : ∀ i ∈ I_sel, (2 : ℝ) ≤ H i) :
    ((I_sel.card : ℝ) / (t : ℝ)) *
        (1 + alpha 4 1 * (ell : ℝ) + 2 * gamma 4 * (k_u : ℝ))
      - ∑ i ∈ I_sel, H i ≤ 0 := by
  have hm_pos : (0 : ℝ) < (I_sel.card : ℝ) := by exact_mod_cast (show 0 < I_sel.card by omega)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hup := upward_branch_bound_le_t (q := 4) (by omega) he hme hmt hku
  have hell_real : (ell : ℝ) ≤ (t : ℝ) := by exact_mod_cast hell
  have hα : alpha 4 1 = 13 / 30 := alpha_four_one
  have hinner : 1 + alpha 4 1 * (ell : ℝ) + 2 * gamma 4 * (k_u : ℝ) ≤ 2 * (t : ℝ) := by
    rw [hα]
    nlinarith
  have hP :
      ((I_sel.card : ℝ) / (t : ℝ)) *
          (1 + alpha 4 1 * (ell : ℝ) + 2 * gamma 4 * (k_u : ℝ))
        ≤ 2 * (I_sel.card : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hinner (div_nonneg (le_of_lt hm_pos) (le_of_lt ht_pos))
    have hsimp : ((I_sel.card : ℝ) / (t : ℝ)) * (2 * (t : ℝ)) = 2 * (I_sel.card : ℝ) := by
      field_simp [ne_of_gt ht_pos]
    linarith
  have hsumH : 2 * (I_sel.card : ℝ) ≤ ∑ i ∈ I_sel, H i := by
    have := Finset.sum_le_sum hH
    rw [Finset.sum_const, nsmul_eq_mul] at this
    linarith
  linarith

/-! ## 3. Density three up to four inequalities (Section 8, `q = 3, α = 3/5`) -/

/-- For `q = 3` and `r_v ∈ {1, 2, 3}`, `b_v = 1_{r_v = 3}` independent of class `A/B`. -/
lemma bVertex_three_eq {r : ℕ} (isA : Bool) (hr : r ≤ 3) :
    bVertex 3 isA r = if r = 3 then 1 else 0 := by
  cases isA <;> unfold bVertex <;> simp only [↓reduceIte, Bool.false_eq_true]
  by_cases h3 : r = 3
  · subst h3; simp
  · simp [h3]; omega

lemma bCount_three_le_card {α : Type*} {isA : α → Bool} {r : α → ℕ} {U : Finset α}
    (hr : ∀ v ∈ U, r v ≤ 3) :
    bCount 3 isA r U ≤ U.card := by
  unfold bCount
  have hle : ∑ z ∈ U, bVertex 3 (isA z) (r z) ≤ ∑ _z ∈ U, 1 := by
    apply Finset.sum_le_sum
    intro z hz
    rw [bVertex_three_eq (isA z) (hr z hz)]
    split_ifs <;> omega
  simpa using hle

/-- If `y ∈ J` has `r_y ≤ 2` and `b(J) ≥ 1` (with `r_v ≤ 3`), then `|J| ≥ 2`. -/
lemma card_ge_two_of_root_lt_three_and_b_pos {α : Type*} {isA : α → Bool} {r : α → ℕ}
    {J : Finset α} {y : α} (hy : y ∈ J) (hry : r y ≤ 2) (hr : ∀ v ∈ J, r v ≤ 3)
    (hb : 1 ≤ bCount 3 isA r J) :
    2 ≤ J.card := by
  by_contra hlt
  have hcard1 : J.card = 1 := by
    have := Finset.card_pos.mpr ⟨y, hy⟩
    omega
  rcases Finset.card_eq_one.mp hcard1 with ⟨a, rfl⟩
  have hya : y = a := Finset.mem_singleton.mp hy
  subst hya
  unfold bCount at hb
  rw [Finset.sum_singleton, bVertex_three_eq (isA y) (hr y (Finset.mem_singleton_self y))] at hb
  have hne : r y ≠ 3 := by omega
  simp [hne] at hb

/-- Section 8 identity `d_U = s |U| + w(U) = b(U) - N_1(U)` for `q = 3, λ = 3 + s`. -/
theorem three_dU_eq {α : Type*} {s lam : ℝ} {isA : α → Bool} {r : α → ℕ} {U : Finset α}
    (hlam : lam = 3 + s) (hr1 : ∀ v ∈ U, 1 ≤ r v) (hr3 : ∀ v ∈ U, r v ≤ 3) :
    s * (U.card : ℝ) + treeWeight lam r U = (bCount 3 isA r U : ℝ) - (n1Count r U : ℝ) := by
  unfold treeWeight bCount n1Count
  have hpt : ∀ v ∈ U, s + (1 + (r v : ℝ) - lam) =
      (bVertex 3 (isA v) (r v) : ℝ) - (if r v = 1 then (1 : ℝ) else 0) := by
    intro v hv
    rw [hlam, bVertex_three_eq (isA v) (hr3 v hv)]
    have h1 := hr1 v hv
    have h3 := hr3 v hv
    rcases (show r v = 1 ∨ r v = 2 ∨ r v = 3 by omega) with h | h | h <;> rw [h] <;> norm_num <;> ring
  have hlhs : s * (U.card : ℝ) + ∑ v ∈ U, (1 + (r v : ℝ) - lam) =
      ∑ v ∈ U, (s + (1 + (r v : ℝ) - lam)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hlhs, Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Nat.cast_sum,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Section 8 integrality: for `s ≥ 0` and `w(U) > 0`, `d_U = b(U) - N_1(U) ≥ 1`. -/
theorem three_dU_ge_one {s wU : ℝ} {cardU bU n1U : ℕ}
    (hs : 0 ≤ s) (hwU : 0 < wU)
    (hd : s * (cardU : ℝ) + wU = (bU : ℝ) - (n1U : ℝ)) :
    n1U + 1 ≤ bU := by
  let d : ℤ := (bU : ℤ) - (n1U : ℤ)
  have hpos : (0 : ℝ) < (d : ℝ) := by
    have : (d : ℝ) = (bU : ℝ) - (n1U : ℝ) := by push_cast [d]; ring
    rw [this, ← hd]
    have : 0 ≤ s * (cardU : ℝ) := mul_nonneg hs (Nat.cast_nonneg cardU)
    linarith
  have hd_pos : (0 : ℤ) < d := Int.cast_pos.mp hpos
  omega

/-- Section 8.1 scaled determinant inequality: `W_L^* (d_{J_i} - 1) + D_i d_L ≥ z`. -/
theorem three_det_scaled {s h wJ wL δ dJ dL W_L D : ℝ} {cardJ cardL : ℕ}
    (hh : 0 < h) (hs : 0 ≤ s)
    (hδ : δ = 1 - wJ) (hW : W_L = wL / h) (hD : D = δ / h)
    (hdJ : dJ = s * (cardJ : ℝ) + wJ) (hdL : dL = s * (cardL : ℝ) + wL)
    (hdet : 1 ≤ δ * (cardL : ℝ) + wL * (cardJ : ℝ)) :
    s / h ≤ W_L * (dJ - 1) + D * dL := by
  have hz_nonneg : 0 ≤ s / h := div_nonneg hs (le_of_lt hh)
  have hmul : s / h ≤ (s / h) * (δ * (cardL : ℝ) + wL * (cardJ : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hdet hz_nonneg
    linarith
  have hident :
      (s / h) * (δ * (cardL : ℝ) + wL * (cardJ : ℝ)) = W_L * (dJ - 1) + D * dL := by
    rw [hW, hD, hdJ, hdL, hδ]
    field_simp [ne_of_gt hh]
    ring
  linarith

/-- Section 8.1 `eq:strong`: for uncapped `J_i, L`,
`W_L^* u_i ≥ z + a_L D_i + W_L^* N_1(J_i)`. -/
theorem three_strong_ineq {z D W_L aL u dJ dL : ℝ} {bJ bL n1J n1L : ℕ}
    (hD : 0 ≤ D)
    (hdJ : dJ = (bJ : ℝ) - (n1J : ℝ))
    (hdL : dL = (bL : ℝ) - (n1L : ℝ))
    (hu : u = (bJ : ℝ) - 1 + D)
    (haL : aL ≤ W_L - (bL : ℝ))
    (hscaled : z ≤ W_L * (dJ - 1) + D * dL) :
    z + aL * D + W_L * (n1J : ℝ) ≤ W_L * u := by
  have hWL_sub_dL : aL ≤ W_L - dL := by
    have hn1L : (0 : ℝ) ≤ (n1L : ℝ) := Nat.cast_nonneg n1L
    linarith
  have hident :
      W_L * u = (W_L * (dJ - 1) + D * dL) + (W_L - dL) * D + W_L * (n1J : ℝ) := by
    rw [hu, hdJ]
    ring
  rw [hident]
  have hmul : aL * D ≤ (W_L - dL) * D := mul_le_mul_of_nonneg_right hWL_sub_dL hD
  linarith

/-- Section 8.1 `eq:weak`: for ALL branches `J_i, L` (capped or uncapped),
`W_L^* u_i ≥ a_L (z + D_i)`. -/
theorem three_weak_ineq {s h wJ wL δ W_L D aL rstar u : ℝ}
    {bJ bL n1J n1L cardJ cardL : ℕ}
    (hs : 0 ≤ s) (hh : 0 < h)
    (hwJ : 0 < wJ) (hwL : 0 < wL)
    (hδ_def : δ = 1 - wJ) (hδ : 0 ≤ δ)
    (hW : W_L = wL / h) (hD : D = δ / h)
    (hdJ : s * (cardJ : ℝ) + wJ = (bJ : ℝ) - (n1J : ℝ))
    (hdL : s * (cardL : ℝ) + wL = (bL : ℝ) - (n1L : ℝ))
    (hcardJ : bJ = 1 → 2 ≤ cardJ)
    (hdet : 1 ≤ δ * (cardL : ℝ) + wL * (cardJ : ℝ))
    (haL_nonneg : 0 ≤ aL) (haL_le : aL ≤ 3 / 5)
    (hWL_ge : betaThree (s / h) bL + aL ≤ W_L)
    (hrstar : rstar = betaThree (s / h) bJ - 1)
    (hu : u = rstar + D) :
    aL * (s / h + D) ≤ W_L * u := by
  set z : ℝ := s / h
  have hz : 0 ≤ z := div_nonneg hs (le_of_lt hh)
  have hD_nonneg : 0 ≤ D := by rw [hD]; exact div_nonneg hδ (le_of_lt hh)
  have hbJ_pos : n1J + 1 ≤ bJ := three_dU_ge_one hs hwJ hdJ
  have hbL_pos : n1L + 1 ≤ bL := three_dU_ge_one hs hwL hdL
  have hK_ge1 : (1 : ℝ) ≤ threeK z := threeK_ge_one hz
  have hbetaL_ge1 : (1 : ℝ) ≤ betaThree z bL := by
    unfold betaThree
    have hbL1 : (1 : ℝ) ≤ (bL : ℝ) := by exact_mod_cast (show 1 ≤ bL by omega)
    exact le_min hbL1 hK_ge1
  have hWL_ge1a : 1 + aL ≤ W_L := by linarith
  have hWL_nonneg : 0 ≤ W_L := by linarith
  by_cases hJcap : threeK z ≤ (bJ : ℝ)
  · -- Case 1: J_i is capped
    have hrstar_eq : rstar = (3 / 5 : ℝ) * (1 + z) := by
      rw [hrstar]
      unfold betaThree
      rw [min_eq_right hJcap]
      unfold threeK
      ring
    have hu_nonneg : 0 ≤ u := by rw [hu, hrstar_eq]; nlinarith
    have h1 : 1 * u ≤ W_L * u := mul_le_mul_of_nonneg_right (by linarith) hu_nonneg
    rw [hu, hrstar_eq] at h1
    nlinarith
  · -- J_i is uncapped
    have hJlt : (bJ : ℝ) < threeK z := lt_of_not_ge hJcap
    have hbetaJ_eq : betaThree z bJ = (bJ : ℝ) := min_eq_left (le_of_lt hJlt)
    have hrstar_eq : rstar = (bJ : ℝ) - 1 := by rw [hrstar, hbetaJ_eq]
    by_cases hbJ1 : bJ = 1
    · -- Case 2: J_i uncapped with b(J_i) = 1
      have hn1J0 : n1J = 0 := by omega
      have hcard2 : (2 : ℝ) ≤ (cardJ : ℝ) := by exact_mod_cast hcardJ hbJ1
      have hδ_eq : δ = s * (cardJ : ℝ) := by
        rw [hbJ1, hn1J0] at hdJ
        push_cast at hdJ
        linarith
      have hD_ge : 2 * z ≤ D := by
        rw [hD, hδ_eq]
        have hrew : s * (cardJ : ℝ) / h = z * (cardJ : ℝ) := by dsimp only [z]; ring
        rw [hrew]
        nlinarith
      have hu_eq : u = D := by rw [hu, hrstar_eq, hbJ1]; norm_num
      rw [hu_eq]
      have h1 : (1 + aL) * D ≤ W_L * D := mul_le_mul_of_nonneg_right hWL_ge1a hD_nonneg
      nlinarith
    · -- b(J_i) ≥ 2, so r_i^* ≥ 1
      have hrstar_ge1 : (1 : ℝ) ≤ rstar := by
        rw [hrstar_eq]
        have : (2 : ℝ) ≤ (bJ : ℝ) := by exact_mod_cast (show 2 ≤ bJ by omega)
        linarith
      by_cases hLcap : threeK z ≤ (bL : ℝ)
      · -- Case 3: L is capped
        have hbetaL_eq : betaThree z bL = threeK z := min_eq_right hLcap
        have hWL_cap : 1 + (3 / 5 : ℝ) * (1 + z) + aL ≤ W_L := by
          rw [hbetaL_eq] at hWL_ge
          unfold threeK at hWL_ge
          exact hWL_ge
        have h1 : W_L * 1 + aL * D ≤ W_L * (rstar + D) := by
          have ha1 : W_L * 1 ≤ W_L * rstar := mul_le_mul_of_nonneg_left hrstar_ge1 hWL_nonneg
          have ha2 : aL * D ≤ W_L * D := mul_le_mul_of_nonneg_right (by linarith) hD_nonneg
          linarith
        rw [hu]
        nlinarith
      · -- Case 4: neither J_i nor L is capped -> use eq:strong
        have hLlt : (bL : ℝ) < threeK z := lt_of_not_ge hLcap
        have hbetaL_eq : betaThree z bL = (bL : ℝ) := min_eq_left (le_of_lt hLlt)
        have haL_sub : aL ≤ W_L - (bL : ℝ) := by
          rw [hbetaL_eq] at hWL_ge
          linarith
        have hscaled : z ≤ W_L * (((bJ : ℝ) - (n1J : ℝ)) - 1) + D * ((bL : ℝ) - (n1L : ℝ)) :=
          three_det_scaled hh hs hδ_def hW hD hdJ.symm hdL.symm hdet
        have hstrong : z + aL * D + W_L * (n1J : ℝ) ≤ W_L * u :=
          three_strong_ineq hD_nonneg rfl rfl (by rw [hu, hrstar_eq]) haL_sub hscaled
        have hn1J_term : 0 ≤ W_L * (n1J : ℝ) := mul_nonneg hWL_nonneg (Nat.cast_nonneg n1J)
        nlinarith

/-- Section 8.2 sum bound for two selected children: `∑_L W_L^* ≤ z + D_1 + D_2`. -/
theorem three_two_children_sum_W {κ : Type*} {s h δ1 δ2 : ℝ} {I_add : Finset κ} {wL : κ → ℝ}
    (hh : 0 < h)
    (hbal : (-1 - s) + (1 - δ1) + (1 - δ2) + ∑ L ∈ I_add, wL L ≤ 1) :
    ∑ L ∈ I_add, (wL L / h) ≤ s / h + δ1 / h + δ2 / h := by
  have hsum : ∑ L ∈ I_add, wL L ≤ s + δ1 + δ2 := by linarith
  rw [← Finset.sum_div]
  have hrew : s / h + δ1 / h + δ2 / h = (s + δ1 + δ2) / h := by ring
  rw [hrew]
  exact div_le_div_of_nonneg_right hsum (le_of_lt hh)

/-- Section 8.2 two selected children (`m = 2`): proves `A_* ≤ u_1 + u_2`,
including the boundary case `z + D_1 + D_2 = 0`. -/
theorem three_two_children_ineq {κ : Type*} {z D1 D2 u1 u2 : ℝ}
    {I_add : Finset κ} {W a : κ → ℝ}
    (hz : 0 ≤ z) (hD1 : 0 ≤ D1) (hD2 : 0 ≤ D2)
    (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2)
    (hW_pos : ∀ L ∈ I_add, 0 < W L)
    (ha_nonneg : ∀ L ∈ I_add, 0 ≤ a L)
    (hsumW : ∑ L ∈ I_add, W L ≤ z + D1 + D2)
    (hweak1 : ∀ L ∈ I_add, a L * (z + D1) ≤ W L * u1)
    (hweak2 : ∀ L ∈ I_add, a L * (z + D2) ≤ W L * u2) :
    ∑ L ∈ I_add, a L ≤ u1 + u2 := by
  set Astar : ℝ := ∑ L ∈ I_add, a L
  have hA_nonneg : 0 ≤ Astar := Finset.sum_nonneg ha_nonneg
  by_cases hzero : z + D1 + D2 = 0
  · have hI_empty : I_add = ∅ := by
      by_contra hne
      rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨L0, hL0⟩
      have hpos : 0 < ∑ L ∈ I_add, W L :=
        Finset.sum_pos hW_pos ⟨L0, hL0⟩
      linarith
    subst hI_empty
    change ∑ L ∈ ∅, a L ≤ u1 + u2
    simp only [Finset.sum_empty]
    linarith
  · have hden_pos : 0 < z + D1 + D2 := lt_of_le_of_ne (by linarith) (Ne.symm hzero)
    have hsum :
        ∑ L ∈ I_add, a L * (2 * z + D1 + D2) ≤ ∑ L ∈ I_add, W L * (u1 + u2) := by
      apply Finset.sum_le_sum
      intro L hL
      linarith [hweak1 L hL, hweak2 L hL]
    rw [← Finset.sum_mul, ← Finset.sum_mul] at hsum
    have h1 : Astar * (z + D1 + D2) ≤ Astar * (2 * z + D1 + D2) := by nlinarith
    have h2 : (∑ L ∈ I_add, W L) * (u1 + u2) ≤ (z + D1 + D2) * (u1 + u2) := by
      have : 0 ≤ u1 + u2 := by linarith
      nlinarith
    have h3 : Astar * (z + D1 + D2) ≤ (u1 + u2) * (z + D1 + D2) := by linarith
    exact le_of_mul_le_mul_right h3 hden_pos

/-- Corollary of `three_two_children_ineq`: `R_* = (2 + A_*) - (H_1 + H_2) ≤ 0`. -/
theorem three_two_children_Rstar_le_zero {κ : Type*} {z D1 D2 u1 u2 : ℝ}
    {I_add : Finset κ} {W a : κ → ℝ}
    (hz : 0 ≤ z) (hD1 : 0 ≤ D1) (hD2 : 0 ≤ D2)
    (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2)
    (hW_pos : ∀ L ∈ I_add, 0 < W L)
    (ha_nonneg : ∀ L ∈ I_add, 0 ≤ a L)
    (hsumW : ∑ L ∈ I_add, W L ≤ z + D1 + D2)
    (hweak1 : ∀ L ∈ I_add, a L * (z + D1) ≤ W L * u1)
    (hweak2 : ∀ L ∈ I_add, a L * (z + D2) ≤ W L * u2) :
    (2 + ∑ L ∈ I_add, a L) - ((u1 + 1) + (u2 + 1)) ≤ 0 := by
  linarith [three_two_children_ineq hz hD1 hD2 hu1 hu2 hW_pos ha_nonneg hsumW hweak1 hweak2]

/-! ### Section 8.4 Remaining one-child case (`m = 1, N_1(J) ≥ 1, R_* > 0`) -/

/-- Section 8.4: when `J` is uncapped with `N_1(J) ≥ 1` and `ℓ > u / (3/5)`, we have `ℓ ≥ 4`. -/
theorem three_one_child_ell_ge_four {s h wJ δ D rstar u : ℝ} {bJ n1J cardJ ell : ℕ}
    (hs : 0 ≤ s) (hh : 0 < h) (hwJ : 0 < wJ)
    (hδ_def : δ = 1 - wJ) (hδ : 0 ≤ δ) (hD : D = δ / h)
    (hn1 : 1 ≤ n1J)
    (hdJ : s * (cardJ : ℝ) + wJ = (bJ : ℝ) - (n1J : ℝ))
    (hcardJ : bJ ≤ cardJ)
    (huncap : (bJ : ℝ) < threeK (s / h))
    (hrstar : rstar = (bJ : ℝ) - 1)
    (hu : u = rstar + D)
    (hell : u / (3 / 5 : ℝ) < (ell : ℝ)) :
    4 ≤ ell := by
  set z : ℝ := s / h
  have hD_nonneg : 0 ≤ D := by rw [hD]; exact div_nonneg hδ (le_of_lt hh)
  have hbJ_ge : n1J + 1 ≤ bJ := three_dU_ge_one hs hwJ hdJ
  have hbJ2 : 2 ≤ bJ := by omega
  by_cases hbJ3 : 3 ≤ bJ
  · have hrstar2 : (2 : ℝ) ≤ rstar := by
      rw [hrstar]
      have : (3 : ℝ) ≤ (bJ : ℝ) := by exact_mod_cast hbJ3
      linarith
    have hell3 : (3 : ℝ) < (ell : ℝ) := by linarith
    have hell3_nat : 3 < ell := by exact_mod_cast hell3
    omega
  · have hbJ_eq2 : bJ = 2 := by omega
    have hn1_eq1 : n1J = 1 := by omega
    have hz_gt : (2 / 3 : ℝ) < z := by
      rw [hbJ_eq2] at huncap
      unfold threeK at huncap
      push_cast at huncap
      linarith
    have hδ_eq : δ = s * (cardJ : ℝ) := by
      rw [hbJ_eq2, hn1_eq1] at hdJ
      push_cast at hdJ
      linarith
    have hcard2 : (2 : ℝ) ≤ (cardJ : ℝ) := by exact_mod_cast (show 2 ≤ cardJ by omega)
    have hD_ge : 2 * z ≤ D := by
      rw [hD, hδ_eq]
      have hrew : s * (cardJ : ℝ) / h = z * (cardJ : ℝ) := by dsimp only [z]; ring
      rw [hrew]
      nlinarith
    have hrstar1 : rstar = 1 := by rw [hrstar, hbJ_eq2]; norm_num
    have hell3 : (3 : ℝ) < (ell : ℝ) := by linarith
    have hell3_nat : 3 < ell := by exact_mod_cast hell3
    omega

/-- Section 8.4: for uncapped `L`, `u (W_L^* - a_L) ≥ z + 1 - (3/5) r^*`. -/
theorem three_one_child_uncapped_L {z D rstar u W_L aL : ℝ} {n1J : ℕ}
    (hn1 : 1 ≤ n1J) (hWL : 1 ≤ W_L) (haL : aL ≤ 3 / 5) (hrstar : 0 ≤ rstar)
    (hu : u = rstar + D)
    (hstrong : z + aL * D + W_L * (n1J : ℝ) ≤ W_L * u) :
    z + 1 - (3 / 5 : ℝ) * rstar ≤ u * (W_L - aL) := by
  have hn1_real : (1 : ℝ) ≤ (n1J : ℝ) := by exact_mod_cast hn1
  have hWL_n1 : 1 ≤ W_L * (n1J : ℝ) := by nlinarith
  have har : aL * rstar ≤ (3 / 5 : ℝ) * rstar := mul_le_mul_of_nonneg_right haL hrstar
  have hident : u * (W_L - aL) = W_L * u - aL * D - aL * rstar := by
    rw [hu]
    ring
  linarith

/-- Section 8.4 `eq:final`: for `m = 1, N_1(J) ≥ 1, R_* > 0`, proves `B_* + r^* ≥ K + z`. -/
theorem three_one_child_eq_final {κ : Type*}
    {s h wJ δ D rstar u : ℝ} {bJ n1J cardJ : ℕ}
    {I_add : Finset κ} {wL W a : κ → ℝ} {bL n1L cardL : κ → ℕ}
    (hs : 0 ≤ s) (hh : 0 < h) (hwJ : 0 < wJ)
    (hδ_def : δ = 1 - wJ) (hδ : 0 ≤ δ) (hD : D = δ / h)
    (hn1 : 1 ≤ n1J)
    (hdJ : s * (cardJ : ℝ) + wJ = (bJ : ℝ) - (n1J : ℝ))
    (hcardJ : bJ ≤ cardJ)
    (hrstar : rstar = betaThree (s / h) bJ - 1)
    (hu : u = rstar + D)
    (hRstar_pos : u < ∑ L ∈ I_add, a L)
    (hwL_pos : ∀ L ∈ I_add, 0 < wL L)
    (hW_eq : ∀ L ∈ I_add, W L = wL L / h)
    (ha_nonneg : ∀ L ∈ I_add, 0 ≤ a L)
    (ha_le : ∀ L ∈ I_add, a L ≤ 3 / 5)
    (hWL_ge : ∀ L ∈ I_add, betaThree (s / h) (bL L) + a L ≤ W L)
    (hdL : ∀ L ∈ I_add, s * (cardL L : ℝ) + wL L = (bL L : ℝ) - (n1L L : ℝ))
    (hdet : ∀ L ∈ I_add, 1 ≤ δ * (cardL L : ℝ) + wL L * (cardJ : ℝ)) :
    threeK (s / h) + s / h ≤ (∑ L ∈ I_add, (W L - a L)) + rstar := by
  set z : ℝ := s / h
  set Bstar : ℝ := ∑ L ∈ I_add, (W L - a L)
  have hz : 0 ≤ z := div_nonneg hs (le_of_lt hh)
  have hD_nonneg : 0 ≤ D := by rw [hD]; exact div_nonneg hδ (le_of_lt hh)
  have hK_ge1 : (1 : ℝ) ≤ threeK z := threeK_ge_one hz
  have hsum_a_le : ∑ L ∈ I_add, a L ≤ (I_add.card : ℝ) * (3 / 5 : ℝ) := by
    have := Finset.sum_le_sum ha_le
    rw [Finset.sum_const, nsmul_eq_mul] at this
    exact this
  have hell_gt : u / (3 / 5 : ℝ) < (I_add.card : ℝ) := by linarith
  have hWL_sub_ge1 : ∀ L ∈ I_add, (1 : ℝ) ≤ W L - a L := by
    intro L hL
    have hbL_pos : n1L L + 1 ≤ bL L := three_dU_ge_one hs (hwL_pos L hL) (hdL L hL)
    have hbetaL1 : (1 : ℝ) ≤ betaThree z (bL L) := by
      unfold betaThree
      exact le_min (by exact_mod_cast (show 1 ≤ bL L by omega)) hK_ge1
    linarith [hWL_ge L hL]
  have hBstar_ge_ell : (I_add.card : ℝ) ≤ Bstar := by
    have := Finset.sum_le_sum hWL_sub_ge1
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at this
    exact this
  by_cases hJcap : threeK z ≤ (bJ : ℝ)
  · -- Case 1: J is capped
    have hrstar_eq : rstar = (3 / 5 : ℝ) * (1 + z) := by
      rw [hrstar]
      unfold betaThree
      rw [min_eq_right hJcap]
      unfold threeK
      ring
    have hu_ge : (3 / 5 : ℝ) * (1 + z) ≤ u := by linarith
    have hell_gt_1z : 1 + z < (I_add.card : ℝ) := by linarith
    unfold threeK
    linarith
  · -- Case 2: J is uncapped
    have hJlt : (bJ : ℝ) < threeK z := lt_of_not_ge hJcap
    have hbetaJ_eq : betaThree z bJ = (bJ : ℝ) := min_eq_left (le_of_lt hJlt)
    have hrstar_eq : rstar = (bJ : ℝ) - 1 := by rw [hrstar, hbetaJ_eq]
    have hbJ_ge : n1J + 1 ≤ bJ := three_dU_ge_one hs hwJ hdJ
    have hrstar_ge1 : (1 : ℝ) ≤ rstar := by
      rw [hrstar_eq]
      have : (2 : ℝ) ≤ (bJ : ℝ) := by exact_mod_cast (show 2 ≤ bJ by omega)
      linarith
    have hu_pos : 0 < u := by linarith
    have hell4 : 4 ≤ I_add.card :=
      three_one_child_ell_ge_four hs hh hwJ hδ_def hδ hD hn1 hdJ hcardJ hJlt hrstar_eq hu hell_gt
    have hell4_real : (4 : ℝ) ≤ (I_add.card : ℝ) := by exact_mod_cast hell4
    have hperL : ∀ L ∈ I_add,
        min (threeK z) ((z + 1 - (3 / 5 : ℝ) * rstar) / u) ≤ W L - a L := by
      intro L hL
      by_cases hLcap : threeK z ≤ (bL L : ℝ)
      · have hbetaL : betaThree z (bL L) = threeK z := min_eq_right hLcap
        have h1 : threeK z ≤ W L - a L := by linarith [hWL_ge L hL]
        exact le_trans (min_le_left _ _) h1
      · have hLlt : (bL L : ℝ) < threeK z := lt_of_not_ge hLcap
        have hbetaL : betaThree z (bL L) = (bL L : ℝ) := min_eq_left (le_of_lt hLlt)
        have haL_sub : a L ≤ W L - (bL L : ℝ) := by linarith [hWL_ge L hL]
        have hscaled : z ≤ W L * (((bJ : ℝ) - (n1J : ℝ)) - 1) + D * ((bL L : ℝ) - (n1L L : ℝ)) :=
          three_det_scaled hh hs hδ_def (hW_eq L hL) hD hdJ.symm (hdL L hL).symm (hdet L hL)
        have hstrong : z + a L * D + W L * (n1J : ℝ) ≤ W L * u :=
          three_strong_ineq hD_nonneg rfl rfl (by rw [hu, hrstar_eq]) haL_sub hscaled
        have hWL1 : 1 ≤ W L := by
          linarith [hWL_sub_ge1 L hL, ha_nonneg L hL]
        have huncap := three_one_child_uncapped_L hn1 hWL1 (ha_le L hL) (by linarith) hu hstrong
        have hdiv : (z + 1 - (3 / 5 : ℝ) * rstar) / u ≤ W L - a L := by
          rw [div_le_iff₀ hu_pos]
          linarith
        exact le_trans (min_le_right _ _) hdiv
    have hBstar_min :
        (I_add.card : ℝ) * min (threeK z) ((z + 1 - (3 / 5 : ℝ) * rstar) / u) ≤ Bstar := by
      have := Finset.sum_le_sum hperL
      rw [Finset.sum_const, nsmul_eq_mul] at this
      exact this
    by_cases hmin : threeK z ≤ (z + 1 - (3 / 5 : ℝ) * rstar) / u
    · rw [min_eq_left hmin] at hBstar_min
      unfold threeK at hBstar_min ⊢
      nlinarith
    · rw [min_eq_right (le_of_not_ge hmin)] at hBstar_min
      have hrstar_lt : rstar < (3 / 5 : ℝ) * (1 + z) := by
        rw [hrstar_eq]
        unfold threeK at hJlt
        linarith
      have hnum_pos : 0 < z + 1 - (3 / 5 : ℝ) * rstar := by nlinarith
      have hfrac_pos : 0 < (z + 1 - (3 / 5 : ℝ) * rstar) / u := div_pos hnum_pos hu_pos
      have h1 : (u / (3 / 5 : ℝ)) * ((z + 1 - (3 / 5 : ℝ) * rstar) / u) ≤ Bstar := by
        have := mul_le_mul_of_nonneg_right (le_of_lt hell_gt) (le_of_lt hfrac_pos)
        linarith
      have h2 :
          (u / (3 / 5 : ℝ)) * ((z + 1 - (3 / 5 : ℝ) * rstar) / u) =
            (1 + z) / (3 / 5 : ℝ) - rstar := by
        field_simp [ne_of_gt hu_pos]
        ring
      rw [h2] at h1
      unfold threeK
      linarith

/-- Section 8.4 `eq:residual`: identity `w(F)/h - R_* = B_* + r^* - z` yields `w(F)/h - R_* ≥ K`. -/
theorem three_one_child_residual {κ : Type*}
    {s h wF wJ δ D rstar u Rstar : ℝ} {I_add : Finset κ} {wL W a : κ → ℝ}
    (hh : 0 < h)
    (hδ_def : δ = 1 - wJ) (hD : D = δ / h) (hu : u = rstar + D)
    (hW_eq : ∀ L ∈ I_add, W L = wL L / h)
    (hwF : wF = (-1 - s) + wJ + ∑ L ∈ I_add, wL L)
    (hRstar : Rstar = (∑ L ∈ I_add, a L) - u)
    (hfinal : threeK (s / h) + s / h ≤ (∑ L ∈ I_add, (W L - a L)) + rstar) :
    threeK (s / h) ≤ wF / h - Rstar := by
  have hsumW : ∑ L ∈ I_add, W L = (∑ L ∈ I_add, wL L) / h := by
    rw [Finset.sum_congr rfl hW_eq, ← Finset.sum_div]
  have hwFh : wF / h = (∑ L ∈ I_add, W L) - s / h - D := by
    rw [hwF, hsumW, hD, hδ_def]
    field_simp [ne_of_gt hh]
    ring
  have hident : wF / h - Rstar = (∑ L ∈ I_add, (W L - a L)) + rstar - s / h := by
    rw [hwFh, hRstar, hu, Finset.sum_sub_distrib]
    ring
  linarith

/-- End-to-end Section 8.4 theorem: combining `three_one_child_eq_final` and
`three_one_child_residual` directly yields `w(F)/h - R_* ≥ K`. -/
theorem three_one_child_main {κ : Type*}
    {s h wF wJ δ D rstar u Rstar : ℝ} {bJ n1J cardJ : ℕ}
    {I_add : Finset κ} {wL W a : κ → ℝ} {bL n1L cardL : κ → ℕ}
    (hs : 0 ≤ s) (hh : 0 < h) (hwJ : 0 < wJ)
    (hδ_def : δ = 1 - wJ) (hδ : 0 ≤ δ) (hD : D = δ / h)
    (hn1 : 1 ≤ n1J)
    (hdJ : s * (cardJ : ℝ) + wJ = (bJ : ℝ) - (n1J : ℝ))
    (hcardJ : bJ ≤ cardJ)
    (hrstar : rstar = betaThree (s / h) bJ - 1)
    (hu : u = rstar + D)
    (hwF : wF = (-1 - s) + wJ + ∑ L ∈ I_add, wL L)
    (hRstar : Rstar = (∑ L ∈ I_add, a L) - u)
    (hRstar_pos : 0 < Rstar)
    (hwL_pos : ∀ L ∈ I_add, 0 < wL L)
    (hW_eq : ∀ L ∈ I_add, W L = wL L / h)
    (ha_nonneg : ∀ L ∈ I_add, 0 ≤ a L)
    (ha_le : ∀ L ∈ I_add, a L ≤ 3 / 5)
    (hWL_ge : ∀ L ∈ I_add, betaThree (s / h) (bL L) + a L ≤ W L)
    (hdL : ∀ L ∈ I_add, s * (cardL L : ℝ) + wL L = (bL L : ℝ) - (n1L L : ℝ))
    (hdet : ∀ L ∈ I_add, 1 ≤ δ * (cardL L : ℝ) + wL L * (cardJ : ℝ)) :
    threeK (s / h) ≤ wF / h - Rstar := by
  have hfinal := three_one_child_eq_final hs hh hwJ hδ_def hδ hD hn1 hdJ hcardJ hrstar hu
    (by linarith) hwL_pos hW_eq ha_nonneg ha_le hWL_ge hdL hdet
  exact three_one_child_residual hh hδ_def hD hu hW_eq hwF hRstar hfinal

/-- Section 6.4 bridge: `w(F)/h - R_* ≥ K` implies `R_* ≤ w(F)/h - β(F)`. -/
theorem residual_implies_beta_bound {z wFh Rstar : ℝ} {bF : ℕ}
    (hres : threeK z ≤ wFh - Rstar) :
    Rstar ≤ wFh - betaThree z bF := by
  have hle : betaThree z bF ≤ threeK z := min_le_right _ _
  linarith

/-! ## 4. Low-density subset inequality (Appendix A, `eq:subsets`) -/

/-- Appendix A: for `λ < 2`, every vertex with `r ≥ 1` and `1 + r - λ ≤ 1` has `r = 1`. -/
theorem low_density_root_eq_one {lam : ℝ} {r : ℕ}
    (hlam : lam < 2) (hr1 : 1 ≤ r) (hbal : 1 + (r : ℝ) - lam ≤ 1) :
    r = 1 := by
  have hr_lt : (r : ℝ) < 2 := by linarith
  have hr_lt_nat : r < 2 := by exact_mod_cast hr_lt
  omega

/-- Appendix A `eq:subsets`: for `1 < λ < 2`, `(2 - λ) |I| ≤ 1`, and `|D| ≤ |I|`,
we have `2 |D| - 1 ≤ λ |D|`. -/
theorem low_density_subset_ineq {lam : ℝ} {cardI cardD : ℕ}
    (hlam_lt : lam < 2)
    (hI : (2 - lam) * (cardI : ℝ) ≤ 1)
    (hD_le : cardD ≤ cardI) :
    2 * (cardD : ℝ) - 1 ≤ lam * (cardD : ℝ) := by
  have h2lam : 0 ≤ 2 - lam := by linarith
  have hcard : (cardD : ℝ) ≤ (cardI : ℝ) := by exact_mod_cast hD_le
  have h1 : (2 - lam) * (cardD : ℝ) ≤ (2 - lam) * (cardI : ℝ) :=
    mul_le_mul_of_nonneg_left hcard h2lam
  linarith

/-- Finset form of Appendix A `eq:subsets`. -/
theorem low_density_subset_ineq_finset {α : Type*} {lam : ℝ} {I D : Finset α}
    (hlam_lt : lam < 2)
    (hI : (2 - lam) * (I.card : ℝ) ≤ 1)
    (hD : D ⊆ I) :
    2 * (D.card : ℝ) - 1 ≤ lam * (D.card : ℝ) :=
  low_density_subset_ineq hlam_lt hI (Finset.card_le_card hD)

end BalancedTreePowers
