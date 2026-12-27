import Filters.ExposeChance
import Filters.Moments

noncomputable section
namespace Filters.Pattern
open BC Incidence Finset
open scoped Classical
variable {Ω : Type} [Fintype Ω] [Nonempty Ω]
variable {b v κ r J c k L : ℕ} (P : Filters.Pattern)

lemma vertexCap_nonneg (R : Ω → Ω → Prop) (b r h : ℕ)
    (w : Fin (slots c h) → Word Ω L) :
    0 ≤ vertexCap (c:=c) R b r h w :=
  prod_nonneg (fun _ _ => capped_nonneg _ _ _)

lemma fee_nonneg (R : Ω → Ω → Prop) (b r h k : ℕ)
    (w : Fin (slots c h) → Word Ω L) : 0 ≤ fee (c:=c) R b r h k w := by
  unfold fee
  split_ifs
  · exact pow_nonneg (vertexCap_nonneg R b r h w) _
  · exact le_rfl

omit [Nonempty Ω] in
lemma trace_bound (A : Law Ω b v κ r J) (hr : P.price ≤ r)
    (y : P.Family c L Ω) :
    chance (fun z : P.Copies k L Ω => P.Trace A.R y z) ≤
      (2 * prob b ^ P.edges.card) ^ (k * L) *
        ∏ x, vertexCap (c:=c) A.R b r (P.roots x) (P.reads y x) ^ k := by
  have heq : chance (fun z : P.Copies k L Ω => P.Trace A.R y z) =
      ∏ i : Fin k, ∏ l : Fin L,
        chance (placements A.R (P.needs A.R y l) P.edges) := by
    unfold Trace
    rw [chance_pi_any _ (fun (_i : Fin k) (z : Fin L → P.V → Ω) =>
      ∀ l, placements A.R (P.needs A.R y l) P.edges (z l))]
    apply Finset.prod_congr rfl
    intro i hi
    exact chance_pi_any _ _
  rw [heq]
  calc
    _ ≤ ∏ _i : Fin k, ∏ l : Fin L,
        (2 * prob b ^ P.edges.card * ∏ x, capped b r (P.needs A.R y l x)) := by
      apply Finset.prod_le_prod₀
      · intro i hi; exact prod_nonneg (fun _ _ => chance_nonneg _)
      · intro i hi
        exact Finset.prod_le_prod₀ (fun _ _ => chance_nonneg _) (fun l _ => A.count P hr _)
    _ = _ := by
      simp only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
      rw [prod_comm]
      simp only [vertexCap, reads, needs]
      simp only [mul_pow, ← pow_mul, prod_pow]
      simp [Nat.mul_comm, Nat.mul_left_comm]

lemma conditional_hit_bound (A : Law Ω b v κ r J) (hr : P.price ≤ r)
    (y : P.Family c L Ω) :
    chance (fun z : P.Copies k L Ω => P.Clean A.R b r y ∧ P.Trace A.R y z) ≤
      (2 * prob b ^ P.edges.card) ^ (k * L) *
        ∏ x, fee (c:=c) A.R b r (P.roots x) k (P.reads y x) := by
  by_cases hy : P.Clean A.R b r y
  · simp only [hy, true_and]
    have hf : ∀ x, fee (c:=c) A.R b r (P.roots x) k (P.reads y x) =
        vertexCap (c:=c) A.R b r (P.roots x) (P.reads y x)^k := by
      intro x; simp only [fee, hy x, ite_eq_left]
    simp_rw [hf]
    exact P.trace_bound A hr y
  · rw [chance_never (fun _ h => hy h.1)]
    exact mul_nonneg (pow_nonneg (mul_nonneg (by norm_num) (pow_nonneg (prob_pos b).le _)) _) (prod_nonneg (fun _ _ => fee_nonneg _ _ _ _ _ _))

end Filters.Pattern
