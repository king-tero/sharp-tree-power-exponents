import Filters.Alphabet

noncomputable section
namespace Incidence
open scoped Classical

/-- Products of functions of independent finite coordinates average separately. -/
theorem average_pi_prod {ι : Type} [Fintype ι] [DecidableEq ι] {α : ι → Type}
    [∀ i, Fintype (α i)] (f : ∀ i, α i → ℝ) :
    average (fun x : ∀ i, α i => ∏ i, f i (x i)) = ∏ i, average (f i) := by
  simp only [average, Fintype.card_pi, Nat.cast_prod, Finset.prod_div_distrib]
  rw [← Fintype.prod_sum]

/-- Interchanging a finite array exposes independence of its columns. -/
theorem average_columns {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α] [DecidableEq ι] [DecidableEq κ]
    (f : κ → (ι → α) → ℝ) :
    average (fun x : ι → κ → α => ∏ j, f j (fun i => x i j)) =
      ∏ j, average (f j) := by
  calc
    _ = average (fun y : κ → ι → α => ∏ j, f j (y j)) :=
      average_equiv (Equiv.piComm (fun (_ : ι) (_ : κ) => α)) _
    _ = _ := average_pi_prod f

/-- Pointwise membership in finite sets is independent across coordinates. -/
theorem uniformProb_pi_mem {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
    (S : ι → Finset α) :
    uniformProb (fun x : ι → α => ∀ i, x i ∈ S i) =
      ∏ i, ((S i).card : ℝ) / Fintype.card α := by
  calc
    _ = uniformProb (fun x => x ∈ Fintype.piFinset S) := by
      congr 1
      funext x
      exact propext (by simp)
    _ = _ := by
      rw [uniformProb_mem]
      simp only [Fintype.card_piFinset, Fintype.card_pi,
        Nat.cast_prod, Finset.prod_div_distrib]

variable {α : Type} [Fintype α]

/-- An exceptional set contributes at most its probability for a function bounded by one. -/
theorem average_le_add_prob [Nonempty α] (f : α → ℝ) (P : α → Prop) (a : ℝ)
    (ha : 0 ≤ a) (h1 : ∀ x, f x ≤ 1) (hg : ∀ x, ¬P x → f x ≤ a) :
    average f ≤ a + uniformProb P := by
  rw [uniformProb_eq_average, ← average_const (α := α) a, ← average_add]
  apply average_mono
  intro x
  by_cases hx : P x
  · simp only [hx, ite_true]
    linarith [h1 x]
  · simpa only [hx, ite_false, add_zero] using hg x hx

/-- Finite Markov inequality, also valid for a strict threshold event. -/
theorem uniformProb_gt_le (f : α → ℝ) (a : ℝ) (ha : 0 < a)
    (hf : ∀ x, 0 ≤ f x) : uniformProb (fun x => a < f x) ≤ average f / a := by
  apply (le_div_iff₀ ha).mpr
  rw [uniformProb_eq_average, ← average_mul_const]
  apply average_mono
  intro x
  by_cases hx : a < f x
  · simpa only [hx, ite_true, one_mul] using hx.le
  · simpa only [hx, ite_false, zero_mul] using hf x

end Incidence
