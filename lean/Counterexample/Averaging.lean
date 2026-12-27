import Counterexample.Chance

/-! Bookkeeping for two independent samples and the final averaging step. -/
noncomputable section
namespace BC
open Finset
open scoped Classical

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι]

lemma chance_never {P : α → Prop} (h : ∀ x, ¬P x) : chance P = 0 := by
  simp [chance, h]

lemma chance_average (P : α → Prop) :
    chance P = (∑ x, if P x then (1 : ℝ) else 0) / Fintype.card α := by
  rw [sum_boole]
  rfl


lemma chance_some_le (P : ι → α → Prop) {d : ℝ} (h : ∀ i, chance (P i) ≤ d) :
    chance (fun x => ∃ i, P i x) ≤ (Fintype.card ι : ℝ) * d := by
  refine (chance_union P).trans ?_
  simpa only [card_univ, nsmul_eq_mul] using
    sum_le_card_nsmul univ (fun i => chance (P i)) d (fun i _ => h i)

/-- Average only over first samples satisfying the necessary event.
The bound on the second sample is required only at these first samples. -/
lemma chance_cut (P : α → Prop) (Q : α → β → Prop) {d : ℝ}
    (h : ∀ a, P a → chance (Q a) ≤ d) :
    chance (fun x : α × β => P x.1 ∧ Q x.1 x.2) ≤ chance P * d := by
  rw [chance_prod (fun a b => P a ∧ Q a b), chance_average P, div_mul_eq_mul_div, sum_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun a _ => ?_
  by_cases ha : P a
  · simpa only [ha, true_and, ite_true, one_mul] using h a ha
  · simp [ha, chance]

lemma chance_fiber [Nonempty α] (P : α → β → Prop) {d : ℝ}
    (h : ∀ a, chance (P a) = d) :
    chance (fun x : α × β => P x.1 x.2) = d := by
  rw [chance_prod, show (fun a => chance (P a)) = fun _ => d from funext h,
    sum_const, card_univ, nsmul_eq_mul, mul_comm]
  have hp : (0:ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  exact mul_div_cancel_right₀ _ hp.ne'

lemma chance_at [Nonempty α] (i : ι) (P : α → Prop) :
    chance (fun x : ι → α => P (x i)) = chance P := by
  have hinj : Function.Injective (fun _ : Unit => i) := fun _ _ _ => Subsingleton.elim _ _
  simpa using chance_inj hinj (fun _ => P)

/-- Each potential edge loses at most the probability of a bad sample.
A good sample retains at least the resulting lower bound in expectation. -/
theorem many_outside [Nonempty α] [Nonempty ι] (bad : α → Prop) (E : ι → α → Prop)
    {p : ℝ} (hp : 0 < p) (hm : chance bad ≤ p / 2) (he : ∀ i, chance (E i) = p) :
    ∃ x, ¬bad x ∧ (Fintype.card ι : ℝ) * (p / 2) ≤
      ((univ.filter fun i => E i x).card : ℝ) := by
  let F := fun (i : ι) (x : α) => ¬bad x ∧ E i x
  have hF (i : ι) : p / 2 ≤ chance (F i) := by
    have hsub : chance (E i) ≤ chance (fun x => bad x ∨ F i x) := by
      refine chance_mono fun x hx => ?_
      by_cases hb : bad x
      · exact Or.inl hb
      · exact Or.inr ⟨hb, hx⟩
    have := hsub.trans (chance_or bad (F i))
    linarith [he i]
  let s := fun x => (univ.filter fun i => F i x).card
  obtain ⟨x, _, hx⟩ := exists_max_image univ s univ_nonempty
  have hα : (0:ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hι : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hm' : (Fintype.card ι : ℝ) * (p / 2) ≤ s x := by
    calc
      _ = ∑ _ : ι, p / 2 := by rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ ∑ i, chance (F i) := sum_le_sum fun i _ => hF i
      _ = (∑ y, (s y : ℝ)) / Fintype.card α := by
        simp_rw [chance_average, div_eq_mul_inv]
        rw [← sum_mul, sum_comm]
        simp only [sum_boole, s]
        congr 1
        apply sum_congr rfl
        intro y _
        congr 2
        ext i
        simp
      _ ≤ (∑ _ : α, (s x : ℝ)) / Fintype.card α := by
        apply div_le_div_of_nonneg_right _ hα.le
        exact sum_le_sum fun y hy => Nat.cast_le.mpr (hx y hy)
      _ = s x := by
        rw [sum_const, card_univ, nsmul_eq_mul, mul_comm, mul_div_cancel_right₀ _ hα.ne']
  have hgood : ¬bad x := by
    intro hb
    have : (0:ℝ) < s x := (mul_pos hι (half_pos hp)).trans_le hm'
    simp [s, F, hb] at this
  refine ⟨x, hgood, ?_⟩
  simpa only [s, F, hgood, not_false_eq_true, true_and] using hm'

end BC
