import Incidence.RankBasic

noncomputable section
namespace Incidence
open scoped Classical

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι]

theorem average_flag (P : α → Prop) [DecidablePred P] :
    average (fun x => if P x then 1 else 0) = uniformProb P := by
  rw [uniformProb_eq_average]
  congr 1
  funext x
  by_cases hx : P x <;> simp [hx]

theorem average_equiv (e : α ≃ β) (f : β → ℝ) :
    average (fun x => f (e x)) = average f := by
  simp only [average, e.sum_comp, Fintype.card_congr e]

theorem uniformProb_equiv (e : α ≃ β) (P : β → Prop) :
    uniformProb (fun x => P (e x)) = uniformProb P := by
  simp only [uniformProb_eq_average]
  exact average_equiv e (fun x => if P x then 1 else 0)

theorem average_prod (f : α × β → ℝ) :
    average f = average (fun x => average (fun y => f (x, y))) := by
  simp only [average, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
    ← Finset.sum_div]
  ring

theorem average_comm (f : α → β → ℝ) :
    average (fun x => average (f x)) = average (fun y => average (fun x => f x y)) := by
  simp only [average, ← Finset.sum_div]
  rw [Finset.sum_comm]
  ring

theorem uniformProb_prod (P : α × β → Prop) :
    uniformProb P = average (fun x => uniformProb (fun y => P (x, y))) := by
  simp only [uniformProb_eq_average]
  exact average_prod _

theorem uniformProb_exists_le (P : ι → α → Prop) :
    uniformProb (fun x => ∃ i, P i x) ≤ ∑ i, uniformProb (P i) := by
  classical
  have hs : Finset.univ.filter (fun x => ∃ i, P i x) ⊆
      Finset.univ.biUnion (fun i : ι => Finset.univ.filter (P i)) := by
    intro x hx
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hx).2
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hc := (Finset.card_le_card hs).trans Finset.card_biUnion_le
  have hr : ((Finset.univ.filter (fun x => ∃ i, P i x)).card : ℝ) ≤
      ∑ i, ((Finset.univ.filter (P i)).card : ℝ) := by exact_mod_cast hc
  have hd := div_le_div_of_nonneg_right hr (Nat.cast_nonneg (Fintype.card α) : (0 : ℝ) ≤ _)
  convert! hd using 1 <;> simp [uniformProb, Finset.sum_div]
  congr 3
  ext x
  simp

theorem uniformProb_exists_le_const (P : ι → α → Prop) (δ : ℝ)
    (h : ∀ i, uniformProb (P i) ≤ δ) :
    uniformProb (fun x => ∃ i, P i x) ≤ Fintype.card ι * δ := by
  calc uniformProb (fun x => ∃ i, P i x) ≤ ∑ i, uniformProb (P i) := uniformProb_exists_le P
    _ ≤ ∑ _ : ι, δ := Finset.sum_le_sum (fun i _ => h i)
    _ = Fintype.card ι * δ := by simp

theorem average_cauchy (f g : α → ℝ) :
    (average (fun x => f x * g x))^2 ≤
      average (fun x => (f x)^2) * average (fun x => (g x)^2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  simpa [average, div_pow, div_mul_div_comm, pow_two] using
    (div_le_div_of_nonneg_right h (sq_nonneg (Fintype.card α : ℝ)))

end Incidence
