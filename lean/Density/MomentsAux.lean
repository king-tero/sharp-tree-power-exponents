import Density.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

noncomputable section
namespace Density
open BC Finset
open scoped Classical

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι]

def avg (f : α → ℝ) : ℝ := (∑ x, f x) / Fintype.card α

lemma avg_nonneg {f : α → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ avg f := by
  exact div_nonneg (sum_nonneg fun x _ => h x) (Nat.cast_nonneg _)

lemma avg_mono {f g : α → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g := by
  exact div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

lemma avg_const [Nonempty α] (c : ℝ) : avg (fun _ : α => c) = c := by
  simp only [avg, sum_const, card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ c (by exact_mod_cast Fintype.card_ne_zero)

lemma avg_add (f g : α → ℝ) : avg (fun x => f x+g x) = avg f+avg g := by
  simp only [avg, sum_add_distrib, add_div]

lemma avg_mul_const (f : α → ℝ) (c : ℝ) : avg (fun x => f x*c) = avg f*c := by
  simp only [avg, sum_mul, div_mul_eq_mul_div]

lemma avg_indicator (P : α → Prop) : avg (fun x => if P x then 1 else 0) = chance P := by
  exact (chance_average P).symm

lemma avg_equiv (e : α ≃ β) (f : β → ℝ) : avg (fun x => f (e x)) = avg f := by
  unfold avg
  rw [Fintype.card_congr e]
  congr 1
  exact e.sum_comp f

lemma avg_swap (f : α → β → ℝ) :
    avg (fun x => avg (fun y => f x y)) = avg (fun y => avg (fun x => f x y)) := by
  simp only [avg, sum_div, div_div]
  rw [sum_comm, mul_comm]

lemma avg_pi (f : ι → α → ℝ) :
    avg (fun x : ι → α => ∏ i, f i (x i)) = ∏ i, avg (f i) := by
  simp only [avg, Fintype.card_pi, Nat.cast_prod]
  rw [prod_div_distrib]
  congr 1
  exact (Fintype.prod_sum f).symm

lemma chance_le_one (P : α → Prop) : chance P ≤ 1 := by
  unfold chance
  have hc : ((univ.filter P).card : ℝ) ≤ (Fintype.card α : ℝ) := by
    exact_mod_cast (card_filter_le univ P)
  exact div_le_one_of_le₀ hc (Nat.cast_nonneg _)

lemma chance_markov [Nonempty α] (f : α → ℝ) (hf : ∀ x, 0 ≤ f x)
    {c : ℝ} (hc : 0 < c) : chance (fun x => c < f x) ≤ avg f / c := by
  have h : avg (fun x => (if c < f x then 1 else 0) * c) ≤ avg f := by
    apply avg_mono
    intro x
    split_ifs with hx
    · simpa using hx.le
    · simpa using hf x
  rw [avg_mul_const, avg_indicator] at h
  exact (le_div_iff₀ hc).mpr h

lemma chance_const [Nonempty α] (p : Prop) :
    chance (fun _ : α => p) = if p then 1 else 0 := by
  by_cases h : p
  · simp [h, chance_true]
  · simp [chance, h]

lemma chance_pow (P : α → Prop) (R : ℕ) :
    chance (fun x : Fin R → α => ∀ j, P (x j)) = chance P ^ R := by
  have hh := chance_pi (ι := Fin R) (fun _ => P)
  simp only [prod_const, card_univ, Fintype.card_fin] at hh
  convert hh using 2

lemma chance_moment (P : α → β → Prop) (R : ℕ) :
    avg (fun x => chance (P x)^R) =
      avg (fun y : Fin R → β => chance (fun x => ∀ j, P x (y j))) := by
  simp_rw [← chance_pow, ← avg_indicator]
  exact avg_swap _

def splitEquiv : (ι → α × β) ≃ (ι → α) × (ι → β) where
  toFun x := (fun i => (x i).1, fun i => (x i).2)
  invFun x i := (x.1 i, x.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

lemma chance_ignore_right [Nonempty β] (P : α → Prop) :
    chance (fun x : α × β => P x.1) = chance P := by
  rw [chance_prod (fun x (_ : β) => P x)]
  simp_rw [chance_const]
  exact (chance_average P).symm

lemma chance_first [Nonempty β] (P : (ι → α) → Prop) :
    chance (fun x : ι → α × β => P (fun i => (x i).1)) = chance P := by
  calc
    _ = chance (fun x : (ι → α) × (ι → β) => P x.1) := by
      exact chance_equiv splitEquiv (fun x => P x.1)
    _ = _ := chance_ignore_right P

lemma chance_pair_eq [Nonempty α] {a b : ι} (hab : a ≠ b) :
    chance (fun x : ι → α => x a = x b) = 1/(Fintype.card α : ℝ) := by
  let f : Fin 2 → ι := fun i => if i=0 then a else b
  have hf : Function.Injective f := by
    intro i j hij
    have hi : i=0 ∨ i=1 := by omega
    have hj : j=0 ∨ j=1 := by omega
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simp_all [f]
  let P : (Fin 2 → α) → Prop := fun x => x 0 = x 1
  calc
    _ = chance P := by
      have hh := chance_proj hf P
      simp only [P, f, ite_true, Fin.isValue, one_ne_zero, ite_false] at hh
      convert hh using 2
    _ = chance (fun x : α × α => x.1=x.2) := by
      simpa [P, finTwoArrowEquiv] using
        (chance_equiv (finTwoArrowEquiv α).symm P).symm
    _ = _ := by
      have hh := chance_prod (fun x y : α => x=y)
      have he (x : α) : chance (fun y : α => x=y) = 1/(Fintype.card α : ℝ) := by
        simpa only [eq_comm] using chance_eq x
      simp only [he, sum_const, card_univ, nsmul_eq_mul] at hh
      convert hh using 1
      exact (mul_div_cancel_left₀ _ (by exact_mod_cast Fintype.card_ne_zero)).symm

lemma chance_noninjective [Nonempty α] :
    chance (fun x : ι → α => ¬Function.Injective x) ≤
      (Fintype.card ι : ℝ)^2 / Fintype.card α := by
  let P : (ι × ι) → (ι → α) → Prop := fun p x => p.1≠p.2 ∧ x p.1=x p.2
  have hcover : ∀ x : ι → α, ¬Function.Injective x → ∃ p, P p x := by
    intro x hx
    simp only [Function.Injective, not_forall] at hx
    obtain ⟨a,b,hab,hne⟩ := hx
    exact ⟨(a,b), hne, hab⟩
  have hp (p : ι × ι) : chance (P p) ≤ 1/(Fintype.card α : ℝ) := by
    by_cases h : p.1=p.2
    · rw [chance_never (fun _ hx => hx.1 h)]
      positivity
    · exact (chance_mono (fun _ hx => hx.2)).trans_eq (chance_pair_eq h)
  calc
    _ ≤ chance (fun x => ∃ p, P p x) := chance_mono hcover
    _ ≤ (Fintype.card (ι × ι) : ℝ) * (1/(Fintype.card α : ℝ)) := chance_some_le P hp
    _ = _ := by simp [Fintype.card_prod, Nat.cast_mul, pow_two, div_eq_mul_inv]

end Density
