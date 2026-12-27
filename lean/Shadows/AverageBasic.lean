import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Quotient.Card
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.Tactic

noncomputable section
namespace Shadows
open Finset
open scoped Classical

variable {α β : Type} [Fintype α] [Fintype β]

def mean (f : α → ℝ) : ℝ := (∑ x, f x) / Fintype.card α

lemma mean_nonneg {f : α → ℝ} (hf : ∀ x, 0≤f x) : 0≤mean f := by
  exact div_nonneg (sum_nonneg fun x _ => hf x) (Nat.cast_nonneg _)

lemma mean_mono {f g : α → ℝ} (h : ∀ x,f x≤g x) : mean f≤mean g := by
  exact div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

lemma mean_const [Nonempty α] (c : ℝ) : mean (fun _ : α => c)=c := by
  simp only [mean,sum_const,card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast Fintype.card_ne_zero)

lemma mean_add (f g : α → ℝ) : mean (fun x => f x+g x)=mean f+mean g := by
  simp only [mean,sum_add_distrib,add_div]

lemma mean_sub (f g : α → ℝ) : mean (fun x => f x-g x)=mean f-mean g := by
  simp only [mean,sum_sub_distrib,sub_div]

lemma mean_mul_const (f : α → ℝ) (c : ℝ) : mean (fun x => f x*c)=mean f*c := by
  simp only [mean,sum_mul,div_mul_eq_mul_div]

lemma mean_const_mul (f : α → ℝ) (c : ℝ) : mean (fun x => c*f x)=c*mean f := by
  simp only [mean,← mul_sum,mul_div_assoc]

lemma mean_sum {ι : Type} (s : Finset ι) (f : ι → α → ℝ) :
    mean (fun x => ∑ i ∈ s,f i x)=∑ i ∈ s,mean (f i) := by
  simp only [mean,sum_div]
  rw [sum_comm]

lemma mean_swap (f : α → β → ℝ) :
    mean (fun x => mean (fun y => f x y))=mean (fun y => mean (fun x => f x y)) := by
  simp only [mean,sum_div,div_div]
  rw [sum_comm,mul_comm]

lemma mean_equiv (e : α ≃ β) (f : β → ℝ) : mean (fun x => f (e x))=mean f := by
  unfold mean
  rw [Fintype.card_congr e]
  congr 1
  exact e.sum_comp f

lemma mean_product (f : α → ℝ) (g : β → ℝ) :
    mean (fun x => mean (fun y => f x*g y))=mean f*mean g := by
  simp_rw [mean_const_mul]
  exact mean_mul_const _ _

lemma mean_div (f : α → ℝ) (c : ℝ) : mean (fun x => f x/c)=mean f/c := by
  simp only [div_eq_mul_inv,mean_mul_const]

lemma mean_abs (f : α → ℝ) : |mean f|≤mean (fun x => |f x|) := by
  unfold mean
  rw [abs_div,show |(Fintype.card α:ℝ)|=(Fintype.card α:ℝ) from
    abs_of_nonneg (Nat.cast_nonneg _)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

lemma sum_subtype_ite (P : α → Prop) [Fintype {x // P x}] (f : α → ℝ) :
    (∑ x,if P x then f x else 0)=∑ x : {x // P x},f x := by
  have he := Finset.sum_subtype (p := P) (F := inferInstance) (univ.filter P) (fun x => by simp) f
  rw [sum_filter] at he
  exact he

lemma sum_indicator_card (P : α → Prop) [Fintype {x // P x}] :
    (∑ x,if P x then (1:ℝ) else 0)=(Nat.card {x // P x}:ℝ) := by
  rw [sum_subtype_ite]
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,Nat.card_eq_fintype_card]

def oneOn (F : Finset α) (x : α) : ℝ := if x∈F then 1 else 0

def uniformMeasure (F : Finset α) : ℝ := (F.card:ℝ)/Fintype.card α

lemma mean_oneOn (F : Finset α) : mean (oneOn F)=uniformMeasure F := by
  simp [mean,oneOn,uniformMeasure]

lemma mean_square_oneOn [Nonempty α] (F : Finset α) :
    mean (fun x => (oneOn F x)^2)≤1 := by
  calc
    _ ≤ mean (fun _ : α => (1:ℝ)) := by
      apply mean_mono
      intro x
      by_cases h : x∈F <;> simp [oneOn,h]
    _ = _ := mean_const _

end Shadows
