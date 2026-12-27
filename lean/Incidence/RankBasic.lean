import Mathlib

noncomputable section
namespace Incidence
open Module
open scoped Classical

variable {α : Type} [Fintype α]

def uniformProb (P : α → Prop) : ℝ :=
  ((Finset.univ.filter P).card : ℝ) / Fintype.card α

@[simp] theorem uniformProb_mem (A : Finset α) :
    uniformProb (fun x => x ∈ A) = (A.card : ℝ) / Fintype.card α := by
  simp [uniformProb]

def average (f : α → ℝ) : ℝ := (∑ x, f x) / Fintype.card α

@[simp] theorem average_zero : average (fun _ : α => 0) = 0 := by simp [average]

@[simp] theorem average_add (f g : α → ℝ) :
    average (fun x => f x + g x) = average f + average g := by
  simp [average, Finset.sum_add_distrib, add_div]

@[simp] theorem average_sub (f g : α → ℝ) :
    average (fun x => f x - g x) = average f - average g := by
  simp [average, Finset.sum_sub_distrib, sub_div]

@[simp] theorem average_mul_const (f : α → ℝ) (c : ℝ) :
    average (fun x => f x * c) = average f * c := by
  simp [average, Finset.sum_mul, div_mul_eq_mul_div]

@[simp] theorem average_const_mul (f : α → ℝ) (c : ℝ) :
    average (fun x => c * f x) = c * average f := by
  simp only [average, ← Finset.mul_sum, mul_div_assoc]

theorem uniformProb_eq_average (P : α → Prop) :
    uniformProb P = average (fun x => if P x then 1 else 0) := by
  simp [uniformProb, average, Finset.sum_boole]

theorem average_nonneg {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ average f :=
  div_nonneg (Finset.sum_nonneg (fun x _ => hf x)) (Nat.cast_nonneg _)

theorem average_mono {f g : α → ℝ} (h : ∀ x, f x ≤ g x) : average f ≤ average g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => h x)) (Nat.cast_nonneg _)

@[simp] theorem average_const [Nonempty α] (c : ℝ) : average (fun _ : α => c) = c := by
  simp [average]

@[simp] theorem uniformProb_true [Nonempty α] : uniformProb (fun _ : α => True) = 1 := by
  simp [uniformProb]

@[simp] theorem uniformProb_false : uniformProb (fun _ : α => False) = 0 := by
  simp [uniformProb]

theorem uniformProb_nonneg (P : α → Prop) : 0 ≤ uniformProb P :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem uniformProb_le_one [Nonempty α] (P : α → Prop) : uniformProb P ≤ 1 := by
  rw [uniformProb_eq_average]
  calc average (fun x => if P x then 1 else 0) ≤ average (fun _ : α => 1) :=
      average_mono (fun _ => by split_ifs <;> norm_num)
    _ = 1 := average_const 1

theorem uniformProb_mono {P Q : α → Prop} (h : ∀ x, P x → Q x) :
    uniformProb P ≤ uniformProb Q := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hs : Finset.univ.filter P ⊆ Finset.univ.filter Q := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, h x (Finset.mem_filter.mp hx).2⟩
  exact_mod_cast Finset.card_le_card hs

variable (K E X : Type) [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup X] [Module K X]

abbrev Alphabet := X × Dual K E

def Rel (C : X →ₗ[K] X →ₗ[K] Dual K E) (u v : Alphabet K E X) : Prop :=
  u.2 + v.2 = C u.1 v.1

variable [Fintype X] [Fintype (Dual K E)]

def commonDensity {h : ℕ} (C : X →ₗ[K] X →ₗ[K] Dual K E)
    (w : Fin h → Alphabet K E X) : ℝ :=
  uniformProb (fun v => ∀ i, Rel K E X C (w i) v)

def density [Fintype E] : ℝ := 1 / (Nat.card E : ℝ)

end Incidence
