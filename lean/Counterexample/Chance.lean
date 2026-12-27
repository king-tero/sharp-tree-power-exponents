import Counterexample.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field

noncomputable section
open Finset
open scoped Classical
namespace BC

variable {α β ι J : Type} [Fintype α] [Fintype β] [Fintype ι] [Fintype J]

private theorem chance_filter (P : α → Prop) [DecidablePred P] :
    chance P = ((univ.filter P).card : ℝ) / (Fintype.card α : ℝ) := by
  unfold chance
  congr

private theorem chance_sum (P : α → Prop) :
    chance P = (∑ a, if P a then (1 : ℝ) else 0) / (Fintype.card α : ℝ) := by
  classical
  simp [chance, Finset.sum_boole]

theorem chance_nonneg (P : α → Prop) : 0 ≤ chance P := by
  classical
  unfold chance
  positivity

theorem chance_mono {P Q : α → Prop} (h : ∀ a, P a → Q a) : chance P ≤ chance Q := by
  classical
  unfold chance
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (by
    intro a ha
    simp only [Finset.mem_filter] at ha ⊢
    exact ⟨ha.1, h a ha.2⟩)

theorem chance_union (P : ι → α → Prop) :
    chance (fun x => ∃ i, P i x) ≤ ∑ i, chance (P i) := by
  classical
  have hs : (univ.filter fun x => ∃ i, P i x) =
      univ.biUnion (fun i => univ.filter (P i)) := by
    ext x
    simp
  have hc : ((univ.filter fun x => ∃ i, P i x).card : ℝ) ≤
      ∑ i, ((univ.filter (P i)).card : ℝ) := by
    rw [hs]
    exact_mod_cast (Finset.card_biUnion_le (s := univ)
      (t := fun i => univ.filter (P i)))
  simp only [chance_filter]
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right hc (Nat.cast_nonneg _)

theorem chance_or (P Q : α → Prop) :
    chance (fun x => P x ∨ Q x) ≤ chance P + chance Q := by
  classical
  have hs : (univ.filter fun x => P x ∨ Q x) = univ.filter P ∪ univ.filter Q := by
    ext x
    simp
  have hc : ((univ.filter fun x => P x ∨ Q x).card : ℝ) ≤
      ((univ.filter P).card : ℝ) + ((univ.filter Q).card : ℝ) := by
    rw [hs]
    exact_mod_cast Finset.card_union_le (univ.filter P) (univ.filter Q)
  rw [chance_filter, chance_filter, chance_filter]
  rw [← add_div]
  exact div_le_div_of_nonneg_right hc (Nat.cast_nonneg _)

theorem chance_eq [Nonempty α] (a : α) : chance (fun b => b = a) = 1 / (Fintype.card α : ℝ) := by
  classical
  have hs : (univ.filter fun b : α => b = a) = {a} := by
    ext b
    simp
  have hc : ((univ.filter fun b : α => b = a).card : ℝ) = 1 := by
    rw [hs]
    simp
  unfold chance
  apply congrArg (fun z : ℝ => z / (Fintype.card α : ℝ)) at hc
  convert hc using 1

theorem chance_true [Nonempty α] : chance (fun _ : α => True) = 1 := by
  classical
  simp [chance, Fintype.card_ne_zero]

theorem chance_prod (P : α → β → Prop) :
    chance (fun p : α × β => P p.1 p.2) = (∑ a, chance (P a)) / (Fintype.card α : ℝ) := by
  classical
  simp_rw [chance_sum, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
    Finset.sum_div, div_div, mul_comm]

theorem chance_pi (P : ι → α → Prop) :
    chance (fun x : ι → α => ∀ i, P i (x i)) = ∏ i, chance (P i) := by
  classical
  have hs : (univ.filter fun x : ι → α => ∀ i, P i (x i)) =
      Fintype.piFinset (fun i => univ.filter (P i)) := by
    ext x
    simp
  simp only [chance_filter]
  rw [hs, Fintype.card_piFinset, Fintype.card_pi, Nat.cast_prod,
    Nat.cast_prod, Finset.prod_div_distrib]

theorem chance_equiv (e : α ≃ β) (P : β → Prop) :
    chance (fun a => P (e a)) = chance P := by
  classical
  unfold chance
  rw [← Fintype.card_subtype, ← Fintype.card_subtype,
    Fintype.card_congr (e.subtypeEquiv (fun _ => Iff.rfl)), Fintype.card_congr e]

private theorem chance_const [Nonempty α] (p : Prop) :
    chance (fun _ : α => p) = if p then 1 else 0 := by
  classical
  by_cases h : p
  · simp [h, chance_true]
  · simp [chance, h]

theorem chance_proj [Nonempty α] {f : ι → J} (hf : Function.Injective f)
    (P : (ι → α) → Prop) :
    chance (fun x : J → α => P (fun i => x (f i))) = chance P := by
  classical
  let K := {j : J // j ∉ Set.range f}
  let d : ι ⊕ K ≃ J :=
    (Equiv.sumCongr (Equiv.ofInjective f hf) (Equiv.refl K)).trans
      (Equiv.sumCompl (fun j : J => j ∈ Set.range f))
  let e : (J → α) ≃ (ι → α) × (K → α) :=
    (Equiv.arrowCongr d.symm (Equiv.refl α)).trans
      (Equiv.sumArrowEquivProdArrow ι K α)
  calc
    chance (fun x : J → α => P (fun i => x (f i))) =
        chance (fun x : J → α => P ((e x).1)) := by
          rfl
    _ = chance (fun p : (ι → α) × (K → α) => P p.1) := chance_equiv e (fun p : (ι → α) × (K → α) => P p.1)
    _ = chance P := by
      rw [chance_prod (fun (a : ι → α) (_ : K → α) => P a)]
      simp_rw [chance_const]
      exact (chance_sum P).symm

theorem chance_inj [Nonempty α] {f : ι → J} (hf : Function.Injective f)
    (P : ι → α → Prop) :
    chance (fun x : J → α => ∀ i, P i (x (f i))) = ∏ i, chance (P i) := by
  classical
  rw [chance_proj hf (fun x : ι → α => ∀ i, P i (x i)), chance_pi]

end BC
