import Shadows.Grass
import Shadows.Interp

noncomputable section
open Finset
open scoped Classical
namespace Shadows
variable (K E : Type) [Field K] [Fintype K] [Fintype E] [AddCommGroup E] [Module K E]
  [FiniteDimensional K E]
attribute [local instance] Fintype.ofFinite

omit [Fintype E] in
def mass (t l : ℕ) (U : Submodule K E) : ℝ :=
  ∑ i ∈ range l, if U ∈ level K E (t+i) then
    weight (Fintype.card K) t l i / (level K E (t+i)).card else 0

private theorem layer_sum (s : ℕ) (a : ℝ) (P : Submodule K E → Prop) :
    (∑ U ∈ univ.filter P, if U ∈ level K E s then a/(level K E s).card else 0) =
      a * (((level K E s).filter P).card : ℝ) / (level K E s).card := by
  have he : (univ.filter P).filter (fun U => U ∈ level K E s) =
      (level K E s).filter P := by
    ext U
    simp [and_comm]
  rw [← Finset.sum_filter,he,Finset.sum_const,nsmul_eq_mul]
  ring

theorem mass_sum_filter (t l : ℕ) (P : Submodule K E → Prop) :
    (∑ U ∈ univ.filter P, mass K E t l U) =
      ∑ i ∈ range l, weight (Fintype.card K) t l i *
        ((((level K E (t+i)).filter P).card : ℝ) / (level K E (t+i)).card) := by
  simp only [mass]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [layer_sum K E]
  ring

theorem mass_abs_sum_filter_le (t l : ℕ) (P : Submodule K E → Prop) :
    (∑ U ∈ univ.filter P, |mass K E t l U|) ≤
      ∑ i ∈ range l, |weight (Fintype.card K) t l i| *
        ((((level K E (t+i)).filter P).card : ℝ) / (level K E (t+i)).card) := by
  calc
    _ ≤ ∑ U ∈ univ.filter P, ∑ i ∈ range l,
        if U ∈ level K E (t+i) then
          |weight (Fintype.card K) t l i|/(level K E (t+i)).card else 0 := by
      apply Finset.sum_le_sum
      intro U _
      unfold mass
      calc
        _ ≤ ∑ i ∈ range l, |if U ∈ level K E (t+i) then
            weight (Fintype.card K) t l i/(level K E (t+i)).card else 0| :=
          Finset.abs_sum_le_sum_abs _ _
        _ = _ := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases hu : U ∈ level K E (t+i)
          · simp only [hu,ite_true,abs_div,
              abs_of_nonneg (show (0 : ℝ) ≤ (level K E (t+i)).card by positivity)]
          · simp [hu]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [layer_sum K E]
      ring

omit [Fintype E] in
private theorem layer_card_pos {s : ℕ} (hs : s ≤ Module.finrank K E) :
    (0 : ℝ) < (level K E s).card := by
  exact_mod_cast Finset.card_pos.mpr (level_nonempty K E hs)

theorem mass_sum (t l : ℕ) (hl : 0 < l) (ht : t+l ≤ Module.finrank K E) :
    (∑ U : Submodule K E, mass K E t l U) = 1 := by
  have hs := mass_sum_filter K E t l (fun _ => True)
  simp only [Finset.filter_true] at hs
  rw [hs]
  calc
    _ = ∑ i ∈ range l, weight (Fintype.card K) t l i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [div_self (ne_of_gt (layer_card_pos K E (by have := Finset.mem_range.mp hi; omega))),mul_one]
    _ = 1 := weight_sum (Nat.succ_le_of_lt (Fintype.one_lt_card (α := K))) t l hl

theorem mass_contains_zero_low (t l : ℕ) (ht : t+l ≤ Module.finrank K E)
    (J : Submodule K E) (hj : 0 < Module.finrank K J) (hjl : Module.finrank K J < l) :
    (∑ U ∈ univ.filter (fun U => J ≤ U), mass K E t l U) = 0 := by
  rw [mass_sum_filter]
  calc
    _ = (∑ i ∈ range l, weight (Fintype.card K) t l i *
          (∏ a ∈ range (Module.finrank K J),
            ((Fintype.card K : ℝ)^(t+i)-(Fintype.card K : ℝ)^a))) /
        (∏ a ∈ range (Module.finrank K J),
          ((Fintype.card K : ℝ)^Module.finrank K E-(Fintype.card K : ℝ)^a)) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i hi
      rw [containment_probability K E (t+i) (by have := Finset.mem_range.mp hi; omega) J]
      ring
    _ = 0 := by
      rw [weight_cancel (Nat.succ_le_of_lt (Fintype.one_lt_card (α := K))) t l hj hjl,zero_div]

theorem mass_contains_zero_high (t l : ℕ) (J : Submodule K E)
    (hj : t+l ≤ Module.finrank K J) :
    (∑ U ∈ univ.filter (fun U => J ≤ U), mass K E t l U) = 0 := by
  rw [mass_sum_filter]
  apply Finset.sum_eq_zero
  intro i hi
  have he : (level K E (t+i)).filter (fun U => J ≤ U) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro U hu
    obtain ⟨hU,hJU⟩ := Finset.mem_filter.mp hu
    have hd := (mem_level K E (t+i) U).mp hU
    have hdim := Submodule.finrank_mono hJU
    have := Finset.mem_range.mp hi
    omega
  simp [he]

end Shadows
