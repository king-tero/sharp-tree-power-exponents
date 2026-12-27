import Shadows.WeightsBasic

noncomputable section
open Finset
open scoped Classical
namespace Shadows
variable (K E : Type) [Field K] [Fintype K] [Fintype E] [AddCommGroup E] [Module K E]
  [FiniteDimensional K E]
attribute [local instance] Fintype.ofFinite

omit [Fintype E] in
private theorem contains_level_le (s : ℕ) (hs : s ≤ Module.finrank K E)
    (J : Submodule K E) :
    (((level K E s).filter (fun U => J ≤ U)).card : ℝ) / (level K E s).card ≤
      (2 : ℝ)^Module.finrank K J /
        (Fintype.card K : ℝ)^((Module.finrank K E-s)*Module.finrank K J) := by
  by_cases hj : Module.finrank K J ≤ s
  · obtain ⟨U,hU⟩ := level_nonempty K E hs
    have hd : Module.finrank K U = s := (mem_level K E s U).mp hU
    have he := inside_probability_le K E (Module.finrank K J) J.finrank_le U
    rw [inside_probability K E (Module.finrank K J) J.finrank_le U (by omega),hd] at he
    rw [containment_probability K E s hs J]
    exact he
  · have he : (level K E s).filter (fun U => J ≤ U) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro U hu
      obtain ⟨hU,hJU⟩ := Finset.mem_filter.mp hu
      have hd := (mem_level K E s U).mp hU
      have hdim := Submodule.finrank_mono hJU
      omega
    simp only [he,Finset.card_empty,Nat.cast_zero,zero_div]
    positivity

private theorem quotient_mono (q : ℝ) (hq : 1 ≤ q) {a b c d : ℕ}
    (hab : a ≤ b) (hcd : c ≤ d) :
    (2 : ℝ)^a/q^d ≤ (2 : ℝ)^b/q^c := by
  have hq0 : 0 < q := by linarith
  calc
    _ ≤ (2 : ℝ)^b/q^d :=
      div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hab) (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ hq hcd)

private theorem weighted_sum_le {q : ℕ} (hq : 2 ≤ q) (t l : ℕ)
    (a : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B) (ha : ∀ i ∈ range l, a i ≤ B) :
    (∑ i ∈ range l, |weight q t l i| * a i) ≤ (l : ℝ)*2^l*B := by
  calc
    _ ≤ ∑ i ∈ range l, |weight q t l i| * B :=
      Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (ha i hi) (abs_nonneg _))
    _ = (∑ i ∈ range l, |weight q t l i|) * B := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (weight_sum_abs hq t l) hB

theorem mass_contains_abs_le (t l : ℕ) (ht : t+l ≤ Module.finrank K E)
    (J : Submodule K E) :
    |∑ U ∈ univ.filter (fun U => J ≤ U), mass K E t l U| ≤
      ((l : ℝ)*2^l*2^(t+l)) /
        (Fintype.card K : ℝ)^((Module.finrank K E-(t+l))*Module.finrank K J) := by
  have hq : (1 : ℝ) ≤ Fintype.card K := by
    exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := K))
  by_cases hj : Module.finrank K J ≤ t+l
  · calc
      _ ≤ ∑ U ∈ univ.filter (fun U => J ≤ U), |mass K E t l U| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ range l, |weight (Fintype.card K) t l i| *
          ((((level K E (t+i)).filter (fun U => J ≤ U)).card : ℝ) /
            (level K E (t+i)).card) := mass_abs_sum_filter_le K E t l _
      _ ≤ (l : ℝ)*2^l*((2 : ℝ)^(t+l) /
          (Fintype.card K : ℝ)^((Module.finrank K E-(t+l))*Module.finrank K J)) := by
        apply weighted_sum_le (Nat.succ_le_of_lt (Fintype.one_lt_card (α := K))) t l _ _
          (by positivity)
        intro i hi
        have hi' : i < l := Finset.mem_range.mp hi
        calc
          _ ≤ (2 : ℝ)^Module.finrank K J /
              (Fintype.card K : ℝ)^((Module.finrank K E-(t+i))*Module.finrank K J) :=
            contains_level_le K E (t+i) (by omega) J
          _ ≤ _ := quotient_mono _ hq hj
            (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left (by omega : t+i ≤ t+l) _))
      _ = _ := by ring
  · rw [mass_contains_zero_high K E t l J (by omega),abs_zero]
    positivity

theorem mass_inside_abs_le (t l : ℕ) (ht : t+l ≤ Module.finrank K E)
    (H : Submodule K E) :
    (∑ U ∈ univ.filter (fun U => U ≤ H), |mass K E t l U|) ≤
      ((l : ℝ)*2^l*2^(t+l)) /
        (Fintype.card K : ℝ)^((Module.finrank K E-Module.finrank K H)*t) := by
  have hq : (1 : ℝ) ≤ Fintype.card K := by
    exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := K))
  calc
    _ ≤ ∑ i ∈ range l, |weight (Fintype.card K) t l i| *
        ((((level K E (t+i)).filter (fun U => U ≤ H)).card : ℝ) /
          (level K E (t+i)).card) := mass_abs_sum_filter_le K E t l _
    _ ≤ (l : ℝ)*2^l*((2 : ℝ)^(t+l) /
        (Fintype.card K : ℝ)^((Module.finrank K E-Module.finrank K H)*t)) := by
      apply weighted_sum_le (Nat.succ_le_of_lt (Fintype.one_lt_card (α := K))) t l _ _
        (by positivity)
      intro i hi
      have hi' : i < l := Finset.mem_range.mp hi
      calc
        _ ≤ (2 : ℝ)^(t+i) /
            (Fintype.card K : ℝ)^((Module.finrank K E-Module.finrank K H)*(t+i)) :=
          inside_probability_le K E (t+i) (by omega) H
        _ ≤ _ := quotient_mono _ hq (by omega)
          (Nat.mul_le_mul_left _ (by omega : t ≤ t+i))
    _ = _ := by ring


theorem mass_sum_abs_le (t l : ℕ) (ht : t+l ≤ Module.finrank K E) :
    (∑ U : Submodule K E, |mass K E t l U|) ≤ (l : ℝ)*2^l := by
  have hs := mass_abs_sum_filter_le K E t l (fun _ => True)
  simp only [Finset.filter_true] at hs
  calc
    _ ≤ ∑ i ∈ range l, |weight (Fintype.card K) t l i| *
        (((level K E (t+i)).card : ℝ)/(level K E (t+i)).card) := hs
    _ = ∑ i ∈ range l, |weight (Fintype.card K) t l i| := by
      apply Finset.sum_congr rfl
      intro i hi
      have hd : (0 : ℝ) < (level K E (t+i)).card := by
        exact_mod_cast Finset.card_pos.mpr
          (level_nonempty K E (by have := Finset.mem_range.mp hi; omega))
      rw [div_self (ne_of_gt hd),mul_one]
    _ ≤ _ := weight_sum_abs (Nat.succ_le_of_lt (Fintype.one_lt_card (α := K))) t l

end Shadows
