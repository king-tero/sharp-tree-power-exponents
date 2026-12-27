import Shadows.Projection
import Mathlib.FieldTheory.Finiteness

noncomputable section
namespace Shadows
open Finset Module
open scoped Classical
attribute [local instance] Fintype.ofFinite

variable {K E : Type} [Field K] [Fintype K] [AddCommGroup E] [Module K E] [Fintype E]

lemma dual_card_eq : Nat.card (Module.Dual K E)=Nat.card E := by
  let : FiniteDimensional K E := Module.Finite.of_finite
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := K) (V := Module.Dual K E),
    Module.card_eq_pow_finrank (K := K) (V := E)]
  rw [Subspace.dual_finrank_eq]

lemma ann_card_pow (H : Submodule K E) :
    Nat.card H.dualAnnihilator=Fintype.card K^(finrank K E-finrank K H) := by
  let : FiniteDimensional K E := Module.Finite.of_finite
  have he := Subspace.finrank_add_finrank_dualAnnihilator_eq H
  have hd : finrank K H.dualAnnihilator=finrank K E-finrank K H := by omega
  rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K := K),hd]

lemma colour_fibre_card (H : Submodule K E) (S : Finset (Module.Dual K E))
    (hS : ∀ a∈S,∀ b∈S,a-b∈H.dualAnnihilator) : S.card≤Nat.card H.dualAnnihilator := by
  by_cases hs : S.Nonempty
  · obtain ⟨a,ha⟩ := hs
    let f : S → H.dualAnnihilator := fun b => ⟨b-a,hS b b.property a ha⟩
    have hf : Function.Injective f := by
      intro b c he
      apply Subtype.ext
      have hh := congrArg Subtype.val he
      change (b.val-a)=(c.val-a) at hh
      exact sub_left_injective hh
    have hc := Fintype.card_le_of_injective f hf
    simpa only [Fintype.card_coe,Nat.card_eq_fintype_card] using hc
  · have he : S=∅ := not_nonempty_iff_eq_empty.mp hs
    simp only [he,card_empty,Nat.zero_le]

variable {X : Type} [Fintype X]

def colourFibre (A : Finset (X × Module.Dual K E)) (x : X) : Finset (Module.Dual K E) :=
  univ.filter (fun a => (x,a)∈A)

lemma product_mean {Y : Type} [Fintype Y] (f : X × Y → ℝ) :
    mean f=mean (fun x => mean (fun y => f (x,y))) := by
  simp only [mean,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,← sum_div,div_div]
  rw [mul_comm]

lemma measure_fibres (A : Finset (X × Module.Dual K E)) :
    uniformMeasure A=mean (fun x => uniformMeasure (colourFibre A x)) := by
  rw [← mean_oneOn,product_mean]
  congr 1
  funext x
  have he : (fun a : Module.Dual K E => oneOn A (x,a))=oneOn (colourFibre A x) := by
    funext a
    simp [oneOn,colourFibre]
  rw [he,mean_oneOn]

lemma uniformMeasure_nonneg {Y : Type} [Fintype Y] (A : Finset Y) : 0≤uniformMeasure A := by
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma uniformMeasure_le_one {Y : Type} [Fintype Y] [Nonempty Y] (A : Finset Y) :
    uniformMeasure A≤1 := by
  unfold uniformMeasure
  apply (div_le_one (by exact_mod_cast Fintype.card_pos)).mpr
  exact_mod_cast (card_le_card (subset_univ A))

lemma measure_project (A : Finset (X × Module.Dual K E)) :
    uniformMeasure A≤uniformMeasure (A.image Prod.fst) := by
  have hs : A⊆(A.image Prod.fst)×ˢ(univ : Finset (Module.Dual K E)) := by
    intro a ha
    exact mem_product.mpr ⟨mem_image.mpr ⟨a,ha,rfl⟩,mem_univ _⟩
  have hc := card_le_card hs
  rw [card_product,card_univ] at hc
  unfold uniformMeasure
  rw [Fintype.card_prod,Nat.cast_mul]
  have hd : (0:ℝ)<Fintype.card (Module.Dual K E) := by exact_mod_cast Fintype.card_pos
  by_cases hx : Nonempty X
  · let := hx
    have hn : (0:ℝ)<Fintype.card X := by exact_mod_cast Fintype.card_pos
    apply (div_le_div_iff₀ (mul_pos hn hd) hn).mpr
    have hc' : (A.card:ℝ)≤((A.image Prod.fst).card:ℝ)*Fintype.card (Module.Dual K E) := by exact_mod_cast hc
    nlinarith only [mul_le_mul_of_nonneg_right hc' hn.le]
  · have he : Fintype.card X=0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hx)
    simp only [he,Nat.cast_zero,zero_mul,div_zero,le_refl]

end Shadows
