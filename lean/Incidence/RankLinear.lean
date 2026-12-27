import Incidence.RankBasic

noncomputable section
namespace Incidence
open Module
open scoped Classical

variable {K V W : Type} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Fintype V]
    [AddCommGroup W] [Module K W]

private theorem card_ker_mul_card_range (L : V →ₗ[K] W) :
    Fintype.card (LinearMap.ker L) * Fintype.card (LinearMap.range L) = Fintype.card V := by
  let : Module.Finite K V := Module.Finite.of_finite
  rw [Module.card_eq_pow_finrank (K := K) (V := LinearMap.ker L),
    Module.card_eq_pow_finrank (K := K) (V := LinearMap.range L),
    Module.card_eq_pow_finrank (K := K) (V := V), ← pow_add]
  congr 1
  have := L.finrank_range_add_finrank_ker
  omega

theorem linear_fibre_prob (L : V →ₗ[K] W) (v : V) :
    uniformProb (fun x => L x = L v) = 1 / (Fintype.card (LinearMap.range L) : ℝ) := by
  have hc : (Finset.univ.filter (fun x => L x = L v)).card =
      Fintype.card (LinearMap.ker L) := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr (L.toAddMonoidHom.fiberEquivKer v)
  have hk : (0 : ℝ) < Fintype.card (LinearMap.ker L) := by exact_mod_cast Fintype.card_pos
  have hr : (0 : ℝ) < Fintype.card (LinearMap.range L) := by exact_mod_cast Fintype.card_pos
  have hm : (Fintype.card (LinearMap.ker L) : ℝ) * Fintype.card (LinearMap.range L) =
      Fintype.card V := by exact_mod_cast card_ker_mul_card_range L
  rw [uniformProb, hc, ← hm]
  field_simp

theorem linear_fibre_prob_of_surjective [Fintype W] (L : V →ₗ[K] W)
    (hL : Function.Surjective L) (w : W) :
    uniformProb (fun x => L x = w) = 1 / (Fintype.card W : ℝ) := by
  obtain ⟨v, rfl⟩ := hL w
  rw [linear_fibre_prob]
  have hc : Fintype.card (LinearMap.range L) = Fintype.card W := by
    apply Fintype.card_congr
    exact Equiv.ofBijective (fun z : LinearMap.range L => (z : W))
      ⟨Subtype.val_injective, fun w => ⟨⟨w, hL w⟩, rfl⟩⟩
  rw [hc]

theorem linear_fibre_prob_le_rank (L : V →ₗ[K] W) {D : ℕ}
    (hD : D ≤ finrank K (LinearMap.range L)) (w : W) :
    uniformProb (fun x => L x = w) ≤ 1 / (Fintype.card K : ℝ)^D := by
  by_cases hw : w ∈ Set.range L
  · obtain ⟨v, rfl⟩ := hw
    rw [linear_fibre_prob, Module.card_eq_pow_finrank (K := K) (V := LinearMap.range L), Nat.cast_pow]
    apply one_div_le_one_div_of_le
    · positivity
    · exact pow_le_pow_right₀ (by exact_mod_cast Fintype.one_lt_card.le) hD
  · have hp : (fun x => L x = w) = (fun _ => False) := by
      funext x
      exact propext ⟨fun h => hw ⟨x, h⟩, False.elim⟩
    rw [hp, uniformProb_false]
    positivity

end Incidence
