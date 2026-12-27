import Bands.Random

noncomputable section
namespace Bands
open BC Finset
open scoped Classical
variable {q D N L c k : ℕ} (B : Pattern)

private def hubRate (q L : ℕ) (y : B.Y) : ℝ :=
  (2 : ℝ)^L/(q : ℝ)^((B.arity y+(B.nbr y).card)*L)

private lemma prod_hubRate :
    (∏ p : B.Far k, hubRate B q L p.1)=
      (2 : ℝ)^(B.ny*k*L)/(q : ℝ)^(B.demand*k*L) := by
  rw [Fintype.prod_prod_type]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hubRate,
    div_pow, ← pow_mul]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    ← pow_mul, Finset.prod_pow_eq_pow_sum]
  have hn : L*k*Fintype.card B.Y=B.ny*k*L := by ring
  have hd : (∑ y : B.Y, (B.arity y+(B.nbr y).card)*L*k)=B.demand*k*L := by
    simp only [← Finset.sum_mul, Pattern.demand]
    ring
  rw [hn,hd]

theorem query_bound_explicit (hq : 0 < q) (hD : 0 < D)
    {f : B.Near c k → Fin N} {y : B.Far k → Fin N}
    (hf : Function.Injective f) (hy : Function.Injective y)
    {x : Density.Rows q D L N} (hx : regular B x) :
    chance (fun z : Density.Queries q D L N => ∀ p, demand B f x p (z (y p))) ≤
      (2 : ℝ)^(B.ny*k*L)/(q : ℝ)^(B.demand*k*L) := by
  let : Nonempty (Fin q) := ⟨⟨0,hq⟩⟩
  let : Nonempty (Fin D) := ⟨⟨0,hD⟩⟩
  have heq : chance (fun z : Density.Queries q D L N => ∀ p, demand B f x p (z (y p)))=
      ∏ p, chance (demand B f x p) := by
    convert chance_inj hy (demand B f x) using 2
  rw [heq, ← prod_hubRate B]
  refine Finset.prod_le_prod₀ (fun _ _ => chance_nonneg _) ?_
  rintro ⟨v,j⟩ _
  have he := hx v _ (hf.comp (inputs_inj B v j))
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe] at he
  exact he

end Bands
