import Filters.Realize
import Filters.Scale
import Exteriors.Minimal

noncomputable section
namespace Filters
open Module

theorem minimal_counts : Shadows.MinimalCounts := by
  intro d j
  obtain ⟨C,hC,h⟩ := Exteriors.firstKill_card_bound d j
  refine ⟨C,hC,?_⟩
  intro K E A _ _ _ _ _ _ _ ξ H
  apply (h K E A ξ H).trans
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.one_le_of_lt Fintype.card_pos)
    (Nat.add_le_add (Nat.mul_le_mul_right j (Nat.sub_le d 1)) (Nat.choose_le_pow j 2)))

theorem parameters {s : ℝ} {M r : ℕ} (hM : 0 < M) (hs : 1 < s)
    (hp : s * (M:ℝ) < r) :
    ∃ a b v κ : ℕ, 0 < b ∧ b < a ∧ s < (a:ℝ)/b ∧ 0 < v ∧ 0 < κ ∧
      Enough M r a b v κ ∧ ∃ (Ω : Type) (f : Fintype Ω) (_ : Nonempty Ω),
        Nonempty (@Law Ω f b v κ r (level a b r)) := by
  obtain ⟨a,b,hb,hab,hlo,hgap⟩ := slope_fraction hM hs hp
  obtain ⟨u,m,d,Q,_,hm,hwidth,hd,hcert⟩ :=
    Shadows.large_certificates minimal_counts (copies a b r) (4*b*M)
  let S := Q+4*(1+3*M)
  have hS : 0 < S := by unfold S; omega
  have hSw : 4*(1+3*M) ≤ S := Nat.le_add_left _ _
  have hw : 0 < b*S := Nat.mul_pos hb hS
  refine ⟨a*S*m,b*S*m,b*S*u+1,copies a b r,Nat.mul_pos hw hm,
    Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hab hS) hm,?_,
    Nat.succ_pos _,?_,scaled hm hgap hwidth hSw,?_⟩
  · have hs0 : (S:ℝ) ≠ 0 := by positivity
    have hm0 : (m:ℝ) ≠ 0 := by positivity
    simpa only [Nat.cast_mul,mul_div_mul_right _ _ hm0,mul_div_mul_right _ _ hs0] using hlo
  · unfold copies
    positivity
  · let K := GaloisField 2 (b*S)
    let : Fintype K := Fintype.ofFinite K
    have hk : Fintype.card K = 2^(b*S) := by
      rw [← Nat.card_eq_fintype_card]
      exact GaloisField.card 2 _ hw.ne'
    have hq : Q ≤ Fintype.card K := by
      rw [hk]
      have h₀ : Q ≤ S := Nat.le_add_right _ _
      exact (h₀.trans (Nat.le_mul_of_pos_left S hb)).trans Nat.lt_two_pow_self.le
    let E := Fin m → K
    have he : finrank K E = m := by rw [finrank_pi,Fintype.card_fin]
    exact alphabet_exists K E hw hm hk he hd (hcert K E he hq)

end Filters
