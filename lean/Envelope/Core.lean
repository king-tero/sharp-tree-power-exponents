import Caterpillar.Price

noncomputable section
namespace Envelope
open Density

variable {ρ : ℝ} {r A B b : ℕ}

lemma rational_of_mass (hr : 2 ≤ r) (hl : (r:ℝ) ≤ ρ)
    (hB : 0 < B) (h : (r:ℝ)+1-ρ = (A:ℝ)/B) : RationalDensity ρ := by
  have hrR : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hB' : (0:ℝ) < B := Nat.cast_pos.mpr hB
  have he := (eq_div_iff hB'.ne').mp h
  have hle : A ≤ (r+1)*B := by
    have hp : (A:ℝ) ≤ ((r:ℝ)+1)*B := by
      linarith only [he,mul_nonneg (show 0 ≤ ρ by linarith) hB'.le]
    exact_mod_cast hp
  refine ⟨(r+1)*B-A,B,hB,?_⟩
  rw [Nat.cast_sub hle,Nat.cast_mul,Nat.cast_add,Nat.cast_one,eq_div_iff hB'.ne']
  linarith only [he]

lemma mass_of_rational (hq : RationalDensity ρ) (hu : ρ < (r:ℝ)+1) :
    ∃ A B : ℕ, 0 < A ∧ 0 < B ∧ (r:ℝ)+1-ρ = (A:ℝ)/B := by
  obtain ⟨p,d,hd,rfl⟩ := hq
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have hp : p < (r+1)*d := by exact_mod_cast (div_lt_iff₀ hd').mp hu
  refine ⟨(r+1)*d-p,d,Nat.sub_pos_of_lt hp,hd,?_⟩
  rw [Nat.cast_sub hp.le,Nat.cast_mul,Nat.cast_add,Nat.cast_one,sub_div,
    mul_div_cancel_right₀ _ hd'.ne']

lemma positive_core (hr : 2 ≤ r) (hl : (r:ℝ) ≤ ρ) (hu : ρ < (r:ℝ)+1)
    (hA : 0 < A) (hB : 0 < B) (h : (r:ℝ)+1-ρ = (A:ℝ)/B) (hb : 0 < b) :
    ∃ P : Caterpillar.Body ρ, P.bare ≤ b ∧ 0 < P.weight ∧
      (P.pattern.price:ℝ)/P.pattern.size = C ρ r A B b := by
  obtain ⟨i,L,hi,hib,_,he,_,_,hw⟩ := maximizer hr hl hu hA hB h hb
  obtain ⟨P,hsize,hbare,hweight⟩ := Caterpillar.core_exists hr hl hu hi hw
  refine ⟨P,hbare.le.trans hib,by linarith only [hl,hw.1,hweight],?_⟩
  rw [he]
  exact P.target hr hsize hbare (by rw [hsize,hweight])

end Envelope

