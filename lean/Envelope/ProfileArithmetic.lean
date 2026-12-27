import Envelope.ProfileDefs

noncomputable section
namespace Envelope
open Finset

lemma mass_mul {ρ : ℝ} {r A B : ℕ} (hB : 0 < B)
    (h : (r:ℝ)+1-ρ = (A:ℝ)/B) : ((r:ℝ)+1-ρ)*(B:ℝ) = A := by
  exact (eq_div_iff (by exact_mod_cast Nat.ne_of_gt hB)).mp h

lemma denom_bounds {ρ : ℝ} {r A B i L : ℕ} (hA : 0 < A) (hB : 0 < B)
    (h : (r:ℝ)+1-ρ = (A:ℝ)/B) :
    ((r:ℝ)+1-ρ)*(denom r A B i L:ℝ) ≤ (r*i+1+L:ℕ) ∧
      (r*i+1+L:ℕ) < ((r:ℝ)+1-ρ)*((denom r A B i L:ℝ)+1) := by
  have h₁ := Nat.div_mul_le_self ((r*i+1+L)*B) A
  have h₂ := Nat.lt_mul_div_succ ((r*i+1+L)*B) hA
  have h₁R : (denom r A B i L:ℝ)*(A:ℝ) ≤ (r*i+1+L:ℕ)*(B:ℝ) := by
    exact_mod_cast h₁
  have h₂R : (r*i+1+L:ℕ)*(B:ℝ) < (A:ℝ)*((denom r A B i L:ℝ)+1) := by
    exact_mod_cast h₂
  have hm := mass_mul hB h
  have hBp : (0:ℝ) < B := by exact_mod_cast hB
  constructor <;> nlinarith

lemma denom_pos {ρ : ℝ} {r A B i L : ℕ} (hr : 2 ≤ r) (hl : (r:ℝ) ≤ ρ)
    (hA : 0 < A) (hB : 0 < B) (h : (r:ℝ)+1-ρ = (A:ℝ)/B) (hi : 1 ≤ i) :
    0 < denom r A B i L := by
  obtain ⟨_,hup⟩ := denom_bounds (i:=i) (L:=L) hA hB h
  have hmass : (r:ℝ)+1-ρ ≤ 1 := by linarith
  have hri : 2 ≤ r*i+1+L := by nlinarith
  have hriR : (2:ℝ) ≤ (r*i+1+L:ℕ) := by exact_mod_cast hri
  have hd : (0:ℝ) ≤ denom r A B i L := Nat.cast_nonneg _
  have hh := mul_le_mul_of_nonneg_right hmass (by linarith : (0:ℝ) ≤ (denom r A B i L:ℝ)+1)
  have : (0:ℝ) < denom r A B i L := by linarith
  exact_mod_cast this

lemma slope_zero_gt {ρ : ℝ} {r A B i : ℕ} (hr : 2 ≤ r)
    (hl : (r:ℝ) ≤ ρ) (_hu : ρ < (r:ℝ)+1) (hA : 0 < A) (hB : 0 < B)
    (h : (r:ℝ)+1-ρ = (A:ℝ)/B) (hi : 1 ≤ i) :
    ρ < slope r A B i 0 := by
  have hd := denom_pos hr hl hA hB h (L:=0) hi
  have hdR : (0:ℝ) < denom r A B i 0 := by exact_mod_cast hd
  obtain ⟨_,hup⟩ := denom_bounds (i:=i) (L:=0) hA hB h
  have hiR : (1:ℝ) ≤ i := by exact_mod_cast hi
  have hr1 : 1 ≤ r := by omega
  have hsub : (((r-1)*i+1+0:ℕ):ℝ) = ((r:ℝ)-1)*i+1 := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hr1]
    norm_num
  have hnat : ((r*i+1+0:ℕ):ℝ) = (r:ℝ)*i+1 := by push_cast; ring
  have hmass : (r:ℝ)+1-ρ ≤ 1 := by linarith
  have hstrict : (((r-1)*i+1+0:ℕ):ℝ) < ((r:ℝ)+1-ρ)*(denom r A B i 0:ℝ) := by
    rw [hnat] at hup
    rw [hsub]
    nlinarith
  unfold slope
  push_cast
  have hfrac : (((r-1)*i+1+0:ℕ):ℝ) / (denom r A B i 0:ℝ) < (r:ℝ)+1-ρ :=
    (div_lt_iff₀ hdR).mpr hstrict
  push_cast at hfrac
  linarith

lemma rho_lt_C {ρ : ℝ} {r A B b : ℕ} (hr : 2 ≤ r)
    (hl : (r:ℝ) ≤ ρ) (hu : ρ < (r:ℝ)+1) (hA : 0 < A) (hB : 0 < B)
    (h : (r:ℝ)+1-ρ = (A:ℝ)/B) (hb : 0 < b) : ρ < C ρ r A B b := by
  exact (slope_zero_gt hr hl hu hA hB h (i:=1) le_rfl).trans_le
    (slope_le_C ρ r A B b le_rfl hb hA)

lemma C_lt {ρ : ℝ} {r A B b : ℕ} (hr : 2 ≤ r)
    (hl : (r:ℝ) ≤ ρ) (hu : ρ < (r:ℝ)+1) (hA : 0 < A) (hB : 0 < B)
    (h : (r:ℝ)+1-ρ = (A:ℝ)/B) : C ρ r A B b < (r:ℝ)+1 := by
  obtain ⟨⟨i,L⟩,hi,he⟩ := Finset.exists_mem_eq_sup' (indices_nonempty b A) (score ρ r A B)
  change C ρ r A B b = score ρ r A B (i,L) at he
  rw [he]
  by_cases hi0 : i = 0
  · simpa [score, hi0] using hu
  · have hm : (i,L) ∈ (Icc 1 b).product (range A) := by
      rcases Finset.mem_insert.mp hi with hh | hh
      · exact (hi0 (congrArg Prod.fst hh)).elim
      · exact hh
    have hi1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hm).1).1
    have hd := denom_pos hr hl hA hB h (L:=L) hi1
    have hdR : (0:ℝ) < denom r A B i L := by exact_mod_cast hd
    have hn : (0:ℝ) < (((r-1)*i+1+L:ℕ):ℝ) := by positivity
    have hp := div_pos hn hdR
    simp only [score, ite_eq_right hi0, slope, Nat.cast_add, Nat.cast_one, Nat.cast_mul]
    push_cast at hp
    linarith

end Envelope
