import Envelope.ProfileArithmetic

noncomputable section
namespace Envelope

lemma denom_period (r A B i L : ℕ) (hA : 0 < A) :
    denom r A B i L = denom r A B i (L % A) + B*(L/A) := by
  have hnum : (r*i+1+L)*B = (r*i+1+L%A)*B + A*(B*(L/A)) := by
    calc
      _ = (r*i+1+(L%A+A*(L/A)))*B := by rw [Nat.mod_add_div]
      _ = _ := by ring
  unfold denom
  rw [hnum, Nat.add_mul_div_left _ _ hA]

lemma finite_bound {ρ : ℝ} {r A B b e j i : ℕ}
    (hr : 2 ≤ r) (hl : (r:ℝ) ≤ ρ) (hu : ρ < (r:ℝ)+1)
    (hA : 0 < A) (hB : 0 < B) (h : (r:ℝ)+1-ρ = (A:ℝ)/B)
    (hj : 0 < j) (hi : 1 ≤ i) (hib : i ≤ b)
    (hbal : (e:ℝ) ≤ ρ*j) (hcap : e+r*i+1 ≤ (r+1)*j) :
    ((e+i:ℕ):ℝ)/(j:ℝ) ≤ C ρ r A B b := by
  let L := (r+1)*j-(e+r*i+1)
  have hL : e+r*i+1+L = (r+1)*j := Nat.add_sub_of_le hcap
  have hLreal : (e:ℝ)+(r:ℝ)*i+1+(L:ℝ) = ((r:ℝ)+1)*j := by
    exact_mod_cast hL
  have hm := mass_mul hB h
  have hBp : (0:ℝ) < B := by exact_mod_cast hB
  have hprod : (j*A:ℕ) ≤ (r*i+1+L)*B := by
    have hR : (j:ℝ)*(A:ℝ) ≤ (r*i+1+L:ℕ)*(B:ℝ) := by
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right hbal hBp.le]
    exact_mod_cast hR
  have hjD : j ≤ denom r A B i L := (Nat.le_div_iff_mul_le hA).mpr hprod
  rw [denom_period r A B i L hA] at hjD
  have hLmod := Nat.mod_lt L hA
  have hd := denom_pos hr hl hA hB h (L:=L%A) hi
  have hdR : (0:ℝ) < denom r A B i (L%A) := by exact_mod_cast hd
  have hc := slope_le_C ρ r A B b hi hib hLmod
  have hc' : ((r:ℝ)+1-C ρ r A B b)*(denom r A B i (L%A):ℝ) ≤
      (((r-1)*i+1+L%A:ℕ):ℝ) := by
    have hh : (r:ℝ)+1-C ρ r A B b ≤
        (((r-1)*i+1+L%A:ℕ):ℝ)/(denom r A B i (L%A):ℝ) := by
      unfold slope at hc
      rw [Nat.cast_add, Nat.cast_one] at hc
      linarith
    exact (le_div_iff₀ hdR).mp hh
  have hcρ := rho_le_C ρ r A B b
  have hcmul : ((r:ℝ)+1-C ρ r A B b)*(B:ℝ) ≤ A := by nlinarith
  have hcp : 0 ≤ (r:ℝ)+1-C ρ r A B b := (sub_pos.mpr (C_lt hr hl hu hA hB h)).le
  have hjDR : (j:ℝ) ≤ (denom r A B i (L%A):ℝ)+(B:ℝ)*((L/A:ℕ):ℝ) := by exact_mod_cast hjD
  have hjmul := mul_le_mul_of_nonneg_left hjDR hcp
  have htmul := mul_le_mul_of_nonneg_right hcmul (Nat.cast_nonneg (L/A): (0:ℝ) ≤ ((L/A:ℕ):ℝ))
  have hmodR : ((L%A:ℕ):ℝ)+(A:ℝ)*((L/A:ℕ):ℝ) = L := by exact_mod_cast Nat.mod_add_div L A
  have hr1 : 1 ≤ r := by omega
  have hnR : (((r-1)*i+1+L%A:ℕ):ℝ) = ((r:ℝ)-1)*i+1+((L%A:ℕ):ℝ) := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hr1, Nat.cast_one]
  have hjp : (0:ℝ) < j := by exact_mod_cast hj
  apply (div_le_iff₀ hjp).mpr
  push_cast
  nlinarith

lemma denom_ge {ρ : ℝ} {r A B i L : ℕ} (hl : (r:ℝ) ≤ ρ)
    (hA : 0 < A) (hB : 0 < B) (h : (r:ℝ)+1-ρ = (A:ℝ)/B) :
    r*i+1+L ≤ denom r A B i L := by
  obtain ⟨_,hup⟩ := denom_bounds (i:=i) (L:=L) hA hB h
  have hmass : (r:ℝ)+1-ρ ≤ 1 := by linarith
  have hh := mul_le_mul_of_nonneg_right hmass
    (show (0:ℝ) ≤ (denom r A B i L:ℝ)+1 by positivity)
  have hR : (r*i+1+L:ℕ) < (denom r A B i L:ℝ)+1 := by simpa only [one_mul] using hup.trans_le hh
  have hN : r*i+1+L < denom r A B i L+1 := by exact_mod_cast hR
  omega

lemma maximizer {ρ : ℝ} {r A B b : ℕ} (hr : 2 ≤ r)
    (hl : (r:ℝ) ≤ ρ) (hu : ρ < (r:ℝ)+1) (hA : 0 < A) (hB : 0 < B)
    (h : (r:ℝ)+1-ρ = (A:ℝ)/B) (hb : 0 < b) :
    ∃ i L : ℕ, 1 ≤ i ∧ i ≤ b ∧ L < A ∧
      C ρ r A B b = slope r A B i L ∧
      0 < denom r A B i L ∧ r*i+1+L ≤ denom r A B i L ∧
      1-((r:ℝ)+1-ρ) < ((r:ℝ)+1-ρ)*(denom r A B i L:ℝ)-(r:ℝ)*i-L ∧
      ((r:ℝ)+1-ρ)*(denom r A B i L:ℝ)-(r:ℝ)*i-L ≤ 1 := by
  obtain ⟨i,L,hi,hib,hL,he⟩ := exists_maximizer (rho_lt_C hr hl hu hA hB h hb)
  refine ⟨i,L,hi,hib,hL,he,denom_pos hr hl hA hB h hi,denom_ge hl hA hB h,?_⟩
  obtain ⟨hlow,hupp⟩ := denom_bounds (i:=i) (L:=L) hA hB h
  push_cast at hlow hupp
  constructor <;> linarith

end Envelope
