import Envelope.Profile

noncomputable section
namespace Envelope

lemma ceiling_form {ρ : ℝ} {r : ℕ} (hr : 0 < r) :
    Density.ceiling ρ r = (r:ℝ)+1-((r:ℝ)+1-ρ)*((r:ℝ)-1)/r := by
  have hr₀ : (r:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hr
  unfold Density.ceiling Density.hubMass
  field_simp
  ring

lemma C_lower {ρ : ℝ} {r A B b : ℕ} (hr : 2 ≤ r)
    (hl : (r:ℝ) ≤ ρ) (hA : 0 < A) (hB : 0 < B)
    (h : (r:ℝ)+1-ρ=(A:ℝ)/B) (hb : 0 < b) :
    Density.ceiling ρ r-((r:ℝ)+1-ρ)/((r:ℝ)*b) ≤ C ρ r A B b := by
  have hrp : (0:ℝ) < r := by exact_mod_cast (show 0<r by omega)
  have hbp : (0:ℝ) < b := by exact_mod_cast hb
  have hmass : 0 < (r:ℝ)+1-ρ := by rw [h]; positivity
  have hd := denom_pos hr hl hA hB h (i:=b) (L:=0) hb
  have hdR : (0:ℝ) < denom r A B b 0 := by exact_mod_cast hd
  have hceil := ceil_ri_le_denom (i:=b) (L:=0) hl hA hB h
  have hceilR : (⌈(r:ℝ)*b/((r:ℝ)+1-ρ)⌉₊:ℝ) ≤ denom r A B b 0 := by exact_mod_cast hceil
  have hD : (r:ℝ)*b ≤ ((r:ℝ)+1-ρ)*(denom r A B b 0:ℝ) :=
    by nlinarith [(div_le_iff₀ hmass).mp ((Nat.le_ceil _).trans hceilR)]
  have hr1 : 1 ≤ r := by omega
  have hnum : (((r-1)*b+1+0:ℕ):ℝ)=((r:ℝ)-1)*b+1 := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hr1, Nat.cast_one, add_zero]
  have hnp : 0 ≤ ((r:ℝ)-1)*b+1 := by nlinarith
  have hbound : (((r:ℝ)-1)*b+1)/(denom r A B b 0:ℝ) ≤
      (((r:ℝ)+1-ρ)*(((r:ℝ)-1)*b+1))/((r:ℝ)*b) := by
    apply (div_le_div_iff₀ hdR (mul_pos hrp hbp)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hD hnp]
  have heq : Density.ceiling ρ r-((r:ℝ)+1-ρ)/((r:ℝ)*b) =
      (r:ℝ)+1-(((r:ℝ)+1-ρ)*(((r:ℝ)-1)*b+1))/((r:ℝ)*b) := by
    rw [ceiling_form (by omega : 0<r)]
    field_simp
    ring
  apply le_trans ?_ (slope_le_C ρ r A B b hb le_rfl hA)
  rw [heq]
  unfold slope
  rw [hnum, Nat.cast_add, Nat.cast_one]
  linarith

lemma C_upper {ρ : ℝ} {r A B b : ℕ} (hr : 2 ≤ r)
    (hl : (r:ℝ) ≤ ρ) (hu : ρ < (r:ℝ)+1) (hA : 0 < A) (hB : 0 < B)
    (h : (r:ℝ)+1-ρ=(A:ℝ)/B) (hb : 0 < b) :
    C ρ r A B b ≤ Density.ceiling ρ r-((r:ℝ)+1-ρ)/((r:ℝ)*((r:ℝ)*b+1)) := by
  obtain ⟨i,L,hi,hib,_,he⟩ := exists_maximizer (rho_lt_C hr hl hu hA hB h hb)
  have hrp : (0:ℝ) < r := by exact_mod_cast (show 0<r by omega)
  have hr1 : 1 ≤ r := by omega
  have hr1R : (0:ℝ) ≤ (r:ℝ)-1 := by
    have hrR : (1:ℝ) ≤ r := by exact_mod_cast hr1
    linarith
  have hQp : (0:ℝ) < (r:ℝ)*b+1 := by positivity
  have hd := denom_pos hr hl hA hB h (L:=L) hi
  have hdR : (0:ℝ) < denom r A B i L := by exact_mod_cast hd
  obtain ⟨hD,_⟩ := denom_bounds (i:=i) (L:=L) hA hB h
  push_cast at hD
  have hnum : (((r-1)*i+1+L:ℕ):ℝ)=((r:ℝ)-1)*i+1+L := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hr1, Nat.cast_one]
  have hidentity : (Density.ceiling ρ r-slope r A B i L)*(r:ℝ)*(denom r A B i L:ℝ) =
      (r:ℝ)*(((r:ℝ)-1)*i+1+L)-((r:ℝ)+1-ρ)*((r:ℝ)-1)*(denom r A B i L:ℝ) := by
    rw [ceiling_form (by omega : 0<r)]
    unfold slope
    rw [hnum, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  have hx : 1+(L:ℝ) ≤ (Density.ceiling ρ r-slope r A B i L)*(r:ℝ)*(denom r A B i L:ℝ) := by
    rw [hidentity]
    nlinarith [mul_le_mul_of_nonneg_left hD hr1R]
  have hibR : (i:ℝ) ≤ b := by exact_mod_cast hib
  have hK : (r:ℝ)*i+1+L ≤ ((r:ℝ)*b+1)*(1+(L:ℝ)) := by
    nlinarith [mul_le_mul_of_nonneg_left hibR hrp.le,
      mul_nonneg (show (0:ℝ) ≤ r*b by positivity) (show (0:ℝ) ≤ L by positivity)]
  have hxmul := mul_le_mul_of_nonneg_left hx hQp.le
  have hmul : ((r:ℝ)+1-ρ)*(denom r A B i L:ℝ) ≤
      ((Density.ceiling ρ r-slope r A B i L)*(r:ℝ)*((r:ℝ)*b+1))*(denom r A B i L:ℝ) := by
    nlinarith
  have hg := (mul_le_mul_iff_of_pos_right hdR).mp hmul
  have hgdiv : ((r:ℝ)+1-ρ)/((r:ℝ)*((r:ℝ)*b+1)) ≤ Density.ceiling ρ r-slope r A B i L := by
    apply (div_le_iff₀ (mul_pos hrp hQp)).mpr
    nlinarith
  rw [he]
  linarith

lemma C_lt_ceiling {ρ : ℝ} {r A B b : ℕ} (hr : 2 ≤ r)
    (hl : (r:ℝ) ≤ ρ) (hu : ρ < (r:ℝ)+1) (hA : 0 < A) (hB : 0 < B)
    (h : (r:ℝ)+1-ρ=(A:ℝ)/B) (hb : 0 < b) :
    C ρ r A B b < Density.ceiling ρ r := by
  have hc := C_upper hr hl hu hA hB h hb
  have hrp : (0:ℝ) < r := by exact_mod_cast (show 0<r by omega)
  have hp : 0 < ((r:ℝ)+1-ρ)/((r:ℝ)*((r:ℝ)*b+1)) := by
    apply div_pos (by linarith)
    positivity
  linarith

end Envelope
