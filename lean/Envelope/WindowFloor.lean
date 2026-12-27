import Envelope.WindowDefs

noncomputable section
namespace Envelope

lemma A_le_B {ρ : ℝ} {r A B : ℕ} (hl : (r:ℝ)  ≤  ρ) (hB : 0<B)
    (h : (r:ℝ)+1-ρ=(A:ℝ)/B) : A ≤ B := by
  have hm := mass_mul hB h
  have hR : (A:ℝ)  ≤  B := by nlinarith [show (0:ℝ)  ≤  B from Nat.cast_nonneg B]
  exact_mod_cast hR

lemma denom_step (r A B i L : ℕ) (hA : 0<A) :
    denom r A B i (L+r)  ≤  denom r A B i L+(r*B/A)+1 := by
  have he : (r*i+1+(L+r))*B = (r*i+1+L)*B+r*B := by ring
  unfold denom
  rw [he,Nat.add_div hA]
  split_ifs <;> omega

lemma base_ratio {ρ : ℝ} {r A B i : ℕ} (hr : 2 ≤ r) (hl : (r:ℝ)  ≤  ρ)
    (hA : 0<A) (hB : 0<B) (h : (r:ℝ)+1-ρ=(A:ℝ)/B) (hi : 1 ≤ i) :
    (((r-1)*i+1+0:ℕ):ℝ)/(denom r A B i 0:ℝ)  ≤  (r:ℝ)/((r*B/A:ℕ)+1:ℝ) := by
  let F := r*B/A
  have hAB := A_le_B hl hB h
  have hF : r ≤ F := (Nat.le_div_iff_mul_le hA).mpr (Nat.mul_le_mul_left r hAB)
  have hFmul := Nat.div_mul_le_self (r*B) A
  have hJ : i*F+1  ≤  denom r A B i 0 := by
    apply (Nat.le_div_iff_mul_le hA).mpr
    have hm := Nat.mul_le_mul_left i hFmul
    dsimp [F]
    nlinarith
  have hd := denom_pos hr hl hA hB h (L:=0) hi
  have hdR : (0:ℝ) < denom r A B i 0 := by exact_mod_cast hd
  have hFp : (0:ℝ) < (F:ℝ)+1 := by positivity
  have hJR : (i:ℝ)*(F:ℝ)+1  ≤  denom r A B i 0 := by exact_mod_cast hJ
  have hFR : (r:ℝ)  ≤  F := by exact_mod_cast hF
  have hiR : (1:ℝ)  ≤  i := by exact_mod_cast hi
  have hrR : (2:ℝ)  ≤  r := by exact_mod_cast hr
  have hr1 : 1 ≤ r := by omega
  have hn : (((r-1)*i+1+0:ℕ):ℝ)=((r:ℝ)-1)*i+1 := by
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hr1,Nat.cast_one,add_zero]
  change _  ≤  (r:ℝ)/((F:ℝ)+1)
  apply (div_le_div_iff₀ hdR hFp).mpr
  rw [hn]
  nlinarith [mul_nonneg (show (0:ℝ)  ≤  (i:ℝ)-1 by linarith)
    (show (0:ℝ)  ≤  (F:ℝ)-(r:ℝ)+1 by linarith),
    mul_le_mul_of_nonneg_left hJR (show (0:ℝ)  ≤  r by positivity)]

lemma slope_le_iff {r A B i L : ℕ} {Z : ℝ} (hd : 0<denom r A B i L) :
    slope r A B i L  ≤  Z ↔
      ((r:ℝ)+1-Z)*(denom r A B i L:ℝ)  ≤  (((r-1)*i+1+L:ℕ):ℝ) := by
  have hdR : (0:ℝ) < denom r A B i L := by exact_mod_cast hd
  unfold slope
  rw [Nat.cast_add,Nat.cast_one]
  constructor
  · intro hs
    apply (le_div_iff₀ hdR).mp
    linarith
  · intro hs
    have hh := (le_div_iff₀ hdR).mpr hs
    linarith

lemma slope_step_bound {ρ Z : ℝ} {r A B i L : ℕ} (hr : 2 ≤ r) (hl : (r:ℝ)  ≤  ρ)
    (hA : 0<A) (hB : 0<B) (h : (r:ℝ)+1-ρ=(A:ℝ)/B) (hi : 1 ≤ i)
    (hL : slope r A B i L  ≤  Z) (h₀ : slope r A B i 0  ≤  Z) :
    slope r A B i (L+r)  ≤  Z := by
  have hd := denom_pos hr hl hA hB h (L:=L) hi
  have hd₀ := denom_pos hr hl hA hB h (L:=0) hi
  have hd' := denom_pos hr hl hA hB h (L:=L+r) hi
  have hbound := (slope_le_iff hd).mp hL
  have hbase := (slope_le_iff hd₀).mp h₀
  have hd₀R : (0:ℝ) < denom r A B i 0 := by exact_mod_cast hd₀
  have hFp : (0:ℝ) < ((r*B/A:ℕ):ℝ)+1 := by positivity
  have hrati := base_ratio hr hl hA hB h hi
  have hg : (r:ℝ)+1-Z  ≤  (r:ℝ)/(((r*B/A:ℕ):ℝ)+1) :=
    ((le_div_iff₀ hd₀R).mpr hbase).trans hrati
  have hg' := (le_div_iff₀ hFp).mp hg
  have hstepR : (denom r A B i (L+r):ℝ)  ≤ 
      (denom r A B i L:ℝ)+((r*B/A:ℕ):ℝ)+1 := by exact_mod_cast denom_step r A B i L hA
  have hn : (((r-1)*i+1+(L+r):ℕ):ℝ) = (((r-1)*i+1+L:ℕ):ℝ)+(r:ℝ) := by
    exact_mod_cast (show (r-1)*i+1+(L+r)=((r-1)*i+1+L)+r by omega)
  apply (slope_le_iff hd').mpr
  by_cases hsign : 0  ≤  (r:ℝ)+1-Z
  · have hm := mul_le_mul_of_nonneg_left hstepR hsign
    nlinarith
  · have hm := mul_nonpos_of_nonpos_of_nonneg (le_of_lt (lt_of_not_ge hsign))
      (Nat.cast_nonneg (denom r A B i (L+r)) : (0:ℝ)  ≤  denom r A B i (L+r))
    have hn0 : (0:ℝ)  ≤  (((r-1)*i+1+(L+r):ℕ):ℝ) := Nat.cast_nonneg _
    linarith

lemma all_slope_le_Window {ρ : ℝ} {r A B b i : ℕ} (hr : 2 ≤ r) (hl : (r:ℝ)  ≤  ρ)
    (hA : 0<A) (hB : 0<B) (h : (r:ℝ)+1-ρ=(A:ℝ)/B) (hi : 1 ≤ i) (hib : i ≤ b)
    (L : ℕ) : slope r A B i L  ≤  Window ρ r b := by
  induction L using Nat.strong_induction_on with
  | h L ih =>
    by_cases hL : L<r
    · exact slope_le_Window hA hB h hi hib hL
    · have hrp : 0<r := by omega
      have hsub : L-r<L := by omega
      have hsum : L-r+r=L := by omega
      have hstep := slope_step_bound hr hl hA hB h hi (ih (L-r) hsub)
        (slope_le_Window hA hB h hi hib hrp)
      simpa only [hsum] using hstep

end Envelope
