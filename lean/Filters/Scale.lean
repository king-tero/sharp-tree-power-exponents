import Filters.Budget

noncomputable section
namespace Filters

lemma slope_fraction {s : ℝ} {M r : ℕ} (hM : 0 < M) (hs : 1 < s)
    (hp : s * (M:ℝ) < r) :
    ∃ a b : ℕ, 0 < b ∧ b < a ∧ s < (a:ℝ)/b ∧ a*M+1 ≤ b*r := by
  have hMr : 0 < (M:ℝ) := by exact_mod_cast hM
  obtain ⟨q,hlo,hhi⟩ := exists_rat_btwn ((lt_div_iff₀ hMr).mpr hp)
  have hq : (0:ℝ)<q := (by norm_num : (0:ℝ)<1).trans (hs.trans hlo)
  have hnum : 0≤q.num := (Rat.num_pos.mpr (Rat.cast_pos.mp hq)).le
  let a := q.num.toNat
  let b := q.den
  have hb : 0<b := q.den_pos
  have hbr : (0:ℝ)<b := by exact_mod_cast hb
  have hnumr : (a:ℝ) = (q.num:ℝ) := by
    dsimp [a]
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hnum]
  have heq : (q:ℝ) = (a:ℝ)/b := by rw [Rat.cast_def, ← hnumr]
  rw [heq] at hlo hhi
  refine ⟨a,b,hb,?_,hlo,?_⟩
  · exact_mod_cast (one_lt_div hbr).mp (hs.trans hlo)
  · have h := (div_lt_div_iff₀ hbr hMr).mp hhi
    have h' : (a:ℝ)*M < (b:ℝ)*r := by simpa only [mul_comm] using h
    exact Nat.succ_le_of_lt (by exact_mod_cast h')

def copies (a b r : ℕ) := 2*((a+1)*r+b+2)

lemma scaled {a b r M u m S : ℕ} (hm : 0 < m) (hgap : a*M+1 ≤ b*r)
    (hwidth : u*(4*b*M) ≤ m) (hw : 4*(1+3*M) ≤ S) :
    Enough M r (a*S*m) (b*S*m) (b*S*u+1) (copies a b r) := by
  have hS : 0 < S := by omega
  have hSm := Nat.mul_pos hS hm
  have h₁ : (a*S*m+1)*r+b*S*m+2 ≤ ((a+1)*r+b+2)*(S*m) := by
    linarith only [Nat.le_mul_of_pos_right (r+2) hSm]
  have h₂ : 2*((a*S*m+1)*M+1+(b*S*u+1+1)*M) + S*m ≤ 2*(b*S*m)*r := by
    have hx := Nat.mul_le_mul_right (S*m) hgap
    have hy := Nat.mul_le_mul_right S hwidth
    have hz := hw.trans (Nat.le_mul_of_pos_right S hm)
    linarith only [hx,hy,hz]
  unfold Enough copies
  linarith only [h₁,Nat.mul_le_mul_left ((a+1)*r+b+2) h₂]

end Filters

