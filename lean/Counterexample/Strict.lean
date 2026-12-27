import Counterexample.StrictBalance
import Counterexample.StrictEmbedding

namespace BC.Larger
open BalancedTreePowers
variable {c d : ℕ} [NeZero d]

theorem card_roots : (largerTree c d).roots.card = c*(d+1)+4 := by
  have h := (largerTree c d).card_roots_add_card_interior
  rw [card_interior,card_vertices] at h
  nlinarith

theorem density_gt_two (hc : 0<c) : 2<(largerTree c d).density := by
  rw [density]
  have hp := delta_pos (d:=d) hc
  simpa only [delta,lt_add_iff_pos_right] using hp

theorem density_lt_two_add_inv : (largerTree c d).density < 2+1/(d:ℝ) := by
  rw [density,add_lt_add_iff_left]
  have hp : (0:ℝ)<(c:ℝ)*d+3 := by positivity
  have hd : (0:ℝ)<(d:ℝ) := by exact_mod_cast NeZero.pos d
  rw [div_lt_div_iff₀ hp hd]
  nlinarith

theorem density_lt_65_div_32 (hd : 32≤d) : (largerTree c d).density < 65/32 := by
  have hl := @density_lt_two_add_inv c d _
  have hdR : (32:ℝ)≤(d:ℝ) := by exact_mod_cast hd
  have hdP : (0:ℝ)<(d:ℝ) := by exact_mod_cast NeZero.pos d
  have hi : 1/(d:ℝ)≤1/32 := by
    rw [div_le_div_iff₀ hdP (by norm_num : (0:ℝ)<32)]
    linarith
  linarith

theorem density_lt_129_div_64 (hd : 64≤d) : (largerTree c d).density < 129/64 := by
  have hl := @density_lt_two_add_inv c d _
  have hdR : (64:ℝ)≤(d:ℝ) := by exact_mod_cast hd
  have hdP : (0:ℝ)<(d:ℝ) := by exact_mod_cast NeZero.pos d
  have hi : 1/(d:ℝ)≤1/64 := by
    rw [div_le_div_iff₀ hdP (by norm_num : (0:ℝ)<64)]
    linarith
  linarith

theorem density_strictAnti (hc : 0<c) {e : ℕ} [NeZero e] (hde : d<e) :
    (largerTree c e).density < (largerTree c d).density := by
  rw [density,density,add_lt_add_iff_left]
  have hcp : (0:ℝ)<(c:ℝ) := by exact_mod_cast hc
  have hdeR : (d:ℝ)<(e:ℝ) := by exact_mod_cast hde
  have hpd : (0:ℝ)<(c:ℝ)*d+3 := by positivity
  have hpe : (0:ℝ)<(c:ℝ)*e+3 := by positivity
  rw [div_lt_div_iff₀ hpe hpd]
  apply mul_lt_mul_of_pos_left _ hcp
  have hm := mul_lt_mul_of_pos_left hdeR hcp
  linarith

end BC.Larger
