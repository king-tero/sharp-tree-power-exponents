import Density.Weights

/-! A rational slope inside the density gap, scaled to pay the fixed costs. -/
noncomputable section
namespace Density

theorem parameters {s : ℝ} {u g r : ℕ} (hs : 1 < s)
    (hp : s * (size u g:ℝ) < (price u g r:ℝ)) :
    ∃ a b w : ℕ, 2 ≤ b ∧ w ≤ b ∧ b < a ∧
      s < (a:ℝ) / b ∧ Enough a b w u g r := by
  have hn : (0:ℝ)<size u g := by unfold size hubs; positivity
  obtain ⟨q,hlo,hhi⟩ := exists_rat_btwn ((lt_div_iff₀ hn).mpr hp)
  have hq : (0:ℝ)<q := (by norm_num : (0:ℝ)<1).trans (hs.trans hlo)
  have hnum : 0≤q.num := (Rat.num_pos.mpr (Rat.cast_pos.mp hq)).le
  let a₀ := q.num.toNat
  let b₀ := q.den
  have hb₀ : 0<b₀ := q.den_pos
  have hb₀r : (0:ℝ)<b₀ := by exact_mod_cast hb₀
  have hnumr : (a₀:ℝ) = (q.num:ℝ) := by
    dsimp [a₀]
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hnum]
  have heq : (q:ℝ) = (a₀:ℝ)/b₀ := by rw [Rat.cast_def, ← hnumr]
  rw [heq] at hlo hhi
  have hab : b₀<a₀ := by
    have hh := (lt_div_iff₀ hb₀r).mp (hs.trans hlo)
    have hh' : (b₀:ℝ)<a₀ := by simpa only [one_mul] using hh
    exact_mod_cast hh'
  have hgap : a₀*size u g+1 ≤ b₀*price u g r := by
    have hh := (div_lt_div_iff₀ hb₀r hn).mp hhi
    have hnat : a₀*size u g < b₀*price u g r := by
      have hh' : (a₀:ℝ)*(size u g:ℝ) < (b₀:ℝ)*(price u g r:ℝ) := by
        simpa only [mul_comm] using hh
      exact_mod_cast hh'
    omega
  let w := a₀*(u+r*hubs u g)+b₀+1
  have hw : a₀*(u+r*hubs u g)+b₀+1 ≤ 2^w := by
    exact (Nat.lt_two_pow_self (n := w)).le
  let C := (w+1)*u+hubs u g
  let M := C*2^w+3+w+2
  have hM : 0<M := by dsimp [M]; omega
  have hMb : M ≤ b₀*M := Nat.le_mul_of_pos_left M hb₀
  have hwide : w+2 ≤ M := by dsimp [M]; omega
  have hmargin : C*2^w+3 ≤ M := by dsimp [M]; omega
  refine ⟨a₀*M,b₀*M,w,?_,?_,?_,?_,?_⟩
  · omega
  · omega
  · exact Nat.mul_lt_mul_of_pos_right hab hM
  · have hMr : (M:ℝ)≠0 := by exact_mod_cast hM.ne'
    simpa only [Nat.cast_mul, mul_div_mul_right _ _ hMr] using hlo
  · unfold Enough
    have hg := Nat.mul_le_mul_right (M*2^w) hgap
    have hw' := Nat.mul_le_mul_right M hw
    dsimp only [C] at hmargin
    linarith only [hg,hw',hmargin]

end Density
