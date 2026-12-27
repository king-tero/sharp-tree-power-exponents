import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

noncomputable section
namespace Shadows
open Finset Polynomial
open scoped Classical

lemma separated_powers {q u v : ℕ} (hq : 2≤q) (huv : u<v) :
    2*(q:ℝ)^u ≤ (q:ℝ)^v := by
  have hq' : (2:ℝ)≤q := by exact_mod_cast hq
  calc
    _ ≤ (q:ℝ)*(q:ℝ)^u := mul_le_mul_of_nonneg_right hq' (by positivity)
    _ = (q:ℝ)^(u+1) := by rw [pow_succ]; ring
    _ ≤ _ := pow_le_pow_right₀ (by linarith : (1:ℝ)≤q) (by omega)

lemma divisor_bound {q u v : ℕ} (hq : 2≤q) (huv : u≠v) :
    |(Lagrange.basisDivisor ((q:ℝ)^u) ((q:ℝ)^v)).eval 1| ≤ 2 := by
  have hq₂ : (2:ℝ)≤q := by exact_mod_cast hq
  have hq' : (1:ℝ)≤q := by exact_mod_cast (show 1≤q by omega)
  have ha : (1:ℝ)≤(q:ℝ)^u := one_le_pow₀ hq'
  have hb : (1:ℝ)≤(q:ℝ)^v := one_le_pow₀ hq'
  have hdiff : (q:ℝ)^v ≤ 2*|(q:ℝ)^u-(q:ℝ)^v| := by
    rcases lt_or_gt_of_ne huv with h|h
    · have he := separated_powers hq h
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have he := separated_powers hq h
      rw [abs_of_nonneg (by linarith)]
      linarith
  have hn : (q:ℝ)^u≠(q:ℝ)^v := by
    intro he
    exact huv ((pow_right_injective₀ (by linarith : (0:ℝ)<q) (by linarith : (q:ℝ)≠1)) he)
  have hd : 0 < |(q:ℝ)^u-(q:ℝ)^v| := abs_pos.mpr (sub_ne_zero.mpr hn)
  simp only [Lagrange.basisDivisor,eval_mul,eval_C,eval_sub,eval_X,
    abs_mul,abs_inv]
  rw [← div_eq_inv_mul]
  apply (div_le_iff₀ hd).mpr
  rw [abs_of_nonpos (by linarith : 1-(q:ℝ)^v≤0)]
  linarith

end Shadows
