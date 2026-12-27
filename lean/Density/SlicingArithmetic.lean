import Density.Basic
import Mathlib.Tactic

noncomputable section
open Finset
namespace Density.Slicing

theorem mix_power {a x y : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hy : 0 ≤ y) (hxy : y ≤ x) (n : ℕ) :
    a^n * x^n + (1-a^n)*y^n ≤ (a*x+(1-a)*y)^n := by
  have hx : 0 ≤ x := hy.trans hxy
  have hm : 0 ≤ a*x+(1-a)*y := by positivity
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hap : a^n ≤ 1 := pow_le_one₀ ha0 ha1
    have hp : y^n ≤ x^n := pow_le_pow_left₀ hy hxy n
    have h1 : 0 ≤ (1-a)*a^n*y*(x^n-y^n) := by positivity
    have h2 : 0 ≤ a*(1-a^n)*y^n*(x-y) := by positivity
    calc
      a^(n+1)*x^(n+1)+(1-a^(n+1))*y^(n+1)
          ≤ (a*x+(1-a)*y)*(a^n*x^n+(1-a^n)*y^n) := by
            simp only [pow_succ]
            nlinarith
      _ ≤ (a*x+(1-a)*y)*(a*x+(1-a)*y)^n := mul_le_mul_of_nonneg_left ih hm
      _ = (a*x+(1-a)*y)^(n+1) := by rw [pow_succ]; ring

theorem coefficient (n : ℕ) (hn : 2 ≤ n) :
    1 / (2*(n:ℝ)) ≤ (1-1/(2*(n:ℝ)))^(2*n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : -2 ≤ -(1/(2*(n:ℝ))) := by
    have hd : 1/(2*(n:ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith
  have h := one_add_mul_le_pow hx n
  have hh : (1/2 : ℝ) ≤ (1-1/(2*(n:ℝ)))^n := by
    convert h using 1
    field_simp
    ring
  have hs : (1/4 : ℝ) ≤ (1-1/(2*(n:ℝ)))^(2*n) := by
    rw [mul_comm (2:ℕ) n, pow_mul]
    nlinarith [sq_nonneg ((1-1/(2*(n:ℝ)))^n - 1/2)]
  have hsmall : 1/(2*(n:ℝ)) ≤ (1/4 : ℝ) := by
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    linarith
  exact hsmall.trans hs

theorem dyadic_coefficient {b : ℕ} (hb : 2 ≤ b) :
    1 / ((2:ℝ)^b) ≤ (1 - 1/((2:ℝ)^b))^(2^b) := by
  have he : 2^b = 2*(2^(b-1)) := by
    calc
      2^b = 2^((b-1)+1) := congrArg (fun n : ℕ => 2^n) (by omega)
      _ = 2*(2^(b-1)) := by rw [pow_succ, Nat.mul_comm]
  have hn : 2 ≤ 2^(b-1) := by
    calc
      2 = 2^1 := by norm_num
      _ ≤ 2^(b-1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hcast : (2:ℝ)^b = 2*((2^(b-1):ℕ):ℝ) := by exact_mod_cast he
  rw [hcast, he]
  exact coefficient _ hn

theorem slice_scalar {b : ℕ} (hb : 2 ≤ b) {x y : ℝ}
    (hy : 0 ≤ y) (hxy : y ≤ x) :
    (x^(2^b) + (((2:ℝ)^b)-1)*y^(2^b))/((2:ℝ)^b) ≤
      (((((2:ℝ)^b)-1)*x+y)/((2:ℝ)^b))^(2^b) := by
  let q : ℝ := (2:ℝ)^b
  have hq : 0 < q := by positivity
  have hq1 : 1 ≤ q := one_le_pow₀ (by norm_num)
  let a : ℝ := 1 - 1/q
  have ha0 : 0 ≤ a := by dsimp [a]; exact sub_nonneg.mpr ((div_le_one hq).mpr hq1)
  have ha1 : a ≤ 1 := by
    have hh : 0 ≤ 1/q := by positivity
    dsimp [a]
    linarith
  have hp := mix_power ha0 ha1 hy hxy (2^b)
  have hc : 1/q ≤ a^(2^b) := dyadic_coefficient hb
  have hpow : y^(2^b) ≤ x^(2^b) := pow_le_pow_left₀ hy hxy _
  have hc' : 1 ≤ a^(2^b)*q := (div_le_iff₀ hq).mp hc
  have hh : 0 ≤ (a^(2^b)*q-1)*(x^(2^b)-y^(2^b)) :=
    mul_nonneg (sub_nonneg.mpr hc') (sub_nonneg.mpr hpow)
  have he : a*x+(1-a)*y = ((q-1)*x+y)/q := by dsimp [a]; field_simp; ring
  change (x^(2^b)+(q-1)*y^(2^b))/q ≤ (((q-1)*x+y)/q)^(2^b)
  rw [← he]
  apply le_trans _ hp
  apply (div_le_iff₀ hq).mpr
  nlinarith [hh]

theorem geometric_gap {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (n : ℕ) :
    (n:ℝ)*(1-a)*a^n ≤ 1-a^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hm := mul_le_mul_of_nonneg_left ih ha0
    have hp : a^(n+1) ≤ 1 := pow_le_one₀ ha0 ha1
    have hh : 0 ≤ (1-a)*(1-a^(n+1)) := mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hp)
    rw [Nat.cast_succ, pow_succ]
    rw [pow_succ] at hh
    nlinarith

theorem monomial_bound {n : ℕ} (hn : 0 < n) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (1-y)^n*y ≤ 1/(n:ℝ) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have h := geometric_gap (sub_nonneg.mpr hy1) (by linarith : 1-y ≤ 1) n
  have hp : 0 ≤ (1-y)^n := pow_nonneg (sub_nonneg.mpr hy1) _
  apply (le_div_iff₀ hn0).mpr
  nlinarith

theorem scalar_from_slice {b w : ℕ} (hw : w ≤ b) {x y : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hs : x ≤ (1-y)^(2^b)) :
    x*y^(2^w) ≤ ((2:ℝ)^w/(2:ℝ)^b)^(2^w) := by
  have he : 2^b = 2^(b-w)*2^w := by
    rw [← pow_add, Nat.sub_add_cancel hw]
  have hr : (2:ℝ)^b = (2:ℝ)^(b-w)*(2:ℝ)^w := by
    rw [← pow_add, Nat.sub_add_cancel hw]
  have hn : 0 < 2^(b-w) := by positivity
  have hm := monomial_bound hn hy0 hy1
  have hquot : 1/((2^(b-w):ℕ):ℝ) = (2:ℝ)^w/(2:ℝ)^b := by
    rw [Nat.cast_pow, Nat.cast_ofNat, hr]
    field_simp
  calc
    x*y^(2^w) ≤ (1-y)^(2^b)*y^(2^w) := mul_le_mul_of_nonneg_right hs (pow_nonneg hy0 _)
    _ = ((1-y)^(2^(b-w))*y)^(2^w) := by rw [he, pow_mul, mul_pow]
    _ ≤ (1/((2^(b-w):ℕ):ℝ))^(2^w) :=
      pow_le_pow_left₀ (mul_nonneg (pow_nonneg (sub_nonneg.mpr hy1) _) hy0) hm _
    _ = _ := by rw [hquot]

end Density.Slicing
