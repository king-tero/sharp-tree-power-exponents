import Filters.Alphabet

/-! Make the union bounds for the two exceptional events uniform in word length. -/
noncomputable section
namespace Filters

def Enough (M r a b v κ : ℕ) : Prop :=
  (a+1)*r + b+2 + κ*((a+1)*M+1+(v+1)*M) ≤ κ*b*r

def level (a b r : ℕ) := (a+2)*r+b+4

lemma quarter {U V b L : ℕ} (h : U+b*L+2 ≤ V) :
    (2:ℝ)^U / 2^V ≤ prob b ^ L / 4 := by
  have e := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h
  rw [pow_add,pow_add] at e
  rw [prob,div_pow,one_pow,← pow_mul]
  field_simp
  linarith

variable {M r a b v κ c k L : ℕ}

lemma risk_rare (a b r : ℕ) (hL : 0 < L) :
    ((r+1:ℕ):ℝ) * (2*((2^(a*L):ℕ):ℝ))^r *
      ((2:ℝ)^L / 2^(level a b r * L)) ≤ prob b ^ L / 4 := by
  have h : r+1+(1+a*L)*r+L+b*L+2 ≤ level a b r * L := by
    unfold level
    linarith only [Nat.le_mul_of_pos_right (2*r+3) hL]
  have hr : ((r+1:ℕ):ℝ) ≤ (2:ℝ)^(r+1) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := r+1)).le
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hr (by positivity)) (by positivity)) ?_
  have hx := quarter h
  rw [pow_add,pow_add,pow_mul (2:ℝ) (1+a*L),pow_add (2:ℝ) 1,pow_one] at hx
  rw [← mul_div_assoc]
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hx

lemma risk_hit (hL : 0 < L) (hc : 0 < c) (hk : k = κ*c) (he : Enough M r a b v κ) :
    (2*((2^(a*L):ℕ):ℝ))^(c*r+k*M) *
      ((2:ℝ)^(1+(v+1)*M) * prob b ^ r)^(k*L) ≤ prob b ^ L / 4 := by
  have h : (1+a*L)*(c*r+k*M)+(1+(v+1)*M)*(k*L)+b*L+2 ≤ b*r*(k*L) := by
    subst k
    unfold Enough at he
    have h1 := Nat.mul_le_mul_right (c*L) he
    have h2 := Nat.le_mul_of_pos_right (c*r+κ*c*M) hL
    have h3 := Nat.le_mul_of_pos_left (b*L) hc
    have h4 := Nat.le_mul_of_pos_right 2 (Nat.mul_pos hc hL)
    linarith only [h1,h2,h3,h4]
  have hx := quarter h
  rw [pow_add,pow_mul,pow_add (2:ℝ) 1,pow_one,pow_mul (2:ℝ) _ (k*L)] at hx
  simp only [Nat.cast_pow,Nat.cast_ofNat,prob,div_pow,one_pow,mul_pow,← pow_mul,
    mul_one,← mul_div_assoc] at hx ⊢
  exact hx

end Filters
