import Counterexample.Basic

/-! Real powers and the quantifiers in the conjecture. -/
noncomputable section
namespace BC
open BalancedTreePowers

/-- A single forbidden graph and an eventual lower bound at exponent 98/65. -/
def Lower {X : Type} (F : SimpleGraph X) : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    b * (n : ℝ) ^ (98/65 : ℝ) ≤ (ex n F : ℝ)

/-- Eventual upper bound with an arbitrary constant and arbitrary initial exceptions. -/
def Upper {X : Type} (F : SimpleGraph X) (e : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, (ex n F : ℝ) ≤ C * (n : ℝ) ^ e

/-- Bukh and Conlon, Conjecture 3.1, for a single power. -/
def BukhConlon : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : RootedTree V),
    T.IsBalanced → ∀ k : ℕ, 0 < k →
      Upper (T.treePowerGraph k) (2 - 1 / T.density)

lemma order_scale {n : ℕ} (hn : 2 * 2^130 ≤ n) :
    ∃ t : ℕ, 0 < t ∧ 2 * 2^(130*t) ≤ n ∧ n ≤ (2 * 2^130) * 2^(130*t) := by
  let b : ℕ := 2^130
  have hb : 1 < b := one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by decide)
  have h : b ≤ n/2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    rwa [mul_comm]
  let t := Nat.log b (n/2)
  have h1 : 1 ≤ t := Nat.le_log_of_pow_le hb (by simpa using h)
  have h2 : b^t ≤ n/2 := Nat.pow_log_le_self b (by omega)
  have h3 : n/2 < b^(t+1) := Nat.lt_pow_succ_log_self hb _
  refine ⟨t, h1, ?_, ?_⟩
  · rwa [pow_mul, mul_comm, ← Nat.le_div_iff_mul_le (by decide : 0 < 2)]
  · have hu : n ≤ 2*b^(t+1) := by omega
    rw [pow_succ', ← mul_assoc] at hu
    rwa [pow_mul]

lemma edge_scale (t : ℕ) :
    ((2:ℝ)^(130*t))^2 * ((1 / (2:ℝ)^(64*t)) / 2) =
      ((2:ℝ)^(130*t))^(98/65 : ℝ) / 2 := by
  have he : ((2:ℝ)^(130*t))^(98/65 : ℝ) = (2:ℝ)^(196*t) := by
    rw [← Real.rpow_natCast_mul (by norm_num), ← Real.rpow_natCast (2:ℝ) (196*t)]
    push_cast
    ring_nf
  rw [he, ← pow_mul, show 130*t*2 = 196*t + 64*t by omega, pow_add]
  field_simp

theorem lower_of_scales {X : Type} {F : SimpleGraph X}
    (h : ∀ t : ℕ, 0 < t → ∀ n ≥ 2 * 2^(130*t),
      ((2:ℝ)^(130*t))^2 * ((1 / (2:ℝ)^(64*t)) / 2) ≤ (ex n F : ℝ)) : Lower F := by
  let D := (2:ℝ) * 2^(130:ℕ)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨1 / (2 * D^(98/65 : ℝ)), by positivity, 2 * 2^130, ?_⟩
  intro n hn
  obtain ⟨t, ht, ht₁, ht₂⟩ := order_scale hn
  refine le_trans ?_ (h t ht n ht₁)
  rw [edge_scale]
  have hu : (n:ℝ) ≤ D * (2:ℝ)^(130*t) := by
    unfold D
    exact_mod_cast ht₂
  have hr := Real.rpow_le_rpow (by positivity) hu (by norm_num : (0 : ℝ) ≤ 98/65)
  rw [Real.mul_rpow hD.le (by positivity)] at hr
  refine (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 1 / (2 * D^(98/65 : ℝ)))).trans ?_
  apply le_of_eq
  field_simp

theorem Lower.not_upper {X : Type} {F : SimpleGraph X} (hl : Lower F) {e : ℝ}
    (he : e < 98/65) : ¬Upper F e := by
  obtain ⟨b, hb, n₀, hlo⟩ := hl
  rintro ⟨C, hC, m₀, hhi⟩
  let g : ℝ := 98/65 - e
  have hg : 0 < g := sub_pos.mpr he
  obtain ⟨a,ha⟩ := exists_nat_gt ((C/b)^(g⁻¹))
  let n := a + n₀ + m₀
  have hx : (C/b)^(g⁻¹) < (n:ℝ) := ha.trans_le (Nat.cast_le.mpr (by omega))
  have hn : 0 < (n:ℝ) := lt_trans (by positivity) hx
  have hu := Real.rpow_lt_rpow (by positivity) hx hg
  rw [Real.rpow_inv_rpow (by positivity) hg.ne'] at hu
  have hv := (div_lt_iff₀' hb).mp hu
  have hbig := mul_lt_mul_of_pos_right hv (Real.rpow_pos_of_pos hn e)
  rw [mul_assoc, ← Real.rpow_add hn, show g+e = 98/65 from sub_add_cancel _ _] at hbig
  exact (hlo n (by omega)).not_gt ((hhi n (by omega)).trans_lt hbig)

end BC
