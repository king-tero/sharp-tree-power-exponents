import Counterexample.Basic

/-! Exact powers of two. No limit in the size of the fixed tree is needed. -/
noncomputable section
namespace BC

/-- Number of maps for the two exposed groups of vertices, including non-injections. -/
abbrev Assignment (c k N : ℕ) := (Near c k → Fin N) × (Far k → Fin N)

theorem assignment_card (c k N : ℕ) :
    Fintype.card (Assignment c k N) = N ^ (c+4+3*k) := by
  simp only [Assignment, Near, Far, Fintype.card_prod, Fintype.card_sum, Fintype.card_fun,
    Fintype.card_fin, ← pow_add]
  congr 1
  omega

def cost (Q c k N L t : ℕ) : ℝ :=
  (N : ℝ) ^ (c+4+3*k) *
    (((2:ℝ)^(Q*L) / 2^(3*c*L)) * (1 / 2^(189*t))^(k*2))

/-- After charging for all label choices the saving is (10c - 520)t bits. -/
theorem cost_le {Q c k N L t : ℕ} (hQ : 16 ≤ Q) (hc : c = 4*Q) (hk : k = 3*c)
    (hN : N = 2^(130*t)) (hL : L = 64*t) (ht : 0 < t) :
    cost Q c k N L t ≤ 1 / (2:ℝ)^(L+3) := by
  have slack : 3 + 584*t ≤ 40*Q*t := by
    have := Nat.mul_le_mul_right t hQ
    nlinarith
  rw [cost, hN, Nat.cast_pow, Nat.cast_ofNat, div_pow, one_pow, div_mul_div_comm, mul_one,
    ← mul_div_assoc, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
  rw [hk, hc, hL]
  linarith

theorem bad_cost_le {L t : ℕ} (hL : L = 64*t) (ht : 0 < t) :
    1 / (2:ℝ)^(188*t) ≤ 1 / (2:ℝ)^(L+3) := by
  apply one_div_le_one_div_of_le (by positivity)
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem budget {L : ℕ} :
    (1 / (2:ℝ)^(L+3) + 1 / 2^(L+3)) + (1 / 2^(L+3) + 1 / 2^(L+3)) =
    (1 / 2^L) / 2 := by
  rw [pow_add]
  ring

end BC
