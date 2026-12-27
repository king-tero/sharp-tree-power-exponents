import Density.Extract
import Density.Scope

/-! The labels and the two costs of each placement. -/
noncomputable section
namespace Density
open scoped Classical

def slots (u g r c k : ℕ) := u*c + r*hubs u g + size u g*k

lemma placement_card (u g r c k N : ℕ) :
    Fintype.card (Placement u g r c k N) = N ^ slots u g r c k := by
  simp only [Placement, Near, Far, Roots, Hub, Fintype.card_prod, Fintype.card_sum,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_unit, ← pow_add, slots, size, hubs]
  congr 1
  ring

def hubCost (q u g r k L : ℕ) :=
  ((2:ℝ)^L / (q:ℝ)^((r+u)*L) * ((2:ℝ)^L / (q:ℝ)^((r+1)*L))^(u*g))^k

def armCost (b w u k L : ℕ) :=
  ((2:ℝ)^(w+1) / 2^b)^(u*k*L)

def labelCost (a b w u g r c k L : ℕ) :=
  ((2:ℝ)^(a*L))^slots u g r c k * (armCost b w u k L * hubCost (2^b) u g r k L)

def Enough (a b w u g r : ℕ) : Prop :=
  (a * size u g + (w+1)*u + hubs u g) * 2^w + a*(u+r*hubs u g) + (b+3) ≤
    b * price u g r * 2^w

variable {a b w u g r c k L : ℕ}


lemma Enough.scale (h : Enough a b w u g r) (hc : 0 < c) (hk : k = 2^w*c) (hL : 0 < L) :
    a*L*slots u g r c k + ((w+1)*(u*k*L) + hubs u g*k*L) + (b*L+3) ≤
    b*price u g r*k*L := by
  unfold Enough at h
  have h₁ := Nat.mul_le_mul_right (c*L) h
  have h₂ := Nat.le_mul_of_pos_right (a*r*hubs u g*L + b*L + 3*L) hc
  have h₃ := Nat.le_mul_of_pos_right 3 hL
  rw [hk, slots]
  linarith only [h₁,h₂,h₃]

lemma hubCost_eq (b u g r k L : ℕ) :
    hubCost (2^b) u g r k L =
      (2:ℝ)^(hubs u g*k*L) / 2^(b*((u+g*u) + r*hubs u g)*k*L) := by
  rw [hubCost, Nat.cast_pow, Nat.cast_ofNat, div_pow, div_mul_div_comm, div_pow]
  simp only [← pow_mul, ← pow_add, hubs]
  congr 2 <;> ring


lemma Enough.cost (h : Enough a b w u g r) (hc : 0 < c) (hk : k = 2^w*c) (hL : 0 < L) :
    labelCost a b w u g r c k L ≤ 1 / (2:ℝ)^(b*L+3) := by
  rw [labelCost, armCost, div_pow, hubCost_eq, div_mul_div_comm, ← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  simp only [← pow_mul, ← pow_add]
  apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
  have he := h.scale hc hk hL
  unfold price at he
  linarith only [he]

end Density

