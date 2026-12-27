import Bands.Constraints
import Density.Weights

noncomputable section
namespace Bands
open scoped Classical

def slots (B : Pattern) (c k : ℕ) :=
  B.nx*c+B.leafCount+B.size*k

theorem placement_card (B : Pattern) (c k N : ℕ) :
    Fintype.card (Placement B c k N)=N^slots B c k := by
  simp only [Placement,Pattern.Near,Pattern.Far,Pattern.Roots,Pattern.leafCount,Fintype.card_prod,
    Fintype.card_sum,Fintype.card_fun,Fintype.card_fin,← pow_add,slots,Pattern.size]
  congr 1
  ring

def hubCost (B : Pattern) (q k L : ℕ) :=
  (2:ℝ)^(B.ny*k*L)/(q:ℝ)^(B.demand*k*L)

def labelCost (B : Pattern) (a b w c k L : ℕ) :=
  ((2:ℝ)^(a*L))^slots B c k *
    (Density.armCost b w B.nx k L * hubCost B (2^b) k L)

def Enough (B : Pattern) (a b w : ℕ) : Prop :=
  (a*B.size+(w+1)*B.nx+B.ny)*2^w+a*(B.nx+B.leafCount)+(b+3)≤
    b*B.price*2^w

variable {B : Pattern} {a b w c k L : ℕ}

theorem Enough.scale (h : Enough B a b w) (hc : 0<c)
    (hk : k=2^w*c) (hL : 0<L) :
    a*L*slots B c k+((w+1)*(B.nx*k*L)+B.ny*k*L)+(b*L+3)≤
      b*B.price*k*L := by
  unfold Enough at h
  have h₁ := Nat.mul_le_mul_right (c*L) h
  have h₂ := Nat.le_mul_of_pos_right (a*B.leafCount*L+b*L+3*L) hc
  have h₃ := Nat.le_mul_of_pos_right 3 hL
  rw [hk,slots]
  linarith only [h₁,h₂,h₃]

theorem hubCost_eq (B : Pattern) (b k L : ℕ) :
    hubCost B (2^b) k L=(2:ℝ)^(B.ny*k*L)/2^(b*B.demand*k*L) := by
  rw [hubCost,Nat.cast_pow,Nat.cast_ofNat,← pow_mul]
  congr 2
  ring

theorem Enough.cost (h : Enough B a b w) (hc : 0<c)
    (hk : k=2^w*c) (hL : 0<L) :
    labelCost B a b w c k L≤1/(2:ℝ)^(b*L+3) := by
  rw [labelCost,Density.armCost,div_pow,hubCost_eq,div_mul_div_comm,
    ← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  simp only [← pow_mul,← pow_add]
  apply pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2)
  have he := h.scale hc hk hL
  unfold Pattern.price at he
  linarith only [he]

end Bands
