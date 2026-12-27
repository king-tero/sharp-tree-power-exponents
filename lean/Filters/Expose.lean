import Filters.ExposeBase

noncomputable section
namespace Filters.Pattern
open BC Incidence Finset
open scoped Classical
variable {Ω : Type} [Fintype Ω] [Nonempty Ω]
variable {b v κ r J c k L : ℕ} (P : Filters.Pattern)

def curryRoots (c L : ℕ) (Ω : Type) :
    P.Family c L Ω ≃ ((i : P.V) → Fin (slots c (P.roots i)) → Word Ω L) where
  toFun y i j := y ⟨i,j⟩
  invFun z a := z a.1 a.2
  left_inv y := by funext a; rfl
  right_inv z := rfl

omit [Nonempty Ω] in
lemma hit_average (A : Law Ω b v κ r J) :
    chance (fun w : P.Record c k L Ω => P.Hit A.R b r w) =
      average (fun y : P.Family c L Ω =>
        chance (fun z : P.Copies k L Ω => P.Clean A.R b r y ∧ P.Trace A.R y z)) := by
  unfold Hit Occurs
  exact (chance_equiv (P.split c k L Ω)
    (fun yz => P.Clean A.R b r yz.1 ∧ P.Trace A.R yz.1 yz.2)).trans
      (chance_prod (fun (y : P.Family c L Ω) (z : P.Copies k L Ω) =>
        P.Clean A.R b r y ∧ P.Trace A.R y z))

omit [Nonempty Ω] in
lemma average_fees (R : Ω → Ω → Prop) :
    average (fun y : P.Family c L Ω =>
      ∏ x, fee (c:=c) R b r (P.roots x) k (P.reads y x)) =
    ∏ x, average (fun w : Fin (slots c (P.roots x)) → Word Ω L =>
      fee (c:=c) R b r (P.roots x) k w) := by
  calc
    _ = average (fun z : (i : P.V) → Fin (slots c (P.roots i)) → Word Ω L =>
          ∏ x, fee (c:=c) R b r (P.roots x) k (z x)) :=
      average_equiv (P.curryRoots c L Ω) _
    _ = _ := average_pi_prod _

 theorem hit_bound (A : Law Ω b v κ r J)
    (hr : P.price ≤ r) (hκ : 0 < κ) (hv : 0 < v)
    (hc : Fintype.card Ω ≤ c) (hk : k = κ*c) (hL : 0 < L) :
    BC.chance (fun w : P.Record c k L Ω => P.Hit A.R b r w) ≤
      ((2:ℝ)^(1+(v+1)*P.size)*prob b ^ P.price)^(k*L) := by
  have hrpos : 0 < r := P.size_pos.trans_le (P.size_le.trans hr)
  have hcpos : 0 < c := Fintype.card_pos.trans_le hc
  have hkpos : 0 < k := by rw [hk]; exact Nat.mul_pos hκ hcpos
  have _hkl : 0 < k*L := Nat.mul_pos hkpos hL
  rw [P.hit_average A]
  calc
    _ ≤ average (fun y : P.Family c L Ω =>
        (2 * prob b ^ P.edges.card) ^ (k * L) *
          ∏ x, fee (c:=c) A.R b r (P.roots x) k (P.reads y x)) :=
      average_mono (P.conditional_hit_bound A hr)
    _ = (2 * prob b ^ P.edges.card) ^ (k * L) *
        ∏ x, average (fun w : Fin (slots c (P.roots x)) → Word Ω L =>
          fee (c:=c) A.R b r (P.roots x) k w) := by
      rw [average_const_mul, P.average_fees]
    _ ≤ (2 * prob b ^ P.edges.card) ^ (k * L) *
        ∏ x, ((2:ℝ)^(v+1)*prob b ^ charge (P.roots x))^(k*L) := by
      apply mul_le_mul_of_nonneg_left _
        (pow_nonneg (mul_nonneg (by norm_num) (pow_nonneg (prob_pos b).le _)) _)
      apply Finset.prod_le_prod₀
      · intro x hx; exact average_nonneg (fun _ => fee_nonneg _ _ _ _ _ _)
      · intro x hx
        exact fee_bound A hrpos hv hc hκ hk hkpos
    _ = _ := by
      rw [prod_pow, prod_mul_distrib]
      simp only [prod_const, card_univ]
      rw [Finset.prod_pow_eq_pow_sum, ← mul_pow]
      simp only [price, demand, size, pow_add, pow_mul, mul_pow]
      ring

end Filters.Pattern
