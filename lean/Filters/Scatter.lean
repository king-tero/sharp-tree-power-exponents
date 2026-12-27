import Filters.Avoid
import Filters.Expose
import Filters.Budget
import Filters.Extract

noncomputable section
namespace Filters.Pattern
open BalancedTreePowers BC
variable {Ω : Type} [Fintype Ω] [Nonempty Ω] {a b v κ c k L : ℕ} (P : Pattern)

theorem rare_appearance (A : Law Ω b v κ P.price (level a b P.price))
    (he : Enough P.size P.price a b v κ) (hb : 0 < b) (hκ : 0 < κ)
    (hv : 0 < v) (hc : Fintype.card Ω ≤ c) (hk : k = κ*c) (hL : 0 < L) :
    chance (fun x : Trial Ω L (2^(a*L)) => P.Appears A.R c k x) ≤ prob b ^ L / 2 := by
  have hN : 0 < 2^(a*L) := Nat.two_pow_pos _
  have hJ : 0 < level a b P.price := by unfold level; omega
  have hc' : 0 < c := Fintype.card_pos.trans_le hc
  have first := (unsafe_bound A hb hJ hL hN).trans (risk_rare a b P.price hL)
  have second := (mul_le_mul_of_nonneg_left
      (P.hit_bound A le_rfl hκ hv hc hk hL) (by positivity :
      0 ≤ (2*((2^(a*L):ℕ):ℝ))^(c*P.price+k*P.size))).trans (risk_hit hL hc' hk he)
  apply (P.appears_bound A le_rfl hc' hN).trans
  apply (add_le_add first second).trans
  linarith

theorem host_lower (A : Law Ω b v κ P.price (level a b P.price))
    (he : Enough P.size P.price a b v κ) (hb : 0 < b) (hab : b < a)
    (hκ : 0 < κ) (hv : 0 < v) (hc : Fintype.card Ω ≤ c)
    {V : Type} [Fintype V] [DecidableEq V] {T : RootedTree V}
    (F : P.Fragment T c) :
    Density.LowerAt (T.treePowerGraph (κ*c)) (2-1/((a:ℝ)/b)) := by
  have hk := Nat.mul_pos hκ (Fintype.card_pos.trans_le hc)
  apply Density.grow hb hab
  intro L hL n hn
  have p := P.rare_appearance A he hb hκ hv hc rfl hL
  have h := select_graph F A hk (Nat.two_pow_pos (a*L)) hn p
  simpa only [prob,div_pow,one_pow,← pow_mul] using h

end Filters.Pattern

