import Caterpillar.Complete
import Caterpillar.Body
import Envelope.Profile

noncomputable section
namespace Caterpillar.Body
open Finset
open scoped Classical
variable {ρ : ℝ} (P : Body ρ)

lemma demand_eq : P.pattern.demand = (∑ v, P.sc.roots v) + P.bare := by
  change (∑ v : P.V, Filters.charge (P.sc.roots v)) = _
  unfold bare
  have hq (m : ℕ) : Filters.charge m = m + (if m = 0 then 1 else 0) := by
    by_cases h : m = 0 <;> simp [Filters.charge,h]
  simp only [hq,sum_add_distrib,sum_boole,Nat.cast_id]

lemma price_eq :
    (P.pattern.price:ℝ) = (P.size:ℝ)*ρ + P.weight + P.bare - 1 := by
  have he : (P.pattern.edges.card:ℝ) + 1 = P.size := by
    exact_mod_cast P.pattern_edges_card
  rw [Filters.Pattern.price,P.demand_eq,Nat.cast_add,Nat.cast_add]
  linarith only [P.total_payment,he]

theorem target {r A B i L : ℕ} (hr : 2 ≤ r) (hj : P.size = Envelope.denom r A B i L)
    (hi : P.bare = i)
    (hw : P.weight = ((r:ℝ)+1-ρ)*(P.size:ℝ)-(r:ℝ)*i-L) :
    (P.pattern.price:ℝ) / P.pattern.size = Envelope.slope r A B i L := by
  have hpos : (0:ℝ) < P.size := Nat.cast_pos.mpr P.pattern.size_pos
  rw [P.price_eq,P.pattern_size,hi,hw,Envelope.slope,← hj]
  push_cast [Nat.cast_sub (show 1 ≤ r by omega)]
  field_simp
  ring

end Caterpillar.Body
