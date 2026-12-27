import Filters.Scatter
import Filters.Parameters
import Density.Lower

/-! The alphabet depends on the pattern and the chosen slope.
The tree can be completed afterwards, once the number of slots is known. -/
noncomputable section
namespace Filters.Pattern
open BalancedTreePowers

theorem fragment_lower (P : Pattern) {s : ℝ} (hs : 1 < s)
    (hp : s * (P.size:ℝ) < P.price) :
    ∃ c k₀ : ℕ, 0 < c ∧ 0 < k₀ ∧ ∃ γ : ℝ, 2 - 1/s < γ ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] {T : RootedTree V},
        P.Fragment T c → ∀ k ≥ k₀, Density.LowerAt (T.treePowerGraph k) γ := by
  obtain ⟨a,b,v,κ,hb,hab,hlo,hv,hκ,he,Ω,hΩ,hne,⟨A⟩⟩ := parameters P.size_pos hs hp
  let c := Fintype.card Ω
  have hc : 0 < c := Fintype.card_pos
  refine ⟨c,κ*c,hc,Nat.mul_pos hκ hc,_,Density.exponent_strict (by linarith : 0 < s) hlo,?_⟩
  intro V hV hdec T F k hk
  exact (P.host_lower A he hb hab hκ hv le_rfl F).mono (BC.power_mono T hk)

end Filters.Pattern
