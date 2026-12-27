import Density.UpperCore
import BalancedTreePowers.Main

namespace Density

theorem exponent_upper {V : Type} [Fintype V] [DecidableEq V]
    (T : BalancedTreePowers.RootedTree V) (hbal : T.IsBalanced) {r k : ℕ}
    (hr : 2 ≤ r) (hl : (r : ℝ) ≤ T.density) (hu : T.density < (r : ℝ)+1) (hk : 0 < k) :
    ∃ s : ℝ, 0 < s ∧ s < ceiling T.density r ∧
      BC.Upper (T.treePowerGraph k) (2-1/s) :=
  exponent_upper_of_theoremTwo BalancedTreePowers.theorem_two T hbal hr hl hu hk

end Density
