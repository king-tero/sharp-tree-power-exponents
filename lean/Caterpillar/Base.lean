import Density.RealizeGraft

noncomputable section
namespace Caterpillar
open Finset
open scoped Classical

/-- A rooted interior with private leaves and a load on its top edge.
The latter is the total weight left to the parent. -/
structure Body (ρ : ℝ) where
  V : Type
  [finite : Fintype V]
  [eqd : DecidableEq V]
  sc : Density.Scaffold V
  pay : ∀ b, (sc.roots b:ℝ)+(1-sc.load b)+
    (∑ j, if j ≠ sc.top ∧ sc.parent j = b then sc.load j else 0) = ρ

attribute [instance] Body.finite Body.eqd
namespace Body

variable {ρ : ℝ} (B : Body ρ)

abbrev size := Fintype.card B.V
abbrev bare := (univ.filter fun b => B.sc.roots b = 0).card
abbrev weight := B.sc.load B.sc.top

end Body
end Caterpillar
