import Bands.QueryBoundCore
import Bands.Weights

namespace Bands

theorem query_bound {q D N L c k : ℕ}
    (B : Pattern) (hq : 0 < q) (hD : 0 < D)
    {f : B.Near c k → Fin N} {y : B.Far k → Fin N}
    (hf : Function.Injective f) (hy : Function.Injective y)
    {x : Density.Rows q D L N} (hx : regular B x) :
    BC.chance (fun z : Density.Queries q D L N => ∀ p, demand B f x p (z (y p))) ≤
      hubCost B q k L :=
  query_bound_explicit B hq hD hf hy hx

end Bands
