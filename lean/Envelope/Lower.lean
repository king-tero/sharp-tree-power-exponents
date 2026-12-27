import Filters.Lower
import Envelope.Core

noncomputable section
namespace Envelope
open Density

variable {ρ s : ℝ} {b : ℕ}

/-- The auxiliary tree is built after the host alphabet. The original tree is
retained as an actual skeleton, for subsequent changes of the density. -/
theorem realize (hq : RationalDensity ρ) (hρ : 2 ≤ ρ) (P : Caterpillar.Body ρ)
    (hbare : P.bare ≤ b) (hw : 0 < P.weight)
    (hs : 1 < s) (hprice : s < (P.pattern.price:ℝ)/P.pattern.size) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (S : Skeleton ρ I),
      bareCount S.tree = b ∧ ∃ (k₀ : ℕ) (γ : ℝ), 0 < k₀ ∧ 2-1/s < γ ∧
        ∀ k ≥ k₀, LowerAt (S.tree.treePowerGraph k) γ := by
  have hsize : (0:ℝ) < P.pattern.size := Nat.cast_pos.mpr P.pattern.size_pos
  obtain ⟨c,k,_,hk,γ,hγ,hlo⟩ := P.pattern.fragment_lower hs ((lt_div_iff₀ hsize).mp hprice)
  obtain ⟨I,hI,hdec,S,hb,⟨F⟩⟩ := P.complete_skeleton hq hρ hw c b hbare
  exact ⟨I,hI,hdec,S,hb,k,γ,hk,hγ,hlo F⟩

end Envelope

