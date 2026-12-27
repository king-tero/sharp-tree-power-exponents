import Bands.RealizeFragment

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
namespace Bands
open Density BalancedTreePowers
open scoped Classical

theorem realize {ρ : ℝ} {r : ℕ} (hq : Density.RationalDensity ρ) (hr : 2≤r)
    (hl : (r:ℝ)≤ρ) (hu : ρ<(r:ℝ)+1)
    (B : Branch ρ r true (Density.hubMass ρ r)) (c : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (T : RootedTree V),
      T.IsBalanced ∧ T.density=ρ ∧ Density.LeafRooted T ∧ Nonempty (Fragment T B.pattern c) := by
  have hρ : 2≤ρ := le_trans (by exact_mod_cast hr) hl
  obtain ⟨Z,hZ⟩ := Density.marked_zero_chain hq hρ
  obtain ⟨X,_⟩ : ∃ X : Chain ρ 0 (1-hubMass ρ r),X.marked := by
    apply Density.marked_chain_of_affine hq hρ 1 r
    · unfold hubMass; linarith
    · unfold hubMass; linarith
    · unfold hubMass; ring
  obtain ⟨C,hC⟩ := Density.even_connector hq hρ
  let P : Plan ρ r := ⟨B,hr,Z,hZ,X,C,hC⟩
  let _ : DecidableEq (P.FullSite c) := P.fullSiteDecEq c
  let S := P.skeleton c
  exact ⟨S.Vertex,inferInstance,inferInstance,S.tree,S.balanced,S.density,
    S.leafRooted hρ,⟨P.fragment c⟩⟩

end Bands
