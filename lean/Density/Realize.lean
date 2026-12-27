import Density.RealizeFragment

noncomputable section
namespace Density
open BalancedTreePowers
open scoped Classical

theorem realize {ρ : ℝ} {u g r : ℕ} (F : Recipe ρ u g r) (c : ℕ) :
    Realized ρ u g r c := by
  let S := F.skeleton c
  exact ⟨S.Vertex,inferInstance,inferInstance,S.tree,S.balanced,S.density,
    S.leafRooted F.rho_ge_two,⟨F.fragment c⟩⟩

end Density
