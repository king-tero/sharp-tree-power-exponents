import StrictDensity.Balance
import StrictDensity.Rounding
import StrictDensity.Extend

/-! A strict extension at a prescribed reduced fraction. -/
noncomputable section
namespace Density.Skeleton
open BalancedTreePowers Finset
open scoped Classical
variable {ρ σ : ℝ} {I : Type} [Fintype I] [DecidableEq I] (S : Skeleton ρ I)

theorem perturb {p b : ℕ} (hs : 2 ≤ σ) (hσ : (b:ℝ)*σ = p)
    (hb : 2 ≤ b) (hpb : Nat.Coprime p b)
    (hl : ((Fintype.card I:ℝ)+1)*(1/(b:ℝ)) < σ-ρ)
    (hu : σ-ρ + ((Fintype.card I:ℝ)+1)*(1/(b:ℝ)) < 1) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (T : RootedTree V),
      BC.StrictlyBalanced T ∧ T.density = σ ∧ LeafRooted T ∧
        ∀ k, HasCopy (T.treePowerGraph k) (S.tree.treePowerGraph k) := by
  obtain ⟨x,hx,hg⟩ := S.rounded hσ hb hl hu
  let y (i : I) := σ-S.charge x i
  have h (i : I) : ∃ P : Chain σ 0 (y i), P.marked ∧
      ∀ j : Fin P.len, 0 < P.load (j.val+1) ∧ P.load (j.val+1) < 1 :=
    grid_chain hs (by omega) hpb hσ (hg i).2.1 (hg i).2.2 (hg i).1
  choose P hP using h
  let A := S.scaffold x hx
  have hm (i : I) : (A.roots i:ℝ) + (if i=A.top then 0 else 1-A.load i) +
      (∑ j,if j≠A.top ∧ A.parent j=i then A.load j else 0) +
      (∑ a, if id a=i then y a else 0) = σ := by

    change S.charge x i + (∑ a, if a=i then y a else 0) = σ
    simp [y]
  let U := A.realize y P id hm
  have hint : U.interiorLoads := by
    rintro (i|⟨i,j⟩) _
    · exact hx i
    · exact (hP i).2 j
  refine ⟨U.Vertex,inferInstance,inferInstance,U.tree,U.strict_balance hint,U.density,
    U.leafRooted hs,?_⟩
  exact S.preserve U Sum.inl Sum.inl_injective rfl (fun _ => rfl) (fun _ => rfl)

end Density.Skeleton

