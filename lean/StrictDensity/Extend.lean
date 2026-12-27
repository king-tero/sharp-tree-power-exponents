import Density.RealizeGraft

/-! Extending a rooted skeleton without altering the old edges or their root labels. -/
noncomputable section
namespace Density
open BalancedTreePowers
open scoped Classical

theorem power_inclusion {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (T : RootedTree V) (U : RootedTree W)
    (f : V → W) (hf : Function.Injective f) (hr : ∀ v, f v ∈ U.roots ↔ v ∈ T.roots)
    (ha : ∀ v w, T.tree.Adj v w → U.tree.Adj (f v) (f w)) (k : ℕ) :
    HasCopy (U.treePowerGraph k) (T.treePowerGraph k) := by
  have hr' : ∀ v, v ∈ T.roots → f v ∈ U.roots := fun v => (hr v).mpr
  have hi : ∀ v, v ∈ T.interior → f v ∈ U.interior := by
    intro v
    simp only [RootedTree.mem_interior_iff, hr, imp_self]
  let g : T.TreePowerVertex k → U.TreePowerVertex k :=
    Sum.map (Subtype.map f hr') (Prod.map id (Subtype.map f hi))
  have hg : Function.Injective g := (Subtype.map_injective hr' hf).sumMap
    (Function.injective_id.prodMap (Subtype.map_injective hi hf))
  refine ⟨⟨g,?_⟩,hg⟩
  rintro (r|⟨i,v⟩) (s|⟨j,w⟩) h
  · exact h
  · exact ha _ _ h
  · exact ha _ _ h
  · exact ⟨h.1,ha _ _ h.2⟩


namespace Skeleton
variable {ρ σ : ℝ} {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem preserve (S : Skeleton ρ I) (U : Skeleton σ J)
    (f : I → J) (hf : Function.Injective f) (ht : f S.top = U.top)
    (hp : ∀ i, U.parent (f i) = f (S.parent i))
    (hr : ∀ i, U.roots (f i) = S.roots i) (k : ℕ) :
    HasCopy (U.tree.treePowerGraph k) (S.tree.treePowerGraph k) := by
  let rf : S.Root → U.Root := Sigma.map f (fun i => Fin.cast (hr i).symm)
  have hrf : Function.Injective rf := hf.sigma_map (fun i => Fin.cast_injective _)
  let g : S.Vertex → U.Vertex := Sum.map f rf
  have hg : Function.Injective g := hf.sumMap hrf
  have htop : g (.inl S.top) = .inl U.top := congrArg Sum.inl ht
  have hpa : ∀ v, U.parentV (g v) = g (S.parentV v) := by
    rintro (i|⟨i,z⟩)
    · exact congrArg Sum.inl (hp i)
    · rfl
  refine power_inclusion S.tree U.tree g hg ?_ ?_ k
  · rintro (i|⟨i,z⟩) <;> simp [g,IsRoot]
  · have help (v w : S.Vertex) (he : v ≠ .inl S.top ∧ S.parentV v=w) :
        g v ≠ .inl U.top ∧ U.parentV (g v) = g w :=
      ⟨htop ▸ hg.ne he.1,(hpa v).trans (congrArg g he.2)⟩
    intro v w he
    exact Or.imp (help v w) (help w v) he

end Skeleton
end Density

