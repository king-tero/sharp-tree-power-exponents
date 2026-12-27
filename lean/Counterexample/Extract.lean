import Counterexample.Basic
import Counterexample.Tree

noncomputable section
namespace BC
open BalancedTreePowers

private abbrev PowerVertex (c k : ℕ) := RootedTree.TreePowerVertex (tree c) k

private def centreVertex {c k : ℕ} (j : Fin k) : PowerVertex c k :=
  .inr (j, ⟨.centre, by simp [IsRoot]⟩)

private def nearVertex {c k : ℕ} : Near c k → PowerVertex c k
  | .inl (.inl i) => .inl ⟨.feederRoot i, by simp [IsRoot]⟩
  | .inl (.inr p) => .inl ⟨.hubRoot p.1 p.2, by simp [IsRoot]⟩
  | .inr j => centreVertex j

private def farVertex {c k : ℕ} (p : Far k) : PowerVertex c k :=
  .inr (p.1, ⟨.hub p.2, by simp [IsRoot]⟩)

private def feederVertex {c k : ℕ} (i : Fin c) (j : Fin k) : PowerVertex c k :=
  .inr (j, ⟨.feeder i, by simp [IsRoot]⟩)

private theorem nearVertex_injective {c k : ℕ} :
    Function.Injective (@nearVertex c k) := by
  rintro (i|j) (l|m) h
  · rcases i with i|⟨i,a⟩ <;> rcases l with l|⟨l,b⟩ <;>
      simp only [nearVertex] at h
    · have hh := congrArg Subtype.val (Sum.inl.inj h)
      simpa using hh
    · have hh := congrArg Subtype.val (Sum.inl.inj h)
      cases hh
    · have hh := congrArg Subtype.val (Sum.inl.inj h)
      cases hh
    · have hh := congrArg Subtype.val (Sum.inl.inj h)
      simpa using hh
  · cases i <;> simp [nearVertex, centreVertex] at h
  · cases l <;> simp [nearVertex, centreVertex] at h
  · exact congrArg Sum.inr (congrArg (fun p => p.1) (Sum.inr.inj h))

private theorem farVertex_injective {c k : ℕ} :
    Function.Injective (@farVertex c k) := by
  rintro ⟨j,i⟩ ⟨l,a⟩ h
  have hh := Sum.inr.inj h
  have hj := congrArg Prod.fst hh
  have hi := congrArg (fun p => p.2.val) hh
  exact Prod.ext hj (Vertex.hub.inj hi)

private theorem centre_feeder_adj {c k : ℕ} (i : Fin c) (j : Fin k) :
    ((tree c).treePowerGraph k).Adj (centreVertex j) (feederVertex i j) := by
  simp [RootedTree.treePowerGraph, centreVertex, feederVertex, Parent]

private theorem root_feeder_adj {c k : ℕ} (i : Fin c) (j : Fin k) :
    ((tree c).treePowerGraph k).Adj (nearVertex (.inl (.inl i)))
      (feederVertex i j) := by
  simp [RootedTree.treePowerGraph, nearVertex, feederVertex, Parent]

private theorem centre_hub_adj {c k : ℕ} (p : Far k) :
    ((tree c).treePowerGraph k).Adj (centreVertex p.1) (farVertex p) := by
  simp [RootedTree.treePowerGraph, centreVertex, farVertex, Parent]

private theorem root_hub_adj {c k : ℕ} (p : Far k) (a : Fin 2) :
    ((tree c).treePowerGraph k).Adj (nearVertex (.inl (.inr (p.2,a))))
      (farVertex p) := by
  simp [RootedTree.treePowerGraph, nearVertex, farVertex, Parent]

private def side {N : ℕ} : Fin N ⊕ Fin N → Bool
  | .inl _ => false
  | .inr _ => true

private theorem host_adj_side {N : ℕ} {E : Fin N → Fin N → Prop}
    {u v : Fin N ⊕ Fin N} (h : (host E).Adj u v) : side u ≠ side v := by
  cases u <;> cases v <;> simp_all [host, side]

private theorem same_side_of_common {N : ℕ} {E : Fin N → Fin N → Prop}
    {u v w : Fin N ⊕ Fin N} (h₁ : (host E).Adj u w)
    (h₂ : (host E).Adj v w) : side u = side v := by
  have h₁' := host_adj_side h₁
  have h₂' := host_adj_side h₂
  cases hu : side u <;> cases hv : side v <;> cases hw : side w <;> simp_all

private theorem near_side {N c k : ℕ} (hc : 0 < c) (hk : 0 < k)
    {E : Fin N → Fin N → Prop}
    (f : (tree c).treePowerGraph k →g host E) (a : Near c k) :
    side (f (nearVertex a)) = side (f (centreVertex ⟨0,hk⟩)) := by
  let j₀ : Fin k := ⟨0,hk⟩
  let i₀ : Fin c := ⟨0,hc⟩
  have hcentres (j : Fin k) : side (f (centreVertex j)) =
      side (f (centreVertex j₀)) := by
    have h₁ := same_side_of_common (f.map_rel' (centre_feeder_adj i₀ j))
      (f.map_rel' (root_feeder_adj i₀ j))
    have h₂ := same_side_of_common (f.map_rel' (centre_feeder_adj i₀ j₀))
      (f.map_rel' (root_feeder_adj i₀ j₀))
    exact h₁.trans h₂.symm
  rcases a with (i|⟨i,b⟩)|j
  · exact (same_side_of_common (f.map_rel' (root_feeder_adj i j₀))
      (f.map_rel' (centre_feeder_adj i j₀)))
  · exact (same_side_of_common (f.map_rel' (root_hub_adj (j₀,i) b))
      (f.map_rel' (centre_hub_adj (j₀,i))))
  · exact hcentres j

private theorem trace_of_copy_left {N c k : ℕ} (hc : 0 < c) (hk : 0 < k)
    {E : Fin N → Fin N → Prop}
    (f : (tree c).treePowerGraph k →g host E) (hf : Function.Injective f)
    (hl : side (f (centreVertex ⟨0,hk⟩)) = false) : trace c k E := by
  classical
  have hn (a : Near c k) : ∃ n, f (nearVertex a) = Sum.inl n := by
    have h := (near_side hc hk f a).trans hl
    cases he : f (nearVertex a) with
    | inl n => exact ⟨n,rfl⟩
    | inr n => simp [he, side] at h
  choose n hn using hn
  have hg (p : Far k) : ∃ n, f (farVertex p) = Sum.inr n := by
    have ha := f.map_rel' (centre_hub_adj p)
    change (host E).Adj (f (nearVertex (.inr p.1))) (f (farVertex p)) at ha
    rw [hn (.inr p.1)] at ha
    cases he : f (farVertex p) with
    | inl n =>
      rw [he] at ha
      exact False.elim ha
    | inr n => exact ⟨n,rfl⟩
  choose g hg using hg
  refine ⟨n,g,?_,?_,?_,?_⟩
  · intro a b h
    apply nearVertex_injective
    apply hf
    rw [hn a, hn b, h]
  · intro a b h
    apply farVertex_injective
    apply hf
    rw [hg a, hg b, h]
  · intro i j
    have h₁ := f.map_rel' (root_feeder_adj i j)
    have h₂ := f.map_rel' (centre_feeder_adj i j)
    change (host E).Adj (f (nearVertex (.inl (.inl i))))
      (f (feederVertex i j)) at h₁
    change (host E).Adj (f (nearVertex (.inr j))) (f (feederVertex i j)) at h₂
    rw [hn (.inl (.inl i))] at h₁
    rw [hn (.inr j)] at h₂
    cases he : f (feederVertex i j) with
    | inl w =>
      rw [he] at h₁
      exact False.elim h₁
    | inr w =>
      rw [he] at h₁ h₂
      exact ⟨w,h₁,h₂⟩
  · intro p
    have h₁ := f.map_rel' (centre_hub_adj p)
    have h₂ := f.map_rel' (root_hub_adj p 0)
    have h₃ := f.map_rel' (root_hub_adj p 1)
    change (host E).Adj (f (nearVertex (.inr p.1))) (f (farVertex p)) at h₁
    change (host E).Adj (f (nearVertex (.inl (.inr (p.2,0))))) (f (farVertex p)) at h₂
    change (host E).Adj (f (nearVertex (.inl (.inr (p.2,1))))) (f (farVertex p)) at h₃
    rw [hn (.inr p.1), hg p] at h₁
    rw [hn (.inl (.inr (p.2,0))),hg p] at h₂
    rw [hn (.inl (.inr (p.2,1))),hg p] at h₃
    exact ⟨h₁,h₂,h₃⟩

private def swapHom {N : ℕ} (E : Fin N → Fin N → Prop) :
    host E →g host (fun i j => E j i) where
  toFun := Sum.swap
  map_rel' := by
    intro u v h
    cases u <;> cases v <;> exact h

theorem trace_of_copy {N c k : ℕ} (hc : 0 < c) (hk : 0 < k)
    (E : Fin N → Fin N → Prop)
    (h : HasCopy (host E) ((tree c).treePowerGraph k)) :
    trace c k E ∨ trace c k (fun i j => E j i) := by
  obtain ⟨f,hf⟩ := h
  cases he : f (centreVertex ⟨0,hk⟩) with
  | inl n =>
    exact Or.inl (trace_of_copy_left hc hk f hf (by simp [he, side]))
  | inr n =>
    have hs : Function.Injective (swapHom E) := by
      intro a b hab
      have hab' := congrArg Sum.swap hab
      simpa [swapHom] using hab'
    refine Or.inr (trace_of_copy_left hc hk ((swapHom E).comp f)
      (hs.comp hf) ?_)
    simp [swapHom, he, side]

end BC
