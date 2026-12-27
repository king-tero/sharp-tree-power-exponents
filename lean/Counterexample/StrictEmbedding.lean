import Counterexample.StrictTree

namespace BC
open BalancedTreePowers

namespace Larger
variable {c d : ℕ} [NeZero d]

def first (d : ℕ) [NeZero d] : Fin d := ⟨0, NeZero.pos d⟩

def oldVertex : Vertex c → LargerVertex c d
  | .centre => .centre
  | .hub i => .hub i
  | .feeder i => .chain i (first d)
  | .hubRoot i j => .hubRoot i j
  | .feederRoot i => .chainRoot i (first d)

theorem oldVertex_injective : Function.Injective (@oldVertex c d _) := by
  intro u v h
  cases u <;> cases v <;> simp_all [oldVertex]

@[simp] theorem oldVertex_root (v : Vertex c) : IsRoot (oldVertex (d:=d) v) ↔ BC.IsRoot v := by
  cases v <;> simp [oldVertex, IsRoot, BC.IsRoot]

theorem oldVertex_adj {u v : Vertex c} (ha : (BC.graph c).Adj u v) :
    (graph c d).Adj (oldVertex u) (oldVertex v) := by
  change (BC.Parent u v ∨ BC.Parent v u) at ha
  have hp (u v : Vertex c) (h : BC.Parent u v) :
      oldVertex (d:=d) u ≠ .centre ∧ parent (oldVertex (d:=d) u) = oldVertex v := by
    cases u <;> cases v <;> simp_all [BC.Parent,oldVertex,parent,first]
  rcases ha with ha | ha
  · exact Or.inl (hp u v ha)
  · exact Or.inr (hp v u ha)

def oldPower (k : ℕ) : (tree c).TreePowerVertex k → (largerTree c d).TreePowerVertex k
  | .inl r => .inl ⟨oldVertex r.1, by simpa using r.2⟩
  | .inr (i,u) => .inr (i,⟨oldVertex u.1, by
      rw [mem_interior,oldVertex_root]
      exact (BC.mem_tree_interior _).mp u.2⟩)

theorem oldPower_injective (k : ℕ) : Function.Injective (@oldPower c d _ k) := by
  intro u v h
  cases u with
  | inl u =>
    cases v with
    | inl v =>
      simp only [oldPower, Sum.inl.injEq, Subtype.mk.injEq] at h
      exact congrArg Sum.inl (Subtype.ext (oldVertex_injective h))
    | inr v => simp [oldPower] at h
  | inr u =>
    cases v with
    | inl v => simp [oldPower] at h
    | inr v =>
      rcases u with ⟨i,u⟩
      rcases v with ⟨j,v⟩
      simp only [oldPower, Sum.inr.injEq, Prod.mk.injEq, Subtype.mk.injEq] at h
      exact congrArg Sum.inr (Prod.ext h.1 (Subtype.ext (oldVertex_injective h.2)))

theorem oldPower_adj (k : ℕ) {u v : (tree c).TreePowerVertex k}
    (ha : ((tree c).treePowerGraph k).Adj u v) :
    ((largerTree c d).treePowerGraph k).Adj (oldPower k u) (oldPower k v) := by
  cases u with
  | inl u =>
    cases v with
    | inl v => exact ha
    | inr v => exact oldVertex_adj ha
  | inr u =>
    cases v with
    | inl v => exact oldVertex_adj ha
    | inr v => exact ⟨ha.1,oldVertex_adj ha.2⟩

end Larger

theorem larger_power_contains_original (c d k : ℕ) [NeZero d] :
    HasCopy ((largerTree c d).treePowerGraph k) ((tree c).treePowerGraph k) :=
  ⟨⟨Larger.oldPower k, Larger.oldPower_adj k⟩, Larger.oldPower_injective k⟩

end BC
