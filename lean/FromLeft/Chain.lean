import Endpoint.Value

/-! A strictly interior path at any rational density above one. -/
noncomputable section
namespace FromLeft
open Density BalancedTreePowers
open scoped Classical

variable {ρ t : ℝ}

def lowerChain (C : Chain (ρ+1) 0 t) (hm : C.marked) : Chain ρ 0 t where
  len := C.len
  pos := C.pos
  roots i := C.roots i - 1
  load := C.load
  start := C.start
  finish := C.finish
  range := C.range
  step := by
    intro i
    rw [C.step i,Nat.cast_sub (show 1 ≤ C.roots i from hm i),Nat.cast_one]
    ring

theorem chain_exists {p b : ℕ} (hρ : 1 < ρ) (hb : 0 < b)
    (hpb : Nat.Coprime p b) (he : (b:ℝ)*ρ=p) (ht : Grid b t) (hl : 0 < t) (hu : t < 1) :
    ∃ P : Chain ρ 0 t, ∀ i : Fin P.len, 0 < P.load (i.val+1) ∧ P.load (i.val+1) < 1 := by
  have hc : Nat.Coprime (p+b) b := by simpa using hpb
  have he' : (b:ℝ)*(ρ+1) = ((p+b:ℕ):ℝ) := by rw [mul_add,he,mul_one,Nat.cast_add]
  obtain ⟨P,hm,hP⟩ := grid_chain (by linarith : 2 ≤ ρ+1) hb hc he' hl hu ht
  exact ⟨lowerChain P hm,hP⟩

theorem leaves {I : Type} [Fintype I] [DecidableEq I] (S : Skeleton ρ I)
    (hρ : 1 < ρ) : LeafRooted S.tree := by
  intro v
  constructor
  · intro hv
    have hr : S.IsRoot v := by simpa using hv
    cases v with
    | inl i => exact False.elim hr
    | inr r =>
      have hn : S.tree.tree.neighborFinset (.inr r)={.inl r.1} := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset,Finset.mem_singleton]
        cases w <;> simp [Skeleton.tree,Skeleton.graph,BC.ParentTree.graph,Skeleton.parentV,eq_comm]
      rw [← SimpleGraph.card_neighborFinset_eq_degree,hn]
      simp
  · intro hd
    by_contra hv
    have hi : v∈S.tree.interior := S.tree.mem_interior_iff.mpr hv
    have hb := S.balanced {v} (by simpa using hi)
    rw [S.density,S.meetCount_singleton,Finset.card_singleton,Nat.cast_one,mul_one,
      hd,Nat.cast_one] at hb
    linarith

end FromLeft
