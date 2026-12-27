import FromLeft.Realize

/-! The double star supplies both orientations. -/
noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 512
namespace FromLeft.Plan
open Density BalancedTreePowers

variable {ρ : ℝ} {g r c : ℕ} (P : Plan ρ g r c)

abbrev Vertex := P.skeleton.Vertex
def site (a : Position g c) : P.FullSite := .inl a
def point (a : Position g c) : P.Vertex := .inl (P.site a)
def root (a : Position g c) (j : Fin r) : P.Vertex := .inr ⟨P.site a,j⟩
def vertex (b : Bool) : Core 1 g → P.Vertex
  | .inl _ => P.point (hub b)
  | .inr a => P.point (b,.inr (.inr a))

def leaf (b : Bool) : Roots 1 g r c → P.Vertex
  | .inl ij => P.root (b,.inr (.inl ij)) ⟨0,P.hr⟩
  | .inr (a,j) => P.root (b,.inr (.inr a)) j

def decode : P.Vertex → Option (Roots 1 g r c)
  | .inr ⟨.inl (_,.inr (.inl ij)),_⟩ => some (.inl ij)
  | .inr ⟨.inl (_,.inr (.inr a)),j⟩ => some (.inr (a,j))
  | _ => none

@[simp] theorem decode_leaf (b : Bool) (w : Roots 1 g r c) :
    P.decode (P.leaf b w) = some w := by
  rcases w with ij | ⟨a,j⟩ <;> rfl

theorem leaf_inj (b : Bool) : Function.Injective (P.leaf b) := by
  intro i j h
  simpa only [P.decode_leaf,Option.some.injEq] using congrArg P.decode h

theorem vertex_inj (b : Bool) : Function.Injective (P.vertex b) := by
  rintro (i|a) (j|z) h
  · exact congrArg Sum.inl (Subsingleton.elim i j)
  · cases h
  · cases h
  · simpa only [vertex,site,point,Sum.inl.injEq,Prod.mk.injEq,true_and,Sum.inr.injEq] using h

theorem adjacent (b : Bool) (a : Arms g c) :
    P.skeleton.tree.tree.Adj (P.point (hub b)) (P.point (b,.inr a)) := by
  apply SimpleGraph.Adj.symm
  apply P.skeleton.adj_parent (P.site (b,.inr a))
  simp [site,skeleton,Scaffold.realize,base,top,hub]

def fragment : Fragment P.skeleton.tree 1 g r c where
  base := P.vertex
  root := P.leaf
  base_inj := P.vertex_inj
  root_inj := P.leaf_inj
  interior := by
    rintro b (i|a) <;> exact P.skeleton.inl_interior _
  rooted := by
    rintro b (ij|⟨a,j⟩) <;> exact P.skeleton.inr_root _
  central := fun b _ => P.adjacent b (.inr mainHub)
  outer := fun b i j => P.adjacent b (.inr (privateHub i j))
  leaf := fun _ _ _ => P.skeleton.root_adj _
  arm := fun b i j =>
    ⟨P.point (b,.inr (.inl (i,j))),P.skeleton.inl_interior _,P.skeleton.root_adj _,
       P.adjacent b (.inl (i,j))⟩
  opposite := by
    intro side hs
    have h := P.skeleton.adj_parent (P.site (hub true)) (by
      simp [site,skeleton,Scaffold.realize,base,top,hub])
    have h₀ : side (P.point (hub false)) ≠ side (P.point (hub true)) := hs _ _ h.symm
    have h₁ := hs _ _ (P.adjacent false (.inr mainHub))
    have h₂ := hs _ _ (P.adjacent true (.inr mainHub))
    change side (P.point (false,.inr (.inr mainHub))) ≠ side (P.point (true,.inr (.inr mainHub)))
    have step : ∀ a b v w : Bool, a ≠ b → a ≠ v → b ≠ w → v ≠ w := by decide
    exact step _ _ _ _ h₀ h₁ h₂

end FromLeft.Plan
