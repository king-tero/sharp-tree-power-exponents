import Endpoint.Join
import Endpoint.Shape

/-! The two copies of the core have opposite orientations in every embedding. -/
noncomputable section
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency.types false
namespace Endpoint.Plan
open Bands Density BalancedTreePowers

variable {ρ : ℝ} {u r c : ℕ} (P : Plan ρ u r c)
abbrev Vertex := P.skeleton.Vertex

def coreSite (b : Bool) (i : Site u r) : P.FullSite := .inl (b,i)
def coreVertex (b : Bool) (i : Site u r) : P.Vertex := .inl (P.coreSite b i)

def bundle (b : Bool) (x : (core u r).X) (j : Fin c) : Arm u c :=
  .inr (b,(stemEquiv u r).symm x,j)

def armLast (b : Bool) (x : (core u r).X) (j : Fin c) : P.FullSite :=
  .inr ⟨bundle b x j,P.fan.last⟩

def bundleRoot (b : Bool) (x : (core u r).X) (j : Fin c) : P.Vertex :=
  .inr ⟨P.armLast b x j,⟨0,P.fan_mark P.fan.last⟩⟩

def hubLeaf (b : Bool) (y : (core u r).Y) (l : Fin ((core u r).arity y)) : P.Vertex :=
  .inr ⟨P.coreSite b y.val,l⟩

def rootVertex (b : Bool) : (core u r).Roots c → P.Vertex
  | .inl (x,j) => P.bundleRoot b x j
  | .inr ⟨y,l⟩ => P.hubLeaf b y l

def decodeRoot : P.Vertex → Option ((core u r).Roots c)
  | .inr ⟨.inl (_,i),l⟩ => if hi : kind i = true then some (.inr ⟨⟨i,hi⟩,l⟩) else none
  | .inr ⟨.inr ⟨.inr (_,i,j),_⟩,_⟩ => some (.inl (stemEquiv u r i,j))
  | _ => none

@[simp] theorem decode_root (b : Bool) (a : (core u r).Roots c) :
    P.decodeRoot (P.rootVertex b a) = some a := by
  rcases a with ⟨x,j⟩ | ⟨y,l⟩
  · change some (Sum.inl ((stemEquiv u r) ((stemEquiv u r).symm x),j)) = _
    rw [Equiv.apply_symm_apply]
  · have hy : kind y.val = true := y.property
    simp [decodeRoot,rootVertex,hubLeaf,coreSite,hy]

theorem root_inj (b : Bool) : Function.Injective (P.rootVertex b) := by
  intro a z h
  simpa only [P.decode_root,Option.some.injEq] using congrArg P.decodeRoot h

theorem core_inj (b : Bool) : Function.Injective (P.coreVertex b) := by
  intro a z h
  simpa only [coreVertex,coreSite,Sum.inl.injEq,Prod.mk.injEq,true_and] using h

theorem edge (b : Bool) (i : Site u r) (hi : i ≠ mid) :
    P.skeleton.tree.tree.Adj (P.coreVertex b i) (P.coreVertex b (up i)) := by
  have h := P.skeleton.adj_parent (P.coreSite b i) (by
    simp [coreSite,skeleton,Scaffold.realize,base,top,hi])
  rcases i with i|(_|⟨i,j⟩)
  · exact h
  · exact (hi rfl).elim
  · exact h

theorem arm_parent (b : Bool) (x : (core u r).X) (j : Fin c) :
    P.skeleton.parent (P.armLast b x j) = P.coreSite b x.val := by
  have hx : stem ((stemEquiv u r).symm x) = x.val :=
    congrArg Subtype.val (Equiv.apply_symm_apply (stemEquiv u r) x)
  simp [skeleton,Scaffold.realize,Scaffold.parentG,armLast,bundle,chain,attach,coreSite,hx]
  dsimp only [finish]
  rw [P.fan.next_last]

theorem arm (b : Bool) (x : (core u r).X) (j : Fin c) :
    ∃ w ∈ P.skeleton.tree.interior,
      P.skeleton.tree.tree.Adj (P.bundleRoot b x j) w ∧
      P.skeleton.tree.tree.Adj (P.coreVertex b x.val) w := by
  refine ⟨.inl (P.armLast b x j),P.skeleton.inl_interior _,?_,?_⟩
  · exact P.skeleton.root_adj _
  · have h := P.skeleton.adj_parent (P.armLast b x j) (by
      simp [armLast,skeleton,Scaffold.realize])
    rw [P.arm_parent] at h
    exact h.symm

def fragment : Bands.Fragment P.skeleton.tree (core u r) c where
  base := P.coreVertex
  root := P.rootVertex
  base_inj := P.core_inj
  root_inj := P.root_inj
  interior := fun _ _ => P.skeleton.inl_interior _
  rooted := by
    intro b a
    rcases a with ⟨x,j⟩ | ⟨y,l⟩ <;> exact P.skeleton.inr_root _
  edge := P.edge
  leaf := fun _ _ _ => P.skeleton.root_adj _
  arm := P.arm
  opposite := by
    intro side hs
    have h := P.skeleton.adj_parent (P.coreSite true mid) (by
      simp [coreSite,skeleton,Scaffold.realize,base,top])
    exact hs _ _ h.symm

end Endpoint.Plan
