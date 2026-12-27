import Density.RealizeMass

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
namespace Density.Recipe
open BalancedTreePowers
open scoped Classical
variable {ρ : ℝ} {u g r : ℕ} (F : Recipe ρ u g r) (c : ℕ)

abbrev FullSite := Scaffold.Graft (B:=F.Site) (F.armEnd (c:=c)) (F.armChain (c:=c))
abbrev FullVertex := (F.skeleton c).Vertex

def coreSite (b : Bool) (a : Core u g) : F.FullSite c := .inl (.inl (b,a))
def coreVertex (b : Bool) (a : Core u g) : F.FullVertex c := .inl (F.coreSite c b a)

def zeroArm (b : Bool) (i : Fin u) (j : Fin c) : Arm (u:=u) c := (b,.inl (i,.inl j))

def armLast (b : Bool) (i : Fin u) (j : Fin c) : F.FullSite c :=
  .inr ⟨zeroArm c b i j,F.z.last⟩

def bundleRoot (b : Bool) (i : Fin u) (j : Fin c) : F.FullVertex c :=
  .inr ⟨F.armLast c b i j,⟨0,F.z_mark F.z.last⟩⟩

def hubLeaf (b : Bool) (y : Hub u g) (l : Fin r) : F.FullVertex c :=
  .inr ⟨F.coreSite c b (.inr y),l⟩

def rootVertex (b : Bool) : Roots u g r c→F.FullVertex c
  | .inl (i,j) => F.bundleRoot c b i j
  | .inr (y,l) => F.hubLeaf c b y l

def decodeRoot : F.FullVertex c→Option (Roots u g r c)
  | .inr ⟨.inl (.inl (_, .inr y)),l⟩ => some (.inr (y,l))
  | .inr ⟨.inr ⟨(_, .inl (i,.inl j)),_⟩,_⟩ => some (.inl (i,j))
  | _ => none

@[simp] theorem decode_root (b : Bool) (a : Roots u g r c) :
    F.decodeRoot c (F.rootVertex c b a)=some a := by
  rcases a with ⟨i,j⟩ | ⟨y,l⟩ <;> rfl

theorem rootVertex_injective (b : Bool) : Function.Injective (F.rootVertex c b) := by
  intro a z h
  have hd := congrArg (F.decodeRoot c) h
  simpa only [F.decode_root,Option.some.injEq] using hd

theorem coreVertex_injective (b : Bool) : Function.Injective (F.coreVertex c b) := by
  intro a z h
  simpa only [coreVertex,coreSite,Sum.inl.injEq,Prod.mk.injEq,true_and] using h

theorem central_adj (b : Bool) (i : Fin u) :
    (F.skeleton c).tree.tree.Adj (F.coreVertex c b (.inl i)) (F.coreVertex c b (.inr mainHub)) := by
  apply (F.skeleton c).adj_parent (F.coreSite c b (.inl i))
  simp [coreSite,skeleton,Scaffold.realize,scaffold,central]

theorem outer_adj (b : Bool) (i : Fin u) (j : Fin g) :
    (F.skeleton c).tree.tree.Adj (F.coreVertex c b (.inl i))
      (F.coreVertex c b (.inr (privateHub i j))) := by
  apply SimpleGraph.Adj.symm
  apply (F.skeleton c).adj_parent (F.coreSite c b (.inr (privateHub i j)))
  simp [coreSite,skeleton,Scaffold.realize,scaffold,central,privateHub]

theorem leaf_adj (b : Bool) (y : Hub u g) (l : Fin r) :
    (F.skeleton c).tree.tree.Adj (F.hubLeaf c b y l) (F.coreVertex c b (.inr y)) :=
  (F.skeleton c).root_adj _

theorem arm_parent (b : Bool) (i : Fin u) (j : Fin c) :
    (F.skeleton c).parent (F.armLast c b i j)=F.coreSite c b (.inl i) := by
  simp [skeleton,Scaffold.realize,Scaffold.parentG,armLast,zeroArm,armChain,attach,coreSite,stemSite]
  dsimp only [armEnd]
  rw [F.z.next_last]

theorem arm_adj (b : Bool) (i : Fin u) (j : Fin c) :
    ∃ w∈(F.skeleton c).tree.interior,
      (F.skeleton c).tree.tree.Adj (F.bundleRoot c b i j) w ∧
      (F.skeleton c).tree.tree.Adj (F.coreVertex c b (.inl i)) w := by
  refine ⟨.inl (F.armLast c b i j),(F.skeleton c).inl_interior _,?_,?_⟩
  · exact (F.skeleton c).root_adj _
  · have h := (F.skeleton c).adj_parent (F.armLast c b i j) (by
      simp [armLast,skeleton,Scaffold.realize])
    rw [F.arm_parent] at h
    exact h.symm

theorem opposite (side : F.FullVertex c→Bool)
    (hs : ∀ v w,(F.skeleton c).tree.tree.Adj v w→side v≠side w) :
    side (F.coreVertex c false (.inr mainHub))≠side (F.coreVertex c true (.inr mainHub)) := by
  apply (F.skeleton c).opposite side hs
  · change F.height (F.central false)%2=0
    simp [height,central,offset,coreDepth]
  · change F.height (F.central true)%2=1
    simp only [height,central,offset,coreDepth,ite_true,add_zero]
    obtain ⟨n,hn⟩ := F.even
    omega

def fragment : Fragment (F.skeleton c).tree u g r c where
  base := F.coreVertex c
  root := F.rootVertex c
  base_inj := F.coreVertex_injective c
  root_inj := F.rootVertex_injective c
  interior := fun _ _ => (F.skeleton c).inl_interior _
  rooted := by
    intro b a
    rcases a with ⟨i,j⟩ | ⟨y,l⟩
    · exact (F.skeleton c).inr_root _
    · exact (F.skeleton c).inr_root _
  central := F.central_adj c
  outer := F.outer_adj c
  leaf := F.leaf_adj c
  arm := F.arm_adj c
  opposite := F.opposite c

end Density.Recipe
