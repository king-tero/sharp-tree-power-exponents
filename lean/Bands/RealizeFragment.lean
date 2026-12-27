import Bands.RealizeMass

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
namespace Bands.Plan
open Density BalancedTreePowers
open scoped Classical
variable {ρ : ℝ} {r : ℕ} (P : Plan ρ r) (c : ℕ)

abbrev FullSite := Scaffold.Graft (B:=P.Site) (P.armEnd (c:=c)) (P.armChain (c:=c))
abbrev FullVertex := (P.skeleton c).Vertex

def coreSite (b : Bool) (i : P.branch.V) : P.FullSite c := .inl (.inl (b,i))
def coreVertex (b : Bool) (i : P.branch.V) : P.FullVertex c := .inl (P.coreSite c b i)

def zeroArm (b : Bool) (x : P.branch.X) (j : Fin c) : P.Arm c := (b,.inl (x,j))

def armLast (b : Bool) (x : P.branch.X) (j : Fin c) : P.FullSite c :=
  .inr ⟨P.zeroArm c b x j,P.z.last⟩

def bundleRoot (b : Bool) (x : P.branch.X) (j : Fin c) : P.FullVertex c :=
  .inr ⟨P.armLast c b x j,⟨0,P.z_mark P.z.last⟩⟩

@[simp] theorem roots_core (b : Bool) (i : P.branch.V) :
    (P.skeleton c).roots (P.coreSite c b i)=if P.branch.kind i then r else 0 := rfl

def hubLeaf (b : Bool) (y : P.branch.Y) (l : Fin r) : P.FullVertex c :=
  .inr ⟨P.coreSite c b y.val,⟨l.val,by simpa only [P.roots_core,y.property,ite_true] using l.isLt⟩⟩

def rootVertex (b : Bool) : P.branch.pattern.Roots c→P.FullVertex c
  | .inl (x,j) => P.bundleRoot c b x j
  | .inr ⟨y,l⟩ => P.hubLeaf c b y l

def decodeRoot : P.FullVertex c→Option (P.branch.pattern.Roots c)
  | .inr ⟨.inl (.inl (_,i)),l⟩ => if hi : P.branch.kind i=true then
      some (.inr ⟨⟨i,hi⟩,⟨l.val,by
        have hl := l.isLt
        change l.val<(if P.branch.kind i then r else 0) at hl
        change l.val < r
        simpa only [hi,ite_true] using hl⟩⟩) else none
  | .inr ⟨.inr ⟨(_, .inl (x,j)),_⟩,_⟩ => some (.inl (x,j))
  | _ => none

@[simp] theorem decode_root (b : Bool) (a : P.branch.pattern.Roots c) :
    P.decodeRoot c (P.rootVertex c b a)=some a := by
  rcases a with ⟨x,j⟩ | ⟨y,l⟩
  · rfl
  · have hy : P.branch.kind y.val = true := y.property
    simp [decodeRoot,rootVertex,hubLeaf,coreSite,hy]

theorem rootVertex_injective (b : Bool) : Function.Injective (P.rootVertex c b) := by
  intro a z h
  have hd := congrArg (P.decodeRoot c) h
  simpa only [P.decode_root,Option.some.injEq] using hd

theorem coreVertex_injective (b : Bool) : Function.Injective (P.coreVertex c b) := by
  intro a z h
  simpa only [coreVertex,coreSite,Sum.inl.injEq,Prod.mk.injEq,true_and] using h

theorem core_parent (b : Bool) (i : P.branch.V) (hi : i≠P.branch.top) :
    (P.skeleton c).parent (P.coreSite c b i)=P.coreSite c b (P.branch.parent i) := by
  simp [coreSite,skeleton,Scaffold.realize,Scaffold.parentG,scaffold,parent,hi]

theorem edge_adj (b : Bool) (i : P.branch.V) (hi : i≠P.branch.top) :
    (P.skeleton c).tree.tree.Adj (P.coreVertex c b i) (P.coreVertex c b (P.branch.parent i)) := by
  have h := (P.skeleton c).adj_parent (P.coreSite c b i) (by
    simp [coreSite,skeleton,Scaffold.realize,scaffold,central,hi])
  rw [P.core_parent c b i hi] at h
  exact h

theorem leaf_adj (b : Bool) (y : P.branch.Y) (l : Fin r) :
    (P.skeleton c).tree.tree.Adj (P.hubLeaf c b y l) (P.coreVertex c b y.val) :=
  (P.skeleton c).root_adj _

theorem arm_parent (b : Bool) (x : P.branch.X) (j : Fin c) :
    (P.skeleton c).parent (P.armLast c b x j)=P.coreSite c b x.val := by
  simp [skeleton,Scaffold.realize,Scaffold.parentG,armLast,zeroArm,armChain,attach,coreSite,copySite]
  dsimp only [armEnd]
  rw [P.z.next_last]

theorem arm_adj (b : Bool) (x : P.branch.X) (j : Fin c) :
    ∃ w∈(P.skeleton c).tree.interior,
      (P.skeleton c).tree.tree.Adj (P.bundleRoot c b x j) w ∧
      (P.skeleton c).tree.tree.Adj (P.coreVertex c b x.val) w := by
  refine ⟨.inl (P.armLast c b x j),(P.skeleton c).inl_interior _,?_,?_⟩
  · exact (P.skeleton c).root_adj _
  · have h := (P.skeleton c).adj_parent (P.armLast c b x j) (by
      simp [armLast,skeleton,Scaffold.realize])
    rw [P.arm_parent] at h
    exact h.symm

theorem opposite (side : P.FullVertex c→Bool)
    (hs : ∀ v w,(P.skeleton c).tree.tree.Adj v w→side v≠side w) :
    side (P.coreVertex c false P.branch.top)≠side (P.coreVertex c true P.branch.top) := by
  apply (P.skeleton c).opposite side hs
  · change P.height (P.central false)%2=0
    simp [height,central,offset,P.branch.top_height]
  · change P.height (P.central true)%2=1
    simp only [height,central,offset,P.branch.top_height,ite_true,add_zero]
    obtain ⟨n,hn⟩ := P.even
    omega

def fragment : Fragment (P.skeleton c).tree P.branch.pattern c where
  base := P.coreVertex c
  root := P.rootVertex c
  base_inj := P.coreVertex_injective c
  root_inj := P.rootVertex_injective c
  interior := fun _ _ => (P.skeleton c).inl_interior _
  rooted := by
    intro b a
    rcases a with ⟨x,j⟩ | ⟨y,l⟩
    · exact (P.skeleton c).inr_root _
    · exact (P.skeleton c).inr_root _
  edge := P.edge_adj c
  leaf := P.leaf_adj c
  arm := P.arm_adj c
  opposite := P.opposite c

end Bands.Plan
