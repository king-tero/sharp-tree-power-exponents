import Caterpillar.CompletePlan

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
namespace Caterpillar.Body.Completion
open Density Finset BalancedTreePowers
open scoped Classical
variable {ρ : ℝ} {B : Caterpillar.Body ρ} {c n : ℕ} (P : B.Completion c n)

abbrev FullSite := Scaffold.Graft (B:=P.Site) P.finish P.chain
abbrev Vertex := P.skeleton.Vertex

def coreSite (i : B.V) : P.FullSite := .inl (.inl i)
def coreVertex (i : B.V) : P.Vertex := .inl (P.coreSite i)
def zeroArm (v : OldBare (B:=B)) (l : Fin c) : P.Arm := .inr (.inl (v,l))
def armLast (v : OldBare (B:=B)) (l : Fin c) : P.FullSite := .inr ⟨P.zeroArm v l,P.zero.last⟩

def rootVertex : B.pattern.Root c → P.Vertex
  | ⟨i,l⟩ => if h : B.sc.roots i=0 then
      .inr ⟨P.armLast ⟨i,h⟩ ⟨l.val,by simpa only [pattern,Filters.slots,h,ite_true,ite_false] using l.isLt⟩,
        ⟨0,P.zero_mark P.zero.last⟩⟩
    else .inr ⟨P.coreSite i,⟨l.val,by change l.val < B.sc.roots i; simpa only [pattern,Filters.slots,h,ite_true,ite_false] using l.isLt⟩⟩

def decode : P.Vertex → Option (B.V × ℕ)
  | .inr ⟨.inl (.inl i),l⟩ => some (i,l.val)
  | .inr ⟨.inr ⟨.inr (.inl (v,l)),_⟩,_⟩ => some (v.val,l.val)
  | _ => none

theorem decode_root (a : B.pattern.Root c) : P.decode (P.rootVertex a)=some (a.1,a.2.val) := by
  rcases a with ⟨i,l⟩
  by_cases h : B.sc.roots i=0 <;> simp [rootVertex,h,decode,armLast,zeroArm,coreSite] <;> rfl

theorem root_injective : Function.Injective P.rootVertex := by
  intro a b h
  have he := congrArg P.decode h
  rw [P.decode_root,P.decode_root] at he
  have hp := Option.some.inj he
  have h₁ := congrArg Prod.fst hp
  rcases a with ⟨i,l⟩
  rcases b with ⟨j,m⟩
  change i=j at h₁
  subst j
  have hl : l=m := Fin.ext (congrArg Prod.snd hp)
  cases hl
  rfl

theorem core_injective : Function.Injective P.coreVertex := by
  intro a b h
  exact Sum.inl.inj (Sum.inl.inj (Sum.inl.inj h))

theorem edge_adj (i : B.V) (hi : i≠B.sc.top) :
    P.skeleton.tree.tree.Adj (P.coreVertex i) (P.coreVertex (B.sc.parent i)) := by
  apply P.skeleton.adj_parent (P.coreSite i)
  simpa [coreSite,skeleton,Scaffold.realize,scaffold] using hi

theorem arm_parent (v : OldBare (B:=B)) (l : Fin c) :
    P.skeleton.parent (P.armLast v l)=P.coreSite v.val := by
  change P.scaffold.parentG P.finish P.chain P.attach (P.armLast v l)=P.coreSite v.val
  dsimp [Scaffold.parentG,armLast,zeroArm,chain,attach,coreSite,finish]
  rw [P.zero.next_last]

def fragment : B.pattern.Fragment P.skeleton.tree c where
  base := P.coreVertex
  root := P.rootVertex
  base_inj := P.core_injective
  root_inj := P.root_injective
  interior := fun _ => P.skeleton.inl_interior _
  rooted := by
    rintro ⟨i,l⟩
    by_cases h : B.sc.roots i=0 <;> simp only [rootVertex,h,dite_true,dite_false]
      <;> exact P.skeleton.inr_root _
  edge := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := (B.pattern_edge_iff x).mp hx
    rw [h₂]
    exact P.edge_adj x.1 h₁
  near := by
    intro i l hi
    have hn : B.sc.roots i≠0 := hi
    simp only [rootVertex,hn,dite_false]
    exact P.skeleton.root_adj _
  far := by
    intro i l hi
    have hz : B.sc.roots i=0 := hi
    let v : OldBare (B:=B) := ⟨i,hz⟩
    let j : Fin c := ⟨l.val,by simpa only [pattern,Filters.slots,hz,ite_true] using l.isLt⟩
    refine ⟨.inl (P.armLast v j),P.skeleton.inl_interior _,?_,?_⟩
    · simp only [rootVertex,hz,dite_true]
      exact P.skeleton.root_adj _
    · have h := P.skeleton.adj_parent (P.armLast v j) (by
        simp [armLast,skeleton,Scaffold.realize])
      rw [P.arm_parent] at h
      exact h.symm

theorem bareCount : Envelope.bareCount P.skeleton.tree = B.bare+n := by
  rw [P.skeleton.bareCount_eq,Finset.card_filter]
  change (∑ v : P.FullSite, if P.scaffold.rootsG P.finish P.chain v=0 then 1 else 0)=_
  rw [Fintype.sum_sum_type]
  have hmark (a : P.Arm) (j : Fin (P.chain a).len) : ¬(P.chain a).roots j=0 :=
    Nat.ne_of_gt (P.marked a j)
  simp only [Scaffold.rootsG,hmark,ite_false,
    Finset.sum_const_zero,add_zero]
  rw [Fintype.sum_sum_type]
  simp only [scaffold,ite_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  congr 1
  exact (Finset.card_filter _ _).symm

end Caterpillar.Body.Completion
