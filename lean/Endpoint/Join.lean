import Endpoint.Plan
import Density.RealizeGraft

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
namespace Endpoint.Plan
open Density BalancedTreePowers Finset
set_option synthInstance.maxSize 512

variable {ρ : ℝ} {u r c : ℕ} (P : Plan ρ u r c)

abbrev Pair (u r : ℕ) := Bool × Site u r
abbrev Arm (u c : ℕ) := Unit ⊕ Bool × Fin u × Fin c
abbrev top : Pair u r := (false,mid)

def parent : Pair u r → Pair u r
  | (b,.inl _) => (b, mid)
  | (_,.inr (.inl _)) => top
  | (b,.inr (.inr (i,_))) => (b,stem i)

def rank (v : Pair u r) : ℕ := (if v.1 then 1 else 0) + level v.2

def load : Pair u r → ℝ
  | (_,.inl _) => P.x
  | (_,.inr (.inl _)) => P.y
  | (_,.inr (.inr _)) => P.h

theorem step (v : Pair u r) (hv : v ≠ top) : rank (parent v) + 1 = rank v := by
  rcases v with ⟨b,i|(_|⟨i,j⟩)⟩
  · rfl
  · cases b
    · exact (hv rfl).elim
    · rfl
  · rfl

theorem strict (v : Pair u r) : 0 < P.load v ∧ P.load v < 1 := by
  rcases v with ⟨b,i|(_|⟨i,j⟩)⟩
  · exact P.stem_range
  · exact P.mid_range
  · exact P.outer_range

def base : Scaffold (Pair u r) where
  top := top
  parent := parent
  height := rank
  top_height := rfl
  step := step
  roots := fun v => leaves v.2
  roots_pos := ⟨top,by change 0 < r-1; have := P.hr; omega⟩
  load := P.load
  range := fun i => ⟨(P.strict i).1.le,(P.strict i).2.le⟩

def attach : Arm u c → Pair u r
  | .inl _ => top
  | .inr (b,i,_) => (b,stem i)

def finish : Arm u c → ℝ
  | .inl _ => 1-2*P.y
  | .inr _ => P.z

def chain : (a : Arm u c) → Chain ρ 0 (P.finish a)
  | .inl _ => P.back
  | .inr _ => P.fan

theorem strict_chain (a : Arm u c) (j : Fin (P.chain a).len) :
    0 < (P.chain a).load (j.val+1) ∧ (P.chain a).load (j.val+1)<1 := by
  cases a
  · exact P.back_range j
  · exact P.fan_range j

def incoming (v : Pair u r) : ℝ :=
  ∑ w, if w ≠ top ∧ parent w = v then P.load w else 0

def extra (v : Pair u r) : ℝ :=
  ∑ a, if attach a = v then P.finish a else 0

theorem incoming_mid (b : Bool) :
    P.incoming (b,mid)=(u:ℝ)*P.x+(if b then 0 else P.y) := by
  cases b <;>
    simp [incoming,mid,top,mainHub,parent,load,stem,Pair,Site,Core,Hub,
      Fintype.sum_prod_type,Fintype.sum_sum_type]
  ring

theorem incoming_stem (b : Bool) (i : Fin u) :
    P.incoming (b,stem i)=((r-1:ℕ):ℝ)*P.h := by
  cases b <;>
    simp [incoming,mid,top,mainHub,parent,load,stem,Pair,Site,Core,Hub,
      Fintype.sum_prod_type,Fintype.sum_sum_type,Finset.sum_ite_irrel]

theorem incoming_outer (b : Bool) (i : Fin u) (j : Fin (r-1)) :
    P.incoming (b,outer i j)=0 := by
  cases b <;>
    simp [incoming,outer,privateHub,mid,top,mainHub,parent,stem,Pair,Site,Core,Hub,
      Fintype.sum_prod_type,Fintype.sum_sum_type]

theorem extra_mid (b : Bool) : P.extra (b,mid)=if b then 0 else 1-2*P.y := by
  cases b <;> simp [extra,attach,finish,Arm,top,stem,mid,Fintype.sum_sum_type]

theorem extra_stem (b : Bool) (i : Fin u) : P.extra (b,stem i)=(c:ℝ)*P.z := by
  cases b <;> simp [extra,attach,finish,Arm,top,stem,mid,Fintype.sum_sum_type,
    Fintype.sum_prod_type,Finset.sum_ite_irrel]

theorem extra_outer (b : Bool) (i : Fin u) (j : Fin (r-1)) : P.extra (b,outer i j)=0 := by
  cases b <;> simp [extra,attach,Arm,top,stem,mid,outer,mainHub,privateHub,Fintype.sum_sum_type]

theorem paid (v : Pair u r) :
    (P.base.roots v:ℝ) + (if v=P.base.top then 0 else 1-P.base.load v) +
      (∑ w, if w ≠ P.base.top ∧ P.base.parent w = v then P.base.load w else 0) +
      (∑ a, if attach a = v then P.finish a else 0) = ρ := by
  change (leaves v.2:ℝ)+(if v=top then 0 else 1-P.load v)+P.incoming v+P.extra v=ρ
  rcases v with ⟨b,i|(_|⟨i,j⟩)⟩
  · rw [P.incoming_stem b i,P.extra_stem b i]
    simpa [leaves,load,top,mid] using P.stem_eq
  · rw [P.incoming_mid b,P.extra_mid b]
    cases b <;> simp [top,mid,mainHub,load,leaves] <;> linarith [P.mid_eq]
  · rw [P.incoming_outer b i j,P.extra_outer b i j]
    simpa [leaves,load,top,mid,mainHub] using P.outer_eq

abbrev FullSite := Scaffold.Graft (B:=Pair u r) P.finish P.chain
def skeleton := P.base.realize P.finish P.chain attach P.paid

instance (priority := 2000) fullSiteDecEq :
    DecidableEq (Scaffold.Graft (B:=Pair u r) P.finish P.chain) :=
  inferInstanceAs (DecidableEq (Pair u r ⊕ ((a : Arm u c) × Fin (P.chain a).len)))

theorem interior : P.skeleton.interiorLoads := by
  rintro (i|⟨a,j⟩) _
  · exact P.strict i
  · exact P.strict_chain a j

end Endpoint.Plan
