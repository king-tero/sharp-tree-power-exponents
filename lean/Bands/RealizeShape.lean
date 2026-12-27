import Bands.Basic
import Density.RecipeChains

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
namespace Bands
open Density Finset
open scoped Classical

structure Plan (ρ : ℝ) (r : ℕ) where
  branch : Branch ρ r true (hubMass ρ r)
  r_ge : 2≤r
  z : Chain ρ 0 0
  z_mark : z.marked
  correction : Chain ρ 0 (1-hubMass ρ r)
  connector : Chain ρ 1 0
  even : Even connector.len

namespace Plan
variable {ρ : ℝ} {r : ℕ} (P : Plan ρ r)

abbrev Site := (Bool × P.branch.V) ⊕ Fin P.connector.len
instance (priority := 2000) siteDecEq : DecidableEq P.Site :=
  inferInstanceAs (DecidableEq ((Bool × P.branch.V) ⊕ Fin P.connector.len))

def central (b : Bool) : P.Site := .inl (b,P.branch.top)
def copySite (b : Bool) (i : P.branch.V) : P.Site := .inl (b,i)
def offset (b : Bool) : ℕ := if b then P.connector.len+1 else 0

def parent : P.Site→P.Site
  | .inl (b,i) => if i=P.branch.top then
      if b then .inr ⟨0,P.connector.pos⟩ else P.central false
    else .inl (b,P.branch.parent i)
  | .inr j => match P.connector.next j with
    | none => P.central false
    | some k => .inr k

def height : P.Site→ℕ
  | .inl (b,i) => P.offset b+P.branch.height i
  | .inr j => P.connector.len-j.val

def rootCount : P.Site→ℕ
  | .inl (_,i) => if P.branch.kind i then r else 0
  | .inr j => P.connector.roots j

def load : P.Site→ℝ
  | .inl (b,i) => if i=P.branch.top then if b then 1 else 0 else P.branch.load i
  | .inr j => P.connector.load (j.val+1)

theorem parent_step (v : P.Site) (hv : v≠P.central false) :
    P.height (P.parent v)+1=P.height v := by
  rcases v with ⟨b,i⟩ | j
  · by_cases hi : i=P.branch.top
    · subst i
      cases b
      · exact False.elim (hv rfl)
      · simp [parent,height,offset,P.branch.top_height]
    · have h := P.branch.step i hi
      simp [parent,hi,height]
      omega
  · cases h : P.connector.next j with
    | none =>
      have hj := (P.connector.next_none j).mp h
      have hb := j.isLt
      simp only [parent,h,height,central,offset,Bool.false_eq_true,ite_false,P.branch.top_height,add_zero]
      omega
    | some k =>
      have hj := (P.connector.next_some k j).mp h
      have hb := j.isLt
      have hk := k.isLt
      simp only [parent,h,height]
      omega

def scaffold : Scaffold P.Site where
  top := P.central false
  parent := P.parent
  height := P.height
  top_height := by simp [central,height,offset,P.branch.top_height]
  step := P.parent_step
  roots := P.rootCount
  roots_pos := ⟨P.central false,by have := P.r_ge; simp [central,rootCount,P.branch.kind_top]; omega⟩
  load := P.load
  range := by
    rintro (⟨b,i⟩|j)
    · by_cases hi : i=P.branch.top
      · subst i; cases b <;> simp [load]
      · simpa [load,hi] using P.branch.range i
    · exact P.connector.range _ (by have := j.isLt; omega)

abbrev Arm (c : ℕ) := Bool × ((P.branch.X × Fin c) ⊕ Unit)
instance (priority := 2000) armDecEq (c : ℕ) : DecidableEq (P.Arm c) :=
  inferInstanceAs (DecidableEq (Bool × ((P.branch.X × Fin c) ⊕ Unit)))

def armEnd {c : ℕ} : P.Arm c→ℝ
  | (_, .inl _) => 0
  | (_, .inr _) => 1-hubMass ρ r

def armChain {c : ℕ} : (a : P.Arm c)→Chain ρ 0 (P.armEnd a)
  | (_, .inl _) => P.z
  | (_, .inr _) => P.correction

def attach {c : ℕ} : P.Arm c→P.Site
  | (b,.inl (x,_)) => P.copySite b x.val
  | (b,.inr _) => P.central b

end Plan
end Bands
