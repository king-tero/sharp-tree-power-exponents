import Density.RealizeGraft

noncomputable section
namespace Density.Recipe
open Finset
open scoped Classical
variable {ρ : ℝ} {u g r : ℕ} (F : Recipe ρ u g r)

abbrev Site := (Bool × Core u g) ⊕ Fin F.connector.len

instance (priority := 2000) siteDecEq : DecidableEq F.Site :=
  inferInstanceAs (DecidableEq ((Bool × Core u g) ⊕ Fin F.connector.len))

def central (b : Bool) : F.Site := .inl (b,.inr mainHub)
def stemSite (b : Bool) (i : Fin u) : F.Site := .inl (b,.inl i)
def privateSite (b : Bool) (i : Fin u) (j : Fin g) : F.Site := .inl (b,.inr (privateHub i j))

def coreDepth : Core u g→ℕ
  | .inl _ => 1
  | .inr (.inl _) => 0
  | .inr (.inr _) => 2

def offset (b : Bool) : ℕ := if b then F.connector.len+1 else 0

def parent : F.Site→F.Site
  | .inl (b,.inl _) => F.central b
  | .inl (b,.inr (.inl _)) => if b then .inr ⟨0,F.connector.pos⟩ else F.central false
  | .inl (b,.inr (.inr (i,_))) => F.stemSite b i
  | .inr j => match F.connector.next j with
    | none => F.central false
    | some k => .inr k

def height : F.Site→ℕ
  | .inl (b,a) => F.offset b+coreDepth a
  | .inr j => F.connector.len-j.val

def rootCount : F.Site→ℕ
  | .inl (_,.inl _) => 0
  | .inl (_,.inr _) => r
  | .inr j => F.connector.roots j

def load : F.Site→ℝ
  | .inl (_,.inl _) => stemMass ρ F.addX g r
  | .inl (b,.inr (.inl _)) => if b then 1 else 0
  | .inl (_,.inr (.inr _)) => hubMass ρ r
  | .inr j => F.connector.load (j.val+1)

theorem parent_step (v : F.Site) (hv : v≠F.central false) : F.height (F.parent v)+1=F.height v := by
  rcases v with ⟨b,a⟩ | j
  · rcases a with i | hub
    · simp [parent,height,central,coreDepth]
    · rcases hub with un | ⟨i,j⟩
      · cases b
        · exact False.elim (hv (by cases un; rfl))
        · simp [parent,height,offset,coreDepth]
      · simp [parent,height,stemSite,coreDepth]
  · cases h : F.connector.next j with
    | none =>
      have hj := (F.connector.next_none j).mp h
      have hb := j.isLt
      simp only [parent,h,height,central,offset,coreDepth,Bool.false_eq_true,ite_false,zero_add]
      omega
    | some k =>
      have hj := (F.connector.next_some k j).mp h
      have hb := j.isLt
      have hk := k.isLt
      simp only [parent,h,height]
      omega

def scaffold : Scaffold F.Site where
  top := F.central false
  parent := F.parent
  height := F.height
  top_height := by simp [central,height,offset,coreDepth]
  step := F.parent_step
  roots := F.rootCount
  roots_pos := ⟨F.central false,by have := F.r_ge; simp [central,rootCount]; omega⟩
  load := F.load
  range := by
    rintro (⟨b,a⟩|j)
    · rcases a with i | hub
      · exact F.stem
      · rcases hub with un | ⟨i,j⟩
        · cases b <;> simp [load]
        · exact F.hub
    · exact F.connector.range _ (by have := j.isLt; omega)

abbrev Arm (c : ℕ) := Bool × ((Fin u × (Fin c ⊕ Unit)) ⊕ Unit)

instance (priority := 2000) armDecEq (c : ℕ) : DecidableEq (Arm (u:=u) c) :=
  inferInstanceAs (DecidableEq (Bool × ((Fin u × (Fin c ⊕ Unit)) ⊕ Unit)))

def armEnd {c : ℕ} : Arm (u:=u) c→ℝ
  | (_, .inl (_, .inl _)) => 0
  | (_, .inl (_, .inr _)) => F.addX
  | (_, .inr _) => F.addB

def armChain {c : ℕ} : (a : Arm (u:=u) c)→Chain ρ 0 (F.armEnd a)
  | (_, .inl (_, .inl _)) => F.z
  | (_, .inl (_, .inr _)) => F.x
  | (_, .inr _) => F.b

def attach {c : ℕ} : Arm (u:=u) c→F.Site
  | (b,.inl (i,_)) => F.stemSite b i
  | (b,.inr _) => F.central b

end Density.Recipe
