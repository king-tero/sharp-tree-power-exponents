import Density.RealizeChains

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
namespace Density
open Finset
open scoped Classical

structure Scaffold (B : Type) [Fintype B] [DecidableEq B] where
  top : B
  parent : B→B
  height : B→ℕ
  top_height : height top=0
  step : ∀ b,b≠top→height (parent b)+1=height b
  roots : B→ℕ
  roots_pos : ∃ b,0<roots b
  load : B→ℝ
  range : ∀ b,0≤load b ∧ load b≤1

namespace Scaffold
variable {B A : Type} [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A]
variable {ρ : ℝ} (S : Scaffold B) (finish : A→ℝ) (P : ∀ a,Chain ρ 0 (finish a)) (attach : A→B)

abbrev Graft := B ⊕ ((a : A) × Fin (P a).len)

def parentG : Graft (B:=B) finish P→Graft (B:=B) finish P
  | .inl b => .inl (S.parent b)
  | .inr ⟨a,j⟩ => match (P a).next j with
    | none => .inl (attach a)
    | some k => .inr ⟨a,k⟩

def heightG : Graft (B:=B) finish P→ℕ
  | .inl b => S.height b
  | .inr ⟨a,j⟩ => S.height (attach a)+(P a).len-j.val

def rootsG : Graft (B:=B) finish P→ℕ
  | .inl b => S.roots b
  | .inr ⟨a,j⟩ => (P a).roots j

def loadG : Graft (B:=B) finish P→ℝ
  | .inl b => S.load b
  | .inr ⟨a,j⟩ => (P a).load (j.val+1)

omit [Fintype A] [DecidableEq A] in
theorem stepG (v : Graft (B:=B) finish P) (hv : v≠.inl S.top) :
    S.heightG finish P attach (S.parentG finish P attach v)+1=S.heightG finish P attach v := by
  cases v with
  | inl b => exact S.step b (by simpa using hv)
  | inr v =>
    rcases v with ⟨a,j⟩
    cases hn : (P a).next j with
    | none =>
      have h := ((P a).next_none j).mp hn
      have hj := j.isLt
      simp only [parentG,hn,heightG]
      omega
    | some k =>
      have h := ((P a).next_some k j).mp hn
      have hj := j.isLt
      have hk := k.isLt
      simp only [parentG,hn,heightG]
      omega

def graft : Scaffold (Graft (B:=B) finish P) where
  top := .inl S.top
  parent := S.parentG finish P attach
  height := S.heightG finish P attach
  top_height := S.top_height
  step := S.stepG finish P attach
  roots := S.rootsG finish P
  roots_pos := by obtain ⟨b,hb⟩ := S.roots_pos; exact ⟨.inl b,hb⟩
  load := S.loadG finish P
  range := by
    rintro (b|⟨a,j⟩)
    · exact S.range b
    · exact (P a).range _ (by have := j.isLt; omega)

omit [Fintype A] [DecidableEq A] in
@[simp] theorem parentG_inl (b : B) : S.parentG finish P attach (.inl b)=.inl (S.parent b) := rfl

omit [Fintype A] [DecidableEq A] in
theorem parentG_base (a : A) (j : Fin (P a).len) (b : B) :
    S.parentG finish P attach (.inr ⟨a,j⟩)=.inl b ↔ (P a).next j=none ∧ attach a=b := by
  cases h : (P a).next j <;> simp [parentG,h]

omit [Fintype A] [DecidableEq A] in
theorem parentG_same (a : A) (i j : Fin (P a).len) :
    S.parentG finish P attach (.inr ⟨a,i⟩)=.inr ⟨a,j⟩ ↔ (P a).next i=some j := by
  cases h : (P a).next i <;> simp [parentG,h]

omit [Fintype A] [DecidableEq A] in
theorem parentG_other {a b : A} (hab : a≠b) (i : Fin (P a).len) (j : Fin (P b).len) :
    S.parentG finish P attach (.inr ⟨a,i⟩)≠.inr ⟨b,j⟩ := by
  cases h : (P a).next i with
  | none => simp [parentG,h]
  | some k =>
    intro he
    simp only [parentG,h] at he
    have hs : (Sigma.mk a k : (a : A) × Fin (P a).len)=⟨b,j⟩ := Sum.inr.inj he
    exact hab (congrArg Sigma.fst hs)

theorem incoming_base (b : B) :
    (∑ v : Graft (B:=B) finish P, if v≠.inl S.top ∧ S.parentG finish P attach v=.inl b then S.loadG finish P v else 0)=
      (∑ j : B,if j≠S.top ∧ S.parent j=b then S.load j else 0)+
      ∑ a,if attach a=b then finish a else 0 := by
  simp only [Fintype.sum_sum_type,Fintype.sum_sigma,parentG_inl,loadG,
    ne_eq,Sum.inl.injEq,Sum.inr_ne_inl,not_false_eq_true,true_and]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  simp_rw [S.parentG_base finish P attach]
  by_cases ha : attach a=b
  · simpa [ha,(P a).finish] using (P a).flow_none
  · simp [ha]

theorem incoming_chain (a : A) (j : Fin (P a).len) :
    (∑ v : Graft (B:=B) finish P,if v≠.inl S.top ∧ S.parentG finish P attach v=.inr ⟨a,j⟩ then S.loadG finish P v else 0)=
      if j.val=0 then 0 else (P a).load j.val := by
  simp only [Fintype.sum_sum_type,Fintype.sum_sigma,parentG_inl,loadG,
    ne_eq,Sum.inr_ne_inl,not_false_eq_true,true_and,reduceCtorEq,and_false,ite_false,Finset.sum_const_zero,zero_add]
  rw [Finset.sum_eq_single a]
  · simp_rw [S.parentG_same finish P attach]
    exact (P a).flow_some j
  · intro b _ hba
    simp [S.parentG_other finish P attach hba]
  · simp

theorem mass_chain (a : A) (j : Fin (P a).len) :
    (S.rootsG finish P (.inr ⟨a,j⟩):ℝ)+(if (Sum.inr ⟨a,j⟩ : Graft (B:=B) finish P)=.inl S.top then 0 else 1-S.loadG finish P (.inr ⟨a,j⟩))+
      (∑ v : Graft (B:=B) finish P,if v≠.inl S.top ∧ S.parentG finish P attach v=.inr ⟨a,j⟩ then S.loadG finish P v else 0)=ρ := by
  rw [S.incoming_chain finish P attach]
  simp only [rootsG,loadG,reduceCtorEq,ite_false]
  have hzero : (if j.val=0 then 0 else (P a).load j.val)=(P a).load j.val := by
    split
    · rename_i h; rw [h,(P a).start]
    · rfl
  rw [hzero]
  have h := (P a).root_payment j
  linarith

def realize (hm : ∀ b, (S.roots b:ℝ)+(if b=S.top then 0 else 1-S.load b)+
    (∑ j : B,if j≠S.top ∧ S.parent j=b then S.load j else 0)+
    (∑ a,if attach a=b then finish a else 0)=ρ) : Skeleton ρ (Graft (B:=B) finish P) where
  top := .inl S.top
  parent := S.parentG finish P attach
  height := S.heightG finish P attach
  top_height := S.top_height
  step := S.stepG finish P attach
  roots := S.rootsG finish P
  roots_pos := (S.graft finish P attach).roots_pos
  load := S.loadG finish P
  range := (S.graft finish P attach).range
  mass := by
    rintro (b|⟨a,j⟩)
    · rw [S.incoming_base finish P attach]
      simpa only [rootsG,loadG,Sum.inl.injEq,add_assoc] using hm b
    · exact S.mass_chain finish P attach a j

end Scaffold
end Density
