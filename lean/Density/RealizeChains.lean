import Density.RealizeAssembly

noncomputable section
namespace Density.Chain
open Finset
open scoped Classical
variable {ρ s t : ℝ} (P : Chain ρ s t)

def last : Fin P.len := ⟨P.len-1,by have := P.pos; omega⟩

def next (j : Fin P.len) : Option (Fin P.len) :=
  if h : j.val+1<P.len then some ⟨j.val+1,h⟩ else none

theorem next_none (j : Fin P.len) : P.next j=none ↔ j.val+1=P.len := by
  unfold next
  split <;> simp_all <;> have h := j.isLt <;> omega

theorem next_some (i j : Fin P.len) : P.next j=some i ↔ j.val+1=i.val := by
  unfold next
  split
  · simp only [Option.some.injEq,Fin.ext_iff]
  · simp only [reduceCtorEq,false_iff]
    have hi := i.isLt
    omega

theorem last_val_succ : P.last.val+1=P.len := by simp only [last]; have := P.pos; omega

theorem flow_none : (∑ j, if P.next j=none then P.load (j.val+1) else 0)=P.load P.len := by
  rw [Finset.sum_eq_single P.last]
  · rw [(P.next_none _).mpr P.last_val_succ]
    simp [P.last_val_succ]
  · intro j _ hne
    have hn : P.next j≠none := by
      intro hn
      apply hne
      apply Fin.ext
      have := (P.next_none j).mp hn
      have := P.last_val_succ
      omega
    simp [hn]
  · simp

theorem flow_some (i : Fin P.len) :
    (∑ j, if P.next j=some i then P.load (j.val+1) else 0)=
      if i.val=0 then 0 else P.load i.val := by
  by_cases hi : i.val=0
  · have hn (j : Fin P.len) : P.next j≠some i := by
      intro h
      have := (P.next_some i j).mp h
      omega
    simp [hi,hn]
  · let prev : Fin P.len := ⟨i.val-1,by have := i.isLt; omega⟩
    have hprev : prev.val+1=i.val := by simp only [prev]; omega
    rw [Finset.sum_eq_single prev]
    · rw [(P.next_some i prev).mpr hprev]
      simp [hi,hprev]
    · intro j _ hne
      have hn : P.next j≠some i := by
        intro h
        apply hne
        apply Fin.ext
        have := (P.next_some i j).mp h
        simp only [prev]
        omega
      simp [hn]
    · simp

theorem root_payment (j : Fin P.len) :
    (P.roots j:ℝ)+1-P.load (j.val+1)+P.load j.val=ρ := by
  have h := P.step j
  linarith

@[simp] theorem next_last : P.next P.last=none := (P.next_none _).mpr P.last_val_succ

end Density.Chain
