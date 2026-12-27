import Caterpillar.CompletePattern
import Density.RecipeChains

noncomputable section
namespace Caterpillar
open Density
open scoped Classical

def raiseZero {ρ : ℝ} (P : Chain ρ 0 0) : Chain ρ 0 1 where
  len := P.len
  pos := P.pos
  roots j := P.roots j + if j.val+1=P.len then 1 else 0
  load j := if j=P.len then 1 else P.load j
  start := by simp [Ne.symm (Nat.ne_of_gt P.pos),P.start]
  finish := by simp
  range j hj := by
    by_cases h : j=P.len
    · simp [h]
    · simpa [h] using P.range j hj
  step j := by
    have hj : j.val≠P.len := Nat.ne_of_lt j.isLt
    by_cases h : j.val+1=P.len
    · simp only [h,ite_true,hj,ite_false,Nat.cast_add,Nat.cast_one]
      have hs := P.step j
      rw [h,P.finish] at hs
      linarith
    · simpa [h,hj] using P.step j

theorem raiseZero_marked {ρ : ℝ} (P : Chain ρ 0 0) (h : P.marked) :
    (raiseZero P).marked := by
  intro j
  exact lt_of_lt_of_le (h j) (Nat.le_add_right _ _)

theorem marked_one_chain {ρ : ℝ} (hq : RationalDensity ρ) (hρ : 2≤ρ) :
    ∃ P : Chain ρ 0 1, P.marked := by
  obtain ⟨P,hP⟩ := marked_zero_chain hq hρ
  exact ⟨raiseZero P,raiseZero_marked P hP⟩

end Caterpillar
