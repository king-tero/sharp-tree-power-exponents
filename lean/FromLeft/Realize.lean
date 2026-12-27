import FromLeft.Plan

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 512
namespace FromLeft.Plan
open Density BalancedTreePowers Finset

variable {ρ : ℝ} {g r c : ℕ} (P : Plan ρ g r c)
abbrev hub (b : Bool) : Position g c := (b,.inl ())
abbrev top : Position g c := hub false

def parent : Position g c → Position g c
  | (_,.inl _) => top
  | (b,.inr _) => hub b

def depth : Position g c → ℕ
  | (b,.inl _) => if b then 1 else 0
  | (b,.inr _) => if b then 2 else 1

def load : Position g c → ℝ
  | (_,.inl _) => P.x
  | (_,.inr _) => P.δ

theorem step (v : Position g c) (h : v ≠ top) : depth (parent v)+1=depth v := by
  rcases v with ⟨b,⟨⟩|a⟩
  · cases b
    · exact (h rfl).elim
    · rfl
  · cases b <;> rfl

theorem strict (v : Position g c) : 0 < P.load v ∧ P.load v < 1 := by
  rcases v with ⟨b,⟨⟩|a⟩
  · exact P.hx
  · exact P.hd

def base : Scaffold (Position g c) where
  top := top
  parent := parent
  height := depth
  top_height := rfl
  step := step
  roots := fun _ => r
  roots_pos := ⟨top,P.hr⟩
  load := P.load
  range := fun i => ⟨(P.strict i).1.le,(P.strict i).2.le⟩

def attach (_ : Unit) : Position g c := top
def finish (_ : Unit) := 1-2*P.x
def chain (a : Unit) : Chain ρ 0 (P.finish a) := P.tail

theorem at_hub (b : Bool) :
    (∑ w : Position g c, if w ≠ top ∧ parent w = hub b then P.load w else 0) =
      (Fintype.card (Arms g c):ℝ)*P.δ + (if b then 0 else P.x) := by
  cases b <;>
    simp [top,hub,parent,load,Position,Fintype.sum_prod_type,Fintype.sum_sum_type]
  all_goals ring

theorem at_arm (b : Bool) (a : Arms g c) :
    (∑ w : Position g c, if w ≠ top ∧ parent w = (b,.inr a) then P.load w else 0) = 0 := by
  apply Finset.sum_eq_zero
  rintro ⟨d,⟨⟩|i⟩ _ <;> simp [parent,hub,top]


theorem paid (v : Position g c) :
    (P.base.roots v:ℝ) + (if v=P.base.top then 0 else 1-P.base.load v) +
      (∑ w,if w≠P.base.top ∧ P.base.parent w=v then P.base.load w else 0) +
      (∑ a,if attach a=v then P.finish a else 0)=ρ := by
  change (r:ℝ) + (if v=top then 0 else 1-P.load v) +
    (∑ w,if w≠top ∧ parent w=v then P.load w else 0) +
    (∑ a,if attach a=v then P.finish a else 0)=ρ
  rcases v with ⟨b,⟨⟩|a⟩
  · rw [P.at_hub b]
    have hc := P.center
    cases b <;> simp [attach,finish,top,hub,load] at * <;> linarith
  · rw [P.at_arm b a]
    simpa [attach,top,hub,load] using P.outer

abbrev FullSite := Scaffold.Graft (B:=Position g c) P.finish P.chain
instance (priority := 2000) site_dec :
    DecidableEq (Scaffold.Graft (B:=Position g c) P.finish P.chain) :=
  inferInstanceAs (DecidableEq (Position g c ⊕ ((a : Unit) × Fin (P.chain a).len)))

def skeleton := P.base.realize P.finish P.chain attach P.paid

theorem interior : P.skeleton.interiorLoads := by
  rintro (i|⟨a,j⟩) _
  · exact P.strict i
  · exact P.proper j

end FromLeft.Plan
