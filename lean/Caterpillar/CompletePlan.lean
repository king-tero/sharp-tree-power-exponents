import Caterpillar.CompleteBare

noncomputable section
namespace Caterpillar.Body
open Density Finset
open scoped Classical
variable {ρ : ℝ} (B : Caterpillar.Body ρ)

structure Completion (c n : ℕ) where
  r : ℕ
  r_pos : 1 ≤ r
  closing : Chain ρ 0 (1-B.weight)
  closing_mark : closing.marked
  zero : Chain ρ 0 0
  zero_mark : zero.marked
  one : Chain ρ 0 1
  one_mark : one.marked
  fraction : Chain ρ 0 (ρ-r)
  fraction_mark : fraction.marked

namespace Completion
variable {B} {c n : ℕ} (P : B.Completion c n)
abbrev Site (_P : B.Completion c n) := B.V ⊕ Fin n
abbrev OldBare := {v : B.V // B.sc.roots v=0}
abbrev Arm := Unit ⊕ ((OldBare (B:=B) × Fin c) ⊕ (Fin n × (Fin (P.r-1) ⊕ Unit)))

instance (priority := 2000) siteDecEq : DecidableEq P.Site :=
  inferInstanceAs (DecidableEq (B.V ⊕ Fin n))

instance (priority := 2000) armDecEq : DecidableEq P.Arm :=
  inferInstanceAs (DecidableEq (Unit ⊕ ((OldBare (B:=B) × Fin c) ⊕ (Fin n × (Fin (P.r-1) ⊕ Unit)))))

def scaffold : Scaffold (P.Site) where
  top := .inl B.sc.top
  parent := fun v => match v with
    | .inl b => .inl (B.sc.parent b)
    | .inr _ => .inl B.sc.top
  height := fun v => match v with
    | .inl b => B.sc.height b
    | .inr _ => 1
  top_height := B.sc.top_height
  step := by
    rintro (b|j) hv
    · exact B.sc.step b (by simpa using hv)
    · exact congrArg (· + 1) B.sc.top_height
  roots := fun v => match v with
    | .inl b => B.sc.roots b
    | .inr _ => 0
  roots_pos := by obtain ⟨b,hb⟩ := B.sc.roots_pos; exact ⟨.inl b,hb⟩
  load := fun v => match v with
    | .inl b => B.sc.load b
    | .inr _ => 0
  range := by rintro (b|j); exact B.sc.range b; norm_num

def finish : P.Arm → ℝ
  | .inl _ => 1-B.weight
  | .inr (.inl _) => 0
  | .inr (.inr (_, .inl _)) => 1
  | .inr (.inr (_, .inr _)) => ρ-P.r

def chain : (a : P.Arm) → Chain ρ 0 (P.finish a)
  | .inl _ => P.closing
  | .inr (.inl _) => P.zero
  | .inr (.inr (_, .inl _)) => P.one
  | .inr (.inr (_, .inr _)) => P.fraction

theorem marked (a : P.Arm) : (P.chain a).marked := by
  rcases a with u | (v | ⟨j,l|u⟩)
  · exact P.closing_mark
  · exact P.zero_mark
  · exact P.one_mark
  · exact P.fraction_mark

def attach : P.Arm → P.Site
  | .inl _ => .inl B.sc.top
  | .inr (.inl (v,_)) => .inl v.val
  | .inr (.inr (j,_)) => .inr j

theorem incoming_old (b : B.V) :
    (∑ j : P.Site, if j≠P.scaffold.top ∧ P.scaffold.parent j=.inl b then P.scaffold.load j else 0)=
      ∑ j : B.V, if j≠B.sc.top ∧ B.sc.parent j=b then B.sc.load j else 0 := by
  simp [Fintype.sum_sum_type,scaffold]

theorem incoming_new (i : Fin n) :
    (∑ j : P.Site, if j≠P.scaffold.top ∧ P.scaffold.parent j=.inr i then P.scaffold.load j else 0)=0 := by
  simp [Fintype.sum_sum_type,scaffold]

theorem arms_old (b : B.V) :
    (∑ a : P.Arm, if P.attach a=.inl b then P.finish a else 0)=
      if B.sc.top=b then 1-B.weight else 0 := by
  simp [Fintype.sum_sum_type,attach,finish]

theorem arms_new (i : Fin n) :
    (∑ a : P.Arm, if P.attach a=.inr i then P.finish a else 0)=ρ-1 := by
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,attach,finish,reduceCtorEq,
    ite_false,Finset.sum_const_zero,zero_add,Sum.inr.injEq]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hr : ((P.r-1:ℕ):ℝ)=(P.r:ℝ)-1 := by rw [Nat.cast_sub P.r_pos]; norm_num
  simp [hr,Finset.sum_ite_eq', Finset.sum_add_distrib]

instance (priority := 2000) fullSiteDecEq :
    DecidableEq (Scaffold.Graft (B:=P.Site) P.finish P.chain) :=
  inferInstanceAs (DecidableEq (P.Site ⊕ ((a : P.Arm) × Fin (P.chain a).len)))

def skeleton : Skeleton ρ (Scaffold.Graft (B:=P.Site) P.finish P.chain) :=
  P.scaffold.realize P.finish P.chain P.attach (by
    rintro (b|i)
    · rw [P.incoming_old,P.arms_old]
      have hp := B.pay b
      by_cases hb : b=B.sc.top
      · subst b
        simp only [scaffold,ite_true]
        change (B.sc.roots B.sc.top:ℝ)+0+
          (∑ j,if j≠B.sc.top ∧ B.sc.parent j=B.sc.top then B.sc.load j else 0)+
          (1-B.sc.load B.sc.top)=ρ
        linarith
      · simpa [scaffold,hb,Ne.symm hb] using hp
    · rw [P.incoming_new,P.arms_new]
      simp [scaffold])

end Completion
end Caterpillar.Body
