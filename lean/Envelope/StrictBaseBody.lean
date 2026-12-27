import Caterpillar.Price
import Filters.Lower
import StrictDensity.Balance

noncomputable section
namespace Envelope
open Density BalancedTreePowers Finset
open scoped Classical

variable {ρ : ℝ} {I : Type} [Fintype I] [DecidableEq I]

/-- Regard a completed skeleton as a body with top load one. -/
def skeletonBody (S : Skeleton ρ I) : Caterpillar.Body ρ where
  V := I
  sc := {
    top := S.top
    parent := S.parent
    height := S.height
    top_height := S.top_height
    step := S.step
    roots := S.roots
    roots_pos := S.roots_pos
    load := fun i => if i=S.top then 1 else S.load i
    range := by intro i; split <;> first | exact ⟨zero_le_one,le_rfl⟩ | exact S.range i }
  pay := by
    intro i
    have hi : (1-(if i=S.top then 1 else S.load i)) =
        (if i=S.top then 0 else 1-S.load i) := by split <;> simp_all
    have hs : (∑ j, if j≠S.top ∧ S.parent j=i then
        (if j=S.top then 1 else S.load j) else 0) =
        ∑ j, if j≠S.top ∧ S.parent j=i then S.load j else 0 := by
      apply sum_congr rfl
      intro j _
      by_cases h : j=S.top <;> simp [h]
    change (S.roots i:ℝ)+(1-(if i=S.top then 1 else S.load i))+
      (∑ j, if j≠S.top ∧ S.parent j=i then
        (if j=S.top then 1 else S.load j) else 0)=ρ
    rw [hi,hs]
    exact S.mass i

lemma skeletonBody_weight (S : Skeleton ρ I) : (skeletonBody S).weight = 1 := by
  simp [Caterpillar.Body.weight,skeletonBody]

lemma skeletonBody_bare (S : Skeleton ρ I) (hm : ∀ i, 0 < S.roots i) :
    (skeletonBody S).bare = 0 := by
  simp only [Caterpillar.Body.bare,skeletonBody]
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  exact (Nat.ne_of_gt (hm i)) (mem_filter.mp hi).2

private def skeletonSlots (S : Skeleton ρ I) (hm : ∀ i, 0 < S.roots i) (c : ℕ) :
    (skeletonBody S).pattern.Root c ≃ S.Root :=
  Equiv.sigmaCongrRight (fun i => finCongr (by
    change Filters.slots c (S.roots i) = S.roots i
    simp [Filters.slots,Nat.ne_of_gt (hm i)]))

def skeletonFragment (S : Skeleton ρ I) (hm : ∀ i, 0 < S.roots i) (c : ℕ) :
    (skeletonBody S).pattern.Fragment S.tree c where
  base := Sum.inl
  root := fun a => .inr (skeletonSlots S hm c a)
  base_inj := Sum.inl_injective
  root_inj := Sum.inr_injective.comp (skeletonSlots S hm c).injective
  interior := S.inl_interior
  rooted := fun _ => S.inr_root _
  edge := by
    intro x hx
    obtain ⟨hi,he⟩ := ((skeletonBody S).pattern_edge_iff x).mp hx
    rw [he]
    exact S.adj_parent x.1 hi
  near := by
    intro i l _
    exact S.root_adj (skeletonSlots S hm c ⟨i,l⟩)
  far := by
    intro i _ hi
    exact ((Nat.ne_of_gt (hm i)) hi).elim

theorem marked_skeleton_lower (S : Skeleton ρ I) (hm : ∀ i, 0 < S.roots i)
    {β : ℝ} (hρ : 1 < ρ) (hβ : β < 2-1/ρ) :
    ∃ k : ℕ, 0 < k ∧ ∃ γ : ℝ, β < γ ∧ LowerAt (S.tree.treePowerGraph k) γ := by
  obtain ⟨s,hs,hsρ,hbs⟩ := choose_slope hρ hβ
  let B := skeletonBody S
  have hsize : (0:ℝ) < B.size := Nat.cast_pos.mpr B.pattern.size_pos
  have hp : (B.pattern.price:ℝ) = (B.size:ℝ)*ρ := by
    rw [B.price_eq,skeletonBody_weight,skeletonBody_bare S hm]
    ring
  obtain ⟨c,k,hc,hk,γ,hγ,hl⟩ := B.pattern.fragment_lower hs
    (by rw [hp,B.pattern_size]; simpa only [mul_comm] using mul_lt_mul_of_pos_right hsρ hsize)
  exact ⟨k,hk,γ,hbs.trans hγ,hl (skeletonFragment S hm c) k le_rfl⟩

end Envelope
