import Caterpillar.Base

noncomputable section
namespace Caterpillar
open Finset
open scoped Classical

theorem join {ρ t : ℝ} {q : ℕ} {A : Type} [Fintype A] [DecidableEq A]
    (B : A → Body ρ) (ht : 0 ≤ t ∧ t ≤ 1)
    (hq : 0 < q ∨ Nonempty A)
    (hm : (q:ℝ)+(1-t)+(∑ i, (B i).weight)=ρ) :
    ∃ P : Body ρ, P.size=1+∑ i, (B i).size ∧
      P.bare=(if q=0 then 1 else 0)+∑ i, (B i).bare ∧ P.weight=t := by
  let W := Unit ⊕ (Σ i : A, (B i).V)
  let top : W := Sum.inl ()
  let parent : W → W := fun x => match x with
    | .inl _ => top
    | .inr ⟨i,v⟩ => if v=(B i).sc.top then top else Sum.inr ⟨i,(B i).sc.parent v⟩
  let height : W → ℕ := fun x => match x with
    | .inl _ => 0
    | .inr ⟨i,v⟩ => (B i).sc.height v+1
  let roots : W → ℕ := fun x => match x with
    | .inl _ => q
    | .inr ⟨i,v⟩ => (B i).sc.roots v
  let load : W → ℝ := fun x => match x with
    | .inl _ => t
    | .inr ⟨i,v⟩ => (B i).sc.load v
  have hroot : (∑ j : W, if j≠top ∧ parent j=top then load j else 0)=∑ i, (B i).weight := by
    rw [Fintype.sum_sum_type]
    simp only [Fintype.sum_unique, top, ne_eq, not_true_eq_false,
      false_and, ite_false, zero_add]
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    trans ∑ v : (B i).V, if v=(B i).sc.top then (B i).sc.load v else 0
    · apply Finset.sum_congr rfl
      intro v _
      by_cases h : v=(B i).sc.top <;> simp [parent,top,load,h]
    · simp
  have hchild (i : A) (v : (B i).V) :
      (∑ j : W, if j≠top ∧ parent j=Sum.inr ⟨i,v⟩ then load j else 0)=
      ∑ w : (B i).V, if w≠(B i).sc.top ∧ (B i).sc.parent w=v then (B i).sc.load w else 0 := by
    rw [Fintype.sum_sum_type]
    simp only [Fintype.sum_unique, top, ne_eq, not_true_eq_false,
      false_and, ite_false, zero_add]
    rw [Fintype.sum_sigma]
    rw [Finset.sum_eq_single i]
    · apply Finset.sum_congr rfl
      intro w _
      by_cases h : w=(B i).sc.top
      · simp [parent,top,load,h]
      · by_cases hp : (B i).sc.parent w=v
        · simp [parent,top,load,h,hp]
        · have he : (Sum.inr ⟨i,(B i).sc.parent w⟩ : W) ≠ Sum.inr ⟨i,v⟩ := by
            intro e
            exact hp (eq_of_heq (Sigma.mk.inj (Sum.inr.inj e)).2)
          simp [parent,top,load,h,hp,he]
    · intro j _ hji
      apply Finset.sum_eq_zero
      intro w _
      by_cases h : w=(B j).sc.top
      · simp [parent,top,h]
      · have he : (Sum.inr ⟨j,(B j).sc.parent w⟩ : W) ≠ Sum.inr ⟨i,v⟩ := by
          intro e
          exact hji (congrArg Sigma.fst (Sum.inr.inj e))
        simp [parent,top,h,he]
    · simp
  let P : Body ρ := {
    V := W
    sc := {
      top := top
      parent := parent
      height := height
      top_height := rfl
      step := by
        rintro (u|⟨i,v⟩) h
        · cases u
          exact (h rfl).elim
        · by_cases hv : v=(B i).sc.top
          · simp [parent,height,top,hv,(B i).sc.top_height]
          · have hh := (B i).sc.step v hv
            simp only [parent,hv,ite_false,height]
            omega
      roots := roots
      roots_pos := by
        rcases hq with h | h
        · exact ⟨Sum.inl (),h⟩
        · obtain ⟨i⟩ := h
          obtain ⟨v,hv⟩ := (B i).sc.roots_pos
          exact ⟨Sum.inr ⟨i,v⟩,hv⟩
      load := load
      range := by
        rintro (u|⟨i,v⟩)
        · exact ht
        · exact (B i).sc.range v
    }
    pay := by
      rintro (u|⟨i,v⟩)
      · cases u
        exact hroot ▸ hm
      · change ((B i).sc.roots v:ℝ)+(1-(B i).sc.load v)+
          (∑ j : W, if j≠top ∧ parent j=Sum.inr ⟨i,v⟩ then load j else 0)=ρ
        rw [hchild]
        exact (B i).pay v
  }
  refine ⟨P,?_,?_,rfl⟩
  · change Fintype.card W=1+∑ i, Fintype.card (B i).V
    simp only [W,Fintype.card_sum,Fintype.card_unique,Fintype.card_sigma]
  · change (univ.filter fun v : W => roots v=0).card =
      (if q=0 then 1 else 0)+∑ i, (B i).bare
    rw [Finset.card_filter, Fintype.sum_sum_type]
    simp only [Fintype.sum_unique, roots]
    congr 1
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    exact (Finset.card_filter _ _).symm

end Caterpillar
