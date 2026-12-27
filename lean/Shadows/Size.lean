import Shadows.Coeff

noncomputable section
open Module Finset Exteriors
open scoped Classical
namespace Shadows

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    {L : ℕ}

private lemma list_generators (U V : Submodule K E) (h : V ≤ U) (hr : finrank K U ≤ L) :
    ∃ f : Fin L → U, Submodule.span K (Set.range (U.subtype ∘ f)) = V := by
  let n := finrank K V
  have hn : n ≤ L := (Submodule.finrank_mono h).trans hr
  let b := Module.finBasis K V
  let f : Fin L → U := fun i =>
    if hi : i.val < n then ⟨(b ⟨i.val,hi⟩ : E),h (b ⟨i.val,hi⟩).property⟩ else 0
  refine ⟨f,le_antisymm (Submodule.span_le.mpr ?_) ?_⟩
  · rintro _ ⟨i,rfl⟩
    dsimp only [Function.comp_apply,f]
    split
    · exact Subtype.property _
    · simp
  · have he : Submodule.span K (Set.range (V.subtype ∘ ⇑b)) = V := by
      rw [Set.range_comp,← Submodule.map_span,b.span_eq,Submodule.map_top,Submodule.range_subtype]
    refine he.symm.le.trans (Submodule.span_mono ?_)
    rintro _ ⟨i,rfl⟩
    refine ⟨i.castLE hn,?_⟩
    dsimp only [Function.comp_apply,f,Fin.val_castLE]
    rw [dite_eq_left i.isLt]
    rfl

variable [Fintype K] [Fintype E]

lemma upto_card_le (U : Submodule K E) (hr : finrank K U ≤ L) :
    (upto U).card ≤ Fintype.card K ^ (L^2) := by
  let span : (Fin L → U) → Submodule K E :=
    fun f => Submodule.span K (Set.range (U.subtype ∘ f))
  have hs : upto U ⊆ univ.image span := by
    intro V hV
    obtain ⟨f,hf⟩ := list_generators U V (mem_upto.mp hV) hr
    exact mem_image.mpr ⟨f,mem_univ _,hf⟩
  refine (card_le_card hs).trans (card_image_le.trans ?_)
  rw [card_univ,Fintype.card_fun,Fintype.card_fin,Module.card_eq_pow_finrank (K:=K),
      ← pow_mul, sq]
  exact Nat.pow_le_pow_right Fintype.card_pos (Nat.mul_le_mul_right _ hr)

variable {A : Type} [AddCommGroup A] [Module K A] {d : ℕ}
    (ξ : AlternatingMap K (Dual K E) A (Fin d))

lemma coeff_bound {j : ℕ} (hj : j ≤ L) (U : Submodule K E) (hU : finrank K U ≤ j) :
    |coeff ξ U| ≤ (Fintype.card K : ℝ)^((L^2+1)*j) := by
  let q : ℝ := Fintype.card K
  have hq : 2 ≤ q := by
    dsimp only [q]
    exact_mod_cast Nat.succ_le_of_lt (Fintype.one_lt_card (α := K))
  have hq1 : 1 ≤ q := by linarith
  have hq0 : 0 < q := by linarith
  induction j generalizing U with
  | zero =>
    have he : U = ⊥ :=
      (Submodule.eq_of_le_of_finrank_le bot_le (by simpa using hU)).symm
    have hb : below (⊥ : Submodule K E) = ∅ := by ext V; simp
    rw [he,coeff_eq,hb,sum_empty,sub_zero]
    unfold indKill
    split <;> simp
  | succ j ih =>
    let r := q^((L^2+1)*j)
    have hr : 1 ≤ r := one_le_pow₀ hq1
    have hh : 1 ≤ q^(L^2) := one_le_pow₀ hq1
    have hc : ((below U).card : ℝ) ≤ q^(L^2) := by
      have hb : below U ⊆ upto U :=
        fun _ hv => mem_upto.mpr (mem_below.mp hv).le
      dsimp only [q]
      exact_mod_cast (card_le_card hb).trans (upto_card_le U (hU.trans hj))
    have h1 : |indKill ξ U| ≤ 1 := by unfold indKill; split <;> simp
    rw [coeff_eq,mul_add,mul_one,pow_add]
    change |indKill ξ U - _| ≤ r*q^(L^2+1)
    calc
      _ ≤ |indKill ξ U| + |∑ V ∈ below U, coeff ξ V| := abs_sub _ _
      _ ≤ 1 + ∑ V ∈ below U, |coeff ξ V| :=
        add_le_add h1 (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ 1 + ∑ _ ∈ below U, r := by
        gcongr with V hV
        have := Submodule.finrank_lt_finrank_of_lt (mem_below.mp hV)
        exact ih (by omega) V (by omega)
      _ = 1 + (below U).card * r := by simp
      _ ≤ 1 + q^(L^2) * r := by gcongr
      _ ≤ r*q^(L^2+1) := by
        rw [pow_succ q (L^2)]
        nlinarith [mul_nonneg (show 0 ≤ q-2 by linarith)
          (show 0 ≤ q^(L^2)*r by positivity)]

end Shadows
