import Shadows.Size

/-! A nonzero coefficient is supported on a sum of minimal subspaces.
Count these sums by the successive increases in dimension. -/
noncomputable section
open Module Finset Exteriors
open scoped Classical
namespace Shadows

variable {K E A : Type} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup A] [Module K A] {d : ℕ}
    (ξ : AlternatingMap K (Dual K E) A (Fin d)) [Fintype E]

def summands (S D : Submodule K E) (l : ℕ) : Finset (Submodule K E) :=
  univ.filter fun M => (FirstKill ξ D M ∧ finrank K M = finrank K D + l) ∧
    finrank K (S ⊔ M : Submodule K E) = finrank K S + l

def spans (S : Submodule K E) (t : ℕ) : Finset (Submodule K E) :=
  univ.filter fun J => S ≤ J ∧ finrank K J = finrank K S + t ∧ Spanned ξ J

variable [FiniteDimensional K E]

lemma spans_zero (S : Submodule K E) : (spans ξ S 0).card ≤ 1 := by
  suffices h : spans ξ S 0 ⊆ {S} from (card_le_card h).trans (by simp)
  intro J hJ
  obtain ⟨hSJ,hj,_⟩ := (mem_filter.mp hJ).2
  exact mem_singleton.mpr (Submodule.eq_of_le_of_finrank_le hSJ (by simp [hj])).symm

lemma spans_cover (S : Submodule K E) {t : ℕ} (ht : 0 < t) :
    spans ξ S t ⊆ (upto S).biUnion fun D =>
      (Icc 1 t).biUnion fun l =>
        (summands ξ S D l).biUnion fun M => spans ξ (S ⊔ M) (t-l) := by
  intro J hJ
  obtain ⟨hSJ,hj,hsp⟩ := (mem_filter.mp hJ).2
  have hlt : S < J := lt_of_le_of_ne hSJ (fun he => by subst J; omega)
  obtain ⟨M,hMJ,hmin,hnot⟩ := hsp S hlt
  let D := S ⊓ M
  let l := finrank K M - finrank K D
  have hD : D < M := lt_of_le_of_ne inf_le_right fun he =>
    hnot (he ▸ (show D ≤ S from inf_le_left))
  have hd := Submodule.finrank_lt_finrank_of_lt hD
  have hs := Submodule.finrank_sup_add_finrank_inf_eq S M
  have hle : S ⊔ M ≤ J := sup_le hSJ hMJ
  have hb := Submodule.finrank_mono hle
  change finrank K (S ⊔ M : Submodule K E) + finrank K D =
    finrank K S + finrank K M at hs
  have he : FirstKill ξ D M := ⟨hD.le,hmin.2.1,fun U _ hu => hmin.2.2 U bot_le hu⟩
  refine mem_biUnion.mpr ⟨D,mem_upto.mpr inf_le_left,mem_biUnion.mpr
    ⟨l,mem_Icc.mpr ⟨by omega,by omega⟩,mem_biUnion.mpr ⟨M,?_,?_⟩⟩⟩
  · exact mem_filter.mpr ⟨mem_univ _,⟨he,by omega⟩,by omega⟩
  · exact mem_filter.mpr ⟨mem_univ _,hle,by omega,hsp⟩


variable [Fintype K]

def MinBudget (L C : ℕ) : Prop :=
  ∀ (l : ℕ), l ≤ L → ∀ D : Submodule K E,
    Nat.card {M // FirstKill ξ D M ∧ finrank K M = finrank K D + l} ≤
      C * Fintype.card K ^ (d*l+l^2)

omit [FiniteDimensional K E] in
lemma summands_card {C L l : ℕ} (hc : MinBudget ξ L C) (S D : Submodule K E)
    (hl : l ≤ L) : (summands ξ S D l).card ≤ C * Fintype.card K ^ (d*l+l^2) := by
  have hb := hc l hl D
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at hb
  refine (card_le_card ?_).trans hb
  exact fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩

section Numbers

private lemma witness_step {d q L l t B : ℕ}
    (hq : 0 < q) (hb : 0 < B) (hl : l ≤ L) (ht : l ≤ t) (hp : 1 ≤ l) :
    q^(d*l+l^2) * (B^(t-l)*q^((d+2*L^2)*(t-l))) ≤
    B^(t-1)*q^(d*t+L^2+2*L^2*(t-1)) := by
  rw [mul_left_comm,← pow_add]
  apply Nat.mul_le_mul (Nat.pow_le_pow_right hb (by omega)) (Nat.pow_le_pow_right hq ?_)
  have hs : l^2 ≤ L^2 := Nat.pow_le_pow_left hl _
  have hv := Nat.mul_le_mul_left (2*L^2) (show t-l ≤ t-1 by omega)
  have he : d*l+d*(t-l)=d*t := by rw [← mul_add,Nat.add_sub_of_le ht]
  rw [add_mul]
  omega

private lemma balance_step {d q L t C : ℕ} (ht : 0 < t) (htL : t ≤ L) :
    q^(L^2) * (t * (C * (((L+1)*C)^(t-1)*q^(d*t+L^2+2*L^2*(t-1))))) ≤
      ((L+1)*C)^t * q^((d+2*L^2)*t) := by
  let B := (L+1)*C
  let N := d*t+L^2+2*L^2*(t-1)
  calc
    _ ≤ q^(L^2) * ((L+1) * (C * (B^(t-1)*q^N))) := by
      apply Nat.mul_le_mul_left
      exact Nat.mul_le_mul_right _ (by omega)
    _ = (B * B^(t-1)) * (q^(L^2)*q^N) := by unfold B; ring
    _ = _ := by
      rw [← pow_succ',Nat.sub_add_cancel ht,← pow_add]
      have he : L^2+N=(d+2*L^2)*t := by
        have hid := congrArg ((2*L^2) * ·) (Nat.sub_add_cancel (show 1 ≤ t from ht))
        rw [mul_add,mul_one] at hid
        unfold N
        rw [add_mul]
        omega
      rw [he]

end Numbers

theorem spans_bound {L C t : ℕ} (hC : 0 < C) (hc : MinBudget ξ L C)
    (S : Submodule K E) (hL : finrank K S + t ≤ L) :
    (spans ξ S t).card ≤ ((L+1)*C)^t * Fintype.card K ^ ((d+2*L^2)*t) := by
  induction t using Nat.strong_induction_on generalizing S with
  | h t ih =>
    by_cases ht : 0 < t
    · let q := Fintype.card K
      let B := (L+1)*C
      let N := d*t+L^2+2*L^2*(t-1)
      refine (card_le_card (spans_cover ξ S ht)).trans ?_
      refine (card_biUnion_le_card_mul _ _ (t*(C*(B^(t-1)*q^N))) ?_).trans ?_
      · intro D _
        refine (card_biUnion_le_card_mul _ _ (C*(B^(t-1)*q^N)) ?_).trans ?_
        · intro l hl
          have ⟨hpl,hlt⟩ := mem_Icc.mp hl
          have hlL : l ≤ L := by omega
          refine (card_biUnion_le_card_mul _ _ (B^(t-l)*q^((d+2*L^2)*(t-l))) ?_).trans ?_
          · intro M hM
            have hm := (mem_filter.mp hM).2.2
            exact ih (t-l) (by omega) _ (by omega)
          · refine (Nat.mul_le_mul_right _ (summands_card ξ hc S D hlL)).trans ?_
            rw [Nat.mul_assoc]
            exact Nat.mul_le_mul_left _ (witness_step Fintype.card_pos
              (show 0 < B by unfold B; positivity) hlL hlt hpl)
        · simp
      · exact (Nat.mul_le_mul_right _ (upto_card_le S (L:=L) (by omega))).trans
          (balance_step ht (by omega))
    · have he : t = 0 := Nat.eq_zero_of_not_pos ht
      rw [he]
      simpa using spans_zero ξ S

end Shadows
