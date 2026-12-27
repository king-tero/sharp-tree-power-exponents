import Exteriors.Basic

/-! Inversion on the finite lattice of subspaces. -/
noncomputable section
open Module Finset Exteriors
open scoped Classical
namespace Shadows

section Inversion

variable {P : Type} [PartialOrder P] [Fintype P] (f : P → ℝ)

def below (x : P) := univ.filter fun y => y < x
def upto (x : P) := univ.filter fun y => y ≤ x

@[simp] lemma mem_below {x y : P} : y ∈ below x ↔ y < x := by simp [below]
@[simp] lemma mem_upto {x y : P} : y ∈ upto x ↔ y ≤ x := by simp [upto]

def invert (x : P) : ℝ :=
  f x - ∑ y ∈ (below x).attach, invert y.val
termination_by (below x).card
decreasing_by
  have hy : y.val < x := mem_below.mp y.property
  apply card_lt_card
  constructor
  · exact fun z hz => mem_below.mpr ((mem_below.mp hz).trans hy)
  · intro h
    have : y.val < y.val := mem_below.mp (h y.property)
    exact lt_irrefl _ this

lemma invert_eq (x : P) : invert f x = f x - ∑ y ∈ below x, invert f y := by
  rw [invert, sum_attach]

lemma sum_invert (x : P) : (∑ y ∈ upto x, invert f y) = f x := by
  have hx : upto x = insert x (below x) := by
    ext y
    simp only [mem_upto,mem_insert,mem_below]
    exact le_iff_eq_or_lt
  rw [hx,sum_insert (by simp),invert_eq,sub_add_cancel]

end Inversion


variable {K E A : Type} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup A] [Module K A] {d : ℕ}
    (ξ : AlternatingMap K (Dual K E) A (Fin d))

def indKill (J : Submodule K E) : ℝ := if Kills ξ J then 1 else 0

def Spanned (J : Submodule K E) : Prop :=
  ∀ S : Submodule K E, S < J → ∃ M ≤ J, FirstKill ξ ⊥ M ∧ ¬M ≤ S

lemma kill_le {J U : Submodule K E} (h : Kills ξ J) (hJU : J ≤ U) : Kills ξ U :=
  fun v hv => h v fun i y hy => hv i y (hJU hy)

variable [Fintype E]

lemma min_inside {J : Submodule K E} (hk : Kills ξ J) :
    ∃ M ≤ J, FirstKill ξ ⊥ M := by
  let S := {M : Submodule K E | M ≤ J ∧ Kills ξ M}
  obtain ⟨M,⟨hMJ,hM⟩,h⟩ := (Set.toFinite S).exists_minimal ⟨J,le_rfl,hk⟩
  exact ⟨M,hMJ,bot_le,hM,fun U _ hlt hu =>
    hlt.not_ge (h ⟨hlt.le.trans hMJ,hu⟩ hlt.le)⟩

def coeff (J : Submodule K E) : ℝ := invert (indKill ξ) J

lemma coeff_sum (J : Submodule K E) : (∑ V ∈ upto J, coeff ξ V) = indKill ξ J :=
  sum_invert (indKill ξ) J

lemma coeff_eq (J : Submodule K E) :
    coeff ξ J = indKill ξ J - ∑ V ∈ below J, coeff ξ V :=
  invert_eq (indKill ξ) J

lemma coeff_bot (h : ¬Kills ξ ⊥) : coeff ξ ⊥ = 0 := by
  rw [coeff_eq]
  have hb : below (⊥ : Submodule K E) = ∅ := by ext V; simp
  simp [indKill,h,hb]

lemma spanned_of_ne (J : Submodule K E) (hne : coeff ξ J ≠ 0) : Spanned ξ J := by
  induction J using WellFoundedLT.induction with
  | ind J ih =>
    intro S hSJ
    by_contra! h
    have he : indKill ξ J = indKill ξ S := by
      have iff : Kills ξ J ↔ Kills ξ S := by
        refine ⟨fun hk => ?_, fun hs => kill_le ξ hs hSJ.le⟩
        obtain ⟨M,hMJ,hM⟩ := min_inside ξ hk
        exact kill_le ξ hM.2.1 (h M hMJ hM)
      simp only [indKill,iff]
    have hs : (∑ V ∈ upto S, coeff ξ V) = ∑ V ∈ below J, coeff ξ V := by
      refine sum_subset (fun V hV => mem_below.mpr ((mem_upto.mp hV).trans_lt hSJ)) ?_
      intro V hV hVS
      by_contra hn
      have hlt : V ⊓ S < V := lt_of_le_of_ne inf_le_left (fun heq =>
        hVS (mem_upto.mpr (heq ▸ (show V ⊓ S ≤ S from inf_le_right))))
      obtain ⟨M,hMV,hM,hnot⟩ := ih V (mem_below.mp hV) hn _ hlt
      exact hnot (le_inf hMV (h M (hMV.trans (mem_below.mp hV).le) hM))
    rw [coeff_sum] at hs
    exact hne ((coeff_eq ξ J).trans (sub_eq_zero.mpr (he.trans hs)))

end Shadows
