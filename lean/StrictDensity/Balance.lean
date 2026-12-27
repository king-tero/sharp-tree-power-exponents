import Density.RealizeAssembly
import Counterexample.StrictMain

/-! Strict edge shares force a strict inequality at every proper nonempty cut. -/
noncomputable section
namespace Density.Skeleton
open BalancedTreePowers Finset
open scoped Classical
variable {ρ : ℝ} {I : Type} [Fintype I] [DecidableEq I] (S : Skeleton ρ I)

def interiorLoads : Prop := ∀ i, i ≠ S.top → 0 < S.load i ∧ S.load i < 1

theorem crosses (U : Finset S.Vertex) (hU : U ⊆ S.tree.interior)
    (hUne : U.Nonempty) (hproper : U ≠ S.tree.interior) :
    ∃ i : I, i ≠ S.top ∧ ((Sum.inl i ∈ U ∧ Sum.inl (S.parent i) ∉ U) ∨
      (Sum.inl i ∉ U ∧ Sum.inl (S.parent i) ∈ U)) := by
  by_contra hn
  have hedge (i : I) (hi : i ≠ S.top) :
      Sum.inl i ∈ U ↔ Sum.inl (S.parent i) ∈ U := by
    constructor
    · intro h
      by_contra h'
      exact hn ⟨i,hi,Or.inl ⟨h,h'⟩⟩
    · intro h
      by_contra h'
      exact hn ⟨i,hi,Or.inr ⟨h',h⟩⟩
  have hcst (v : S.Vertex) (hv : v ∈ S.tree.interior) : v ∈ U ↔ Sum.inl S.top ∈ U := by
    rcases v with i|x
    · induction h : S.height i using Nat.strong_induction_on generalizing i with
      | h n ih =>
        by_cases he : i = S.top
        · subst i; rfl
        have ht := S.step i he
        exact (hedge i he).trans (ih _ (by omega) (S.parent i) (S.inl_interior _) rfl)
    · simp [IsRoot] at hv
  obtain ⟨v,hv⟩ := hUne
  have ht := (hcst v (hU hv)).mp hv
  exact hproper (Finset.Subset.antisymm hU (fun w hw => (hcst w hw).mpr ht))


theorem strict_eCount (h : S.interiorLoads) (U : Finset S.Vertex)
    (hU : U ⊆ S.tree.interior) (hUne : U.Nonempty) (hproper : U ≠ S.tree.interior) :
    (S.tree.eCount U:ℝ) < ρ*(U.card:ℝ) := by
  obtain ⟨i, hi, hed⟩ := S.crosses U hU hUne hproper
  have hm := h i hi
  have hnot : Sum.inl i ∉ S.selected U := by
    rcases hed with ⟨_,hp⟩|⟨hv,_⟩
    · simp [selected,IsRoot,parentV,hp]
    · simp [selected,IsRoot,parentV,hv]
  have hpos : 0 < S.payTo U (.inl i) := by
    rw [S.payTo_formula U (.inl i) (by simpa using hi)]
    rcases hed with ⟨hv,hp⟩|⟨hv,hp⟩ <;> simp [hv,hp,parentV,share,hi] <;> linarith
  have hs := Finset.sum_lt_sum_of_subset (Finset.subset_univ (S.selected U))
    (Finset.mem_univ _) hnot hpos (fun j _ _ => S.payTo_nonneg U j)
  rwa [S.selected_sum, S.total_payment U hU] at hs

theorem strict_balance (h : S.interiorLoads) : BC.StrictlyBalanced S.tree := by
  refine ⟨S.balanced,?_⟩
  intro U hU hUne hproper
  let W := S.tree.interior \ U
  have hWe : S.tree.interior \ W = U := Finset.sdiff_sdiff_eq_self hU
  have hWn : W.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.sdiff_empty] at hWe
    exact hproper hWe.symm

  have hWp : W ≠ S.tree.interior := by
    intro e
    obtain ⟨v,hv⟩ := hUne
    have hw : v∈W := e ▸ hU hv
    exact (Finset.mem_sdiff.mp hw).2 hv
  have hw := S.strict_eCount h W Finset.sdiff_subset hWn hWp
  have hcard : (W.card:ℝ)+(U.card:ℝ)=(S.tree.interior.card:ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hU
  have he := S.tree.eCount_add_meetCount_sdiff W
  rw [hWe] at he
  have heR : (S.tree.eCount W:ℝ)+(S.tree.meetCount U:ℝ)=(edgeCount S.tree.tree:ℝ) :=
    by exact_mod_cast he
  have ht := S.total_density
  have hm := congrArg (fun x : ℝ => ρ*x) hcard
  rw [mul_add] at hm
  rw [S.density]
  linarith

end Density.Skeleton
