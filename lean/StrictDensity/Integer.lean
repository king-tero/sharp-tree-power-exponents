import Density.Upper
import Counterexample.StrictMain

/-! The uniform conclusion off the integers cannot include an integer. -/
noncomputable section
namespace Density
open BalancedTreePowers Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (T : RootedTree V)

theorem strict_integer_singleton {r : ℕ} (h : BC.StrictlyBalanced T)
    (hr : T.density = r) : T.interior.card = 1 := by
  have ht : edgeCount T.tree = r * T.interior.card := by
    have hpos : (T.interior.card : ℝ) ≠ 0 := by exact_mod_cast T.card_interior_pos.ne'
    rw [RootedTree.density,div_eq_iff hpos] at hr
    exact_mod_cast hr
  have hh := T.card_interior_pos
  by_contra he
  have hv (v : V) (h₀ : v ∈ T.interior) : T.eCount {v} + 1 ≤ r := by
    have h₁ : {v} ⊆ T.interior := Finset.singleton_subset_iff.mpr h₀
    let U := T.interior \ {v}
    have hcard : U.card+1=T.interior.card := by
      simpa using Finset.card_sdiff_add_card_eq_card h₁
    have hne : U.Nonempty := Finset.card_pos.mp (by omega)
    have hproper : U ≠ T.interior := by intro e; rw [e] at hcard; omega
    have hl := h.2 U Finset.sdiff_subset hne hproper
    rw [hr] at hl
    have hul : r*U.card < T.meetCount U := by exact_mod_cast hl
    have hm : T.eCount {v}+T.meetCount U=edgeCount T.tree :=
      T.eCount_add_meetCount_sdiff {v}
    rw [ht, ← hcard, Nat.mul_add, Nat.mul_one] at hm
    omega

  have hsum : (∑ v ∈ T.interior, (T.eCount {v}+1)) ≤ ∑ _ ∈ T.interior, r :=
    Finset.sum_le_sum hv
  simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Nat.mul_one] at hsum
  have hi := innerEdges_card T T.interior T.interior_nonempty
  have hu := eCount_le_inner_sum T T.interior
  rw [T.eCount_interior,ht,Nat.mul_comm r] at hu
  omega

theorem strict_integer_upper {r k : ℕ} (h : BC.StrictlyBalanced T)
    (hr : T.density = r) (hk : 0 < k) :
    BC.Upper (T.treePowerGraph k) (2 - 1/T.density) := by
  have hi := strict_integer_singleton T h hr
  have ha : T.EveryNonRootHasRootNeighbour := by
    intro v hv
    by_contra hn
    have hv₀ : v ∈ bareSet T := by
      apply (mem_bareSet T v).mpr
      exact ⟨hv,fun a h₁ h₂ => hn ⟨a,h₁,h₂⟩⟩
    have h₁ : T.interior = {v} := by
      apply Eq.symm
      exact Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hv)
        (by simp [hi])
    have he := eCount_singleton_bare T hv₀
    rw [← h₁,T.eCount_interior] at he
    have := T.card_interior_le_edgeCount
    omega
  obtain ⟨C,hC,hCn⟩ := (theorem_one T k hk h.1 ha).1
  exact ⟨C,hC,0,fun n _ => hCn n⟩

end Density

