import Counterexample.Main
import Counterexample.Strict

/-! Every proper nonempty set of interior vertices can have density
strictly greater than that of the whole tree. -/
noncomputable section
namespace BC
open BalancedTreePowers
open scoped Classical

def StrictlyBalanced {V : Type} [Fintype V] [DecidableEq V] (T : RootedTree V) : Prop :=
  T.IsBalanced ∧ ∀ U ⊆ T.interior, U.Nonempty → U ≠ T.interior →
    T.density * (U.card : ℝ) < T.meetCount U

abbrev extended (d : ℕ) [NeZero d] := largerTree branches d

variable {d k : ℕ} [NeZero d]

theorem extended_strict (d : ℕ) [NeZero d] : StrictlyBalanced (extended d) :=
  ⟨Larger.balanced branches_pos, Larger.strict_balanced branches_pos⟩

theorem extended_lower (d : ℕ) [NeZero d] (hk : copies ≤ k) :
    Lower ((extended d).treePowerGraph k) := by
  obtain ⟨b,hb,n₀,h⟩ := power_lower hk
  refine ⟨b,hb,n₀,fun n hn => (h n hn).trans ?_⟩
  exact Nat.cast_le.mpr (ex_mono_of_hasCopy (larger_power_contains_original branches d k))

theorem strict_counterexample (hd : 32 ≤ d) (hk : copies ≤ k) :
    StrictlyBalanced (extended d) ∧
    (∀ v, v ∈ (extended d).roots ↔ (extended d).tree.degree v = 1) ∧
    (∃! v, v ∈ (extended d).interior ∧
      ¬ ∃ r ∈ (extended d).roots, (extended d).tree.Adj v r) ∧
    Lower ((extended d).treePowerGraph k) ∧
    ¬ Upper ((extended d).treePowerGraph k) (2 - 1 / (extended d).density) := by
  refine ⟨extended_strict d, Larger.roots_iff_degree_one, Larger.exactly_one_bare,
    extended_lower d hk, (extended_lower d hk).not_upper ?_⟩
  have hl : 2 < (extended d).density := Larger.density_gt_two branches_pos
  have ht : (extended d).density < 65/32 := Larger.density_lt_65_div_32 hd
  have hh := one_div_lt_one_div_of_lt (by linarith : 0 < (extended d).density) ht
  linarith

theorem uniform_gap (hd : 64 ≤ d) :
    (2 - 1 / (extended d).density) + 32/8385 < 98/65 := by
  have hl : 2 < (extended d).density := Larger.density_gt_two branches_pos
  have ht : (extended d).density < 129/64 := Larger.density_lt_129_div_64 hd
  have hh := one_div_lt_one_div_of_lt (by linarith : 0 < (extended d).density) ht
  linarith

theorem strict_arbitrarily_close (ε : ℝ) (he : 0 < ε) :
    ∃ (d : ℕ) (_ : NeZero d), 64 ≤ d ∧ StrictlyBalanced (extended d) ∧
      2 < (extended d).density ∧ (extended d).density < 2 + ε ∧
      (2 - 1 / (extended d).density) + 32/8385 < 98/65 ∧
      ∀ k ≥ copies, Lower ((extended d).treePowerGraph k) := by
  obtain ⟨x,hx⟩ := exists_nat_gt (1/ε)
  let m := 64+x
  have hm : 64 ≤ m := by omega
  have hz : NeZero m := ⟨by omega⟩
  have hmp : (0:ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hu : 1/ε < (m:ℝ) := hx.trans_le (Nat.cast_le.mpr (by omega))
  have hsmall : 1/(m:ℝ) < ε := by
    rw [div_lt_iff₀ hmp, mul_comm]
    exact (div_lt_iff₀ he).mp hu
  exact ⟨m,hz,hm,extended_strict m,Larger.density_gt_two branches_pos,
    Larger.density_lt_two_add_inv.trans (by linarith),uniform_gap hm,fun _ hk => extended_lower m hk⟩

end BC
