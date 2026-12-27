import Counterexample.Binary
import Counterexample.Compatibility
import Counterexample.Words
import Counterexample.Selection
import Counterexample.Growth

/-! An unconditional counterexample. The forbidden graph is one ordinary
power of a fixed rooted tree. -/
noncomputable section
namespace BC
open BalancedTreePowers
open scoped Classical

/-- Fixed vertex and power parameters. Only the size of the host varies. -/
def branches : ℕ := 4 * 2^512
def copies : ℕ := 3 * branches

theorem branches_pos : 0 < branches := by
  unfold branches
  positivity

theorem copies_pos : 0 < copies := by
  unfold copies
  exact Nat.mul_pos (by decide) branches_pos

theorem lower_from_alphabet {Ω : Type} [Fintype Ω] [Nonempty Ω] (A : Alphabet Ω) :
    Lower ((tree branches).treePowerGraph copies) := by
  apply lower_of_scales
  intro t ht n hn
  have hc : branches = 4 * Fintype.card Ω := by rw [A.card, branches]
  have hk : copies = 3 * branches := rfl
  have h := select_host A (N := 2^(130*t)) (L := 64*t) rfl rfl ht hc hk hn
    (single_word A) (oriented_prob A (triple_bound A rfl)
      (compatible_bound A hk) (bad_bound A rfl rfl))
  rw [Nat.cast_pow, Nat.cast_ofNat] at h
  exact h

/-- The explicit lower bound, including every larger fixed power. -/
theorem power_lower {k : ℕ} (hk : copies ≤ k) :
    Lower ((tree branches).treePowerGraph k) := by
  obtain ⟨b,hb,n₀,h⟩ := lower_from_alphabet binary
  refine ⟨b,hb,n₀,fun n hn => (h n hn).trans ?_⟩
  exact Nat.cast_le.mpr (ex_mono_of_hasCopy (power_mono _ hk))

theorem counterexample {k : ℕ} (hk : copies ≤ k) :
    (tree branches).IsBalanced ∧ (tree branches).density = 2 ∧
    (∀ v, v ∈ (tree branches).roots ↔ (tree branches).tree.degree v = 1) ∧
    (∃! v, v ∈ (tree branches).interior ∧
      ¬ ∃ r ∈ (tree branches).roots, (tree branches).tree.Adj v r) ∧
    Lower ((tree branches).treePowerGraph k) ∧
    ¬ Upper ((tree branches).treePowerGraph k) (2 - 1 / (tree branches).density) := by
  refine ⟨balanced _, density _, roots_iff_degree_one _, exactly_one_bare _,
    power_lower hk, (power_lower hk).not_upper ?_⟩
  rw [density]
  norm_num

theorem not_bukh_conlon : ¬ BukhConlon := by
  intro h
  apply (power_lower (le_refl copies)).not_upper (e := 2 - 1 / (tree branches).density)
  · rw [density]
    norm_num
  · exact h (tree branches) (balanced _) copies copies_pos

end BC
