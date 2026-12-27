import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.Tactic

noncomputable section
open Finset
open scoped Classical
namespace Shadows

variable (K E : Type) [Field K] [Fintype K] [AddCommGroup E] [Module K E]
  [FiniteDimensional K E]

attribute [local instance] Fintype.ofFinite

def level (k : ℕ) : Finset (Submodule K E) := by
  letI : Finite E := Module.finite_of_finite K
  exact univ.filter (fun U => Module.finrank K U = k)

@[simp] theorem mem_level (k : ℕ) (U : Submodule K E) :
    U ∈ level K E k ↔ Module.finrank K U = k := by
  simp [level]

theorem level_nonempty {k : ℕ} (hk : k ≤ Module.finrank K E) :
    (level K E k).Nonempty := by
  obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_finrank hk
  refine ⟨Submodule.span K (Set.range v), ?_⟩
  rw [mem_level,finrank_span_eq_card hv,Fintype.card_fin]

abbrev Frame (j : ℕ) := {v : Fin j → E // LinearIndependent K v}

abbrev frameSpan {j : ℕ} (v : Frame K E j) : Submodule K E :=
  Submodule.span K (Set.range v.val)

omit [Fintype K] [FiniteDimensional K E] in
@[simp] theorem frameSpan_finrank {j : ℕ} (v : Frame K E j) :
    Module.finrank K (frameSpan K E v) = j := by
  simpa only [Fintype.card_fin] using finrank_span_eq_card v.property

theorem frame_card {j : ℕ} (hj : j ≤ Module.finrank K E) :
    Nat.card (Frame K E j) =
      ∏ i : Fin j, (Fintype.card K ^ Module.finrank K E - Fintype.card K ^ i.val) := by
  have : Finite E := Module.finite_of_finite K
  exact card_linearIndependent hj

theorem frame_card_real {j : ℕ} (hj : j ≤ Module.finrank K E) :
    (Nat.card (Frame K E j) : ℝ) =
      ∏ i ∈ range j,
        ((Fintype.card K : ℝ)^Module.finrank K E - (Fintype.card K : ℝ)^i) := by
  rw [frame_card K E hj,Nat.cast_prod]
  have he (i : Fin j) :
      ((Fintype.card K ^ Module.finrank K E - Fintype.card K ^ i.val : ℕ) : ℝ) =
        (Fintype.card K : ℝ)^Module.finrank K E - (Fintype.card K : ℝ)^i.val := by
    rw [Nat.cast_sub (Nat.pow_le_pow_right (Fintype.card_pos) (by omega)),
      Nat.cast_pow,Nat.cast_pow]
  simp_rw [he]
  exact Fin.prod_univ_eq_prod_range
    (fun i : ℕ => (Fintype.card K : ℝ)^Module.finrank K E - (Fintype.card K : ℝ)^i) j

end Shadows
