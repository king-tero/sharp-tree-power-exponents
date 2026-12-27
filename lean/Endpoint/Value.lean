import Endpoint.Main
import Endpoint.HalfOpen

/-! Sharp strict value exactly at an integer, using the projective norm graph. -/
noncomputable section
namespace Endpoint
open Density BalancedTreePowers

def star {r : ℕ} (hr : 2 ≤ r) : Skeleton (r:ℝ) Unit where
  top := ()
  parent := id
  height := fun _ => 0
  top_height := rfl
  step := by rintro ⟨⟩ hn; exact (hn rfl).elim
  roots := fun _ => r
  roots_pos := ⟨(),by omega⟩
  load := fun _ => 0
  range := fun _ => ⟨le_rfl,zero_le_one⟩
  mass := by rintro ⟨⟩; simp

theorem strict_integer_value {r : ℕ} (hr : 2 ≤ r) (L : Bool) :
    IsGreatest (strictSpectrum r L) (2-1/(r:ℝ)) := by
  let S := star hr
  have hs := S.strict_balance (by rintro ⟨⟩ hn; exact (hn rfl).elim)
  have hn : S.tree.EveryNonRootHasRootNeighbour := by
    rintro (u|z) hu
    · let z : S.Root := ⟨u,⟨0,show 0 < r by omega⟩⟩
      exact ⟨.inr z,S.inr_root z,(S.root_adj z).symm⟩
    · exact ((S.mem_interior _).mp hu trivial).elim
  have hmax := (S.tree.isBalanced_iff_maxDensity_eq_density.mp hs.1).trans S.density
  let k := Nat.factorial (r-1)+1
  have hlow := (corollary_three_int S.tree r k hn hr hmax (Nat.lt_succ_self _)).2
  rw [hmax] at hlow
  exact ⟨⟨S.Vertex,inferInstance,inferInstance,S.tree,hs,S.density,
    fun _ => S.leafRooted (by exact_mod_cast hr),k,Nat.succ_pos _,hlow⟩,
    fun _ h => integer_bound h⟩

theorem strict_jump {r : ℕ} (hr : 2 ≤ r) (L : Bool) :
    sSup (strictSpectrum r L) = 2-1/(r:ℝ) ∧
    2-1/(r:ℝ) < 2-1/((r:ℝ)+1/r) ∧
    ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∀ ρ : ℝ,
      RationalDensity ρ → (r:ℝ) < ρ → ρ < (r:ℝ)+ε →
      (strictSpectrum ρ L).Nonempty ∧ |sSup (strictSpectrum ρ L) - (2-1/((r:ℝ)+1/r))| < δ := by
  have hr₀ : 0 < (r:ℝ) := by positivity
  refine ⟨(strict_integer_value hr L).csSup_eq,
    exponent_strict hr₀ (lt_add_of_pos_right _ (by positivity)),?_⟩
  intro δ hδ
  obtain ⟨ε,hε,h⟩ := right_limit hr L hδ
  refine ⟨ε,hε,?_⟩
  intro ρ hq hl hu
  exact ⟨(h ρ hq hl hu).1,(h ρ hq hl hu).2.1⟩

end Endpoint

