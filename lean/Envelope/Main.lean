import Envelope.Integer
import Envelope.Window
import Envelope.Defect

/-! Rooted tree powers with a prescribed number of interior vertices
without a root neighbour. -/
noncomputable section
namespace Envelope
open Density

theorem profile_window {ρ : ℝ} {r : ℕ} (hq : RationalDensity ρ) (hr : 2 ≤ r)
    (hl : (r:ℝ) ≤ ρ) (hu : ρ < (r:ℝ)+1) (b : ℕ) (leaves exact : Bool) :
    IsLUB (spectrum ρ leaves b exact) (2-1/Window ρ r b) := by
  obtain ⟨A,B,hA,hB,h⟩ := mass_of_rational hq hu
  rw [← C_eq_window hr hl hu hA hB h]
  exact profile hr hl hu hA hB h b leaves exact

theorem window_bounds {ρ : ℝ} {r b : ℕ} (hq : RationalDensity ρ) (hr : 2 ≤ r)
    (hl : (r:ℝ) ≤ ρ) (hu : ρ < (r:ℝ)+1) (hb : 0 < b) :
    ρ < Window ρ r b ∧
    ceiling ρ r-((r:ℝ)+1-ρ)/((r:ℝ)*b) ≤ Window ρ r b ∧
    Window ρ r b ≤ ceiling ρ r-((r:ℝ)+1-ρ)/((r:ℝ)*((r:ℝ)*b+1)) := by
  obtain ⟨A,B,hA,hB,h⟩ := mass_of_rational hq hu
  rw [← C_eq_window hr hl hu hA hB h]
  exact ⟨rho_lt_C hr hl hu hA hB h hb,C_lower hr hl hA hB h hb,C_upper hr hl hu hA hB h hb⟩

/-- At each rational density at least two the allowance of just one exception
can increase the extremal exponent. -/
theorem one_bare_failure {ρ : ℝ} (hq : RationalDensity ρ) (hρ : 2 ≤ ρ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (T : BalancedTreePowers.RootedTree V),
      T.IsBalanced ∧ T.density = ρ ∧ LeafRooted T ∧ bareCount T = 1 ∧
      ∃ (k₀ : ℕ) (γ : ℝ), 0 < k₀ ∧ 2-1/ρ < γ ∧
        ∀ k ≥ k₀, LowerAt (T.treePowerGraph k) γ := by
  let r := ⌊ρ⌋₊
  have hr : 2 ≤ r := Nat.le_floor hρ
  have hl : (r:ℝ) ≤ ρ := Nat.floor_le (by linarith)
  have hu : ρ < (r:ℝ)+1 := by simpa [r] using Nat.lt_succ_floor ρ
  obtain ⟨A,B,hA,hB,h⟩ := mass_of_rational hq hu
  have hc := rho_lt_C hr hl hu hA hB h (by decide : 0 < 1)
  obtain ⟨I,hI,hdec,S,hb,ht⟩ := profile_lower hr hl hu hA hB h (by linarith : 1 < ρ) hc
  exact ⟨S.Vertex,inferInstance,inferInstance,S.tree,S.balanced,S.density,
    S.leafRooted hρ,hb,ht⟩

end Envelope

