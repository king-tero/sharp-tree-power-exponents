import Density.Lower
import Density.Recipe
import Density.Upper

/-! Supremal lower exponents. The order of the quantifiers matters:
a single tree and a single power must work at all sufficiently large orders. -/
noncomputable section
namespace Density
open BalancedTreePowers

def spectrum (ρ : ℝ) (leaves : Bool) : Set ℝ :=
  {γ | ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (T : RootedTree V),
    T.IsBalanced ∧ T.density = ρ ∧ (leaves = true → LeafRooted T) ∧
      ∃ k : ℕ, 0 < k ∧ LowerAt (T.treePowerGraph k) γ}

lemma Reaches.mem {ρ γ : ℝ} (h : Reaches ρ γ) (leaves : Bool) : γ ∈ spectrum ρ leaves := by
  obtain ⟨V,hv,hd,T,hbal,hρ,hroot,k,hk,h⟩ := h
  exact ⟨V,hv,hd,T,hbal,hρ,fun _ => hroot,k,hk,h _ le_rfl⟩

theorem below_ceiling {ρ γ : ℝ} {r : ℕ} {leaves : Bool} (hr : 2 ≤ r)
    (hl : (r:ℝ) ≤ ρ) (hu : ρ < (r:ℝ)+1) (h : γ ∈ spectrum ρ leaves) :
    γ < 2 - 1 / ceiling ρ r := by
  obtain ⟨V,hv,hd,T,hbal,rfl,_,k,hk,hlo⟩ := h
  obtain ⟨s,hs,he,hu'⟩ := exponent_upper T hbal hr hl hu hk
  have hw : γ ≤ 2 - 1/s := le_of_not_gt (fun hh => hlo.not_upper hh hu')
  exact hw.trans_lt (exponent_strict hs he)


lemma choose_slope {B C : ℝ} (hc : 1 < C) (h : B < 2-1/C) :
    ∃ s : ℝ, 1 < s ∧ s < C ∧ B < 2-1/s := by
  have hc₀ : 0 < C := by linarith
  have h₁ : 1/C < 2-B := by linarith
  have hb₀ : 0 < 2-B := lt_trans (by positivity) h₁
  have h₂ : 1/(2-B) < C := by
    rw [div_lt_iff₀ hb₀, mul_comm]
    exact (div_lt_iff₀ hc₀).mp h₁
  obtain ⟨s,hs,hs'⟩ := exists_between (max_lt hc h₂)
  obtain ⟨hl,hu⟩ := max_lt_iff.mp hs
  refine ⟨s,hl,hs',?_⟩
  have h₃ : 1/s < 2-B := by
    rw [div_lt_iff₀ (by linarith : 0 < s), mul_comm]
    exact (div_lt_iff₀ hb₀).mp hu
  linarith

end Density
