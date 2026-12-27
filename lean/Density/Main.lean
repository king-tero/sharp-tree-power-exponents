import Density.Spectrum

/-! Counterexamples at every rational density from two on, and an exact
nonattained supremum, in particular at every integer density from two on. -/
namespace Density
open BalancedTreePowers

theorem sharp_ceiling {ρ : ℝ} {r M : ℕ}
    (hq : RationalDensity ρ) (hr : 2 ≤ r)
    (hl : (r:ℝ) ≤ ρ) (hu : ρ < (r:ℝ)+1)
    (hm : (M:ℝ) * (1+(r:ℝ)-ρ) = ρ-1) (leaves : Bool) :
    IsLUB (spectrum ρ leaves) (2 - 1 / (ρ + (1+(r:ℝ)-ρ)/r)) ∧
      (2 - 1 / (ρ + (1+(r:ℝ)-ρ)/r)) ∉ spectrum ρ leaves := by
  have hall : ∀ γ ∈ spectrum ρ leaves, γ < 2 - 1 / (ρ + (1+(r:ℝ)-ρ)/r) :=
    fun _ h => below_ceiling hr hl hu h

  refine ⟨⟨fun γ h => (hall γ h).le, ?_⟩, fun h => (lt_irrefl _) (hall _ h)⟩
  intro B hB
  by_contra! hlt
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hc : 1 < (ρ + (1+(r:ℝ)-ρ)/r) := by
    have ha : 0 < hubMass ρ r := by unfold hubMass; linarith
    have hq' := div_pos ha (by linarith : 0 < (r:ℝ))
    unfold hubMass at hq'
    linarith
  obtain ⟨s,hs,hu',hb⟩ := choose_slope hc hlt
  obtain ⟨γ,hγ,hg⟩ := reaches (ceiling_admits hq hr hl hu hm hu') hs
  exact (not_lt_of_ge (hB (hg.mem leaves))) (hb.trans hγ)

theorem rational_counterexample {ρ : ℝ}
    (hq : RationalDensity ρ) (hl : 2 ≤ ρ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (T : RootedTree V),
      T.IsBalanced ∧ T.density = ρ ∧ LeafRooted T ∧
        ∃ γ : ℝ, 2 - 1/ρ < γ ∧ ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k ≥ k₀,
          LowerAt (T.treePowerGraph k) γ ∧ ¬BC.Upper (T.treePowerGraph k) (2 - 1/T.density) := by
  obtain ⟨γ,hγ,V,hv,hd,T,hbal,hρ,hroot,k,hk,h⟩ :=
    reaches (star_admits hq hl) (by linarith)
  refine ⟨V,hv,hd,T,hbal,hρ,hroot,γ,hγ,k,hk,fun l hkl => ⟨h l hkl,?_⟩⟩
  rw [hρ]
  exact (h l hkl).not_upper hγ

theorem integer_supremum (r : ℕ) (hr : 2 ≤ r) (leaves : Bool) :
    IsLUB (spectrum r leaves) (2 - 1 / ((r : ℝ) + 1/r)) ∧
      (2 - 1 / ((r : ℝ) + 1/r)) ∉ spectrum r leaves := by
  have hq : RationalDensity r := ⟨r,1,by decide,by simp⟩
  have hm : ((r-1:ℕ):ℝ) * (1+(r:ℝ)-r) = (r:ℝ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ r)]
    push_cast
    ring
  simpa only [add_sub_cancel_right] using
    sharp_ceiling hq hr le_rfl (by linarith) hm leaves

theorem density_two (leaves : Bool) :
    IsLUB (spectrum 2 leaves) (8/5) ∧ (8/5) ∉ spectrum 2 leaves := by
  have h := integer_supremum 2 le_rfl leaves
  norm_num at h ⊢
  exact h

end Density


