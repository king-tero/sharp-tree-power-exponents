import Endpoint.Uniform

/-! For strictly balanced trees, the possible exceptions can accumulate in
a unit interval only at its upper endpoint. -/
noncomputable section
namespace Endpoint
open Density BalancedTreePowers

theorem failures_near {r : ℕ} (hr : 2 ≤ r) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ d : ℕ, 2 ≤ d ∧ ∀ ρ : ℝ,
      RationalDensity ρ → (r:ℝ) < ρ → ρ < (r:ℝ)+ε → StrictFailure ρ d := by
  have hr₀ : 0 < (r:ℝ) := by positivity
  obtain ⟨ε,γ,hε,_,hγ,k,hk,h⟩ := uniform_strict_near_integer hr
    (exponent_strict hr₀ (lt_add_of_pos_right _ (by positivity : 0 < 1/(r:ℝ))))
  obtain ⟨n,hn⟩ := exists_nat_gt (1/(γ-(2-1/((r:ℝ)+ε))))
  let d := 2+k+n
  have hd : 2 ≤ d := by dsimp [d]; omega
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr (by omega)
  have gap : 1/(d:ℝ) < γ-(2-1/((r:ℝ)+ε)) := by
    have h' := hn.trans_le (Nat.cast_le.mpr (by unfold d; omega : n ≤ d))
    rw [div_lt_iff₀ (by linarith : 0 < γ-(2-1/((r:ℝ)+ε)))] at h'
    exact (div_lt_iff₀ hd').mpr (by linarith only [h'])
  refine ⟨ε,hε,d,hd,?_⟩
  intro ρ hq hl hu
  obtain ⟨V,hv,ht,T,hs,he,hL,hlo⟩ := h ρ hq hl hu
  have hρ := exponent_strict (hr₀.trans hl) hu
  refine ⟨V,hv,ht,T,hs,he,hL,γ,by linarith only [gap,hρ],?_⟩
  intro l hl'
  have ha := hlo l (by unfold d at hl'; omega)
  exact ⟨ha,ha.not_upper (by rw [he]; exact hρ.trans hγ)⟩

theorem uniform_strict_half_open {r : ℕ} {u : ℝ} (hr : 2 ≤ r)
    (hu : u < (r:ℝ)+1) :
    ∃ d : ℕ, 2 ≤ d ∧ ∀ p b : ℕ, d ≤ b → Nat.Coprime p b →
      (r:ℝ) < (p:ℝ)/b → (p:ℝ)/b ≤ u →
        ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (T : RootedTree V),
          BC.StrictlyBalanced T ∧ T.density = (p:ℝ)/b ∧ LeafRooted T ∧
            ∃ γ : ℝ, (2 - 1/T.density) + 1/(d:ℝ) < γ ∧ ∀ k ≥ d,
              LowerAt (T.treePowerGraph k) γ ∧ ¬BC.Upper (T.treePowerGraph k) (2 - 1/T.density) := by
  obtain ⟨ε,hε,a,ha,hnear⟩ := failures_near hr
  obtain ⟨c,hc,hfar⟩ := strict_compact (K:=Set.Icc ((r:ℝ)+ε) u) isCompact_Icc
    (fun _ hx => ⟨r,hr,(lt_add_of_pos_right _ hε).trans_le hx.1,hx.2.trans_lt hu⟩)
  let d := max a c
  have ha' : a ≤ d := le_max_left _ _
  have hc' : c ≤ d := le_max_right _ _
  refine ⟨d,ha.trans ha',?_⟩
  intro p b hb hpb hl hu'
  have h : StrictFailure ((p:ℝ)/b) d := by
    rcases lt_or_ge ((p:ℝ)/b) ((r:ℝ)+ε) with h|h
    · exact (hnear _ ⟨p,b,by omega,rfl⟩ hl h).mono (by omega) ha'
    · exact (hfar p b (hc'.trans hb) hpb ⟨h,hu'⟩).mono (by omega) hc'
  obtain ⟨V,hv,ht,T,hs,hρ,hL,γ,hγ,hk⟩ := h
  exact ⟨V,hv,ht,T,hs,hρ,hL,γ,by rwa [hρ],hk⟩

end Endpoint

