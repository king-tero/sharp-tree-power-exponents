import Envelope.Spectrum
import Envelope.Punctured

noncomputable section
namespace Envelope
open Density BalancedTreePowers

variable {x ρ β δ : ℝ} {r : ℕ}

theorem reaches_ceiling (hq : RationalDensity ρ) (hr : 2 ≤ r)
    (hl : (r:ℝ) ≤ ρ) (hu : ρ < (r:ℝ)+1) : Good ρ r := by
  intro β hβ
  obtain ⟨A,B,hA,hB,h⟩ := mass_of_rational hq hu
  have hrR : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hrp : (0:ℝ) < r := by linarith
  have hc : 1 < ceiling ρ r := by
    unfold ceiling hubMass
    linarith [div_pos (show (0:ℝ) < 1+r-ρ by linarith) hrp]
  obtain ⟨s,hs,hsc,hbs⟩ := choose_slope hc hβ
  obtain ⟨b,_,hb⟩ := exists_C_gt hr hl hA hB h hsc
  obtain ⟨I,hI,hdec,S,_,k,γ,hk,hγ,ht⟩ := profile_lower hr hl hu hA hB h hs hb
  exact ⟨I,hI,hdec,S,k,γ,hk,hbs.trans hγ,ht k le_rfl⟩

/-- For any strictly smaller target, one power and one lower exponent work
throughout a punctured interval. The trees may depend on the density. -/
theorem strict_uniform (hr : 2 ≤ r)
    (hl : (r:ℝ) < x) (hu : x < (r:ℝ)+1)
    (hβ : β < 2-1/ceiling x r) :
    ∃ ε γ : ℝ, 0 < ε ∧ β < γ ∧ ∃ k : ℕ, 0 < k ∧
      ∀ σ : ℝ, RationalDensity σ → σ ≠ x → |σ-x| < ε →
        ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (T : RootedTree V),
          BC.StrictlyBalanced T ∧ T.density = σ ∧ LeafRooted T ∧
            ∀ j ≥ k, LowerAt (T.treePowerGraph j) γ := by
  obtain ⟨ε,γ,he,hg,k,hk,h⟩ := uniform_lower hr hl hu
    (fun _ hq ht hs => reaches_ceiling hq hr ht.le (hs.trans hu)) hβ
  refine ⟨ε,γ,he,hg,k,hk,?_⟩
  intro σ hq hn hx
  obtain ⟨V,hV,hdec,T,hbal,hd,hL,ht⟩ := h σ hq hn hx
  exact ⟨V,hV,hdec,T,hbal,hd,hL,fun _ hj => ht.mono (BC.power_mono T hj)⟩

/-- Both spectra have the same punctured limit at every real point strictly
between successive integers above two, including irrational points. -/
theorem common_limit (hr : 2 ≤ r)
    (hl : (r:ℝ) < x) (hu : x < (r:ℝ)+1) (leaves : Bool) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ σ : ℝ, RationalDensity σ → σ ≠ x → |σ-x| < ε →
      (Endpoint.strictSpectrum σ leaves).Nonempty ∧
      |sSup (Endpoint.strictSpectrum σ leaves) - (2-1/ceiling x r)| < δ ∧
      |sSup (Density.spectrum σ leaves) - (2-1/ceiling x r)| < δ :=
  punctured_limit_both hr hl hu
    (fun _ hq ht hs => reaches_ceiling hq hr ht.le (hs.trans hu)) leaves hδ

end Envelope

