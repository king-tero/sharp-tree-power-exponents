import Envelope.PuncturedAux

/-! Conditional punctured continuity of the strict and ordinary exponent envelopes. -/
noncomputable section
namespace Envelope
open Density BalancedTreePowers
open scoped Classical

def Good (ρ : ℝ) (r : ℕ) :=
  ∀ β : ℝ, β < 2-1/Density.ceiling ρ r →
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I)
      (S : Density.Skeleton ρ I) (k : ℕ) (γ : ℝ),
      0 < k ∧ β < γ ∧ Density.LowerAt (S.tree.treePowerGraph k) γ

lemma continuousAt_exponent {x : ℝ} {r : ℕ} (hr : 2 ≤ r)
    (hl : (r:ℝ) < x) (hu : x < (r:ℝ)+1) :
    ContinuousAt (fun y : ℝ => 2-1/Density.ceiling y r) x := by
  have hr₀ : 0 < (r:ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hc : 0 < ceiling x r := by
    unfold ceiling hubMass
    exact add_pos (hr₀.trans hl) (div_pos (by linarith) hr₀)
  unfold ceiling hubMass
  fun_prop (disch := exact hc.ne')

private lemma rational_between {l x : ℝ} (hl : 0 < l) (hx : l < x) :
    ∃ ρ : ℝ, RationalDensity ρ ∧ l < ρ ∧ ρ < x := by
  obtain ⟨q,hq,hqx⟩ := exists_rat_btwn hx
  have hn : 0 ≤ q.num := (Rat.num_pos.mpr (Rat.cast_pos.mp (hl.trans hq))).le
  refine ⟨q,⟨q.num.toNat,q.den,q.den_pos,?_⟩,hq,hqx⟩
  have he : (q.num.toNat:ℝ) = (q.num:ℝ) := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg hn]
  rw [Rat.cast_def,he]

/-- A common power and lower exponent work throughout a punctured rational
neighbourhood, even though the strictly balanced tree can vary with density. -/
theorem uniform_lower {x β : ℝ} {r : ℕ} (hr : 2 ≤ r)
    (hl : (r:ℝ) < x) (hu : x < (r:ℝ)+1)
    (good : ∀ ρ : ℝ, RationalDensity ρ → (r:ℝ) < ρ → ρ < x → Good ρ r)
    (hβ : β < 2-1/Density.ceiling x r) :
    ∃ ε γ : ℝ, 0 < ε ∧ β < γ ∧ ∃ k : ℕ, 0 < k ∧
      ∀ σ : ℝ, RationalDensity σ → σ ≠ x → |σ-x| < ε →
        ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (T : RootedTree V),
          BC.StrictlyBalanced T ∧ T.density = σ ∧ LeafRooted T ∧
            Density.LowerAt (T.treePowerGraph k) γ := by
  obtain ⟨e,he,hcont⟩ := Metric.continuousAt_iff.mp
    (continuousAt_exponent hr hl hu) ((2-1/ceiling x r)-β) (sub_pos.mpr hβ)
  let l := max (r:ℝ) (x-min e (1/2))
  have hlx : l < x := max_lt hl (by have := lt_min he (by norm_num : (0:ℝ)<1/2); linarith)
  obtain ⟨ρ,hq,hρ,hρx⟩ := rational_between
    (lt_of_lt_of_le (by positivity : (0:ℝ)<r) (le_max_left _ _)) hlx
  have hρr : (r:ℝ) < ρ := (le_max_left _ _).trans_lt hρ
  have hne : |ρ-x| < e := by
    rw [abs_of_neg (sub_neg.mpr hρx)]
    have hh := (le_max_right (r:ℝ) (x-min e (1/2))).trans_lt hρ
    linarith [min_le_left e (1/2)]
  have hβρ : β < 2-1/ceiling ρ r := by
    have hh := hcont (by simpa only [Real.dist_eq] using hne)
    rw [Real.dist_eq,abs_lt] at hh
    linarith only [hh.1]
  obtain ⟨I,hI,hd,S,k,γ,hk,hγ,hlo⟩ := good ρ hq hρr hρx β hβρ
  have hgap : x-ρ < 1 := by
    have hh := (le_max_right (r:ℝ) (x-min e (1/2))).trans_lt hρ
    linarith [min_le_right e (1/2)]
  obtain ⟨ε,hε,hpert⟩ := uniform_perturb S
    (by
      have : (2:ℝ) ≤ r := by exact_mod_cast hr
      linarith) hρx hgap
  refine ⟨ε,γ,hε,hγ,k,hk,?_⟩
  intro σ hσ hσx hnear
  obtain ⟨V,hV,hdec,T,hbal,heq,hL,hcopy⟩ := hpert σ hσ hσx hnear
  exact ⟨V,hV,hdec,T,hbal,heq,hL,hlo.mono (hcopy k)⟩

theorem punctured_limit_both {x : ℝ} {r : ℕ} (hr : 2 ≤ r)
    (hl : (r:ℝ) < x) (hu : x < (r:ℝ)+1)
    (good : ∀ ρ : ℝ, RationalDensity ρ → (r:ℝ) < ρ → ρ < x → Good ρ r)
    (L : Bool) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ σ : ℝ, RationalDensity σ → σ ≠ x → |σ-x| < ε →
      (Endpoint.strictSpectrum σ L).Nonempty ∧
      |sSup (Endpoint.strictSpectrum σ L) - (2-1/Density.ceiling x r)| < δ ∧
      |sSup (Density.spectrum σ L) - (2-1/Density.ceiling x r)| < δ := by
  obtain ⟨ε,γ,hε,hγ,k,hk,h⟩ := uniform_lower hr hl hu good
    (sub_lt_self (2-1/ceiling x r) hδ)
  obtain ⟨e,he,hcont⟩ := Metric.continuousAt_iff.mp
    (continuousAt_exponent hr hl hu) δ hδ
  let η := min ε (min e (min (x-r) ((r:ℝ)+1-x)))
  have hη : 0 < η := lt_min hε (lt_min he (lt_min (by linarith) (by linarith)))
  refine ⟨η,hη,?_⟩
  intro σ hq hne hnear
  obtain ⟨h₁,hrest⟩ := lt_min_iff.mp hnear
  obtain ⟨h₂,hrest⟩ := lt_min_iff.mp hrest
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp hrest
  have hσl : (r:ℝ) ≤ σ := by linarith [(abs_lt.mp h₃).1]
  have hσu : σ < (r:ℝ)+1 := by linarith [(abs_lt.mp h₄).2]
  obtain ⟨V,hV,hdec,T,hbal,heq,hL,hlo⟩ := h σ hq hne h₁
  have hmem : γ ∈ Endpoint.strictSpectrum σ L :=
    ⟨V,hV,hdec,T,hbal,heq,fun _ => hL,k,hk,hlo⟩
  have hceil : 2-1/ceiling σ r < (2-1/ceiling x r)+δ := by
    have hh := hcont (by simpa only [Real.dist_eq] using h₂)
    rw [Real.dist_eq,abs_lt] at hh
    linarith only [hh.2]
  have bound (S : Set ℝ) (hS : S ⊆ spectrum σ L) (hg : γ ∈ S) :
      |sSup S - (2-1/ceiling x r)| < δ := by
    have hupper : 2-1/ceiling σ r ∈ upperBounds S :=
      fun _ hx => (below_ceiling hr hσl hσu (hS hx)).le
    have hlow := le_csSup (show BddAbove S from ⟨_,hupper⟩) hg
    have hhi := csSup_le (show S.Nonempty from ⟨_,hg⟩) hupper
    rw [abs_lt]
    constructor <;> linarith only [hlow,hγ,hhi,hceil]
  exact ⟨⟨_,hmem⟩,bound _ Endpoint.sub hmem,
    bound _ (Set.Subset.refl _) (Endpoint.sub hmem)⟩

theorem punctured_limit {x : ℝ} {r : ℕ} (hr : 2 ≤ r)
    (hl : (r:ℝ) < x) (hu : x < (r:ℝ)+1)
    (good : ∀ ρ : ℝ, Density.RationalDensity ρ → (r:ℝ) < ρ → ρ < x → Good ρ r)
    (L : Bool) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ σ : ℝ, Density.RationalDensity σ → σ ≠ x → |σ-x| < ε →
      (Endpoint.strictSpectrum σ L).Nonempty ∧
      |sSup (Endpoint.strictSpectrum σ L) - (2-1/Density.ceiling x r)| < δ := by
  obtain ⟨ε,hε,h⟩ := punctured_limit_both hr hl hu good L hδ
  exact ⟨ε,hε,fun σ hq hne hn => ⟨(h σ hq hne hn).1,(h σ hq hne hn).2.1⟩⟩

end Envelope
