import FromLeft.Upper
import FromLeft.Embed

/-! For both spectra the limit from below agrees with the strict value at r.
The power threshold in the lower bound depends only on r and the accuracy. -/
noncomputable section
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency.types false
namespace FromLeft
open Density BalancedTreePowers Endpoint

theorem uniform {r : ℕ} {B : ℝ} (hr : 2 ≤ r) (hB : B < 2-1/(r:ℝ)) :
    ∃ ε γ : ℝ, 0 < ε ∧ B < γ ∧ ∃ k₀ : ℕ, 0 < k₀ ∧
      ∀ ρ : ℝ, RationalDensity ρ → (r:ℝ)-ε < ρ → ρ < r →
        ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (T : RootedTree V),
          BC.StrictlyBalanced T ∧ T.density = ρ ∧ LeafRooted T ∧
            ∀ k ≥ k₀, LowerAt (T.treePowerGraph k) γ := by
  have hr₁ : (1:ℝ) < r := by exact_mod_cast hr
  obtain ⟨s,hs,hsr,hg⟩ := choose_slope hr₁ hB
  obtain ⟨g,h⟩ := exists_nat_gt ((2*s-r-1)/(r-s))
  have hp : s*(size 1 g:ℝ) < (price 1 g (r-1):ℝ) := by
    have hh := (div_lt_iff₀ (sub_pos.mpr hsr)).mp h
    unfold price size hubs
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one]
    linarith only [hh]
  have hr' : 0 < r-1 := by omega
  obtain ⟨c,k,hc,hk,γ,hγ,hlo⟩ := Density.fragment_lower hs hp hr'
  obtain ⟨ε,hε,hp⟩ := plans g (r-1) c hr'
  have hcast : ((r-1:ℕ):ℝ)+1 = r := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ r)
  rw [hcast] at hp
  refine ⟨ε,γ,hε,hg.trans hγ,k,hk,?_⟩
  intro ρ hq hl hu
  obtain ⟨P⟩ := hp ρ hq hl hu
  let _ : DecidableEq P.FullSite := P.site_dec
  let S := P.skeleton
  exact ⟨S.Vertex,inferInstance,inferInstance,S.tree,S.strict_balance P.interior,
    S.density,leaves S P.hρ,hlo P.fragment⟩

theorem left_limit {r : ℕ} (hr : 2 ≤ r) (L : Bool) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ρ : ℝ, RationalDensity ρ → (r:ℝ)-ε < ρ → ρ < r →
      (strictSpectrum ρ L).Nonempty ∧
      |sSup (strictSpectrum ρ L) - (2-1/(r:ℝ))| < δ ∧
      |sSup (spectrum ρ L) - (2-1/(r:ℝ))| < δ := by
  obtain ⟨ε,γ,hε,hγ,k,hk,h⟩ := uniform hr (sub_lt_self (2-1/(r:ℝ)) hδ)
  refine ⟨ε,hε,?_⟩
  intro ρ hq hl hu
  obtain ⟨V,hv,hd,T,hs,he,hL,hlo⟩ := h ρ hq hl hu
  have hmem : γ ∈ strictSpectrum ρ L := ⟨V,hv,hd,T,hs,he,fun _ => hL,k,hk,hlo k le_rfl⟩
  have bound (S : Set ℝ) (hS : S ⊆ spectrum ρ L) (hg : γ ∈ S) :
      |sSup S - (2-1/(r:ℝ))| < δ := by
    have hupper : 2-1/(r:ℝ) ∈ upperBounds S := fun _ hx => (below hr hu (hS hx)).le
    have hlow := le_csSup (show BddAbove S from ⟨_,hupper⟩) hg
    have hhi := csSup_le (show S.Nonempty from ⟨_,hg⟩) hupper
    rw [abs_lt]
    constructor <;> linarith only [hlow,hγ,hhi,hδ]
  exact ⟨⟨_,hmem⟩,bound _ sub hmem,bound _ (Set.Subset.refl _) (sub hmem)⟩

end FromLeft
