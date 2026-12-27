import Endpoint.Uniform
import StrictDensity.Integer

/-! The right limit at every integer r ≥ 2, and uniform failures up to any
fixed point of the next unit interval. -/
noncomputable section
namespace Endpoint
open Density BalancedTreePowers

def strictSpectrum (ρ : ℝ) (leaves : Bool) : Set ℝ :=
  {γ | ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (T : RootedTree V),
    BC.StrictlyBalanced T ∧ T.density = ρ ∧ (leaves = true → LeafRooted T) ∧
      ∃ k : ℕ, 0 < k ∧ LowerAt (T.treePowerGraph k) γ}

lemma sub {ρ : ℝ} {L : Bool} : strictSpectrum ρ L ⊆ spectrum ρ L := by
  rintro _ ⟨V,hv,hd,T,hs,he,hL,h⟩
  exact ⟨V,hv,hd,T,hs.1,he,hL,h⟩

theorem integer_bound {r : ℕ} {L : Bool} {γ : ℝ}
    (h : γ ∈ strictSpectrum r L) : γ ≤ 2 - 1/(r:ℝ) := by
  obtain ⟨V,hv,hd,T,hs,he,_,k,hk,hl⟩ := h
  have hu := strict_integer_upper T hs he hk
  rw [he] at hu
  exact le_of_not_gt (fun h' => hl.not_upper h' hu)

lemma recip {a b δ : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hδ : 0 < δ)
    (h : b-a < δ) : 2-1/b < 2-1/a+δ := by
  have ha₀ : 0 < a := by linarith
  have hb₀ : 0 < b := by linarith
  have hx : 1 ≤ a*b := one_le_mul_of_one_le_of_one_le ha hb
  have he : (1/a - 1/b) < δ := by
    rw [div_sub_div _ _ ha₀.ne' hb₀.ne',div_lt_iff₀ (by positivity : 0 < a*b)]
    linarith only [h,mul_le_mul_of_nonneg_left hx hδ.le]
  linarith only [he]

lemma right_ceiling {r : ℕ} {ρ δ : ℝ} (hr : 2 ≤ r)
    (hl : (r:ℝ) < ρ) (hu : ρ < (r:ℝ)+1) (hδ : 0 < δ) (he : ρ < (r:ℝ)+δ) :
    2-1/ceiling ρ r < 2-1/((r:ℝ)+1/r)+δ := by
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hr₀ : 0 < (r:ℝ) := by linarith
  have hz : 0 < 1+(r:ℝ)-ρ := by linarith
  unfold ceiling hubMass
  refine recip (by linarith [show 0 < 1/(r:ℝ) by positivity])
    (by linarith [div_pos hz hr₀]) hδ ?_
  linarith only [he,div_le_div_of_nonneg_right (show 1+(r:ℝ)-ρ ≤ 1 by linarith) hr₀.le]

theorem right_limit {r : ℕ} (hr : 2 ≤ r) (L : Bool) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ρ : ℝ, RationalDensity ρ → (r:ℝ) < ρ → ρ < (r:ℝ)+ε →
      (strictSpectrum ρ L).Nonempty ∧
      |sSup (strictSpectrum ρ L) - (2-1/((r:ℝ)+1/r))| < δ ∧
      |sSup (spectrum ρ L) - (2-1/((r:ℝ)+1/r))| < δ := by
  obtain ⟨ε,γ,hε,hγ,_,k,hk,h⟩ := uniform_strict_near_integer hr
    (sub_lt_self (2-1/((r:ℝ)+1/r)) hδ)
  refine ⟨min ε (min 1 δ),lt_min hε (lt_min zero_lt_one hδ),?_⟩
  intro ρ hq hl hu
  have ht := lt_min_iff.mp (show ρ-(r:ℝ) < min ε (min 1 δ) by linarith)
  obtain ⟨V,hv,hd,T,hs,he,hL,hlo⟩ := h ρ hq hl (by linarith only [ht.1])
  have hmem : γ ∈ strictSpectrum ρ L := ⟨V,hv,hd,T,hs,he,fun _ => hL,k,hk,hlo k le_rfl⟩
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp ht.2
  have hu₁ : ρ < (r:ℝ)+1 := by linarith
  have hceil := right_ceiling hr hl hu₁ hδ (by linarith)
  have bound (S : Set ℝ) (hS : S ⊆ spectrum ρ L) (hg : γ ∈ S) :
      |sSup S - (2-1/((r:ℝ)+1/r))| < δ := by
    have hupper : 2-1/ceiling ρ r ∈ upperBounds S :=
      fun _ hx => (below_ceiling hr hl.le hu₁ (hS hx)).le
    have hlow := le_csSup (show BddAbove S from ⟨_,hupper⟩) hg
    have hhi := csSup_le (show S.Nonempty from ⟨_,hg⟩) hupper
    rw [abs_lt]
    constructor <;> linarith only [hlow,hγ,hhi,hceil]
  exact ⟨⟨_,hmem⟩,bound _ sub hmem,bound _ (Set.Subset.refl _) (sub hmem)⟩

end Endpoint

