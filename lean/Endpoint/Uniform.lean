import Endpoint.Realize
import Bands.Lower
import Density.Main
import StrictDensity.Compact

/-! Strictly balanced trees attain every lower exponent below the integer
ceiling throughout a right neighbourhood, with a common power threshold. -/
noncomputable section
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency.types false
namespace Endpoint
open Density BalancedTreePowers

theorem reduced {ρ : ℝ} (hq : RationalDensity ρ) :
    ∃ p b : ℕ, 0 < b ∧ Nat.Coprime p b ∧ (b:ℝ)*ρ = p := by
  obtain ⟨p,b,hb,rfl⟩ := hq
  have hg := Nat.gcd_pos_of_pos_right p hb
  refine ⟨_,_,Nat.div_gcd_pos_of_pos_right p hb,Nat.coprime_div_gcd_div_gcd hg,?_⟩
  have hb' : ((b / p.gcd b:ℕ):ℝ) * (p.gcd b:ℝ) = b := by
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right p b)
  have hp' : ((p / p.gcd b:ℕ):ℝ) * (p.gcd b:ℝ) = p := by
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left p b)
  apply mul_right_cancel₀ (by positivity : (p.gcd b:ℝ) ≠ 0)
  rw [mul_right_comm,hb',hp',mul_div_cancel₀ _ (by positivity)]

theorem choose_core {s : ℝ} {r : ℕ} (hr : 2 ≤ r) (hs : s < (r:ℝ)+1/r) :
    ∃ u : ℕ, 2 ≤ u ∧ s*((core u r).size:ℝ) < (core u r).price := by
  have hr₀ : 0 < (r:ℝ) := by positivity
  have hs' : s-(r:ℝ) < 1/r := by linarith
  have ha : 0 < (r:ℝ)*r+1-s*r := by
    linarith only [(lt_div_iff₀ hr₀).mp hs']
  obtain ⟨u,hu⟩ := exists_nat_gt (max (2:ℝ) ((s+1-r)/((r:ℝ)*r+1-s*r)))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hu
  have hu' : 2 ≤ u := by exact_mod_cast h₁.le
  have eq : ((core u r).price:ℝ)+1=(r:ℝ)*(1+u*(r:ℝ))+u := by
    exact_mod_cast core_price u r hr
  refine ⟨u,hu',?_⟩
  rw [core_size u r hr]
  push_cast
  linarith only [(div_lt_iff₀ ha).mp h₂,eq]

theorem realize {ρ : ℝ} {r u c : ℕ} (P : Plan ρ u r c) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (T : RootedTree V),
      BC.StrictlyBalanced T ∧ T.density = ρ ∧ LeafRooted T ∧
        Nonempty (Bands.Fragment T (core u r) c) := by
  let _ : DecidableEq P.FullSite := P.fullSiteDecEq
  let S := P.skeleton
  exact ⟨S.Vertex,inferInstance,inferInstance,S.tree,S.strict_balance P.interior,
    S.density,S.leafRooted P.hρ,⟨P.fragment⟩⟩

theorem uniform_strict_near_integer {r : ℕ} {B : ℝ} (hr : 2 ≤ r)
    (hB : B < 2-1/((r:ℝ)+1/r)) :
    ∃ ε γ : ℝ, 0 < ε ∧ B < γ ∧ 2-1/((r:ℝ)+ε) < γ ∧
      ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ ρ : ℝ, RationalDensity ρ → (r:ℝ) < ρ → ρ < (r:ℝ)+ε →
        ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (T : RootedTree V),
          BC.StrictlyBalanced T ∧ T.density = ρ ∧ LeafRooted T ∧
            ∀ k ≥ k₀, LowerAt (T.treePowerGraph k) γ := by
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hr₀ : 0 < (r:ℝ) := by linarith
  have hC : (r:ℝ) < r+1/(r:ℝ) := lt_add_of_pos_right _ (by positivity)
  obtain ⟨s,hs,hsc,hs'⟩ := choose_slope (by linarith : 1 < (r:ℝ)+1/r)
    (max_lt hB (exponent_strict hr₀ hC))
  obtain ⟨hl,hg⟩ := max_lt_iff.mp hs'
  have hs₁ : (r:ℝ) < s := by
    by_contra! h
    linarith only [hg,one_div_le_one_div_of_le (by linarith : 0 < s) h]
  obtain ⟨u,hu,hp⟩ := choose_core hr hsc
  obtain ⟨c,k₀,hc,hk₀,γ,hγ,h⟩ := Bands.fragment_lower (B:=core u r) hs hp
    (by change 0 < r-1; omega)
  obtain ⟨ε,hε,hplan⟩ := plans hu hr hc
  let e := min ε (s-r)
  have he : 0 < e := lt_min hε (by linarith)
  have he₀ : 0 < (r:ℝ)+e := by positivity
  have he₁ : (r:ℝ)+e ≤ s := by linarith only [show e ≤ s-r from min_le_right _ _]
  refine ⟨e,γ,he,hl.trans hγ,by linarith only [hγ,one_div_le_one_div_of_le he₀ he₁],
    k₀,hk₀,?_⟩
  intro ρ hq hρ hρ'
  obtain ⟨p,b,hb,hpb,hb'⟩ := reduced hq
  have ht : ρ < (r:ℝ)+ε := hρ'.trans_le (add_le_add_right (min_le_left _ _) _)
  obtain ⟨P⟩ := hplan hb hpb hb' hρ ht
  obtain ⟨V,hv,hd,T,hbal,heq,hL,⟨F⟩⟩ := realize P
  exact ⟨V,hv,hd,T,hbal,heq,hL,h F⟩

end Endpoint

