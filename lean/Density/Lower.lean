import Density.Avoid
import Density.Parameters
import Density.Growth
import Density.Realize

/-! From a realizable fragment to ordinary extremal numbers, at every sufficiently
large order and for every sufficiently large fixed power. -/
noncomputable section
namespace Density
open BalancedTreePowers
open scoped Classical

def Reaches (ρ γ : ℝ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (T : RootedTree V),
    T.IsBalanced ∧ T.density = ρ ∧ LeafRooted T ∧
      ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k ≥ k₀, LowerAt (T.treePowerGraph k) γ

lemma exponent_strict {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    2 - 1/s < 2 - 1/t := by
  exact sub_lt_sub_left (one_div_lt_one_div_of_lt hs hst) _

theorem fragment_lower {s : ℝ} {u g r : ℕ} (hs : 1 < s)
    (hp : s * (size u g:ℝ) < (price u g r:ℝ)) (hr : 0 < r) :
    ∃ c k₀ : ℕ, 0 < c ∧ 0 < k₀ ∧ ∃ γ : ℝ, 2 - 1/s < γ ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] {T : RootedTree V},
        Fragment T u g r c → ∀ k ≥ k₀, LowerAt (T.treePowerGraph k) γ := by
  obtain ⟨a,b,w,hb,hw,hab,hs',he⟩ := parameters hs hp
  have hb' : 0 < b := by omega
  obtain ⟨d₁,h₁⟩ := safe_bound (Fin r ⊕ Fin u) a b hb'
  obtain ⟨d₂,h₂⟩ := safe_bound (Fin r ⊕ Unit) a b hb'
  let D := d₁ + d₂ + 1
  have hD : 0 < D := by unfold D; omega
  have h₁' := h₁ D (by unfold D; omega) hD
  have h₂' := h₂ D (by unfold D; omega) hD

  let c := Fintype.card (Row (2^b) D) + 1
  have hc : Fintype.card (Row (2^b) D) ≤ c := Nat.le_succ _
  have hc' : 0 < c := Nat.succ_pos _
  let k₀ := 2^w*c
  have hk : 0 < k₀ := Nat.mul_pos (Nat.two_pow_pos w) hc'
  refine ⟨c,k₀,hc',hk,_,exponent_strict (by linarith : 0 < s) hs',?_⟩
  intro V hV hd T F
  suffices h : LowerAt (T.treePowerGraph k₀) (2 - 1/((a:ℝ)/b)) from
    fun _ hk' => h.mono (BC.power_mono T hk')
  apply grow hb' hab
  intro L hL n hn
  have hu := appearance_bound he hb hw hD hc hc' rfl rfl hL (h₁' L hL) (h₂' L hL)
  exact select_graph F hr hk hD (Nat.two_pow_pos _) hn hu

lemma reaches {ρ s : ℝ} (h : Admits ρ s) (hs : 1 < s) :
    ∃ γ : ℝ, 2 - 1/s < γ ∧ Reaches ρ γ := by
  obtain ⟨u,g,r,⟨F⟩,hp⟩ := h
  obtain ⟨c,k₀,_,hk,γ,hγ,hg⟩ := fragment_lower hs hp (Nat.lt_of_lt_of_le (by decide) F.r_ge)
  obtain ⟨V,hV,hd,T,hbal,hρ,hleaf,⟨G⟩⟩ := realize F c
  exact ⟨γ,hγ,V,hV,hd,T,hbal,hρ,hleaf,k₀,hk,hg G⟩

end Density
