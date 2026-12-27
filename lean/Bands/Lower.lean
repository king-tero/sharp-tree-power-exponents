import Bands.Avoid
import Bands.Parameters
import Bands.Safety
import Bands.Realize
import Density.Lower

/-! A lower exponent for an arbitrary pure alternating branch. -/
noncomputable section
namespace Bands
open BalancedTreePowers
open Density (LowerAt Reaches RationalDensity exponent_strict)
open scoped Classical
variable {ρ s : ℝ} {r : ℕ}

theorem fragment_lower {B : Pattern} (hs : 1 < s)
    (hp : s * (B.size:ℝ) < (B.price:ℝ)) (hr : 0 < B.arity B.y₀) :
    ∃ c k₀ : ℕ, 0 < c ∧ 0 < k₀ ∧ ∃ γ : ℝ, 2 - 1/s < γ ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] {T : RootedTree V},
        Fragment T B c → ∀ k ≥ k₀, LowerAt (T.treePowerGraph k) γ := by
  obtain ⟨a,b,w,hb,hw,hab,hs',he⟩ := parameters hs hp
  have hb' : 0 < b := by omega
  obtain ⟨d,hd⟩ := unsafe_bound B a b hb'
  let D := d + 1
  have hD : 0 < D := by unfold D; omega
  have hbad := hd D (Nat.le_succ d) hD
  let c := Fintype.card (Density.Row (2^b) D) + 1
  have hc : Fintype.card (Density.Row (2^b) D) ≤ c := Nat.le_succ _
  have hc' : 0 < c := Nat.succ_pos _
  let k₀ := 2^w*c
  have hk : 0 < k₀ := Nat.mul_pos (Nat.two_pow_pos w) hc'
  refine ⟨c,k₀,hc',hk,_,exponent_strict (by linarith : 0 < s) hs',?_⟩

  intro V hV hd T F
  suffices h : LowerAt (T.treePowerGraph k₀) (2 - 1/((a:ℝ)/b)) from
    fun _ hk' => h.mono (BC.power_mono T hk')
  apply Density.grow hb' hab
  intro L hL n hn
  have hu := appearance_bound B he hb hw hD hc hc' rfl rfl hL (hbad L hL)
  exact select_graph B F hr hk hD (Nat.two_pow_pos _) hn hu

lemma reaches (hq : RationalDensity ρ) (hr : 2 ≤ r)
    (hl : (r:ℝ) ≤ ρ) (hu : ρ < (r:ℝ)+1) (hs : 1 < s) (h : Viable ρ r s) :
    ∃ γ : ℝ, 2 - 1/s < γ ∧ Reaches ρ γ := by
  obtain ⟨B,hp⟩ := h
  obtain ⟨c,k₀,_,hk,γ,hγ,hg⟩ := fragment_lower (B := B.pattern) hs hp (Nat.lt_of_lt_of_le (by decide) hr)
  obtain ⟨V,hV,hd,T,hbal,hρ,hleaf,⟨G⟩⟩ := realize hq hr hl hu B c
  exact ⟨γ,hγ,V,hV,hd,T,hbal,hρ,hleaf,k₀,hk,hg G⟩

end Bands

