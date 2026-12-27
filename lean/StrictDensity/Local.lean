import StrictDensity.Intervals
import StrictDensity.Perturb

/-! A common lower gap and a common power threshold on a whole neighbourhood. -/
noncomputable section
namespace Density
open BalancedTreePowers
open scoped Classical

def StrictFailure (σ : ℝ) (d : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (T : RootedTree V),
    BC.StrictlyBalanced T ∧ T.density = σ ∧ LeafRooted T ∧
      ∃ γ : ℝ, (2 - 1/σ) + 1/(d:ℝ) < γ ∧ ∀ k ≥ d,
        LowerAt (T.treePowerGraph k) γ ∧ ¬BC.Upper (T.treePowerGraph k) (2 - 1/T.density)

theorem StrictFailure.mono {σ : ℝ} {d D : ℕ} (h : StrictFailure σ d) (hd : 0 < d)
    (hD : d ≤ D) : StrictFailure σ D := by
  obtain ⟨V,hv,ht,T,hs,hσ,hL,γ,hγ,hk⟩ := h
  have he := one_div_le_one_div_of_le (by positivity : 0 < (d:ℝ)) (Nat.cast_le.mpr hD)
  exact ⟨V,hv,ht,T,hs,hσ,hL,γ,by linarith,fun k hk' => hk k (hD.trans hk')⟩

def window (d : ℕ) : Set ℝ :=
  {σ | ∀ p b : ℕ, d ≤ b → Nat.Coprime p b → (b:ℝ)*σ = p → StrictFailure σ d}

lemma window_mono {d D : ℕ} (hd : 0 < d) (h : d ≤ D) : window d ⊆ window D :=
  fun _ hx p b hb hp he => (hx p b (h.trans hb) hp he).mono hd h

theorem strict_local {x : ℝ} {r : ℕ} (hr : 2 ≤ r) (hl : (r:ℝ) < x) (hu : x < (r:ℝ)+1) :
    ∃ d : ℕ, 2 ≤ d ∧ ∃ ε : ℝ, 0 < ε ∧ Metric.ball x ε ⊆ window d := by

  obtain ⟨ρ,s,hρ,hx,hx',hs,u,g,l,⟨F⟩,hp⟩ := lower_star hr hl hu
  have hl' : 0 < l := Nat.lt_of_lt_of_le (by decide) F.r_ge
  obtain ⟨c,k₀,_,hk₀,γ,hγ,hg⟩ := fragment_lower (by linarith : 1 < s) hp hl'
  let S := F.skeleton c
  let m := Fintype.card (F.FullSite c)
  let ε := min (min ((x-ρ)/3) ((1-(x-ρ))/3)) (s-x)
  have hε : 0 < ε := by
    unfold ε
    exact lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  have hε₁ : ε ≤ (x-ρ)/3 := (min_le_left _ _).trans (min_le_left _ _)
  have hε₂ : ε ≤ (1-(x-ρ))/3 := (min_le_left _ _).trans (min_le_right _ _)
  have hε₃ : ε ≤ s-x := min_le_right _ _
  obtain ⟨d₁,hd₁⟩ := exists_nat_gt (((m:ℝ)+1)/ε)
  obtain ⟨d₂,hd₂⟩ := exists_nat_gt (1/(γ-(2-1/s)))
  let d := 2 + k₀ + d₁ + d₂
  have hd : 2 ≤ d := by dsimp [d]; omega
  have hdk : k₀ ≤ d := by dsimp [d]; omega
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr (by omega)
  have gap : 1/(d:ℝ) < γ-(2-1/s) := by
    have h := hd₂.trans_le (Nat.cast_le.mpr (by unfold d; omega : d₂ ≤ d))
    rw [div_lt_iff₀ (by linarith : 0 < γ-(2-1/s))] at h
    exact (div_lt_iff₀ hd').mpr (by linarith)
  refine ⟨d,hd,ε,hε,?_⟩
  intro σ hσ p b hb hpb he
  rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hσ
  have hb₂ : 2 ≤ b := hd.trans hb
  have hm : ((m:ℝ)+1)*(1/(b:ℝ)) < ε := by
    have h := hd₁.trans_le (Nat.cast_le.mpr (by dsimp [d] at hb; omega : d₁ ≤ b))
    rw [div_lt_iff₀ hε] at h
    rw [← mul_div_assoc,mul_one,div_lt_iff₀ (by positivity : 0 < (b:ℝ))]
    linarith
  have hs' : 2 ≤ σ := by linarith
  have hsmall : ((m:ℝ)+1)*(1/(b:ℝ)) < σ - ρ := by linarith
  have hlarge : σ - ρ + ((m:ℝ)+1)*(1/(b:ℝ)) < 1 := by linarith
  obtain ⟨V,hV,hdec,T,hstrict,heq,hleaf,hcopy⟩ := S.perturb hs' he hb₂ hpb hsmall hlarge
  have hgain := exponent_strict (by linarith : 0 < σ) (by linarith : σ < s)
  refine ⟨V,hV,hdec,T,hstrict,heq,hleaf,γ,by linarith,?_⟩
  intro k hk
  have h := (hg (F.fragment c) k (hdk.trans hk)).mono (hcopy k)
  refine ⟨h,h.not_upper ?_⟩
  rw [heq]
  linarith

end Density

