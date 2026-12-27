import Envelope.LimitEstimates

noncomputable section
namespace Envelope

lemma boundedSpectrum_forget {ρ γ : ℝ} {leaves : Bool} {b : ℕ}
    (hγ : γ ∈ boundedSpectrum ρ leaves b) : γ ∈ Density.spectrum ρ leaves := by
  obtain ⟨V,hV,hd,T,hbal,hρ,hleaf,_,k,hk,hlo⟩ := hγ
  exact ⟨V,hV,hd,T,hbal,hρ,hleaf,k,hk,hlo⟩

lemma exists_C_gt {ρ s : ℝ} {r A B : ℕ} (hr : 2 ≤ r)
    (hl : (r:ℝ) ≤ ρ) (hA : 0 < A) (hB : 0 < B)
    (h : (r:ℝ)+1-ρ=(A:ℝ)/B) (hs : s < Density.ceiling ρ r) :
    ∃ b : ℕ, 0<b ∧ s < C ρ r A B b := by
  have hrp : (0:ℝ) < r := by exact_mod_cast (show 0<r by omega)
  have hgap : 0 < Density.ceiling ρ r-s := by linarith
  obtain ⟨b,hb⟩ := exists_nat_gt (max 1 (((r:ℝ)+1-ρ)/((r:ℝ)*(Density.ceiling ρ r-s))))
  have hbR : (1:ℝ) < b := lt_of_le_of_lt (le_max_left _ _) hb
  have hbp : 0 < b := by exact_mod_cast (lt_trans (by norm_num : (0:ℝ)<1) hbR)
  have herr : ((r:ℝ)+1-ρ)/((r:ℝ)*b) < Density.ceiling ρ r-s := by
    apply (div_lt_iff₀ (mul_pos hrp (by exact_mod_cast hbp))).mpr
    have hx := (div_lt_iff₀ (mul_pos hrp hgap)).mp (lt_of_le_of_lt (le_max_right _ _) hb)
    nlinarith
  exact ⟨b,hbp,by linarith [C_lower hr hl hA hB h hbp]⟩

theorem full_of_profile {ρ : ℝ} {r A B : ℕ} (hr : 2 ≤ r)
    (hl : (r:ℝ) ≤ ρ) (hu : ρ < (r:ℝ)+1) (hA : 0 < A) (hB : 0 < B)
    (h : (r:ℝ)+1-ρ=(A:ℝ)/B) (leaves : Bool)
    (bounded : ∀ b : ℕ, 0 < b → IsLUB (boundedSpectrum ρ leaves b) (2-1/C ρ r A B b)) :
    IsLUB (Density.spectrum ρ leaves) (2-1/Density.ceiling ρ r) := by
  refine ⟨fun γ hγ => (Density.below_ceiling hr hl hu hγ).le,?_⟩
  intro M hM
  by_contra! hlt
  have hrR : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hrp : (0:ℝ) < r := by linarith
  have hmass : 0 < Density.hubMass ρ r := by unfold Density.hubMass; linarith
  have hc : 1 < Density.ceiling ρ r := by
    unfold Density.ceiling
    have hp := div_pos hmass hrp
    linarith
  obtain ⟨s,hs,hsc,hMs⟩ := Density.choose_slope hc hlt
  obtain ⟨b,hb,hbC⟩ := exists_C_gt hr hl hA hB h hsc
  have hupper : M ∈ upperBounds (boundedSpectrum ρ leaves b) :=
    fun _ hγ => hM (boundedSpectrum_forget hγ)
  have hCM : 2-1/C ρ r A B b ≤ M := (bounded b hb).2 hupper
  have hinc := Density.exponent_strict (by linarith : 0<s) hbC
  linarith

end Envelope
