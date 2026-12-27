import Envelope.Spectrum

noncomputable section
namespace Envelope

lemma integer_C {r : ℕ} (hr : 2 ≤ r) (b : ℕ) :
    C (r:ℝ) r 1 1 b=(r:ℝ)+(b:ℝ)/((r:ℝ)*b+1) := by
  by_cases hb : b=0
  · subst b
    simp [C_zero]
  have hbpos : 0<b := by omega
  have hr1 : 1 ≤ r := by omega
  have hr₀ : (r:ℝ) ≠ 0 := by exact_mod_cast (show r≠0 by omega)
  have hden : (r:ℝ)*b+1 ≠ 0 := by positivity
  have hslope : slope r 1 1 b 0=(r:ℝ)+(b:ℝ)/((r:ℝ)*b+1) := by
    simp only [slope, denom, Nat.mul_one, Nat.div_one, Nat.add_zero,
      Nat.cast_add, Nat.cast_mul, Nat.cast_sub hr1, Nat.cast_one]
    field_simp
    ring
  have hceiling : Density.ceiling (r:ℝ) r-1/((r:ℝ)*((r:ℝ)*b+1)) =
      (r:ℝ)+(b:ℝ)/((r:ℝ)*b+1) := by
    unfold Density.ceiling Density.hubMass
    field_simp
    ring
  apply le_antisymm
  · have hu := C_upper hr (le_rfl : (r:ℝ) ≤ r) (by linarith)
      (by decide : 0<1) (by decide : 0<1) (by simp) hbpos
    simpa only [add_sub_cancel_left, hceiling] using hu
  · rw [←hslope]
    exact slope_le_C (r:ℝ) r 1 1 b hbpos le_rfl (by decide)

theorem integer_profile {r : ℕ} (hr : 2 ≤ r) (b : ℕ) (leaves exact : Bool) :
    IsLUB (spectrum (r:ℝ) leaves b exact)
      (2-1/((r:ℝ)+(b:ℝ)/((r:ℝ)*b+1))) := by
  have h := profile hr (le_rfl : (r:ℝ) ≤ r) (by linarith)
    (by decide : 0<1) (by decide : 0<1) (by simp) b leaves exact
  simpa only [integer_C hr b] using h

theorem one_exception_two (leaves exact : Bool) :
    IsLUB (spectrum 2 leaves 1 exact) (11/7) := by
  have h := integer_profile (r:=2) (by decide) 1 leaves exact
  norm_num at h ⊢
  exact h

theorem two (leaves : Bool) : IsLUB (Density.spectrum 2 leaves) (8/5) := by
  have hq : Density.RationalDensity 2 := ⟨2,1,by decide,by norm_num⟩
  have h := full (r:=2) hq (by decide) le_rfl (by norm_num) leaves
  norm_num [Density.ceiling, Density.hubMass] at h
  exact h

end Envelope
