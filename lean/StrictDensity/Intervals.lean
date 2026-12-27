import Density.Recipe
import Density.Lower

/-! For a nonintegral target x, one star of smaller rational density
gives an exponent strictly exceeding the prediction at x. -/
noncomputable section
namespace Density

theorem lower_star {x : ℝ} {r : ℕ} (hr : 2 ≤ r)
    (hl : (r:ℝ) < x) (hu : x < (r:ℝ)+1) :
    ∃ ρ s : ℝ, 2 ≤ ρ ∧ ρ < x ∧ x-ρ < 1 ∧ x < s ∧ Admits ρ s := by
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  let a : ℝ := (r:ℝ)+1-x
  have ha : 0 < a := by unfold a; linarith
  have ha' : a < 1 := by unfold a; linarith
  have hrat : (r:ℝ) < x/a := (lt_div_iff₀ ha).mpr (by nlinarith)
  let m := ⌈x/a⌉₊ - 1
  have hmr : r ≤ m := by
    have := Nat.lt_ceil.mpr hrat
    dsimp [m]
    omega
  have hc : (m:ℝ) + 1 = ⌈x/a⌉₊ := by
    have h : m+1 = ⌈x/a⌉₊ := by
      have := Nat.lt_ceil.mpr hrat
      unfold m
      omega
    exact_mod_cast h
  have h₁ : (m:ℝ)*a < x := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ x/a by linarith)
    exact (lt_div_iff₀ ha).mp (by linarith)
  have h₂ : x < (m:ℝ)*a + 1 := by
    have h := (div_le_iff₀ ha).mp (show x/a ≤ (m:ℝ)+1 by rw [hc]; exact Nat.le_ceil _)
    linarith

  let ρ : ℝ := (m:ℝ)*(r+1)/(m+1:ℝ)
  have hmpos : 0 < (m:ℝ)+1 := by positivity
  have h₁' : ρ < x := by
    unfold ρ
    dsimp [a] at h₁
    exact (div_lt_iff₀ hmpos).mpr (by linarith)
  have hmr' : (r:ℝ) ≤ m := by exact_mod_cast hmr
  have hρ : (r:ℝ) ≤ ρ := by
    unfold ρ
    exact (le_div_iff₀ hmpos).mpr (by linarith)
  have hq : RationalDensity ρ := ⟨m*(r+1),m+1,by omega,by unfold ρ; push_cast; rfl⟩
  have h₂' : 2 ≤ ρ := hr'.trans hρ
  have he : (m:ℝ) * hubMass ρ r = ρ := by
    have h : ρ*((m:ℝ)+1) = (m:ℝ)*(r+1) := div_mul_cancel₀ _ hmpos.ne'
    unfold hubMass
    linarith
  have hmg : ((m-1:ℕ):ℝ) = (m:ℝ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one]
  have hl' : 0 ≤ hubMass ρ r := by unfold hubMass; linarith
  have hu' : hubMass ρ r ≤ 1 := by unfold hubMass; linarith
  have hstem : stemMass ρ 0 (m-1) r = 1-hubMass ρ r := by
    rw [stemMass,hmg]
    linarith
  have hd : Nonempty (Recipe ρ 1 (m-1) r) := by
    have ht := marked_zero_chain hq h₂'
    apply recipe_exists hq h₂' (by decide) (by omega) hr ht ht ⟨hl',hu'⟩
    · rw [hstem]
      constructor <;> linarith
    · rw [hstem]
      push_cast
      ring

  have hcost : x * (size 1 (m-1):ℝ) < (price 1 (m-1) r:ℝ) := by
    simp only [size,hubs,price,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    rw [hmg]
    dsimp [a] at h₂
    linarith
  have hsiz : 0 < (size 1 (m-1):ℝ) := by unfold size; positivity
  obtain ⟨s,hxs,hs⟩ := exists_between ((lt_div_iff₀ hsiz).mpr hcost)
  exact ⟨ρ,s,h₂',h₁',by linarith,hxs,1,m-1,r,hd,(lt_div_iff₀ hsiz).mp hs⟩

end Density

