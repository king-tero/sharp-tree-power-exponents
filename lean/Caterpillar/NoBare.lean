import Caterpillar.BodyOps
import Density.Scope

noncomputable section
namespace Caterpillar

theorem no_bare_body {ρ : ℝ} (hq : Density.RationalDensity ρ) (hρ : 2 ≤ ρ) :
    ∃ P : Body ρ, P.bare=0 ∧ P.weight=1 := by
  obtain ⟨p,q,hq,hρeq⟩ := hq
  let r := Nat.floor ρ
  have hρ₀ : 0 ≤ ρ := by linarith
  have hr : 2 ≤ r := (Nat.le_floor_iff hρ₀).mpr hρ
  have hrl : (r:ℝ) ≤ ρ := Nat.floor_le hρ₀
  have hru : ρ < (r:ℝ)+1 := by simpa [r] using Nat.lt_succ_floor ρ
  let h := (r:ℝ)+1-ρ
  have hh : 0<h ∧ h≤1 := by dsimp [h]; constructor <;> linarith
  have he : (r:ℝ)+1-h=ρ := by dsimp [h]; ring
  obtain ⟨E,_,hbE,hwE⟩ := leaf (by omega : 0<r) ⟨hh.1.le,hh.2⟩ he
  let m := 2*q-1
  have hm : 0<m := by dsimp [m]; omega
  have hmNat : m+1=2*q := by dsimp [m]; omega
  have hmR : (m:ℝ)+1=2*(q:ℝ) := by exact_mod_cast hmNat
  have hqR : (q:ℝ)*ρ=p := by rw [hρeq]; field_simp
  obtain ⟨P,_,hbP,⟨L,hLP⟩,hpP⟩ := marked_extend E hr hh he m
  have htotal : E.weight+(m:ℝ)*h=2*(q:ℝ)*h := by
    rw [hwE]
    calc
      h+(m:ℝ)*h=((m:ℝ)+1)*h := by ring
      _=2*(q:ℝ)*h := by rw [hmR]
  have hP : P.weight=((2*q*(r+1):ℕ):ℝ)-((2*p+L:ℕ):ℝ) := by
    rw [hLP,htotal]
    dsimp [h]
    push_cast
    nlinarith
  have hpos := hpP hm
  have hupper := (P.sc.range P.sc.top).2
  have hltR : ((2*p+L:ℕ):ℝ) < ((2*q*(r+1):ℕ):ℝ) := by linarith
  have hleR : ((2*q*(r+1):ℕ):ℝ) ≤ ((2*p+L:ℕ):ℝ)+1 := by linarith
  have hlt : 2*p+L < 2*q*(r+1) := by exact_mod_cast hltR
  have hle : 2*q*(r+1) ≤ 2*p+L+1 := by exact_mod_cast hleR
  have heq : 2*q*(r+1)=2*p+L+1 := by omega
  have heqR : ((2*q*(r+1):ℕ):ℝ)=((2*p+L:ℕ):ℝ)+1 := by exact_mod_cast heq
  exact ⟨P,hbP.trans hbE,by linarith⟩

end Caterpillar
