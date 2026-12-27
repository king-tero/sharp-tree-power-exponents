import Caterpillar.BodyOps

noncomputable section
namespace Caterpillar

def stageSize (h : ℝ) (r i : ℕ) : ℕ := ⌈(r:ℝ)*i/h⌉₊
def stageLoad (h : ℝ) (r i : ℕ) : ℝ := h*(stageSize h r i:ℝ)-(r:ℝ)*i

lemma stage_range {h : ℝ} (r i : ℕ) (hh : 0 < h) :
    0 ≤ stageLoad h r i ∧ stageLoad h r i < h := by
  have h₁ := (div_le_iff₀ hh).mp (Nat.le_ceil ((r:ℝ)*i/h))
  have hx : (0:ℝ) ≤ (r:ℝ)*i/h := by positivity
  have h₂ := Nat.ceil_lt_add_one hx
  have h₂' : (stageSize h r i:ℝ)-1 < (r:ℝ)*i/h := by
    unfold stageSize
    linarith
  have h₂'' := (lt_div_iff₀ hh).mp h₂'
  unfold stageSize at h₂''
  unfold stageLoad stageSize
  constructor <;> nlinarith

lemma stage_step {h : ℝ} {r : ℕ} (hr : 2 ≤ r) (hh : 0 < h ∧ h ≤ 1) (i : ℕ) :
    stageSize h r i+2 ≤ stageSize h r (i+1) := by
  obtain ⟨_,hu⟩ := stage_range r i hh.1
  obtain ⟨hl,_⟩ := stage_range r (i+1) hh.1
  have hrR : (2:ℝ) ≤ r := by exact_mod_cast hr
  by_contra! hn
  have hn' : stageSize h r (i+1) ≤ stageSize h r i+1 := by omega
  have hnR : (stageSize h r (i+1):ℝ) ≤ (stageSize h r i:ℝ)+1 := by exact_mod_cast hn'
  have hm := mul_le_mul_of_nonneg_left hnR hh.1.le
  unfold stageLoad at hu hl
  push_cast at hl
  nlinarith

lemma stage_le {ρ h : ℝ} {r i j L : ℕ} (hh : 0 < h)
    (he : h=(r:ℝ)+1-ρ) (hl : (r:ℝ) ≤ ρ)
    (hw : 1-h < h*(j:ℝ)-(r:ℝ)*i-L) : stageSize h r i ≤ j := by
  apply Nat.ceil_le.mpr
  apply (div_le_iff₀ hh).mpr
  have hm : h ≤ 1 := by rw [he]; linarith
  nlinarith [show (0:ℝ) ≤ L from Nat.cast_nonneg L]

end Caterpillar
