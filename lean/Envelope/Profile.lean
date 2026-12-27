import Envelope.ProfileUpper

noncomputable section
namespace Envelope

abbrev boundedSpectrum (ρ : ℝ) (leaves : Bool) (b : ℕ) : Set ℝ :=
  spectrum ρ leaves b false

abbrev exactSpectrum (ρ : ℝ) (leaves : Bool) (b : ℕ) : Set ℝ :=
  spectrum ρ leaves b true

lemma exactSpectrum_subset (ρ : ℝ) (leaves : Bool) (b : ℕ) :
    exactSpectrum ρ leaves b ⊆ boundedSpectrum ρ leaves b := by
  rintro γ ⟨V,hV,hd,T,hbal,hρ,hleaf,hb,k,hk,hlo⟩
  exact ⟨V,hV,hd,T,hbal,hρ,hleaf,le_of_eq hb,k,hk,hlo⟩


lemma candidates_nonempty {b A : ℕ} (hb : 0 < b) (hA : 0 < A) :
    ((Finset.Icc 1 b).product (Finset.range A)).Nonempty := by
  exact ⟨(1,0), by simp [show 1 ≤ b by omega, hA]⟩

lemma C_eq_sup {ρ : ℝ} {r A B b : ℕ} (hr : 2 ≤ r)
    (hl : (r:ℝ) ≤ ρ) (hu : ρ < (r:ℝ)+1) (hA : 0 < A) (hB : 0 < B)
    (h : (r:ℝ)+1-ρ = (A:ℝ)/B) (hb : 0 < b) :
    C ρ r A B b = ((Finset.Icc 1 b).product (Finset.range A)).sup'
      (candidates_nonempty hb hA) (fun x : ℕ × ℕ => slope r A B x.1 x.2) := by
  apply le_antisymm
  · obtain ⟨i,L,hi,hib,hL,he⟩ := exists_maximizer (rho_lt_C hr hl hu hA hB h hb)
    rw [he]
    have hm : (i,L) ∈ (Finset.Icc 1 b).product (Finset.range A) :=
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hi,hib⟩,Finset.mem_range.mpr hL⟩
    exact Finset.le_sup' (fun x : ℕ × ℕ => slope r A B x.1 x.2) hm
  · apply Finset.sup'_le
    rintro ⟨i,L⟩ hm
    obtain ⟨hi,hL⟩ := Finset.mem_product.mp hm
    obtain ⟨hi,hib⟩ := Finset.mem_Icc.mp hi
    exact slope_le_C ρ r A B b hi hib (Finset.mem_range.mp hL)

lemma C_zero (ρ : ℝ) (r A B : ℕ) : C ρ r A B 0 = ρ := by
  simp [C, indices, score]

lemma C_pos {ρ : ℝ} {r A B b : ℕ} (hr : 2 ≤ r) (hl : (r:ℝ) ≤ ρ) :
    0 < C ρ r A B b := by
  have hrR : (2:ℝ) ≤ r := by exact_mod_cast hr
  exact (show (0:ℝ) < ρ by linarith).trans_le (rho_le_C ρ r A B b)

lemma denom_eq_floor {ρ : ℝ} {r A B i L : ℕ} (hA : 0 < A) (hB : 0 < B)
    (h : (r:ℝ)+1-ρ = (A:ℝ)/B) :
    denom r A B i L = ⌊(((r*i+1+L:ℕ):ℝ)/((r:ℝ)+1-ρ))⌋₊ := by
  have hp : 0 < (r:ℝ)+1-ρ := by rw [h]; positivity
  obtain ⟨hl,hu⟩ := denom_bounds (i:=i) (L:=L) hA hB h
  symm
  apply (Nat.floor_eq_iff (show (0:ℝ) ≤ ((r*i+1+L:ℕ):ℝ)/((r:ℝ)+1-ρ) by positivity)).mpr
  constructor
  · apply (le_div_iff₀ hp).mpr
    simpa only [mul_comm] using hl
  · apply (div_lt_iff₀ hp).mpr
    simpa only [mul_comm] using hu

lemma ceil_ri_le_denom {ρ : ℝ} {r A B i L : ℕ} (hl : (r:ℝ) ≤ ρ)
    (hA : 0 < A) (hB : 0 < B) (h : (r:ℝ)+1-ρ = (A:ℝ)/B) :
    ⌈(r:ℝ)*i/((r:ℝ)+1-ρ)⌉₊ ≤ denom r A B i L := by
  have hp : 0 < (r:ℝ)+1-ρ := by rw [h]; positivity
  obtain ⟨_,hu⟩ := denom_bounds (i:=i) (L:=L) hA hB h
  push_cast at hu
  apply Nat.ceil_le.mpr
  apply (div_le_iff₀ hp).mpr
  have hmass : (r:ℝ)+1-ρ ≤ 1 := by linarith
  nlinarith [show (0:ℝ) ≤ L from Nat.cast_nonneg L]

end Envelope
