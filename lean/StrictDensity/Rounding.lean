import StrictDensity.Grid
import Density.RealizeGraft

/-! Rounding an edge share to the interior of the grid, with an error at most one unit. -/
noncomputable section
namespace Density
open Finset
open scoped Classical

theorem round_share {x : ℝ} {b : ℕ} (hb : 2 ≤ b) (hx : 0 ≤ x ∧ x ≤ 1) :
    ∃ y : ℝ, Grid b y ∧ (0 < y ∧ y < 1) ∧ |y-x| ≤ 1/(b:ℝ) := by
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hpos : (0:ℝ) < b := by linarith
  have h : ∃ z : ℤ, 0 < (z:ℝ) ∧ (z:ℝ) < b ∧ |(z:ℝ)-b*x| ≤ 1 := by
    rcases hx.2.eq_or_lt with he|hlt
    · refine ⟨(b:ℤ)-1,?_⟩
      rw [he,abs_le]
      push_cast
      constructor
      · linarith
      · exact ⟨by linarith,by constructor <;> linarith⟩
    · let z := ⌊((b:ℝ)-1)*x⌋
      have hz : (z:ℝ) ≤ ((b:ℝ)-1)*x := Int.floor_le _
      have hl : ((b:ℝ)-1)*x < (z:ℝ)+1 := Int.lt_floor_add_one _
      have hu : z < (b:ℤ)-1 := by
        have h' : (z:ℝ) < (((b:ℤ)-1:ℤ):ℝ) := by
          push_cast
          nlinarith
        exact_mod_cast h'
      have hu' : ((z+1:ℤ):ℝ) < b := by exact_mod_cast (by omega : z+1 < (b:ℤ))
      refine ⟨z+1,?_,hu',?_⟩
      · push_cast
        nlinarith [hx.1]
      · rw [abs_le]
        push_cast
        constructor <;> nlinarith [hx.1]

  obtain ⟨z,hz₀,hz₁,hz⟩ := h
  refine ⟨(z:ℝ)/b,⟨z,mul_div_cancel₀ _ hpos.ne'⟩,
    ⟨div_pos hz₀ hpos,(div_lt_one hpos).mpr hz₁⟩,?_⟩
  rw [div_sub' hpos.ne', abs_div, abs_of_pos hpos]
  exact div_le_div_of_nonneg_right hz hpos.le

namespace Skeleton
variable {ρ σ : ℝ} {I : Type} [Fintype I] [DecidableEq I] (S : Skeleton ρ I)

def charge (x : I → ℝ) (i : I) : ℝ :=
  (S.roots i:ℝ) + (if i=S.top then 0 else 1-x i) +
    ∑ j, if j≠S.top ∧ S.parent j=i then x j else 0

theorem charge_grid {b : ℕ} {x : I → ℝ} (hx : ∀ i, Grid b (x i)) (i : I) :
    Grid b (S.charge x i) := by
  unfold charge
  apply Grid.add
  · apply Grid.add (Grid.nat b _)
    split
    · exact Grid.zero b
    · exact (Grid.one b).sub (hx i)
  · apply Grid.sum
    intro j
    split
    · exact hx j
    · exact Grid.zero b

theorem charge_error {δ : ℝ} (hδ : 0 ≤ δ) {x : I → ℝ}
    (hx : ∀ i, |x i - S.load i| ≤ δ) (i : I) :
    |S.charge x i - ρ| ≤ ((Fintype.card I:ℝ)+1)*δ := by
  let g (y : I → ℝ) := if i = S.top then 0 else 1-y i
  let f (y : I → ℝ) (j : I) := if j≠S.top ∧ S.parent j=i then y j else 0
  have hg : |g x - g S.load| ≤ δ := by
    by_cases h : i = S.top
    · simpa [g,h] using hδ
    · simpa [g,h,abs_sub_comm] using hx i

  have hf (j : I) : |f x j - f S.load j| ≤ δ := by
    unfold f
    split
    · exact hx j
    · simpa using hδ
  have he : S.charge x i - ρ = (g x - g S.load) + ∑ j, (f x j - f S.load j) := by
    rw [Finset.sum_sub_distrib]
    have hm : (S.roots i:ℝ) + g S.load + ∑ j, f S.load j = ρ := S.mass i
    change (S.roots i:ℝ) + g x + (∑ j, f x j) - ρ = _
    linarith only [hm]
  rw [he]
  refine (abs_add_le _ _).trans ?_
  have hu := Finset.sum_le_card_nsmul (univ : Finset I) (fun j => |f x j - f S.load j|)
    δ (fun j _ => hf j)
  rw [Finset.card_univ,nsmul_eq_mul] at hu
  refine (add_le_add hg ((Finset.abs_sum_le_sum_abs _ _).trans hu)).trans ?_
  exact le_of_eq (by ring)


theorem rounded {p b : ℕ} (hσ : (b:ℝ)*σ = p) (hb : 2 ≤ b)
    (hl : ((Fintype.card I:ℝ)+1)*(1/(b:ℝ)) < σ-ρ)
    (hu : σ-ρ + ((Fintype.card I:ℝ)+1)*(1/(b:ℝ)) < 1) :
    ∃ x : I → ℝ, (∀ i, 0 < x i ∧ x i < 1) ∧
      ∀ i, Grid b (σ-S.charge x i) ∧ 0 < σ-S.charge x i ∧ σ-S.charge x i < 1 := by
  choose x hg he hd using fun i => round_share hb (S.range i)
  have ht : Grid b σ := ⟨p,by simpa using hσ⟩
  refine ⟨x,he,fun i => ⟨ht.sub (S.charge_grid hg i),?_⟩⟩
  have h := abs_le.mp (S.charge_error (by positivity) hd i)
  constructor <;> linarith

def scaffold (x : I → ℝ) (hx : ∀ i, 0 < x i ∧ x i < 1) : Scaffold I where
  top := S.top
  parent := S.parent
  height := S.height
  top_height := S.top_height
  step := S.step
  roots := S.roots
  roots_pos := S.roots_pos
  load := x
  range i := ⟨(hx i).1.le,(hx i).2.le⟩

end Skeleton
end Density

