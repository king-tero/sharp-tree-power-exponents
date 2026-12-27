import Caterpillar.Base

noncomputable section
namespace Caterpillar.Body
open Finset
open scoped Classical
variable {ρ : ℝ} (B : Caterpillar.Body ρ)

theorem total_payment :
    ((∑ v, B.sc.roots v : ℕ):ℝ) + B.size - B.weight = (B.size:ℝ)*ρ := by
  have e := sum_congr (s₁:=univ) rfl (fun v _ => B.pay v)
  rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, sum_comm] at e
  have hp : (∑ j, ∑ b, if j ≠ B.sc.top ∧ B.sc.parent j = b then B.sc.load j else (0:ℝ)) =
      ∑ j, (B.sc.load j - if j = B.sc.top then B.sc.load B.sc.top else 0) := by
    apply sum_congr rfl
    intro j _
    by_cases h : j = B.sc.top
    · simp [h]
    simp [h]
  rw [hp, sum_sub_distrib] at e
  simp [weight, size] at e ⊢
  linarith

theorem affine : ∃ K : ℕ, 1 - B.weight = (B.size:ℝ)*ρ - K := by
  let : Nonempty B.V := ⟨B.sc.top⟩
  have hp : 1 ≤ B.size := Fintype.card_pos
  refine ⟨(∑ v, B.sc.roots v) + (B.size-1), ?_⟩
  rw [Nat.cast_add, Nat.cast_sub hp, Nat.cast_one, ← B.total_payment]
  ring

end Caterpillar.Body
