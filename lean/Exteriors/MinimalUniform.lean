import Exteriors.MinimalCount

noncomputable section
open Module Finset
open scoped Classical
namespace Exteriors.Minimal

def UniformBound (d j C : ℕ) : Prop :=
  ∀ (K V A : Type) [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup A] [Module K A]
    (ξ : AlternatingMap K V A (Fin d)) (P : Submodule K V),
    Nat.card (Family ξ P j) ≤ C*(Fintype.card K)^(expo d j)

theorem uniform_zero (j : ℕ) : UniformBound 0 j 1 := by
  intro K V A _ _ _ _ _ _ _ ξ P
  have h := family_card_zero P j (ξ := ξ)
  have hq : 1≤(Fintype.card K)^(expo 0 j) :=
    one_le_pow₀ (Nat.one_le_of_lt Fintype.card_pos)
  simpa only [one_mul] using h.trans hq

theorem uniform_one (j : ℕ) : UniformBound 1 j 1 := by
  intro K V A _ _ _ _ _ _ _ ξ P
  have h := family_card_one P j (ξ := ξ)
  have hq : 1≤(Fintype.card K)^(expo 1 j) :=
    one_le_pow₀ (Nat.one_le_of_lt Fintype.card_pos)
  simpa only [one_mul] using h.trans hq

theorem uniform_codim_zero (d : ℕ) : UniformBound d 0 1 := by
  intro K V A _ _ _ _ _ _ _ ξ P
  simpa only [expo,Nat.mul_zero,Nat.choose_zero_succ,Nat.add_zero,pow_zero,one_mul]
    using family_card_codim_zero ξ P

theorem uniform_exists (d j : ℕ) : ∃ C : ℕ, 0<C ∧ UniformBound d j C := by
  classical
  suffices ∀ n d j : ℕ, d+j=n → ∃ C : ℕ, 0<C ∧ UniformBound d j C from
    this (d+j) d j rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro d j hsum
    rcases j with _ | j
    · exact ⟨1,by omega,uniform_codim_zero d⟩
    rcases d with _ | d
    · exact ⟨1,by omega,uniform_zero (j+1)⟩
    rcases d with _ | d
    · exact ⟨1,by omega,uniform_one (j+1)⟩
    have hC1 : ∀ l : Fin (j+1), ∃ C : ℕ, 0<C ∧ UniformBound (d+1) (l.val+1) C := by
      intro l
      exact ih ((d+1)+(l.val+1)) (by have hl := l.isLt; omega) (d+1) (l.val+1) rfl
    have hC2 : ∀ l : Fin (j+1), ∃ C : ℕ, 0<C ∧ UniformBound (d+2) ((j+1)-(l.val+1)) C := by
      intro l
      exact ih ((d+2)+((j+1)-(l.val+1))) (by have hl := l.isLt; omega)
        (d+2) ((j+1)-(l.val+1)) rfl
    choose C1 hpos1 hbound1 using hC1
    choose C2 hpos2 hbound2 using hC2
    let C : ℕ := 1+2*∑ l : Fin (j+1), C1 l*C2 l
    refine ⟨C,by dsimp [C]; omega,?_⟩
    intro K V A _ _ _ _ _ _ _ ξ P
    have h := double_count_bound ξ P (by omega : 0<j+1) C1 C2
      (fun φ l => hbound1 l K V A (ξ.curryLeft φ.val) P)
      (fun l M => hbound2 l K V A ξ M)
    exact h.trans (Nat.mul_le_mul_right _ (by dsimp [C]; omega))

end Exteriors.Minimal
