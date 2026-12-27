import Exteriors.MinimalFinite

noncomputable section
open Module Finset
open scoped Classical
namespace Exteriors.Minimal

variable {K V A : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup A] [Module K A]

def expo (d j : ℕ) : ℕ := (d-1)*j+j.choose 2

private lemma choose_pair (l k : ℕ) :
    (l+k).choose 2 = l.choose 2 + l*k + k.choose 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, Nat.choose_succ_succ, Nat.choose_succ_succ k,
      Nat.choose_one_right, Nat.choose_one_right, ih]
    ring

theorem expo_merge {d j l : ℕ} (hd : 2≤d) (hl : 1≤l) (hlj : l≤j) :
    j+expo (d-1) l+expo d (j-l) ≤ expo d j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hlj
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hd
  simp only [expo, Nat.add_sub_cancel_left, choose_pair]
  have h₁ : 2+d-1 = 1+d := by omega
  have h₂ : 2+d-1-1 = d := by omega
  rw [h₂,h₁]
  have hm := Nat.mul_le_mul_right k hl
  nlinarith

theorem cover_upper [Fintype K] [FiniteDimensional K V] {n j : ℕ}
    (ξ : AlternatingMap K V A (Fin (n+2))) (P : Submodule K V)
    (C1 C2 : Fin j → ℕ)
    (h1 : ∀ (φ : P) (l : Fin j),
      Nat.card (Family (ξ.curryLeft φ.val) P (l.val+1)) ≤
        C1 l*(Fintype.card K)^(expo (n+1) (l.val+1)))
    (h2 : ∀ (l : Fin j) (M : Submodule K V),
      Nat.card (Family ξ M (j-(l.val+1))) ≤
        C2 l*(Fintype.card K)^(expo (n+2) (j-(l.val+1)))) :
    Nat.card (Cover ξ P j) ≤ Nat.card P *
      ∑ l : Fin j, C1 l*C2 l*(Fintype.card K)^
        (expo (n+1) (l.val+1)+expo (n+2) (j-(l.val+1))) := by
  classical
  let : Finite V := Module.finite_of_finite K
  let : Fintype V := Fintype.ofFinite _
  let : Fintype (Submodule K V) := Fintype.ofFinite _
  calc
    Nat.card (Cover ξ P j) = ∑ φ : P, ∑ l : Fin j,
        ∑ M : Family (ξ.curryLeft φ.val) P (l.val+1),
          Nat.card (Family ξ M.val (j-(l.val+1))) := by simp only [Nat.card_sigma]
    _ ≤ ∑ φ : P, ∑ l : Fin j,
        ∑ _ : Family (ξ.curryLeft φ.val) P (l.val+1),
          C2 l*(Fintype.card K)^(expo (n+2) (j-(l.val+1))) := by
      apply Finset.sum_le_sum
      intro φ _
      apply Finset.sum_le_sum
      intro l _
      exact Finset.sum_le_sum (fun M _ => h2 l M.val)
    _ = ∑ φ : P, ∑ l : Fin j,
        Nat.card (Family (ξ.curryLeft φ.val) P (l.val+1))*
          (C2 l*(Fintype.card K)^(expo (n+2) (j-(l.val+1)))) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Nat.cast_id,Nat.card_eq_fintype_card]
    _ ≤ ∑ _ : P, ∑ l : Fin j,
        (C1 l*(Fintype.card K)^(expo (n+1) (l.val+1)))*
          (C2 l*(Fintype.card K)^(expo (n+2) (j-(l.val+1)))) := by
      apply Finset.sum_le_sum
      intro φ _
      exact Finset.sum_le_sum (fun l _ => Nat.mul_le_mul_right _ (h1 φ l))
    _ = Nat.card P * ∑ l : Fin j, C1 l*C2 l*(Fintype.card K)^
        (expo (n+1) (l.val+1)+expo (n+2) (j-(l.val+1))) := by
      have ht (l : Fin j) :
          (C1 l*(Fintype.card K)^(expo (n+1) (l.val+1)))*
            (C2 l*(Fintype.card K)^(expo (n+2) (j-(l.val+1)))) =
          C1 l*C2 l*(Fintype.card K)^
            (expo (n+1) (l.val+1)+expo (n+2) (j-(l.val+1))) := by
        rw [pow_add]
        ring
      simp_rw [ht]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Nat.cast_id,Nat.card_eq_fintype_card]

theorem double_count_bound [Fintype K] [FiniteDimensional K V] {n j : ℕ}
    (ξ : AlternatingMap K V A (Fin (n+2))) (P : Submodule K V) (hj : 0<j)
    (C1 C2 : Fin j → ℕ)
    (h1 : ∀ (φ : P) (l : Fin j),
      Nat.card (Family (ξ.curryLeft φ.val) P (l.val+1)) ≤
        C1 l*(Fintype.card K)^(expo (n+1) (l.val+1)))
    (h2 : ∀ (l : Fin j) (M : Submodule K V),
      Nat.card (Family ξ M (j-(l.val+1))) ≤
        C2 l*(Fintype.card K)^(expo (n+2) (j-(l.val+1)))) :
    Nat.card (Family ξ P j) ≤
      (2*∑ l : Fin j, C1 l*C2 l)*(Fintype.card K)^(expo (n+2) j) := by
  classical
  let : Finite V := Module.finite_of_finite K
  let : Fintype V := Fintype.ofFinite _
  let : Fintype (Submodule K V) := Fintype.ofFinite _
  by_cases hne : Nonempty (Family ξ P j)
  · let U0 : Family ξ P j := Classical.choice hne
    have hcardP : Nat.card P = (Fintype.card K)^j*(Fintype.card K)^(finrank K P-j) := by
      rw [card_codim U0.property.2,card_codim_small U0.property.2]
    have hpos : 0<(Fintype.card K)^(finrank K P-j) := by positivity
    have hlow := pair_lower ξ P hj
    have hu := (pair_le_cover ξ P).trans (cover_upper ξ P C1 C2 h1 h2)
    have hboth := hlow.trans (Nat.mul_le_mul_left 2 hu)
    let S : ℕ := ∑ l : Fin j, C1 l*C2 l*(Fintype.card K)^
      (expo (n+1) (l.val+1)+expo (n+2) (j-(l.val+1)))
    have hc : Nat.card (Family ξ P j) ≤ 2*((Fintype.card K)^j*S) := by
      apply Nat.le_of_mul_le_mul_right ?_ hpos
      calc
        Nat.card (Family ξ P j)*(Fintype.card K)^(finrank K P-j)
            ≤ 2*(Nat.card P*S) := hboth
        _ = (2*((Fintype.card K)^j*S))*(Fintype.card K)^(finrank K P-j) := by
          rw [hcardP]
          ring
    have hq : 1≤Fintype.card K := Nat.one_le_of_lt Fintype.card_pos
    have hs : (Fintype.card K)^j*S ≤
        (∑ l : Fin j, C1 l*C2 l)*(Fintype.card K)^(expo (n+2) j) := by
      dsimp [S]
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro l _
      have he := expo_merge (d := n+2) (j := j) (l := l.val+1)
        (by omega) (by omega) (by have hh := l.isLt; omega)
      change j+expo (n+1) (l.val+1)+expo (n+2) (j-(l.val+1)) ≤ expo (n+2) j at he
      calc
        (Fintype.card K)^j*(C1 l*C2 l*(Fintype.card K)^
            (expo (n+1) (l.val+1)+expo (n+2) (j-(l.val+1)))) =
            C1 l*C2 l*(Fintype.card K)^
              (j+(expo (n+1) (l.val+1)+expo (n+2) (j-(l.val+1)))) := by
          rw [pow_add]
          ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq (by simpa only [Nat.add_assoc] using he))
    exact hc.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 2 hs)
  · have : IsEmpty (Family ξ P j) := not_nonempty_iff.mp hne
    simp

end Exteriors.Minimal
