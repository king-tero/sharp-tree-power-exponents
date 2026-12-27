import Shadows.Weights
import Shadows.Tail
import Exteriors.Amplify

noncomputable section
open Finset Module Exteriors
open scoped Classical

namespace Shadows

def Certified (K E : Type) [Field K] [AddCommGroup E] [Module K E] [Fintype E]
    (d u κ : ℕ) : Prop :=
  ∃ w : Submodule K E → ℝ, (∑ U, w U) = 1 ∧
    (∀ H : Submodule K E, u ≤ finrank K E - finrank K H →
      (∑ U with U ≤ H, |w U|) ≤ (1/(Nat.card E:ℝ))^(κ+2)) ∧
    ∀ (D : ℕ) (η : Dual K (Rows K E d D)), η ≠ 0 →
      |∑ U with fibre d D U ≤ LinearMap.ker η, w U| ≤ (1/(Nat.card E:ℝ))^(κ+2)

def normCost (t l : ℕ) : ℕ := l*2^l*2^(t+l)
def rankCost (t l C : ℕ) : ℕ :=
  (t+l+1)*((t+l+1)*C)^(t+l)*normCost t l

lemma cost_ge {t l C : ℕ} (hc : 0 < C) : normCost t l ≤ rankCost t l C := by
  unfold rankCost
  exact Nat.le_mul_of_pos_left _ (by positivity)

private lemma absorb {m κ j q c : ℕ} (hc : c ≤ q) (hq : 1 ≤ q)
    (hj : m*(κ+2)+1 ≤ j) :
    (c:ℝ) / (q:ℝ)^j ≤ (1/((q:ℝ)^m))^(κ+2) := by
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0:ℝ) < q := by linarith
  rw [div_pow,one_pow,← pow_mul,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  calc
    _ ≤ (q:ℝ) * (q:ℝ)^(m*(κ+2)) := by gcongr
    _ = _ := (pow_succ' _ _).symm
    _ ≤ _ := pow_le_pow_right₀ hq1 hj

theorem certify (K E : Type) [Field K] [Fintype K] [AddCommGroup E] [Module K E]
    [Fintype E] [FiniteDimensional K E] {m d u κ t l C : ℕ}
    (hm : finrank K E = m) (hl : 0 < l) (ht : t+l ≤ m)
    (hC : 0 < C) (hq : rankCost t l C ≤ Fintype.card K)
    (hc : ∀ D (ξ : AlternatingMap K (Dual K E) (Fin D → K) (Fin d)),
      MinBudget ξ (t+l) C)
    (hi : m*(κ+2)+1 ≤ u*t)
    (hg : ∀ j : ℕ, l ≤ j →
      (d+3*(t+l)^2+1)*j+(m*(κ+2)+1) ≤ (m-(t+l))*j) :
    Certified K E d u κ := by
  have hcard : (Nat.card E : ℝ) = (Fintype.card K:ℝ)^m := by
    rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K:=K),hm,Nat.cast_pow]
  have htm : t+l ≤ finrank K E := by omega
  have hw : (normCost t l:ℝ) = (l:ℝ)*2^l*2^(t+l) := by simp [normCost]
  have hu : @univ (Submodule K E) (Fintype.ofFinite _) =
      (univ : Finset (Submodule K E)) := by ext; simp
  refine ⟨mass K E t l, ?_,?_,?_⟩
  · simpa only [hu] using mass_sum K E t l hl htm
  · intro H huH
    have hb := mass_inside_abs_le K E t l htm H
    rw [hu] at hb
    refine hb.trans ?_
    rw [← hw,hcard]
    apply absorb ((cost_ge hC).trans hq) Fintype.card_pos
    exact hi.trans (Nat.mul_le_mul_right _ huH)
  · intro D η hη
    obtain ⟨ξ,hx,hηξ⟩ := coordinate_test_of_ne_zero η hη
    simp_rw [hηξ,hcard]
    have hw0 : 0 ≤ (normCost t l : ℝ) := by positivity
    refine (spectral_tail ξ _ hx hC (hc D ξ) hw0 ?_ ?_ hg).trans ?_
    · intro J hj hnot
      rw [mem_Icc] at hnot
      by_cases h : finrank K J < l
      · simpa only [hu,above] using mass_contains_zero_low K E t l htm J (by omega) h
      · simpa only [hu,above] using mass_contains_zero_high K E t l J (by omega)
    · intro J
      rw [hw,← hm]
      simpa only [hu,above] using mass_contains_abs_le K E t l htm J
    · rw [show ((t+l+1:ℕ):ℝ) * (((t+l+1)*C:ℕ):ℝ)^(t+l) * (normCost t l:ℝ) =
          (rankCost t l C:ℝ) by simp [rankCost]]
      exact absorb hq Fintype.card_pos le_rfl

/-- The input from the double count. The constant has no dependence on
the ambient dimension, on the target of the alternating map or on the field. -/
def MinimalCounts : Prop :=
  ∀ d j : ℕ, ∃ C : ℕ, 0 < C ∧
    ∀ (K E A : Type) [Field K] [Fintype K] [AddCommGroup E] [Module K E]
      [FiniteDimensional K E] [AddCommGroup A] [Module K A]
      (ξ : AlternatingMap K (Dual K E) A (Fin d)) (H : Submodule K E),
      Nat.card {J // FirstKill ξ H J ∧ finrank K J = finrank K H + j} ≤
        C * Fintype.card K ^ (d*j+j^2)

lemma uniform_budget (hc : MinimalCounts) (d L : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (K E : Type) [Field K] [Fintype K] [AddCommGroup E]
      [Module K E] [FiniteDimensional K E] (D : ℕ)
      (ξ : AlternatingMap K (Dual K E) (Fin D → K) (Fin d)), MinBudget ξ L C := by
  choose c pos count using hc d
  let C := ∑ j ∈ range (L+1), c j
  have ge (j : ℕ) (hj : j ≤ L) : c j ≤ C :=
    single_le_sum (f:=c) (fun i _ => Nat.zero_le _)
      (mem_range.mpr (Nat.lt_succ_of_le hj))
  refine ⟨C,(pos 0).trans_le (ge 0 (Nat.zero_le _)),?_⟩
  intro K E _ _ _ _ _ D ξ j hj H
  exact (count j K E (Fin D → K) ξ H).trans (Nat.mul_le_mul_right _ (ge j hj))


theorem large_certificates (hc : MinimalCounts) (κ H : ℕ) :
    ∃ u m d Q : ℕ, 0 < u ∧ 0 < m ∧ u*H ≤ m ∧ m+1=2*d ∧
      ∀ (K E : Type) [Field K] [Fintype K] [AddCommGroup E] [Module K E]
        [Fintype E] [FiniteDimensional K E], finrank K E = m →
        Q ≤ Fintype.card K → Certified K E d u κ := by
  let l := 4*(κ+3)
  let t := (2*(H+1)+1)*(κ+3)
  let L := t+l
  let A := L+3*L^2+1
  let u := 2*A+1
  let a := u*(H+1)
  let m := 2*a+1
  let d := a+1
  have hu : 0 < u := by unfold u; positivity
  have hau : u ≤ a := Nat.le_mul_of_pos_right _ (by omega)
  have hpa : 2*A+1 ≤ a := hau
  have hm : 0 < m := by unfold m; positivity
  have h1 : m*(κ+2)+1 ≤ m*(κ+3) := by
    rw [show κ+3 = κ+2+1 by omega,mul_add m (κ+2) 1,mul_one]
    omega
  have hi : m*(κ+2)+1 ≤ u*t := by
    apply h1.trans
    unfold t
    rw [← mul_assoc]
    apply Nat.mul_le_mul_right
    rw [mul_add,mul_one,mul_left_comm]
    unfold m a
    omega
  have ht : t+l ≤ m := by change L ≤ 2*a+1; unfold A at hpa; omega

  have hj (j : ℕ) (hl : l ≤ j) :
      (d+3*L^2+1)*j+(m*(κ+2)+1) ≤ (m-L)*j := by
    have h2 : m ≤ (a-A)*4 := by unfold m;omega
    have h3 : m*(κ+2)+1 ≤ (a-A)*j := by
      refine h1.trans ((Nat.mul_le_mul_right _ h2).trans ?_)
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ hl
    refine (Nat.add_le_add_left h3 _).trans ?_
    rw [← add_mul]
    apply Nat.mul_le_mul_right
    unfold m d A at *
    omega
  obtain ⟨C,hC,hbudget⟩ := uniform_budget hc d L
  refine ⟨u,m,d,rankCost t l C,hu,hm,?_,?_,?_⟩
  · have h : u*H ≤ a := Nat.mul_le_mul_left _ (by omega)
    unfold m
    omega
  · unfold m d
    omega
  · intro K E _ _ _ _ _ _ hr hq
    exact certify K E hr (by unfold l; positivity) ht hC hq (hbudget K E) hi hj

end Shadows
