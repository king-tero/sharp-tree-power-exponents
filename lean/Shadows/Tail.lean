import Shadows.Support

noncomputable section
open Finset Module Exteriors
open scoped Classical
namespace Shadows

variable {K E A : Type} [Field K] [AddCommGroup E] [Module K E] [Fintype E]
  [AddCommGroup A] [Module K A] {d : ℕ}
  (ξ : AlternatingMap K (Dual K E) A (Fin d))
  (w : Submodule K E → ℝ)

def above (J : Submodule K E) := ∑ U with J ≤ U, w U

lemma sum_exchange :
    (∑ U with Kills ξ U, w U) = ∑ J, coeff ξ J * above w J := by
  have hsum (U : Submodule K E) :
      (if Kills ξ U then w U else 0) =
      ∑ J, coeff ξ J * (if J ≤ U then w U else 0) := by
    rw [show (∑ J, coeff ξ J * (if J ≤ U then w U else 0)) =
        (∑ J ∈ upto U, coeff ξ J) * w U from by
          simp only [upto,sum_filter,sum_mul,ite_mul,mul_ite,zero_mul,mul_zero]]
    rw [coeff_sum]
    simp only [indKill,ite_mul,one_mul,zero_mul]
  rw [sum_filter]
  simp_rw [hsum]
  rw [sum_comm]
  simp only [above,sum_filter,mul_sum]


variable [FiniteDimensional K E]

lemma sum_levels {l L : ℕ} (hx : ¬Kills ξ ⊥)
    (hw : ∀ J : Submodule K E, finrank K J ≠ 0 → finrank K J ∉ Icc l L → above w J = 0) :
    (∑ U with Kills ξ U, w U) =
      ∑ j ∈ Icc l L, ∑ J ∈ spans ξ ⊥ j, coeff ξ J * above w J := by
  let rank := fun J : Submodule K E => finrank K J
  let g := fun J => coeff ξ J * above w J
  have h (j : ℕ) : (∑ J ∈ spans ξ ⊥ j, g J) =
      ∑ J with rank J = j, g J := by
    have he : spans ξ ⊥ j = (univ.filter (fun J => rank J = j)).filter (Spanned ξ) := by
      ext J
      simp [spans,rank]
    rw [he]
    apply sum_filter_of_ne
    intro J _ hn
    exact spanned_of_ne ξ _ (left_ne_zero_of_mul hn)
  rw [sum_exchange]
  change (∑ J, g J) = ∑ j ∈ Icc l L, ∑ J ∈ spans ξ ⊥ j, g J
  simp_rw [h]
  rw [sum_fiberwise_eq_sum_filter]
  symm
  apply sum_filter_of_ne
  intro J _ hn
  by_contra hnot
  by_cases hz : finrank K J = 0
  · rw [Submodule.finrank_eq_zero] at hz
    exact (left_ne_zero_of_mul hn) (hz.symm ▸ coeff_bot ξ hx)
  · exact (right_ne_zero_of_mul hn) (hw J hz hnot)


variable [Fintype K]

private lemma factor_bound_tail {q a W : ℝ} {L d j m T : ℕ}
    (hq : 1 ≤ q) (ha : 1 ≤ a) (hw : 0 ≤ W) (hj : j ≤ L)
    (hg : (d+3*L^2+1)*j+T ≤ (m-L)*j) :
    (a^j*q^((d+2*L^2)*j)) * (q^((L^2+1)*j) * (W / q^((m-L)*j))) ≤
      a^L * W / q^T := by
  have hq0 : 0 < q := by linarith
  have ha0 : 0 < a := by linarith
  let e := (d+2*L^2)*j
  let b := (L^2+1)*j
  let h := (m-L)*j
  have h1 : e+b+T ≤ h := by
    dsimp only [e,b,h]
    rw [← add_mul, show d+2*L^2+(L^2+1)=d+3*L^2+1 by omega]
    exact hg
  have hp := pow_le_pow_right₀ hq h1
  change a^j*q^e*(q^b*(W/q^h)) ≤ _
  rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = a^j * W * q^(e+b+T) := by rw [pow_add,pow_add];ring
    _ ≤ _ := by gcongr


lemma level_bound {j L C m T : ℕ} {W : ℝ} (hC : 0 < C) (hc : MinBudget ξ L C)
    (hW : 0 ≤ W) (hj : j ≤ L)
    (hw : ∀ J : Submodule K E, finrank K J = j →
      |above w J| ≤ W / (Fintype.card K : ℝ)^((m-L)*j))
    (hg : (d+3*L^2+1)*j+T ≤ (m-L)*j) :
    |∑ J ∈ spans ξ ⊥ j, coeff ξ J * above w J| ≤
      ((((L+1)*C:ℕ):ℝ)^L * W / (Fintype.card K:ℝ)^T) := by
  let q := (Fintype.card K:ℝ)
  let S := spans ξ ⊥ j
  let a := (((L+1)*C:ℕ):ℝ)
  have hq : 1 ≤ q := by unfold q; exact_mod_cast Fintype.card_pos (α:=K)
  have ha : 1 ≤ a := by unfold a; exact_mod_cast (show 0 < (L+1)*C by positivity)
  have hs : (S.card:ℝ) ≤ a^j*q^((d+2*L^2)*j) := by
    dsimp only [S,a,q]
    exact_mod_cast spans_bound ξ hC hc ⊥ (t:=j) (by simpa using hj)
  let r := q^((L^2+1)*j) * (W/q^((m-L)*j))
  have hr : 0 ≤ r := by unfold r; positivity
  calc
    _ ≤ ∑ J ∈ S, |coeff ξ J * above w J| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ S, r := by
      apply sum_le_sum
      intro J hJ
      have hrank : finrank K J = j := by simpa using (mem_filter.mp hJ).2.2.1
      rw [abs_mul]
      exact mul_le_mul (coeff_bound ξ hj J hrank.le) (hw J hrank) (abs_nonneg _)
        (by positivity)
    _ = S.card*r := by simp
    _ ≤ (a^j*q^((d+2*L^2)*j))*r := mul_le_mul_of_nonneg_right hs hr
    _ ≤ _ := factor_bound_tail hq ha hW hj hg


theorem spectral_tail {l L C m T : ℕ} {W : ℝ} (hx : ¬Kills ξ ⊥)
    (hC : 0 < C) (hc : MinBudget ξ L C) (hW : 0 ≤ W)
    (hw : ∀ J : Submodule K E, finrank K J ≠ 0 → finrank K J ∉ Icc l L → above w J = 0)
    (hb : ∀ J : Submodule K E,
      |above w J| ≤ W / (Fintype.card K : ℝ)^((m-L)*finrank K J))
    (hg : ∀ j : ℕ, l ≤ j → (d+3*L^2+1)*j+T ≤ (m-L)*j) :
    |∑ U with Kills ξ U, w U| ≤
      ((L+1:ℕ):ℝ) * (((L+1)*C:ℕ):ℝ)^L * W / (Fintype.card K:ℝ)^T := by
  let s := Icc l L
  let z := (((L+1)*C:ℕ):ℝ)^L * W / (Fintype.card K:ℝ)^T
  have hz : 0 ≤ z := by unfold z; positivity
  rw [sum_levels ξ w hx hw]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ s, z := by
      apply sum_le_sum
      intro j h
      obtain ⟨hlj,hj⟩ := mem_Icc.mp h
      exact level_bound ξ w hC hc hW hj (fun J he => by simpa [he] using hb J) (hg j hlj)
    _ = (s.card:ℝ) * z := by simp
    _ ≤ ((L+1:ℕ):ℝ)*z := by
      apply mul_le_mul_of_nonneg_right _ hz
      exact_mod_cast (show s.card ≤ L+1 by simp [s])
    _ = _ := by unfold z; ring

end Shadows
