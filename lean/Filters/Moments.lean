import Filters.MomentsAverage
import Counterexample.Chance

noncomputable section
namespace Filters
open BC Incidence Finset
open scoped Classical

variable {Ω : Type} [Fintype Ω] [Nonempty Ω]

lemma vol_nonneg (S : Finset Ω) : 0 ≤ vol S := by unfold vol; positivity
lemma vol_le_one (S : Finset Ω) : vol S ≤ 1 := by
  unfold vol
  apply (div_le_one (by exact_mod_cast Fintype.card_pos)).mpr
  exact_mod_cast S.card_le_univ

lemma capped_nonneg (b r : ℕ) (S : Finset Ω) : 0 ≤ capped b r S :=
  (vol_nonneg S).trans (le_max_left _ _)

lemma capped_le_one (b r : ℕ) (S : Finset Ω) : capped b r S ≤ 1 :=
  max_le (vol_le_one S) (pow_le_one₀ (prob_pos b).le (prob_le b))

omit [Nonempty Ω] in
lemma capped_common_eq {b v κ r J h : ℕ} (A : Law Ω b v κ r J) (hh : h ≤ r)
    (w : Fin h → Ω) (hw : vol (common A.R w) = prob b ^ h) :
    capped b r (common A.R w) = prob b ^ h := by
  unfold capped
  rw [hw]
  exact max_eq_left (pow_le_pow_of_le_one (prob_pos b).le (prob_le b) hh)

/-- A single coordinate has a bounded capped common-neighbour moment. -/
theorem common_moment {b v κ r J h : ℕ} (A : Law Ω b v κ r J) (hh : h ≤ r) :
    average (fun w : Fin h → Ω => capped b r (common A.R w) ^ J) ≤
      2 * prob b ^ (h*J) := by
  have hg := average_le_add_prob
    (fun w : Fin h → Ω => capped b r (common A.R w) ^ J)
    (fun w => vol (common A.R w) ≠ prob b ^ h) (prob b ^ (h*J))
    (pow_nonneg (prob_pos b).le _)
    (fun w => pow_le_one₀ (capped_nonneg _ _ _) (capped_le_one _ _ _))
    (by intro w hw; rw [capped_common_eq A hh w (not_ne_iff.mp hw), ← pow_mul])
  have hr : prob b ^ (r*J) ≤ prob b ^ (h*J) :=
    pow_le_pow_of_le_one (prob_pos b).le (prob_le b) (Nat.mul_le_mul_right J hh)
  have ha : uniformProb (fun w : Fin h → Ω => vol (common A.R w) ≠ prob b ^ h) ≤
      prob b ^ (r*J) := A.rare h hh
  linarith

/-- The independent word coordinates multiply the coordinate moment estimate. -/
theorem wordCap_moment {b v κ r J h L : ℕ} (A : Law Ω b v κ r J) (hh : h ≤ r) :
    average (fun w : Fin h → Word Ω L => wordCap A.R b r w ^ J) ≤
      (2 * prob b ^ (h*J)) ^ L := by
  calc
    _ = average (fun w : Fin h → Word Ω L =>
        ∏ i, capped b r (common A.R (fun t => w t i)) ^ J) := by
      congr 1
      funext w
      exact (Finset.prod_pow _ _ _).symm
    _ = ∏ _ : Fin L, average (fun w : Fin h → Ω => capped b r (common A.R w) ^ J) :=
      average_columns (ι := Fin h) (κ := Fin L) (α := Ω)
        (fun (_ : Fin L) (w : Fin h → Ω) => capped b r (common A.R w) ^ J)
    _ ≤ ∏ _ : Fin L, 2 * prob b ^ (h*J) := by
      apply Finset.prod_le_prod₀
      · intro i _
        exact average_nonneg (fun w => pow_nonneg (capped_nonneg _ _ _) _)
      · intro i _
        exact common_moment A hh
    _ = _ := by simp

/-- Markov's inequality for the capped common-neighbour volume of a word list. -/
theorem wordCap_bad {b v κ r J h L : ℕ} (A : Law Ω b v κ r J)
    (hh : h ≤ r) (hJ : 0 < J) :
    chance (fun w : Fin h → Word Ω L => ¬wordCap A.R b r w ≤ (2*prob b^h)^L) ≤
      (2 : ℝ)^L / 2^(J*L) := by
  have ht : 0 < (2 * prob b ^ h) ^ L := pow_pos (mul_pos (by norm_num) (pow_pos (prob_pos b) _)) _
  have hm := uniformProb_gt_le (fun w : Fin h → Word Ω L => wordCap A.R b r w ^ J)
    (((2 * prob b ^ h)^L)^J) (pow_pos ht _) (fun w => pow_nonneg
      (Finset.prod_nonneg (fun i _ => capped_nonneg _ _ _)) _)
  have he : chance (fun w : Fin h → Word Ω L => ¬wordCap A.R b r w ≤ (2*prob b^h)^L) ≤
      uniformProb (fun w : Fin h → Word Ω L => ((2*prob b^h)^L)^J < wordCap A.R b r w ^ J) := by
    apply uniformProb_mono
    intro w hw
    exact pow_lt_pow_left₀ (lt_of_not_ge hw) ht.le hJ.ne'
  refine (he.trans hm).trans ?_
  have hdiv := div_le_div_of_nonneg_right (wordCap_moment A hh (L := L)) (pow_pos ht J).le
  refine hdiv.trans_eq ?_
  have hp : prob b ≠ 0 := (prob_pos b).ne'
  simp only [mul_pow, ← pow_mul]
  have hh' : h * J * L = h * L * J := by ring
  rw [hh']
  rw [mul_div_mul_right _ _ (pow_ne_zero _ hp)]
  congr 2
  exact Nat.mul_comm L J

/-- An independent sample has small support only by falling into one of finitely many small sets. -/
theorem support_small {c : ℕ} (a : ℝ) (ha : 0 ≤ a) :
    chance (fun w : Fin c → Ω => vol (univ.image w) < a) ≤
      (2 : ℝ) ^ Fintype.card Ω * a ^ c := by
  let P := fun (B : Finset Ω) (w : Fin c → Ω) => vol B < a ∧ ∀ i, w i ∈ B
  have hs : chance (fun w : Fin c → Ω => vol (univ.image w) < a) ≤
      chance (fun w : Fin c → Ω => ∃ B, P B w) := by
    apply chance_mono
    intro w hw
    exact ⟨univ.image w, hw, fun i => mem_image.mpr ⟨i, mem_univ _, rfl⟩⟩
  have hP (B : Finset Ω) : chance (P B) ≤ a^c := by
    by_cases hb : vol B < a
    · have hc : chance (P B) ≤ chance (fun w : Fin c → Ω => ∀ i, w i ∈ B) :=
        chance_mono (fun _ hw => hw.2)
      have he : chance (fun w : Fin c → Ω => ∀ i, w i ∈ B) = vol B ^ c := by
        change uniformProb (fun w : Fin c → Ω => ∀ i, w i ∈ B) = vol B ^ c
        rw [uniformProb_pi_mem]
        simp [vol, div_pow]
      rw [he] at hc
      exact hc.trans (pow_le_pow_left₀ (vol_nonneg _) hb.le _)
    · have he : chance (P B) = 0 := by simp [P, hb, chance]
      rw [he]
      exact pow_nonneg ha _
  refine hs.trans ((chance_union P).trans ?_)
  calc
    _ ≤ ∑ _ : Finset Ω, a^c := Finset.sum_le_sum (fun B _ => hP B)
    _ = _ := by simp [Fintype.card_finset]

omit [Nonempty Ω] in
/-- The large-support hypothesis bounds the capped cone volume. -/
theorem capped_cone_large {b v κ r J : ℕ} (A : Law Ω b v κ r J)
    (hr : 0 < r) (B : Finset Ω) (hB : prob b ^ κ ≤ vol B) :
    capped b r (cone A.R B) ≤ (2 : ℝ)^v * prob b := by
  apply max_le (A.large B hB)
  have hp : prob b ^ r ≤ prob b := by
    simpa using pow_le_pow_of_le_one (prob_pos b).le (prob_le b) (show 1 ≤ r by omega)
  exact hp.trans (le_mul_of_one_le_left (prob_pos b).le (one_le_pow₀ (by norm_num)))

/-- The bare-position moment, before independence across word coordinates. -/
theorem cone_moment {b v κ r J c k : ℕ} (A : Law Ω b v κ r J)
    (hr : 0 < r) (hv : 1 ≤ v) (hc : Fintype.card Ω ≤ c)
    (hκ : 0 < κ) (hk : k = κ*c) (hkpos : 0 < k) :
    average (fun w : Fin c → Ω => capped b r (cone A.R (univ.image w)) ^ k) ≤
      ((2 : ℝ)^(v+1) * prob b)^k := by
  have hg := average_le_add_prob
    (fun w : Fin c → Ω => capped b r (cone A.R (univ.image w)) ^ k)
    (fun w => vol (univ.image w) < prob b ^ κ) (((2 : ℝ)^v * prob b)^k)
    (pow_nonneg (mul_nonneg (by positivity) (prob_pos b).le) _)
    (fun w => pow_le_one₀ (capped_nonneg _ _ _) (capped_le_one _ _ _))
    (fun w hw => pow_le_pow_left₀ (capped_nonneg _ _ _)
      (capped_cone_large A hr _ (not_lt.mp hw)) _)
  have hs := support_small (Ω := Ω) (c := c) (prob b^κ) (pow_nonneg (prob_pos b).le _)
  have hc' : (2 : ℝ) ^ Fintype.card Ω ≤ 2^c := pow_le_pow_right₀ (by norm_num) hc
  have hck : c ≤ k := by rw [hk]; exact Nat.le_mul_of_pos_left c hκ
  have hck' : (2 : ℝ)^c ≤ 2^k := pow_le_pow_right₀ (by norm_num) hck
  have hv' : (2 : ℝ) ≤ 2^v := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hv
  have htwo : (2 : ℝ) ≤ 2^k := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ k by omega)
  have hpow : (prob b ^ κ)^c = prob b^k := by rw [← pow_mul, ← hk]
  rw [hpow] at hs
  have hs' : uniformProb (fun w : Fin c → Ω => vol (univ.image w) < prob b^κ) ≤
      (2 : ℝ)^k * prob b^k :=
    hs.trans (mul_le_mul_of_nonneg_right (hc'.trans hck') (pow_nonneg (prob_pos b).le _))
  have haux : (2 : ℝ)^k * prob b^k ≤ ((2 : ℝ)^v * prob b)^k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (prob_pos b).le : (0:ℝ) ≤ 2*prob b)
      (mul_le_mul_of_nonneg_right hv' (prob_pos b).le) _
  have hpos : 0 ≤ ((2 : ℝ)^v * prob b)^k :=
    pow_nonneg (mul_nonneg (by positivity) (prob_pos b).le) _
  calc
    _ ≤ ((2 : ℝ)^v * prob b)^k + (2 : ℝ)^k * prob b^k := hg.trans (add_le_add_right hs' _)
    _ ≤ 2 * ((2 : ℝ)^v * prob b)^k := by linarith
    _ ≤ (2 : ℝ)^k * ((2 : ℝ)^v * prob b)^k := mul_le_mul_of_nonneg_right htwo hpos
    _ = _ := by rw [← mul_pow, pow_succ]; ring

/-- Marked positions pay their root count whenever the acceptance test holds. -/
theorem fee_bound_marked {b r c h k L v : ℕ} (R : Ω → Ω → Prop) (hh : h ≠ 0) :
    average (fun w : Fin (slots c h) → Word Ω L => fee (c:=c) R b r h k w) ≤
      ((2 : ℝ)^(v+1) * prob b ^ h)^(k*L) := by
  have hpoint (w : Fin (slots c h) → Word Ω L) :
      fee (c:=c) R b r h k w ≤ (2 * prob b^h)^(k*L) := by
    unfold fee
    split_ifs with hw
    · have hvc : vertexCap (c:=c) R b r h w = wordCap R b r w := by
        simp [vertexCap, wordCap, allowed, hh]
      rw [hvc]
      have hc := pow_le_pow_left₀
        (Finset.prod_nonneg (fun i _ => capped_nonneg _ _ _)) (hw hh) k
      simpa only [wordCap, ← pow_mul, Nat.mul_comm L k] using hc
    · exact pow_nonneg (mul_nonneg (by norm_num) (pow_nonneg (prob_pos b).le _)) _
  have havg : average (fun w : Fin (slots c h) → Word Ω L => fee (c:=c) R b r h k w) ≤
      (2 * prob b^h)^(k*L) := (average_mono hpoint).trans_eq (average_const _)
  refine havg.trans (pow_le_pow_left₀ (mul_nonneg (by norm_num) (pow_nonneg (prob_pos b).le _)) ?_ _)
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (prob_pos b).le _)
  simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ v+1 by omega)

/-- Bare positions use the cone estimate independently in each word coordinate. -/
theorem fee_bound_bare {b v κ r J c k L : ℕ} (A : Law Ω b v κ r J)
    (hr : 0 < r) (hv : 1 ≤ v) (hc : Fintype.card Ω ≤ c)
    (hκ : 0 < κ) (hk : k = κ*c) (hkpos : 0 < k) :
    average (fun w : Fin (slots c 0) → Word Ω L => fee (c:=c) A.R b r 0 k w) ≤
      ((2 : ℝ)^(v+1) * prob b)^(k*L) := by
  have hf (w : Fin (slots c 0) → Word Ω L) :
      fee (c:=c) A.R b r 0 k w =
      ∏ i, capped b r (cone A.R (univ.image (fun t => w t i)))^k := by
    simp [fee, acceptable, vertexCap, allowed, Finset.prod_pow]
  calc
    _ = average (fun w : Fin c → Word Ω L =>
        ∏ i, capped b r (cone A.R (univ.image (fun t => w t i)))^k) := by
      apply congrArg average
      funext w
      exact hf w
    _ = ∏ _ : Fin L, average (fun w : Fin c → Ω => capped b r (cone A.R (univ.image w))^k) :=
      average_columns (ι := Fin c) (κ := Fin L) (α := Ω)
        (fun (_ : Fin L) (w : Fin c → Ω) => capped b r (cone A.R (univ.image w))^k)
    _ ≤ ∏ _ : Fin L, ((2 : ℝ)^(v+1) * prob b)^k := by
      apply Finset.prod_le_prod₀
      · intro i _
        exact average_nonneg (fun w => pow_nonneg (capped_nonneg _ _ _) _)
      · intro i _
        exact cone_moment A hr hv hc hκ hk hkpos
    _ = _ := by simp only [prod_const, card_univ, Fintype.card_fin, ← pow_mul]

/-- The common fee estimate for both marked and bare positions. -/
theorem fee_bound {b v κ r J c h k L : ℕ} (A : Law Ω b v κ r J)
    (hr : 0 < r) (hv : 1 ≤ v) (hc : Fintype.card Ω ≤ c)
    (hκ : 0 < κ) (hk : k = κ*c) (hkpos : 0 < k) :
    average (fun w : Fin (slots c h) → Word Ω L => fee (c:=c) A.R b r h k w) ≤
      ((2 : ℝ)^(v+1) * prob b ^ charge h)^(k*L) := by
  by_cases hh : h = 0
  · subst h
    simpa [charge] using fee_bound_bare A hr hv hc hκ hk hkpos (L := L)
  · simpa [charge, hh] using fee_bound_marked (c:=c) (k:=k) (L:=L) (v:=v) A.R hh

end Filters
