import Filters.Events
import Filters.Moments

noncomputable section
namespace Filters
open BC Incidence Finset
open scoped Classical

variable {Ω : Type} [Fintype Ω] [Nonempty Ω]

private theorem chance_restrict {I H : Type} [Fintype I] [Fintype H]
    [DecidableEq I] [DecidableEq H] {f : I → H} (hf : Function.Injective f)
    {L : ℕ} (P : (I → Word Ω L) → Prop) :
    chance (fun x : H → Word Ω L => P (fun i => x (f i))) = chance P := by
  convert BC.chance_proj hf P using 2

/-- The chance that some list of at most `r` distinct sampled words violates its cap. -/
theorem unsafe_bound {b v κ r J L N : ℕ} (A : Law Ω b v κ r J)
    (_hb : 0 < b) (hJ : 0 < J) (_hL : 0 < L) (hN : 0 < N) :
    chance (fun x : Trial Ω L N => ¬ Safe A.R b r x) ≤
      (r+1 : ℕ) * (2*(N : ℝ))^r * ((2 : ℝ)^L / 2^(J*L)) := by
  let E : ℝ := (2 : ℝ)^L / 2^(J*L)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  let Bad := fun (h : Fin (r+1)) (x : Trial Ω L N) =>
    ∃ f : Fin h.val → Ind N, Function.Injective f ∧
      ¬wordCap A.R b r (fun i => x (f i)) ≤ (2*prob b^h.val)^L
  have he : chance (fun x : Trial Ω L N => ¬ Safe A.R b r x) ≤
      uniformProb (fun x => ∃ h, Bad h x) := by
    apply uniformProb_mono
    intro x hx
    simp only [Safe, not_forall] at hx
    obtain ⟨h, hh, f, hf, hw⟩ := hx
    exact ⟨⟨h, by omega⟩, f, hf, hw⟩
  have hlocal (h : Fin (r+1)) : uniformProb (Bad h) ≤ (2*(N : ℝ))^r * E := by
    have hf (f : Fin h.val → Ind N) :
        uniformProb (fun x : Trial Ω L N => Function.Injective f ∧
          ¬wordCap A.R b r (fun i => x (f i)) ≤ (2*prob b^h.val)^L) ≤ E := by
      by_cases hi : Function.Injective f
      · have hm := wordCap_bad A (show h.val ≤ r by omega) hJ (L := L)
        have hp := chance_restrict hi
          (fun w : Fin h.val → Word Ω L => ¬wordCap A.R b r w ≤ (2*prob b^h.val)^L)
        simp only [hi, true_and]
        change _ ≤ (2 : ℝ)^L / 2^(J*L)
        convert hp.le.trans hm using 2
        unfold uniformProb chance
        congr
      · simp only [hi, false_and, uniformProb_false]
        exact hE
    have hh := uniformProb_exists_le_const
      (fun (f : Fin h.val → Ind N) (x : Trial Ω L N) => Function.Injective f ∧
        ¬wordCap A.R b r (fun i => x (f i)) ≤ (2*prob b^h.val)^L) E hf
    have hc : (Fintype.card (Fin h.val → Ind N) : ℝ) = (2*(N:ℝ))^h.val := by
      simp [Ind, two_mul]
    have hbase : (1 : ℝ) ≤ 2*(N : ℝ) := by exact_mod_cast (show 1 ≤ 2*N by omega)
    have hpow : (2*(N : ℝ))^h.val ≤ (2*(N : ℝ))^r :=
      pow_le_pow_right₀ hbase (by omega)
    rw [hc] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hpow hE)
  have hu := uniformProb_exists_le_const Bad ((2*(N : ℝ))^r * E) hlocal
  exact he.trans (by simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one, mul_assoc] using hu)

namespace Pattern

/-- An appearance either violates a list bound or yields a clean injective record. -/
theorem appears_bound {b v κ r J L N c k : ℕ} (P : Pattern) (A : Law Ω b v κ r J)
    (hr : P.price ≤ r) (hc : 0 < c) (hN : 0 < N) :
    chance (fun x : Trial Ω L N => P.Appears A.R c k x) ≤
      chance (fun x : Trial Ω L N => ¬ Safe A.R b r x) +
      (2*(N:ℝ))^(c*r+k*P.size) *
        chance (fun w : P.Record c k L Ω => P.Hit A.R b r w) := by
  let Good := fun (f : P.Part c k → Ind N) (x : Trial Ω L N) =>
    Function.Injective f ∧ P.Hit A.R b r (x ∘ f)
  have he : chance (fun x : Trial Ω L N => P.Appears A.R c k x) ≤
      chance (fun x => ¬Safe A.R b r x ∨ ∃ f, Good f x) := by
    apply chance_mono
    intro x hx
    by_cases hs : Safe A.R b r x
    · obtain ⟨f,hf,ho⟩ := hx
      exact Or.inr ⟨f, hf, P.clean_of_safe A.R b hr hs hf, ho⟩
    · exact Or.inl hs
  have hg (f : P.Part c k → Ind N) : uniformProb (Good f) ≤
      chance (fun w : P.Record c k L Ω => P.Hit A.R b r w) := by
    by_cases hf : Function.Injective f
    · have hp := chance_restrict hf (fun w : P.Record c k L Ω => P.Hit A.R b r w)
      simpa only [Good, hf, true_and, Function.comp_def, uniformProb, chance] using hp.le
    · simp only [Good, hf, false_and, uniformProb_false]
      exact chance_nonneg _
  have hu := uniformProb_exists_le_const Good
    (chance (fun w : P.Record c k L Ω => P.Hit A.R b r w)) hg
  have hcard : (Fintype.card (P.Part c k → Ind N) : ℝ) ≤
      (2*(N:ℝ))^(c*r+k*P.size) := by
    have hs : Fintype.card (P.Part c k) ≤ c*r+k*P.size :=
      (P.part_card hc).trans (Nat.add_le_add_right (Nat.mul_le_mul_left c hr) _)
    have hbase : (1:ℝ) ≤ 2*(N:ℝ) := by exact_mod_cast (show 1 ≤ 2*N by omega)
    simpa [Fintype.card_fun, Ind, two_mul] using pow_le_pow_right₀ hbase hs
  have hu' := hu.trans (mul_le_mul_of_nonneg_right hcard (chance_nonneg _))
  exact (he.trans (chance_or _ _)).trans (add_le_add_right hu' _)

end Pattern
end Filters
