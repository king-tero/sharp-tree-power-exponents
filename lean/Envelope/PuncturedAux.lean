import Endpoint.Main
import StrictDensity.Perturb

noncomputable section
namespace Envelope
open Density BalancedTreePowers
open scoped Classical

private lemma finite_separation (F : Finset ℝ) (x : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ F, y ≠ x → ε ≤ |y-x| := by
  induction F using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert a F _ ih =>
    obtain ⟨ε,hε,he⟩ := ih
    by_cases ha : a = x
    · refine ⟨ε,hε,?_⟩
      intro y hy hne
      rcases Finset.mem_insert.mp hy with h|h
      · exact (hne (h.trans ha)).elim
      · exact he y h hne
    · refine ⟨min ε |a-x|, lt_min hε (abs_pos.mpr (sub_ne_zero.mpr ha)), ?_⟩
      intro y hy hne
      rcases Finset.mem_insert.mp hy with rfl|h
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (he y h hne)

/-- Bounded positive denominators are uniformly excluded near a puncture. -/
theorem large_denominators (x : ℝ) (d : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ σ : ℝ, σ ≠ x → |σ-x| < ε →
      ∀ p b : ℕ, 0 < b → (b:ℝ)*σ = p → d ≤ b := by
  obtain ⟨P,hP⟩ := exists_nat_gt (((d:ℝ)+1)*(|x|+1))
  let F := ((Finset.range P).product (Finset.range d)).image
    (fun z : ℕ × ℕ => (z.1:ℝ)/z.2)
  obtain ⟨ε,hε,he⟩ := finite_separation F x
  refine ⟨min 1 ε,lt_min zero_lt_one hε,?_⟩
  intro σ hne hσ p b hb hp
  by_contra! hbd
  have hnear := (lt_min_iff.mp hσ).1
  have hσup : σ < |x|+1 := by
    have := (abs_lt.mp hnear).2
    linarith [le_abs_self x]
  have hbR : (0:ℝ) < b := by exact_mod_cast hb
  have hbD : (b:ℝ) ≤ (d:ℝ)+1 := by exact_mod_cast (by omega : b ≤ d+1)
  have hpP : p < P := by
    have hmul := mul_lt_mul_of_pos_left hσup hbR
    have hmul' := mul_le_mul_of_nonneg_right hbD (by positivity : 0 ≤ |x|+1)
    have : (p:ℝ) < P := by linarith only [hmul,hmul',hP,hp]
    exact_mod_cast this
  have heq : (p:ℝ)/b = σ := by rw [← hp]; exact mul_div_cancel_left₀ _ hbR.ne'
  have hmem : σ ∈ F := by
    apply Finset.mem_image.mpr
    exact ⟨(p,b), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hpP,
      Finset.mem_range.mpr hbd⟩, heq⟩
  exact (he σ hmem hne).not_gt ((lt_min_iff.mp hσ).2)

/-- One fixed skeleton embeds into strict leaf-rooted trees at every nearby
rational density other than the puncture. -/
theorem uniform_perturb {ρ x : ℝ} {I : Type} [Fintype I] [DecidableEq I]
    (S : Skeleton ρ I) (hx : 2 < x) (hl : ρ < x) (hu : x-ρ < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ σ : ℝ, RationalDensity σ → σ ≠ x → |σ-x| < ε →
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (T : RootedTree V),
        BC.StrictlyBalanced T ∧ T.density = σ ∧ LeafRooted T ∧
          ∀ k, HasCopy (T.treePowerGraph k) (S.tree.treePowerGraph k) := by
  let e := min ((x-ρ)/3) (min ((1-(x-ρ))/3) (x-2))
  have he : 0 < e := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  obtain ⟨d,hd⟩ := exists_nat_gt (((Fintype.card I:ℝ)+1)/e)
  obtain ⟨ε,hε,hden⟩ := large_denominators x (d+2)
  refine ⟨min ε e,lt_min hε he,?_⟩
  intro σ hq hne hnear
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hnear
  obtain ⟨p,b,hb,hpb,hσ⟩ := Endpoint.reduced hq
  have hbD := hden σ hne h₁ p b hb hσ
  have hb₂ : 2 ≤ b := by omega
  have hsmall : ((Fintype.card I:ℝ)+1)*(1/(b:ℝ)) < e := by
    have hh := hd.trans_le (Nat.cast_le.mpr (by omega : d ≤ b))
    rw [div_lt_iff₀ he] at hh
    rw [← mul_div_assoc,mul_one,div_lt_iff₀ (by positivity : 0 < (b:ℝ))]
    linarith
  have hh := abs_lt.mp h₂
  have he₁ : e ≤ (x-ρ)/3 := min_le_left _ _
  have he₂ : e ≤ (1-(x-ρ))/3 := (min_le_right _ _).trans (min_le_left _ _)
  have he₃ : e ≤ x-2 := (min_le_right _ _).trans (min_le_right _ _)
  exact S.perturb (by linarith) hσ hb₂ hpb (by linarith) (by linarith)

end Envelope
