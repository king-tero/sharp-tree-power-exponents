import Filters.Bilinear
import Exteriors.Pair
import Exteriors.Sym
import Shadows.Design
import Shadows.ProjectionColour

noncomputable section
namespace Filters
open Module Exteriors
open scoped Classical
attribute [local instance] Fintype.ofFinite

theorem alphabet_exists {u m d w κ r J : ℕ} (K E : Type)
    [Field K] [Fintype K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] [Fintype E]
    (hw : 0 < w) (hm : 0 < m) (hK : Fintype.card K = 2 ^ w)
    (hE : finrank K E = m) (hd : m + 1 = 2*d)
    (hc : Shadows.Certified K E d u κ) :
    ∃ (Ω : Type) (f : Fintype Ω) (_ : Nonempty Ω),
      Nonempty (@Law Ω f (w*m) (w*u+1) κ r J) := by
  have hd' : 1 ≤ d := by omega
  have hdim : finrank K E + 1 = 2*d := by omega
  obtain ⟨B, hkill, hB⟩ := exteriors_pair (K := K) (E := E) hd' hdim
  obtain ⟨D', C, hsym, hrad, hrank⟩ :=
    exteriors_symmetric B hkill hB (rankNeed (w*m) m r J)
  let X := Rows K E d D'
  let : Finite X := Module.finite_of_finite K
  let : Fintype X := Fintype.ofFinite X
  have hp : Incidence.density E = prob (w*m) := by
    have hcard : (Nat.card E : ℝ) = (2:ℝ)^(w*m) := by
      rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := K), hE, hK]
      simp only [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
    unfold Incidence.density prob
    rw [hcard]
  have hq : (Fintype.card K : ℝ) = (2:ℝ)^w := by
    rw [hK, Nat.cast_pow]
    norm_num
  obtain ⟨weights, hsum, hmass, hcoef⟩ := hc
  have hu : @Finset.univ (Submodule K E) (Fintype.ofFinite _) =
      @Finset.univ (Submodule K E) SetLike.instFintype := by ext; simp
  have hδ : (0:ℝ) ≤ (1/(Nat.card E:ℝ))^(κ+2) := by positivity
  have hlarge : ∀ A : Finset (Incidence.Alphabet K E X),
      prob (w*m)^κ ≤ vol A →
      vol (cone (Incidence.Rel K E X C) A) ≤ (2:ℝ)^(w*u+1) * prob (w*m) := by
    intro A hA
    have hA' : (1/(Nat.card E:ℝ))^κ ≤ Shadows.uniformMeasure A := by
      change Incidence.density E ^ κ ≤ vol A
      rw [hp]
      exact hA
    have h := Shadows.compatible_colour_bound (K := K) (E := E) (X := X)
      C (fibre d D') weights (by simpa only [hu] using hsum) hδ
      (by intro η hη; simpa only [hu] using hcoef D' η hη) hrad u κ
      (by intro H hH; simpa only [hu] using hmass H hH) le_rfl A hA' 
    have hcompat : Shadows.allCompatible C A = cone (Incidence.Rel K E X C) A := by
      ext x
      simp only [Shadows.allCompatible, cone, Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
    rw [hcompat] at h
    have h' : vol (cone (Incidence.Rel K E X C) A) ≤
        2 * (Fintype.card K:ℝ)^u * Incidence.density E := by
      simpa only [Shadows.uniformMeasure, vol, Incidence.density] using h
    calc _ ≤ _ := h'
      _ = _ := by rw [hq, ← pow_mul, hp, pow_succ]; ring
  refine ⟨Incidence.Alphabet K E X, inferInstance, inferInstance, ?_⟩
  apply law_of_rank (Nat.mul_pos hw hm) C hsym hp hlarge
  simpa only [hE] using hrank

end Filters
