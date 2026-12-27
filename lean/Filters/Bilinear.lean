import Filters.Alphabet
import Incidence.Rank

noncomputable section
namespace Filters
open BC Incidence Module
open scoped Classical

def rankNeed (b m r J : ℕ) : ℕ :=
  m * (r + 2) + 2 * b * (r * J + r * r + 2 * r + 1)

private def errorPower (r J : ℕ) : ℕ := r * J + r * r + 2 * r + 1

private theorem ratio_le_prob {q : ℝ} (hq : 2 ≤ q) {a D b t : ℕ}
    (h : a + b * t ≤ D) : q^a / q^D ≤ prob b ^ t := by
  have hq0 : 0 < q := lt_of_lt_of_le (by norm_num) hq
  rw [prob, div_pow, one_pow, ← pow_mul]
  apply (div_le_div_iff₀ (pow_pos hq0 _) (pow_pos (by norm_num : (0 : ℝ) < 2) _)).2
  rw [one_mul]
  calc
    q^a * (2:ℝ)^(b*t) ≤ q^a * q^(b*t) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hq (b*t)) (pow_nonneg hq0.le a)
    _ = q^(a+b*t) := (pow_add _ _ _).symm
    _ ≤ q^D := pow_le_pow_right₀ (by linarith) h

private theorem prob_le_half {b : ℕ} (hb : 0 < b) : prob b ≤ 1/2 := by
  unfold prob
  apply one_div_le_one_div_of_le (by norm_num)
  have hh := pow_le_pow_right₀ (a := (2:ℝ)) (by norm_num) hb
  simpa using hh

private theorem count_error {b r J e n : ℕ} (hb : 0 < b) (he : e ≤ r) (hn : n ≤ r) :
    (e:ℝ) * prob b ^ errorPower r J ≤ prob b ^ e * (prob b ^ r)^n := by
  have hp := (prob_pos b).le
  have hp1 := prob_le b
  have hp2 := prob_le_half hb
  have he2 : (e:ℝ) ≤ (2:ℝ)^r := by
    have hh : r ≤ 2^r := Nat.le_of_lt (Nat.lt_two_pow_self)
    exact_mod_cast he.trans hh
  have hcoef : (e:ℝ) * prob b ^ r ≤ 1 := by
    calc (e:ℝ) * prob b ^ r ≤ (2:ℝ)^r * (1/2:ℝ)^r :=
        mul_le_mul he2 (pow_le_pow_left₀ hp hp2 r) (pow_nonneg hp _) (by positivity)
      _ = 1 := by rw [← mul_pow]; norm_num
  have hexp : e + r*n + r ≤ errorPower r J := by
    unfold errorPower
    nlinarith
  calc (e:ℝ) * prob b ^ errorPower r J ≤ (e:ℝ) * prob b ^ (e + r*n + r) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp hp1 hexp) (Nat.cast_nonneg _)
    _ = prob b ^ (e+r*n) * ((e:ℝ) * prob b ^ r) := by rw [pow_add]; ring
    _ ≤ prob b ^ (e+r*n) := mul_le_of_le_one_right (pow_nonneg hp _) hcoef
    _ = prob b ^ e * (prob b ^ r)^n := by rw [pow_add, pow_mul]

private theorem chance_le_of_uniformProb {α : Type} {I J : Fintype α}
    {P : α → Prop} {a : ℝ} (h : @uniformProb α I P ≤ a) : @BC.chance α J P ≤ a := by
  have hIJ : I = J := Subsingleton.elim _ _
  cases hIJ
  exact h

private theorem vol_common_eq {Ω : Type} [Fintype Ω] {h : ℕ}
    (R : Ω → Ω → Prop) (w : Fin h → Ω) :
    vol (common R w) = uniformProb (fun x => ∀ i, R (w i) x) := by
  unfold vol common uniformProb
  congr 3
  ext x
  simp

variable {K E X : Type} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup X] [Module K X] [Fintype K] [Fintype E] [Fintype X]
    [Fintype (Dual K E)] [FiniteDimensional K E] [FiniteDimensional K X]

theorem law_of_rank {b v κ r J : ℕ} (hb : 0 < b)
    (C : X →ₗ[K] X →ₗ[K] Dual K E)
    (hsym : ∀ x y, C x y = C y x)
    (hp : Incidence.density E = prob b)
    (hlarge : ∀ B : Finset (Incidence.Alphabet K E X), prob b ^ κ ≤ vol B →
      vol (cone (Incidence.Rel K E X C) B) ≤ (2:ℝ)^v * prob b)
    (hD : ∀ e : E, e ≠ 0 → rankNeed b (finrank K E) r J ≤
      finrank K (LinearMap.range (Exteriors.scalarForm C e))) :
    Nonempty (Law (Incidence.Alphabet K E X) b v κ r J) := by
  let R := Incidence.Rel K E X C
  let δ := prob b ^ errorPower r J
  have hδ : 0 ≤ δ := pow_nonneg (prob_pos b).le _
  have hq : (2:ℝ) ≤ Fintype.card K := by
    have hh : 2 ≤ Fintype.card K := Fintype.one_lt_card
    exact_mod_cast hh
  have hcut : ∀ A B : Finset (Incidence.Alphabet K E X),
      |uniformProb (fun z : Incidence.Alphabet K E X × Incidence.Alphabet K E X =>
          z.1 ∈ A ∧ z.2 ∈ B ∧ R z.1 z.2) -
        prob b * ((A.card:ℝ)/Fintype.card (Incidence.Alphabet K E X)) *
          ((B.card:ℝ)/Fintype.card (Incidence.Alphabet K E X))| ≤ δ := by
    intro A B
    have h := Incidence.cut_mixing C hD A B
    rw [hp] at h
    simp only [uniformProb_mem] at h
    have hexp : 2 * finrank K E + b * (errorPower r J * 2) ≤
        rankNeed b (finrank K E) r J := by
      unfold rankNeed errorPower
      nlinarith
    have hr := ratio_le_prob hq hexp
    have hs : (Fintype.card K : ℝ)^(2 * finrank K E) /
        (Fintype.card K : ℝ)^(rankNeed b (finrank K E) r J) ≤ δ^2 := by
      simpa only [δ, pow_mul] using hr
    change |uniformProb _ - _| ≤ δ
    nlinarith [abs_nonneg (uniformProb (fun z : Incidence.Alphabet K E X × Incidence.Alphabet K E X =>
        z.1 ∈ A ∧ z.2 ∈ B ∧ R z.1 z.2) -
        prob b * ((A.card:ℝ)/Fintype.card (Incidence.Alphabet K E X)) *
          ((B.card:ℝ)/Fintype.card (Incidence.Alphabet K E X)))]
  refine ⟨{ R := R, sym := ?_, single := ?_, rare := ?_, large := hlarge, count := ?_ }⟩
  · intro x y
    change x.2 + y.2 = C x.1 y.1 ↔ y.2 + x.2 = C y.1 x.1
    rw [hsym x.1 y.1, add_comm x.2 y.2]
  · intro x
    have h := Incidence.commonDensity_one C (fun _ => x)
    change uniformProb (R x) = prob b
    simpa [Incidence.commonDensity, Fin.forall_fin_one, hp] using h
  · intro h hh
    have hm : finrank K E * h ≤ finrank K E * r := Nat.mul_le_mul_left _ hh
    have hj : r * J ≤ 2 * (r * J + r*r + 2*r + 1) := by omega
    have hj' := Nat.mul_le_mul_left b hj
    have hexp : finrank K E * h + b * (r*J) ≤ rankNeed b (finrank K E) r J := by
      unfold rankNeed
      nlinarith
    have hr := (Incidence.marked_list_regularity (h := h) C hD).trans (ratio_le_prob hq hexp)
    rw [hp] at hr
    have hpred : (fun w : Fin h → Incidence.Alphabet K E X =>
        vol (common R w) ≠ prob b ^ h) =
        (fun w => Incidence.commonDensity K E X C w ≠ prob b ^ h) := by
      funext w
      rw [vol_common_eq]
      rfl
    rw [hpred]
    exact chance_le_of_uniformProb hr
  · intro P hP S
    have he : P.edges.card ≤ r := (Nat.le_add_right _ _).trans hP
    have hn : P.size ≤ r := P.size_le.trans hP
    have h := Incidence.placements_bound_capped R S P.edges P.loopless
      (fun ab hab => P.directed ab hab) (prob b) δ (prob b ^ r)
      (prob_pos b).le (prob_le b) hδ hcut (pow_nonneg (prob_pos b).le _)
      (count_error hb he hn)
    exact chance_le_of_uniformProb h

end Filters
