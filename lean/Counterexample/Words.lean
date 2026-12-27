import Counterexample.Chance
import Mathlib.Tactic.FinCases

noncomputable section
open Finset
open scoped Classical

namespace BC

variable {Ω : Type} [Fintype Ω] [Nonempty Ω]
variable {L N t : ℕ}

omit [Fintype Ω] [Nonempty Ω] in
private theorem eqPairs_sum (x y z : Word Ω L) :
    (∑ h, eqPairs (x h) (y h) (z h)) =
      (univ.filter fun h => x h = y h).card +
      (univ.filter fun h => x h = z h).card +
      (univ.filter fun h => y h = z h).card := by
  classical
  simp only [eqPairs, Finset.sum_add_distrib, ← Finset.card_filter]

omit [Nonempty Ω] in
theorem single_word (A : Alphabet Ω) (x : Word Ω L) :
    chance (fun z => links A.R x z) = 1 / (2 : ℝ)^L := by
  classical
  unfold links
  calc
    chance (fun z : Word Ω L => ∀ h, A.R (x h) (z h)) =
        ∏ h : Fin L, chance (fun z => A.R (x h) z) := by
      convert chance_pi (ι := Fin L) (α := Ω) (fun h z => A.R (x h) z) using 2
    _ = _ := by
      simp only [A.single, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        one_div_pow]

private theorem agreement_word (x : Word Ω L) (s : Finset (Fin L)) :
    chance (fun y : Word Ω L => ∀ i ∈ s, x i = y i) =
      1 / (Fintype.card Ω : ℝ)^s.card := by
  classical
  have hh := chance_inj (α := Ω) (ι := ↥s) (J := Fin L)
    (f := fun i => i.val) Subtype.val_injective (fun i z => z = x i.val)
  simp only [chance_eq, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
    one_div_pow] at hh
  convert hh using 2; simp only [Subtype.forall, eq_comm]

private theorem agreement_pair {a b : Fin N} (hab : a ≠ b)
    (s : Finset (Fin L)) :
    chance (fun x : ClassWords Ω L N => ∀ i ∈ s, x a i = x b i) =
      1 / (Fintype.card Ω : ℝ)^s.card := by
  classical
  let f : Fin 2 → Fin N := fun i => if i = 0 then a else b
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f]
  let P : (Fin 2 → Word Ω L) → Prop := fun y => ∀ i ∈ s, y 0 i = y 1 i
  calc
    chance (fun x : ClassWords Ω L N => ∀ i ∈ s, x a i = x b i) = chance P := by
      have hh := chance_proj (α := Word Ω L) hf P
      simp only [P, f, ite_true, Fin.isValue, one_ne_zero, ite_false] at hh
      convert hh using 2
    _ = chance (fun p : Word Ω L × Word Ω L => ∀ i ∈ s, p.1 i = p.2 i) := by
      simpa [P, finTwoArrowEquiv] using
        (chance_equiv (finTwoArrowEquiv (Word Ω L)).symm P).symm
    _ = 1 / (Fintype.card Ω : ℝ)^s.card := by
      have hh := chance_prod (fun a b : Word Ω L => ∀ i ∈ s, a i = b i)
      have he : chance (fun p : Word Ω L × Word Ω L => ∀ i ∈ s, p.1 i = p.2 i) =
          (∑ a : Word Ω L, chance (fun b : Word Ω L => ∀ i ∈ s, a i = b i)) /
            (Fintype.card (Word Ω L) : ℝ) := by
        convert hh using 2
      rw [he]
      simp only [agreement_word, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hc : (Fintype.card (Word Ω L) : ℝ) ≠ 0 := by positivity
      field_simp

omit [Nonempty Ω] in
theorem triple_bound (A : Alphabet Ω) (hL : L = 64*t)
    {x : ClassWords Ω L N} (hx : good t x) {a b d : Fin N}
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    chance (fun z => links A.R (x a) z ∧ links A.R (x b) z ∧
      links A.R (x d) z) ≤ 1 / (2 : ℝ)^(189*t) := by
  classical
  have hs : (∑ h, eqPairs (x a h) (x b h) (x d h)) ≤ 3*t := by
    rw [eqPairs_sum]
    have h1 := hx a b hab
    have h2 := hx a d had
    have h3 := hx b d hbd
    omega
  have heq :
      (fun z => links A.R (x a) z ∧ links A.R (x b) z ∧ links A.R (x d) z) =
      (fun z => ∀ h, A.R (x a h) (z h) ∧ A.R (x b h) (z h) ∧
        A.R (x d h) (z h)) := by
    funext z
    simp only [links, forall_and]
  rw [heq]
  have hpi : chance (fun z : Word Ω L => ∀ h,
      A.R (x a h) (z h) ∧ A.R (x b h) (z h) ∧ A.R (x d h) (z h)) =
      ∏ h : Fin L, chance (fun z =>
        A.R (x a h) z ∧ A.R (x b h) z ∧ A.R (x d h) z) := by
    convert chance_pi (fun h z =>
      A.R (x a h) z ∧ A.R (x b h) z ∧ A.R (x d h) z) using 2
  rw [hpi]
  calc
    (∏ h : Fin L, chance (fun z =>
      A.R (x a h) z ∧ A.R (x b h) z ∧ A.R (x d h) z)) ≤
        ∏ h : Fin L, (2 : ℝ)^eqPairs (x a h) (x b h) (x d h) / 2^3 := by
      exact Finset.prod_le_prod₀ (fun _ _ => chance_nonneg _) (fun h _ => A.triple _ _ _)
    _ = (2 : ℝ)^(∑ h, eqPairs (x a h) (x b h) (x d h)) / (2^3)^L := by
      rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ (2 : ℝ)^(3*t) / (2^3)^L := by
      exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hs) (by positivity)
    _ = 1 / (2 : ℝ)^(189*t) := by
      rw [← pow_mul, hL]
      have he : 3*(64*t) = 3*t+189*t := by omega
      rw [he, pow_add]
      field_simp


theorem bad_bound (A : Alphabet Ω) (hL : L = 64*t) (hN : N = 2^(130*t)) :
    chance (fun x : ClassWords Ω L N => ¬good t x) ≤ 1 / (2 : ℝ)^(188*t) := by
  classical
  let I := (Fin N × Fin N) × Finset (Fin L)
  let P : I → ClassWords Ω L N → Prop := fun p x =>
    p.1.1 ≠ p.1.2 ∧ p.2.card = t ∧ ∀ i ∈ p.2, x p.1.1 i = x p.1.2 i
  have hcover : ∀ x : ClassWords Ω L N, ¬good t x → ∃ p, P p x := by
    intro x hx
    simp only [good, not_forall, not_le] at hx
    obtain ⟨a, b, hab, hcard⟩ := hx
    obtain ⟨s, hsub, hs⟩ := Finset.exists_subset_card_eq (Nat.le_of_lt hcard)
    refine ⟨((a,b),s), hab, hs, ?_⟩
    intro i hi
    exact (Finset.mem_filter.mp (hsub hi)).2
  have hp : ∀ p : I, chance (P p) ≤ 1 / (Fintype.card Ω : ℝ)^t := by
    intro p
    by_cases hab : p.1.1 ≠ p.1.2
    · by_cases hs : p.2.card = t
      · calc
          chance (P p) ≤ chance (fun x : ClassWords Ω L N =>
              ∀ i ∈ p.2, x p.1.1 i = x p.1.2 i) := chance_mono (fun _ h => h.2.2)
          _ = _ := by rw [agreement_pair hab, hs]
      · have he : P p = fun _ => False := by funext x; simp [P, hs]
        rw [he]
        simp only [chance, Finset.filter_false, Finset.card_empty, Nat.cast_zero,
          zero_div]
        positivity
    · have he : P p = fun _ => False := by funext x; simp [P, hab]
      rw [he]
      simp only [chance, Finset.filter_false, Finset.card_empty, Nat.cast_zero,
        zero_div]
      positivity
  calc
    chance (fun x : ClassWords Ω L N => ¬good t x) ≤ chance (fun x => ∃ p, P p x) :=
      chance_mono hcover
    _ ≤ ∑ p : I, chance (P p) := chance_union P
    _ ≤ ∑ _p : I, 1 / (Fintype.card Ω : ℝ)^t := Finset.sum_le_sum (fun p _ => hp p)
    _ = (N : ℝ) * N * 2^L / (Fintype.card Ω : ℝ)^t := by
      simp [I, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
      ring
    _ = 1 / (2 : ℝ)^(188*t) := by
      rw [hL, hN, A.card]
      simp only [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
      have he : 512*t = 130*t+130*t+64*t+188*t := by omega
      rw [he, pow_add, pow_add, pow_add]
      field_simp

end BC
