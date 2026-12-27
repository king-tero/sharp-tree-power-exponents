import Shadows.InterpBounds

/-! Uniformly bounded signed interpolation at the geometric nodes q^(t+k). -/
noncomputable section
namespace Shadows
open Finset Polynomial
open scoped Classical

def weight (q t l k : ℕ) : ℝ :=
  (Lagrange.basis (range l) (fun i : ℕ => (q:ℝ)^(t+i)) k).eval 1

lemma nodes_injective {q : ℕ} (hq : 2≤q) (t : ℕ) :
    Function.Injective (fun i : ℕ => (q:ℝ)^(t+i)) := by
  have hq' : (2:ℝ)≤q := by exact_mod_cast hq
  intro i j hij
  have he := (pow_right_injective₀ (by linarith : (0:ℝ)<q)
    (by linarith : (q:ℝ)≠1)) hij
  omega

lemma weight_bound {q : ℕ} (hq : 2≤q) (t l k : ℕ) :
    |weight q t l k| ≤ (2:ℝ)^l := by
  unfold weight Lagrange.basis
  rw [Polynomial.eval_prod,Finset.abs_prod]
  calc
    _ ≤ ∏ _i ∈ (range l).erase k, (2:ℝ) := by
      apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
      intro i hi
      apply divisor_bound hq
      have hne := (mem_erase.mp hi).1
      omega
    _ = (2:ℝ)^((range l).erase k).card := by rw [prod_const]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by
      simpa only [card_range] using (card_erase_le (s := range l) (a := k)))

lemma weight_sum_abs {q : ℕ} (hq : 2≤q) (t l : ℕ) :
    (∑ k ∈ range l, |weight q t l k|) ≤ (l:ℝ)*(2:ℝ)^l := by
  calc
    _ ≤ ∑ _k ∈ range l, (2:ℝ)^l := sum_le_sum (fun k _ => weight_bound hq t l k)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

lemma weight_sum {q : ℕ} (hq : 2≤q) (t l : ℕ) (hl : 0<l) :
    (∑ k ∈ range l, weight q t l k)=1 := by
  have hb := Lagrange.sum_basis (s := range l)
    (nodes_injective hq t).injOn (nonempty_range_iff.mpr hl.ne')
  have he := congrArg (Polynomial.eval (1:ℝ)) hb
  simpa only [eval_finsetSum,eval_one,weight] using he

lemma weighted_eval {q : ℕ} (hq : 2≤q) (t l : ℕ) (P : Polynomial ℝ)
    (hP : P.degree < (l:WithBot ℕ)) :
    (∑ k ∈ range l, weight q t l k * P.eval ((q:ℝ)^(t+k))) = P.eval 1 := by
  have heq := Lagrange.eq_interpolate (s := range l)
    (nodes_injective hq t).injOn (by simpa only [card_range] using hP)
  have he := congrArg (Polynomial.eval (1:ℝ)) heq
  simpa only [Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C,
    weight,mul_comm] using he.symm

lemma weight_cancel {q : ℕ} (hq : 2≤q) (t l : ℕ) {j : ℕ} (hj : 0<j) (hjl : j<l) :
    (∑ k ∈ range l, weight q t l k *
      (∏ i ∈ range j, ((q:ℝ)^(t+k)-(q:ℝ)^i)))=0 := by
  let P := Lagrange.nodal (range j) (fun i : ℕ => (q:ℝ)^i)
  have hP : P.degree < (l:WithBot ℕ) := by
    simp only [P,Lagrange.degree_nodal,card_range]
    exact_mod_cast hjl
  have he := weighted_eval hq t l P hP
  have hz : P.eval 1=0 := by
    dsimp only [P]
    rw [Lagrange.eval_nodal]
    apply prod_eq_zero (mem_range.mpr hj)
    simp
  simpa only [P,Lagrange.eval_nodal,hz] using he

theorem exists_weights (t l : ℕ) (hl : 0<l) :
    ∃ C : ℕ, 0<C ∧ ∀ q : ℕ, 2≤q → ∃ w : ℕ → ℝ,
      (∀ k ∈ range l, |w k|≤C) ∧ (∑ k ∈ range l,w k)=1 ∧
      ∀ j : ℕ, 0<j → j<l →
        (∑ k ∈ range l,w k*(∏ i ∈ range j,((q:ℝ)^(t+k)-(q:ℝ)^i)))=0 := by
  refine ⟨2^l,by positivity,?_⟩
  intro q hq
  refine ⟨weight q t l,?_,weight_sum hq t l hl,?_⟩
  · intro k _
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using weight_bound hq t l k
  · intro j hj hjl
    exact weight_cancel hq t l hj hjl

end Shadows
