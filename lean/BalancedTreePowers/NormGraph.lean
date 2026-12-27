import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.NumberTheory.Bertrand
import Mathlib.RingTheory.Norm.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Alon–Rónyai–Szabó Projective Norm Graphs

Self-contained algebraic and extremal graph theory construction for Corollary 3 of
*One root neighbour suffices for powers of balanced trees* (`powers.tex`, integer case
`λ_* = q ≥ 2`, `k > (q - 1)!`):

* **Part 1 (Multidegree regularity & `t!` bound):** Elementary linear-algebraic proof over any
  field `K` that for `t ≥ 1` and `a : Fin t → Fin t → K` injective in each column, the system
  `∏ j, (x j - a i j) = b i` (`i : Fin t`) has at most `t!` solutions in `Fin t → K`.
* **Part 2 (Finite-field norm equations):** Specializing to `K = GaloisField p t` over `ZMod p`
  via `FiniteField.algebraMap_norm_eq_prod_pow` shows that `N(Z + d_i) = c_i` (`1 ≤ i ≤ t`) for
  distinct `d_i` has at most `t!` solutions in `GaloisField p t`.
* **Part 3 (Projective norm graphs `PG(p, q)`):** Simple graph on `GaloisField p (q - 1) × (ZMod p)ˣ`
  with `(X, a) ~ (Y, b) ↔ (X, a) ≠ (Y, b) ∧ N(X + Y) = a * b`, proving every `q` distinct vertices
  share at most `(q - 1)!` common neighbors, hence `PG(p, q)` is `K_{q, (q - 1)! + 1}`-free, and
  deducing via Bertrand's postulate the general-`n` dense `K_{q, (q - 1)! + 1}`-free graph family
  with `Ω_q(n^{2 - 1/q})` edges on `Fin n`.
-/

namespace BalancedTreePowers

open Finset

/-! ### Part 1: Multidegree Subspaces and the `t!` Solution Bound -/

section AlgebraicBound

variable {K : Type*} [Field K]

/-- Polynomials in `MvPolynomial (Fin t) K` of degree at most `e j` in each variable `j`. -/
private def boxSpace {t : ℕ} (e : Fin t → ℕ) : Submodule K (MvPolynomial (Fin t) K) where
  carrier := {P | ∀ m ∈ P.support, ∀ j : Fin t, m j ≤ e j}
  zero_mem' := by simp
  add_mem' := by
    intro P Q hP hQ m hm j
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
    · exact hP m h j
    · exact hQ m h j
  smul_mem' := by
    intro c P hP m hm j
    exact hP m (MvPolynomial.support_smul hm) j

private lemma mem_boxSpace_iff {t : ℕ} {e : Fin t → ℕ} {P : MvPolynomial (Fin t) K} :
    P ∈ boxSpace e ↔ ∀ m ∈ P.support, ∀ j : Fin t, m j ≤ e j := Iff.rfl

private lemma boxSpace_mono {t : ℕ} {e₁ e₂ : Fin t → ℕ} (h : ∀ j, e₁ j ≤ e₂ j) :
    boxSpace (K := K) e₁ ≤ boxSpace (K := K) e₂ :=
  fun _ hP m hm j => le_trans (hP m hm j) (h j)

private lemma mul_mem_boxSpace {t : ℕ} {e₁ e₂ : Fin t → ℕ} {P Q : MvPolynomial (Fin t) K}
    (hP : P ∈ boxSpace e₁) (hQ : Q ∈ boxSpace e₂) :
    P * Q ∈ boxSpace (fun j => e₁ j + e₂ j) := by
  intro m hm j
  rcases Finset.mem_add.mp (MvPolynomial.support_mul P Q hm) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
  exact Nat.add_le_add (hP m₁ hm₁ j) (hQ m₂ hm₂ j)

private lemma C_mem_boxSpace {t : ℕ} (e : Fin t → ℕ) (c : K) :
    MvPolynomial.C c ∈ boxSpace (K := K) e := by
  intro m hm j
  have hm0 : m = 0 := by
    by_contra hne
    have hmem := MvPolynomial.mem_support_iff.mp hm
    simp [MvPolynomial.coeff_C, Ne.symm hne] at hmem
  subst hm0
  simp

private lemma X_mem_boxSpace {t : ℕ} {e : Fin t → ℕ} {j₀ : Fin t} (hj₀ : 1 ≤ e j₀) :
    MvPolynomial.X j₀ ∈ boxSpace (K := K) e := by
  intro m hm j
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hm
  subst hm
  by_cases h : j = j₀
  · subst h; simpa using hj₀
  · simp [Ne.symm h]

private lemma X_sub_C_mem_boxSpace {t : ℕ} {e : Fin t → ℕ} {j₀ : Fin t} (hj₀ : 1 ≤ e j₀) (c : K) :
    MvPolynomial.X j₀ - MvPolynomial.C c ∈ boxSpace (K := K) e :=
  Submodule.sub_mem _ (X_mem_boxSpace hj₀) (C_mem_boxSpace e c)

private lemma finset_prod_mem_boxSpace {t : ℕ} {ι : Type*} (s : Finset ι)
    (e : ι → Fin t → ℕ) (f : ι → MvPolynomial (Fin t) K)
    (hf : ∀ i ∈ s, f i ∈ boxSpace (e i)) :
    ∏ i ∈ s, f i ∈ boxSpace (fun j => ∑ i ∈ s, e i j) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa using C_mem_boxSpace (K := K) (fun _ : Fin t => 0) 1
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    have h1 : f i ∈ boxSpace (e i) := hf i (Finset.mem_insert_self i s)
    have h2 : ∏ k ∈ s, f k ∈ boxSpace (fun j => ∑ k ∈ s, e k j) :=
      ih fun k hk => hf k (Finset.mem_insert_of_mem hk)
    have hmul := mul_mem_boxSpace h1 h2
    refine boxSpace_mono (fun j => ?_) hmul
    rw [Finset.sum_insert hi]

/-- The multilinear product polynomial `∏ j, (X j - C (a j)) - C b`. -/
private noncomputable def prodPoly {t : ℕ} (a : Fin t → K) (b : K) : MvPolynomial (Fin t) K :=
  (∏ j : Fin t, (MvPolynomial.X j - MvPolynomial.C (a j))) - MvPolynomial.C b

private lemma prodPoly_mem_boxSpace {t : ℕ} (a : Fin t → K) (b : K) :
    prodPoly a b ∈ boxSpace (fun _ : Fin t => 1) := by
  have hprod : ∏ j : Fin t, (MvPolynomial.X j - MvPolynomial.C (a j)) ∈
      boxSpace (fun _ : Fin t => 1) := by
    have h := finset_prod_mem_boxSpace (K := K) Finset.univ
      (fun j₀ j => if j = j₀ then 1 else 0)
      (fun j₀ => MvPolynomial.X j₀ - MvPolynomial.C (a j₀))
      (fun j₀ _ => X_sub_C_mem_boxSpace (by simp) (a j₀))
    refine boxSpace_mono (fun j => ?_) h
    simp
  exact Submodule.sub_mem _ hprod (C_mem_boxSpace _ b)

private lemma coeff_prod_linear_top {t : ℕ} (a : Fin t → K) (s : Finset (Fin t)) :
    ((∏ j ∈ s, (MvPolynomial.X j - MvPolynomial.C (a j))).coeff (∑ j ∈ s, Finsupp.single j 1) = 1) ∧
    (∏ j ∈ s, (MvPolynomial.X j - MvPolynomial.C (a j)) ∈
      boxSpace (fun j => if j ∈ s then 1 else 0)) := by
  classical
  induction s using Finset.induction with
  | empty =>
    refine ⟨by simp, ?_⟩
    simpa using C_mem_boxSpace (K := K) (fun _ : Fin t => 0) 1
  | @insert j₀ s hj₀ ih =>
    rcases ih with ⟨hcoeff, hbox⟩
    have hbox' : ∏ j ∈ insert j₀ s, (MvPolynomial.X j - MvPolynomial.C (a j)) ∈
        boxSpace (fun j => if j ∈ insert j₀ s then 1 else 0) := by
      rw [Finset.prod_insert hj₀]
      have h1 : MvPolynomial.X j₀ - MvPolynomial.C (a j₀) ∈
          boxSpace (fun j => if j = j₀ then 1 else 0) :=
        X_sub_C_mem_boxSpace (by simp) (a j₀)
      refine boxSpace_mono (fun j => ?_) (mul_mem_boxSpace h1 hbox)
      by_cases hj : j = j₀
      · subst hj; simp [hj₀]
      · simp [hj]
    refine ⟨?_, hbox'⟩
    rw [Finset.prod_insert hj₀, Finset.sum_insert hj₀, sub_mul, MvPolynomial.coeff_sub]
    set Q := ∏ j ∈ s, (MvPolynomial.X j - MvPolynomial.C (a j))
    set m₀ : Fin t →₀ ℕ := ∑ j ∈ s, Finsupp.single j 1
    have hX : (MvPolynomial.X j₀ * Q).coeff (Finsupp.single j₀ 1 + m₀) = Q.coeff m₀ := by
      rw [MvPolynomial.X, MvPolynomial.coeff_monomial_mul']
      simp
    have hC : (MvPolynomial.C (a j₀) * Q).coeff (Finsupp.single j₀ 1 + m₀) = 0 := by
      rw [MvPolynomial.coeff_C_mul]
      have hnot : Finsupp.single j₀ 1 + m₀ ∉ Q.support := by
        intro hmem
        have hle := hbox (Finsupp.single j₀ 1 + m₀) hmem j₀
        simp [hj₀] at hle
      rw [MvPolynomial.notMem_support_iff.mp hnot, mul_zero]
    rw [hX, hC, sub_zero, hcoeff]

private lemma prodPoly_ne_zero {t : ℕ} (ht : 1 ≤ t) (a : Fin t → K) (b : K) :
    prodPoly a b ≠ 0 := by
  intro hzero
  have h1 := (coeff_prod_linear_top a Finset.univ).1
  set m : Fin t →₀ ℕ := ∑ j : Fin t, Finsupp.single j 1
  have hm_ne : m ≠ 0 := by
    intro hm0
    have hj : m ⟨0, ht⟩ = 0 := by rw [hm0]; rfl
    have hj1 : m ⟨0, ht⟩ = 1 := by
      simp [m, Finsupp.finsetSum_apply, Finsupp.single_apply]
    omega
  have hc : (prodPoly a b).coeff m = 1 := by
    unfold prodPoly
    rw [MvPolynomial.coeff_sub, h1, MvPolynomial.coeff_C]
    simp [Ne.symm hm_ne]
  rw [hzero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
  exact zero_ne_one hc

/-- Dimension of `boxSpace e` is `∏ j, (e j + 1)`. -/
private lemma finrank_boxSpace {t : ℕ} (e : Fin t → ℕ) :
    Module.finrank K (boxSpace (K := K) e) = ∏ j : Fin t, (e j + 1) := by
  classical
  let ι := (j : Fin t) → Fin (e j + 1)
  let toMon : ι → (Fin t →₀ ℕ) := fun d => Finsupp.equivFunOnFinite.symm (fun j => (d j : ℕ))
  have htoMon_apply : ∀ (d : ι) (j : Fin t), toMon d j = (d j : ℕ) := fun _ _ => rfl
  have htoMon_inj : Function.Injective toMon := by
    intro d₁ d₂ h
    funext j
    exact Fin.ext (by simpa [htoMon_apply] using congrFun (congrArg DFunLike.coe h) j)
  let φ : boxSpace (K := K) e ≃ₗ[K] (ι → K) :=
    { toFun := fun P d => P.1.coeff (toMon d)
      map_add' := fun P Q => by ext d; rw [Submodule.coe_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; rfl
      map_smul' := fun c P => by ext d; exact MvPolynomial.coeff_smul _ _ _
      invFun := fun f =>
        ⟨∑ d : ι, MvPolynomial.monomial (toMon d) (f d), by
          refine Submodule.sum_mem _ fun d _ => ?_
          intro m hm j
          have hm_eq : m = toMon d := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
          subst hm_eq
          exact Nat.lt_succ_iff.mp (d j).isLt⟩
      left_inv := fun P => by
        apply Subtype.ext
        ext m
        rw [MvPolynomial.coeff_sum]
        by_cases hm : ∀ j : Fin t, m j ≤ e j
        · let d₀ : ι := fun j => ⟨m j, Nat.lt_succ_of_le (hm j)⟩
          have hd₀ : toMon d₀ = m := by ext j; rfl
          rw [Finset.sum_eq_single d₀]
          · simp [hd₀]
          · intro d _ hne
            have hne' : toMon d ≠ m := fun heq => hne (htoMon_inj (heq.trans hd₀.symm))
            simp [MvPolynomial.coeff_monomial, hne']
          · intro h; exact False.elim (h (Finset.mem_univ _))
        · have hnot : m ∉ P.1.support := fun hmem => hm (P.2 m hmem)
          rw [MvPolynomial.notMem_support_iff.mp hnot]
          refine Finset.sum_eq_zero fun d _ => ?_
          have hne' : toMon d ≠ m := by
            intro heq
            exact hm fun j => by
              have hval := congrFun (congrArg DFunLike.coe heq) j
              have hlt : (d j : ℕ) ≤ e j := Nat.lt_succ_iff.mp (d j).isLt
              simpa [htoMon_apply] using hval ▸ hlt
          simp [MvPolynomial.coeff_monomial, hne']
      right_inv := fun f => by
        ext d
        change (∑ d' : ι, MvPolynomial.monomial (toMon d') (f d')).coeff (toMon d) = f d
        rw [MvPolynomial.coeff_sum, Finset.sum_eq_single d]
        · simp
        · intro d' _ hne
          have hne' : toMon d' ≠ toMon d := fun h => hne (htoMon_inj h)
          simp [MvPolynomial.coeff_monomial, hne']
        · intro h; exact False.elim (h (Finset.mem_univ _)) }
  rw [φ.finrank_eq, Module.finrank_pi, Fintype.card_pi]
  simp [Fintype.card_fin]

private instance instFiniteDimensionalBoxSpace {t : ℕ} (e : Fin t → ℕ) :
    FiniteDimensional K (boxSpace (K := K) e) := by
  have hpos : 0 < Module.finrank K (boxSpace (K := K) e) := by
    rw [finrank_boxSpace]
    exact Finset.prod_pos fun j _ => Nat.succ_pos _
  exact Module.finite_of_finrank_pos hpos

/-- `I_k(e)`: the `K`-subspace of `boxSpace e` spanned by `h * prodPoly (a i) (b i)` with
`h ∈ boxSpace (e - 1)` (or `⊥` when some coordinate of `e` is `0`). -/
private noncomputable def prodIdeal {t k : ℕ} (a : Fin k → Fin t → K) (b : Fin k → K)
    (e : Fin t → ℕ) : Submodule K (MvPolynomial (Fin t) K) :=
  if ∀ j : Fin t, 1 ≤ e j then
    ⨆ i : Fin k, (boxSpace (fun j => e j - 1)).map
      (LinearMap.mulRight K (prodPoly (a i) (b i)))
  else ⊥

private lemma prodIdeal_le_boxSpace {t k : ℕ} (a : Fin k → Fin t → K) (b : Fin k → K)
    (e : Fin t → ℕ) :
    prodIdeal a b e ≤ boxSpace e := by
  unfold prodIdeal
  split_ifs with he
  · refine iSup_le fun i => ?_
    rintro _ ⟨h, hh, rfl⟩
    have hmul := mul_mem_boxSpace hh (prodPoly_mem_boxSpace (a i) (b i))
    exact boxSpace_mono (fun j => by have := he j; omega) hmul
  · exact bot_le

private instance instFiniteDimensionalProdIdeal {t k : ℕ} (a : Fin k → Fin t → K) (b : Fin k → K)
    (e : Fin t → ℕ) :
    FiniteDimensional K (prodIdeal a b e) :=
  Submodule.finiteDimensional_of_le (prodIdeal_le_boxSpace a b e)

private lemma mem_prodIdeal_iff {t k : ℕ} {a : Fin k → Fin t → K} {b : Fin k → K}
    {e : Fin t → ℕ} (he : ∀ j : Fin t, 1 ≤ e j) {P : MvPolynomial (Fin t) K} :
    P ∈ prodIdeal a b e ↔
      ∃ h : Fin k → MvPolynomial (Fin t) K,
        (∀ i, h i ∈ boxSpace (fun j => e j - 1)) ∧
        P = ∑ i : Fin k, h i * prodPoly (a i) (b i) := by
  unfold prodIdeal
  simp only [he, implies_true, ↓reduceIte]
  constructor
  · intro hP
    rw [Submodule.mem_iSup_iff_exists_finsupp] at hP
    rcases hP with ⟨f, hf, hsum⟩
    have hex : ∀ i : Fin k, ∃ g ∈ boxSpace (fun j => e j - 1),
        g * prodPoly (a i) (b i) = f i := fun i => hf i
    choose h hh hmul using hex
    refine ⟨h, hh, ?_⟩
    rw [← hsum, Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact Finset.sum_congr rfl fun i _ => (hmul i).symm
  · rintro ⟨h, hh, rfl⟩
    refine Submodule.sum_mem _ fun i _ => ?_
    exact Submodule.mem_iSup_of_mem i ⟨h i, hh i, rfl⟩

private lemma prodIdeal_eq_bot_of_exists_zero {t k : ℕ} (a : Fin k → Fin t → K) (b : Fin k → K)
    {e : Fin t → ℕ} (h : ∃ j : Fin t, e j = 0) :
    prodIdeal a b e = ⊥ := by
  have hnot : ¬ ∀ j : Fin t, 1 ≤ e j := by
    intro hall
    rcases h with ⟨j, hj⟩
    have := hall j
    omega
  simp [prodIdeal, hnot]

private lemma prodIdeal_mono {t k : ℕ} (a : Fin k → Fin t → K) (b : Fin k → K)
    {e₁ e₂ : Fin t → ℕ} (h : ∀ j, e₁ j ≤ e₂ j) :
    prodIdeal a b e₁ ≤ prodIdeal a b e₂ := by
  by_cases he₁ : ∀ j : Fin t, 1 ≤ e₁ j
  · have he₂ : ∀ j : Fin t, 1 ≤ e₂ j := fun j => le_trans (he₁ j) (h j)
    intro P hP
    rcases (mem_prodIdeal_iff he₁).mp hP with ⟨g, hg, rfl⟩
    exact (mem_prodIdeal_iff he₂).mpr
      ⟨g, fun i => boxSpace_mono (fun j => Nat.sub_le_sub_right (h j) 1) (hg i), rfl⟩
  · simp [prodIdeal, he₁]

private lemma prodIdeal_zero_eq_bot {t : ℕ} (a : Fin 0 → Fin t → K) (b : Fin 0 → K)
    (e : Fin t → ℕ) : prodIdeal a b e = ⊥ := by
  unfold prodIdeal
  split_ifs <;> simp

private lemma prodIdeal_succ {t k : ℕ} (a : Fin (k + 1) → Fin t → K) (b : Fin (k + 1) → K)
    {e : Fin t → ℕ} (he : ∀ j : Fin t, 1 ≤ e j) :
    prodIdeal a b e =
      prodIdeal (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) e ⊔
        (boxSpace (fun j => e j - 1)).map
          (LinearMap.mulRight K (prodPoly (a (Fin.last k)) (b (Fin.last k)))) := by
  simp only [prodIdeal, he, implies_true, ↓reduceIte]
  apply le_antisymm
  · refine iSup_le fun i => ?_
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · exact le_sup_right
    · exact le_trans
        (le_iSup (fun j : Fin k => (boxSpace (fun l => e l - 1)).map
          (LinearMap.mulRight K (prodPoly ((a ∘ Fin.castSucc) j) ((b ∘ Fin.castSucc) j)))) i')
        le_sup_left
  · refine sup_le (iSup_le fun i' => ?_) ?_
    · exact le_iSup (fun i : Fin (k + 1) => (boxSpace (fun l => e l - 1)).map
        (LinearMap.mulRight K (prodPoly (a i) (b i)))) i'.castSucc
    · exact le_iSup (fun i : Fin (k + 1) => (boxSpace (fun l => e l - 1)).map
        (LinearMap.mulRight K (prodPoly (a i) (b i)))) (Fin.last k)

private lemma mul_prodPoly_mem_prodIdeal {t k : ℕ} {a : Fin k → Fin t → K} {b : Fin k → K}
    {e : Fin t → ℕ} (he : ∀ j : Fin t, 1 ≤ e j)
    {g : MvPolynomial (Fin t) K} (hg : g ∈ prodIdeal a b (fun j => e j - 1))
    (a' : Fin t → K) (b' : K) :
    g * prodPoly a' b' ∈ prodIdeal a b e := by
  by_cases he2 : ∀ j : Fin t, 1 ≤ e j - 1
  · rcases (mem_prodIdeal_iff he2).mp hg with ⟨h, hh, rfl⟩
    rw [Finset.sum_mul]
    refine (mem_prodIdeal_iff he).mpr ⟨fun i => h i * prodPoly a' b', fun i => ?_, ?_⟩
    · refine boxSpace_mono (fun j => by have := he2 j; omega)
        (mul_mem_boxSpace (hh i) (prodPoly_mem_boxSpace a' b'))
    · refine Finset.sum_congr rfl fun i _ => ?_
      ring
  · have hbot : prodIdeal a b (fun j => e j - 1) = ⊥ := by simp [prodIdeal, he2]
    rw [hbot, Submodule.mem_bot] at hg
    subst hg
    simp

/-- A multidegree `e : Fin t → ℕ` is near-equal if all coordinates differ by at most `1`. -/
private def NearEqual {t : ℕ} (e : Fin t → ℕ) : Prop :=
  ∀ j₁ j₂ : Fin t, e j₁ ≤ e j₂ + 1

private lemma nearEqual_sub_one {t : ℕ} {e : Fin t → ℕ} (hne : NearEqual e)
    (h1 : ∀ j, 1 ≤ e j) : NearEqual (fun j => e j - 1) := by
  intro j₁ j₂
  dsimp only
  have h := hne j₁ j₂
  have := h1 j₁
  have := h1 j₂
  omega

private lemma nearEqual_succ {t : ℕ} {e : Fin (t + 1) → ℕ} (hne : NearEqual e) :
    NearEqual (e ∘ Fin.succ) :=
  fun j₁ j₂ => hne j₁.succ j₂.succ

/-! #### Connection with `MvPolynomial.finSuccEquiv` and `MvPolynomial.renameEquiv` -/

private lemma mem_boxSpace_finSuccEquiv {t : ℕ} {e : Fin (t + 1) → ℕ}
    {P : MvPolynomial (Fin (t + 1)) K} :
    P ∈ boxSpace e ↔
      (∀ r : ℕ, (MvPolynomial.finSuccEquiv K t P).coeff r ∈ boxSpace (e ∘ Fin.succ)) ∧
      (∀ r : ℕ, e 0 < r → (MvPolynomial.finSuccEquiv K t P).coeff r = 0) := by
  constructor
  · intro hP
    refine ⟨fun r m hm j => ?_, fun r hr => ?_⟩
    · have hcons := MvPolynomial.mem_support_coeff_finSuccEquiv.mp hm
      simpa using hP (m.cons r) hcons j.succ
    · ext m
      rw [MvPolynomial.finSuccEquiv_coeff_coeff, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      by_contra hne
      have hmem : m.cons r ∈ P.support := MvPolynomial.mem_support_iff.mpr hne
      have hle := hP (m.cons r) hmem 0
      simp only [Finsupp.cons_zero] at hle
      omega
  · rintro ⟨hcoeff, hdeg⟩ m hm j
    have hmem : m.tail ∈ ((MvPolynomial.finSuccEquiv K t P).coeff (m 0)).support := by
      rw [MvPolynomial.mem_support_coeff_finSuccEquiv, Finsupp.cons_tail]
      exact hm
    refine Fin.cases ?_ (fun j' => ?_) j
    · by_contra hgt
      push Not at hgt
      rw [hdeg (m 0) hgt, MvPolynomial.support_zero] at hmem
      exact Finset.notMem_empty _ hmem
    · simpa [Finsupp.tail_apply] using hcoeff (m 0) m.tail hmem j'

private lemma eval_finSuccEquiv_C {t : ℕ} (s : Fin t → K) (y : K)
    (P : MvPolynomial (Fin (t + 1)) K) :
    MvPolynomial.eval s (Polynomial.eval (MvPolynomial.C y) (MvPolynomial.finSuccEquiv K t P)) =
      MvPolynomial.eval (Fin.cons y s) P := by
  rw [MvPolynomial.eval_eq_eval_mv_eval', Polynomial.eval_map]
  have h := Polynomial.hom_eval₂ (MvPolynomial.finSuccEquiv K t P)
    (RingHom.id (MvPolynomial (Fin t) K)) (MvPolynomial.eval s) (MvPolynomial.C y)
  rw [RingHom.comp_id, MvPolynomial.eval_C] at h
  exact h

private lemma finSuccEquiv_C {t : ℕ} (c : K) :
    MvPolynomial.finSuccEquiv K t (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
  simp [MvPolynomial.finSuccEquiv_apply]

private lemma finSuccEquiv_prodPoly {t : ℕ} (a : Fin (t + 1) → K) (b : K) :
    MvPolynomial.finSuccEquiv K t (prodPoly a b) =
      Polynomial.C (prodPoly (a ∘ Fin.succ) 0) * (Polynomial.X - Polynomial.C (MvPolynomial.C (a 0))) -
        Polynomial.C (MvPolynomial.C b) := by
  unfold prodPoly
  rw [map_sub, Fin.prod_univ_succ, map_mul, map_sub, MvPolynomial.finSuccEquiv_X_zero,
    finSuccEquiv_C, finSuccEquiv_C, map_prod]
  have hprod :
      ∏ j : Fin t, MvPolynomial.finSuccEquiv K t (MvPolynomial.X j.succ - MvPolynomial.C (a j.succ)) =
        Polynomial.C (∏ j : Fin t, (MvPolynomial.X j - MvPolynomial.C (a j.succ))) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_sub, MvPolynomial.finSuccEquiv_X_succ, finSuccEquiv_C, map_sub]
  rw [hprod, map_zero, sub_zero, mul_comm]
  rfl

private lemma finSuccEquiv_coeff_mul_prodPoly {t : ℕ} {e : Fin (t + 1) → ℕ}
    (he : ∀ j : Fin (t + 1), 1 ≤ e j) {h : MvPolynomial (Fin (t + 1)) K}
    (hh : h ∈ boxSpace (fun j => e j - 1)) (a : Fin (t + 1) → K) (b : K) :
    (MvPolynomial.finSuccEquiv K t (h * prodPoly a b)).coeff (e 0) =
      (MvPolynomial.finSuccEquiv K t h).coeff (e 0 - 1) * prodPoly (a ∘ Fin.succ) 0 := by
  let H := MvPolynomial.finSuccEquiv K t h
  let q := prodPoly (a ∘ Fin.succ) 0
  have hHdeg : ∀ r : ℕ, e 0 - 1 < r → H.coeff r = 0 :=
    (mem_boxSpace_finSuccEquiv.mp hh).2
  have hrew : MvPolynomial.finSuccEquiv K t (h * prodPoly a b) =
      H * Polynomial.C q * Polynomial.X -
        H * Polynomial.C (q * MvPolynomial.C (a 0) + MvPolynomial.C b) := by
    rw [map_mul, finSuccEquiv_prodPoly]
    dsimp only [H, q]
    rw [map_add, map_mul]
    ring
  rw [hrew, Polynomial.coeff_sub, Polynomial.coeff_mul_C,
    hHdeg (e 0) (by have := he 0; omega), zero_mul, sub_zero]
  have hX : (H * Polynomial.C q * Polynomial.X).coeff (e 0) =
      (H * Polynomial.C q).coeff (e 0 - 1) := by
    have he0 : e 0 = (e 0 - 1) + 1 := by have := he 0; omega
    conv_lhs => rw [he0]
    exact Polynomial.coeff_mul_X _ _
  rw [hX, Polynomial.coeff_mul_C]

private lemma boxSpace_renameEquiv {t : ℕ} (σ : Equiv.Perm (Fin t)) (e : Fin t → ℕ)
    {P : MvPolynomial (Fin t) K} :
    MvPolynomial.renameEquiv K σ P ∈ boxSpace (e ∘ σ.symm) ↔ P ∈ boxSpace e := by
  constructor
  · intro hP m hm j
    have hmem : Finsupp.mapDomain σ m ∈ (MvPolynomial.renameEquiv K σ P).support := by
      rw [MvPolynomial.mem_support_iff] at hm ⊢
      have hcoeff : (MvPolynomial.rename σ P).coeff (Finsupp.mapDomain σ m) = P.coeff m :=
        MvPolynomial.coeff_rename_mapDomain σ σ.injective P m
      simpa [MvPolynomial.renameEquiv_apply, hcoeff] using hm
    have hle := hP (Finsupp.mapDomain σ m) hmem (σ j)
    simpa [Finsupp.mapDomain_apply_of_injective σ.injective] using hle
  · intro hP m hm j
    have hcoeff : (MvPolynomial.rename σ P).coeff m ≠ 0 :=
      MvPolynomial.mem_support_iff.mp hm
    have h1 : Finsupp.mapDomain σ (Finsupp.mapDomain σ.symm m) = m := by
      rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]
    have h2 : (MvPolynomial.rename σ P).coeff m = P.coeff (Finsupp.mapDomain σ.symm m) := by
      have := MvPolynomial.coeff_rename_mapDomain σ σ.injective P (Finsupp.mapDomain σ.symm m)
      rwa [h1] at this
    have hmem' : Finsupp.mapDomain σ.symm m ∈ P.support := by
      rw [MvPolynomial.mem_support_iff, ← h2]
      exact hcoeff
    have hle := hP (Finsupp.mapDomain σ.symm m) hmem' (σ.symm j)
    simpa [Finsupp.mapDomain_apply_of_injective σ.symm.injective] using hle

private lemma prodPoly_renameEquiv {t : ℕ} (σ : Equiv.Perm (Fin t)) (a : Fin t → K) (b : K) :
    MvPolynomial.renameEquiv K σ (prodPoly a b) = prodPoly (a ∘ σ.symm) b := by
  unfold prodPoly
  rw [map_sub, map_prod, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C]
  congr 1
  refine Fintype.prod_equiv σ _ _ fun j => ?_
  simp [MvPolynomial.renameEquiv_apply]

private lemma prodIdeal_renameEquiv {t k : ℕ} (σ : Equiv.Perm (Fin t))
    (a : Fin k → Fin t → K) (b : Fin k → K) (e : Fin t → ℕ)
    {P : MvPolynomial (Fin t) K} :
    MvPolynomial.renameEquiv K σ P ∈ prodIdeal (fun i => a i ∘ σ.symm) b (e ∘ σ.symm) ↔
      P ∈ prodIdeal a b e := by
  have he_iff : (∀ j : Fin t, 1 ≤ (e ∘ σ.symm) j) ↔ (∀ j : Fin t, 1 ≤ e j) :=
    ⟨fun h j => by simpa using h (σ j), fun h j => h (σ.symm j)⟩
  by_cases he : ∀ j : Fin t, 1 ≤ e j
  · have he' : ∀ j : Fin t, 1 ≤ (e ∘ σ.symm) j := he_iff.mpr he
    rw [mem_prodIdeal_iff he', mem_prodIdeal_iff he]
    constructor
    · rintro ⟨h, hh, hsum⟩
      refine ⟨fun i => (MvPolynomial.renameEquiv K σ).symm (h i), fun i => ?_, ?_⟩
      · refine (boxSpace_renameEquiv σ (fun j => e j - 1)).mp ?_
        rw [AlgEquiv.apply_symm_apply]
        exact hh i
      · apply (MvPolynomial.renameEquiv K σ).injective
        rw [hsum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, AlgEquiv.apply_symm_apply, prodPoly_renameEquiv]
    · rintro ⟨h, hh, rfl⟩
      refine ⟨fun i => MvPolynomial.renameEquiv K σ (h i), fun i => ?_, ?_⟩
      · exact (boxSpace_renameEquiv σ (fun j => e j - 1)).mpr (hh i)
      · rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, prodPoly_renameEquiv]
  · have he' : ¬ ∀ j : Fin t, 1 ≤ (e ∘ σ.symm) j := fun h => he (he_iff.mp h)
    simp only [prodIdeal, he', he, ↓reduceIte, Submodule.mem_bot]
    exact ⟨fun h => (MvPolynomial.renameEquiv K σ).injective (by simpa using h),
      fun h => by simp [h]⟩

/-! #### Elementary Polynomial Interpolation & Scalar-Monic Division Helpers -/

/-- If `Q : Polynomial (MvPolynomial (Fin t) K)` has degree `≤ d` and its evaluations at `d + 1`
distinct scalars `C (α i)` all lie in a `K`-submodule `W`, then every coefficient of `Q` lies
in `W`. -/
private lemma poly_coeff_mem_submodule_of_eval {t d : ℕ}
    {W : Submodule K (MvPolynomial (Fin t) K)}
    {Q : Polynomial (MvPolynomial (Fin t) K)}
    (hdeg : ∀ r : ℕ, d < r → Q.coeff r = 0)
    {α : Fin (d + 1) → K} (hα : Function.Injective α)
    (heval : ∀ i : Fin (d + 1), Polynomial.eval (MvPolynomial.C (α i)) Q ∈ W) :
    ∀ r : ℕ, Q.coeff r ∈ W := by
  classical
  let L : Fin (d + 1) → Polynomial K := fun i =>
    ∏ j ∈ Finset.univ.erase i,
      Polynomial.C ((α i - α j)⁻¹) * (Polynomial.X - Polynomial.C (α j))
  let R : Polynomial (MvPolynomial (Fin t) K) :=
    ∑ i : Fin (d + 1), Polynomial.map MvPolynomial.C (L i) *
      Polynomial.C (Polynomial.eval (MvPolynomial.C (α i)) Q)
  have hL_deg : ∀ i : Fin (d + 1), (L i).natDegree ≤ d := by
    intro i
    calc (L i).natDegree
        ≤ ∑ j ∈ Finset.univ.erase i,
            (Polynomial.C ((α i - α j)⁻¹) * (Polynomial.X - Polynomial.C (α j))).natDegree :=
          Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _j ∈ Finset.univ.erase i, 1 := by
          refine Finset.sum_le_sum fun j _ => ?_
          calc (Polynomial.C ((α i - α j)⁻¹) * (Polynomial.X - Polynomial.C (α j))).natDegree
              ≤ (Polynomial.C ((α i - α j)⁻¹)).natDegree +
                  (Polynomial.X - Polynomial.C (α j)).natDegree := Polynomial.natDegree_mul_le
            _ ≤ 0 + 1 := by simp
            _ = 1 := zero_add 1
      _ = (Finset.univ.erase i).card := by simp
      _ = d := by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]; omega
  have hL_eval : ∀ i k : Fin (d + 1), Polynomial.eval (α k) (L i) = if k = i then 1 else 0 := by
    intro i k
    simp only [L, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X]
    by_cases hki : k = i
    · subst hki
      simp only [↓reduceIte]
      refine Finset.prod_eq_one fun j hj => ?_
      have hne : α k - α j ≠ 0 := sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hj).1 (hα h).symm
      exact inv_mul_cancel₀ hne
    · simp only [hki, ↓reduceIte]
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩) ?_
      simp
  have hR_eval : ∀ k : Fin (d + 1),
      Polynomial.eval (MvPolynomial.C (α k)) R = Polynomial.eval (MvPolynomial.C (α k)) Q := by
    intro k
    simp only [R, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    have hmap : ∀ i : Fin (d + 1),
        Polynomial.eval (MvPolynomial.C (σ := Fin t) (α k))
          (Polynomial.map (MvPolynomial.C (σ := Fin t)) (L i)) =
          MvPolynomial.C (σ := Fin t) (Polynomial.eval (α k) (L i)) := fun i => by
      rw [Polynomial.eval_map_apply]
    simp only [hmap, hL_eval]
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hne; simp [hne.symm]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hQ_natDeg : Q.natDegree ≤ d :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hdeg
  have hR_natDeg : R.natDegree ≤ d := by
    refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
    refine Finset.sup_le fun i _ => ?_
    calc (Polynomial.map MvPolynomial.C (L i) *
            Polynomial.C (Polynomial.eval (MvPolynomial.C (α i)) Q)).natDegree
        ≤ (Polynomial.map MvPolynomial.C (L i)).natDegree +
            (Polynomial.C (Polynomial.eval (MvPolynomial.C (α i)) Q)).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ (L i).natDegree + 0 := Nat.add_le_add (Polynomial.natDegree_map_le) (by simp)
      _ ≤ d := by simpa using hL_deg i
  have hQR : Q = R := by
    apply sub_eq_zero.mp
    have hsub_deg : (Q - R).natDegree < (Finset.univ.image (fun k : Fin (d + 1) =>
        MvPolynomial.C (σ := Fin t) (α k))).card := by
      have hinj : Function.Injective (fun k : Fin (d + 1) => MvPolynomial.C (σ := Fin t) (α k)) :=
        fun _ _ h => hα (MvPolynomial.C_injective (Fin t) K h)
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
      exact Nat.lt_succ_of_le (le_trans (Polynomial.natDegree_sub_le Q R) (max_le hQ_natDeg hR_natDeg))
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (Q - R)
      (Finset.univ.image (fun k : Fin (d + 1) => MvPolynomial.C (σ := Fin t) (α k))) ?_ hsub_deg
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    rw [Polynomial.eval_sub, hR_eval k, sub_self]
  rw [hQR]
  intro r
  simp only [R, Polynomial.finsetSum_coeff, Polynomial.coeff_mul_C, Polynomial.coeff_map]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [← MvPolynomial.smul_eq_C_mul]
  exact W.smul_mem _ (heval i)

/-- Division with remainder of `Q : Polynomial (MvPolynomial (Fin t) K)` by a scalar monic
polynomial `map C p`, preserving coefficient membership in any `K`-submodule `W`. -/
private lemma divMod_by_scalar_monic {t : ℕ}
    (W : Submodule K (MvPolynomial (Fin t) K))
    {p : Polynomial K} (hp : p.Monic) (hpdeg : 1 ≤ p.natDegree) :
    ∀ (n : ℕ) (Q : Polynomial (MvPolynomial (Fin t) K)),
      (∀ r : ℕ, Q.coeff r ∈ W) →
      (∀ r : ℕ, n < r → Q.coeff r = 0) →
      ∃ S R : Polynomial (MvPolynomial (Fin t) K),
        Q = Polynomial.map MvPolynomial.C p * S + R ∧
        (∀ r : ℕ, S.coeff r ∈ W) ∧
        (∀ r : ℕ, R.coeff r ∈ W) ∧
        (∀ r : ℕ, p.natDegree ≤ r → R.coeff r = 0) ∧
        (∀ r : ℕ, n - p.natDegree < r → S.coeff r = 0) := by
  intro n
  induction n with
  | zero =>
    intro Q hQW hQdeg
    refine ⟨0, Q, by simp, fun _ => by simp, hQW, fun r hr => hQdeg r (by omega),
      fun _ _ => by simp⟩
  | succ n ih =>
    intro Q hQW hQdeg
    by_cases hlt : n + 1 < p.natDegree
    · refine ⟨0, Q, by simp, fun _ => by simp, hQW, fun r hr => hQdeg r (by omega),
        fun _ _ => by simp⟩
    · push Not at hlt
      let k : ℕ := (n + 1) - p.natDegree
      let c : MvPolynomial (Fin t) K := Q.coeff (n + 1)
      let T : Polynomial (MvPolynomial (Fin t) K) :=
        Polynomial.map MvPolynomial.C p * Polynomial.monomial k c
      have hT_coeff_eq : ∀ r : ℕ, T.coeff r =
          if k ≤ r then MvPolynomial.C (p.coeff (r - k)) * c else 0 := by
        intro r
        dsimp only [T]
        rw [← Polynomial.C_mul_X_pow_eq_monomial, ← mul_assoc,
          mul_comm (Polynomial.map MvPolynomial.C p),
          mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow']
        split_ifs
        · rw [Polynomial.coeff_map, mul_comm]
        · rw [mul_zero]
      have hT_coeff : ∀ r : ℕ, T.coeff r ∈ W := by
        intro r
        rw [hT_coeff_eq r]
        split_ifs
        · rw [← MvPolynomial.smul_eq_C_mul]
          exact W.smul_mem _ (hQW (n + 1))
        · exact W.zero_mem
      let Q' : Polynomial (MvPolynomial (Fin t) K) := Q - T
      have hQ'W : ∀ r : ℕ, Q'.coeff r ∈ W := fun r => by
        rw [Polynomial.coeff_sub]
        exact W.sub_mem (hQW r) (hT_coeff r)
      have hQ'deg : ∀ r : ℕ, n < r → Q'.coeff r = 0 := by
        intro r hr
        rw [Polynomial.coeff_sub, hT_coeff_eq r]
        by_cases hr_eq : r = n + 1
        · subst hr_eq
          have hk : k ≤ n + 1 := Nat.sub_le _ _
          simp only [hk, ↓reduceIte, show n + 1 - k = p.natDegree by omega,
            hp.coeff_natDegree, map_one, one_mul, c, sub_self]
        · have hgt : n + 1 < r := by omega
          rw [hQdeg r hgt, zero_sub, neg_eq_zero]
          split_ifs with hkr
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero, zero_mul]
          · rfl
      obtain ⟨S', R, hdiv, hSW, hRW, hRdeg, hSdeg⟩ := ih Q' hQ'W hQ'deg
      refine ⟨S' + Polynomial.monomial k c, R, ?_, fun r => ?_, hRW, hRdeg, fun r hr => ?_⟩
      · have : Q = Q' + T := (sub_add_cancel Q T).symm
        rw [this, hdiv]
        dsimp only [T]
        ring
      · rw [Polynomial.coeff_add, Polynomial.coeff_monomial]
        split_ifs
        · exact W.add_mem (hSW r) (hQW (n + 1))
        · exact W.add_mem (hSW r) W.zero_mem
      · rw [Polynomial.coeff_add, Polynomial.coeff_monomial]
        have hne : k ≠ r := by omega
        simp only [hne, ↓reduceIte, add_zero]
        exact hSdeg r (by omega)

/-! #### Part 1A: Zero-Ideal Characterization `Z(t)` for `b = 0` -/

/-- Multilinear vanishing helper (`∃ j, e j = 0` with `NearEqual e`): any polynomial of degree
`≤ 1` in at most `t - 1` variables vanishing on all permutation points `x_σ` is zero. -/
private lemma multilinear_zero_of_eval_perm {t : ℕ}
    (a : Fin t → Fin t → K) (ha : ∀ j, Function.Injective (fun i => a i j)) :
    ∀ (m : ℕ) (J : Finset (Fin t)), J.card ≤ m → J.card < t →
      ∀ (P : MvPolynomial (Fin t) K),
        P ∈ boxSpace (fun j => if j ∈ J then 1 else 0) →
        (∀ τ : J ↪ Fin t, MvPolynomial.eval (fun j => if h : j ∈ J then a (τ ⟨j, h⟩) j else 0) P = 0) →
        P = 0 := by
  classical
  intro m
  induction m with
  | zero =>
    intro J hJ0 hJt P hP heval
    have hJempty : J = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hJ0)
    subst hJempty
    have hconst : P = MvPolynomial.C (P.coeff 0) := by
      ext u
      by_cases hu : u = 0
      · subst hu; simp
      · simp only [MvPolynomial.coeff_C, Ne.symm hu, ↓reduceIte]
        by_contra hne
        have hmem : u ∈ P.support := MvPolynomial.mem_support_iff.mpr hne
        have hu0 : u = 0 := by
          ext j
          have := hP u hmem j
          simp at this
          exact this
        exact hu hu0
    have h0 := heval ⟨fun x => False.elim (Finset.notMem_empty _ x.2),
      fun x => False.elim (Finset.notMem_empty _ x.2)⟩
    rw [hconst, MvPolynomial.eval_C] at h0
    rw [hconst, h0, map_zero]
  | succ m ih =>
    intro J hJm hJt P hP heval
    by_cases hJne : J.Nonempty
    · obtain ⟨j₀, hj₀⟩ := hJne
      let J' := J.erase j₀
      have hJ'card : J'.card ≤ m := by
        rw [Finset.card_erase_of_mem hj₀]; omega
      have hJ'lt : J'.card < t := by
        rw [Finset.card_erase_of_mem hj₀]; omega
      let Q : MvPolynomial (Fin t) K :=
        ∑ u ∈ P.support.filter (fun u => u j₀ = 1),
          MvPolynomial.monomial (u - Finsupp.single j₀ 1) (P.coeff u)
      let R : MvPolynomial (Fin t) K :=
        ∑ u ∈ P.support.filter (fun u => u j₀ = 0),
          MvPolynomial.monomial u (P.coeff u)
      have hQ_box : Q ∈ boxSpace (fun j => if j ∈ J' then 1 else 0) := by
        refine Submodule.sum_mem _ fun u hu => ?_
        rcases Finset.mem_filter.mp hu with ⟨huP, huj₀⟩
        intro v hv j
        have hv_eq : v = u - Finsupp.single j₀ 1 :=
          Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hv)
        subst hv_eq
        by_cases hj : j = j₀
        · subst hj; simp [J', huj₀]
        · have := hP u huP j
          simp [J', hj] at this ⊢
          exact this
      have hR_box : R ∈ boxSpace (fun j => if j ∈ J' then 1 else 0) := by
        refine Submodule.sum_mem _ fun u hu => ?_
        rcases Finset.mem_filter.mp hu with ⟨huP, huj₀⟩
        intro v hv j
        have hv_eq : v = u := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hv)
        rw [hv_eq]
        by_cases hj : j = j₀
        · subst hj; simp [J', huj₀]
        · have := hP u huP j
          simp [J', hj] at this ⊢
          exact this
      have hP_eq : P = Q * MvPolynomial.X j₀ + R := by
        ext u
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
        have hQ_coeff : (Q * MvPolynomial.X j₀).coeff u =
            if u j₀ = 1 then P.coeff u else 0 := by
          dsimp only [Q]
          rw [Finset.sum_mul, MvPolynomial.coeff_sum]
          by_cases hu1 : u j₀ = 1
          · simp only [hu1, ↓reduceIte]
            by_cases huP : u ∈ P.support
            · rw [Finset.sum_eq_single u]
              · rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
                  MvPolynomial.coeff_monomial]
                have heq : u - Finsupp.single j₀ 1 + Finsupp.single j₀ 1 = u := by
                  ext j
                  by_cases hj : j = j₀
                  · subst hj; simp [hu1]
                  · simp [hj]
                simp [heq]
              · intro v hv hvu
                rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
                  MvPolynomial.coeff_monomial]
                have hne : v - Finsupp.single j₀ 1 + Finsupp.single j₀ 1 ≠ u := by
                  intro heq
                  apply hvu
                  ext j
                  have h := congrFun (congrArg DFunLike.coe heq) j
                  by_cases hj : j = j₀
                  · subst hj
                    have hv1 := (Finset.mem_filter.mp hv).2
                    simp [hv1] at h
                    omega
                  · simpa [hj] using h
                simp [hne]
              · intro hnot
                exact False.elim (hnot (Finset.mem_filter.mpr ⟨huP, hu1⟩))
            · rw [MvPolynomial.notMem_support_iff.mp huP]
              refine Finset.sum_eq_zero fun v hv => ?_
              rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
                MvPolynomial.coeff_monomial]
              have hne : v - Finsupp.single j₀ 1 + Finsupp.single j₀ 1 ≠ u := by
                intro heq
                have hvP := (Finset.mem_filter.mp hv).1
                have hv1 := (Finset.mem_filter.mp hv).2
                have hvu : v = u := by
                  ext j
                  have h := congrFun (congrArg DFunLike.coe heq) j
                  by_cases hj : j = j₀
                  · subst hj; simp [hv1] at h; omega
                  · simpa [hj] using h
                subst hvu
                exact huP hvP
              simp [hne]
          · simp only [hu1, ↓reduceIte]
            refine Finset.sum_eq_zero fun v hv => ?_
            rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
              MvPolynomial.coeff_monomial]
            have hne : v - Finsupp.single j₀ 1 + Finsupp.single j₀ 1 ≠ u := by
              intro heq
              have h := congrFun (congrArg DFunLike.coe heq) j₀
              have hv1 := (Finset.mem_filter.mp hv).2
              simp [hv1] at h
              exact hu1 h.symm
            simp [hne]
        have hR_coeff : R.coeff u = if u j₀ = 0 then P.coeff u else 0 := by
          dsimp only [R]
          rw [MvPolynomial.coeff_sum]
          by_cases hu0 : u j₀ = 0
          · simp only [hu0, ↓reduceIte]
            by_cases huP : u ∈ P.support
            · rw [Finset.sum_eq_single u]
              · simp
              · intro v _ hvu; simp [MvPolynomial.coeff_monomial, hvu]
              · intro hnot; exact False.elim (hnot (Finset.mem_filter.mpr ⟨huP, hu0⟩))
            · rw [MvPolynomial.notMem_support_iff.mp huP]
              refine Finset.sum_eq_zero fun v hv => ?_
              have hvP := (Finset.mem_filter.mp hv).1
              have hne : v ≠ u := fun h => huP (h ▸ hvP)
              simp [MvPolynomial.coeff_monomial, hne]
          · simp only [hu0, ↓reduceIte]
            refine Finset.sum_eq_zero fun v hv => ?_
            have hv0 := (Finset.mem_filter.mp hv).2
            have hne : v ≠ u := fun h => hu0 (h ▸ hv0)
            simp [MvPolynomial.coeff_monomial, hne]
        rw [hQ_coeff, hR_coeff]
        by_cases huP : u ∈ P.support
        · have hle : u j₀ ≤ 1 := by simpa [hj₀] using hP u huP j₀
          have : u j₀ = 0 ∨ u j₀ = 1 := by omega
          rcases this with h0 | h1
          · simp [h0]
          · simp [h1]
        · rw [MvPolynomial.notMem_support_iff.mp huP]
          split_ifs <;> simp
      have hQR_eval : ∀ τ : J' ↪ Fin t,
          MvPolynomial.eval (fun j => if h : j ∈ J' then a (τ ⟨j, h⟩) j else 0) Q = 0 ∧
          MvPolynomial.eval (fun j => if h : j ∈ J' then a (τ ⟨j, h⟩) j else 0) R = 0 := by
        intro τ
        let img : Finset (Fin t) := Finset.univ.image (fun x : J' => τ x)
        have himg_card : img.card = J'.card := by
          rw [Finset.card_image_of_injective _ τ.injective, Finset.card_univ, Fintype.card_coe]
        let avail : Finset (Fin t) := Finset.univ \ img
        have havail_card : 2 ≤ avail.card := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, himg_card,
            Finset.card_erase_of_mem hj₀]
          have : 1 ≤ J.card := Finset.card_pos.mpr ⟨j₀, hj₀⟩
          omega
        obtain ⟨i₁, hi₁, i₂, hi₂, hi_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < avail.card)
        have hstep : ∀ i ∈ avail,
            MvPolynomial.eval (fun j => if h : j ∈ J' then a (τ ⟨j, h⟩) j else 0) Q * a i j₀ +
            MvPolynomial.eval (fun j => if h : j ∈ J' then a (τ ⟨j, h⟩) j else 0) R = 0 := by
          intro i hi
          have hi_not : i ∉ img := (Finset.mem_sdiff.mp hi).2
          let τ' : J ↪ Fin t :=
            { toFun := fun x =>
                if h : x.1 = j₀ then i
                else τ ⟨x.1, Finset.mem_erase.mpr ⟨h, x.2⟩⟩
              inj' := by
                intro x y hxy
                dsimp only at hxy
                split_ifs at hxy with hx hy hy
                · exact Subtype.ext (hx.trans hy.symm)
                · exfalso
                  exact hi_not (Finset.mem_image.mpr
                    ⟨⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩, Finset.mem_univ _, hxy.symm⟩)
                · exfalso
                  exact hi_not (Finset.mem_image.mpr
                    ⟨⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩, Finset.mem_univ _, hxy⟩)
                · exact Subtype.ext (congrArg (Subtype.val : ↥J' → Fin t) (τ.injective hxy)) }
          have hP0 := heval τ'
          rw [hP_eq, map_add, map_mul, MvPolynomial.eval_X] at hP0
          have hXval : (if h : j₀ ∈ J then a (τ' ⟨j₀, h⟩) j₀ else 0) = a i j₀ := by
            simp only [hj₀, ↓reduceDIte]
            change a (if h : j₀ = j₀ then i else _) j₀ = a i j₀
            simp
          have hagree : ∀ F : MvPolynomial (Fin t) K,
              F ∈ boxSpace (fun j => if j ∈ J' then 1 else 0) →
              MvPolynomial.eval (fun j => if h : j ∈ J then a (τ' ⟨j, h⟩) j else 0) F =
                MvPolynomial.eval (fun j => if h : j ∈ J' then a (τ ⟨j, h⟩) j else 0) F := by
            intro F hF
            rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq']
            refine Finset.sum_congr rfl fun u hu => ?_
            congr 1
            refine Finset.prod_congr rfl fun j _ => ?_
            by_cases huj : u j = 0
            · simp [huj]
            · have hjJ' : j ∈ J' := by
                by_contra hnot
                have hle := hF u hu j
                simp [hnot] at hle
                omega
              have hj_ne : j ≠ j₀ := (Finset.mem_erase.mp hjJ').1
              have hjJ : j ∈ J := (Finset.mem_erase.mp hjJ').2
              simp only [hjJ, hjJ', ↓reduceDIte]
              change (a (if h : j = j₀ then i else τ ⟨j, _⟩) j) ^ u j = _
              simp [hj_ne]
          rw [hXval, hagree Q hQ_box, hagree R hR_box] at hP0
          exact hP0
        have heq1 := hstep i₁ hi₁
        have heq2 := hstep i₂ hi₂
        have hdiff : MvPolynomial.eval (fun j => if h : j ∈ J' then a (τ ⟨j, h⟩) j else 0) Q *
            (a i₁ j₀ - a i₂ j₀) = 0 := by linear_combination heq1 - heq2
        have ha_ne : a i₁ j₀ - a i₂ j₀ ≠ 0 := sub_ne_zero.mpr (fun h => hi_ne (ha j₀ h))
        have hQ0 : MvPolynomial.eval (fun j => if h : j ∈ J' then a (τ ⟨j, h⟩) j else 0) Q = 0 :=
          (mul_eq_zero.mp hdiff).resolve_right ha_ne
        refine ⟨hQ0, ?_⟩
        rw [hQ0, zero_mul, zero_add] at heq1
        exact heq1
      have hQ0 : Q = 0 := ih J' hJ'card hJ'lt Q hQ_box (fun τ => (hQR_eval τ).1)
      have hR0 : R = 0 := ih J' hJ'card hJ'lt R hR_box (fun τ => (hQR_eval τ).2)
      rw [hP_eq, hQ0, hR0]
      simp
    · have hJ0 : J.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hJne)
      exact ih J (by omega) hJt P hP heval

/-- Extending an injective map `τ : J ↪ Fin t` to a permutation of `Fin t`. -/
private lemma exists_perm_extending_emb {t : ℕ} (J : Finset (Fin t)) (τ : J ↪ Fin t) :
    ∃ σ : Equiv.Perm (Fin t), ∀ (j : Fin t) (hj : j ∈ J), σ j = τ ⟨j, hj⟩ := by
  classical
  let s : Finset (Fin t) := Finset.univ \ J
  let r : Finset (Fin t) := Finset.univ \ Finset.univ.image (fun x : J => τ x)
  have hcard : s.card = r.card := by
    simp only [s, r, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_image_of_injective _ τ.injective, Finset.card_univ, Fintype.card_coe]
  let e : ↥s ≃ ↥r := Fintype.equivOfCardEq (by simpa [Fintype.card_coe] using hcard)
  let f : Fin t → Fin t := fun j =>
    if h : j ∈ J then τ ⟨j, h⟩
    else (e ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, h⟩⟩).1
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ h
    dsimp only [f] at h
    split_ifs at h with h₁ h₂ h₂
    · exact congrArg Subtype.val (τ.injective h)
    · exfalso
      have hmem := (e ⟨j₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j₂, h₂⟩⟩).2
      rw [← h] at hmem
      exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_image.mpr ⟨⟨j₁, h₁⟩, Finset.mem_univ _, rfl⟩)
    · exfalso
      have hmem := (e ⟨j₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j₁, h₁⟩⟩).2
      rw [h] at hmem
      exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_image.mpr ⟨⟨j₂, h₂⟩, Finset.mem_univ _, rfl⟩)
    · have := e.injective (Subtype.ext h)
      exact congrArg Subtype.val this
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), fun j hj => ?_⟩
  simp [f, hj]

/-- Extending `i : Fin (t + 1)` and `τ : Equiv.Perm (Fin t)` to `σ : Equiv.Perm (Fin (t + 1))`
with `σ 0 = i` and `σ j.succ = i.succAbove (τ j)`. -/
private noncomputable def extendPerm {t : ℕ} (i : Fin (t + 1)) (τ : Equiv.Perm (Fin t)) :
    Equiv.Perm (Fin (t + 1)) :=
  let f : Fin (t + 1) → Fin (t + 1) := Fin.cons i (fun j => i.succAbove (τ j))
  have hf : Function.Injective f := by
    intro x y h
    cases x using Fin.cases with
    | zero =>
      cases y using Fin.cases with
      | zero => rfl
      | succ y' =>
        simp only [f, Fin.cons_zero, Fin.cons_succ] at h
        exact False.elim (Fin.succAbove_ne i (τ y') h.symm)
    | succ x' =>
      cases y using Fin.cases with
      | zero =>
        simp only [f, Fin.cons_zero, Fin.cons_succ] at h
        exact False.elim (Fin.succAbove_ne i (τ x') h)
      | succ y' =>
        simp only [f, Fin.cons_succ] at h
        exact congrArg Fin.succ (τ.injective (Fin.succAbove_right_injective h))
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)

private lemma extendPerm_zero {t : ℕ} (i : Fin (t + 1)) (τ : Equiv.Perm (Fin t)) :
    extendPerm i τ 0 = i := rfl

private lemma extendPerm_succ {t : ℕ} (i : Fin (t + 1)) (τ : Equiv.Perm (Fin t)) (j : Fin t) :
    extendPerm i τ j.succ = i.succAbove (τ j) := rfl

/-- Helper for the inductive step of `Z(m + 1)` when `deg_{X 0}(P') ≤ m` and `∀ j, 1 ≤ e j`. -/
private lemma zero_ideal_step_deg_le {m : ℕ} (hm1 : 1 ≤ m)
    (ih_m : ∀ (a : Fin m → Fin m → K), (∀ j, Function.Injective (fun i => a i j)) →
      ∀ (e : Fin m → ℕ), NearEqual e →
      ∀ (P : MvPolynomial (Fin m) K), P ∈ boxSpace e →
        (P ∈ prodIdeal a 0 e ↔
          ∀ σ : Equiv.Perm (Fin m), MvPolynomial.eval (fun j => a (σ j) j) P = 0))
    (a : Fin (m + 1) → Fin (m + 1) → K) (ha : ∀ j, Function.Injective (fun i => a i j))
    (e : Fin (m + 1) → ℕ) (hne : NearEqual e) (he : ∀ j, 1 ≤ e j)
    (P' : MvPolynomial (Fin (m + 1)) K) (hP' : P' ∈ boxSpace e)
    (hP'deg : ∀ r : ℕ, m < r → (MvPolynomial.finSuccEquiv K m P').coeff r = 0)
    (hP'van : ∀ σ : Equiv.Perm (Fin (m + 1)), MvPolynomial.eval (fun j => a (σ j) j) P' = 0) :
    P' ∈ prodIdeal a 0 e := by
  classical
  let q : Fin (m + 1) → MvPolynomial (Fin m) K := fun i => prodPoly (a i ∘ Fin.succ) 0
  let Q := MvPolynomial.finSuccEquiv K m P'
  have he_s : ∀ j : Fin m, 1 ≤ (e ∘ Fin.succ) j := fun j => he j.succ
  have hQ_eval : ∀ i : Fin (m + 1),
      Polynomial.eval (MvPolynomial.C (a i 0)) Q ∈
        prodIdeal (fun k : Fin m => a (i.succAbove k) ∘ Fin.succ) 0 (e ∘ Fin.succ) := by
    intro i
    have ha_sub : ∀ j : Fin m,
        Function.Injective (fun k : Fin m => (a (i.succAbove k) ∘ Fin.succ) j) :=
      fun j k₁ k₂ h => Fin.succAbove_right_injective (ha j.succ h)
    have hbox_ev : Polynomial.eval (MvPolynomial.C (a i 0)) Q ∈ boxSpace (e ∘ Fin.succ) := by
      rw [Polynomial.eval_eq_sum_range]
      refine Submodule.sum_mem _ fun r _ => ?_
      have hc := (mem_boxSpace_finSuccEquiv.mp hP').1 r
      rw [mul_comm, ← map_pow, ← MvPolynomial.smul_eq_C_mul]
      exact Submodule.smul_mem _ _ hc
    refine (ih_m (fun k => a (i.succAbove k) ∘ Fin.succ) ha_sub (e ∘ Fin.succ)
      (nearEqual_succ hne) _ hbox_ev).mpr fun τ => ?_
    rw [eval_finSuccEquiv_C]
    have hcons_eq :
        Fin.cons (a i 0) (fun j : Fin m => a (i.succAbove (τ j)) j.succ) =
          fun j : Fin (m + 1) => a (extendPerm i τ j) j := by
      funext j
      refine Fin.cases ?_ (fun j' => ?_) j
      · simp [extendPerm_zero]
      · simp [extendPerm_succ]
    change MvPolynomial.eval (Fin.cons (a i 0) (fun j : Fin m => a (i.succAbove (τ j)) j.succ)) P' = 0
    rw [hcons_eq]
    exact hP'van (extendPerm i τ)
  let W : Submodule K (MvPolynomial (Fin m) K) :=
    prodIdeal (fun k : Fin (m + 1) => a k ∘ Fin.succ) 0 (e ∘ Fin.succ)
  have hsubW : ∀ i : Fin (m + 1),
      prodIdeal (fun k : Fin m => a (i.succAbove k) ∘ Fin.succ) 0 (e ∘ Fin.succ) ≤ W := by
    intro i F hF
    rcases (mem_prodIdeal_iff he_s).mp hF with ⟨g, hg, rfl⟩
    refine (mem_prodIdeal_iff he_s).mpr
      ⟨fun k => if hk : k = i then 0 else g (Classical.choose (Fin.exists_succAbove_eq hk)),
        fun k => by dsimp only; split_ifs; exact Submodule.zero_mem _; exact hg _, ?_⟩
    symm
    rw [Fin.sum_univ_succAbove _ i]
    have hi0 : (if hk : i = i then (0 : MvPolynomial (Fin m) K)
        else g (Classical.choose (Fin.exists_succAbove_eq hk))) *
          prodPoly (a i ∘ Fin.succ) ((0 : Fin (m + 1) → K) i) = 0 := by
      simp
    rw [hi0, zero_add]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hne_i : i.succAbove r ≠ i := Fin.succAbove_ne i r
    have hch : Classical.choose (Fin.exists_succAbove_eq hne_i) = r :=
      Fin.succAbove_right_injective (Classical.choose_spec (Fin.exists_succAbove_eq hne_i))
    simp only [hne_i, ↓reduceDIte]
    rw [hch]
    rfl
  let d : ℕ := min (e 0) m
  have hd_e0 : d ≤ e 0 := min_le_left _ _
  have hd_m : d ≤ m := min_le_right _ _
  have hd_pos : 1 ≤ d := le_min (he 0) hm1
  have hQdeg_d : ∀ r : ℕ, d < r → Q.coeff r = 0 := by
    intro r hr
    rcases le_total (e 0) m with h | h
    · have hlt : e 0 < r := by dsimp only [d] at hr; rw [min_eq_left h] at hr; exact hr
      exact (mem_boxSpace_finSuccEquiv.mp hP').2 r hlt
    · have hlt : m < r := by dsimp only [d] at hr; rw [min_eq_right h] at hr; exact hr
      exact hP'deg r hlt
  let α : Fin (d + 1) → K := fun k => a ⟨k.1, by omega⟩ 0
  have hα_inj : Function.Injective α := fun k₁ k₂ h =>
    Fin.ext (congrArg (Fin.val : Fin (m + 1) → ℕ) (ha 0 h))
  have hQ_coeff_W : ∀ r : ℕ, Q.coeff r ∈ W :=
    poly_coeff_mem_submodule_of_eval hQdeg_d hα_inj
      (fun k => hsubW ⟨k.1, by omega⟩ (hQ_eval ⟨k.1, by omega⟩))
  have hu_ex : ∀ r : ℕ, ∃ u : Fin (m + 1) → MvPolynomial (Fin m) K,
      (∀ k, u k ∈ boxSpace (fun j => e j.succ - 1)) ∧
      Q.coeff r = ∑ k : Fin (m + 1), u k * q k := fun r => by
    rcases (mem_prodIdeal_iff he_s).mp (hQ_coeff_W r) with ⟨u, hu, heq⟩
    exact ⟨u, hu, by simpa [q] using heq⟩
  choose u hu_box hu_eq using hu_ex
  let U : Fin (m + 1) → Polynomial (MvPolynomial (Fin m) K) := fun k =>
    ∑ r ∈ Finset.range (d + 1), Polynomial.monomial r (u r k)
  have hU_box : ∀ k r, (U k).coeff r ∈ boxSpace (fun j => e j.succ - 1) := by
    intro k r
    simp only [U, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    refine Submodule.sum_mem _ fun r' _ => ?_
    split_ifs
    · exact hu_box r' k
    · exact Submodule.zero_mem _
  have hU_deg : ∀ k r, d < r → (U k).coeff r = 0 := by
    intro k r hr
    simp only [U, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    refine Finset.sum_eq_zero fun r' hr' => ?_
    have hne' : r' ≠ r := by have := Finset.mem_range.mp hr'; omega
    simp [hne']
  have hQ_eq_U : Q = ∑ k : Fin (m + 1), U k * Polynomial.C (q k) := by
    apply Polynomial.ext
    intro r
    rw [Polynomial.finsetSum_coeff]
    by_cases hr : r ≤ d
    · rw [hu_eq r]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Polynomial.coeff_mul_C]
      congr 1
      simp only [U, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      rw [Finset.sum_eq_single r]
      · simp
      · intro r' _ hne'; simp [hne']
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
    · push Not at hr
      rw [hQdeg_d r hr]
      symm
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [Polynomial.coeff_mul_C, hU_deg k r hr, zero_mul]
  -- Divide each U i by (X - C (C (a i 0)))
  have hUi_div : ∀ i : Fin (m + 1),
      ∃ Qi : Polynomial (MvPolynomial (Fin m) K),
        (∀ r, Qi.coeff r ∈ boxSpace (fun j => e j.succ - 1)) ∧
        (∀ r, d - 1 < r → Qi.coeff r = 0) ∧
        U i = (Polynomial.X - Polynomial.C (MvPolynomial.C (a i 0))) * Qi +
          Polynomial.C (Polynomial.eval (MvPolynomial.C (a i 0)) (U i)) := by
    intro i
    have hmon : (Polynomial.X - Polynomial.C (a i 0)).Monic :=
      Polynomial.monic_X_sub_C _
    have hdeg1 : (Polynomial.X - Polynomial.C (a i 0)).natDegree = 1 :=
      Polynomial.natDegree_X_sub_C _
    obtain ⟨Qi, Ri, hdiv, hQiW, _, hRideg, hQideg⟩ :=
      divMod_by_scalar_monic (boxSpace (fun j => e j.succ - 1))
        hmon (by rw [hdeg1]) d (U i) (hU_box i) (hU_deg i)
    have hRi_const : Ri = Polynomial.C (Ri.coeff 0) := by
      apply Polynomial.ext
      intro r
      cases r with
      | zero => simp
      | succ r =>
        rw [Polynomial.coeff_C]
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        exact hRideg (r + 1) (by omega)
    have hRi_eq : Ri.coeff 0 = Polynomial.eval (MvPolynomial.C (a i 0)) (U i) := by
      have hdiv' := hdiv
      rw [hRi_const] at hdiv'
      have := congrArg (Polynomial.eval (MvPolynomial.C (a i 0))) hdiv'
      simpa [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] using this.symm
    refine ⟨Qi, hQiW, by simpa [hdeg1] using hQideg, ?_⟩
    rw [hRi_const, hRi_eq] at hdiv
    simpa [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] using hdiv
  choose Qs hQs_box hQs_deg hQs_eq using hUi_div
  -- Show each Wi := eval (C (a i 0)) (U i) lies in prodIdeal on {k ≠ i} of degree e - 1
  have hWi_mem : ∀ i : Fin (m + 1),
      Polynomial.eval (MvPolynomial.C (a i 0)) (U i) ∈
        prodIdeal (fun r : Fin m => a (i.succAbove r) ∘ Fin.succ) 0
          (fun j : Fin m => e j.succ - 1) := by
    intro i
    have ha_sub : ∀ j : Fin m,
        Function.Injective (fun k : Fin m => (a (i.succAbove k) ∘ Fin.succ) j) :=
      fun j k₁ k₂ h => Fin.succAbove_right_injective (ha j.succ h)
    have hWi_box : Polynomial.eval (MvPolynomial.C (a i 0)) (U i) ∈
        boxSpace (fun j : Fin m => e j.succ - 1) := by
      rw [Polynomial.eval_eq_sum_range]
      refine Submodule.sum_mem _ fun r _ => ?_
      rw [mul_comm, ← map_pow, ← MvPolynomial.smul_eq_C_mul]
      exact Submodule.smul_mem _ _ (hU_box i r)
    refine (ih_m (fun r => a (i.succAbove r) ∘ Fin.succ) ha_sub
      (fun j => e j.succ - 1) (nearEqual_sub_one (nearEqual_succ hne) he_s)
      _ hWi_box).mpr fun τ => ?_
    set xτ : Fin m → K := fun j => a (i.succAbove (τ j)) j.succ
    have hQ0 : MvPolynomial.eval xτ (Polynomial.eval (MvPolynomial.C (a i 0)) Q) = 0 := by
      rw [eval_finSuccEquiv_C]
      have hcons_eq : Fin.cons (a i 0) xτ =
          fun j : Fin (m + 1) => a (extendPerm i τ j) j := by
        funext j
        refine Fin.cases (by simp [extendPerm_zero]) (fun j' => by simp [xτ, extendPerm_succ]) j
      rw [hcons_eq]
      exact hP'van (extendPerm i τ)
    rw [hQ_eq_U, Polynomial.eval_finsetSum, map_sum] at hQ0
    have hsum_single :
        ∑ k : Fin (m + 1),
            MvPolynomial.eval xτ (Polynomial.eval (MvPolynomial.C (a i 0))
              (U k * Polynomial.C (q k))) =
          MvPolynomial.eval xτ (Polynomial.eval (MvPolynomial.C (a i 0)) (U i)) *
            MvPolynomial.eval xτ (q i) := by
      rw [Finset.sum_eq_single i]
      · rw [Polynomial.eval_mul, Polynomial.eval_C, map_mul]
      · intro k _ hki
        rw [Polynomial.eval_mul, Polynomial.eval_C, map_mul]
        obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hki
        have hqk0 : MvPolynomial.eval xτ (q (i.succAbove r)) = 0 := by
          dsimp only [q]
          unfold prodPoly
          simp only [map_sub, map_prod, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_zero]
          exact Finset.prod_eq_zero (Finset.mem_univ (τ.symm r)) (by simp [xτ])
        rw [hqk0, mul_zero]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hsum_single] at hQ0
    have hqi_ne : MvPolynomial.eval xτ (q i) ≠ 0 := by
      dsimp only [q]
      unfold prodPoly
      simp only [map_sub, map_prod, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_zero]
      refine Finset.prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr fun h =>
        Fin.succAbove_ne i (τ j) (ha j.succ h)
    exact (mul_eq_zero.mp hQ0).resolve_right hqi_ne
  -- Reassemble P' = ∑ Qs_i * y_i + ∑ lift(W_i * q_i)
  have hP'_split :
      P' = (∑ i : Fin (m + 1),
          (MvPolynomial.finSuccEquiv K m).symm (Qs i) * prodPoly (a i) 0) +
        ∑ i : Fin (m + 1),
          (MvPolynomial.finSuccEquiv K m).symm
            (Polynomial.C (Polynomial.eval (MvPolynomial.C (a i 0)) (U i) * q i)) := by
    apply (MvPolynomial.finSuccEquiv K m).injective
    rw [map_add, map_sum, map_sum]
    change Q = _
    rw [hQ_eq_U, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply,
      finSuccEquiv_prodPoly, map_zero, map_zero, sub_zero, map_mul]
    conv_lhs => rw [hQs_eq i]
    dsimp only [q]
    ring
  rw [hP'_split]
  refine Submodule.add_mem _ ?_ ?_
  · refine (mem_prodIdeal_iff he).mpr
      ⟨fun i => (MvPolynomial.finSuccEquiv K m).symm (Qs i), fun i => ?_, by simp⟩
    rw [mem_boxSpace_finSuccEquiv]
    refine ⟨fun r => ?_, fun r hr => ?_⟩
    · rw [AlgEquiv.apply_symm_apply]
      exact hQs_box i r
    · simpa using hQs_deg i r (by omega)
  · refine Submodule.sum_mem _ fun i _ => ?_
    by_cases he2 : ∀ j : Fin m, 1 ≤ e j.succ - 1
    · rcases (mem_prodIdeal_iff he2).mp (hWi_mem i) with ⟨w, hw_box, hw_eq⟩
      rw [hw_eq, Finset.sum_mul, map_sum, map_sum]
      refine Submodule.sum_mem _ fun r _ => ?_
      let k : Fin (m + 1) := i.succAbove r
      have hki : k ≠ i := Fin.succAbove_ne i r
      have hden : a k 0 - a i 0 ≠ 0 := sub_ne_zero.mpr fun h => hki (ha 0 h)
      let lift : MvPolynomial (Fin m) K → MvPolynomial (Fin (m + 1)) K :=
        fun F => (MvPolynomial.finSuccEquiv K m).symm (Polynomial.C F)
      have hlift_box : ∀ F : MvPolynomial (Fin m) K,
          F ∈ boxSpace (fun j : Fin m => e j.succ - 1) →
          lift F ∈ boxSpace (fun j : Fin (m + 1) => e j - 1) := by
        intro F hF
        rw [mem_boxSpace_finSuccEquiv]
        refine ⟨fun s => ?_, fun s hs => ?_⟩
        · cases s with
          | zero =>
            rw [show ((MvPolynomial.finSuccEquiv K m) (lift F)).coeff 0 = F by simp [lift]]
            exact hF
          | succ s => simp [lift]
        · simp only [lift, AlgEquiv.apply_symm_apply, Polynomial.coeff_C]
          have hs0 : s ≠ 0 := by omega
          simp [hs0]
      have hswap_id :
          lift (w r * prodPoly (a k ∘ Fin.succ) 0 * q i) =
            (a k 0 - a i 0)⁻¹ •
              (lift (w r * q k) * prodPoly (a i) 0 -
               lift (w r * q i) * prodPoly (a k) 0) := by
        apply (MvPolynomial.finSuccEquiv K m).injective
        simp only [lift, map_smul, map_sub, map_mul, AlgEquiv.apply_symm_apply,
          finSuccEquiv_prodPoly, map_zero, sub_zero]
        have hsmul : ∀ (c : K) (P : Polynomial (MvPolynomial (Fin m) K)),
            c • P = Polynomial.C (MvPolynomial.C (σ := Fin m) c) * P := fun c P => by
          rw [Algebra.smul_def, Polynomial.algebraMap_apply]
          rfl
        rw [hsmul]
        have hC_inv : Polynomial.C (MvPolynomial.C (σ := Fin m) (a k 0 - a i 0)⁻¹) *
            Polynomial.C (MvPolynomial.C (σ := Fin m) (a k 0 - a i 0)) = 1 := by
          rw [← map_mul, ← map_mul, inv_mul_cancel₀ hden, map_one, map_one]
        have hdiff :
            Polynomial.C (w r) * Polynomial.C (q k) *
                (Polynomial.C (prodPoly (a i ∘ Fin.succ) 0) *
                  (Polynomial.X - Polynomial.C (MvPolynomial.C (a i 0)))) -
              Polynomial.C (w r) * Polynomial.C (q i) *
                (Polynomial.C (prodPoly (a k ∘ Fin.succ) 0) *
                  (Polynomial.X - Polynomial.C (MvPolynomial.C (a k 0)))) =
            Polynomial.C (MvPolynomial.C (a k 0 - a i 0)) *
              (Polynomial.C (w r) * Polynomial.C (prodPoly (a k ∘ Fin.succ) 0) * Polynomial.C (q i)) := by
          dsimp only [q]
          simp only [map_sub]
          ring
        rw [hdiff, ← mul_assoc, hC_inv, one_mul]
      change lift (w r * prodPoly (a k ∘ Fin.succ) ((0 : Fin m → K) r) * q i) ∈ prodIdeal a 0 e
      rw [Pi.zero_apply, hswap_id]
      refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_)
      · have hwk_box : w r * q k ∈ boxSpace (fun j : Fin m => e j.succ - 1) :=
          boxSpace_mono (fun j => by have := he2 j; omega)
            (mul_mem_boxSpace (hw_box r) (prodPoly_mem_boxSpace _ _))
        refine (mem_prodIdeal_iff he).mpr
          ⟨fun s => if s = i then lift (w r * q k) else 0,
            fun s => by dsimp only; split_ifs; exact hlift_box _ hwk_box; exact Submodule.zero_mem _,
            by simp⟩
      · have hwi_box : w r * q i ∈ boxSpace (fun j : Fin m => e j.succ - 1) :=
          boxSpace_mono (fun j => by have := he2 j; omega)
            (mul_mem_boxSpace (hw_box r) (prodPoly_mem_boxSpace _ _))
        refine (mem_prodIdeal_iff he).mpr
          ⟨fun s => if s = k then lift (w r * q i) else 0,
            fun s => by dsimp only; split_ifs; exact hlift_box _ hwi_box; exact Submodule.zero_mem _,
            by simp⟩
    · have hbot : prodIdeal (fun r : Fin m => a (i.succAbove r) ∘ Fin.succ) 0
          (fun j : Fin m => e j.succ - 1) = ⊥ := by simp [prodIdeal, he2]
      have hWi0 : Polynomial.eval (MvPolynomial.C (a i 0)) (U i) = 0 := by
        have := hWi_mem i
        rwa [hbot, Submodule.mem_bot] at this
      rw [hWi0, zero_mul, map_zero, map_zero]
      exact Submodule.zero_mem _

/-- Inductive step of `Z(m + 1)` from `Z(m)` for `1 ≤ m`. -/
private lemma zero_ideal_step {m : ℕ} (hm1 : 1 ≤ m)
    (ih_m : ∀ (a : Fin m → Fin m → K), (∀ j, Function.Injective (fun i => a i j)) →
      ∀ (e : Fin m → ℕ), NearEqual e →
      ∀ (P : MvPolynomial (Fin m) K), P ∈ boxSpace e →
        (P ∈ prodIdeal a 0 e ↔
          ∀ σ : Equiv.Perm (Fin m), MvPolynomial.eval (fun j => a (σ j) j) P = 0))
    (a : Fin (m + 1) → Fin (m + 1) → K) (ha : ∀ j, Function.Injective (fun i => a i j))
    (e : Fin (m + 1) → ℕ) (hne : NearEqual e)
    (P : MvPolynomial (Fin (m + 1)) K) (hP : P ∈ boxSpace e)
    (hvan : ∀ σ : Equiv.Perm (Fin (m + 1)), MvPolynomial.eval (fun j => a (σ j) j) P = 0) :
    P ∈ prodIdeal a 0 e := by
  classical
  by_cases he : ∀ j : Fin (m + 1), 1 ≤ e j
  · by_cases he0 : e 0 ≤ m
    · exact zero_ideal_step_deg_le hm1 ih_m a ha e hne he P hP
        (fun r hr => (mem_boxSpace_finSuccEquiv.mp hP).2 r (by omega)) hvan
    · push Not at he0
      have he_succ_ge : ∀ j : Fin m, m ≤ e j.succ := fun j => by
        have := hne 0 j.succ; omega
      let piPoly : Polynomial K := ∏ i : Fin (m + 1), (Polynomial.X - Polynomial.C (a i 0))
      have hpi_monic : piPoly.Monic :=
        Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
      have hpi_deg : piPoly.natDegree = m + 1 := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _]
        simp
      obtain ⟨S, R, hdiv, hSW, hRW, hRdeg, hSdeg⟩ :=
        divMod_by_scalar_monic (boxSpace (e ∘ Fin.succ))
          hpi_monic (by omega) (e 0) (MvPolynomial.finSuccEquiv K m P)
          (mem_boxSpace_finSuccEquiv.mp hP).1 (mem_boxSpace_finSuccEquiv.mp hP).2
      let P_rem := (MvPolynomial.finSuccEquiv K m).symm R
      have hPrem_box : P_rem ∈ boxSpace e := by
        rw [mem_boxSpace_finSuccEquiv]
        refine ⟨fun r => by simpa [P_rem] using hRW r, fun r hr => ?_⟩
        simpa [P_rem] using hRdeg r (by omega)
      have hPrem_deg : ∀ r : ℕ, m < r → (MvPolynomial.finSuccEquiv K m P_rem).coeff r = 0 :=
        fun r hr => by simpa [P_rem] using hRdeg r (by omega)
      have hPrem_van : ∀ σ : Equiv.Perm (Fin (m + 1)),
          MvPolynomial.eval (fun j => a (σ j) j) P_rem = 0 := by
        intro σ
        have hcons : (fun j : Fin (m + 1) => a (σ j) j) =
            Fin.cons (a (σ 0) 0) (fun j : Fin m => a (σ j.succ) j.succ) := by
          funext j; refine Fin.cases rfl (fun _ => rfl) j
        rw [hcons, ← eval_finSuccEquiv_C]
        have hP0 := hvan σ
        rw [hcons, ← eval_finSuccEquiv_C, hdiv, Polynomial.eval_add, Polynomial.eval_mul] at hP0
        have hpi0 : Polynomial.eval (MvPolynomial.C (σ := Fin m) (a (σ 0) 0))
            (Polynomial.map (MvPolynomial.C (σ := Fin m)) piPoly) = 0 := by
          simp only [piPoly, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
            Polynomial.map_C, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C]
          exact Finset.prod_eq_zero (Finset.mem_univ (σ 0)) (sub_self _)
        rw [hpi0, zero_mul, zero_add] at hP0
        simpa [P_rem] using hP0
      have hPrem_mem : P_rem ∈ prodIdeal a 0 e :=
        zero_ideal_step_deg_le hm1 ih_m a ha e hne he P_rem hPrem_box hPrem_deg hPrem_van
      -- Every T ∈ boxSpace (e ∘ Fin.succ) lies in prodIdeal (a · ∘ succ) 0 (e ∘ Fin.succ)
      have hfull : ∀ T : MvPolynomial (Fin m) K, T ∈ boxSpace (e ∘ Fin.succ) →
          T ∈ prodIdeal (fun i : Fin (m + 1) => a i ∘ Fin.succ) 0 (e ∘ Fin.succ) := by
        intro T hT
        let a_sub : Fin m → Fin m → K := fun i j => a i.castSucc j.succ
        have ha_sub : ∀ j : Fin m, Function.Injective (fun i => a_sub i j) :=
          fun j i₁ i₂ h => Fin.castSucc_injective m (ha j.succ h)
        let q_last : MvPolynomial (Fin m) K := prodPoly (a (Fin.last m) ∘ Fin.succ) 0
        let δ : Equiv.Perm (Fin m) → MvPolynomial (Fin m) K := fun τ =>
          ∏ j : Fin m, ∏ r ∈ Finset.univ.erase (τ j),
            MvPolynomial.C ((a_sub (τ j) j - a_sub r j)⁻¹) *
              (MvPolynomial.X j - MvPolynomial.C (a_sub r j))
        have hδ_box : ∀ τ : Equiv.Perm (Fin m),
            δ τ ∈ boxSpace (fun j : Fin m => e j.succ - 1) := by
          intro τ
          have houter := finset_prod_mem_boxSpace (K := K) Finset.univ
            (fun j₀ j => if j = j₀ then m - 1 else 0)
            (fun j₀ => ∏ r ∈ Finset.univ.erase (τ j₀),
              MvPolynomial.C ((a_sub (τ j₀) j₀ - a_sub r j₀)⁻¹) *
                (MvPolynomial.X j₀ - MvPolynomial.C (a_sub r j₀)))
            (fun j₀ _ => by
              have hinner := finset_prod_mem_boxSpace (K := K) (Finset.univ.erase (τ j₀))
                (fun _ j => if j = j₀ then 1 else 0)
                (fun r => MvPolynomial.C ((a_sub (τ j₀) j₀ - a_sub r j₀)⁻¹) *
                  (MvPolynomial.X j₀ - MvPolynomial.C (a_sub r j₀)))
                (fun r _ => by
                  rw [← MvPolynomial.smul_eq_C_mul]
                  exact Submodule.smul_mem _ _ (X_sub_C_mem_boxSpace (by simp) _))
              refine boxSpace_mono (fun j => ?_) hinner
              by_cases hj : j = j₀
              · subst hj
                simp [Finset.card_erase_of_mem (Finset.mem_univ _)]
              · simp [hj])
          refine boxSpace_mono (fun j => ?_) houter
          have := he_succ_ge j
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          omega
        have hδ_eval : ∀ τ τ' : Equiv.Perm (Fin m),
            MvPolynomial.eval (fun j => a_sub (τ' j) j) (δ τ) = if τ' = τ then 1 else 0 := by
          intro τ τ'
          simp only [δ, map_prod, map_mul, MvPolynomial.eval_C, map_sub, MvPolynomial.eval_X]
          by_cases hτ : τ' = τ
          · subst hτ
            simp only [↓reduceIte]
            refine Finset.prod_eq_one fun j _ => Finset.prod_eq_one fun r hr => ?_
            have hne' : a_sub (τ' j) j - a_sub r j ≠ 0 :=
              sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hr).1 (ha_sub j h).symm
            exact inv_mul_cancel₀ hne'
          · simp only [hτ, ↓reduceIte]
            have hex : ∃ j : Fin m, τ' j ≠ τ j := by
              by_contra hall; push Not at hall
              exact hτ (Equiv.ext hall)
            rcases hex with ⟨j, hj⟩
            refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
            refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩) ?_
            simp
        let h_interp : MvPolynomial (Fin m) K :=
          ∑ τ : Equiv.Perm (Fin m),
            MvPolynomial.C (MvPolynomial.eval (fun j => a_sub (τ j) j) T *
              (MvPolynomial.eval (fun j => a_sub (τ j) j) q_last)⁻¹) * δ τ
        have hh_box : h_interp ∈ boxSpace (fun j : Fin m => e j.succ - 1) := by
          refine Submodule.sum_mem _ fun τ _ => ?_
          rw [← MvPolynomial.smul_eq_C_mul]
          exact Submodule.smul_mem _ _ (hδ_box τ)
        have hrem_box : T - h_interp * q_last ∈ boxSpace (e ∘ Fin.succ) := by
          refine Submodule.sub_mem _ hT ?_
          refine boxSpace_mono (fun j => by dsimp only [Function.comp_apply]; have := he j.succ; omega)
            (mul_mem_boxSpace hh_box (prodPoly_mem_boxSpace _ _))
        have hrem_mem : T - h_interp * q_last ∈ prodIdeal a_sub 0 (e ∘ Fin.succ) := by
          refine (ih_m a_sub ha_sub (e ∘ Fin.succ) (nearEqual_succ hne) _ hrem_box).mpr fun τ => ?_
          rw [map_sub, map_mul]
          have hql_ne : MvPolynomial.eval (fun j => a_sub (τ j) j) q_last ≠ 0 := by
            dsimp only [q_last]
            unfold prodPoly
            simp only [map_sub, map_prod, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_zero]
            refine Finset.prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr fun h =>
              Fin.castSucc_ne_last (τ j) (ha j.succ h)
          have hh_ev : MvPolynomial.eval (fun j => a_sub (τ j) j) h_interp =
              MvPolynomial.eval (fun j => a_sub (τ j) j) T *
                (MvPolynomial.eval (fun j => a_sub (τ j) j) q_last)⁻¹ := by
            simp only [h_interp, map_sum, map_mul, MvPolynomial.eval_C, hδ_eval]
            rw [Finset.sum_eq_single τ]
            · simp
            · intro τ' _ hne'; simp [Ne.symm hne']
            · intro h; exact False.elim (h (Finset.mem_univ _))
          rw [hh_ev, mul_assoc, inv_mul_cancel₀ hql_ne, mul_one, sub_self]
        have he_s : ∀ j : Fin m, 1 ≤ (e ∘ Fin.succ) j := fun j => he j.succ
        rw [prodIdeal_succ (fun i : Fin (m + 1) => a i ∘ Fin.succ) 0 he_s]
        have hT_eq : T = (T - h_interp * q_last) + h_interp * q_last := by ring
        rw [hT_eq]
        exact Submodule.add_mem _ (Submodule.mem_sup_left hrem_mem)
          (Submodule.mem_sup_right ⟨h_interp, hh_box, rfl⟩)
      -- Show (finSuccEquiv K m).symm (map C piPoly * S) ∈ prodIdeal a 0 e
      have hpiS_mem : (MvPolynomial.finSuccEquiv K m).symm
          (Polynomial.map MvPolynomial.C piPoly * S) ∈ prodIdeal a 0 e := by
        have hS_eq : S = ∑ r ∈ Finset.range (e 0 - (m + 1) + 1),
            Polynomial.monomial r (S.coeff r) := by
          apply Polynomial.ext
          intro r
          rw [Polynomial.finsetSum_coeff]
          by_cases hr : r ≤ e 0 - (m + 1)
          · rw [Finset.sum_eq_single r]
            · simp
            · intro r' _ hne'; simp [Polynomial.coeff_monomial, hne']
            · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
          · push Not at hr
            rw [hSdeg r (by omega)]
            symm
            refine Finset.sum_eq_zero fun r' hr' => ?_
            have := Finset.mem_range.mp hr'
            simp [Polynomial.coeff_monomial, show r' ≠ r by omega]
        rw [hS_eq, Finset.mul_sum, map_sum]
        refine Submodule.sum_mem _ fun r hr => ?_
        have hr_le : r ≤ e 0 - (m + 1) := by have := Finset.mem_range.mp hr; omega
        have he_s : ∀ j : Fin m, 1 ≤ (e ∘ Fin.succ) j := fun j => he j.succ
        rcases (mem_prodIdeal_iff he_s).mp (hfull (S.coeff r) (hSW r)) with ⟨g, hg, hSr_eq⟩
        have hmon_eq : Polynomial.monomial r (S.coeff r) =
            ∑ i : Fin (m + 1), Polynomial.C (g i) * Polynomial.X ^ r *
              Polynomial.C (prodPoly (a i ∘ Fin.succ) 0) := by
          rw [hSr_eq, ← Polynomial.C_mul_X_pow_eq_monomial, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Pi.zero_apply, map_mul]; ring
        rw [hmon_eq, Finset.mul_sum, map_sum]
        refine Submodule.sum_mem _ fun i _ => ?_
        let piOmit : Polynomial K :=
          ∏ k ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (a k 0))
        have hpi_split : piPoly = piOmit * (Polynomial.X - Polynomial.C (a i 0)) := by
          dsimp only [piPoly, piOmit]
          exact (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm
        have hpi_omit_deg : piOmit.natDegree ≤ m := by
          calc piOmit.natDegree
              ≤ ∑ k ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (a k 0)).natDegree :=
                Polynomial.natDegree_prod_le _ _
            _ = ∑ _k ∈ Finset.univ.erase i, 1 := by simp
            _ = m := by rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
                  Finset.card_fin]; simp
        let coeffPoly : Polynomial (MvPolynomial (Fin m) K) :=
          Polynomial.map MvPolynomial.C piOmit * (Polynomial.C (g i) * Polynomial.X ^ r)
        have hterm_eq :
            (MvPolynomial.finSuccEquiv K m).symm
                (Polynomial.map MvPolynomial.C piPoly *
                  (Polynomial.C (g i) * Polynomial.X ^ r *
                    Polynomial.C (prodPoly (a i ∘ Fin.succ) 0))) =
              (MvPolynomial.finSuccEquiv K m).symm coeffPoly * prodPoly (a i) 0 := by
          apply (MvPolynomial.finSuccEquiv K m).injective
          rw [AlgEquiv.apply_symm_apply, map_mul, AlgEquiv.apply_symm_apply,
            finSuccEquiv_prodPoly, map_zero, map_zero, sub_zero, hpi_split,
            Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
          dsimp only [coeffPoly]
          ring
        rw [hterm_eq]
        have hcoeff_box : (MvPolynomial.finSuccEquiv K m).symm coeffPoly ∈
            boxSpace (fun j : Fin (m + 1) => e j - 1) := by
          rw [mem_boxSpace_finSuccEquiv]
          simp only [AlgEquiv.apply_symm_apply]
          refine ⟨fun s => ?_, fun s hs => ?_⟩
          · dsimp only [coeffPoly]
            rw [← mul_assoc, mul_comm (Polynomial.map MvPolynomial.C piOmit), mul_assoc,
              Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow']
            split_ifs
            · rw [Polynomial.coeff_map, mul_comm, ← MvPolynomial.smul_eq_C_mul]
              exact Submodule.smul_mem _ _ (hg i)
            · simp
          · dsimp only [coeffPoly]
            rw [← mul_assoc, mul_comm (Polynomial.map MvPolynomial.C piOmit), mul_assoc,
              Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow']
            split_ifs with hrs
            · rw [Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
                map_zero, mul_zero]
            · simp
        refine (mem_prodIdeal_iff he).mpr
          ⟨fun s => if s = i then (MvPolynomial.finSuccEquiv K m).symm coeffPoly else 0,
            fun s => by dsimp only; split_ifs; exact hcoeff_box; exact Submodule.zero_mem _,
            by simp⟩
      have hP_decomp : P =
          (MvPolynomial.finSuccEquiv K m).symm (Polynomial.map MvPolynomial.C piPoly * S) + P_rem := by
        apply (MvPolynomial.finSuccEquiv K m).injective
        simpa [P_rem] using hdiv
      rw [hP_decomp]
      exact Submodule.add_mem _ hpiS_mem hPrem_mem
  · -- Case A: ∃ j, e j = 0 (so all e j ≤ 1 by NearEqual!)
    push Not at he
    rcases he with ⟨j_zero, hj_zero⟩
    have hj0 : e j_zero = 0 := by omega
    have he_le1 : ∀ j : Fin (m + 1), e j ≤ 1 := fun j => by
      have := hne j j_zero; omega
    let J : Finset (Fin (m + 1)) := Finset.univ.filter (fun j => e j = 1)
    have hJ_lt : J.card < m + 1 := by
      have hnot : j_zero ∉ J := by simp [J, hj0]
      have hsub : J ⊆ Finset.univ.erase j_zero := fun j hj =>
        Finset.mem_erase.mpr ⟨fun h => hnot (h ▸ hj), Finset.mem_univ j⟩
      calc J.card ≤ (Finset.univ.erase j_zero).card := Finset.card_le_card hsub
        _ = m := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega
        _ < m + 1 := Nat.lt_succ_self m
    have hP_J : P ∈ boxSpace (fun j => if j ∈ J then 1 else 0) :=
      boxSpace_mono (fun j => by
        by_cases hj : e j = 1
        · simp [J, hj]
        · have := he_le1 j
          simp [J, hj]
          omega) hP
    have hP0 : P = 0 := by
      refine multilinear_zero_of_eval_perm a ha J.card J le_rfl hJ_lt P hP_J fun τ => ?_
      obtain ⟨σ, hσ⟩ := exists_perm_extending_emb J τ
      have hagree :
          MvPolynomial.eval (fun j => if h : j ∈ J then a (τ ⟨j, h⟩) j else 0) P =
            MvPolynomial.eval (fun j => a (σ j) j) P := by
        rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq']
        refine Finset.sum_congr rfl fun u hu => ?_
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        by_cases huj : u j = 0
        · simp [huj]
        · have hjJ : j ∈ J := by
            by_contra hnot
            have := hP_J u hu j
            simp [hnot] at this
            omega
          simp [hjJ, hσ j hjJ]
      rw [hagree]
      exact hvan σ
    rw [hP0]
    exact Submodule.zero_mem _

/-- Zero-ideal characterization `Z(t)`: for `b = 0`, `NearEqual e`, and `P ∈ boxSpace e`,
`P ∈ prodIdeal a 0 e` iff `P` vanishes at all `t!` permutation points `x_σ`. -/
private theorem zero_ideal_eq_prodIdeal :
    ∀ (t : ℕ), 1 ≤ t →
      ∀ (a : Fin t → Fin t → K), (∀ j, Function.Injective (fun i => a i j)) →
      ∀ (e : Fin t → ℕ), NearEqual e →
      ∀ (P : MvPolynomial (Fin t) K), P ∈ boxSpace e →
        (P ∈ prodIdeal a 0 e ↔
          ∀ σ : Equiv.Perm (Fin t), MvPolynomial.eval (fun j => a (σ j) j) P = 0) := by
  intro t
  induction t with
  | zero => intro ht; omega
  | succ t ih =>
    intro _ a ha e hne P hP
    constructor
    · intro hmem σ
      by_cases he : ∀ j : Fin (t + 1), 1 ≤ e j
      · rcases (mem_prodIdeal_iff he).mp hmem with ⟨h, _, rfl⟩
        rw [map_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [map_mul, Pi.zero_apply]
        have hprod0 : MvPolynomial.eval (fun j => a (σ j) j) (prodPoly (a i) 0) = 0 := by
          unfold prodPoly
          simp only [map_sub, map_prod, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_zero]
          exact Finset.prod_eq_zero (Finset.mem_univ (σ.symm i)) (by simp)
        rw [hprod0, mul_zero]
      · simp only [prodIdeal, he, ↓reduceIte, Submodule.mem_bot] at hmem
        simp [hmem]
    · intro hvan
      cases t with
      | zero =>
        -- Base case t = 1
        by_cases he0 : e 0 = 0
        · have hbot : prodIdeal a 0 e = ⊥ := prodIdeal_eq_bot_of_exists_zero a 0 ⟨0, he0⟩
          rw [hbot, Submodule.mem_bot]
          have hPconst : P = MvPolynomial.C (P.coeff 0) := by
            ext m
            by_cases hm : m = 0
            · subst hm; simp
            · simp only [MvPolynomial.coeff_C, Ne.symm hm, ↓reduceIte]
              by_contra hc
              have hmem : m ∈ P.support := MvPolynomial.mem_support_iff.mpr hc
              have hm0 : m = 0 := by
                ext j
                have hj : j = 0 := Fin.ext (by omega)
                subst hj
                have := hP m hmem 0
                simp only [Finsupp.zero_apply]
                omega
              exact hm hm0
          have h0 := hvan 1
          rw [hPconst, MvPolynomial.eval_C] at h0
          rw [hPconst, h0, map_zero]
        · have he : ∀ j : Fin 1, 1 ≤ e j := fun j => by
            have hj : j = 0 := Fin.ext (by omega)
            subst hj; omega
          let Q := MvPolynomial.finSuccEquiv K 0 P
          have hQdeg : ∀ r : ℕ, e 0 < r → Q.coeff r = 0 := (mem_boxSpace_finSuccEquiv.mp hP).2
          have hQW : ∀ r : ℕ, Q.coeff r ∈ (⊤ : Submodule K (MvPolynomial (Fin 0) K)) :=
            fun _ => Submodule.mem_top
          have hp_monic : (Polynomial.X - Polynomial.C (a 0 0)).Monic :=
            Polynomial.monic_X_sub_C _
          have hp_deg : (Polynomial.X - Polynomial.C (a 0 0)).natDegree = 1 :=
            Polynomial.natDegree_X_sub_C _
          obtain ⟨S, R, hdiv, _, _, hRdeg, hSdeg⟩ :=
            divMod_by_scalar_monic (⊤ : Submodule K (MvPolynomial (Fin 0) K))
              hp_monic (by rw [hp_deg]) (e 0) Q hQW hQdeg
          have hRconst : R = Polynomial.C (R.coeff 0) := by
            apply Polynomial.ext
            intro r
            cases r with
            | zero => simp
            | succ r =>
              rw [Polynomial.coeff_C]
              simp only [Nat.succ_ne_zero, ↓reduceIte]
              exact hRdeg (r + 1) (by omega)
          have hR0 : R = 0 := by
            have hev := eval_finSuccEquiv_C (K := K) Fin.elim0 (a 0 0) P
            have hcons_eq : (Fin.cons (a 0 0) Fin.elim0 : Fin 1 → K) =
                (fun j : Fin 1 => a ((1 : Equiv.Perm (Fin 1)) j) j) := by
              funext j; have hj : j = 0 := Fin.ext (by omega); subst hj; simp
            rw [hcons_eq, hvan 1] at hev
            dsimp only [Q] at hdiv
            rw [hdiv, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.map_sub,
              Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_X,
              Polynomial.eval_C, sub_self, zero_mul, zero_add, hRconst, Polynomial.eval_C] at hev
            have hcoeff0 : R.coeff 0 = 0 := by
              ext m
              have hm : m = 0 := Subsingleton.elim m 0
              subst hm
              rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
              have hev0 : MvPolynomial.eval Fin.elim0 (R.coeff 0) = (R.coeff 0).coeff 0 := by
                rw [MvPolynomial.eval_eq']
                by_cases h0 : (0 : Fin 0 →₀ ℕ) ∈ (R.coeff 0).support
                · rw [Finset.sum_eq_single 0]
                  · simp
                  · intro u _ hu; exact False.elim (hu (Subsingleton.elim u 0))
                  · intro h; exact False.elim (h h0)
                · rw [MvPolynomial.notMem_support_iff.mp h0]
                  exact Finset.sum_eq_zero fun u hu => False.elim (h0 (Subsingleton.elim u 0 ▸ hu))
              exact hev0.symm.trans hev
            rw [hRconst, hcoeff0, map_zero]
          rw [hR0, add_zero] at hdiv
          let g : MvPolynomial (Fin 1) K := (MvPolynomial.finSuccEquiv K 0).symm S
          have hg_box : g ∈ boxSpace (fun j : Fin 1 => e j - 1) := by
            rw [mem_boxSpace_finSuccEquiv]
            refine ⟨fun r m _ j => Fin.elim0 j, fun r hr => ?_⟩
            have hr' : e 0 - (Polynomial.X - Polynomial.C (a 0 0)).natDegree < r := by
              rw [hp_deg]; exact hr
            simpa [g] using hSdeg r hr'
          refine (mem_prodIdeal_iff he).mpr ⟨fun _ => g, fun _ => hg_box, ?_⟩
          rw [Fin.sum_univ_one]
          apply (MvPolynomial.finSuccEquiv K 0).injective
          rw [map_mul, AlgEquiv.apply_symm_apply, Pi.zero_apply, finSuccEquiv_prodPoly]
          have hq1 : prodPoly (a 0 ∘ Fin.succ) (0 : K) = 1 := by
            unfold prodPoly; simp
          rw [hq1, map_one, one_mul, map_zero, map_zero, sub_zero, mul_comm]
          simpa [Q, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] using hdiv
      | succ t' =>
        exact zero_ideal_step (Nat.succ_pos t') (ih (Nat.succ_pos t')) a ha e hne P hP hvan

/-! #### Part 1B: Overdetermined Zero-Regularity `H^+(t)` and General Regularity `H(t)` -/

/-- Overdetermined regularity `H^+(t)` for `b = 0`: 5-line consequence of `zero_ideal_eq_prodIdeal`. -/
private theorem regular_overdetermined_zero {t : ℕ} (ht : 1 ≤ t)
    (a : Fin (t + 1) → Fin t → K) (ha : ∀ j, Function.Injective (fun i => a i j))
    {e : Fin t → ℕ} (hne : NearEqual e) (he : ∀ j, 1 ≤ e j)
    {g : MvPolynomial (Fin t) K} (hg : g ∈ boxSpace (fun j => e j - 1))
    (hmul : g * prodPoly (a (Fin.last t)) 0 ∈ prodIdeal (a ∘ Fin.castSucc) 0 e) :
    g ∈ prodIdeal (a ∘ Fin.castSucc) 0 (fun j => e j - 1) := by
  have ha_sub : ∀ j : Fin t, Function.Injective (fun i : Fin t => a i.castSucc j) :=
    fun j i₁ i₂ h => Fin.castSucc_injective t (ha j h)
  refine (zero_ideal_eq_prodIdeal t ht (a ∘ Fin.castSucc) ha_sub
    (fun j => e j - 1) (nearEqual_sub_one hne he) g hg).mpr fun σ => ?_
  have h0 : MvPolynomial.eval (fun j => a (σ j).castSucc j) (g * prodPoly (a (Fin.last t)) 0) = 0 :=
    (zero_ideal_eq_prodIdeal t ht (a ∘ Fin.castSucc) ha_sub e hne _
      (prodIdeal_le_boxSpace _ _ _ hmul)).mp hmul σ
  rw [map_mul] at h0
  have hne_last : MvPolynomial.eval (fun j => a (σ j).castSucc j) (prodPoly (a (Fin.last t)) 0) ≠ 0 := by
    unfold prodPoly
    simp only [map_sub, map_prod, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_zero]
    refine Finset.prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr fun h =>
      Fin.castSucc_ne_last (σ j) (ha j h)
  exact (mul_eq_zero.mp h0).resolve_right hne_last

/-- Inductive step for `regular_general` at dimension `m + 1` (`1 ≤ m`), given `H(m)`. -/
private lemma regular_general_step {m : ℕ} (hm1 : 1 ≤ m)
    (ih_m : ∀ (r : ℕ), r < m →
      ∀ (a₀ : Fin (r + 1) → Fin m → K), (∀ j, Function.Injective (fun i => a₀ i j)) →
      ∀ (b₀ : Fin (r + 1) → K) (e₀ : Fin m → ℕ), NearEqual e₀ → (∀ j, 1 ≤ e₀ j) →
      ∀ (g : MvPolynomial (Fin m) K), g ∈ boxSpace (fun j => e₀ j - 1) →
        g * prodPoly (a₀ (Fin.last r)) (b₀ (Fin.last r)) ∈
          prodIdeal (a₀ ∘ Fin.castSucc) (b₀ ∘ Fin.castSucc) e₀ →
        g ∈ prodIdeal (a₀ ∘ Fin.castSucc) (b₀ ∘ Fin.castSucc) (fun j => e₀ j - 1))
    {k : ℕ} (hkm : k < m + 1) :
    ∀ (s : ℕ) (a' : Fin (k + 1) → Fin (m + 1) → K),
      (∀ j, Function.Injective (fun i => a' i j)) →
      ∀ (b' : Fin (k + 1) → K) (e' : Fin (m + 1) → ℕ),
        NearEqual e' → (∀ j, 1 ≤ e' j) → ∑ j : Fin (m + 1), e' j ≤ s →
      ∀ (g : MvPolynomial (Fin (m + 1)) K), g ∈ boxSpace (fun j => e' j - 1) →
        g * prodPoly (a' (Fin.last k)) (b' (Fin.last k)) ∈
          prodIdeal (a' ∘ Fin.castSucc) (b' ∘ Fin.castSucc) e' →
        g ∈ prodIdeal (a' ∘ Fin.castSucc) (b' ∘ Fin.castSucc) (fun j => e' j - 1) := by
  have hlead : ∀ (r : ℕ), r ≤ m →
      ∀ (a₀ : Fin (r + 1) → Fin m → K), (∀ j, Function.Injective (fun i => a₀ i j)) →
      ∀ (e₀ : Fin m → ℕ), NearEqual e₀ → (∀ j, 1 ≤ e₀ j) →
      ∀ (c : MvPolynomial (Fin m) K), c ∈ boxSpace (fun j => e₀ j - 1) →
        c * prodPoly (a₀ (Fin.last r)) 0 ∈ prodIdeal (a₀ ∘ Fin.castSucc) 0 e₀ →
        c ∈ prodIdeal (a₀ ∘ Fin.castSucc) 0 (fun j => e₀ j - 1) := by
    intro r hrm a₀ ha₀ e₀ hne₀ he₀ c hc hcmul
    rcases lt_or_eq_of_le hrm with hlt | rfl
    · exact ih_m r hlt a₀ ha₀ 0 e₀ hne₀ he₀ c hc hcmul
    · exact regular_overdetermined_zero hm1 a₀ ha₀ hne₀ he₀ hc hcmul
  intro s
  induction s with
  | zero =>
    intro a' _ _ e' _ he' hsum
    exfalso
    have hpos : 0 < ∑ j : Fin (m + 1), e' j :=
      Finset.sum_pos (fun j _ => he' j) Finset.univ_nonempty
    omega
  | succ s ih_s =>
    intro a' ha' b' e' hne' he' hsum g hg hmul
    obtain ⟨j₀, _, hj₀_max⟩ := Finset.exists_max_image Finset.univ e' Finset.univ_nonempty
    let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 j₀
    let a1 : Fin (k + 1) → Fin (m + 1) → K := fun i => a' i ∘ σ.symm
    let e1 : Fin (m + 1) → ℕ := e' ∘ σ.symm
    let g1 : MvPolynomial (Fin (m + 1)) K := MvPolynomial.renameEquiv K σ g
    have ha1 : ∀ j, Function.Injective (fun i => a1 i j) := fun j => ha' (σ.symm j)
    have hne1 : NearEqual e1 := fun j₁ j₂ => hne' (σ.symm j₁) (σ.symm j₂)
    have he1 : ∀ j, 1 ≤ e1 j := fun j => he' (σ.symm j)
    have he1_max : ∀ j, e1 j ≤ e1 0 := fun j => by
      change e' (σ.symm j) ≤ e' (σ.symm 0)
      have h0 : σ.symm 0 = j₀ := by simp [σ]
      rw [h0]
      exact hj₀_max (σ.symm j) (Finset.mem_univ _)
    have hsum1 : ∑ j : Fin (m + 1), e1 j ≤ s + 1 := by
      have : ∑ j : Fin (m + 1), e1 j = ∑ j : Fin (m + 1), e' j :=
        Fintype.sum_equiv σ.symm _ _ fun _ => rfl
      omega
    have hg1 : g1 ∈ boxSpace (fun j => e1 j - 1) :=
      (boxSpace_renameEquiv σ (fun j => e' j - 1)).mpr hg
    have hmul1 : g1 * prodPoly (a1 (Fin.last k)) (b' (Fin.last k)) ∈
        prodIdeal (a1 ∘ Fin.castSucc) (b' ∘ Fin.castSucc) e1 := by
      have hrew : g1 * prodPoly (a1 (Fin.last k)) (b' (Fin.last k)) =
          MvPolynomial.renameEquiv K σ (g * prodPoly (a' (Fin.last k)) (b' (Fin.last k))) := by
        rw [map_mul, prodPoly_renameEquiv]
      rw [hrew]
      exact (prodIdeal_renameEquiv σ (a' ∘ Fin.castSucc) (b' ∘ Fin.castSucc) e').mpr hmul
    suffices hg1_mem : g1 ∈ prodIdeal (a1 ∘ Fin.castSucc) (b' ∘ Fin.castSucc) (fun j => e1 j - 1) by
      exact (prodIdeal_renameEquiv σ (a' ∘ Fin.castSucc) (b' ∘ Fin.castSucc)
        (fun j => e' j - 1)).mp hg1_mem
    rcases (mem_prodIdeal_iff he1).mp hmul1 with ⟨h, hh_box, hsum_eq⟩
    have hcoeff_eq :
        (MvPolynomial.finSuccEquiv K m g1).coeff (e1 0 - 1) *
            prodPoly (a1 (Fin.last k) ∘ Fin.succ) 0 =
          ∑ i : Fin k, (MvPolynomial.finSuccEquiv K m (h i)).coeff (e1 0 - 1) *
            prodPoly (a1 i.castSucc ∘ Fin.succ) 0 := by
      have h1 := congrArg (fun F => (MvPolynomial.finSuccEquiv K m F).coeff (e1 0)) hsum_eq
      rw [finSuccEquiv_coeff_mul_prodPoly he1 hg1, map_sum, Polynomial.finsetSum_coeff] at h1
      rw [h1]
      exact Finset.sum_congr rfl fun i _ => finSuccEquiv_coeff_mul_prodPoly he1 (hh_box i) _ _
    have he1_s : ∀ j : Fin m, 1 ≤ (e1 ∘ Fin.succ) j := fun j => he1 j.succ
    have hc_mem : (MvPolynomial.finSuccEquiv K m g1).coeff (e1 0 - 1) ∈
        prodIdeal (fun i : Fin k => a1 i.castSucc ∘ Fin.succ) 0 (fun j => e1 j.succ - 1) := by
      refine hlead k (by omega) (fun i => a1 i ∘ Fin.succ)
        (fun j => ha1 j.succ) (e1 ∘ Fin.succ) (nearEqual_succ hne1) he1_s _
        ((mem_boxSpace_finSuccEquiv.mp hg1).1 (e1 0 - 1)) ?_
      rw [hcoeff_eq]
      exact (mem_prodIdeal_iff he1_s).mpr
        ⟨fun i => (MvPolynomial.finSuccEquiv K m (h i)).coeff (e1 0 - 1),
          fun i => (mem_boxSpace_finSuccEquiv.mp (hh_box i)).1 (e1 0 - 1), by simp⟩
    by_cases he10 : e1 0 = 1
    · have hbot : prodIdeal (fun i : Fin k => a1 i.castSucc ∘ Fin.succ) 0
          (fun j => e1 j.succ - 1) = ⊥ := by
        apply prodIdeal_eq_bot_of_exists_zero
        refine ⟨⟨0, hm1⟩, ?_⟩
        have := he1_max (⟨0, hm1⟩ : Fin m).succ
        have := he1 (⟨0, hm1⟩ : Fin m).succ
        omega
      rw [hbot, Submodule.mem_bot] at hc_mem
      have hg1_zero : g1 = 0 := by
        apply (MvPolynomial.finSuccEquiv K m).injective
        rw [map_zero]
        apply Polynomial.ext
        intro r
        rw [Polynomial.coeff_zero]
        cases r with
        | zero => simpa [he10] using hc_mem
        | succ r => exact (mem_boxSpace_finSuccEquiv.mp hg1).2 (r + 1) (by omega)
      rw [hg1_zero]
      exact Submodule.zero_mem _
    · have he10_ge2 : 2 ≤ e1 0 := by have := he1 0; omega
      let liftX : MvPolynomial (Fin m) K → MvPolynomial (Fin (m + 1)) K :=
        fun u => (MvPolynomial.finSuccEquiv K m).symm (Polynomial.monomial (e1 0 - 2) u)
      have hliftX_box : ∀ u : MvPolynomial (Fin m) K,
          u ∈ boxSpace (fun j : Fin m => e1 j.succ - 2) →
          liftX u ∈ boxSpace (fun j : Fin (m + 1) => e1 j - 2) := by
        intro u hu
        rw [mem_boxSpace_finSuccEquiv]
        simp only [liftX, AlgEquiv.apply_symm_apply, Polynomial.coeff_monomial]
        refine ⟨fun r => ?_, fun r hr => ?_⟩
        · split_ifs
          · exact hu
          · exact Submodule.zero_mem _
        · have hne_r : e1 0 - 2 ≠ r := by omega
          simp [hne_r]
      have hreduce_deg : ∀ (P : MvPolynomial (Fin (m + 1)) K),
          P ∈ boxSpace (fun j => e1 j - 1) →
          (MvPolynomial.finSuccEquiv K m P).coeff (e1 0 - 1) ∈
            prodIdeal (fun i : Fin k => a1 i.castSucc ∘ Fin.succ) 0 (fun j => e1 j.succ - 1) →
          ∃ u : Fin k → MvPolynomial (Fin (m + 1)) K,
            (∀ i a₀ b₀, u i * prodPoly a₀ b₀ ∈ boxSpace (fun j => e1 j - 1)) ∧
            (∀ i, u i * prodPoly (a1 i.castSucc) (b' i.castSucc) ∈
              prodIdeal (a1 ∘ Fin.castSucc) (b' ∘ Fin.castSucc) (fun j => e1 j - 1)) ∧
            (MvPolynomial.finSuccEquiv K m
              (P - ∑ i : Fin k, u i * prodPoly (a1 i.castSucc) (b' i.castSucc))).coeff
                (e1 0 - 1) = 0 := by
        intro P _ hPlead
        by_cases he2s : ∀ j : Fin m, 1 ≤ e1 j.succ - 1
        · have hall2 : ∀ j : Fin (m + 1), 2 ≤ e1 j := fun j =>
            Fin.cases he10_ge2 (fun j' => by have := he2s j'; omega) j
          rcases (mem_prodIdeal_iff he2s).mp hPlead with ⟨w, hw_box, hw_eq⟩
          have hw_box2 : ∀ i, w i ∈ boxSpace (fun j : Fin m => e1 j.succ - 2) := fun i =>
            boxSpace_mono (fun j => by omega) (hw_box i)
          refine ⟨fun i => liftX (w i),
            fun i a₀ b₀ => boxSpace_mono (fun j => by have := hall2 j; omega)
              (mul_mem_boxSpace (hliftX_box (w i) (hw_box2 i)) (prodPoly_mem_boxSpace _ _)),
            fun i => ?_, ?_⟩
          · have he1_sub : ∀ j : Fin (m + 1), 1 ≤ e1 j - 1 := fun j => by
              have := hall2 j; omega
            refine (mem_prodIdeal_iff he1_sub).mpr
              ⟨fun r => if r = i then liftX (w i) else 0, fun r => by
                dsimp only; split_ifs
                · exact boxSpace_mono (fun j => by omega) (hliftX_box (w i) (hw_box2 i))
                · exact Submodule.zero_mem _, by simp⟩
          · rw [map_sub, Polynomial.coeff_sub, map_sum, Polynomial.finsetSum_coeff, hw_eq]
            have hterm : ∀ i : Fin k,
                (MvPolynomial.finSuccEquiv K m
                  (liftX (w i) * prodPoly (a1 i.castSucc) (b' i.castSucc))).coeff (e1 0 - 1) =
                w i * prodPoly (a1 i.castSucc ∘ Fin.succ) 0 := by
              intro i
              have hsub : ∀ j : Fin (m + 1), 1 ≤ e1 j - 1 := fun j => by
                have := hall2 j; omega
              have hcoeff := finSuccEquiv_coeff_mul_prodPoly (e := fun j => e1 j - 1) hsub
                (boxSpace_mono (fun j => by omega) (hliftX_box (w i) (hw_box2 i)))
                (a1 i.castSucc) (b' i.castSucc)
              simpa [liftX, show e1 0 - 1 - 1 = e1 0 - 2 by omega] using hcoeff
            simp only [hterm, Pi.zero_apply, sub_self]
        · have hbot : prodIdeal (fun i : Fin k => a1 i.castSucc ∘ Fin.succ) 0
              (fun j => e1 j.succ - 1) = ⊥ := by simp [prodIdeal, he2s]
          rw [hbot, Submodule.mem_bot] at hPlead
          refine ⟨fun _ => 0, fun _ _ _ => by simp, fun _ => by simp, by simpa using hPlead⟩
      obtain ⟨ug, hug_mul_box, hug_ideal, hg2_lead⟩ := hreduce_deg g1 hg1 hc_mem
      let g2 : MvPolynomial (Fin (m + 1)) K :=
        g1 - ∑ i : Fin k, ug i * prodPoly (a1 i.castSucc) (b' i.castSucc)
      let h2 : Fin k → MvPolynomial (Fin (m + 1)) K :=
        fun i => h i - ug i * prodPoly (a1 (Fin.last k)) (b' (Fin.last k))
      have hg2_box : g2 ∈ boxSpace (fun j => e1 j - 1) :=
        Submodule.sub_mem _ hg1 (Submodule.sum_mem _ fun i _ => hug_mul_box i _ _)
      have hh2_box : ∀ i, h2 i ∈ boxSpace (fun j => e1 j - 1) := fun i =>
        Submodule.sub_mem _ (hh_box i) (hug_mul_box i _ _)
      have h2_eq : g2 * prodPoly (a1 (Fin.last k)) (b' (Fin.last k)) =
          ∑ i : Fin k, h2 i * prodPoly (a1 i.castSucc) (b' i.castSucc) := by
        dsimp only [g2, h2]
        rw [sub_mul, hsum_eq, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Function.comp_apply]
        ring
      have hsyz : ∀ (r : ℕ), r ≤ k →
          ∀ (f : Fin k → MvPolynomial (Fin (m + 1)) K),
            (∀ i, f i ∈ boxSpace (fun j => e1 j - 1)) →
            (∀ i : Fin k, r ≤ i.1 → (MvPolynomial.finSuccEquiv K m (f i)).coeff (e1 0 - 1) = 0) →
            (MvPolynomial.finSuccEquiv K m
              (∑ i : Fin k, f i * prodPoly (a1 i.castSucc) (b' i.castSucc))).coeff (e1 0) = 0 →
            ∃ f' : Fin k → MvPolynomial (Fin (m + 1)) K,
              (∀ i, f' i ∈ boxSpace (fun j => e1 j - 1)) ∧
              (∀ i, (MvPolynomial.finSuccEquiv K m (f' i)).coeff (e1 0 - 1) = 0) ∧
              ∑ i : Fin k, f' i * prodPoly (a1 i.castSucc) (b' i.castSucc) =
                ∑ i : Fin k, f i * prodPoly (a1 i.castSucc) (b' i.castSucc) := by
        intro r
        induction r with
        | zero =>
          intro _ f hf hzero _
          exact ⟨f, hf, fun i => hzero i (Nat.zero_le _), rfl⟩
        | succ r ih_r =>
          intro hrk f hf hzero hsum0
          let ir : Fin k := ⟨r, hrk⟩
          have hlead_sum :
              ∑ i : Fin k, (MvPolynomial.finSuccEquiv K m (f i)).coeff (e1 0 - 1) *
                prodPoly (a1 i.castSucc ∘ Fin.succ) 0 = 0 := by
            rw [map_sum, Polynomial.finsetSum_coeff] at hsum0
            rw [← hsum0]
            exact Finset.sum_congr rfl fun i _ =>
              (finSuccEquiv_coeff_mul_prodPoly he1 (hf i) _ _).symm
          let a_r : Fin (r + 1) → Fin m → K := fun j => a1 ⟨j.1, by omega⟩ ∘ Fin.succ
          have ha_r : ∀ j : Fin m, Function.Injective (fun i : Fin (r + 1) => a_r i j) :=
            fun j i₁ i₂ h => Fin.ext (by have := congrArg Fin.val (ha1 j.succ h); simpa using this)
          have hlead_ir_mul :
              (MvPolynomial.finSuccEquiv K m (f ir)).coeff (e1 0 - 1) *
                  prodPoly (a_r (Fin.last r)) 0 ∈
                prodIdeal (a_r ∘ Fin.castSucc) 0 (e1 ∘ Fin.succ) := by
            have hneg :
                (MvPolynomial.finSuccEquiv K m (f ir)).coeff (e1 0 - 1) *
                    prodPoly (a_r (Fin.last r)) 0 =
                  ∑ j : Fin r, (-(MvPolynomial.finSuccEquiv K m (f ⟨j.1, by omega⟩)).coeff (e1 0 - 1)) *
                    prodPoly (a_r j.castSucc) 0 := by
              have hsplit :
                  ∑ i : Fin k, (MvPolynomial.finSuccEquiv K m (f i)).coeff (e1 0 - 1) *
                    prodPoly (a1 i.castSucc ∘ Fin.succ) 0 =
                  (∑ j : Fin r, (MvPolynomial.finSuccEquiv K m (f ⟨j.1, by omega⟩)).coeff (e1 0 - 1) *
                    prodPoly (a_r j.castSucc) 0) +
                  (MvPolynomial.finSuccEquiv K m (f ir)).coeff (e1 0 - 1) *
                    prodPoly (a_r (Fin.last r)) 0 := by
                have hsum_sub :
                    ∑ i : Fin k, (MvPolynomial.finSuccEquiv K m (f i)).coeff (e1 0 - 1) *
                      prodPoly (a1 i.castSucc ∘ Fin.succ) 0 =
                    ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.1 < r + 1),
                      (MvPolynomial.finSuccEquiv K m (f i)).coeff (e1 0 - 1) *
                        prodPoly (a1 i.castSucc ∘ Fin.succ) 0 := by
                  symm
                  refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hnot => ?_
                  have hge : r + 1 ≤ i.1 := by
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
                    exact hnot
                  rw [hzero i hge, zero_mul]
                rw [hsum_sub]
                have hbij :
                    ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.1 < r + 1),
                      (MvPolynomial.finSuccEquiv K m (f i)).coeff (e1 0 - 1) *
                        prodPoly (a1 i.castSucc ∘ Fin.succ) 0 =
                    ∑ j : Fin (r + 1),
                      (MvPolynomial.finSuccEquiv K m (f ⟨j.1, by omega⟩)).coeff (e1 0 - 1) *
                        prodPoly (a_r j) 0 := by
                  symm
                  refine Finset.sum_nbij (fun j : Fin (r + 1) => (⟨j.1, by omega⟩ : Fin k))
                    (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
                    (fun j₁ _ j₂ _ h => Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
                    (fun i hi => ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
                    (fun j _ => rfl)
                rw [hbij, Fin.sum_univ_castSucc]
                rfl
              rw [hsplit] at hlead_sum
              simp only [neg_mul, Finset.sum_neg_distrib]
              exact eq_neg_of_add_eq_zero_right hlead_sum
            rw [hneg]
            refine (mem_prodIdeal_iff he1_s).mpr
              ⟨fun j => -((MvPolynomial.finSuccEquiv K m (f ⟨j.1, by omega⟩)).coeff (e1 0 - 1)),
                fun j => Submodule.neg_mem _
                  ((mem_boxSpace_finSuccEquiv.mp (hf ⟨j.1, by omega⟩)).1 (e1 0 - 1)),
                rfl⟩
          have hlead_ir_mem :
              (MvPolynomial.finSuccEquiv K m (f ir)).coeff (e1 0 - 1) ∈
                prodIdeal (a_r ∘ Fin.castSucc) 0 (fun j => e1 j.succ - 1) :=
            hlead r (by omega) a_r ha_r (e1 ∘ Fin.succ) (nearEqual_succ hne1) he1_s _
              ((mem_boxSpace_finSuccEquiv.mp (hf ir)).1 (e1 0 - 1)) hlead_ir_mul
          by_cases he2s : ∀ j : Fin m, 1 ≤ e1 j.succ - 1
          · have hall2 : ∀ j : Fin (m + 1), 2 ≤ e1 j := fun j =>
              Fin.cases he10_ge2 (fun j' => by have := he2s j'; omega) j
            rcases (mem_prodIdeal_iff he2s).mp hlead_ir_mem with ⟨w, hw_box, hw_eq⟩
            have hw_box2 : ∀ j : Fin r, w j ∈ boxSpace (fun l : Fin m => e1 l.succ - 2) :=
              fun j => boxSpace_mono (fun l => by omega) (hw_box j)
            let f1 : Fin k → MvPolynomial (Fin (m + 1)) K := fun i =>
              if hlt : i.1 < r then
                f i + liftX (w ⟨i.1, hlt⟩) * prodPoly (a1 ir.castSucc) (b' ir.castSucc)
              else if i = ir then
                f ir - ∑ j : Fin r, liftX (w j) * prodPoly (a1 ⟨j.1, by omega⟩) (b' ⟨j.1, by omega⟩)
              else f i
            have hf1_box : ∀ i, f1 i ∈ boxSpace (fun j => e1 j - 1) := by
              intro i
              dsimp only [f1]
              split_ifs with hlt heq
              · exact Submodule.add_mem _ (hf i)
                  (boxSpace_mono (fun j => by have := hall2 j; omega)
                    (mul_mem_boxSpace (hliftX_box _ (hw_box2 _)) (prodPoly_mem_boxSpace _ _)))
              · refine Submodule.sub_mem _ (hf ir) (Submodule.sum_mem _ fun j _ => ?_)
                exact boxSpace_mono (fun l => by have := hall2 l; omega)
                  (mul_mem_boxSpace (hliftX_box _ (hw_box2 j)) (prodPoly_mem_boxSpace _ _))
              · exact hf i
            have hf1_sum :
                ∑ i : Fin k, f1 i * prodPoly (a1 i.castSucc) (b' i.castSucc) =
                  ∑ i : Fin k, f i * prodPoly (a1 i.castSucc) (b' i.castSucc) := by
              have hdiff :
                  ∑ i : Fin k, (f1 i - f i) * prodPoly (a1 i.castSucc) (b' i.castSucc) = 0 := by
                have hsplit_r :
                    ∑ i : Fin k, (f1 i - f i) * prodPoly (a1 i.castSucc) (b' i.castSucc) =
                    (∑ j : Fin r, liftX (w j) * prodPoly (a1 ir.castSucc) (b' ir.castSucc) *
                      prodPoly (a1 ⟨j.1, by omega⟩) (b' ⟨j.1, by omega⟩)) +
                    (-(∑ j : Fin r, liftX (w j) * prodPoly (a1 ⟨j.1, by omega⟩) (b' ⟨j.1, by omega⟩))) *
                      prodPoly (a1 ir.castSucc) (b' ir.castSucc) := by
                  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ ir)]
                  congr 1
                  · have hsub :
                        ∑ i ∈ Finset.univ.erase ir,
                          (f1 i - f i) * prodPoly (a1 i.castSucc) (b' i.castSucc) =
                        ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.1 < r),
                          (f1 i - f i) * prodPoly (a1 i.castSucc) (b' i.castSucc) := by
                      symm
                      refine Finset.sum_subset (fun i hi => Finset.mem_erase.mpr
                        ⟨fun h => by have := (Finset.mem_filter.mp hi).2; subst h; simp [ir] at this,
                          Finset.mem_univ i⟩) fun i hi hnot => ?_
                      have hne_ir : i ≠ ir := (Finset.mem_erase.mp hi).1
                      have hnlt : ¬ i.1 < r := by simpa [Finset.mem_filter] using hnot
                      simp [f1, hnlt, hne_ir]
                    rw [hsub]
                    symm
                    refine Finset.sum_nbij (fun j : Fin r => (⟨j.1, by omega⟩ : Fin k))
                      (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
                      (fun j₁ _ j₂ _ h => Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
                      (fun i hi => ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
                      (fun j _ => by simp [f1, j.isLt])
                  · have hlt_ir : ¬ ir.1 < r := by simp [ir]
                    simp [f1, hlt_ir]
                rw [hsplit_r, neg_mul, Finset.sum_mul, add_neg_eq_zero]
                refine Finset.sum_congr rfl fun j _ => ?_
                ring
              have hsub_eq :
                  (∑ i : Fin k, f1 i * prodPoly (a1 i.castSucc) (b' i.castSucc)) -
                    (∑ i : Fin k, f i * prodPoly (a1 i.castSucc) (b' i.castSucc)) = 0 := by
                rw [← Finset.sum_sub_distrib]
                simpa only [sub_mul] using hdiff
              exact sub_eq_zero.mp hsub_eq
            have hf1_zero : ∀ i : Fin k, r ≤ i.1 →
                (MvPolynomial.finSuccEquiv K m (f1 i)).coeff (e1 0 - 1) = 0 := by
              intro i hi
              by_cases hir : i = ir
              · subst hir
                have hnlt : ¬ ir.1 < r := by simp [ir]
                simp only [f1, hnlt, ↓reduceDIte, ↓reduceIte, map_sub, Polynomial.coeff_sub,
                  map_sum, Polynomial.finsetSum_coeff, hw_eq]
                have hsub1 : ∀ l : Fin (m + 1), 1 ≤ e1 l - 1 := fun l => by
                  have := hall2 l; omega
                have hterm : ∀ j : Fin r,
                    (MvPolynomial.finSuccEquiv K m
                      (liftX (w j) * prodPoly (a1 ⟨j.1, by omega⟩) (b' ⟨j.1, by omega⟩))).coeff
                        (e1 0 - 1) =
                    w j * prodPoly (a_r j.castSucc) 0 := by
                  intro j
                  have hc := finSuccEquiv_coeff_mul_prodPoly (e := fun l => e1 l - 1) hsub1
                    (boxSpace_mono (fun l => by omega) (hliftX_box (w j) (hw_box2 j)))
                    (a1 ⟨j.1, by omega⟩) (b' ⟨j.1, by omega⟩)
                  simpa [liftX, a_r, show e1 0 - 1 - 1 = e1 0 - 2 by omega] using hc
                simp only [hterm, Function.comp_apply, Pi.zero_apply, sub_self]
              · have hnlt : ¬ i.1 < r := by omega
                have hge : r + 1 ≤ i.1 := by
                  have : i.1 ≠ r := fun h => hir (Fin.ext h)
                  omega
                simp only [f1, hnlt, hir, ↓reduceDIte, ↓reduceIte]
                exact hzero i hge
            obtain ⟨f', hf'box, hf'zero, hf'sum⟩ :=
              ih_r (by omega) f1 hf1_box hf1_zero (by rw [hf1_sum]; exact hsum0)
            exact ⟨f', hf'box, hf'zero, hf'sum.trans hf1_sum⟩
          · have hbot : prodIdeal (a_r ∘ Fin.castSucc) 0 (fun j => e1 j.succ - 1) = ⊥ := by
              simp [prodIdeal, he2s]
            rw [hbot, Submodule.mem_bot] at hlead_ir_mem
            have hzero' : ∀ i : Fin k, r ≤ i.1 →
                (MvPolynomial.finSuccEquiv K m (f i)).coeff (e1 0 - 1) = 0 := by
              intro i hi
              by_cases hir : i = ir
              · subst hir; exact hlead_ir_mem
              · exact hzero i (by have : i.1 ≠ r := fun h => hir (Fin.ext h); omega)
            exact ih_r (by omega) f hf hzero' hsum0
      have hg2_mul_coeff :
          (MvPolynomial.finSuccEquiv K m
            (∑ i : Fin k, h2 i * prodPoly (a1 i.castSucc) (b' i.castSucc))).coeff (e1 0) = 0 := by
        rw [← h2_eq, finSuccEquiv_coeff_mul_prodPoly he1 hg2_box, hg2_lead, zero_mul]
      obtain ⟨h3, hh3_box, hh3_lead, hh3_sum⟩ :=
        hsyz k le_rfl h2 hh2_box (fun i hi => by omega) hg2_mul_coeff
      let e2 : Fin (m + 1) → ℕ := Function.update e1 0 (e1 0 - 1)
      have hne2 : NearEqual e2 := by
        intro j₁ j₂
        by_cases h1 : j₁ = 0 <;> by_cases h2 : j₂ = 0
        · subst h1; subst h2; omega
        · subst h1
          simp only [e2, Function.update_self, Function.update_of_ne h2]
          have := hne1 0 j₂; omega
        · subst h2
          simp only [e2, Function.update_of_ne h1, Function.update_self]
          have := he1_max j₁; omega
        · simp only [e2, Function.update_of_ne h1, Function.update_of_ne h2]
          exact hne1 j₁ j₂
      have he2 : ∀ j : Fin (m + 1), 1 ≤ e2 j := fun j => by
        by_cases hj : j = 0
        · subst hj; simp [e2]; omega
        · simp [e2, hj, he1 j]
      have hsum2 : ∑ j : Fin (m + 1), e2 j ≤ s := by
        have htot : (∑ j : Fin (m + 1), e2 j) + 1 = ∑ j : Fin (m + 1), e1 j := by
          rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
          have htail : ∑ j : Fin m, e2 j.succ = ∑ j : Fin m, e1 j.succ :=
            Finset.sum_congr rfl fun j _ => Function.update_of_ne (Fin.succ_ne_zero j) _ _
          rw [htail]
          simp only [e2, Function.update_self]
          omega
        omega
      have hdrop : ∀ F : MvPolynomial (Fin (m + 1)) K,
          F ∈ boxSpace (fun j => e1 j - 1) →
          (MvPolynomial.finSuccEquiv K m F).coeff (e1 0 - 1) = 0 →
          F ∈ boxSpace (fun j => e2 j - 1) := by
        intro F hF hlead0
        rw [mem_boxSpace_finSuccEquiv] at hF ⊢
        refine ⟨fun r => ?_, fun r hr => ?_⟩
        · have heq_s : (fun j : Fin m => e2 j.succ - 1) = (fun j : Fin m => e1 j.succ - 1) := by
            funext j; simp [e2, Fin.succ_ne_zero]
          change ((MvPolynomial.finSuccEquiv K m) F).coeff r ∈ boxSpace (fun j => e2 j.succ - 1)
          rw [heq_s]
          exact hF.1 r
        · simp only [e2, Function.update_self] at hr
          by_cases heq : r = e1 0 - 1
          · subst heq; exact hlead0
          · exact hF.2 r (by omega)
      have hg2_box2 : g2 ∈ boxSpace (fun j => e2 j - 1) := hdrop g2 hg2_box hg2_lead
      have hg2_mul2 : g2 * prodPoly (a1 (Fin.last k)) (b' (Fin.last k)) ∈
          prodIdeal (a1 ∘ Fin.castSucc) (b' ∘ Fin.castSucc) e2 := by
        rw [h2_eq, ← hh3_sum]
        exact (mem_prodIdeal_iff he2).mpr ⟨h3, fun i => hdrop (h3 i) (hh3_box i) (hh3_lead i), rfl⟩
      have hg2_mem : g2 ∈ prodIdeal (a1 ∘ Fin.castSucc) (b' ∘ Fin.castSucc)
          (fun j => e2 j - 1) :=
        ih_s a1 ha1 b' e2 hne2 he2 hsum2 g2 hg2_box2 hg2_mul2
      have hg2_mem1 : g2 ∈ prodIdeal (a1 ∘ Fin.castSucc) (b' ∘ Fin.castSucc)
          (fun j => e1 j - 1) :=
        prodIdeal_mono _ _ (fun j => by
          by_cases hj : j = 0
          · subst hj; simp [e2]
          · simp [e2, hj]) hg2_mem
      have hg1_eq : g1 = g2 + ∑ i : Fin k, ug i * prodPoly (a1 i.castSucc) (b' i.castSucc) := by
        dsimp only [g2]; ring
      rw [hg1_eq]
      exact Submodule.add_mem _ hg2_mem1 (Submodule.sum_mem _ fun i _ => hug_ideal i)

/-- General multidegree regularity `H(t)` for arbitrary `b : Fin (k + 1) → K` and `k < t`:
if `g ∈ boxSpace (e - 1)` and `g * f_k ∈ I_k(e)` with `NearEqual e` and `∀ j, 1 ≤ e j`,
then `g ∈ I_k(e - 1)`. -/
private theorem regular_general :
    ∀ (t : ℕ), 1 ≤ t →
      ∀ (k : ℕ), k < t →
      ∀ (a : Fin (k + 1) → Fin t → K), (∀ j, Function.Injective (fun i => a i j)) →
      ∀ (b : Fin (k + 1) → K),
      ∀ (e : Fin t → ℕ), NearEqual e → (∀ j, 1 ≤ e j) →
      ∀ (g : MvPolynomial (Fin t) K), g ∈ boxSpace (fun j => e j - 1) →
        g * prodPoly (a (Fin.last k)) (b (Fin.last k)) ∈
          prodIdeal (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) e →
        g ∈ prodIdeal (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) (fun j => e j - 1) := by
  intro t
  induction t with
  | zero => intro ht; omega
  | succ t ih =>
    intro _ k hkt a ha b e hne he g hg hmul
    cases t with
    | zero =>
      have hk0 : k = 0 := by omega
      subst hk0
      rw [prodIdeal_zero_eq_bot, Submodule.mem_bot] at hmul ⊢
      exact (mul_eq_zero.mp hmul).resolve_right (prodPoly_ne_zero le_rfl _ _)
    | succ t' =>
      exact regular_general_step (Nat.succ_pos t') (ih (Nat.succ_pos t')) hkt
        (∑ j, e j) a ha b e hne he le_rfl g hg hmul

/-! #### Part 1C: Finite-Difference Polynomial Dimension Count & the `t!` Bound -/

/-- Leading term of the backward difference `p(X) - p(X - 1)` for a polynomial over `ℤ`. -/
private lemma poly_diff_natDegree_leadingCoeff (p : Polynomial ℤ) (hp : 1 ≤ p.natDegree) :
    (p - p.comp (Polynomial.X - 1)).natDegree = p.natDegree - 1 ∧
    (p - p.comp (Polynomial.X - 1)).leadingCoeff = (p.natDegree : ℤ) * p.leadingCoeff := by
  set m : ℕ := p.natDegree
  have hp_sum : p = ∑ j ∈ Finset.range (m + 1), Polynomial.C (p.coeff j) * Polynomial.X ^ j :=
    Polynomial.as_sum_range_C_mul_X_pow p
  have hcomp_sum : p.comp (Polynomial.X - 1) =
      ∑ j ∈ Finset.range (m + 1), Polynomial.C (p.coeff j) * (Polynomial.X - 1) ^ j := by
    conv_lhs => rw [hp_sum]
    simp [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.pow_comp]
  have hdiff_sum : p - p.comp (Polynomial.X - 1) =
      ∑ j ∈ Finset.range (m + 1),
        Polynomial.C (p.coeff j) * (Polynomial.X ^ j - (Polynomial.X - 1) ^ j) := by
    rw [hcomp_sum]
    nth_rw 1 [hp_sum]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hpow_coeff : ∀ (j r : ℕ),
      ((Polynomial.X : Polynomial ℤ) ^ j - (Polynomial.X - 1) ^ j).coeff r =
        if r < j then -((-1 : ℤ) ^ (j - r) * (j.choose r : ℤ)) else 0 := by
    intro j r
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow]
    have hsub : ((Polynomial.X : Polynomial ℤ) - 1) ^ j =
        ∑ i ∈ Finset.range (j + 1),
          Polynomial.C ((-1 : ℤ) ^ (j - i) * (j.choose i : ℤ)) * Polynomial.X ^ i := by
      rw [sub_eq_add_neg, add_pow]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show (-1 : Polynomial ℤ) = Polynomial.C (-1 : ℤ) by simp, ← map_pow,
        ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul]
      ring
    rw [hsub, Polynomial.finsetSum_coeff]
    by_cases hr : r < j
    · have hne : r ≠ j := by omega
      simp only [hr, hne, ↓reduceIte, zero_sub]
      rw [Finset.sum_eq_single r]
      · rw [Polynomial.coeff_C_mul_X_pow]; simp
      · intro i _ hir; rw [Polynomial.coeff_C_mul_X_pow]; simp [Ne.symm hir]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
    · simp only [hr, ↓reduceIte]
      by_cases hreq : r = j
      · subst hreq
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single r]
        · rw [Polynomial.coeff_C_mul_X_pow]; simp
        · intro i _ hir; rw [Polynomial.coeff_C_mul_X_pow]; simp [Ne.symm hir]
        · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self r)))
      · simp only [hreq, ↓reduceIte, zero_sub, neg_eq_zero]
        refine Finset.sum_eq_zero fun i hi => ?_
        have := Finset.mem_range.mp hi
        rw [Polynomial.coeff_C_mul_X_pow]
        simp [show r ≠ i by omega]
  have hcoeff_high : ∀ r : ℕ, m - 1 < r → (p - p.comp (Polynomial.X - 1)).coeff r = 0 := by
    intro r hr
    rw [hdiff_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj_le : j ≤ m := by have := Finset.mem_range.mp hj; omega
    have hnot : ¬ r < j := by omega
    rw [Polynomial.coeff_C_mul, hpow_coeff]
    simp [hnot]
  have hcoeff_top : (p - p.comp (Polynomial.X - 1)).coeff (m - 1) = (m : ℤ) * p.leadingCoeff := by
    rw [hdiff_sum, Polynomial.finsetSum_coeff, Finset.sum_eq_single m]
    · have hlt : m - 1 < m := by omega
      rw [Polynomial.coeff_C_mul, hpow_coeff]
      simp only [hlt, ↓reduceIte, show m - (m - 1) = 1 by omega, pow_one,
        Nat.choose_symm_of_eq_add (by omega : m = (m - 1) + 1),
        Nat.choose_one_right, Polynomial.leadingCoeff]
      ring
    · intro j hj hjm
      have hj_le : j ≤ m - 1 := by have := Finset.mem_range.mp hj; omega
      have hnot : ¬ m - 1 < j := by omega
      rw [Polynomial.coeff_C_mul, hpow_coeff]
      simp [hnot]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self m)))
  have htop_ne : (p - p.comp (Polynomial.X - 1)).coeff (m - 1) ≠ 0 := by
    rw [hcoeff_top]
    have hp_ne : p ≠ 0 := fun h => by subst h; simp [m] at hp
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Polynomial.leadingCoeff_ne_zero.mpr hp_ne)
  have hdeg : (p - p.comp (Polynomial.X - 1)).natDegree = m - 1 := by
    apply le_antisymm
    · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hcoeff_high
    · exact Polynomial.le_natDegree_of_ne_zero htop_ne
  refine ⟨hdeg, ?_⟩
  rw [Polynomial.leadingCoeff, hdeg, hcoeff_top]

/-- Finite-difference recurrence evaluation: if `q 0 d = (d + 1)^t` and
`q (k + 1) d + q k (d - 1) = q k d` for `k < t`, `1 ≤ d`, then `q t d = t!` for all `d ≥ t`. -/
private lemma nat_diff_recurrence_eq_factorial {t : ℕ} (q : ℕ → ℕ → ℕ)
    (hq0 : ∀ d, q 0 d = (d + 1) ^ t)
    (hstep : ∀ k < t, ∀ d, 1 ≤ d → q (k + 1) d + q k (d - 1) = q k d) :
    ∀ d, t ≤ d → q t d = t.factorial := by
  let P : ℕ → Polynomial ℤ := fun k =>
    Nat.recOn k ((Polynomial.X + 1 : Polynomial ℤ) ^ t)
      (fun _ prev => prev - prev.comp (Polynomial.X - 1))
  have hP : ∀ k ≤ t,
      (∀ d, k ≤ d → (q k d : ℤ) = (P k).eval (d : ℤ)) ∧
      (P k).natDegree = t - k ∧
      (P k).leadingCoeff = (t.descFactorial k : ℤ) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hX1 : (Polynomial.X + 1 : Polynomial ℤ).Monic := Polynomial.monic_X_add_C 1
      refine ⟨fun d _ => by simp [P, hq0 d], ?_, ?_⟩
      · change ((Polynomial.X + 1 : Polynomial ℤ) ^ t).natDegree = t - 0
        rw [Nat.sub_zero, Polynomial.natDegree_pow,
          show (1 : Polynomial ℤ) = Polynomial.C 1 from (map_one _).symm,
          Polynomial.natDegree_X_add_C, mul_one]
      · change ((Polynomial.X + 1 : Polynomial ℤ) ^ t).leadingCoeff = (t.descFactorial 0 : ℤ)
        rw [Nat.descFactorial_zero, Nat.cast_one]
        exact (hX1.pow t).leadingCoeff
    | succ k ih =>
      intro hk
      obtain ⟨heval, hdeg, hlc⟩ := ih (by omega)
      have hdeg1 : 1 ≤ (P k).natDegree := by omega
      obtain ⟨hdeg', hlc'⟩ := poly_diff_natDegree_leadingCoeff (P k) hdeg1
      refine ⟨fun d hd => ?_, ?_, ?_⟩
      · have hs := hstep k (by omega) d (by omega)
        have hsZ : (q (k + 1) d : ℤ) = (q k d : ℤ) - (q k (d - 1) : ℤ) := by omega
        rw [hsZ, heval d (by omega), heval (d - 1) (by omega), Nat.cast_sub (by omega),
          Nat.cast_one]
        simp [P, Polynomial.eval_sub, Polynomial.eval_comp]
      · change (P k - (P k).comp (Polynomial.X - 1)).natDegree = t - (k + 1)
        rw [hdeg', hdeg]
        omega
      · change (P k - (P k).comp (Polynomial.X - 1)).leadingCoeff = (t.descFactorial (k + 1) : ℤ)
        rw [hlc', hdeg, hlc, Nat.descFactorial_succ]
        push_cast
        ring
  intro d hd
  obtain ⟨heval, hdeg, hlc⟩ := hP t le_rfl
  rw [Nat.sub_self] at hdeg
  rw [Nat.descFactorial_self] at hlc
  have hPt : P t = Polynomial.C (t.factorial : ℤ) := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
    congr 1
    rw [← hlc, Polynomial.leadingCoeff, hdeg]
  have hqd := heval d hd
  rw [hPt, Polynomial.eval_C] at hqd
  exact_mod_cast hqd

private lemma finrank_map_of_inj {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] {f : M →ₗ[K] N} (hf : Function.Injective f)
    (p : Submodule K M) :
    Module.finrank K (p.map f) = Module.finrank K p := by
  have heq : LinearMap.range (f.comp p.subtype) = p.map f := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  rw [← heq]
  exact (LinearEquiv.ofInjective (f.comp p.subtype) (hf.comp Subtype.val_injective)).finrank_eq.symm

/-- Dimension of the quotient `boxSpace (fun _ => d) / prodIdeal a b (fun _ => d)` equals `t!`
for every `d ≥ t`. -/
private theorem finrank_boxSpace_sub_prodIdeal {t : ℕ} (ht : 1 ≤ t)
    (a : Fin t → Fin t → K) (ha : ∀ j, Function.Injective (fun i => a i j))
    (b : Fin t → K) (d : ℕ) (hd : t ≤ d) :
    Module.finrank K (boxSpace (K := K) (fun _ : Fin t => d)) -
      Module.finrank K (prodIdeal a b (fun _ : Fin t => d)) = t.factorial := by
  let q : ℕ → ℕ → ℕ := fun k r =>
    if hkt : k ≤ t then
      Module.finrank K (boxSpace (K := K) (fun _ : Fin t => r)) -
        Module.finrank K (prodIdeal (fun i : Fin k => a ⟨i.1, by omega⟩)
          (fun i : Fin k => b ⟨i.1, by omega⟩) (fun _ : Fin t => r))
    else 0
  have hq0 : ∀ r, q 0 r = (r + 1) ^ t := by
    intro r
    simp only [q, Nat.zero_le, ↓reduceDIte]
    rw [prodIdeal_zero_eq_bot, finrank_bot, Nat.sub_zero, finrank_boxSpace]
    simp [Finset.prod_const]
  have hstep : ∀ k < t, ∀ r, 1 ≤ r → q (k + 1) r + q k (r - 1) = q k r := by
    intro k hkt r hr
    have hk_le : k ≤ t := by omega
    have hk1_le : k + 1 ≤ t := by omega
    simp only [q, hk_le, hk1_le, ↓reduceDIte]
    let ak1 : Fin (k + 1) → Fin t → K := fun i => a ⟨i.1, by omega⟩
    let bk1 : Fin (k + 1) → K := fun i => b ⟨i.1, by omega⟩
    have hak1 : ∀ j : Fin t, Function.Injective (fun i : Fin (k + 1) => ak1 i j) :=
      fun j i₁ i₂ h => Fin.ext (by have := congrArg Fin.val (ha j h); simpa using this)
    let ak : Fin k → Fin t → K := ak1 ∘ Fin.castSucc
    let bk : Fin k → K := bk1 ∘ Fin.castSucc
    let fk : MvPolynomial (Fin t) K := prodPoly (ak1 (Fin.last k)) (bk1 (Fin.last k))
    have hfk_ne : fk ≠ 0 := prodPoly_ne_zero ht _ _
    let mulFk : MvPolynomial (Fin t) K →ₗ[K] MvPolynomial (Fin t) K := LinearMap.mulRight K fk
    have hmulFk_inj : Function.Injective mulFk := fun x y h =>
      mul_right_cancel₀ hfk_ne h
    have he : ∀ _ : Fin t, 1 ≤ r := fun _ => hr
    have hsup : prodIdeal ak1 bk1 (fun _ => r) =
        prodIdeal ak bk (fun _ => r) ⊔ (boxSpace (fun _ => r - 1)).map mulFk :=
      prodIdeal_succ ak1 bk1 he
    have hinf : prodIdeal ak bk (fun _ => r) ⊓ (boxSpace (fun _ => r - 1)).map mulFk =
        (prodIdeal ak bk (fun _ => r - 1)).map mulFk := by
      apply le_antisymm
      · rintro _ ⟨hI, g, hg, rfl⟩
        have hg_mem : g ∈ prodIdeal ak bk (fun _ => r - 1) :=
          regular_general t ht k hkt ak1 hak1 bk1 (fun _ => r) (fun _ _ => by dsimp only; omega) he g hg hI
        exact ⟨g, hg_mem, rfl⟩
      · rintro _ ⟨g, hg, rfl⟩
        exact ⟨mul_prodPoly_mem_prodIdeal he hg _ _,
          ⟨g, prodIdeal_le_boxSpace _ _ _ hg, rfl⟩⟩
    have hdim_eq := Submodule.finrank_sup_add_finrank_inf_eq
      (prodIdeal ak bk (fun _ => r)) ((boxSpace (fun _ => r - 1)).map mulFk)
    rw [← hsup, hinf, finrank_map_of_inj hmulFk_inj,
      finrank_map_of_inj hmulFk_inj] at hdim_eq
    have hle1 : Module.finrank K (prodIdeal ak1 bk1 (fun _ => r)) ≤
        Module.finrank K (boxSpace (K := K) (fun _ : Fin t => r)) :=
      Submodule.finrank_mono (prodIdeal_le_boxSpace _ _ _)
    have hle2 : Module.finrank K (prodIdeal ak bk (fun _ => r)) ≤
        Module.finrank K (boxSpace (K := K) (fun _ : Fin t => r)) :=
      Submodule.finrank_mono (prodIdeal_le_boxSpace _ _ _)
    have hle3 : Module.finrank K (prodIdeal ak bk (fun _ => r - 1)) ≤
        Module.finrank K (boxSpace (K := K) (fun _ : Fin t => r - 1)) :=
      Submodule.finrank_mono (prodIdeal_le_boxSpace _ _ _)
    change (Module.finrank K (boxSpace (K := K) (fun _ : Fin t => r)) -
        Module.finrank K (prodIdeal ak1 bk1 (fun _ => r))) +
      (Module.finrank K (boxSpace (K := K) (fun _ : Fin t => r - 1)) -
        Module.finrank K (prodIdeal ak bk (fun _ => r - 1))) =
      Module.finrank K (boxSpace (K := K) (fun _ : Fin t => r)) -
        Module.finrank K (prodIdeal ak bk (fun _ => r))
    omega
  have hqt := nat_diff_recurrence_eq_factorial q hq0 hstep d hd
  simpa [q] using hqt

/-- **Kollár–Rónyai–Szabó / Alon–Rónyai–Szabó Algebraic Bound:**
Over any field `K`, for `t ≥ 1` and `a : Fin t → Fin t → K` injective in each column,
the system `∏ j, (x j - a i j) = b i` (`i : Fin t`) has at most `t!` solutions in `Fin t → K`. -/
theorem card_prod_sub_eq_le_factorial {t : ℕ} (ht : 1 ≤ t)
    (a : Fin t → Fin t → K) (ha : ∀ j, Function.Injective (fun i => a i j))
    (b : Fin t → K) (S : Finset (Fin t → K))
    (hS : ∀ x ∈ S, ∀ i : Fin t, ∏ j : Fin t, (x j - a i j) = b i) :
    S.card ≤ t.factorial := by
  classical
  let d : ℕ := max t S.card
  have hdt : t ≤ d := le_max_left _ _
  have hdS : S.card ≤ d := le_max_right _ _
  let V := boxSpace (K := K) (fun _ : Fin t => d)
  let I := prodIdeal a b (fun _ : Fin t => d)
  have hIV : I ≤ V := prodIdeal_le_boxSpace _ _ _
  let ev : V →ₗ[K] (↥S → K) :=
    { toFun := fun P x => MvPolynomial.eval x.1 P.1
      map_add' := fun P Q => by ext x; simp
      map_smul' := fun c P => by ext x; simp }
  let IV : Submodule K V := I.comap V.subtype
  have hIV_le_ker : IV ≤ LinearMap.ker ev := by
    rintro ⟨P, hP⟩ hPI
    ext ⟨x, hx⟩
    change MvPolynomial.eval x P = 0
    have hP_I : P ∈ I := hPI
    have he : ∀ _ : Fin t, 1 ≤ d := fun _ => by omega
    rcases (mem_prodIdeal_iff he).mp hP_I with ⟨h, _, rfl⟩
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_mul]
    have hfi0 : MvPolynomial.eval x (prodPoly (a i) (b i)) = 0 := by
      unfold prodPoly
      simp only [map_sub, map_prod, MvPolynomial.eval_X, MvPolynomial.eval_C]
      exact sub_eq_zero.mpr (hS x hx i)
    rw [hfi0, mul_zero]
  have hev_surj : Function.Surjective ev := by
    intro φ
    have hcoord : ∀ x ∈ S, ∀ y ∈ S.erase x, ∃ j : Fin t, x j ≠ y j := by
      intro x _ y hy
      have hne : x ≠ y := (Finset.mem_erase.mp hy).1.symm
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    have hdelta : ∀ x ∈ S, ∃ P : V, ∀ y ∈ S, MvPolynomial.eval y P.1 = if y = x then 1 else 0 := by
      intro x hx
      choose jfun hjfun using hcoord x hx
      let P : MvPolynomial (Fin t) K :=
        ∏ y ∈ (S.erase x).attach,
          MvPolynomial.C ((x (jfun y.1 y.2) - y.1 (jfun y.1 y.2))⁻¹) *
            (MvPolynomial.X (jfun y.1 y.2) - MvPolynomial.C (y.1 (jfun y.1 y.2)))
      have hP_box : P ∈ V := by
        have h := finset_prod_mem_boxSpace (K := K) (S.erase x).attach
          (fun y j => if j = jfun y.1 y.2 then 1 else 0)
          (fun y => MvPolynomial.C ((x (jfun y.1 y.2) - y.1 (jfun y.1 y.2))⁻¹) *
            (MvPolynomial.X (jfun y.1 y.2) - MvPolynomial.C (y.1 (jfun y.1 y.2))))
          (fun y _ => by
            rw [← MvPolynomial.smul_eq_C_mul]
            exact Submodule.smul_mem _ _ (X_sub_C_mem_boxSpace (by simp) _))
        refine boxSpace_mono (fun j => ?_) h
        calc ∑ y ∈ (S.erase x).attach, (if j = jfun y.1 y.2 then 1 else 0)
            ≤ ∑ _y ∈ (S.erase x).attach, 1 := Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
          _ = (S.erase x).card := by simp
          _ ≤ S.card := Finset.card_le_card (Finset.erase_subset _ _)
          _ ≤ d := hdS
      refine ⟨⟨P, hP_box⟩, fun y hy => ?_⟩
      simp only [P, map_prod, map_mul, MvPolynomial.eval_C, map_sub, MvPolynomial.eval_X]
      by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte]
        refine Finset.prod_eq_one fun z _ => ?_
        exact inv_mul_cancel₀ (sub_ne_zero.mpr (hjfun z.1 z.2))
      · simp only [hyx, ↓reduceIte]
        have hy_er : y ∈ S.erase x := Finset.mem_erase.mpr ⟨hyx, hy⟩
        refine Finset.prod_eq_zero (Finset.mem_attach _ ⟨y, hy_er⟩) ?_
        simp
    choose δ hδ using fun x : ↥S => hdelta x.1 x.2
    refine ⟨∑ x : ↥S, φ x • δ x, ?_⟩
    ext y
    simp only [ev, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single y]
    · rw [hδ y y.1 y.2]; simp
    · intro x _ hxy
      have hne : y.1 ≠ x.1 := fun h => hxy (Subtype.ext h.symm)
      rw [hδ x y.1 y.2]; simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hrange : LinearMap.range ev = ⊤ := LinearMap.range_eq_top.mpr hev_surj
  have hrn := LinearMap.finrank_range_add_finrank_ker ev
  rw [hrange, finrank_top, Module.finrank_pi, Fintype.card_coe] at hrn
  have hIV_dim : Module.finrank K IV = Module.finrank K I := by
    have hmap : IV.map V.subtype = I := Submodule.map_comap_eq_self (by simpa using hIV)
    rw [← hmap, finrank_map_of_inj Subtype.val_injective]
  have hker_ge : Module.finrank K I ≤ Module.finrank K (LinearMap.ker ev) := by
    rw [← hIV_dim]
    exact Submodule.finrank_mono hIV_le_ker
  have hdiff := finrank_boxSpace_sub_prodIdeal (K := K) ht a ha b d hdt
  dsimp only [V, I] at hrn hker_ge
  omega

end AlgebraicBound

/-! ### Part 2: Finite-Field Norm Equations over `GaloisField p t` -/

/-- **Alon–Rónyai–Szabó Norm-Equation Bound:**
For a prime `p`, `t ≥ 1`, pairwise distinct `d : Fin t → GaloisField p t`, and any
`c : Fin t → ZMod p`, the system `Algebra.norm (ZMod p) (Z + d i) = c i` (`i : Fin t`)
has at most `t!` solutions `Z ∈ GaloisField p t`. -/
theorem card_norm_eq_solutions_le {p t : ℕ} [Fact p.Prime] (ht : 1 ≤ t)
    (d : Fin t → GaloisField p t) (hd : Function.Injective d)
    (c : Fin t → ZMod p) (S : Finset (GaloisField p t))
    (hS : ∀ Z ∈ S, ∀ i : Fin t, Algebra.norm (ZMod p) (Z + d i) = c i) :
    S.card ≤ t.factorial := by
  classical
  have ht0 : t ≠ 0 := by omega
  have hfinrank : Module.finrank (ZMod p) (GaloisField p t) = t := GaloisField.finrank p ht0
  have hcardK : Nat.card (ZMod p) = p := Nat.card_zmod p
  let φ : GaloisField p t → (Fin t → GaloisField p t) := fun Z j => Z ^ (p ^ (j : ℕ))
  have hφ_inj : Function.Injective φ := by
    intro Z₁ Z₂ h
    have h0 := congrFun h ⟨0, ht⟩
    simpa [φ] using h0
  let a : Fin t → Fin t → GaloisField p t := fun i j => -((d i) ^ (p ^ (j : ℕ)))
  have hpow_inj : ∀ n : ℕ, Function.Injective (fun x : GaloisField p t => x ^ (p ^ n)) := by
    intro n x y hxy
    dsimp only at hxy
    have hsub : (x - y) ^ (p ^ n) = 0 := by
      have hadd := add_pow_char_pow (R := GaloisField p t) (p := p) (n := n) (x := x - y) (y := y)
      rw [sub_add_cancel] at hadd
      rw [hxy] at hadd
      exact add_right_cancel (hadd.symm.trans (zero_add _).symm)
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
  have ha_inj : ∀ j : Fin t, Function.Injective (fun i => a i j) := by
    intro j i₁ i₂ h
    exact hd (hpow_inj j.1 (neg_inj.mp h))
  let b : Fin t → GaloisField p t := fun i => algebraMap (ZMod p) (GaloisField p t) (c i)
  have hS_img : ∀ x ∈ S.image φ, ∀ i : Fin t, ∏ j : Fin t, (x j - a i j) = b i := by
    intro x hx i
    rcases Finset.mem_image.mp hx with ⟨Z, hZS, rfl⟩
    have hnorm := FiniteField.algebraMap_norm_eq_prod_pow (K := ZMod p) (L := GaloisField p t) (Z + d i)
    rw [hS Z hZS i, hfinrank, hcardK, Finset.prod_range] at hnorm
    dsimp only [b]
    rw [hnorm]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [φ, a, sub_neg_eq_add]
    exact (add_pow_char_pow (R := GaloisField p t) (p := p) (n := j.1) (x := Z) (y := d i)).symm
  rw [← Finset.card_image_of_injective S hφ_inj]
  exact card_prod_sub_eq_le_factorial ht a ha_inj b (S.image φ) hS_img

/-! ### Part 3: Projective Norm Graphs `PG(p, q)` (Alon–Rónyai–Szabó 1999) -/

/-- Vertex type `GaloisField p (q - 1) × (ZMod p)ˣ` of the projective norm graph `PG(p, q)`. -/
abbrev PGVert (p q : ℕ) [Fact p.Prime] := GaloisField p (q - 1) × (ZMod p)ˣ

/-- The Alon–Rónyai–Szabó projective norm graph `PG(p, q)`:
distinct vertices `(X, a)` and `(Y, b)` are adjacent iff `N(X + Y) = a * b`. -/
noncomputable def projectiveNormGraph (p q : ℕ) [Fact p.Prime] : SimpleGraph (PGVert p q) where
  Adj u v := u ≠ v ∧ Algebra.norm (ZMod p) (u.1 + v.1) = (u.2 : ZMod p) * (v.2 : ZMod p)
  symm := ⟨fun _ _ ⟨hne, heq⟩ => ⟨hne.symm, by rw [add_comm, mul_comm]; exact heq⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Number of vertices of `PG(p, q)` is `p^(q - 1) * (p - 1)`. -/
theorem projectiveNormGraph_card_vert (p q : ℕ) [Fact p.Prime] [Fintype (GaloisField p (q - 1))]
    (hq : 2 ≤ q) :
    Fintype.card (PGVert p q) = p ^ (q - 1) * (p - 1) := by
  have hq0 : q - 1 ≠ 0 := by omega
  have hK : Fintype.card (GaloisField p (q - 1)) = p ^ (q - 1) := by
    rw [Fintype.card_eq_nat_card]
    exact GaloisField.card p (q - 1) hq0
  have hU : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]
  rw [Fintype.card_prod, hK, hU]

/-- Every vertex of `PG(p, q)` has degree at least `p^(q - 1) - 2`. -/
theorem projectiveNormGraph_degree_ge (p q : ℕ) [Fact p.Prime] [Fintype (GaloisField p (q - 1))]
    (hq : 2 ≤ q) [DecidableRel (projectiveNormGraph p q).Adj] (u : PGVert p q) :
    p ^ (q - 1) - 2 ≤ (projectiveNormGraph p q).degree u := by
  classical
  have hq0 : q - 1 ≠ 0 := by omega
  have hK : Fintype.card (GaloisField p (q - 1)) = p ^ (q - 1) := by
    rw [Fintype.card_eq_nat_card]
    exact GaloisField.card p (q - 1) hq0
  let S : Finset (GaloisField p (q - 1)) := (Finset.univ.erase (-u.1)).erase u.1
  have hS_card : p ^ (q - 1) - 2 ≤ S.card := by
    have h1 : (Finset.univ.erase (-u.1)).card = p ^ (q - 1) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hK]
    have h2 : (Finset.univ.erase (-u.1)).card - 1 ≤ S.card := by
      dsimp only [S]
      by_cases hmem : u.1 ∈ Finset.univ.erase (-u.1)
      · rw [Finset.card_erase_of_mem hmem]
      · rw [Finset.erase_eq_of_notMem hmem]; omega
    omega
  let mkNbr : ↥S → PGVert p q := fun Y =>
    have hne0 : u.1 + Y.1 ≠ 0 := by
      intro h
      have hY : Y.1 = -u.1 := eq_neg_of_add_eq_zero_right h
      exact (Finset.mem_erase.mp (Finset.mem_erase.mp Y.2).2).1 hY
    have hnorm_ne : Algebra.norm (ZMod p) (u.1 + Y.1) ≠ 0 :=
      (Algebra.norm_ne_zero_iff (R := ZMod p)).mpr hne0
    (Y.1, u.2⁻¹ * Units.mk0 (Algebra.norm (ZMod p) (u.1 + Y.1)) hnorm_ne)
  have hmk_inj : Function.Injective mkNbr := fun Y₁ Y₂ h =>
    Subtype.ext (congrArg Prod.fst h)
  have hmk_mem : ∀ Y : ↥S, mkNbr Y ∈ (projectiveNormGraph p q).neighborFinset u := by
    intro Y
    rw [SimpleGraph.mem_neighborFinset]
    refine ⟨?_, ?_⟩
    · intro heq
      have hY : Y.1 = u.1 := (congrArg Prod.fst heq).symm
      exact (Finset.mem_erase.mp Y.2).1 hY
    · simp only [mkNbr, Units.val_mul, Units.val_mk0, ← mul_assoc, Units.mul_inv, one_mul]
  calc p ^ (q - 1) - 2
      ≤ S.card := hS_card
    _ = (Finset.univ.image mkNbr).card := by
          rw [Finset.card_image_of_injective _ hmk_inj, Finset.card_univ, Fintype.card_coe]
    _ ≤ ((projectiveNormGraph p q).neighborFinset u).card :=
          Finset.card_le_card (Finset.image_subset_iff.mpr fun Y _ => hmk_mem Y)
    _ = (projectiveNormGraph p q).degree u := rfl

/-- Edge-count lower bound for `PG(p, q)` via the handshaking lemma. -/
theorem projectiveNormGraph_twice_card_edges_ge (p q : ℕ) [Fact p.Prime]
    [Fintype (GaloisField p (q - 1))] (hq : 2 ≤ q)
    [DecidableRel (projectiveNormGraph p q).Adj] :
    p ^ (q - 1) * (p - 1) * (p ^ (q - 1) - 2) ≤
      2 * (projectiveNormGraph p q).edgeFinset.card := by
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
  calc p ^ (q - 1) * (p - 1) * (p ^ (q - 1) - 2)
      = Fintype.card (PGVert p q) * (p ^ (q - 1) - 2) := by
          rw [projectiveNormGraph_card_vert p q hq]
    _ = ∑ _u : PGVert p q, (p ^ (q - 1) - 2) := by simp [Finset.sum_const]
    _ ≤ ∑ u : PGVert p q, (projectiveNormGraph p q).degree u :=
          Finset.sum_le_sum fun u _ => projectiveNormGraph_degree_ge p q hq u

/-- The finite set of common neighbors of a vertex set `A` in a finite simple graph `G`. -/
noncomputable def commonNeighbors {V : Type*} [Fintype V] (G : SimpleGraph V) (A : Finset V) :
    Finset V := by
  classical exact Finset.univ.filter fun v : V => ∀ u ∈ A, G.Adj u v

lemma mem_commonNeighbors_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {A : Finset V} {v : V} :
    v ∈ commonNeighbors G A ↔ ∀ u ∈ A, G.Adj u v := by
  classical
  unfold commonNeighbors
  simp

/-- **Common-neighbor bound for `PG(p, q)`:**
Any `q` distinct vertices of `PG(p, q)` have at most `(q - 1)!` common neighbors. -/
theorem projectiveNormGraph_commonNeighbors_le (p q : ℕ) [Fact p.Prime]
    [Fintype (GaloisField p (q - 1))] (hq : 2 ≤ q)
    (A : Finset (PGVert p q)) (hA : A.card = q) :
    (commonNeighbors (projectiveNormGraph p q) A).card ≤ (q - 1).factorial := by
  classical
  let B : Finset (PGVert p q) := commonNeighbors (projectiveNormGraph p q) A
  change B.card ≤ (q - 1).factorial
  let eA : Fin q ≃ ↥A := (Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using hA)).symm
  let u : Fin q → PGVert p q := fun i => (eA i).1
  have hu_inj : Function.Injective u := fun i₁ i₂ h => eA.injective (Subtype.ext h)
  have hu_mem : ∀ i : Fin q, u i ∈ A := fun i => (eA i).2
  by_cases hXinj : Function.Injective (fun i : Fin q => (u i).1)
  · let t : ℕ := q - 1
    have ht : 1 ≤ t := by omega
    let lastIdx : Fin q := ⟨t, by omega⟩
    let castIdx : Fin t → Fin q := fun i => ⟨i.1, by omega⟩
    have hcast_ne_last : ∀ i : Fin t, castIdx i ≠ lastIdx := fun i h => by
      have := congrArg Fin.val h; simp [castIdx, lastIdx] at this; omega
    let ψ : PGVert p q → GaloisField p t := fun v => (v.1 + (u lastIdx).1)⁻¹
    have hv_ne : ∀ v ∈ B, v.1 + (u lastIdx).1 ≠ 0 := by
      intro v hv
      have hadj := (mem_commonNeighbors_iff.mp hv) (u lastIdx) (hu_mem lastIdx)
      have hnorm_ne : Algebra.norm (ZMod p) ((u lastIdx).1 + v.1) ≠ 0 := by
        rw [hadj.2]
        exact mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)
      rw [add_comm] at hnorm_ne
      exact (Algebra.norm_ne_zero_iff (R := ZMod p)).mp hnorm_ne
    have hψ_inj : Set.InjOn ψ B := by
      intro v₁ hv₁ v₂ hv₂ hψ
      have h1 : v₁.1 + (u lastIdx).1 = v₂.1 + (u lastIdx).1 := inv_inj.mp hψ
      have hfst : v₁.1 = v₂.1 := add_right_cancel h1
      have hadj₁ := (mem_commonNeighbors_iff.mp hv₁) (u lastIdx) (hu_mem lastIdx)
      have hadj₂ := (mem_commonNeighbors_iff.mp hv₂) (u lastIdx) (hu_mem lastIdx)
      have hmul : ((u lastIdx).2 : ZMod p) * (v₁.2 : ZMod p) =
          ((u lastIdx).2 : ZMod p) * (v₂.2 : ZMod p) := by
        rw [← hadj₁.2, ← hadj₂.2, hfst]
      have hsnd : v₁.2 = v₂.2 := Units.ext (mul_left_cancel₀ (Units.ne_zero _) hmul)
      exact Prod.ext hfst hsnd
    let d : Fin t → GaloisField p t := fun i => ((u (castIdx i)).1 - (u lastIdx).1)⁻¹
    have hd_inj : Function.Injective d := by
      intro i₁ i₂ h
      have h1 : (u (castIdx i₁)).1 - (u lastIdx).1 = (u (castIdx i₂)).1 - (u lastIdx).1 :=
        inv_inj.mp h
      have h2 := hXinj (sub_left_inj.mp h1)
      exact Fin.ext (by simpa [castIdx] using congrArg Fin.val h2)
    let c : Fin t → ZMod p := fun i =>
      ((u (castIdx i)).2 : ZMod p) * ((u lastIdx).2 : ZMod p)⁻¹ *
        (Algebra.norm (ZMod p) ((u (castIdx i)).1 - (u lastIdx).1))⁻¹
    have hsol : ∀ Z ∈ B.image ψ, ∀ i : Fin t, Algebra.norm (ZMod p) (Z + d i) = c i := by
      intro Z hZ i
      rcases Finset.mem_image.mp hZ with ⟨v, hvB, rfl⟩
      have hadj_i := (mem_commonNeighbors_iff.mp hvB) (u (castIdx i)) (hu_mem (castIdx i))
      have hadj_l := (mem_commonNeighbors_iff.mp hvB) (u lastIdx) (hu_mem lastIdx)
      have hΔ_ne : (u (castIdx i)).1 - (u lastIdx).1 ≠ 0 :=
        sub_ne_zero.mpr fun h => hcast_ne_last i (hXinj h)
      have hden_ne : v.1 + (u lastIdx).1 ≠ 0 := hv_ne v hvB
      have hid : ((u (castIdx i)).1 + v.1) * (v.1 + (u lastIdx).1)⁻¹ =
          ((u (castIdx i)).1 - (u lastIdx).1) * (ψ v + d i) := by
        dsimp only [ψ, d]
        field_simp [hΔ_ne, hden_ne]
        ring
      have hnorm_id := congrArg (Algebra.norm (ZMod p)) hid
      rw [map_mul, map_mul, Algebra.norm_inv] at hnorm_id
      have hcomm : v.1 + (u lastIdx).1 = (u lastIdx).1 + v.1 := add_comm _ _
      rw [hcomm, hadj_i.2, hadj_l.2] at hnorm_id
      have hnormΔ_ne : Algebra.norm (ZMod p) ((u (castIdx i)).1 - (u lastIdx).1) ≠ 0 :=
        (Algebra.norm_ne_zero_iff (R := ZMod p)).mpr hΔ_ne
      have hbv_ne : (v.2 : ZMod p) ≠ 0 := Units.ne_zero _
      have hal_ne : ((u lastIdx).2 : ZMod p) ≠ 0 := Units.ne_zero _
      have hlhs : ((u (castIdx i)).2 : ZMod p) * (v.2 : ZMod p) *
          (((u lastIdx).2 : ZMod p) * (v.2 : ZMod p))⁻¹ =
          ((u (castIdx i)).2 : ZMod p) * ((u lastIdx).2 : ZMod p)⁻¹ := by
        field_simp [hbv_ne, hal_ne]
      rw [hlhs] at hnorm_id
      dsimp only [c]
      rw [hnorm_id, mul_comm (Algebra.norm (ZMod p) ((u (castIdx i)).1 - (u lastIdx).1)),
        mul_assoc, mul_inv_cancel₀ hnormΔ_ne, mul_one]
    rw [← Finset.card_image_of_injOn hψ_inj]
    exact card_norm_eq_solutions_le ht d hd_inj c (B.image ψ) hsol
  · have hB_empty : B = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      unfold Function.Injective at hXinj
      push Not at hXinj
      rcases hXinj with ⟨i₁, i₂, hXeq, hine⟩
      have hadj₁ := (mem_commonNeighbors_iff.mp hv) (u i₁) (hu_mem i₁)
      have hadj₂ := (mem_commonNeighbors_iff.mp hv) (u i₂) (hu_mem i₂)
      have hmul : ((u i₁).2 : ZMod p) * (v.2 : ZMod p) = ((u i₂).2 : ZMod p) * (v.2 : ZMod p) := by
        rw [← hadj₁.2, ← hadj₂.2, hXeq]
      have haeq : (u i₁).2 = (u i₂).2 := Units.ext (mul_right_cancel₀ (Units.ne_zero _) hmul)
      exact hine (hu_inj (Prod.ext hXeq haeq))
    rw [hB_empty, Finset.card_empty]
    exact Nat.zero_le _

/-- Any graph in which every `q`-subset has at most `s` common neighbors contains no injective
homomorphism from `K_{q, k}` whenever `s < k`. -/
lemma no_completeBipartite_of_commonNeighbors_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) {q s k : ℕ} (hsk : s < k)
    (hcn : ∀ A : Finset V, A.card = q → (commonNeighbors G A).card ≤ s) :
    ¬ ∃ f : completeBipartiteGraph (Fin q) (Fin k) →g G, Function.Injective f := by
  classical
  rintro ⟨f, hf⟩
  let A : Finset V := Finset.univ.image (fun i : Fin q => f (Sum.inl i))
  let B : Finset V := Finset.univ.image (fun j : Fin k => f (Sum.inr j))
  have hAcard : A.card = q := by
    dsimp only [A]
    rw [Finset.card_image_of_injective _ (fun i₁ i₂ h => Sum.inl.inj (hf h)), Finset.card_univ,
      Fintype.card_fin]
  have hBcard : B.card = k := by
    dsimp only [B]
    rw [Finset.card_image_of_injective _ (fun j₁ j₂ h => Sum.inr.inj (hf h)), Finset.card_univ,
      Fintype.card_fin]
  have hBsub : B ⊆ commonNeighbors G A := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
    refine mem_commonNeighbors_iff.mpr fun u hu => ?_
    rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
    exact f.map_rel' (Or.inl ⟨rfl, rfl⟩)
  have hle : k ≤ s := by
    calc k = B.card := hBcard.symm
      _ ≤ (commonNeighbors G A).card := Finset.card_le_card hBsub
      _ ≤ s := hcn A hAcard
  omega

/-- `PG(p, q)` contains no copy of `K_{q, k}` for every `k > (q - 1)!`. -/
theorem projectiveNormGraph_no_completeBipartite (p q k : ℕ) [Fact p.Prime]
    (hq : 2 ≤ q) (hk : (q - 1).factorial < k) :
    ¬ ∃ f : completeBipartiteGraph (Fin q) (Fin k) →g projectiveNormGraph p q,
      Function.Injective f :=
  @no_completeBipartite_of_commonNeighbors_le (PGVert p q)
    (@instFintypeProd _ _ (Fintype.ofFinite _) inferInstance)
    (projectiveNormGraph p q) q (q - 1).factorial k hk
    (@projectiveNormGraph_commonNeighbors_le p q _ (Fintype.ofFinite _) hq)

/-- Prime-indexed embedding helper for `exists_K_free_graph_dense`: embeds `PG(p, q)` into `Fin n`. -/
private lemma exists_K_free_graph_of_prime (p q n : ℕ) [Fact p.Prime]
    [Fintype (GaloisField p (q - 1))] (hq : 2 ≤ q) (hp4 : 4 ≤ p)
    (hN_le_n : p ^ (q - 1) * (p - 1) ≤ n) (hn_le : n ≤ (4 * p) ^ q) :
    ∃ G : SimpleGraph (Fin n),
      (∀ A : Finset (Fin n), A.card = q → (commonNeighbors G A).card ≤ (q - 1).factorial) ∧
      (∀ k : ℕ, (q - 1).factorial < k →
        ¬ ∃ f : completeBipartiteGraph (Fin q) (Fin k) →g G, Function.Injective f) ∧
      ∀ [Fintype G.edgeSet],
        (1 / (8 * (4 : ℝ) ^ (2 * q - 1))) * (n : ℝ) ^ (2 - 1 / (q : ℝ)) ≤
          (G.edgeFinset.card : ℝ) := by
  classical
  let N : ℕ := p ^ (q - 1) * (p - 1)
  have hN_le : N ≤ n := hN_le_n
  let ePG : PGVert p q ≃ Fin N := Fintype.equivFinOfCardEq (projectiveNormGraph_card_vert p q hq)
  let G : SimpleGraph (Fin n) :=
    { Adj := fun x y =>
        ∃ hx : x.1 < N, ∃ hy : y.1 < N,
          (projectiveNormGraph p q).Adj (ePG.symm ⟨x.1, hx⟩) (ePG.symm ⟨y.1, hy⟩)
      symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
      loopless := ⟨fun _ h => (projectiveNormGraph p q).loopless.irrefl _ h.2.2⟩ }
  have hcn : ∀ A : Finset (Fin n), A.card = q → (commonNeighbors G A).card ≤ (q - 1).factorial := by
    intro A hA
    by_cases hsub : ∀ u ∈ A, u.1 < N
    · let A' : Finset (PGVert p q) := A.attach.image (fun u => ePG.symm ⟨u.1.1, hsub u.1 u.2⟩)
      have hA'inj : Function.Injective (fun u : ↥A => ePG.symm ⟨u.1.1, hsub u.1 u.2⟩) := by
        intro u₁ u₂ h
        have := ePG.symm.injective h
        exact Subtype.ext (Fin.ext (congrArg (Fin.val : Fin N → ℕ) this))
      have hA'card : A'.card = q := by
        rw [Finset.card_image_of_injective _ hA'inj, Finset.card_attach, hA]
      let B : Finset (Fin n) := commonNeighbors G A
      have hBsub : ∀ v ∈ B, v.1 < N := by
        intro v hv
        obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
        exact (mem_commonNeighbors_iff.mp hv u₀ hu₀).2.1
      let B' : Finset (PGVert p q) := B.attach.image (fun v => ePG.symm ⟨v.1.1, hBsub v.1 v.2⟩)
      have hB'inj : Function.Injective (fun v : ↥B => ePG.symm ⟨v.1.1, hBsub v.1 v.2⟩) := by
        intro v₁ v₂ h
        have := ePG.symm.injective h
        exact Subtype.ext (Fin.ext (congrArg (Fin.val : Fin N → ℕ) this))
      have hB'sub : B' ⊆ commonNeighbors (projectiveNormGraph p q) A' := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨⟨v, hvB⟩, _, rfl⟩
        refine mem_commonNeighbors_iff.mpr fun u' hu' => ?_
        rcases Finset.mem_image.mp hu' with ⟨⟨u, huA⟩, _, rfl⟩
        have hadj := mem_commonNeighbors_iff.mp hvB u huA
        rcases hadj with ⟨_, _, hadjPG⟩
        exact hadjPG
      calc B.card = B'.card := by
            rw [Finset.card_image_of_injective _ hB'inj, Finset.card_attach]
        _ ≤ (commonNeighbors (projectiveNormGraph p q) A').card := Finset.card_le_card hB'sub
        _ ≤ (q - 1).factorial := projectiveNormGraph_commonNeighbors_le p q hq A' hA'card
    · push Not at hsub
      rcases hsub with ⟨u₀, hu₀A, hu₀N⟩
      have hempty : commonNeighbors G A = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv
        have hadj := mem_commonNeighbors_iff.mp hv u₀ hu₀A
        exact absurd hadj.1 (not_lt.mpr hu₀N)
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
  have hedges_nat : ∀ [Fintype G.edgeSet],
      (projectiveNormGraph p q).edgeFinset.card ≤ G.edgeFinset.card := by
    intro _
    let emb : PGVert p q ↪ Fin n :=
      ⟨fun u => ⟨(ePG u).1, lt_of_lt_of_le (ePG u).2 hN_le⟩,
        fun u₁ u₂ h => ePG.injective (Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))⟩
    let mapEdge : Sym2 (PGVert p q) → Sym2 (Fin n) := Sym2.map emb
    have hmap_inj : Function.Injective mapEdge := Sym2.map.injective emb.injective
    have hmap_sub : (projectiveNormGraph p q).edgeFinset.image mapEdge ⊆ G.edgeFinset := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
      rw [SimpleGraph.mem_edgeFinset] at he₀ ⊢
      induction e₀ using Sym2.ind with
      | _ u v =>
        change G.Adj (emb u) (emb v)
        refine ⟨(ePG u).2, (ePG v).2, ?_⟩
        have hu : (⟨(emb u).1, (ePG u).2⟩ : Fin N) = ePG u := Fin.ext rfl
        have hv : (⟨(emb v).1, (ePG v).2⟩ : Fin N) = ePG v := Fin.ext rfl
        rw [hu, hv, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        exact he₀
    rw [← Finset.card_image_of_injective _ hmap_inj]
    exact Finset.card_le_card hmap_sub
  have hedges_real : ∀ [Fintype G.edgeSet],
      (1 / (8 * (4 : ℝ) ^ (2 * q - 1))) * (n : ℝ) ^ (2 - 1 / (q : ℝ)) ≤
        (G.edgeFinset.card : ℝ) := by
    intro _
    let c : ℝ := 1 / (8 * (4 : ℝ) ^ (2 * q - 1))
    have hc_pos : 0 < c := by positivity
    have h2E := projectiveNormGraph_twice_card_edges_ge p q hq
    have hpq1 : 4 ≤ p ^ (q - 1) :=
      le_trans hp4 (Nat.le_self_pow (by omega : q - 1 ≠ 0) p)
    have hhalf1 : p ≤ 2 * (p - 1) := by omega
    have hhalf2 : p ^ (q - 1) ≤ 2 * (p ^ (q - 1) - 2) := by omega
    have hp_bound_nat : p ^ (2 * q - 1) ≤ 8 * G.edgeFinset.card := by
      have hexp : p ^ (2 * q - 1) = p ^ (q - 1) * p * p ^ (q - 1) := by
        rw [mul_assoc, ← pow_succ', ← pow_add]
        congr 1
        omega
      calc p ^ (2 * q - 1)
          = p ^ (q - 1) * p * p ^ (q - 1) := hexp
        _ ≤ p ^ (q - 1) * (2 * (p - 1)) * (2 * (p ^ (q - 1) - 2)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hhalf1) hhalf2
        _ = 4 * (p ^ (q - 1) * (p - 1) * (p ^ (q - 1) - 2)) := by ring
        _ ≤ 4 * (2 * (projectiveNormGraph p q).edgeFinset.card) := Nat.mul_le_mul_left 4 h2E
        _ ≤ 4 * (2 * G.edgeFinset.card) :=
            Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left 2 hedges_nat)
        _ = 8 * G.edgeFinset.card := by ring
    have hn_lt_4p : (n : ℝ) ≤ (4 * (p : ℝ)) ^ q := by
      exact_mod_cast hn_le
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2q1_eq : ((2 * q - 1 : ℕ) : ℝ) = (q : ℝ) * (2 - 1 / (q : ℝ)) := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * q), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      field_simp [hq_pos.ne']
    have hexp_pos : (0 : ℝ) ≤ 2 - 1 / (q : ℝ) := by
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
      have : 1 / (q : ℝ) ≤ 1 := (div_le_one hq_pos).mpr hq1
      linarith
    have hrpow_le : (n : ℝ) ^ (2 - 1 / (q : ℝ)) ≤ (4 * (p : ℝ)) ^ (2 * q - 1) := by
      calc (n : ℝ) ^ (2 - 1 / (q : ℝ))
          ≤ ((4 * (p : ℝ)) ^ q) ^ (2 - 1 / (q : ℝ)) :=
            Real.rpow_le_rpow (Nat.cast_nonneg n) hn_lt_4p hexp_pos
        _ = ((4 * (p : ℝ)) ^ (q : ℝ)) ^ (2 - 1 / (q : ℝ)) := by rw [Real.rpow_natCast]
        _ = (4 * (p : ℝ)) ^ ((q : ℝ) * (2 - 1 / (q : ℝ))) := by
            rw [← Real.rpow_mul (by positivity)]
        _ = (4 * (p : ℝ)) ^ ((2 * q - 1 : ℕ) : ℝ) := by rw [h2q1_eq]
        _ = (4 * (p : ℝ)) ^ (2 * q - 1) := Real.rpow_natCast _ _
    have hp_bound_real : (p : ℝ) ^ (2 * q - 1) ≤ 8 * (G.edgeFinset.card : ℝ) := by
      exact_mod_cast hp_bound_nat
    have hden_pos : (0 : ℝ) < 8 * (4 : ℝ) ^ (2 * q - 1) := by positivity
    calc c * (n : ℝ) ^ (2 - 1 / (q : ℝ))
        ≤ c * (4 * (p : ℝ)) ^ (2 * q - 1) := mul_le_mul_of_nonneg_left hrpow_le hc_pos.le
      _ = (p : ℝ) ^ (2 * q - 1) / 8 := by
          dsimp only [c]
          rw [mul_pow]
          field_simp [hden_pos.ne']
      _ ≤ (8 * (G.edgeFinset.card : ℝ)) / 8 := by linarith
      _ = (G.edgeFinset.card : ℝ) := by ring
  exact ⟨G, hcn, fun k hk => no_completeBipartite_of_commonNeighbors_le G hk hcn, hedges_real⟩

/-- **General-`n` Dense `K_{q, (q - 1)! + 1}`-Free Graph Family (ARS 1999, Corollary 6):**
For every integer `q ≥ 2`, there exist `c > 0` and `n₀ : ℕ` such that for every `n ≥ n₀`,
there is a simple graph `G` on `Fin n` in which every `q` vertices share at most `(q - 1)!`
common neighbors (hence `G` has no copy of `K_{q, k}` for any `k > (q - 1)!`) and
`|E(G)| ≥ c * n^(2 - 1/q)`. -/
theorem exists_K_free_graph_dense {q : ℕ} (hq : 2 ≤ q) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∃ G : SimpleGraph (Fin n),
        (∀ A : Finset (Fin n), A.card = q →
          (commonNeighbors G A).card ≤ (q - 1).factorial) ∧
        (∀ k : ℕ, (q - 1).factorial < k →
          ¬ ∃ f : completeBipartiteGraph (Fin q) (Fin k) →g G,
            Function.Injective f) ∧
        ∀ [Fintype G.edgeSet], c * (n : ℝ) ^ (2 - 1 / (q : ℝ)) ≤ (G.edgeFinset.card : ℝ) := by
  let c : ℝ := 1 / (8 * (4 : ℝ) ^ (2 * q - 1))
  have hc_pos : 0 < c := by positivity
  refine ⟨c, hc_pos, 6 ^ q, fun n hn => ?_⟩
  let S_m : Finset ℕ := (Finset.range (n + 1)).filter (fun k => k ^ q ≤ n)
  have h6_mem : 6 ∈ S_m := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hn⟩
    have h6le : 6 ≤ 6 ^ q := Nat.le_self_pow (by omega : q ≠ 0) 6
    omega
  let m : ℕ := S_m.max' ⟨6, h6_mem⟩
  have hm_mem : m ∈ S_m := Finset.max'_mem S_m ⟨6, h6_mem⟩
  have hm_ge6 : 6 ≤ m := Finset.le_max' S_m 6 h6_mem
  have hm_pow : m ^ q ≤ n := (Finset.mem_filter.mp hm_mem).2
  have hm1_pow : n < (m + 1) ^ q := by
    by_contra hle
    push Not at hle
    have hlt_n : m + 1 < n + 1 := by
      have hm1_le : m + 1 ≤ (m + 1) ^ q := Nat.le_self_pow (by omega : q ≠ 0) (m + 1)
      omega
    have hm1_mem : m + 1 ∈ S_m := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_n, hle⟩
    have := Finset.le_max' S_m (m + 1) hm1_mem
    omega
  let r : ℕ := m / 2
  obtain ⟨p, hp_prime, hp_gt, hp_le⟩ := Nat.exists_prime_lt_and_le_two_mul r (by omega)
  have hp_ge4 : 4 ≤ p := by omega
  have hp_le_m : p ≤ m := by omega
  have hN_le_n : p ^ (q - 1) * (p - 1) ≤ n := by
    have h1 : p ^ (q - 1) * (p - 1) ≤ p ^ (q - 1) * p :=
      Nat.mul_le_mul_left _ (Nat.sub_le p 1)
    have h2 : p ^ (q - 1) * p = p ^ q := by
      rw [← pow_succ, show q - 1 + 1 = q by omega]
    have h3 : p ^ q ≤ m ^ q := Nat.pow_le_pow_left hp_le_m q
    omega
  have hn_le : n ≤ (4 * p) ^ q :=
    le_trans (le_of_lt hm1_pow) (Nat.pow_le_pow_left (by omega : m + 1 ≤ 4 * p) q)
  have _ : Fact p.Prime := ⟨hp_prime⟩
  exact @exists_K_free_graph_of_prime p q n inferInstance (Fintype.ofFinite _) hq hp_ge4 hN_le_n hn_le

end BalancedTreePowers
