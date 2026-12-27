import Density.Weights
import Density.Moments
import Counterexample.Counts

/-! Expose the rows before the queries. Distinct query labels are independent
even after imposing the agreement and safety conditions on the rows. -/
noncomputable section
namespace Density
open BC Finset
open scoped Classical

abbrev Trial (q D L N : ℕ) := Rows q D L N × Queries q D L N
variable {a b w q D L N u g r c k : ℕ}

def edge (v : Trial q D L N) (i j : Fin N) : Prop := test (v.1 i) (v.2 j)

def regular (u r : ℕ) (x : Rows q D L N) : Prop :=
  Safe (Fin r ⊕ Fin u) x ∧ Safe (Fin r ⊕ Unit) x

def demand (f : Near u g r c k → Fin N) (x : Rows q D L N)
    (p : Far u g k) (z : Word (Query q D) L) : Prop :=
  requireHub (fun i v => test (x i) v) f p z

def hit (m : Placement u g r c k N) (v : Trial q D L N) : Prop :=
  (Function.Injective m.1 ∧ Function.Injective m.2 ∧ regular u r v.1 ∧ bundles m.1 v.1) ∧
    ∀ p, demand m.1 v.1 p (v.2 (m.2 p))


lemma hit_of_appears (v : Trial q D L N) (h : appears u g r c k (edge v))
    (hx : regular u r v.1) : ∃ m : Placement u g r c k N, hit m v := by
  obtain ⟨m,hf,hy,he,ht⟩ := h
  refine ⟨m,⟨hf,hy,hx,?_⟩,?_⟩
  · intro i j l s
    obtain ⟨z,h₁,h₂⟩ := he i j l
    exact ⟨(v.2 z s).1, (h₁ s).trans (h₂ s).symm⟩
  · rintro ⟨(_|⟨i,l⟩),j⟩
    · exact ht (mainHub,j)
    · exact ht (privateHub i l,j)

lemma edge_prob (hD : 0 < D) (p : Fin N × Fin N) :
    chance (fun v : Trial (2^b) D L N => edge v p.1 p.2) = 1 / (2:ℝ)^(b*L) := by
  have hq : 0 < 2^b := Nat.two_pow_pos b
  let : Nonempty (Fin (2^b)) := ⟨⟨0,hq⟩⟩
  let : Nonempty (Fin D) := ⟨⟨0,hD⟩⟩
  apply chance_fiber (fun (x : Rows (2^b) D L N) (y : Queries (2^b) D L N) =>
    test (x p.1) (y p.2))
  intro x
  have he := (chance_at p.2 (fun z => test (x p.1) z)).trans (single_test hq hD _)
  rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul] at he
  convert he using 2


private def rate (q r L : ℕ) (y : Hub u g) : ℝ :=
  match y with
  | .inl _ => (2:ℝ)^L / (q:ℝ)^((r+u)*L)
  | .inr _ => (2:ℝ)^L / (q:ℝ)^((r+1)*L)

private lemma prod_rate (q u g r k L : ℕ) :
    (∏ p : Far u g k, rate q r L p.1) = hubCost q u g r k L := by
  rw [Fintype.prod_prod_type, Fintype.prod_sum_type]
  simp only [rate, prod_const, card_univ, Fintype.card_fin, Fintype.card_unit, pow_one,
    Fintype.card_prod, hubCost, mul_pow, ← pow_mul, mul_comm k (u*g)]

lemma query_bound (hq : 0 < q) (hD : 0 < D)
    {f : Near u g r c k → Fin N} {y : Far u g k → Fin N}
    (hf : Function.Injective f) (hy : Function.Injective y) {x : Rows q D L N}
    (hx : regular u r x) :
    chance (fun z : Queries q D L N => ∀ p, demand f x p (z (y p))) ≤
      hubCost q u g r k L := by
  let : Nonempty (Fin q) := ⟨⟨0,hq⟩⟩
  let : Nonempty (Fin D) := ⟨⟨0,hD⟩⟩
  have eq : chance (fun z : Queries q D L N => ∀ p, demand f x p (z (y p))) =
      ∏ p, chance (demand f x p) := by
    convert chance_inj hy (demand f x) using 2

  rw [eq, ← prod_rate]
  refine prod_le_prod₀ (fun _ _ => chance_nonneg _) ?_
  rintro ⟨(_|⟨i,l⟩),j⟩ _
  · have he := hx.1 _ (hf.comp (central_inj j))
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at he
    exact he
  · have he := hx.2 _ (hf.comp (side_inj i l j))
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at he
    exact he

lemma hit_bound (hD : 0 < D) (m : Placement u g r c k N)
    (ha : ∀ f : Near u g r c k → Fin N, Function.Injective f →
      chance (bundles (q:=2^b) (D:=D) (L:=L) f) ≤ armCost b w u k L) :
    chance (hit (q:=2^b) (D:=D) (L:=L) m) ≤ armCost b w u k L * hubCost (2^b) u g r k L := by
  by_cases hf : Function.Injective m.1
  · let P := fun x : Rows (2^b) D L N => Function.Injective m.1 ∧ Function.Injective m.2 ∧
      regular u r x ∧ bundles m.1 x
    let Q := fun (x : Rows (2^b) D L N) (z : Queries (2^b) D L N) =>
      ∀ p, demand m.1 x p (z (m.2 p))
    have hu : ∀ x, P x → chance (Q x) ≤ hubCost (2^b) u g r k L :=
      fun _ he => query_bound (Nat.two_pow_pos b) hD hf he.2.1 he.2.2.1
    refine (chance_cut P Q hu).trans (mul_le_mul_of_nonneg_right ?_ (by unfold hubCost; positivity))
    exact (chance_mono (Q := bundles m.1) (fun _ h => h.2.2.2)).trans (ha _ hf)
  · rw [chance_never (fun _ h => hf h.1.1)]
    unfold armCost hubCost
    positivity


lemma unsafe_bound (hD : 0 < D)
    (h₁ : chance (fun x : Rows (2^b) D L N => ¬Safe (Fin r ⊕ Fin u) x) ≤ 1 / (2:ℝ)^(b*L+3))
    (h₂ : chance (fun x : Rows (2^b) D L N => ¬Safe (Fin r ⊕ Unit) x) ≤ 1 / (2:ℝ)^(b*L+3)) :
    chance (fun v : Trial (2^b) D L N => ¬regular u r v.1) ≤
      1 / (2:ℝ)^(b*L+3) + 1 / (2:ℝ)^(b*L+3) := by
  let : Nonempty (Fin (2^b)) := ⟨⟨0,Nat.two_pow_pos b⟩⟩
  let : Nonempty (Fin D) := ⟨⟨0,hD⟩⟩
  let P := fun x : Rows (2^b) D L N => ¬regular u r x
  have he : chance (fun v : Trial (2^b) D L N => ¬regular u r v.1) = chance P := by
    refine (chance_equiv (Equiv.prodComm _ _) _).symm.trans ?_
    exact chance_fiber (fun (_ : Queries (2^b) D L N) x => P x) (fun _ => rfl)
  rw [he]
  refine le_trans ?_ (add_le_add h₁ h₂)
  refine le_trans ?_ (chance_or _ _)
  exact chance_mono (fun _ h => not_and_or.mp h)

end Density

