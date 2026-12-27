import Density.Basic
import Density.Slicing
import Counterexample.Chance
import Mathlib.Tactic

noncomputable section
open Finset
open scoped Classical
namespace Density
open BC

private def bundleSlot {q D c k : ℕ} (S : Finset (Row q D)) :
    (Fin c ⊕ Fin k) → Row q D → Prop
  | .inl _, x => x ∈ S
  | .inr _, x => common S x

private theorem coordinate_bound {b D w c k : ℕ}
    (hk : k = 2^w*c)
    (hs : ∀ S : Finset (Row (2^b) D),
      chance (fun x => x ∈ S) * (chance (common S))^(2^w) ≤
        ((2 : ℝ)^w / 2^b)^(2^w))
    (S : Finset (Row (2^b) D)) :
    (∏ r : Fin c ⊕ Fin k, chance (bundleSlot S r)) ≤
      ((2 : ℝ)^w / 2^b)^k := by
  rw [Fintype.prod_sum_type]
  change (∏ _ : Fin c, chance (fun x : Row (2^b) D => x ∈ S)) *
    (∏ _ : Fin k, chance (common S)) ≤ ((2 : ℝ)^w / 2^b)^k
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hk, pow_mul, ← mul_pow]
  have hn : 0 ≤ chance (fun x : Row (2^b) D => x ∈ S) *
      (chance (common S))^(2^w) :=
    mul_nonneg (chance_nonneg _) (pow_nonneg (chance_nonneg _) _)
  calc
    _ ≤ (((2 : ℝ)^w / 2^b)^(2^w))^c := pow_le_pow_left₀ hn (hs S) c
    _ = ((2 : ℝ)^w / 2^b)^(2^w*c) := by rw [pow_mul]

private theorem fixed_support {b D w u c k N L : ℕ}
    (hk : k = 2^w*c)
    (hs : ∀ S : Finset (Row (2^b) D),
      chance (fun x => x ∈ S) * (chance (common S))^(2^w) ≤
        ((2 : ℝ)^w / 2^b)^(2^w))
    {f : (Fin u × (Fin c ⊕ Fin k)) → Fin N} (hf : Function.Injective f)
    (S : Fin u × Fin L → Finset (Row (2^b) D)) :
    chance (fun x : Rows (2^b) D L N => ∀ (r : Fin u × (Fin c ⊕ Fin k)) h,
      bundleSlot (S (r.1,h)) r.2 (x (f r) h)) ≤
      ((2 : ℝ)^w / 2^b)^(u*k*L) := by
  have hi := chance_inj hf (fun (r : Fin u × (Fin c ⊕ Fin k))
      (x : Word (Row (2^b) D) L) => ∀ h, bundleSlot (S (r.1,h)) r.2 (x h))
  have hi' : chance (fun x : Rows (2^b) D L N =>
      ∀ (r : Fin u × (Fin c ⊕ Fin k)) h,
        bundleSlot (S (r.1,h)) r.2 (x (f r) h)) =
      ∏ r : Fin u × (Fin c ⊕ Fin k), chance (fun x : Word (Row (2^b) D) L =>
        ∀ h, bundleSlot (S (r.1,h)) r.2 (x h)) := by
    convert hi using 2
  rw [hi']
  have hp (r : Fin u × (Fin c ⊕ Fin k)) :
      chance (fun x : Word (Row (2^b) D) L =>
        ∀ h, bundleSlot (S (r.1,h)) r.2 (x h)) =
      ∏ h : Fin L, chance (bundleSlot (S (r.1,h)) r.2) := by
    convert chance_pi (fun h => bundleSlot (S (r.1,h)) r.2) using 2
  simp_rw [hp]
  rw [Finset.prod_comm]
  simp_rw [Fintype.prod_prod_type]
  calc
    _ ≤ ∏ _ : Fin L, ∏ _ : Fin u, ((2 : ℝ)^w / 2^b)^k := by
      apply Finset.prod_le_prod₀
      · intro h _
        exact Finset.prod_nonneg fun i _ =>
          Finset.prod_nonneg fun r _ => chance_nonneg _
      · intro h _
        apply Finset.prod_le_prod₀
        · intro i _
          exact Finset.prod_nonneg fun r _ => chance_nonneg _
        · intro i _
          exact coordinate_bound hk hs (S (i,h))
    _ = ((2 : ℝ)^w / 2^b)^(u*k*L) := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
      congr 1
      ring

theorem bundles_bound_of_scalar {b D w u g r c k N L : ℕ}
    (hc : Fintype.card (Row (2^b) D) ≤ c) (hk : k = 2^w*c)
    (hs : ∀ S : Finset (Row (2^b) D),
      chance (fun x => x ∈ S) * (chance (common S))^(2^w) ≤
        ((2 : ℝ)^w / 2^b)^(2^w))
    {f : Near u g r c k → Fin N} (hf : Function.Injective f) :
    chance (bundles (q := 2^b) (D := D) (L := L) f) ≤
      ((2 : ℝ)^(w+1) / 2^b)^(u*k*L) := by
  let sel : (Fin u × (Fin c ⊕ Fin k)) → Near u g r c k := fun a =>
    match a.2 with
    | .inl j => .inl (.inl (a.1,j))
    | .inr l => .inr (a.1,l)
  have hinj : Function.Injective sel := by
    rintro ⟨i,a⟩ ⟨j,b⟩ hab
    cases a <;> cases b <;> simp_all [sel]
  let f' : (Fin u × (Fin c ⊕ Fin k)) → Fin N := f ∘ sel
  have hf' : Function.Injective f' := hf.comp hinj
  have hcover : chance (bundles (q := 2^b) (D := D) (L := L) f) ≤
      chance (fun x : Rows (2^b) D L N =>
        ∃ S : Fin u × Fin L → Finset (Row (2^b) D),
          ∀ (a : Fin u × (Fin c ⊕ Fin k)) h,
            bundleSlot (S (a.1,h)) a.2 (x (f' a) h)) := by
    apply chance_mono
    intro x hx
    let S : Fin u × Fin L → Finset (Row (2^b) D) := fun a =>
      univ.image (fun j : Fin c => x (f (.inl (.inl (a.1,j)))) a.2)
    refine ⟨S, ?_⟩
    rintro ⟨i,a⟩ h
    cases a with
    | inl j =>
      change x (f (.inl (.inl (i,j)))) h ∈ S (i,h)
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
    | inr l =>
      change common (S (i,h)) (x (f (.inr (i,l))) h)
      intro y hy
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hy
      rw [← hj]
      exact hx i j l h
  have hck : c ≤ k := by
    rw [hk]
    exact Nat.le_mul_of_pos_left c (Nat.two_pow_pos w)
  have hcard : Fintype.card (Row (2^b) D) ≤ k := hc.trans hck
  have hexp : Fintype.card (Row (2^b) D) * (u*L) ≤ u*k*L := by
    calc
      _ ≤ k * (u*L) := Nat.mul_le_mul_right (u*L) hcard
      _ = u*k*L := by ring
  calc
    _ ≤ chance (fun x : Rows (2^b) D L N =>
        ∃ S : Fin u × Fin L → Finset (Row (2^b) D),
          ∀ (a : Fin u × (Fin c ⊕ Fin k)) h,
            bundleSlot (S (a.1,h)) a.2 (x (f' a) h)) := hcover
    _ ≤ ∑ S : Fin u × Fin L → Finset (Row (2^b) D),
        chance (fun x : Rows (2^b) D L N =>
          ∀ (a : Fin u × (Fin c ⊕ Fin k)) h,
            bundleSlot (S (a.1,h)) a.2 (x (f' a) h)) := chance_union _
    _ ≤ ∑ _ : Fin u × Fin L → Finset (Row (2^b) D),
        ((2 : ℝ)^w / 2^b)^(u*k*L) := by
      apply Finset.sum_le_sum
      intro S _
      exact fixed_support hk hs hf' S
    _ = (2 : ℝ)^(Fintype.card (Row (2^b) D) * (u*L)) *
        ((2 : ℝ)^w / 2^b)^(u*k*L) := by
      simp [Fintype.card_finset, ← pow_mul, nsmul_eq_mul]
    _ ≤ (2 : ℝ)^(u*k*L) * ((2 : ℝ)^w / 2^b)^(u*k*L) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact pow_le_pow_right₀ (by norm_num) hexp
    _ = ((2 : ℝ)^(w+1) / 2^b)^(u*k*L) := by
      rw [← mul_pow, pow_succ]
      congr 1
      ring

theorem bundles_bound {b D w u g r c k N L : ℕ}
    (hb : 2 ≤ b) (hw : w ≤ b)
    (hc : Fintype.card (Row (2^b) D) ≤ c) (hk : k = 2^w*c)
    {f : Near u g r c k → Fin N} (hf : Function.Injective f) :
    BC.chance (bundles (q := 2^b) (D := D) (L := L) f) ≤
      ((2 : ℝ)^(w+1) / 2^b)^(u*k*L) := by
  exact bundles_bound_of_scalar hc hk (scalar_bound hb hw) hf

end Density
