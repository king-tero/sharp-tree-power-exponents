import Counterexample.Chance
import Mathlib.Tactic

noncomputable section
open Finset
open scoped Classical
namespace BC

private theorem scalar_bound (x : ℝ) (hx : x ≤ 1) :
    x * (1 - x)^3 ≤ (1 : ℝ) / 8 := by
  have hn : 0 ≤ 1 - x := sub_nonneg.mpr hx
  have hq : 0 ≤ (1 - x)^2 + (1 - x)/2 + 3/16 := by positivity
  have hp := mul_nonneg (sq_nonneg (x - 1/4)) hq
  nlinarith

private theorem chance_mem {Ω : Type} [Fintype Ω] (S : Finset Ω) :
    chance (fun a : Ω => a ∈ S) = (S.card : ℝ) / Fintype.card Ω := by
  simp [chance]

private theorem chance_not_image {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (τ : Ω → Ω) (hτ : Function.Injective τ) (S : Finset Ω) :
    chance (fun a : Ω => a ∉ S.image τ) =
      1 - (S.card : ℝ) / Fintype.card Ω := by
  have hc : (S.image τ).card = S.card := Finset.card_image_of_injective S hτ
  have hle : S.card ≤ Fintype.card Ω := Finset.card_le_univ S
  have hp : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  calc
    chance (fun a : Ω => a ∉ S.image τ) =
        chance (fun a : Ω => a ∈ (S.image τ)ᶜ) := by
      congr 1
      funext a
      exact propext (by simp)
    _ = (((S.image τ)ᶜ).card : ℝ) / Fintype.card Ω := chance_mem _
    _ = 1 - (S.card : ℝ) / Fintype.card Ω := by
      rw [Finset.card_compl, hc, Nat.cast_sub hle]
      field_simp

private def slot {Ω : Type} {c k : ℕ} (τ : Ω → Ω) (S : Finset Ω) :
    (Fin c ⊕ Fin k) → Ω → Prop
  | .inl _, a => a ∈ S
  | .inr _, a => a ∉ S.image τ

private theorem coordinate_bound {Ω : Type} [Fintype Ω] [Nonempty Ω]
    {c k : ℕ} (A : Alphabet Ω) (hk : k = 3*c) (S : Finset Ω) :
    (∏ r : Fin c ⊕ Fin k, chance (slot A.τ S r)) ≤ (1 / 2 : ℝ)^(3*c) := by
  have hp : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hx0 : 0 ≤ (S.card : ℝ) / Fintype.card Ω := by positivity
  have hx1 : (S.card : ℝ) / Fintype.card Ω ≤ 1 := by
    apply (div_le_one hp).2
    exact_mod_cast Finset.card_le_univ S
  rw [Fintype.prod_sum_type]
  change (∏ _ : Fin c, chance (fun a : Ω => a ∈ S)) *
    (∏ _ : Fin k, chance (fun a : Ω => a ∉ S.image A.τ)) ≤ (1 / 2 : ℝ)^(3*c)
  simp only [chance_mem, chance_not_image A.τ A.inj]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hk, pow_mul, ← mul_pow]
  have hn : 0 ≤ ((S.card : ℝ) / Fintype.card Ω) *
      (1 - (S.card : ℝ) / Fintype.card Ω)^3 := by positivity
  calc
    _ ≤ ((1 : ℝ) / 8)^c := pow_le_pow_left₀ hn (scalar_bound _ hx1) c
    _ = (1 / 2 : ℝ)^(3*c) := by norm_num [pow_mul]

private theorem fixed_bound {Ω : Type} [Fintype Ω] [Nonempty Ω]
    {L N c k : ℕ} (A : Alphabet Ω) (hk : k = 3*c)
    {g : Fin c ⊕ Fin k → Fin N} (hg : Function.Injective g)
    (S : Fin L → Finset Ω) :
    chance (fun x : ClassWords Ω L N =>
      ∀ r h, slot A.τ (S h) r (x (g r) h)) ≤ (1 / 2 : ℝ)^(3*c*L) := by
  have he := chance_inj hg (fun r (w : Word Ω L) => ∀ h, slot A.τ (S h) r (w h))
  have he' : chance (fun x : ClassWords Ω L N =>
      ∀ r h, slot A.τ (S h) r (x (g r) h)) =
      ∏ r : Fin c ⊕ Fin k, chance (fun w : Word Ω L => ∀ h, slot A.τ (S h) r (w h)) := by
    convert he using 2
  rw [he']
  have hw (r : Fin c ⊕ Fin k) :
      chance (fun w : Word Ω L => ∀ h, slot A.τ (S h) r (w h)) =
      ∏ h : Fin L, chance (slot A.τ (S h) r) := by
    convert chance_pi (fun h => slot A.τ (S h) r) using 2
  simp_rw [hw]
  rw [Finset.prod_comm]
  calc
    _ ≤ ∏ _ : Fin L, (1 / 2 : ℝ)^(3*c) := by
      apply Finset.prod_le_prod₀
      · intro h _
        exact Finset.prod_nonneg (fun r _ => chance_nonneg (slot A.τ (S h) r))
      · intro h _
        exact coordinate_bound A hk (S h)
    _ = (1 / 2 : ℝ)^(3*c*L) := by simp [← pow_mul]

theorem compatible_bound {Ω : Type} [Fintype Ω] [Nonempty Ω]
    {L N c k : ℕ} (A : Alphabet Ω) (hk : k = 3*c)
    {f : Near c k → Fin N} (hf : Function.Injective f) :
    chance (fun x : ClassWords Ω L N =>
      compatible A.τ (fun i : Fin c => x (f (.inl (.inl i))))
        (fun j : Fin k => x (f (.inr j)))) ≤
      (2 : ℝ)^(Fintype.card Ω * L) / 2^(3*c*L) := by
  let sel : Fin c ⊕ Fin k → Near c k := fun r => match r with
    | .inl i => .inl (.inl i)
    | .inr j => .inr j
  have hs : Function.Injective sel := by
    intro a b hab
    cases a <;> cases b <;> simp_all [sel]
  let g : Fin c ⊕ Fin k → Fin N := f ∘ sel
  have hg : Function.Injective g := hf.comp hs
  have hcover :
      chance (fun x : ClassWords Ω L N =>
        compatible A.τ (fun i : Fin c => x (f (.inl (.inl i))))
          (fun j : Fin k => x (f (.inr j)))) ≤
      chance (fun x : ClassWords Ω L N => ∃ S : Fin L → Finset Ω,
        ∀ r h, slot A.τ (S h) r (x (g r) h)) := by
    apply chance_mono
    intro x hx
    let S : Fin L → Finset Ω := fun h =>
      univ.image (fun i : Fin c => x (f (.inl (.inl i))) h)
    refine ⟨S, ?_⟩
    intro r h
    cases r with
    | inl i =>
      change x (f (.inl (.inl i))) h ∈ S h
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    | inr j =>
      change x (f (.inr j)) h ∉ (S h).image A.τ
      intro hm
      obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hm
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ha
      apply hx i j h
      change A.τ (x (f (.inl (.inl i))) h) = x (f (.inr j)) h
      rw [hi]
      exact he
  calc
    _ ≤ chance (fun x : ClassWords Ω L N => ∃ S : Fin L → Finset Ω,
        ∀ r h, slot A.τ (S h) r (x (g r) h)) := hcover
    _ ≤ ∑ S : Fin L → Finset Ω,
        chance (fun x : ClassWords Ω L N =>
          ∀ r h, slot A.τ (S h) r (x (g r) h)) := chance_union _
    _ ≤ ∑ _ : Fin L → Finset Ω, (1 / 2 : ℝ)^(3*c*L) := by
      apply Finset.sum_le_sum
      intro S _
      exact fixed_bound A hk hg S
    _ = (2 : ℝ)^(Fintype.card Ω * L) / 2^(3*c*L) := by
      simp [Fintype.card_finset, ← pow_mul,
        nsmul_eq_mul, div_eq_mul_inv]

end BC
