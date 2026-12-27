import Density.SlicingArithmetic
import Mathlib.Data.Fin.Tuple.Basic

noncomputable section
open Finset
open scoped Classical
namespace Density
namespace Slicing

def apart {q D : ℕ} (S : Finset (Row q D)) (x : Row q D) : Prop :=
  ∃ y ∈ S, ∀ i, y i ≠ x i

theorem apart_iff {q D : ℕ} (S : Finset (Row q D)) (x : Row q D) :
    apart S x ↔ ¬ common S x := by
  constructor
  · rintro ⟨y,hy,h⟩ hc
    obtain ⟨i,hi⟩ := hc y hy
    exact h i hi
  · intro h
    unfold common agrees at h
    push Not at h
    rcases h with ⟨y,hy,h⟩
    exact ⟨y,hy,h⟩

theorem chance_filter {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] :
    BC.chance P = ((univ.filter P).card : ℝ)/(Fintype.card α : ℝ) := by
  unfold BC.chance
  congr

theorem chance_not {α : Type} [Fintype α] [Nonempty α] (P : α → Prop) :
    BC.chance (fun x => ¬P x) = 1-BC.chance P := by
  classical
  have hc := Finset.card_filter_add_card_filter_not (s := (univ : Finset α)) P
  have hr : (((univ.filter P).card : ℕ) : ℝ) +
      (((univ.filter fun x => ¬P x).card : ℕ) : ℝ) = Fintype.card α := by
    exact_mod_cast hc
  have hp : (0:ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [chance_filter (fun x => ¬P x), chance_filter P]
  field_simp
  linarith

theorem chance_apart {q D : ℕ} [NeZero q] (S : Finset (Row q D)) :
    BC.chance (apart S) = 1-BC.chance (common S) := by
  rw [← chance_not (common S)]
  apply congrArg BC.chance
  funext x
  exact propext (apart_iff S x)

def consEquiv (q D : ℕ) : Fin q × Row q D ≃ Row q (D+1) where
  toFun x := Fin.cons x.1 x.2
  invFun x := (x 0, Fin.tail x)
  left_inv := by intro x; rcases x with ⟨a,x⟩; simp
  right_inv := Fin.cons_self_tail

theorem chance_cons {q D : ℕ} (P : Row q (D+1) → Prop) :
    BC.chance P = (∑ a : Fin q, BC.chance (fun x => P (Fin.cons a x)))/(q:ℝ) := by
  rw [← BC.chance_equiv (consEquiv q D) P]
  simpa only [consEquiv, Equiv.coe_fn_mk, Fintype.card_fin] using BC.chance_prod (fun a x => P (Fin.cons a x))

def fibre {q D : ℕ} (S : Finset (Row q (D+1))) (a : Fin q) : Finset (Row q D) :=
  univ.filter fun x => Fin.cons a x ∈ S

theorem chance_fibres {q D : ℕ} (S : Finset (Row q (D+1))) :
    BC.chance (fun x => x ∈ S) =
      (∑ a : Fin q, BC.chance (fun x => x ∈ fibre S a))/(q:ℝ) := by
  rw [chance_cons]
  apply congrArg (fun x : ℝ => x/(q:ℝ))
  apply Finset.sum_congr rfl
  intro a _
  apply congrArg BC.chance
  funext x
  exact propext (by simp [fibre])

theorem apart_cons {q D : ℕ} {S : Finset (Row q (D+1))}
    {a j : Fin q} (hj : j ≠ a) {x : Row q D} (h : apart (fibre S j) x) :
    apart S (Fin.cons a x) := by
  rcases h with ⟨y,hy,hxy⟩
  refine ⟨Fin.cons j y, ?_, ?_⟩
  · simpa only [fibre, Finset.mem_filter, Finset.mem_univ, true_and] using hy
  · intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · simpa only [Fin.cons_zero] using hj
    · simpa only [Fin.cons_succ] using hxy k

theorem sum_pivot {q : ℕ} (hq : 0 < q) (j : Fin q) (a b : ℝ) :
    (∑ i : Fin q, if i=j then a else b) = a+((q:ℝ)-1)*b := by
  have hp : (univ.filter fun i : Fin q => i=j) = {j} := by ext i; simp
  have hn : (univ.filter fun i : Fin q => ¬i=j) = univ.erase j := by ext i; simp
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, hp, hn]
  simp only [Finset.card_singleton, one_smul, Finset.card_erase_of_mem (Finset.mem_univ j),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]

theorem apart_bound {b D : ℕ} (hb : 2 ≤ b) (S : Finset (Row (2^b) D)) :
    BC.chance (fun x => x ∈ S) ≤ (BC.chance (apart S))^(2^b) := by
  have hq4 : 4 ≤ 2^b := by
    calc
      4 = 2^2 := by norm_num
      _ ≤ 2^b := Nat.pow_le_pow_right (by norm_num) hb
  have hq0 : 0 < 2^b := by omega
  have hqr : (0:ℝ) < (2:ℝ)^b := by positivity
  have hqr1 : 1 ≤ (2:ℝ)^b := one_le_pow₀ (by norm_num)
  induction D with
  | zero =>
    by_cases hs : S = ∅
    · subst S
      rw [BC.chance_never (by simp)]
      exact pow_nonneg (BC.chance_nonneg _) _
    · obtain ⟨y,hy⟩ := Finset.nonempty_iff_ne_empty.mpr hs
      have hS : S = univ := by
        apply Finset.eq_univ_of_forall
        intro x
        have hx : x=y := Subsingleton.elim _ _
        exact hx ▸ hy
      have hA : ∀ x, apart S x := by
        intro x
        exact ⟨y,hy,fun i => Fin.elim0 i⟩
      have hEq : apart S = fun _ => True := by funext x; exact propext ⟨fun _ => trivial, fun _ => hA x⟩
      rw [hEq, hS]
      simp only [Finset.mem_univ, BC.chance_true, one_pow, le_refl]
  | succ D ih =>
    let f : Fin (2^b) → ℝ := fun a => BC.chance (fun x => x ∈ fibre S a)
    let g : Fin (2^b) → ℝ := fun a => BC.chance (apart (fibre S a))
    let z : Fin (2^b) → ℝ := fun a => BC.chance (fun x => apart S (Fin.cons a x))
    have hg0 : ∀ i, 0 ≤ g i := fun i => BC.chance_nonneg _
    have hfg : ∀ i, f i ≤ (g i)^(2^b) := fun i => ih (fibre S i)
    obtain ⟨j,_,hj⟩ := Finset.exists_max_image univ g Finset.univ_nonempty
    have hne : (univ.erase j).Nonempty := by
      apply Finset.card_pos.mp
      simp only [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨k,hk,hkmax⟩ := Finset.exists_max_image (univ.erase j) g hne
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hkg : g k ≤ g j := hj k (Finset.mem_univ k)
    have hf : ∀ i, f i ≤ if i=j then (g j)^(2^b) else (g k)^(2^b) := by
      intro i
      by_cases hi : i=j
      · subst i; simpa only [ite_true] using hfg j
      · rw [ite_eq_right hi]
        exact (hfg i).trans (pow_le_pow_left₀ (hg0 i) (hkmax i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)) _)
    have hz : ∀ i, (if i=j then g k else g j) ≤ z i := by
      intro i
      by_cases hi : i=j
      · subst i
        simp only [ite_true]
        exact BC.chance_mono (fun x hx => apart_cons hkj hx)
      · rw [ite_eq_right hi]
        exact BC.chance_mono (fun x hx => apart_cons (Ne.symm hi) hx)
    have hsf : (∑ i, f i) ≤ (g j)^(2^b)+(((2:ℝ)^b)-1)*(g k)^(2^b) := by
      calc
        _ ≤ ∑ i : Fin (2^b), if i=j then (g j)^(2^b) else (g k)^(2^b) := Finset.sum_le_sum (fun i _ => hf i)
        _ = _ := by rw [sum_pivot hq0]; norm_cast
    have hsz : g k+(((2:ℝ)^b)-1)*g j ≤ ∑ i, z i := by
      calc
        _ = ∑ i : Fin (2^b), if i=j then g k else g j := by rw [sum_pivot hq0]; norm_cast
        _ ≤ _ := Finset.sum_le_sum (fun i _ => hz i)
    have hmass : BC.chance (fun x => x ∈ S) = (∑ i, f i)/((2:ℝ)^b) := by
      rw [chance_fibres]
      simp only [Nat.cast_pow, Nat.cast_ofNat]
      rfl
    have hneigh : BC.chance (apart S) = (∑ i, z i)/((2:ℝ)^b) := by
      rw [chance_cons]
      simp only [Nat.cast_pow, Nat.cast_ofNat]
      rfl
    have hbase : ((((2:ℝ)^b)-1)*g j+g k)/((2:ℝ)^b) ≤ BC.chance (apart S) := by
      rw [hneigh]
      apply div_le_div_of_nonneg_right _ hqr.le
      linarith
    have hbase0 : 0 ≤ ((((2:ℝ)^b)-1)*g j+g k)/((2:ℝ)^b) := by
      have ht : 0 ≤ (2:ℝ)^b-1 := sub_nonneg.mpr hqr1
      have hj0 := hg0 j
      have hk0 := hg0 k
      positivity
    calc
      _ = (∑ i, f i)/((2:ℝ)^b) := hmass
      _ ≤ ((g j)^(2^b)+(((2:ℝ)^b)-1)*(g k)^(2^b))/((2:ℝ)^b) := div_le_div_of_nonneg_right hsf hqr.le
      _ ≤ (((((2:ℝ)^b)-1)*g j+g k)/((2:ℝ)^b))^(2^b) := slice_scalar hb (hg0 k) hkg
      _ ≤ _ := pow_le_pow_left₀ hbase0 hbase _

end Slicing

theorem slice_bound {b D : ℕ} (hb : 2 ≤ b) (S : Finset (Row (2^b) D)) :
    BC.chance (fun x => x ∈ S) ≤ (1-BC.chance (common S))^(2^b) := by
  simpa only [Slicing.chance_apart] using Slicing.apart_bound hb S

theorem scalar_bound {b D w : ℕ} (hb : 2 ≤ b) (hw : w ≤ b)
    (S : Finset (Row (2^b) D)) :
    BC.chance (fun x => x ∈ S) * (BC.chance (common S))^(2^w) ≤
      ((2:ℝ)^w / 2^b)^(2^w) := by
  have hy : BC.chance (common S) ≤ 1 := by
    have h := BC.chance_mono (P := common S) (Q := fun _ => True) (fun _ _ => trivial)
    simpa only [BC.chance_true] using h
  exact Slicing.scalar_from_slice hw (BC.chance_nonneg _) hy (slice_bound hb S)

end Density
