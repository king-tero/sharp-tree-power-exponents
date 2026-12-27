import Counterexample.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Group.AddChar
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

noncomputable section
open Finset
open scoped Classical

namespace BC
namespace Binary

abbrev Bit := ZMod 2
abbrev Vector := Fin 511 → Bit
abbrev Letter := Vector × Bit

def dot (x z : Vector) : Bit := ∑ i, x i * z i

def sign (a : Bit) : ℝ := if a = 0 then 1 else -1

@[simp] theorem sign_zero : sign 0 = 1 := by simp [sign]
@[simp] theorem sign_one : sign 1 = -1 := by norm_num [sign]

theorem sign_add (a b : Bit) : sign (a + b) = sign a * sign b := by
  fin_cases a <;> fin_cases b <;> norm_num [sign, Bit]
  all_goals decide

theorem dot_comm (x z : Vector) : dot x z = dot z x := by
  simp only [dot, mul_comm]

theorem dot_add_right (x z w : Vector) : dot x (z + w) = dot x z + dot x w := by
  simp [dot, mul_add, Finset.sum_add_distrib]

theorem dot_add_left (x y z : Vector) : dot (x + y) z = dot x z + dot y z := by
  simp [dot, add_mul, Finset.sum_add_distrib]

@[simp] theorem dot_zero (x : Vector) : dot x 0 = 0 := by simp [dot]
@[simp] theorem zero_dot (x : Vector) : dot 0 x = 0 := by simp [dot]

def character (v : Vector) (c : Bit) : AddChar Letter ℝ where
  toFun z := sign (dot v z.1 + c * z.2)
  map_zero_eq_one' := by simp
  map_add_eq_mul' z w := by
    simp only [Prod.fst_add, Prod.snd_add, dot_add_right, mul_add]
    rw [show dot v z.1 + dot v w.1 + (c * z.2 + c * w.2) =
      (dot v z.1 + c * z.2) + (dot v w.1 + c * w.2) by ring]
    exact sign_add _ _

def form (a z : Letter) : Bit := a.2 + z.2 + dot a.1 z.1

def R (a z : Letter) : Prop := form a z = 0

def tau (a : Letter) : Letter := (a.1, a.2 + 1)

def spin (a z : Letter) : ℝ := sign (form a z)

theorem bit_cases (a : Bit) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp [Bit]

theorem character_sum_one (v : Vector) : (∑ z : Letter, character v 1 z) = 0 := by
  apply AddChar.sum_eq_zero_iff_ne_zero.mpr
  intro h
  have hh := congrArg (fun f : AddChar Letter ℝ => f (0, 1)) h
  norm_num [character] at hh

theorem character_sum_zero (v : Vector) (hv : v ≠ 0) :
    (∑ z : Letter, character v 0 z) = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  have hi1 : v i = 1 := (bit_cases (v i)).resolve_left hi
  apply AddChar.sum_eq_zero_iff_ne_zero.mpr
  intro h
  have hh := congrArg (fun f : AddChar Letter ℝ => f (Pi.single i 1, 0)) h
  simp [character, dot, Pi.single_apply, mul_ite, hi1] at hh
  norm_num at hh

@[irreducible] def average (f : Letter → ℝ) : ℝ := (∑ z, f z) / Fintype.card Letter

theorem card_pos : (0 : ℝ) < Fintype.card Letter := by
  exact_mod_cast Fintype.card_pos

@[simp] theorem average_const (c : ℝ) : average (fun _ => c) = c := by
  unfold average
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ c card_pos.ne'

@[simp] theorem average_add (f g : Letter → ℝ) :
    average (fun z => f z + g z) = average f + average g := by
  unfold average
  rw [Finset.sum_add_distrib, add_div]

@[simp] theorem average_const_mul (c : ℝ) (f : Letter → ℝ) :
    average (fun z => c * f z) = c * average f := by
  unfold average
  rw [← Finset.mul_sum, mul_div_assoc]

@[simp] theorem average_character_one (v : Vector) :
    average (fun z => character v 1 z) = 0 := by
  unfold average
  rw [character_sum_one, zero_div]

theorem spin_character (a z : Letter) :
    spin a z = sign a.2 * character a.1 1 z := by
  change sign (a.2 + z.2 + dot a.1 z.1) = sign a.2 * sign (dot a.1 z.1 + 1 * z.2)
  rw [← sign_add]
  apply congrArg sign
  ring

@[simp] theorem average_spin (a : Letter) : average (spin a) = 0 := by
  change average (fun z => spin a z) = 0
  simp_rw [spin_character]
  rw [average_const_mul, average_character_one, mul_zero]

theorem spin_pair (a b z : Letter) :
    spin a z * spin b z = sign (a.2 + b.2) * character (a.1 + b.1) 0 z := by
  change sign (form a z) * sign (form b z) =
    sign (a.2 + b.2) * sign (dot (a.1 + b.1) z.1 + 0 * z.2)
  rw [← sign_add, ← sign_add]
  apply congrArg sign
  simp only [form, dot_add_left, zero_mul, add_zero]
  have hz : z.2 + z.2 = 0 := CharTwo.add_self_eq_zero _
  linear_combination hz

theorem spin_triple (a b d z : Letter) :
    spin a z * spin b z * spin d z =
      sign (a.2 + b.2 + d.2) * character (a.1 + b.1 + d.1) 1 z := by
  change sign (form a z) * sign (form b z) * sign (form d z) =
    sign (a.2 + b.2 + d.2) * sign (dot (a.1 + b.1 + d.1) z.1 + 1 * z.2)
  rw [← sign_add, ← sign_add, ← sign_add]
  apply congrArg sign
  simp only [form, dot_add_left, one_mul]
  have hz : z.2 + z.2 = 0 := CharTwo.add_self_eq_zero _
  linear_combination hz

@[simp] theorem average_spin_triple (a b d : Letter) :
    average (fun z => spin a z * spin b z * spin d z) = 0 := by
  simp_rw [spin_triple]
  rw [average_const_mul, average_character_one, mul_zero]

theorem spin_square (a z : Letter) : spin a z * spin a z = 1 := by
  unfold spin sign
  split_ifs <;> norm_num

theorem average_spin_pair_le (a b : Letter) :
    average (fun z => spin a z * spin b z) ≤ if a = b then 1 else 0 := by
  by_cases hab : a = b
  · subst b
    rw [show (if a = a then (1 : ℝ) else 0) = 1 by simp]
    simp only [spin_square, average_const, le_refl]
  · rw [ite_eq_right hab]
    simp_rw [spin_pair]
    by_cases hv : a.1 + b.1 = 0
    · have hx : a.1 = b.1 := by
        funext i
        have hi := congrFun hv i
        exact sub_eq_zero.mp (by rw [CharTwo.sub_eq_add]; exact hi)
      have hs : a.2 + b.2 ≠ 0 := by
        intro h
        have hb : a.2 = b.2 := sub_eq_zero.mp (by rw [CharTwo.sub_eq_add]; exact h)
        exact hab (Prod.ext hx hb)
      change average (fun z => sign (a.2 + b.2) * sign (dot (a.1 + b.1) z.1 + 0 * z.2)) ≤ 0
      simp only [hv, zero_dot, zero_mul, zero_add, sign_zero, mul_one, average_const]
      norm_num [sign, hs]
    · rw [average_const_mul]
      have hc : average (fun z => character (a.1 + b.1) 0 z) = 0 := by
        unfold average
        rw [character_sum_zero _ hv, zero_div]
      rw [hc, mul_zero]

theorem chance_average (P : Letter → Prop) :
    chance P = average (fun z => if P z then 1 else 0) := by
  unfold chance average
  apply congrArg (fun x : ℝ => x / (Fintype.card Letter : ℝ))
  simp only [Finset.sum_ite, Finset.sum_const,
    nsmul_eq_mul, mul_one, mul_zero, add_zero]

theorem single_indicator (a z : Letter) :
    (if R a z then (1 : ℝ) else 0) = (1 + spin a z) / 2 := by
  by_cases h : form a z = 0 <;> simp [R, spin, sign, h]

theorem triple_indicator (a b d z : Letter) :
    (8 : ℝ) * (if R a z ∧ R b z ∧ R d z then 1 else 0) =
      1 + spin a z + spin b z + spin d z +
      spin a z * spin b z + spin a z * spin d z + spin b z * spin d z +
      spin a z * spin b z * spin d z := by
  by_cases ha : form a z = 0 <;> by_cases hb : form b z = 0 <;>
    by_cases hd : form d z = 0 <;> norm_num [R, spin, sign, ha, hb, hd]

theorem single_chance (a : Letter) : chance (fun z => R a z) = 1 / 2 := by
  rw [chance_average]
  simp_rw [single_indicator]
  have hf : (fun z => (1 + spin a z) / 2) =
      (fun z => (1 / 2 : ℝ) * (1 + spin a z)) := by funext z; ring
  rw [hf, average_const_mul, average_add, average_const, average_spin]
  norm_num

theorem R_sym (a b : Letter) : R a b ↔ R b a := by
  have h : form a b = form b a := by
    unfold form
    rw [dot_comm]
    ring
  exact h.congr_left

theorem tau_inj : Function.Injective tau := by
  intro a b h
  apply Prod.ext
  · have hx : (tau a).1 = (tau b).1 := congrArg (fun x : Letter => x.1) h
    exact hx
  · have hh := congrArg Prod.snd h
    exact add_right_cancel hh

theorem R_excl (a b z : Letter) (ha : R a z) (hb : R b z) : tau a ≠ b := by
  intro h
  subst b
  have hf : form (tau a) z = form a z + 1 := by
    unfold form tau
    ring
  unfold R at ha hb
  rw [hf, ha, zero_add] at hb
  exact one_ne_zero hb

theorem letter_card : Fintype.card Letter = 2^512 := by
  simp only [Letter, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  norm_num

theorem one_add_nat_le_two_pow (n : ℕ) : (1 : ℝ) + n ≤ 2^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.cast_succ, pow_succ]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith

theorem triple_chance (a b d : Letter) :
    chance (fun z => R a z ∧ R b z ∧ R d z) ≤
      (2 : ℝ)^eqPairs a b d / 2^3 := by
  rw [chance_average]
  have hi := congrArg average (funext (fun z => triple_indicator a b d z))
  rw [average_const_mul] at hi
  simp only [average_add, average_const, average_spin, average_spin_triple, add_zero] at hi
  have hab := average_spin_pair_le a b
  have had := average_spin_pair_le a d
  have hbd := average_spin_pair_le b d
  have he : ((eqPairs a b d : ℕ) : ℝ) =
      (if a = b then 1 else 0) + (if a = d then 1 else 0) +
      (if b = d then 1 else 0) := by
    simp only [eqPairs, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hp := one_add_nat_le_two_pow (eqPairs a b d)
  rw [he] at hp
  norm_num only [show (2 : ℝ)^3 = 8 by norm_num]
  have ht : (8 : ℝ) * average (fun z =>
      if R a z ∧ R b z ∧ R d z then 1 else 0) ≤ (2 : ℝ)^eqPairs a b d := by
    calc
      _ = 1 + (average (fun z => spin a z * spin b z) +
          average (fun z => spin a z * spin d z) +
          average (fun z => spin b z * spin d z)) := by
        simpa only [add_assoc] using hi
      _ ≤ 1 + ((if a = b then 1 else 0) + (if a = d then 1 else 0) +
          (if b = d then 1 else 0)) := by
        gcongr
      _ ≤ _ := hp
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 8)).mpr
  rw [mul_comm]
  convert ht using 2
  apply congrArg average
  funext z
  by_cases h : R a z ∧ R b z ∧ R d z
  · simp only [ite_eq_left h]
  · simp only [ite_eq_right h]

end Binary

def binary : Alphabet Binary.Letter where
  card := Binary.letter_card
  R := Binary.R
  sym := Binary.R_sym
  τ := Binary.tau
  inj := Binary.tau_inj
  excl := Binary.R_excl
  single := Binary.single_chance
  triple := Binary.triple_chance

theorem binary_exists : ∃ (Ω : Type) (_ : Fintype Ω),
    Nonempty Ω ∧ Nonempty (Alphabet Ω) := by
  exact ⟨Binary.Letter, inferInstance, inferInstance, ⟨binary⟩⟩

end BC
