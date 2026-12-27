import Density.RecipeChains
import Mathlib.Data.Nat.ModEq

/-! Residues of a density in lowest terms give all possible terminal loads. -/
noncomputable section
namespace Density
open Finset
open scoped Classical

def Grid (b : ℕ) (x : ℝ) : Prop := ∃ z : ℤ, (b:ℝ)*x = (z:ℝ)

namespace Grid
variable {b : ℕ} {x y : ℝ}

theorem nat (b n : ℕ) : Grid b n := by
  refine ⟨↑(b*n),?_⟩
  push_cast
  rfl

theorem zero (b : ℕ) : Grid b 0 := ⟨0,by simp⟩
theorem one (b : ℕ) : Grid b 1 := ⟨b,by simp⟩

theorem add (h : Grid b x) (k : Grid b y) : Grid b (x+y) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨c,hc⟩ := k
  exact ⟨a+c, by rw [mul_add,ha,hc,Int.cast_add]⟩

theorem sub (h : Grid b x) (k : Grid b y) : Grid b (x-y) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨c,hc⟩ := k
  exact ⟨a-c, by rw [mul_sub,ha,hc,Int.cast_sub]⟩

theorem sum {I : Type} {f : I → ℝ} (s : Finset I) (h : ∀ i, Grid b (f i)) :
    Grid b (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero _
  | @insert i s hi ih => rw [sum_insert hi]; exact (h i).add ih
end Grid


theorem grid_chain {ρ t : ℝ} {p b : ℕ} (hρ : 2 ≤ ρ)
    (hb : 0 < b) (hpb : Nat.Coprime p b) (hr : (b:ℝ)*ρ = p)
    (ht₀ : 0 < t) (ht₁ : t < 1) (ht : Grid b t) :
    ∃ P : Chain ρ 0 t, P.marked ∧
      ∀ j : Fin P.len, 0 < P.load (j.val+1) ∧ P.load (j.val+1) < 1 := by
  obtain ⟨q,hq⟩ := ht
  have hbr : (0:ℝ) < b := by exact_mod_cast hb
  have hq₀ : 0 < q := by
    have h : (0:ℝ)< q := hq ▸ mul_pos hbr ht₀
    exact_mod_cast h
  have hq₁ : q < b := by
    have h : (q:ℝ)< b := by rw [← hq]; exact mul_lt_of_lt_one_right hbr ht₁
    exact_mod_cast h
  let m := b-q.toNat
  have hm₀ : 0 < m := by dsimp [m]; omega
  have hm₁ : m < b := by dsimp [m]; omega
  let f : Fin b → Fin b := fun n => ⟨(p*n.val)%b, Nat.mod_lt _ hb⟩
  have hf : Function.Injective f := by
    intro n n' e
    have hm : p*n.val ≡ p*n'.val [MOD b] := congrArg Fin.val e
    exact Fin.ext ((hm.cancel_left_of_coprime hpb.symm.gcd_eq_one).eq_of_lt_of_lt n.isLt n'.isLt)
  obtain ⟨n,hn⟩ := Finite.surjective_of_injective hf ⟨m,hm₁⟩
  have he : (p*n.val)%b = m := congrArg Fin.val hn
  have hn₀ : 0 < n.val := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero, Nat.zero_mod] at he
    omega

  let j := (p*n.val)/b+1
  have hj : p*n.val + q.toNat = b*j := by
    have h := Nat.mod_add_div (p*n.val) b
    rw [he] at h
    unfold j
    rw [Nat.mul_add, Nat.mul_one]
    unfold m at h
    omega
  refine strict_chain_of_integral hρ n.val hn₀ ht₀ ht₁ j ?_ ?_
  · have hcast : (p:ℝ)*(n.val:ℝ) + (q.toNat:ℝ) = (b:ℝ)*j := by exact_mod_cast hj
    have hq' : (q.toNat:ℝ)=(q:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hq₀.le
    rw [hq',← hq,← hr] at hcast
    apply mul_left_cancel₀ hbr.ne'
    push_cast
    linarith
  · intro i hi hle z hz
    have hz' : (p:ℝ)*i = (b:ℝ)*z := by rw [← hr, ← hz]; ring
    have he' : ((p*i:ℕ):ℤ)=(b:ℤ)*z := by exact_mod_cast hz'
    have hd : b ∣ p*i := Int.natCast_dvd_natCast.mp ⟨z,he'⟩
    have := Nat.le_of_dvd hi (hpb.symm.dvd_of_dvd_mul_left hd)
    omega

end Density

