import Density.MomentsAux
noncomputable section
namespace Density
open BC Finset
open scoped Classical

variable {I : Type} [Fintype I] {q D : ℕ}

def coord (x : I → Row q D) : ℝ :=
  chance (fun z : Query q D => ∀ i, incidence (x i) z)

lemma fixed_queries {R : ℕ} (hq : 0<q) (z : Fin R → Query q D)
    (hz : Function.Injective (fun j => (z j).1)) :
    chance (fun x : I → Row q D => ∀ j i, incidence (x i) (z j)) =
      1/(q:ℝ)^(Fintype.card I*R) := by
  let : Nonempty (Fin q) := ⟨⟨0,hq⟩⟩
  have hi : chance (fun x : Row q D => ∀ j, incidence x (z j)) = 1/(q:ℝ)^R := by
    have hh := chance_inj hz (fun j a => a=(z j).2)
    simp only [chance_eq, Fintype.card_fin, prod_const, card_univ, one_div_pow] at hh
    convert hh using 2
    rfl
  have he : (fun x : I → Row q D => ∀ j i, incidence (x i) (z j)) =
      (fun x : I → Row q D => ∀ i j, incidence (x i) (z j)) := by
    funext x
    exact propext ⟨fun h i j => h j i, fun h j i => h i j⟩
  rw [he]
  have hh := chance_pi (fun _ : I => fun x : Row q D => ∀ j, incidence x (z j))
  simp only [hi, prod_const, card_univ, div_pow, one_pow, ← pow_mul] at hh
  convert hh using 2
  rw [Nat.mul_comm]

lemma coord_moment (hq : 0<q) (hD : 0<D) (R : ℕ) :
    avg (fun x : I → Row q D => coord x ^ R) ≤
      1/(q:ℝ)^(Fintype.card I*R) + (R:ℝ)^2/D := by
  let : Nonempty (Fin q) := ⟨⟨0,hq⟩⟩
  let : Nonempty (Fin D) := ⟨⟨0,hD⟩⟩
  unfold coord
  rw [chance_moment]
  let c := 1/(q:ℝ)^(Fintype.card I*R)
  have hp (z : Fin R → Query q D) :
      chance (fun x : I → Row q D => ∀ j i, incidence (x i) (z j)) ≤
        c + if ¬Function.Injective (fun j => (z j).1) then 1 else 0 := by
    by_cases hz : Function.Injective (fun j => (z j).1)
    · rw [fixed_queries hq z hz]
      simp [c, hz]
    · have hc : 0≤c := by positivity
      simpa only [hz, not_false_eq_true, ite_true] using
        (chance_le_one (fun x : I → Row q D => ∀ j i, incidence (x i) (z j))).trans
          (show (1:ℝ)≤c+1 by linarith)
  refine (avg_mono hp).trans ?_
  rw [avg_add, avg_const]
  have hind : avg (fun z : Fin R → Query q D =>
      if ¬Function.Injective (fun j => (z j).1) then (1:ℝ) else 0) =
      chance (fun z : Fin R → Query q D => ¬Function.Injective (fun j => (z j).1)) := by
    convert avg_indicator (fun z : Fin R → Query q D =>
      ¬Function.Injective (fun j => (z j).1)) using 2
    funext z
    by_cases h : ¬Function.Injective (fun j => (z j).1) <;> simp only [h, ite_false]
  rw [hind]
  apply add_le_add le_rfl
  have he := chance_first (α := Fin D) (β := Fin q) (ι := Fin R)
    (fun f => ¬Function.Injective f)
  have he' : chance (fun z : Fin R → Query q D =>
      ¬Function.Injective (fun j => (z j).1)) =
      chance (fun f : Fin R → Fin D => ¬Function.Injective f) := by
    convert he using 2
  rw [he']
  convert (chance_noninjective (ι := Fin R) (α := Fin D)) using 2 <;>
    simp only [Fintype.card_fin]

lemma coord_moment_small (hq : 0<q) (hD : 0<D) (R : ℕ)
    (hlarge : R^2*q^(Fintype.card I*R) ≤ D) :
    avg (fun x : I → Row q D => coord x ^ R) ≤
      2/(q:ℝ)^(Fintype.card I*R) := by
  have hc := coord_moment (I := I) hq hD R
  have hd : (0:ℝ)<D := by exact_mod_cast hD
  have hq' : (0:ℝ)<q := by exact_mod_cast hq
  have he : (R:ℝ)^2/(D:ℝ) ≤ 1/(q:ℝ)^(Fintype.card I*R) := by
    apply (div_le_div_iff₀ hd (pow_pos hq' _)).mpr
    simpa only [one_mul, Nat.cast_mul, Nat.cast_pow] using
      (Nat.cast_le (α := ℝ)).mpr hlarge
  calc
    _ ≤ 1/(q:ℝ)^(Fintype.card I*R) + 1/(q:ℝ)^(Fintype.card I*R) :=
      hc.trans (add_le_add le_rfl he)
    _ = _ := by ring

end Density
