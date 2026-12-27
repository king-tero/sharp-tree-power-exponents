import Density.MomentsCoordinate
noncomputable section
namespace Density
open BC Finset
open scoped Classical

variable {I : Type} [Fintype I] {q D L : ℕ}

def wordProb (x : I → Word (Row q D) L) : ℝ :=
  chance (fun z : Word (Query q D) L => ∀ i, test (x i) z)

omit [Fintype I] in
lemma wordProb_prod (x : I → Word (Row q D) L) :
    wordProb x = ∏ h : Fin L, coord (fun i => x i h) := by
  unfold wordProb
  have he : (fun z : Word (Query q D) L => ∀ i, test (x i) z) =
      (fun z : Word (Query q D) L => ∀ h i, incidence (x i h) (z h)) := by
    funext z
    exact propext ⟨fun hh h i => hh i h, fun hh i h => hh h i⟩
  rw [he]
  convert chance_pi (ι := Fin L) (α := Query q D)
    (fun h z => ∀ i, incidence (x i h) z) using 2
  rfl

lemma word_moment (hq : 0<q) (hD : 0<D) (R : ℕ)
    (hlarge : R^2*q^(Fintype.card I*R) ≤ D) :
    avg (fun x : I → Word (Row q D) L => wordProb x ^ R) ≤
      (2/(q:ℝ)^(Fintype.card I*R))^L := by
  calc
    _ = avg (fun x : I → Word (Row q D) L =>
        ∏ h : Fin L, coord (fun i => x i h)^R) := by
      congr 1
      funext x
      rw [wordProb_prod, prod_pow]
    _ = avg (fun x : Fin L → I → Row q D => ∏ h, coord (x h)^R) := by
      exact (avg_equiv (Equiv.piComm (fun (_ : I) (_ : Fin L) => Row q D)).symm
        (fun x : I → Word (Row q D) L => ∏ h : Fin L, coord (fun i => x i h)^R)).symm
    _ = ∏ _h : Fin L, avg (fun x : I → Row q D => coord x^R) := by
      convert avg_pi (fun _h : Fin L => fun x : I → Row q D => coord x^R) using 2
    _ ≤ ∏ _h : Fin L, 2/(q:ℝ)^(Fintype.card I*R) := by
      apply prod_le_prod₀
      · intro _ _
        exact avg_nonneg (fun _ => pow_nonneg (chance_nonneg _) R)
      · intro _ _
        exact coord_moment_small hq hD R hlarge
    _ = _ := by rw [prod_const, card_univ, Fintype.card_fin]

lemma word_tail (hq : 0<q) (hD : 0<D) {R : ℕ} (hR : 0<R)
    (hlarge : R^2*q^(Fintype.card I*R) ≤ D) :
    chance (fun x : I → Word (Row q D) L =>
      (2:ℝ)^L/(q:ℝ)^(Fintype.card I*L) < wordProb x) ≤
      1/(2:ℝ)^((R-1)*L) := by
  let : Nonempty (Fin q) := ⟨⟨0,hq⟩⟩
  let c := (2:ℝ)^L/(q:ℝ)^(Fintype.card I*L)
  have hc : 0<c := by dsimp [c]; positivity
  have hmono : chance (fun x : I → Word (Row q D) L => c < wordProb x) ≤
      chance (fun x : I → Word (Row q D) L => c^R < wordProb x^R) := by
    apply chance_mono
    intro x hx
    exact pow_lt_pow_left₀ hx hc.le hR.ne'
  calc
    _ ≤ avg (fun x : I → Word (Row q D) L => wordProb x^R) / c^R :=
      hmono.trans (chance_markov _ (fun _ => pow_nonneg (chance_nonneg _) R) (pow_pos hc R))
    _ ≤ (2/(q:ℝ)^(Fintype.card I*R))^L / c^R :=
      div_le_div_of_nonneg_right (word_moment hq hD R hlarge) (pow_nonneg hc.le R)
    _ = _ := by
      dsimp [c]
      rw [div_pow, div_pow, ← pow_mul, ← pow_mul, ← pow_mul]
      have he : (Fintype.card I*R)*L = (Fintype.card I*L)*R := by ring
      rw [he]
      have hr : R = 1+(R-1) := by omega
      have he2 : L*R = L+(R-1)*L := by
        calc
          L*R = L*(1+(R-1)) := by rw [← hr]
          _ = _ := by ring
      rw [he2, pow_add]
      field_simp

end Density
