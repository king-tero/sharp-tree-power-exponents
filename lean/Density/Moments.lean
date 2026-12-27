import Density.MomentsWords
/-! Uniform incidence tests and a high-moment bound for all injective row lists. -/
noncomputable section
namespace Density
open BC Finset
open scoped Classical

theorem single_test {q D L : ℕ} (hq : 0<q) (hD : 0<D)
    (x : BC.Word (Row q D) L) :
    BC.chance (fun z => test x z) = 1/(q:ℝ)^L := by
  let : Nonempty (Fin D) := ⟨⟨0,hD⟩⟩
  let : Nonempty (Fin q) := ⟨⟨0,hq⟩⟩
  have hi (y : Row q D) : chance (fun z => incidence y z) = 1/(q:ℝ) := by
    unfold incidence
    have hp := chance_prod (fun i : Fin D => fun z : Fin q => y i = z)
    have he (i : Fin D) : chance (fun z : Fin q => y i = z) = 1/(q:ℝ) := by
      simpa only [eq_comm, Fintype.card_fin] using chance_eq (y i)
    simp only [he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hp
    convert hp using 1
    exact (mul_div_cancel_left₀ _ (by exact_mod_cast hD.ne')).symm
  unfold test
  calc
    chance (fun z : Word (Query q D) L => ∀ h, incidence (x h) (z h)) =
        ∏ h : Fin L, chance (fun z => incidence (x h) z) := by
      convert chance_pi (ι := Fin L) (α := Query q D) (fun h z => incidence (x h) z) using 2
    _ = _ := by simp only [hi, prod_const, card_univ, Fintype.card_fin, one_div_pow]


theorem safe_bound (I : Type) [Fintype I] (a b : ℕ) (hb : 0 < b) :
    ∃ D₀ : ℕ, ∀ D ≥ D₀, 0 < D → ∀ L : ℕ, 0 < L →
      chance (fun x : Rows (2^b) D L (2^(a*L)) => ¬Safe I x) ≤
        1 / (2:ℝ)^(b*L+3) := by
  let R := a*Fintype.card I+b+5
  refine ⟨R^2*(2^b)^(Fintype.card I*R), ?_⟩
  intro D hlarge hD L hL
  have hq : 0<2^b := by positivity
  have hR : 0<R := by dsimp [R]; omega
  let : Nonempty (Fin (2^b)) := ⟨⟨0,hq⟩⟩
  let P : (I → Fin (2^(a*L))) → Rows (2^b) D L (2^(a*L)) → Prop :=
    fun f x => Function.Injective f ∧
      (2:ℝ)^L/((2^b : ℕ):ℝ)^(Fintype.card I*L) < wordProb (fun i => x (f i))
  have hcover : ∀ x : Rows (2^b) D L (2^(a*L)), ¬Safe I x → ∃ f, P f x := by
    intro x hx
    simp only [Safe, not_forall, not_le] at hx
    obtain ⟨f,hf,hbad⟩ := hx
    exact ⟨f,hf,hbad⟩
  have hp (f : I → Fin (2^(a*L))) :
      chance (P f) ≤ 1/(2:ℝ)^((R-1)*L) := by
    by_cases hf : Function.Injective f
    · have he : chance (P f) =
          chance (fun y : I → Word (Row (2^b) D) L =>
            (2:ℝ)^L/((2^b : ℕ):ℝ)^(Fintype.card I*L) < wordProb y) := by
        have hh := chance_proj (α := Word (Row (2^b) D) L) hf
          (fun y : I → Word (Row (2^b) D) L => (2:ℝ)^L/((2^b : ℕ):ℝ)^(Fintype.card I*L) < wordProb y)
        simp only [P, hf, true_and]
        convert hh using 2
      rw [he]
      exact word_tail hq hD hR hlarge
    · rw [chance_never (fun _ hx => hf hx.1)]
      positivity
  calc
    _ ≤ chance (fun x => ∃ f, P f x) := chance_mono hcover
    _ ≤ (Fintype.card (I → Fin (2^(a*L))) : ℝ) *
        (1/(2:ℝ)^((R-1)*L)) := chance_some_le P hp
    _ = 1/(2:ℝ)^((b+4)*L) := by
      simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
        ← pow_mul]
      have hr : R-1 = a*Fintype.card I+b+4 := by dsimp [R]
      have he : (R-1)*L = (a*L)*Fintype.card I+(b+4)*L := by rw [hr]; ring
      rw [he, pow_add]
      field_simp
    _ ≤ 1/(2:ℝ)^(b*L+3) := by
      apply one_div_le_one_div_of_le (by positivity)
      apply pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2)
      have hh : 3≤4*L := by omega
      nlinarith

end Density
