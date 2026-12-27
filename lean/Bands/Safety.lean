import Bands.Random

noncomputable section
namespace Bands
open Density BC Finset
open scoped Classical

theorem safe_bound_slack (I : Type) [Fintype I] (a b s : ℕ) (hb : 0<b) :
    ∃ D₀ : ℕ, ∀ D≥D₀, 0<D → ∀ L : ℕ,0<L →
      chance (fun x : Rows (2^b) D L (2^(a*L)) => ¬Safe I x)≤
        1/(2:ℝ)^(b*L+3+s) := by
  let R := a*Fintype.card I+b+s+5
  refine ⟨R^2*(2^b)^(Fintype.card I*R),?_⟩
  intro D hlarge hD L hL
  have hq : 0<2^b := by positivity
  have hR : 0<R := by dsimp [R]; omega
  let : Nonempty (Fin (2^b)) := ⟨⟨0,hq⟩⟩
  let P : (I→Fin (2^(a*L)))→Rows (2^b) D L (2^(a*L))→Prop :=
    fun f x => Function.Injective f ∧
      (2:ℝ)^L/((2^b:ℕ):ℝ)^(Fintype.card I*L)<wordProb (fun i => x (f i))
  have hcover : ∀ x : Rows (2^b) D L (2^(a*L)),¬Safe I x→∃ f,P f x := by
    intro x hx
    simp only [Safe,not_forall,not_le] at hx
    obtain ⟨f,hf,hbad⟩ := hx
    exact ⟨f,hf,hbad⟩
  have hp (f : I→Fin (2^(a*L))) : chance (P f)≤1/(2:ℝ)^((R-1)*L) := by
    by_cases hf : Function.Injective f
    · have he : chance (P f)=chance (fun y : I→Word (Row (2^b) D) L =>
          (2:ℝ)^L/((2^b:ℕ):ℝ)^(Fintype.card I*L)<wordProb y) := by
        have hh := chance_proj (α:=Word (Row (2^b) D) L) hf
          (fun y : I→Word (Row (2^b) D) L =>
            (2:ℝ)^L/((2^b:ℕ):ℝ)^(Fintype.card I*L)<wordProb y)
        simp only [P,hf,true_and]
        convert hh using 2
      rw [he]
      exact word_tail hq hD hR hlarge
    · rw [chance_never (fun _ hx => hf hx.1)]
      positivity
  calc
    _ ≤ chance (fun x => ∃ f,P f x) := chance_mono hcover
    _ ≤ (Fintype.card (I→Fin (2^(a*L))):ℝ)*(1/(2:ℝ)^((R-1)*L)) := chance_some_le P hp
    _ = 1/(2:ℝ)^((b+s+4)*L) := by
      simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,←pow_mul]
      have hr : R-1=a*Fintype.card I+b+s+4 := by dsimp [R]
      have he : (R-1)*L=(a*L)*Fintype.card I+(b+s+4)*L := by rw [hr]; ring
      rw [he,pow_add]
      field_simp
    _ ≤ 1/(2:ℝ)^(b*L+3+s) := by
      apply one_div_le_one_div_of_le (by positivity)
      apply pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2)
      have hh : s+3≤(s+4)*L := by nlinarith
      nlinarith

theorem unsafe_bound (B : Pattern)
    (a b : ℕ) (hb : 0<b) :
    ∃ D₀ : ℕ,∀ D≥D₀,0<D→∀ L : ℕ,0<L→
      BC.chance (fun v : Density.Trial (2^b) D L (2^(a*L)) => ¬regular B v.1)≤
        1/(2:ℝ)^(b*L+3) := by
  have hall (y : B.Y) := safe_bound_slack (B.Input y) a b B.ny hb
  choose bound hbound using hall
  refine ⟨Finset.univ.sup bound,?_⟩
  intro D hlarge hD L hL
  have hq : 0<2^b := Nat.two_pow_pos b
  let : Nonempty (Fin (2^b)) := ⟨⟨0,hq⟩⟩
  let : Nonempty (Fin D) := ⟨⟨0,hD⟩⟩
  have hp (y : B.Y) :
      chance (fun x : Rows (2^b) D L (2^(a*L)) => ¬Safe (B.Input y) x)≤
        1/(2:ℝ)^(b*L+3+B.ny) :=
    hbound y D ((Finset.le_sup (Finset.mem_univ y)).trans hlarge) hD L hL
  let P := fun x : Rows (2^b) D L (2^(a*L)) => ¬regular B x
  have he : chance (fun v : Trial (2^b) D L (2^(a*L)) => ¬regular B v.1)=chance P := by
    refine (chance_equiv (Equiv.prodComm _ _) _).symm.trans ?_
    exact chance_fiber (fun (_ : Queries (2^b) D L (2^(a*L))) x => P x) (fun _ => rfl)
  rw [he]
  have hn : (B.ny:ℝ)≤(2:ℝ)^B.ny := by
    exact_mod_cast (show B.ny≤2^B.ny from Nat.lt_two_pow_self.le)
  calc
    chance P ≤ chance (fun x : Rows (2^b) D L (2^(a*L)) => ∃ y : B.Y,¬Safe (B.Input y) x) :=
      chance_mono (fun x hx => by simpa only [P,regular,not_forall] using hx)
    _ ≤ (Fintype.card B.Y:ℝ)*(1/(2:ℝ)^(b*L+3+B.ny)) := chance_some_le _ hp
    _ ≤ (2:ℝ)^B.ny*(1/(2:ℝ)^(b*L+3+B.ny)) :=
      mul_le_mul_of_nonneg_right hn (by positivity)
    _ = 1/(2:ℝ)^(b*L+3) := by rw [pow_add]; field_simp

end Bands
