import Filters.Events
import Counterexample.Averaging

noncomputable section
namespace Filters
open Finset BC
open scoped Classical

variable {Ω : Type} [Fintype Ω] [Nonempty Ω] {b v κ r J L N : ℕ}

omit [Nonempty Ω] in
lemma single_word_probability (A : Law Ω b v κ r J) (y : Word Ω L) :
    chance (fun z => links A.R y z)=(prob b)^L := by
  have he := chance_pi (ι := Fin L) (α := Ω) (fun i z => A.R (y i) z)
  simp only [A.single,prod_const,card_univ,Fintype.card_fin] at he
  convert he using 2
  rfl

lemma pair_word_probability (A : Law Ω b v κ r J) :
    chance (fun z : Word Ω L × Word Ω L => links A.R z.1 z.2)=(prob b)^L := by
  exact chance_fiber (fun y z : Word Ω L => links A.R y z) (single_word_probability A)

lemma edge_probability (A : Law Ω b v κ r J) (i j : Fin N) :
    chance (fun x : Trial Ω L N => edge A.R x i j)=(prob b)^L := by
  let f : Fin 2 → Ind N := fun a => if a=0 then .inl i else .inr j
  have hf : Function.Injective f := by
    intro a d he
    fin_cases a <;> fin_cases d <;> simp_all [f]
  let P : (Fin 2 → Word Ω L) → Prop := fun z => links A.R (z 0) (z 1)
  calc
    _ = chance P := by
      have he := chance_proj (α := Word Ω L) hf P
      simp only [P,f,ite_true,Fin.isValue,one_ne_zero,ite_false] at he
      convert he using 2
      rfl
    _ = chance (fun z : Word Ω L × Word Ω L => links A.R z.1 z.2) := by
      simpa [P,finTwoArrowEquiv] using
        (chance_equiv (finTwoArrowEquiv (Word Ω L)).symm P).symm
    _ = _ := pair_word_probability A

end Filters
