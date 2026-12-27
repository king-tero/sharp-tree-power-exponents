import Filters.Pattern
import Incidence.Count

noncomputable section
namespace Filters
open BC Incidence Finset
open scoped Classical

def prob (b : ℕ) : ℝ := 1/(2:ℝ)^b

lemma prob_pos (b : ℕ) : 0 < prob b := by unfold prob; positivity
lemma prob_le (b : ℕ) : prob b ≤ 1 :=
  (div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))

variable {Ω : Type} [Fintype Ω]

def cone (R : Ω → Ω → Prop) (B : Finset Ω) : Finset Ω :=
  univ.filter fun x => ∀ y ∈ B, ∃ z, R y z ∧ R x z

def common {h : ℕ} (R : Ω → Ω → Prop) (w : Fin h → Ω) : Finset Ω :=
  univ.filter fun x => ∀ i, R (w i) x

def vol (S : Finset Ω) := (S.card:ℝ)/Fintype.card Ω
def capped (b r : ℕ) (S : Finset Ω) : ℝ := max (vol S) (prob b ^ r)

structure Law (Ω : Type) [Fintype Ω] (b v κ r J : ℕ) where
  R : Ω → Ω → Prop
  sym : ∀ x y, R x y ↔ R y x
  single : ∀ x, chance (R x) = prob b
  rare : ∀ h : ℕ, h ≤ r →
    chance (fun w : Fin h → Ω => vol (common R w) ≠ prob b ^ h) ≤ prob b ^ (r*J)
  large : ∀ B : Finset Ω, prob b ^ κ ≤ vol B →
    vol (cone R B) ≤ (2:ℝ)^v * prob b

  count : ∀ (P : Pattern), P.price ≤ r → ∀ S : P.V → Finset Ω,
    chance (placements R S P.edges) ≤
      2 * prob b ^ P.edges.card * ∏ i, capped b r (S i)

variable {b v κ r J c k L : ℕ}

def allowed (R : Ω → Ω → Prop) (h : ℕ) (w : Fin (slots c h) → Ω) : Finset Ω :=
  if h = 0 then cone R (univ.image w) else common R w

def wordCap {n : ℕ} (R : Ω → Ω → Prop) (b r : ℕ) (w : Fin n → Word Ω L) :=
  ∏ i, capped b r (common R (fun t => w t i))

def vertexCap (R : Ω → Ω → Prop) (b r h : ℕ) (w : Fin (slots c h) → Word Ω L) :=
  ∏ i, capped b r (allowed (c:=c) R h (fun t => w t i))

def acceptable (R : Ω → Ω → Prop) (b r h : ℕ) (w : Fin (slots c h) → Word Ω L) :=
  h ≠ 0 → wordCap R b r w ≤ (2*(prob b)^h)^L

def fee (R : Ω → Ω → Prop) (b r h k : ℕ) (w : Fin (slots c h) → Word Ω L) :=
  if acceptable (c:=c) R b r h w then vertexCap (c:=c) R b r h w ^ k else 0

end Filters
