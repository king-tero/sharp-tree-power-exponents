import Counterexample.Averaging
import Counterexample.Counts

/-! Two independent exposures. -/
noncomputable section
namespace BC
open Finset
open scoped Classical

abbrev PairWords (Ω : Type) (L N : ℕ) := ClassWords Ω L N × ClassWords Ω L N

variable {Ω : Type} [Fintype Ω] [Nonempty Ω] {L N c k t : ℕ} (A : Alphabet Ω)

def edges (w : PairWords Ω L N) (i j : Fin N) : Prop :=
  links A.R (w.1 i) (w.2 j)

def feasible (f : Near c k → Fin N) (x : ClassWords Ω L N) : Prop :=
  compatible A.τ (fun i : Fin c => x (f (.inl (.inl i))))
    (fun j : Fin k => x (f (.inr j)))

def meets (f : Near c k → Fin N) (x : ClassWords Ω L N) (p : Far k)
    (z : Word Ω L) : Prop :=
  links A.R (x (f (.inr p.1))) z ∧
  links A.R (x (f (.inl (.inr (p.2, 0))))) z ∧
  links A.R (x (f (.inl (.inr (p.2, 1))))) z

def hit (t : ℕ) (a : Assignment c k N) (w : PairWords Ω L N) : Prop :=
  (Function.Injective a.1 ∧ Function.Injective a.2 ∧ good t w.1 ∧ feasible A a.1 w.1) ∧
    ∀ p : Far k, meets A a.1 w.1 p (w.2 (a.2 p))

omit [Nonempty Ω] in
lemma trace_hit (w : PairWords Ω L N) (h : trace c k (edges A w)) (hg : good t w.1) :
    ∃ a : Assignment c k N, hit A t a w := by
  obtain ⟨f,g,hf,hg',hcom,htri⟩ := h
  refine ⟨(f,g), ⟨hf, hg', hg, ?_⟩, htri⟩
  intro i j h
  obtain ⟨z, hu, hv⟩ := hcom i j
  exact A.excl _ _ _ (hu h) (hv h)


lemma edge_probability (hs : ∀ x : Word Ω L, chance (fun z => links A.R x z) = 1 / (2:ℝ)^L)
    (p : Fin N × Fin N) :
    chance (fun w : PairWords Ω L N => edges A w p.1 p.2) = 1 / (2:ℝ)^L := by
  apply chance_fiber (fun x y : ClassWords Ω L N => links A.R (x p.1) (y p.2))
  intro x
  convert (chance_at p.2 (fun z => links A.R (x p.1) z)).trans (hs _) using 2

variable
  (htri : ∀ {x : ClassWords Ω L N}, good t x → ∀ {a b d : Fin N}, a ≠ b → a ≠ d → b ≠ d →
    chance (fun z => links A.R (x a) z ∧ links A.R (x b) z ∧ links A.R (x d) z) ≤
      1 / (2:ℝ)^(189*t))
  (hfeas : ∀ {f : Near c k → Fin N}, Function.Injective f →
    chance (feasible (L := L) A f) ≤ (2:ℝ)^(Fintype.card Ω * L) / 2^(3*c*L))

include htri in
lemma hub_prob {f : Near c k → Fin N} {g : Far k → Fin N} (hf : Function.Injective f)
    (hg : Function.Injective g) {x : ClassWords Ω L N} (hx : good t x) :
    chance (fun y : ClassWords Ω L N => ∀ p : Far k, meets A f x p (y (g p))) ≤
      (1 / (2:ℝ)^(189*t))^(k*2) := by
  have eq : chance (fun y : ClassWords Ω L N => ∀ p : Far k, meets A f x p (y (g p))) =
      ∏ p, chance (meets A f x p) := by
    convert chance_inj hg (meets A f x) using 2
  rw [eq]
  have h (p : Far k) : chance (meets A f x p) ≤ 1 / (2:ℝ)^(189*t) := by
    apply htri hx
    · exact hf.ne (by simp)
    · exact hf.ne (by simp)
    · exact hf.ne (by simp)
  calc
    _ ≤ ∏ _ : Far k, 1 / (2:ℝ)^(189*t) :=
        Finset.prod_le_prod₀ (fun _ _ => chance_nonneg _) (fun p _ => h p)
    _ = _ := by simp [Far]

include htri hfeas in
lemma hit_prob (a : Assignment c k N) :
    chance (hit (L := L) A t a) ≤ ((2:ℝ)^(Fintype.card Ω * L) / 2^(3*c*L)) *
      (1 / (2:ℝ)^(189*t))^(k*2) := by
  by_cases hf : Function.Injective a.1
  · let P := fun x : ClassWords Ω L N => Function.Injective a.1 ∧ Function.Injective a.2 ∧
      good t x ∧ feasible A a.1 x
    let Q := fun x y : ClassWords Ω L N => ∀ p : Far k, meets A a.1 x p (y (a.2 p))
    have hu : ∀ x, P x → chance (Q x) ≤ (1 / (2:ℝ)^(189*t))^(k*2) :=
      fun _ he => hub_prob A htri hf he.2.1 he.2.2.1
    refine (chance_cut P Q hu).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact (chance_mono (Q := feasible A a.1) (fun _ h => h.2.2.2)).trans (hfeas hf)
  · rw [chance_never (fun _ h => hf h.1.1)]
    positivity

include htri hfeas in
theorem oriented_prob
    (hbad : chance (fun x : ClassWords Ω L N => ¬good t x) ≤ 1 / (2:ℝ)^(188*t)) :
    chance (fun w : PairWords Ω L N => trace c k (edges A w)) ≤
      1 / (2:ℝ)^(188*t) + cost (Fintype.card Ω) c k N L t := by
  let B := fun w : PairWords Ω L N => ¬good t w.1
  let F := fun a : Assignment c k N => hit (L := L) A t a
  have hsub : chance (fun w : PairWords Ω L N => trace c k (edges A w)) ≤
      chance (fun w => B w ∨ ∃ a, F a w) := by
    apply chance_mono
    intro w hw
    by_cases hg : good t w.1
    · exact Or.inr (trace_hit A w hw hg)
    · exact Or.inl hg
  refine (hsub.trans (chance_or B _)).trans (add_le_add ?_ ?_)
  · let P := fun x : ClassWords Ω L N => ¬good t x
    have hm : chance B = chance P := by
      refine (chance_equiv (Equiv.prodComm _ _) B).symm.trans ?_
      exact chance_fiber (fun _ y : ClassWords Ω L N => P y) (fun _ => rfl)
    exact hm.le.trans hbad
  · have h := chance_some_le F (hit_prob A htri hfeas)
    rw [assignment_card, Nat.cast_pow] at h
    exact h

end BC
