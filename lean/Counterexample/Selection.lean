import Counterexample.Experiment
import Counterexample.Extract
import Counterexample.Padding

/-! Ordinary, unoriented avoidance. The two orientations are interchanged
by an exact symmetry of the sample space. -/
noncomputable section
namespace BC
open BalancedTreePowers Finset
open scoped Classical

variable {Ω : Type} [Fintype Ω] [Nonempty Ω] {L N c k t n : ℕ} (A : Alphabet Ω)

omit [Nonempty Ω] in
lemma swap_edges (w : PairWords Ω L N) :
    (fun i j => edges A w j i) = edges A w.swap := by
  funext i j
  exact propext (forall_congr' fun h => A.sym (w.1 j h) (w.2 i h))

omit [Nonempty Ω] in
lemma either_side (hc : 0 < c) (hk : 0 < k) :
    chance (fun w : PairWords Ω L N =>
      HasCopy (host (edges A w)) ((tree c).treePowerGraph k)) ≤
    chance (fun w : PairWords Ω L N => trace c k (edges A w)) +
      chance (fun w : PairWords Ω L N => trace c k (edges A w)) := by
  let P := fun w : PairWords Ω L N => trace c k (edges A w)
  refine (chance_mono (Q := fun w => P w ∨ P w.swap) ?_).trans ?_
  · intro w hw
    have h := trace_of_copy hc hk (edges A w) hw
    rw [swap_edges] at h
    exact h
  · refine (chance_or P (fun w => P w.swap)).trans ?_
    exact (add_le_add le_rfl (chance_equiv (Equiv.prodComm _ _) P).le)

theorem select_host
    (hN : N = 2^(130*t)) (hL : L = 64*t) (ht : 0 < t)
    (hc : c = 4 * Fintype.card Ω) (hk : k = 3*c) (hn : 2*N ≤ n)
    (hs : ∀ x : Word Ω L, chance (fun z => links A.R x z) = 1 / (2:ℝ)^L)
    (ho : chance (fun w : PairWords Ω L N => trace c k (edges A w)) ≤
      1 / (2:ℝ)^(188*t) + cost (Fintype.card Ω) c k N L t) :
    (N:ℝ)^2 * ((1 / (2:ℝ)^L) / 2) ≤ (ex n ((tree c).treePowerGraph k) : ℝ) := by
  have hQ : 16 ≤ Fintype.card Ω := by
    rw [A.card]
    exact pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (by decide : 4 ≤ 512)
  have hc' : 0 < c := by omega
  have hk' : 0 < k := by omega
  have hpos : 0 < N := by rw [hN]; positivity
  have : Nonempty (Fin N) := ⟨⟨0,hpos⟩⟩
  let B := fun w : PairWords Ω L N => HasCopy (host (edges A w)) ((tree c).treePowerGraph k)
  have hm : chance B ≤ (1 / (2:ℝ)^L) / 2 := by
    have h := ho.trans (add_le_add (bad_cost_le hL ht) (cost_le hQ hc hk hN hL ht))
    exact (either_side A hc' hk').trans ((add_le_add h h).trans budget.le)
  obtain ⟨w, hfree, hw⟩ := many_outside B
    (fun p : Fin N × Fin N => fun w => edges A w p.1 p.2)
    (by positivity) hm (edge_probability A hs)
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, ← sq] at hw
  refine le_trans ?_ (Nat.cast_le.mpr (pairs_le_ex (edges A w) hn (tree c) hk' hfree))
  exact hw

end BC
