import Bands.Bundles
import Bands.Extract
import Bands.QueryBound
import Bands.Weights

/-! Expected cost over arbitrary alternating branches. -/
noncomputable section
namespace Bands
open BalancedTreePowers
open Density (Rows Queries Trial edge armCost)
open BC (chance chance_cut chance_mono chance_never)
open scoped Classical
variable {a b w D L N c k n : ℕ} (B : Pattern)

lemma hit_bound (hD : 0 < D) (m : Placement B c k N)
    (ha : ∀ f : B.Near c k → Fin N, Function.Injective f →
      chance (bundles B (q:=2^b) (D:=D) (L:=L) f) ≤ armCost b w B.nx k L) :
    chance (hit B (q:=2^b) (D:=D) (L:=L) m) ≤ armCost b w B.nx k L * hubCost B (2^b) k L := by
  by_cases hf : Function.Injective m.1
  · let P := fun x : Rows (2^b) D L N => Function.Injective m.1 ∧ Function.Injective m.2 ∧
      regular B x ∧ bundles B m.1 x
    let Q := fun (x : Rows (2^b) D L N) (z : Queries (2^b) D L N) =>
      ∀ p, demand B m.1 x p (z (m.2 p))
    have hu : ∀ x, P x → chance (Q x) ≤ hubCost B (2^b) k L :=
      fun _ he => query_bound B (Nat.two_pow_pos b) hD hf he.2.1 he.2.2.1
    refine (chance_cut P Q hu).trans (mul_le_mul_of_nonneg_right ?_ (by unfold hubCost; positivity))
    exact (chance_mono (Q := bundles B m.1) (fun _ h => h.2.2.2)).trans (ha _ hf)
  · rw [chance_never (fun _ h => hf h.1.1)]
    unfold armCost hubCost
    positivity


lemma any_hit (hb : 2 ≤ b) (hw : w ≤ b) (hD : 0 < D)
    (hc : Fintype.card (Density.Row (2^b) D) ≤ c) (hk : k = 2^w*c) (hN : N = 2^(a*L)) :
    chance (fun v : Trial (2^b) D L N => ∃ m : Placement B c k N, hit B m v) ≤
      labelCost B a b w c k L := by
  have h := BC.chance_some_le (fun m : Placement B c k N => hit B (q:=2^b) (D:=D) (L:=L) m)
    (fun m => hit_bound B (w:=w) hD m (fun _ hf => bundles_bound B hb hw hc hk hf))
  rw [placement_card, hN, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at h
  subst N
  exact h

lemma appearance_bound (he : Enough B a b w) (hb : 2 ≤ b) (hw : w ≤ b)
    (hD : 0 < D) (hc : Fintype.card (Density.Row (2^b) D) ≤ c) (hc' : 0 < c)
    (hk : k = 2^w*c) (hN : N = 2^(a*L)) (hL : 0 < L)
    (hs : chance (fun v : Trial (2^b) D L N => ¬regular B v.1) ≤ 1 / (2:ℝ)^(b*L+3)) :
    chance (fun v : Trial (2^b) D L N => appears B c k (edge v)) ≤
      (1 / (2:ℝ)^(b*L)) / 2 := by
  let P := fun v : Trial (2^b) D L N => ¬regular B v.1
  let H := fun v : Trial (2^b) D L N => ∃ m : Placement B c k N, hit B m v

  refine le_trans (chance_mono (Q := fun v => P v ∨ H v) ?_) ?_
  · intro v hv
    by_cases hx : regular B v.1
    · exact Or.inr (hit_of_appears B v hv hx)
    · exact Or.inl hx
  rw [← BC.budget]
  refine (BC.chance_or P H).trans ?_
  exact (add_le_add hs ((any_hit B hb hw hD hc hk hN).trans
    (he.cost hc' hk hL))).trans (le_add_of_nonneg_right (by positivity))

theorem select_graph {V : Type} [Fintype V] [DecidableEq V] {T : RootedTree V}
    (F : Fragment T B c) (hr : 0 < B.arity B.y₀) (hk : 0 < k) (hD : 0 < D)
    (hN : 0 < N) (hn : 2*N ≤ n)
    (hc : chance (fun v : Trial (2^b) D L N => appears B c k (edge v)) ≤
      (1 / (2:ℝ)^(b*L)) / 2) :
    (N:ℝ)^2 * ((1/(2:ℝ)^(b*L))/2) ≤ (ex n (T.treePowerGraph k) : ℝ) := by
  let : Nonempty (Fin (2^b)) := ⟨⟨0,Nat.two_pow_pos b⟩⟩
  let : Nonempty (Fin D) := ⟨⟨0,hD⟩⟩
  let : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  obtain ⟨v, hfree, hv⟩ := BC.many_outside
    (fun v : Trial (2^b) D L N => appears B c k (edge v))
    (fun p : Fin N × Fin N => fun v => edge v p.1 p.2)
    (by positivity) hc (Density.edge_prob hD)
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, ← sq] at hv
  have hncopy : ¬HasCopy (BC.host (edge v)) (T.treePowerGraph k) :=
    fun h => hfree (appears_of_copy F hr hk _ h)
  exact le_trans hv (Nat.cast_le.mpr (BC.pairs_le_ex (edge v) hn T hk hncopy))

end Bands
