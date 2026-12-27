import Density.Exposure
import Density.Bundles

/-! A graph with large edge count and no copy of the ordinary power. -/
noncomputable section
namespace Density
open BC BalancedTreePowers
open scoped Classical
variable {a b w D L N u g r c k n : ℕ}

lemma any_hit (hb : 2 ≤ b) (hw : w ≤ b) (hD : 0 < D)
    (hc : Fintype.card (Row (2^b) D) ≤ c) (hk : k = 2^w*c) (hN : N = 2^(a*L)) :
    chance (fun v : Trial (2^b) D L N => ∃ m : Placement u g r c k N, hit m v) ≤
      labelCost a b w u g r c k L := by
  have h := chance_some_le (fun m : Placement u g r c k N => hit (q:=2^b) (D:=D) (L:=L) m)
    (fun m => hit_bound (w:=w) hD m (fun _ hf => bundles_bound hb hw hc hk hf))
  rw [placement_card, hN, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at h
  subst N
  exact h

lemma appearance_bound (he : Enough a b w u g r) (hb : 2 ≤ b) (hw : w ≤ b)
    (hD : 0 < D) (hc : Fintype.card (Row (2^b) D) ≤ c) (hc' : 0 < c)
    (hk : k = 2^w*c) (hN : N = 2^(a*L)) (hL : 0 < L)
    (h₁ : chance (fun x : Rows (2^b) D L N => ¬Safe (Fin r ⊕ Fin u) x) ≤ 1 / (2:ℝ)^(b*L+3))
    (h₂ : chance (fun x : Rows (2^b) D L N => ¬Safe (Fin r ⊕ Unit) x) ≤ 1 / (2:ℝ)^(b*L+3)) :
    chance (fun v : Trial (2^b) D L N => appears u g r c k (edge v)) ≤
      (1 / (2:ℝ)^(b*L)) / 2 := by

  let B := fun v : Trial (2^b) D L N => ¬regular u r v.1
  let H := fun v : Trial (2^b) D L N => ∃ m : Placement u g r c k N, hit m v
  refine le_trans (chance_mono (Q := fun v => B v ∨ H v) ?_) ?_
  · intro v hv
    by_cases hx : regular u r v.1
    · exact Or.inr (hit_of_appears v hv hx)
    · exact Or.inl hx
  rw [← budget]
  refine (chance_or B H).trans (add_le_add (unsafe_bound hD h₁ h₂) ?_)
  refine le_trans (any_hit hb hw hD hc hk hN) ((he.cost hc' hk hL).trans ?_)
  exact le_add_of_nonneg_right (by positivity)


theorem select_graph {V : Type} [Fintype V] [DecidableEq V] {T : RootedTree V}
    (F : Fragment T u g r c) (hr : 0 < r) (hk : 0 < k) (hD : 0 < D)
    (hN : 0 < N) (hn : 2*N ≤ n)
    (hc : chance (fun v : Trial (2^b) D L N => appears u g r c k (edge v)) ≤
      (1 / (2:ℝ)^(b*L)) / 2) :
    (N:ℝ)^2 * ((1/(2:ℝ)^(b*L))/2) ≤ (ex n (T.treePowerGraph k) : ℝ) := by
  let : Nonempty (Fin (2^b)) := ⟨⟨0,Nat.two_pow_pos b⟩⟩
  let : Nonempty (Fin D) := ⟨⟨0,hD⟩⟩
  let : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  obtain ⟨v, hfree, hv⟩ := many_outside
    (fun v : Trial (2^b) D L N => appears u g r c k (edge v))
    (fun p : Fin N × Fin N => fun v => edge v p.1 p.2)
    (by positivity) hc (edge_prob hD)
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, ← sq] at hv
  have hncopy : ¬HasCopy (host (edge v)) (T.treePowerGraph k) :=
    fun h => hfree (appears_of_copy F hr hk _ h)
  exact le_trans hv (Nat.cast_le.mpr (pairs_le_ex (edge v) hn T hk hncopy))

end Density

