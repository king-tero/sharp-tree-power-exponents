import Filters.ExtractMap
import Filters.ExtractProbability
import Counterexample.Padding

/-! Extracting a necessary trace and selecting a dense ordinary-power-free host. -/
noncomputable section
namespace Filters
open Finset BC BalancedTreePowers
open scoped Classical

variable {Ω : Type} [Fintype Ω] [Nonempty Ω] {b v κ r J c k L N n : ℕ}

theorem select_graph {P : Pattern} {V : Type} [Fintype V] [DecidableEq V]
    {T : RootedTree V} (F : P.Fragment T c) (A : Law Ω b v κ r J)
    (hk : 0<k) (hN : 0<N) (hn : 2*N≤n)
    (hc : chance (fun x : Trial Ω L N => P.Appears A.R c k x)≤(prob b)^L/2) :
    (N:ℝ)^2*((prob b)^L/2)≤(ex n (T.treePowerGraph k):ℝ) := by
  let : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  obtain ⟨x,hfree,hx⟩ := many_outside
    (fun x : Trial Ω L N => P.Appears A.R c k x)
    (fun ij : Fin N × Fin N => fun x : Trial Ω L N => edge A.R x ij.1 ij.2)
    (pow_pos (prob_pos b) L) hc (fun ij => edge_probability A ij.1 ij.2)
  rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,← sq] at hx
  have hcopy : ¬HasCopy (BC.host (edge A.R x)) (T.treePowerGraph k) :=
    fun h => hfree (appears_of_copy F A x h)
  exact hx.trans (Nat.cast_le.mpr (pairs_le_ex (edge A.R x) hn T hk hcopy))

end Filters
