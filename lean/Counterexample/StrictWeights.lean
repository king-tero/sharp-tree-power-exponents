import Counterexample.StrictLeaves
import Counterexample.StrictEmbedding

noncomputable section

namespace BC.Larger
open LargerVertex BalancedTreePowers
variable {c d : ℕ} [NeZero d]

omit [NeZero d] in
theorem sum_vertices (f : LargerVertex c d → ℝ) :
    ∑ v, f v = f centre + (∑ i, f (hub i)) + (∑ i, ∑ j, f (chain i j)) +
      (∑ i, ∑ j, f (hubRoot i j)) + (∑ i, ∑ j, f (chainRoot i j)) + ∑ i, f (extraRoot i) := by
  rw [← (LargerVertex.proxyTypeEquiv c d).sum_comp f]
  simp [LargerVertex.proxyTypeEquiv, Fintype.sum_sum_type, Fintype.sum_sigma]
  ring

def delta (c d : ℕ) : ℝ := (c:ℝ)/((c:ℝ)*d+3)

def childShare : LargerVertex c d → ℝ
  | hub _ => delta c d
  | chain _ j => ((d-j.val : ℕ):ℝ)*delta c d
  | _ => 0

def childMass (w v : LargerVertex c d) : ℝ :=
  if w ≠ centre ∧ parent w = v then 1-childShare w else 0

def mass (v : LargerVertex c d) : ℝ :=
  (if v = centre then 0 else childShare v) + ∑ w, childMass w v

theorem chain_parent_centre (i : Fin c) (j : Fin d) :
    parent (chain i j) = centre ↔ j.val = 0 := by
  simp only [parent]
  split <;> simp_all

theorem childMass_chain_centre (i : Fin c) (j : Fin d) :
    childMass (chain i j) centre = if j = first d then 1-(d:ℝ)*delta c d else 0 := by
  by_cases hj : j = first d
  · subst j
    simp [childMass,parent,childShare,first]
  · have hj0 : j.val ≠ 0 := by intro h; apply hj; exact Fin.ext h
    simp [childMass,parent,hj,hj0]

theorem centre_mass : mass (centre : LargerVertex c d) = 2+delta c d := by
  simp only [mass, ite_true, zero_add]
  rw [sum_vertices]
  simp [childMass,parent,childShare]
  unfold delta
  have hp : (0:ℝ) < (c:ℝ)*d+3 := by positivity
  field_simp
  ring

theorem chain_parent_ne_hub (i : Fin c) (j : Fin d) (h : Fin 2) :
    parent (chain i j) ≠ hub h := by
  simp only [parent]
  split <;> simp

theorem chain_parent_chain (x : Fin c) (k : Fin d) (i : Fin c) (j : Fin d) :
    parent (chain x k) = chain i j ↔ x=i ∧ k.val=j.val+1 := by
  by_cases hk : k.val=0
  · simp [parent,hk]
  · simp only [parent, dite_eq_right hk, chain.injEq]
    constructor
    · rintro ⟨hx,hj⟩
      exact ⟨hx,by have h := congrArg Fin.val hj; simp only at h; omega⟩
    · rintro ⟨hx,hj⟩
      exact ⟨hx,Fin.ext (by simp only; omega)⟩

theorem vertex_mass (v : LargerVertex c d) (hv : v ∈ (largerTree c d).interior) :
    mass v = 2+delta c d := by
  rw [mem_interior] at hv
  cases v with
  | centre => exact centre_mass
  | hub i =>
    simp only [mass]
    rw [sum_vertices]
    simp only [childMass]
    have hz (x : Fin c) (j : Fin d) : parent (chain x j) = hub i ↔ False :=
      iff_false_intro (chain_parent_ne_hub x j i)
    simp_rw [hz]
    simp [parent,childShare,add_comm]
  | chain i j =>
    simp only [mass]
    rw [sum_vertices]
    simp only [childMass]
    simp_rw [chain_parent_chain]
    by_cases hj : j.val+1<d
    · let next : Fin d := ⟨j.val+1,hj⟩
      have hn (k : Fin d) : k.val=j.val+1 ↔ k=next := by
        constructor
        · intro h; exact Fin.ext (show k.val=next.val from h)
        · intro h; subst k; rfl
      have hl : last d ≠ j := by intro h; have := congrArg Fin.val h; simp [last] at this; omega
      simp_rw [hn]
      simp [parent,childShare,ite_and,Finset.sum_ite_irrel,hl,next]
      ring
    · have hn (k : Fin d) : ¬ k.val=j.val+1 := by have := k.isLt; omega
      have hl : last d = j := Fin.ext (by simp only [last]; have := j.isLt; omega)
      simp_rw [show ∀ k : Fin d, (k.val=j.val+1) ↔ False from fun k => iff_false_intro (hn k)]
      simp [parent,childShare,ite_and,Finset.sum_ite_irrel,hl]
      have hdj : d=j.val+1 := by have := j.isLt; omega
      have hr : (d:ℝ)=(j.val:ℝ)+1 := by exact_mod_cast hdj
      rw [hr]
      ring
  | hubRoot i j => exact False.elim (hv trivial)
  | chainRoot i j => exact False.elim (hv trivial)
  | extraRoot i => exact False.elim (hv trivial)

omit [NeZero d] in
theorem delta_nonneg : 0 ≤ delta c d := by unfold delta; positivity

omit [NeZero d] in
theorem delta_pos (hc : 0<c) : 0 < delta c d := by unfold delta; positivity

omit [NeZero d] in
theorem d_mul_delta_lt_one : (d:ℝ)*delta c d < 1 := by
  unfold delta
  have hp : (0:ℝ) < (c:ℝ)*d+3 := by positivity
  rw [← mul_div_assoc, div_lt_iff₀ hp]
  nlinarith

omit [NeZero d] in
theorem childShare_nonneg (v : LargerVertex c d) : 0 ≤ childShare v := by
  cases v with
  | hub i => exact delta_nonneg
  | chain i j => exact mul_nonneg (Nat.cast_nonneg _) delta_nonneg
  | centre => simp [childShare]
  | hubRoot i j => simp [childShare]
  | chainRoot i j => simp [childShare]
  | extraRoot i => simp [childShare]

theorem childShare_lt_one (v : LargerVertex c d) : childShare v < 1 := by
  have hd : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast NeZero.pos d
  have hn := @delta_nonneg c d
  have hh := @d_mul_delta_lt_one c d
  cases v with
  | hub i => simp only [childShare]; nlinarith
  | chain i j =>
    simp only [childShare]
    have hj : ((d-j.val:ℕ):ℝ) ≤ (d:ℝ) := by exact_mod_cast Nat.sub_le d j.val
    nlinarith
  | centre => simp [childShare]
  | hubRoot i j => simp [childShare]
  | chainRoot i j => simp [childShare]
  | extraRoot i => simp [childShare]

theorem childShare_pos (hc : 0<c) (v : LargerVertex c d)
    (hv : v ∈ (largerTree c d).interior) (hne : v ≠ centre) : 0 < childShare v := by
  have hp := delta_pos (d:=d) hc
  rw [mem_interior] at hv
  cases v with
  | centre => exact False.elim (hne rfl)
  | hub i => exact hp
  | chain i j =>
    simp only [childShare]
    have hj : 0 < d-j.val := Nat.sub_pos_of_lt j.isLt
    exact mul_pos (by exact_mod_cast hj) hp
  | hubRoot i j => exact False.elim (hv trivial)
  | chainRoot i j => exact False.elim (hv trivial)
  | extraRoot i => exact False.elim (hv trivial)

end BC.Larger
