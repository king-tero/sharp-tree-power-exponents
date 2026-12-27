import Density.Spectrum

noncomputable section
namespace Envelope
open BalancedTreePowers Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]

def bareCount (T : RootedTree V) : ℕ := (Density.bareSet T).card

def spectrum (ρ : ℝ) (leaves : Bool) (b : ℕ) (exact : Bool) : Set ℝ :=
  {γ | ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (T : RootedTree V),
    T.IsBalanced ∧ T.density = ρ ∧ (leaves = true → Density.LeafRooted T) ∧
      (if exact then bareCount T = b else bareCount T ≤ b) ∧
        ∃ k : ℕ, 0 < k ∧ Density.LowerAt (T.treePowerGraph k) γ}

def denom (r A B i L : ℕ) : ℕ := ((r*i+1+L)*B)/A

def slope (r A B i L : ℕ) : ℝ :=
  (r+1:ℕ) - (((r-1)*i+1+L:ℕ):ℝ) / (denom r A B i L : ℝ)

def indices (b A : ℕ) : Finset (ℕ × ℕ) :=
  insert (0,0) ((Icc 1 b).product (range A))

lemma indices_nonempty (b A : ℕ) : (indices b A).Nonempty := by
  simp [indices]

def score (ρ : ℝ) (r A B : ℕ) (x : ℕ × ℕ) : ℝ :=
  if x.1 = 0 then ρ else slope r A B x.1 x.2

def C (ρ : ℝ) (r A B b : ℕ) : ℝ :=
  (indices b A).sup' (indices_nonempty b A) (score ρ r A B)

lemma rho_le_C (ρ : ℝ) (r A B b : ℕ) : ρ ≤ C ρ r A B b := by
  have h := Finset.le_sup' (score ρ r A B)
    (show (0,0) ∈ indices b A from by simp [indices])
  exact h

lemma slope_le_C (ρ : ℝ) (r A B b : ℕ) {i L : ℕ}
    (hi : 1 ≤ i) (hib : i ≤ b) (hL : L < A) :
    slope r A B i L ≤ C ρ r A B b := by
  have h := Finset.le_sup' (score ρ r A B)
    (show (i,L) ∈ indices b A from by simp [indices, hi, hib, hL])
  simpa only [C, score, Prod.fst, Prod.snd, ite_eq_right (show i ≠ 0 by omega)] using h

lemma exists_maximizer {ρ : ℝ} {r A B b : ℕ} (hC : ρ < C ρ r A B b) :
    ∃ i L : ℕ, 1 ≤ i ∧ i ≤ b ∧ L < A ∧ C ρ r A B b = slope r A B i L := by
  obtain ⟨⟨i,L⟩,hi,he⟩ := Finset.exists_mem_eq_sup' (indices_nonempty b A) (score ρ r A B)
  change C ρ r A B b = score ρ r A B (i,L) at he
  have hi0 : i ≠ 0 := by
    intro h
    simp [score, h] at he
    exact (lt_irrefl ρ) (hC.trans_eq he)
  have hm : (i,L) ∈ (Icc 1 b).product (range A) := by
    rcases Finset.mem_insert.mp hi with h | h
    · exact (hi0 (congrArg Prod.fst h)).elim
    · exact h
  obtain ⟨h₁₂,h₃⟩ := Finset.mem_product.mp hm
  obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp h₁₂
  exact ⟨i,L,h₁,h₂,Finset.mem_range.mp h₃,by simpa [score, hi0] using he⟩

end Envelope
