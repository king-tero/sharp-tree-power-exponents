import Envelope.WindowFloor

noncomputable section
namespace Envelope
open Finset
open scoped Classical

lemma all_slope_le_C {ρ : ℝ} {r A B b i L : ℕ} (hr : 2 ≤ r)
    (hl : (r:ℝ) ≤ ρ) (hu : ρ < (r:ℝ)+1) (hA : 0<A) (hB : 0<B)
    (h : (r:ℝ)+1-ρ=(A:ℝ)/B) (hi : 1 ≤ i) (hib : i ≤ b) :
    slope r A B i L ≤ C ρ r A B b := by
  let j := denom r A B i L
  let e := (r+1)*j-(r*i+1+L)
  have hj : 0<j := denom_pos hr hl hA hB h hi
  have hjR : (0:ℝ) < j := by exact_mod_cast hj
  have hKj : r*i+1+L ≤ j := denom_ge hl hA hB h
  have hK : r*i+1+L ≤ (r+1)*j := by
    exact hKj.trans (by simpa using Nat.mul_le_mul_right j (show 1 ≤ r+1 by omega))
  have heq : e+r*i+1+L=(r+1)*j := by
    have hh := Nat.sub_add_cancel hK
    dsimp [e]
    omega
  have heqR : (e:ℝ)+(r:ℝ)*i+1+L=((r:ℝ)+1)*j := by exact_mod_cast heq
  obtain ⟨hD,_⟩ := denom_bounds (i:=i) (L:=L) hA hB h
  change ((r:ℝ)+1-ρ)*(j:ℝ) ≤ (r*i+1+L:ℕ) at hD
  push_cast at hD
  have hbal : (e:ℝ) ≤ ρ*j := by nlinarith
  have hcap : e+r*i+1 ≤ (r+1)*j := by omega
  have hfin := finite_bound hr hl hu hA hB h hj hi hib hbal hcap
  have hfinR : (e:ℝ)+(i:ℝ) ≤ C ρ r A B b*(j:ℝ) := by
    simpa only [Nat.cast_add] using (div_le_iff₀ hjR).mp hfin
  apply (slope_le_iff hj).mpr
  have hr1 : 1 ≤ r := by omega
  have hn : (((r-1)*i+1+L:ℕ):ℝ)=((r:ℝ)-1)*i+1+L := by
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hr1,Nat.cast_one]
  rw [hn]
  change ((r:ℝ)+1-C ρ r A B b)*(j:ℝ) ≤ ((r:ℝ)-1)*i+1+L
  nlinarith

private lemma window_index_bounds {b A : ℕ} {x : ℕ × ℕ} (hx : x ∈ indices b A)
    (h₀ : x.1 ≠ 0) : 1 ≤ x.1 ∧ x.1 ≤ b ∧ x.2<A := by
  have hm : x ∈ (Icc 1 b).product (range A) := by
    rcases Finset.mem_insert.mp hx with h | h
    · exact (h₀ (congrArg Prod.fst h)).elim
    · exact h
  obtain ⟨hi,hL⟩ := Finset.mem_product.mp hm
  exact ⟨(Finset.mem_Icc.mp hi).1,(Finset.mem_Icc.mp hi).2,Finset.mem_range.mp hL⟩

theorem C_eq_window {ρ : ℝ} {r A B b : ℕ} (hr : 2 ≤ r)
    (hl : (r:ℝ) ≤ ρ) (hu : ρ < (r:ℝ)+1) (hA : 0<A) (hB : 0<B)
    (h : (r:ℝ)+1-ρ=(A:ℝ)/B) : C ρ r A B b=Window ρ r b := by
  apply le_antisymm
  · apply Finset.sup'_le
    rintro ⟨i,L⟩ hm
    by_cases hi₀ : i=0
    · simpa only [score,hi₀,ite_true] using rho_le_Window ρ r b
    · obtain ⟨hi,hib,_⟩ := window_index_bounds hm hi₀
      simpa only [score,ite_eq_right hi₀] using all_slope_le_Window hr hl hA hB h hi hib L
  · apply Finset.sup'_le
    rintro ⟨i,L⟩ hm
    rw [winScore_eq_score hA hB h]
    by_cases hi₀ : i=0
    · simpa only [score,hi₀,ite_true] using rho_le_C ρ r A B b
    · obtain ⟨hi,hib,_⟩ := window_index_bounds hm hi₀
      simpa only [score,ite_eq_right hi₀] using all_slope_le_C hr hl hu hA hB h hi hib

end Envelope
