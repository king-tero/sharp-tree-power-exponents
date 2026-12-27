import Envelope.Profile

noncomputable section
namespace Envelope
open Finset
open scoped Classical

def winScore (ρ : ℝ) (r : ℕ) (x : ℕ × ℕ) : ℝ :=
  if x.1=0 then ρ else ((r+1:ℕ):ℝ) - (((r-1)*x.1+1+x.2:ℕ):ℝ) /
    (⌊(((r*x.1+1+x.2:ℕ):ℝ)/((r:ℝ)+1-ρ))⌋₊:ℝ)

def Window (ρ : ℝ) (r b : ℕ) : ℝ :=
  (indices b r).sup' (indices_nonempty b r) (winScore ρ r)

lemma rho_le_Window (ρ : ℝ) (r b : ℕ) : ρ  ≤  Window ρ r b := by
  exact Finset.le_sup' (winScore ρ r) (show (0,0) ∈ indices b r from by simp [indices])

lemma winScore_eq_score {ρ : ℝ} {r A B : ℕ} (hA : 0<A) (hB : 0<B)
    (h : (r:ℝ)+1-ρ=(A:ℝ)/B) (x : ℕ × ℕ) :
    winScore ρ r x=score ρ r A B x := by
  unfold winScore score slope
  rw [denom_eq_floor hA hB h]

lemma slope_le_Window {ρ : ℝ} {r A B b i L : ℕ} (hA : 0<A) (hB : 0<B)
    (h : (r:ℝ)+1-ρ=(A:ℝ)/B) (hi : 1 ≤ i) (hib : i ≤ b) (hL : L<r) :
    slope r A B i L  ≤  Window ρ r b := by
  have hmem : (i,L) ∈ indices b r := by simp [indices,hi,hib,hL]
  have hw := Finset.le_sup' (winScore ρ r) hmem
  rw [winScore_eq_score hA hB h] at hw
  simpa only [Window,score,Prod.fst,Prod.snd,ite_eq_right (show i ≠ 0 by omega)] using hw

end Envelope
