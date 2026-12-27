import Caterpillar.BodyJoin

noncomputable section
namespace Caterpillar
open Finset
open scoped Classical

lemma leaf {ρ h : ℝ} {r : ℕ} (hr : 0 < r) (hh : 0 ≤ h ∧ h ≤ 1)
    (he : (r:ℝ)+1-h=ρ) :
    ∃ B : Body ρ, B.size=1 ∧ B.bare=0 ∧ B.weight=h := by
  obtain ⟨B,hs,hb,hw⟩ := join (ρ:=ρ) (t:=h) (q:=r) (fun i : Empty => i.elim) hh (Or.inl hr)
    (by simp only [Fintype.sum_empty, add_zero]; linarith)
  refine ⟨B,?_,?_,hw⟩
  · simpa using hs
  · simpa [Nat.ne_of_gt hr] using hb

lemma marked_parent {ρ t : ℝ} {q : ℕ} (B : Body ρ) (hq : 0 < q)
    (ht : 0 ≤ t ∧ t ≤ 1) (hm : (q:ℝ)+(1-t)+B.weight=ρ) :
    ∃ P : Body ρ, P.size=B.size+1 ∧ P.bare=B.bare ∧ P.weight=t := by
  obtain ⟨P,hs,hb,hw⟩ := join (q:=q) (fun _ : Unit => B) ht (Or.inl hq) (by simpa using hm)
  exact ⟨P,by simpa [Nat.add_comm] using hs,by simpa [Nat.ne_of_gt hq] using hb,hw⟩

lemma bare_star {ρ h t : ℝ} {n : ℕ} (B : Body ρ)
    (hs : B.size=1) (hb : B.bare=0) (hw : B.weight=h)
    (hn : 0 < n) (ht : 0 ≤ t ∧ t ≤ 1) (hm : (1-t)+(n:ℝ)*h=ρ) :
    ∃ P : Body ρ, P.size=n+1 ∧ P.bare=1 ∧ P.weight=t := by
  obtain ⟨P,h₁,h₂,h₃⟩ := join (q:=0) (fun _ : Fin n => B) ht
    (Or.inr ⟨⟨0,hn⟩⟩) (by simpa [hw] using hm)
  exact ⟨P,by simpa [hs,Nat.add_comm] using h₁,by simpa [hb] using h₂,h₃⟩

lemma bare_parent {ρ h t : ℝ} {n : ℕ} (B E : Body ρ)
    (hs : E.size=1) (hb : E.bare=0) (hw : E.weight=h)
    (ht : 0 ≤ t ∧ t ≤ 1) (hm : (1-t)+B.weight+(n:ℝ)*h=ρ) :
    ∃ P : Body ρ, P.size=B.size+n+1 ∧ P.bare=B.bare+1 ∧ P.weight=t := by
  let kids : Option (Fin n) → Body ρ := fun i => match i with
    | none => B
    | some _ => E
  have hsum : (∑ i, (kids i).weight)=B.weight+(n:ℝ)*h := by
    simp [kids,Fintype.sum_option,hw]
  obtain ⟨P,h₁,h₂,h₃⟩ := join (q:=0) kids ht (Or.inr ⟨none⟩) (by rw [hsum]; simpa only [Nat.cast_zero, zero_add, add_assoc] using hm)
  refine ⟨P,?_,?_,h₃⟩
  · simpa [kids,Fintype.sum_option,hs,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h₁
  · simpa [kids,Fintype.sum_option,hb,Nat.add_comm] using h₂

lemma marked_extend {ρ h : ℝ} {r : ℕ} (B : Body ρ) (hr : 2 ≤ r)
    (hh : 0 < h ∧ h ≤ 1) (he : (r:ℝ)+1-h=ρ) (m : ℕ) :
    ∃ P : Body ρ, P.size=B.size+m ∧ P.bare=B.bare ∧
      (∃ L : ℕ, P.weight=B.weight+(m:ℝ)*h-L) ∧ (0<m → 0<P.weight) := by
  induction m with
  | zero => exact ⟨B,by simp,rfl,⟨0,by simp⟩,by omega⟩
  | succ m ih =>
    obtain ⟨P,hs,hb,⟨L,hL⟩,_⟩ := ih
    obtain ⟨hp₀,hp₁⟩ := P.sc.range P.sc.top
    have hr₁ : 0 < r := by omega
    have hr₂ : 0 < r-1 := by omega
    have hrsub : ((r-1:ℕ):ℝ) = (r:ℝ)-1 := by rw [Nat.cast_sub (show 1 ≤ r by omega), Nat.cast_one]
    by_cases hw : P.weight+h ≤ 1
    · obtain ⟨Q,hs',hb',hw'⟩ := marked_parent (q:=r) P hr₁
        ⟨by linarith,hw⟩ (by linarith)
      refine ⟨Q,by omega,hb'.trans hb,⟨L,?_⟩,?_⟩
      · rw [hw',hL]
        push_cast
        ring
      · intro _
        rw [hw']
        linarith
    · have ht : 0 ≤ P.weight+h-1 ∧ P.weight+h-1 ≤ 1 := by
        constructor <;> linarith
      obtain ⟨Q,hs',hb',hw'⟩ := marked_parent (q:=r-1) P hr₂ ht (by rw [hrsub]; linarith)
      refine ⟨Q,by omega,hb'.trans hb,⟨L+1,?_⟩,?_⟩
      · rw [hw',hL]
        push_cast
        ring
      · intro _
        rw [hw']
        linarith

end Caterpillar
