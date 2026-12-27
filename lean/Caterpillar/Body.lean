import Caterpillar.BodyArithmetic

noncomputable section
namespace Caterpillar

lemma bare_body {ρ h : ℝ} {r i : ℕ} (hr : 2 ≤ r)
    (hh : 0 < h ∧ h ≤ 1) (he : (r:ℝ)+1-h=ρ) (hi : 1 ≤ i) :
    ∃ B : Body ρ, B.size=stageSize h r i ∧ B.bare=i ∧ B.weight=stageLoad h r i := by
  obtain ⟨E,hsE,hbE,hwE⟩ := leaf (by omega : 0 < r) ⟨hh.1.le,hh.2⟩ he
  have hall : ∀ n : ℕ, ∃ B : Body ρ, B.size=stageSize h r (n+1) ∧
      B.bare=n+1 ∧ B.weight=stageLoad h r (n+1) := by
    intro n
    induction n with
    | zero =>
      have hn : 2 ≤ stageSize h r 1 := by simpa [stageSize] using stage_step hr hh 0
      obtain ⟨hl,hu⟩ := stage_range r 1 hh.1
      have hncast : ((stageSize h r 1-1:ℕ):ℝ) = (stageSize h r 1:ℝ)-1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ stageSize h r 1), Nat.cast_one]
      obtain ⟨P,hs,hb,hw⟩ := bare_star (n:=stageSize h r 1-1) E hsE hbE hwE
        (by omega) ⟨hl,hu.le.trans hh.2⟩ (by rw [hncast]; unfold stageLoad; norm_num; nlinarith)
      have hs' : P.size=stageSize h r 1 := by omega
      exact ⟨P,hs',hb,hw⟩
    | succ n ih =>
      obtain ⟨B,hsB,hbB,hwB⟩ := ih
      have hstep := stage_step hr hh (n+1)
      obtain ⟨hl,hu⟩ := stage_range r (n+1+1) hh.1
      let k := stageSize h r (n+1+1)-stageSize h r (n+1)-1
      have hk : (k:ℝ) = (stageSize h r (n+1+1):ℝ)-(stageSize h r (n+1):ℝ)-1 := by
        dsimp [k]
        rw [Nat.cast_sub (by omega : 1 ≤ stageSize h r (n+1+1)-stageSize h r (n+1)),
          Nat.cast_sub (by omega : stageSize h r (n+1) ≤ stageSize h r (n+1+1)), Nat.cast_one]
      obtain ⟨P,hs,hb,hw⟩ := bare_parent (n:=k) B E hsE hbE hwE ⟨hl,hu.le.trans hh.2⟩
        (by rw [hwB,hk]; unfold stageLoad; push_cast; nlinarith)
      refine ⟨P,?_,?_,hw⟩
      · rw [hs,hsB]
        dsimp [k]
        omega
      · omega
  obtain ⟨n,hn⟩ : ∃ n : ℕ, i=n+1 := ⟨i-1,by omega⟩
  simpa [←hn] using hall n

lemma core_exists_aux {ρ h : ℝ} {r i j L : ℕ} (hr : 2 ≤ r)
    (hl : (r:ℝ) ≤ ρ) (hu : ρ < (r:ℝ)+1) (he : h=(r:ℝ)+1-ρ) (hi : 1 ≤ i)
    (hw : 1-h < h*(j:ℝ)-(r:ℝ)*i-L ∧ h*(j:ℝ)-(r:ℝ)*i-L ≤ 1) :
    ∃ B : Body ρ, B.size=j ∧ B.bare=i ∧ B.weight=h*(j:ℝ)-(r:ℝ)*i-L := by
  have hh : 0 < h ∧ h ≤ 1 := by rw [he]; constructor <;> linarith
  have hmass : (r:ℝ)+1-h=ρ := by rw [he]; ring
  have hwpos : 0 < h*(j:ℝ)-(r:ℝ)*i-L := by linarith
  have hj := stage_le hh.1 he hl hw.1
  obtain ⟨B,hsB,hbB,hwB⟩ := bare_body hr hh hmass hi
  by_cases hj0 : j=stageSize h r i
  · obtain ⟨_,huB⟩ := stage_range r i hh.1
    have hL : L=0 := by
      have hR : (L:ℝ) < 1 := by rw [hj0] at hwpos; unfold stageLoad at huB; linarith
      have hN : L<1 := by exact_mod_cast hR
      omega
    exact ⟨B,hsB.trans hj0.symm,hbB,by simpa [stageLoad,hj0,hL] using hwB⟩
  · let m := j-stageSize h r i
    have hm : 0<m := by dsimp [m]; omega
    obtain ⟨P,hsP,hbP,⟨ell,hwP⟩,hpP⟩ := marked_extend B hr hh hmass m
    have hs : P.size=j := by rw [hsP,hsB]; dsimp [m]; omega
    have hjcast : (stageSize h r i:ℝ)+(m:ℝ)=(j:ℝ) := by
      exact_mod_cast (show stageSize h r i+m=j by dsimp [m]; omega)
    have hP : P.weight=h*(j:ℝ)-(r:ℝ)*i-ell := by
      rw [hwP,hwB]
      unfold stageLoad
      nlinarith
    have hp : 0<P.weight := hpP hm
    have hle : P.weight ≤ 1 := (P.sc.range P.sc.top).2
    have hEL : ell=L := by
      have h₁ : (ell:ℝ) < (L:ℝ)+1 := by linarith
      have h₂ : (L:ℝ) < (ell:ℝ)+1 := by linarith
      have h₁N : ell<L+1 := by exact_mod_cast h₁
      have h₂N : L<ell+1 := by exact_mod_cast h₂
      omega
    exact ⟨P,hs,hbP.trans hbB,by simpa [hEL] using hP⟩

theorem core_exists {ρ : ℝ} {r i j L : ℕ} (hr : 2 ≤ r)
    (hl : (r:ℝ) ≤ ρ) (hu : ρ < (r:ℝ)+1) (hi : 1 ≤ i)
    (hw : 1-((r:ℝ)+1-ρ) < ((r:ℝ)+1-ρ)*(j:ℝ)-(r:ℝ)*i-L ∧
      ((r:ℝ)+1-ρ)*(j:ℝ)-(r:ℝ)*i-L ≤ 1) :
    ∃ B : Body ρ, B.size=j ∧ B.bare=i ∧
      B.weight=((r:ℝ)+1-ρ)*(j:ℝ)-(r:ℝ)*i-L :=
  core_exists_aux hr hl hu rfl hi hw

end Caterpillar
