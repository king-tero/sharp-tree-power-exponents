import Exteriors.MinimalUniform

noncomputable section
open Module
open scoped Classical
namespace Exteriors

variable {K E A : Type} [Field K] [AddCommGroup E] [Module K E]
  [AddCommGroup A] [Module K A]

theorem kills_iff_vanishes {d : ℕ} (ξ : AlternatingMap K (Dual K E) A (Fin d))
    (U : Submodule K E) :
    Kills ξ U ↔ Minimal.Vanishes ξ U.dualAnnihilator := by
  simp only [Kills,Minimal.Vanishes,Submodule.mem_dualAnnihilator]

theorem firstKill_maxZero [FiniteDimensional K E] {d : ℕ}
    {ξ : AlternatingMap K (Dual K E) A (Fin d)} {H J : Submodule K E}
    (h : FirstKill ξ H J) : Minimal.MaxZero ξ H.dualAnnihilator J.dualAnnihilator := by
  refine ⟨Submodule.dualAnnihilator_anti h.1,(kills_iff_vanishes ξ J).mp h.2.1,?_⟩
  intro S hJS hSH hz
  let L : Submodule K E := S.dualCoannihilator
  have hHL : H≤L := Submodule.le_dualAnnihilator_iff_le_dualCoannihilator.mp hSH
  have hLS : L.dualAnnihilator=S := Subspace.dualCoannihilator_dualAnnihilator_eq
  have hLJ : L≤J := Subspace.dualAnnihilator_le_dualAnnihilator_iff.mp (by
    rw [hLS]
    exact hJS.le)
  have hne : L≠J := by
    intro he
    have hh : S=J.dualAnnihilator := by rw [←hLS,he]
    exact (ne_of_gt hJS) hh
  have hkill : Kills ξ L := (kills_iff_vanishes ξ L).mpr (by rw [hLS]; exact hz)
  exact h.2.2 L hHL (lt_of_le_of_ne hLJ hne) hkill

def firstKillToMax [FiniteDimensional K E] {d j : ℕ}
    (ξ : AlternatingMap K (Dual K E) A (Fin d)) (H : Submodule K E) :
    {J : Submodule K E // FirstKill ξ H J ∧ finrank K J=finrank K H+j} →
      Minimal.Family ξ H.dualAnnihilator j := fun J =>
  ⟨J.val.dualAnnihilator,firstKill_maxZero J.property.1,by
    have hH := Subspace.finrank_add_finrank_dualAnnihilator_eq H
    have hJ := Subspace.finrank_add_finrank_dualAnnihilator_eq J.val
    have hd := J.property.2
    omega⟩

theorem firstKillToMax_injective [FiniteDimensional K E] {d j : ℕ}
    (ξ : AlternatingMap K (Dual K E) A (Fin d)) (H : Submodule K E) :
    Function.Injective (firstKillToMax (j := j) ξ H) := by
  intro J L h
  apply Subtype.ext
  apply Subspace.dualAnnihilator_inj.mp
  exact congrArg (fun U : Minimal.Family ξ H.dualAnnihilator j => U.val) h

theorem firstKill_card_bound (d j : ℕ) :
    ∃ C : ℕ, 0<C ∧
      ∀ (K E A : Type) [Field K] [Fintype K] [AddCommGroup E] [Module K E]
        [FiniteDimensional K E] [AddCommGroup A] [Module K A]
        (ξ : AlternatingMap K (Dual K E) A (Fin d)) (H : Submodule K E),
        Nat.card {J : Submodule K E // FirstKill ξ H J ∧ finrank K J=finrank K H+j} ≤
          C*(Fintype.card K)^((d-1)*j+j.choose 2) := by
  obtain ⟨C,hC,hbound⟩ := Minimal.uniform_exists d j
  refine ⟨C,hC,?_⟩
  intro K E A _ _ _ _ _ _ _ ξ H
  let : Finite (Dual K E) := Module.finite_of_finite K
  have h := Nat.card_le_card_of_injective (firstKillToMax (j := j) ξ H)
    (firstKillToMax_injective ξ H)
  exact h.trans (by simpa only [Minimal.expo] using hbound K (Dual K E) A ξ H.dualAnnihilator)

end Exteriors
