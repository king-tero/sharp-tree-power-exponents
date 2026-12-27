import Shadows.GrassBasic

noncomputable section
open Finset
open scoped Classical
namespace Shadows
variable (K E : Type) [Field K] [Fintype K] [AddCommGroup E] [Module K E]
  [FiniteDimensional K E]
attribute [local instance] Fintype.ofFinite

abbrev Level (k : ℕ) := ↥(level K E k)
abbrev Containing (k : ℕ) (J : Submodule K E) :=
  {U : Level K E k // J ≤ U.val}

omit [Fintype K] [FiniteDimensional K E] in
private def frameInEquiv (j : ℕ) (U : Submodule K E) :
    {v : Frame K E j // frameSpan K E v ≤ U} ≃ Frame K U j where
  toFun v := ⟨fun i => ⟨v.val.val i, v.property (Submodule.subset_span ⟨i,rfl⟩)⟩,
    by
      apply LinearIndependent.of_comp U.subtype
      simpa only [Function.comp_def,Submodule.coe_subtype,Subtype.coe_mk] using v.val.property⟩
  invFun v := ⟨⟨fun i => (v.val i : E), by
    simpa only [Function.comp_def,Submodule.coe_subtype] using
      v.property.map' U.subtype (Submodule.ker_subtype U)⟩, by
        apply Submodule.span_le.mpr
        rintro _ ⟨i,rfl⟩
        exact (v.val i).property⟩
  left_inv v := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv v := by
    apply Subtype.ext
    rfl

theorem frame_in_card_real {j : ℕ} (U : Submodule K E)
    (hj : j ≤ Module.finrank K U) :
    (Nat.card {v : Frame K E j // frameSpan K E v ≤ U} : ℝ) =
      ∏ i ∈ range j,
        ((Fintype.card K : ℝ)^Module.finrank K U - (Fintype.card K : ℝ)^i) := by
  rw [Nat.card_congr (frameInEquiv K E j U)]
  exact frame_card_real K U hj

omit [Fintype K] in
private theorem exists_map_eq (J J' : Submodule K E)
    (h : Module.finrank K J = Module.finrank K J') :
    ∃ g : E ≃ₗ[K] E, J.map g.toLinearMap = J' := by
  let f : J ≃ₗ[K] J' := LinearEquiv.ofFinrankEq J J' h
  obtain ⟨g,hg⟩ := Submodule.exists_linearEquiv_restrict_eq f
  refine ⟨g,?_⟩
  apply le_antisymm
  · rintro y ⟨x,hx,rfl⟩
    change g x ∈ J'
    rw [← hg ⟨x,hx⟩]
    exact (f ⟨x,hx⟩).property
  · intro y hy
    let x : J := f.symm ⟨y,hy⟩
    refine ⟨x.val,x.property,?_⟩
    change g x.val = y
    have he := hg x
    simpa only [x,LinearEquiv.apply_symm_apply] using he.symm

private def levelEquiv (k : ℕ) (g : E ≃ₗ[K] E) :
    Level K E k ≃ Level K E k :=
  (Submodule.orderIsoMapComap g).toEquiv.subtypeEquiv fun U => by
    simp only [mem_level]
    change Module.finrank K U = k ↔ Module.finrank K (U.map g.toLinearMap) = k
    rw [g.finrank_map_eq]

private def containingEquiv (k : ℕ) (J J' : Submodule K E)
    (g : E ≃ₗ[K] E) (hg : J.map g.toLinearMap = J') :
    Containing K E k J ≃ Containing K E k J' :=
  (levelEquiv K E k g).subtypeEquiv fun U => by
    change J ≤ U.val ↔ J' ≤ U.val.map g.toLinearMap
    rw [← hg]
    exact (Submodule.orderIsoMapComap g).le_iff_le.symm

theorem containing_card_eq {k : ℕ} (J J' : Submodule K E)
    (h : Module.finrank K J = Module.finrank K J') :
    Nat.card (Containing K E k J) = Nat.card (Containing K E k J') := by
  obtain ⟨g,hg⟩ := exists_map_eq K E J J' h
  exact Nat.card_congr (containingEquiv K E k J J' g hg)

end Shadows
