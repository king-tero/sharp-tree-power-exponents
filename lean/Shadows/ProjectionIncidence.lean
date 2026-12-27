import Shadows.Projection
import Incidence.RankBasic

noncomputable section
namespace Shadows
open Finset Module
open scoped Classical
attribute [local instance] Fintype.ofFinite

variable {K E X : Type} [Field K] [Fintype K]
  [AddCommGroup E] [Module K E] [Fintype E]
  [AddCommGroup X] [Module K X] [Fintype X]

def hitSpan (W : Submodule K E → Submodule K X) (F : Finset X) (y : X) : Submodule K E :=
  Submodule.span K {e | ∃ U : Submodule K E,∃ z : X,z∈W U ∧ y+z∈F ∧ e∈U}

omit [Fintype K] [Fintype E] [Fintype X] in
lemma hitSpan_le (W : Submodule K E → Submodule K X) (F : Finset X)
    (y : X) (U : Submodule K E) (z : X) (hz : z∈W U) (hf : y+z∈F) :
    U≤hitSpan W F y := by
  intro e he
  exact Submodule.subset_span ⟨U,z,hz,hf,he⟩

def commonCompatible (C : X →ₗ[K] X →ₗ[K] Dual K E)
    (a b : Incidence.Alphabet K E X) : Prop :=
  ∃ v,Incidence.Rel K E X C a v ∧ Incidence.Rel K E X C b v

def allCompatible (C : X →ₗ[K] X →ₗ[K] Dual K E)
    (B : Finset (Incidence.Alphabet K E X)) : Finset (Incidence.Alphabet K E X) :=
  univ.filter (fun b => ∀ a∈B,commonCompatible C a b)

omit [Fintype K] [Fintype E] [Fintype X] in
lemma commonCompatible_colour (C : X →ₗ[K] X →ₗ[K] Dual K E)
    (a b : Incidence.Alphabet K E X) (hab : commonCompatible C a b) (e : E)
    (hzero : ∀ z : X,C (a.1-b.1) z e=0) : a.2 e=b.2 e := by
  obtain ⟨v,ha,hb⟩ := hab
  change a.2+v.2=C a.1 v.1 at ha
  change b.2+v.2=C b.1 v.1 at hb
  have ha' := congrArg (fun η : Dual K E => η e) ha
  have hb' := congrArg (fun η : Dual K E => η e) hb
  simp only [LinearMap.add_apply] at ha' hb'
  have hc : C a.1 v.1 e=C b.1 v.1 e := by
    have he := hzero v.1
    simp only [map_sub,LinearMap.sub_apply] at he
    exact sub_eq_zero.mp he
  exact add_right_cancel (ha'.trans (hc.trans hb'.symm))

omit [Fintype K] [Fintype E] [Fintype X] in
lemma compatible_colour_difference (C : X →ₗ[K] X →ₗ[K] Dual K E)
    (W : Submodule K E → Submodule K X)
    (hrad : ∀ U e,e∈U → ∀ x∈W U,∀ y : X,C x y e=0)
    (B : Finset (Incidence.Alphabet K E X)) (y : X) (c d : Dual K E)
    (hc : ∀ a∈B,commonCompatible C a (y,c))
    (hd : ∀ a∈B,commonCompatible C a (y,d)) :
    c-d∈(hitSpan W (B.image Prod.fst) y).dualAnnihilator := by
  rw [annihilator_iff]
  apply Submodule.span_le.mpr
  intro e he
  obtain ⟨U,z,hz,hf,heU⟩ := he
  obtain ⟨a,ha,haform⟩ := mem_image.mp hf
  have hdiff : a.1-y=z := by rw [haform]; abel
  have hzero : ∀ v : X,C (a.1-y) v e=0 := by
    rw [hdiff]
    exact hrad U e heU z hz
  have hce := commonCompatible_colour C a (y,c) (hc a ha) e hzero
  have hde := commonCompatible_colour C a (y,d) (hd a ha) e hzero
  change (c-d) e=0
  rw [LinearMap.sub_apply]
  exact sub_eq_zero.mpr (hce.symm.trans hde)

end Shadows
