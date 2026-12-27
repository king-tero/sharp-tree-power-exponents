import Shadows.AverageMix

noncomputable section
namespace Shadows
open Finset
open scoped Classical
attribute [local instance] Fintype.ofFinite

variable {K X : Type} [Field K] [Fintype K] [AddCommGroup X] [Module K X] [Fintype X]

def cosetEquiv (W : Submodule K X) (x : X) : W ≃ {y : X // y-x∈W} where
  toFun z := ⟨x+z,by simpa only [add_sub_cancel_left] using z.property⟩
  invFun y := ⟨y-x,y.property⟩
  left_inv z := by apply Subtype.ext; simp only [add_sub_cancel_left]
  right_inv y := by apply Subtype.ext; dsimp; abel

omit [Fintype K] in
lemma sum_coset (W : Submodule K X) (x : X) (g : X → ℝ) :
    (∑ z : W,g (x+z))=∑ y : X,if y-x∈W then g y else 0 := by
  calc
    _ = ∑ y : {y : X // y-x∈W},g y := (cosetEquiv W x).sum_comp _
    _ = _ := (sum_subtype_ite (fun y : X => y-x∈W) g).symm

omit [Fintype K] in
lemma subspaceBilinear_eq_uniform (W : Submodule K X) (f g : X → ℝ) :
    subspaceBilinear W f g=
      mean (fun x => f x*(∑ z : W,g (x+z))/(Nat.card W:ℝ)) := by
  have hn : (Fintype.card X:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  have hc (x : X) : (∑ y : X,if y-x∈W then f x*g y else 0)=
      f x*(∑ z : W,g (x+z)) := by
    rw [sum_coset,mul_sum]
    apply sum_congr rfl
    intro y _
    split_ifs <;> simp
  unfold subspaceBilinear
  have hm (x : X) : mean (fun y => if y-x∈W then f x*g y else 0)=
      (f x*(∑ z : W,g (x+z)))/(Fintype.card X:ℝ) := by rw [mean,hc]
  simp_rw [hm]
  rw [mean_div,mean_div]
  field_simp

def subspaceProbability (W : Submodule K X) (F G : Finset X) : ℝ :=
  subspaceBilinear W (oneOn F) (oneOn G)

omit [Fintype K] in
lemma subspaceProbability_eq_uniform (W : Submodule K X) (F G : Finset X) :
    subspaceProbability W F G=
      (∑ x : X,∑ z : W,if x∈F ∧ x+z∈G then (1:ℝ) else 0)/
        ((Fintype.card X:ℝ)*(Nat.card W:ℝ)) := by
  rw [subspaceProbability,subspaceBilinear_eq_uniform]
  have he (x : X) : oneOn F x*(∑ z : W,oneOn G (x+z))=
      ∑ z : W,if x∈F ∧ x+z∈G then (1:ℝ) else 0 := by
    by_cases h : x∈F <;> simp [oneOn,h]
  simp_rw [he]
  rw [mean_div]
  unfold mean
  rw [div_div]

end Shadows
