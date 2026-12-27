import Shadows.AverageForms
import Shadows.AverageDual

noncomputable section
namespace Shadows
open Finset
open scoped Classical
attribute [local instance] Fintype.ofFinite

variable {K X : Type} [Field K] [Fintype K] [AddCommGroup X] [Module K X] [Fintype X]

def subspaceBilinear (W : Submodule K X) (f g : X → ℝ) : ℝ :=
  ((Fintype.card X:ℝ)/(Nat.card W:ℝ))*
    mean (fun x => mean (fun y => if y-x∈W then f x*g y else 0))

lemma subspace_decomposition (W : Submodule K X) (f g : X → ℝ) :
    (∑ η ∈ annSet W,blockCov η f g)=
      ((Fintype.card K:ℝ)-1)*subspaceBilinear W f g := by
  simp_rw [blockCov_mean]
  rw [← mean_sum]
  have he (x : X) :
      (∑ η ∈ annSet W,mean (fun y => f x*g y*
        ((Fintype.card K:ℝ)*(if η x=η y then 1 else 0)-1))) =
      mean (fun y => ∑ η ∈ annSet W,f x*g y*
        ((Fintype.card K:ℝ)*(if η x=η y then 1 else 0)-1)) :=
    (mean_sum _ _).symm
  simp_rw [he,← mul_sum]
  have hp (x y : X) :
      (∑ η ∈ annSet W,((Fintype.card K:ℝ)*(if η x=η y then 1 else 0)-1)) =
      ((Fintype.card K:ℝ)-1)*(Nat.card W.dualAnnihilator:ℝ)*
        (if y-x∈W then 1 else 0) := by
    have hη (η : Module.Dual K X) : (η (y-x)=0) ↔ η x=η y := by
      rw [map_sub,sub_eq_zero]
      exact eq_comm
    simpa only [hη] using annSet_scalar_sum W (y-x)
  simp_rw [hp]
  have hm (x y : X) : f x*g y*
      (((Fintype.card K:ℝ)-1)*(Nat.card W.dualAnnihilator:ℝ)*(if y-x∈W then 1 else 0)) =
      (((Fintype.card K:ℝ)-1)*(Nat.card W.dualAnnihilator:ℝ))*
        (if y-x∈W then f x*g y else 0) := by
    split_ifs <;> ring
  simp_rw [hm,mean_const_mul]
  rw [ann_card_eq_ratio,subspaceBilinear]
  ring

lemma blockCov_zero (f g : X → ℝ) :
    blockCov (0 : Module.Dual K X) f g=((Fintype.card K:ℝ)-1)*mean f*mean g := by
  rw [blockCov_kernel]
  simp only [LinearMap.zero_apply,ite_true]
  rw [mean_product]
  ring

omit [Fintype K] in
lemma subspaceBilinear_bot (f g : X → ℝ) :
    subspaceBilinear (⊥ : Submodule K X) f g=mean (fun x => f x*g x) := by
  have hbot : Nat.card (⊥ : Submodule K X)=1 := by simp
  have hm (x : X) : mean (fun y => if y=x then f x*g y else 0)=
      f x*g x/(Fintype.card X:ℝ) := by simp [mean]
  unfold subspaceBilinear
  rw [hbot]
  simp only [Nat.cast_one,div_one,Submodule.mem_bot,sub_eq_zero]
  simp_rw [hm]
  rw [mean_div]
  have hn : (Fintype.card X:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

def nonzeroDual : Finset (Module.Dual K X) := univ.erase 0

lemma covariance_sum (f g : X → ℝ) :
    (∑ η ∈ (nonzeroDual : Finset (Module.Dual K X)),blockCov η f g)=
      ((Fintype.card K:ℝ)-1)*(mean (fun x => f x*g x)-mean f*mean g) := by
  have he := subspace_decomposition (⊥ : Submodule K X) f g
  simp only [annSet,bot_le,filter_true,subspaceBilinear_bot] at he
  rw [← sum_erase_add univ (fun η : Module.Dual K X => blockCov η f g) (mem_univ (0 : Module.Dual K X))] at he
  rw [blockCov_zero] at he
  unfold nonzeroDual
  nlinarith only [he]

end Shadows
