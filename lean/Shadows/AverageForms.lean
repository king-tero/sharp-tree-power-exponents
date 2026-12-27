import Shadows.AverageBasic

noncomputable section
namespace Shadows
open Finset
open scoped Classical

variable {α β : Type} [Fintype α] [Fintype β]

def fiberSum (π : α → β) (f : α → ℝ) (b : β) : ℝ :=
  ∑ x, if π x=b then f x else 0

lemma sum_fiberSum (π : α → β) (f : α → ℝ) : ∑ b,fiberSum π f b=∑ x,f x := by
  unfold fiberSum
  rw [sum_comm]
  simp

omit [Fintype β] in
lemma fiberSum_add (π : α → β) (f g : α → ℝ) (b : β) :
    fiberSum π (fun x => f x+g x) b=fiberSum π f b+fiberSum π g b := by
  unfold fiberSum
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases h : π x=b <;> simp only [h,ite_true,ite_false,add_zero]

omit [Fintype β] in
lemma fiberSum_sub (π : α → β) (f g : α → ℝ) (b : β) :
    fiberSum π (fun x => f x-g x) b=fiberSum π f b-fiberSum π g b := by
  unfold fiberSum
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  by_cases h : π x=b <;> simp only [h,ite_true,ite_false,sub_zero]

lemma fiberSum_kernel (π : α → β) (f g : α → ℝ) :
    (∑ b,fiberSum π f b*fiberSum π g b)=
      ∑ x,∑ y,if π x=π y then f x*g y else 0 := by
  calc
    _ = ∑ b,∑ x,∑ y,(if π x=b then f x else 0)*(if π y=b then g y else 0) := by
      unfold fiberSum
      apply sum_congr rfl
      intro b _
      rw [sum_mul]
      apply sum_congr rfl
      intro x _
      rw [mul_sum]
    _ = ∑ x,∑ y,∑ b,(if π x=b then f x else 0)*(if π y=b then g y else 0) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      by_cases h : π x=π y
      · simp [h]
      · simp [mul_ite,ite_mul,h]

def blockCov (π : α → β) (f g : α → ℝ) : ℝ :=
  (Fintype.card β:ℝ)*(∑ b,fiberSum π f b*fiberSum π g b)/(Fintype.card α:ℝ)^2 -mean f*mean g

lemma blockCov_kernel (π : α → β) (f g : α → ℝ) :
    blockCov π f g=(Fintype.card β:ℝ)*
      mean (fun x => mean (fun y => if π x=π y then f x*g y else 0))-mean f*mean g := by
  rw [blockCov,fiberSum_kernel]
  simp only [mean,← sum_div,div_div,pow_two]
  ring

lemma blockCov_nonneg (π : α → β) (f : α → ℝ) : 0≤blockCov π f f := by
  have hc := sum_mul_sq_le_sq_mul_sq (s := (univ : Finset β))
    (fun b => fiberSum π f b) (fun _ => (1:ℝ))
  simp only [mul_one,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,
    sum_fiberSum] at hc
  unfold blockCov mean
  have he : (∑ b,fiberSum π f b*fiberSum π f b)=∑ b,(fiberSum π f b)^2 := by
    apply sum_congr rfl
    intro _ _
    ring
  rw [he]
  have hden : 0≤(Fintype.card α:ℝ)^2 := sq_nonneg _
  have hh := div_nonneg (show 0≤(Fintype.card β:ℝ)*(∑ b,(fiberSum π f b)^2)-(∑ x,f x)^2 by nlinarith only [hc]) hden
  convert hh using 1; ring

lemma blockCov_symm (π : α → β) (f g : α → ℝ) : blockCov π f g=blockCov π g f := by
  simp only [blockCov,mul_comm]

lemma blockCov_diag_add (π : α → β) (f g : α → ℝ) :
    blockCov π (fun x => f x+g x) (fun x => f x+g x)=
      blockCov π f f+2*blockCov π f g+blockCov π g g := by
  simp only [blockCov,fiberSum_add,mean_add,add_mul,mul_add,sum_add_distrib]
  have he : (∑ b,fiberSum π g b*fiberSum π f b)=∑ b,fiberSum π f b*fiberSum π g b := by
    apply sum_congr rfl
    intro _ _
    ring
  rw [he]
  ring

lemma blockCov_diag_sub (π : α → β) (f g : α → ℝ) :
    blockCov π (fun x => f x-g x) (fun x => f x-g x)=
      blockCov π f f-2*blockCov π f g+blockCov π g g := by
  simp only [blockCov,fiberSum_sub,mean_sub,sub_mul,mul_sub,sum_sub_distrib]
  have he : (∑ b,fiberSum π g b*fiberSum π f b)=∑ b,fiberSum π f b*fiberSum π g b := by
    apply sum_congr rfl
    intro _ _
    ring
  rw [he]
  ring

lemma blockCov_abs (π : α → β) (f g : α → ℝ) :
    |blockCov π f g|≤(blockCov π f f+blockCov π g g)/2 := by
  have hp := blockCov_nonneg π (fun x => f x+g x)
  have hm := blockCov_nonneg π (fun x => f x-g x)
  rw [blockCov_diag_add] at hp
  rw [blockCov_diag_sub] at hm
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma blockCov_mean (π : α → β) (f g : α → ℝ) :
    blockCov π f g = mean (fun x => mean (fun y => f x*g y*
      ((Fintype.card β:ℝ)*(if π x=π y then 1 else 0)-1))) := by
  rw [blockCov_kernel]
  have he (x y : α) : f x*g y*((Fintype.card β:ℝ)*(if π x=π y then 1 else 0)-1)=
      (Fintype.card β:ℝ)*(if π x=π y then f x*g y else 0)-f x*g y := by
    split_ifs <;> ring
  simp_rw [he,mean_sub,mean_const_mul]
  rw [mean_mul_const]

end Shadows
