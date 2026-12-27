import Shadows.AverageKernel

noncomputable section
namespace Shadows
open Finset
open scoped Classical
attribute [local instance] Fintype.ofFinite

variable {K X I : Type} [Field K] [Fintype K] [AddCommGroup X] [Module K X]
  [Fintype X] [Fintype I]

def weightSpectrum (W : I → Submodule K X) (w : I → ℝ) (η : Module.Dual K X) : ℝ :=
  ∑ i ∈ univ.filter (fun i => W i≤LinearMap.ker η),w i

lemma spectrum_swap (W : I → Submodule K X) (w : I → ℝ)
    (c : Module.Dual K X → ℝ) :
    (∑ i,w i*(∑ η ∈ annSet (W i),c η))=
      ∑ η,weightSpectrum W w η*c η := by
  simp only [annSet,weightSpectrum,sum_filter,mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro η _
  apply sum_congr rfl
  intro i _
  by_cases h : W i≤LinearMap.ker η <;> simp only [h,ite_true,ite_false,mul_zero,zero_mul]

omit [Fintype K] [Fintype X] in
lemma spectrum_zero (W : I → Submodule K X) (w : I → ℝ) :
    weightSpectrum W w 0=∑ i,w i := by simp [weightSpectrum]

lemma weighted_decomposition (W : I → Submodule K X) (w : I → ℝ)
    (hw : ∑ i,w i=1) (f g : X → ℝ) :
    ((Fintype.card K:ℝ)-1)*((∑ i,w i*subspaceBilinear (W i) f g)-mean f*mean g)=
      ∑ η ∈ (nonzeroDual : Finset (Module.Dual K X)),weightSpectrum W w η*blockCov η f g := by
  have he : ((Fintype.card K:ℝ)-1)*(∑ i,w i*subspaceBilinear (W i) f g)=
      ∑ η,weightSpectrum W w η*blockCov η f g := by
    calc
      _ = ∑ i,w i*(((Fintype.card K:ℝ)-1)*subspaceBilinear (W i) f g) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro _ _
        ring
      _ = ∑ i,w i*(∑ η ∈ annSet (W i),blockCov η f g) := by
        simp_rw [subspace_decomposition]
      _ = _ := spectrum_swap W w _
  rw [← sum_erase_add univ (fun η => weightSpectrum W w η*blockCov η f g)
    (mem_univ (0 : Module.Dual K X))] at he
  rw [spectrum_zero,hw,one_mul,blockCov_zero] at he
  unfold nonzeroDual
  nlinarith only [he]

lemma covariance_budget (f g : X → ℝ)
    (hf : mean (fun x => (f x)^2)≤1) (hg : mean (fun x => (g x)^2)≤1) :
    (∑ η ∈ (nonzeroDual : Finset (Module.Dual K X)),|blockCov η f g|)≤
      (Fintype.card K:ℝ)-1 := by
  have hq := (card_field_sub_one_pos (K := K)).le
  have hff : (∑ η ∈ (nonzeroDual : Finset (Module.Dual K X)),blockCov η f f)≤
      (Fintype.card K:ℝ)-1 := by
    rw [covariance_sum]
    have hf' : mean (fun x => f x*f x)≤1 := by simpa only [pow_two] using hf
    have hv : mean (fun x => f x*f x)-mean f*mean f≤1 := by
      nlinarith only [hf',mul_self_nonneg (mean f)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hv hq
  have hgg : (∑ η ∈ (nonzeroDual : Finset (Module.Dual K X)),blockCov η g g)≤
      (Fintype.card K:ℝ)-1 := by
    rw [covariance_sum]
    have hg' : mean (fun x => g x*g x)≤1 := by simpa only [pow_two] using hg
    have hv : mean (fun x => g x*g x)-mean g*mean g≤1 := by
      nlinarith only [hg',mul_self_nonneg (mean g)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hv hq
  have he : (∑ η ∈ (nonzeroDual : Finset (Module.Dual K X)),|blockCov η f g|)≤
      ((∑ η ∈ (nonzeroDual : Finset (Module.Dual K X)),blockCov η f f)+
      (∑ η ∈ (nonzeroDual : Finset (Module.Dual K X)),blockCov η g g))/2 := by
    calc
      _ ≤ ∑ η ∈ (nonzeroDual : Finset (Module.Dual K X)),
          (blockCov η f f+blockCov η g g)/2 :=
        sum_le_sum (fun η _ => blockCov_abs η f g)
      _ = _ := by rw [← sum_div,sum_add_distrib]
  linarith

lemma signed_mixing_functions (W : I → Submodule K X) (w : I → ℝ)
    (hw : ∑ i,w i=1) {δ : ℝ} (hδ : 0≤δ)
    (hcoef : ∀ η : Module.Dual K X, η≠0 → |weightSpectrum W w η|≤δ)
    (f g : X → ℝ) (hf : mean (fun x => (f x)^2)≤1)
    (hg : mean (fun x => (g x)^2)≤1) :
    |(∑ i,w i*subspaceBilinear (W i) f g)-mean f*mean g|≤δ := by
  have hq := card_field_sub_one_pos (K := K)
  have he := weighted_decomposition W w hw f g
  have hb : |∑ η ∈ (nonzeroDual : Finset (Module.Dual K X)),
      weightSpectrum W w η*blockCov η f g|≤δ*((Fintype.card K:ℝ)-1) := by
    calc
      _ ≤ ∑ η ∈ (nonzeroDual : Finset (Module.Dual K X)),
          |weightSpectrum W w η*blockCov η f g| := abs_sum_le_sum_abs _ _
      _ = ∑ η ∈ (nonzeroDual : Finset (Module.Dual K X)),
          |weightSpectrum W w η| * |blockCov η f g| := by simp only [abs_mul]
      _ ≤ ∑ η ∈ (nonzeroDual : Finset (Module.Dual K X)),δ* |blockCov η f g| := by
        apply sum_le_sum
        intro η hη
        have hn : η≠0 := (mem_erase.mp hη).1
        exact mul_le_mul_of_nonneg_right (hcoef η hn) (abs_nonneg _)
      _ = δ*(∑ η ∈ (nonzeroDual : Finset (Module.Dual K X)),|blockCov η f g|) := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (covariance_budget f g hf hg) hδ
  have he' := congrArg abs he
  rw [abs_mul,abs_of_pos hq] at he'
  apply (mul_le_mul_iff_left₀ hq).mp
  simpa only [mul_comm] using he'.trans_le hb

end Shadows
