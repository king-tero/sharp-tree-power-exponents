import Shadows.Average

/-! Projection expansion from a signed mixture of subspace averages. -/
noncomputable section
namespace Shadows
open Finset
open scoped Classical
attribute [local instance] Fintype.ofFinite

variable {K E X : Type} [Field K] [Fintype K]
  [AddCommGroup E] [Module K E] [Fintype E]
  [AddCommGroup X] [Module K X] [Fintype X]

def translateProb (U : Submodule K X) (F : Finset X) (y : X) : ℝ :=
  (∑ z : U,oneOn F (y+z))/(Nat.card U:ℝ)

omit [Fintype K] [Fintype E] in
lemma translateProb_range (U : Submodule K X) (F : Finset X) (y : X) :
    0≤translateProb U F y ∧ translateProb U F y≤1 := by
  have he : translateProb U F y=mean (fun z : U => oneOn F (y+z)) := by
    simp only [translateProb,mean,Nat.card_eq_fintype_card]
  rw [he]
  constructor
  · apply mean_nonneg
    intro z
    simp only [oneOn]
    split_ifs <;> norm_num
  · calc
      _ ≤ mean (fun _ : U => (1:ℝ)) := by
        apply mean_mono
        intro z
        simp only [oneOn]
        split_ifs <;> norm_num
      _ = _ := mean_const _

omit [Fintype K] [Fintype E] in
lemma probability_as_translate (U : Submodule K X) (B F : Finset X) :
    subspaceProbability U B F=mean (fun y => oneOn B y*translateProb U F y) := by
  rw [subspaceProbability,subspaceBilinear_eq_uniform]
  simp only [translateProb,mul_div_assoc]

lemma projection_product (W : Submodule K E → Submodule K X)
    (w : Submodule K E → ℝ) (hw : ∑ U,w U=1) {δ : ℝ} (hδ : 0≤δ)
    (hcoef : ∀ η : Module.Dual K X, η≠0 →
      |∑ U ∈ univ.filter (fun U => W U≤LinearMap.ker η),w U|≤δ)
    (F : Finset X) (H : X → Submodule K E) (Bad : X → Prop)
    (hhit : ∀ y U (z : X), z∈W U → y+z∈F → U≤H y)
    (hbad : ∀ y, Bad y → ∑ U ∈ univ.filter (fun U => U≤H y),|w U|≤δ) :
    uniformMeasure (univ.filter Bad)*uniformMeasure F≤2*δ := by
  let B := univ.filter Bad
  have hpoint (y : X) : oneOn B y*(∑ U,w U*translateProb (W U) F y)≤δ := by
    by_cases hy : Bad y
    · have hb : oneOn B y=1 := by simp [oneOn,B,hy]
      rw [hb,one_mul]
      calc
        _ ≤ ∑ U : Submodule K E,if U≤H y then |w U| else 0 := by
          apply sum_le_sum
          intro U _
          by_cases hU : U≤H y
          · simp only [hU,ite_true]
            obtain ⟨hlo,hhi⟩ := translateProb_range (W U) F y
            calc
              _ ≤ |w U| *translateProb (W U) F y :=
                mul_le_mul_of_nonneg_right (le_abs_self _) hlo
              _ ≤ |w U| *1 := mul_le_mul_of_nonneg_left hhi (abs_nonneg _)
              _ = _ := mul_one _
          · have hz : ∀ z : W U, y+z∉F := fun z hf => hU (hhit y U z z.property hf)
            have he : translateProb (W U) F y=0 := by
              simp [translateProb,oneOn,hz]
            simp only [hU,ite_false,he,mul_zero,le_refl]
        _ ≤ δ := by simpa only [sum_filter] using hbad y hy
    · simp only [oneOn,B,mem_filter,mem_univ,true_and,hy,ite_false,zero_mul]
      exact hδ
  have hmean : (∑ U,w U*subspaceProbability (W U) B F)≤δ := by
    have he : (∑ U,w U*subspaceProbability (W U) B F)=
        mean (fun y => oneOn B y*(∑ U,w U*translateProb (W U) F y)) := by
      simp_rw [probability_as_translate,← mean_const_mul]
      rw [← mean_sum]
      congr 1
      funext y
      rw [mul_sum]
      apply sum_congr rfl
      intro _ _
      ring
    rw [he]
    exact (mean_mono hpoint).trans_eq (mean_const δ)
  have hm := signed_subspace_mixing W w hw hδ hcoef B F
  have hlo := (abs_le.mp hm).1
  change uniformMeasure B*uniformMeasure F≤2*δ
  linarith

lemma projection_small (W : Submodule K E → Submodule K X)
    (w : Submodule K E → ℝ) (hw : ∑ U,w U=1) {δ p : ℝ} (hδ : 0≤δ)
    (hcoef : ∀ η : Module.Dual K X, η≠0 →
      |∑ U ∈ univ.filter (fun U => W U≤LinearMap.ker η),w U|≤δ)
    (F : Finset X) (H : X → Submodule K E) (Bad : X → Prop)
    (hhit : ∀ y U (z : X), z∈W U → y+z∈F → U≤H y)
    (hbad : ∀ y, Bad y → ∑ U ∈ univ.filter (fun U => U≤H y),|w U|≤δ)
    (K0 : ℕ) (hp : 0<p) (hph : p≤1/2) (hd : δ≤p^(K0+2))
    (hF : p^K0≤uniformMeasure F) : uniformMeasure (univ.filter Bad)≤p := by
  have hm := projection_product W w hw hδ hcoef F H Bad hhit hbad
  have hμ : 0≤uniformMeasure (univ.filter Bad) := by
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hpow : 0<p^K0 := pow_pos hp _
  have he : uniformMeasure (univ.filter Bad)*p^K0≤p*p^K0 := by
    calc
      _ ≤ uniformMeasure (univ.filter Bad)*uniformMeasure F :=
        mul_le_mul_of_nonneg_left hF hμ
      _ ≤ 2*δ := hm
      _ ≤ 2*p^(K0+2) := mul_le_mul_of_nonneg_left hd (by norm_num)
      _ ≤ _ := by
        rw [pow_add,pow_two]
        have hh : 2*p*p≤p := by nlinarith only [hp,hph]
        have ht := mul_le_mul_of_nonneg_right hh hpow.le
        nlinarith only [ht]
  apply (mul_le_mul_iff_right₀ hpow).mp
  simpa only [mul_comm] using he

end Shadows
