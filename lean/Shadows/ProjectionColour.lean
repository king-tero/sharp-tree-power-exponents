import Shadows.ProjectionCard
import Shadows.ProjectionIncidence

/-! Compatible-colour fibres over the canonical span of hitting directions. -/
noncomputable section
namespace Shadows
open Finset Module
open scoped Classical
attribute [local instance] Fintype.ofFinite

variable {K E X : Type} [Field K] [Fintype K]
  [AddCommGroup E] [Module K E] [Fintype E]
  [AddCommGroup X] [Module K X] [Fintype X]

omit [Module K X] in
lemma colour_mass_bound (A : Finset (X × Dual K E)) (H : X → Submodule K E)
    (Bad : X → Prop) (u : ℕ)
    (hbad : uniformMeasure (univ.filter Bad)≤1/(Nat.card E:ℝ))
    (hgood : ∀ y, ¬Bad y → finrank K E-finrank K (H y)≤u)
    (hdiff : ∀ y,∀ a∈colourFibre A y,∀ b∈colourFibre A y,
      a-b∈(H y).dualAnnihilator) :
    uniformMeasure A≤2*(Fintype.card K:ℝ)^u*(1/(Nat.card E:ℝ)) := by
  let p : ℝ := 1/(Nat.card E:ℝ)
  let D := univ.filter Bad
  have hp : 0≤p := by dsimp [p]; positivity
  have hd : (Fintype.card (Dual K E):ℕ)=Nat.card E := by
    rw [← Nat.card_eq_fintype_card]
    exact dual_card_eq
  have hq : (1:ℝ)≤(Fintype.card K:ℝ)^u :=
    one_le_pow₀ (by exact_mod_cast Fintype.card_pos)
  have hpoint (y : X) : uniformMeasure (colourFibre A y)≤oneOn D y+(Fintype.card K:ℝ)^u*p := by
    by_cases hy : Bad y
    · have he : oneOn D y=1 := by simp [oneOn,D,hy]
      rw [he]
      have hm := uniformMeasure_le_one (colourFibre A y)
      have hz : 0≤(Fintype.card K:ℝ)^u*p := mul_nonneg (by positivity) hp
      linarith
    · have he : oneOn D y=0 := by simp [oneOn,D,hy]
      rw [he,zero_add]
      have hc := colour_fibre_card (H y) (colourFibre A y) (hdiff y)
      rw [ann_card_pow] at hc
      have hpow : Fintype.card K^(finrank K E-finrank K (H y))≤Fintype.card K^u :=
        Nat.pow_le_pow_right Fintype.card_pos (hgood y hy)
      have hcard : ((colourFibre A y).card:ℝ)≤(Fintype.card K:ℝ)^u := by
        exact_mod_cast hc.trans hpow
      have hm := div_le_div_of_nonneg_right hcard
        (show (0:ℝ)≤Nat.card E from Nat.cast_nonneg _)
      simpa only [uniformMeasure,hd,p,mul_one_div] using hm
  calc
    _ = mean (fun y => uniformMeasure (colourFibre A y)) := measure_fibres A
    _ ≤ mean (fun y => oneOn D y+(Fintype.card K:ℝ)^u*p) := mean_mono hpoint
    _ = uniformMeasure D+(Fintype.card K:ℝ)^u*p := by rw [mean_add,mean_oneOn,mean_const]
    _ ≤ p+(Fintype.card K:ℝ)^u*p := add_le_add hbad le_rfl
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_right hq hp
      dsimp [p] at *
      nlinarith only [hh]

theorem compatible_colour_bound (C : X →ₗ[K] X →ₗ[K] Dual K E)
    (W : Submodule K E → Submodule K X) (w : Submodule K E → ℝ)
    (hw : ∑ U,w U=1) {δ : ℝ} (hδ : 0≤δ)
    (hcoef : ∀ η : Dual K X,η≠0 →
      |∑ U ∈ univ.filter (fun U => W U≤LinearMap.ker η),w U|≤δ)
    (hrad : ∀ U e,e∈U → ∀ x∈W U,∀ y : X,C x y e=0)
    (u K0 : ℕ)
    (hmass : ∀ H : Submodule K E,u≤finrank K E-finrank K H →
      ∑ U ∈ univ.filter (fun U => U≤H),|w U|≤δ)
    (hsmall : δ≤(1/(Nat.card E:ℝ))^(K0+2))
    (B : Finset (Incidence.Alphabet K E X))
    (hB : (1/(Nat.card E:ℝ))^K0≤uniformMeasure B) :
    uniformMeasure (allCompatible C B)≤
      2*(Fintype.card K:ℝ)^u*(1/(Nat.card E:ℝ)) := by
  let p : ℝ := 1/(Nat.card E:ℝ)
  have hE : (0:ℝ)<Nat.card E := by exact_mod_cast (Nat.card_pos (α := E))
  have hp : 0<p := by dsimp [p]; exact one_div_pos.mpr hE
  have hq : (1:ℝ)≤(Fintype.card K:ℝ)^u :=
    one_le_pow₀ (by exact_mod_cast Fintype.card_pos)
  by_cases hph : p≤1/2
  · let F := B.image Prod.fst
    let H := hitSpan W F
    let Bad := fun y => u≤finrank K E-finrank K (H y)
    have hF : p^K0≤uniformMeasure F := hB.trans (measure_project B)
    have hh : ∀ y U (z : X),z∈W U → y+z∈F → U≤H y :=
      fun y U z hz hf => hitSpan_le W F y U z hz hf
    have hb : ∀ y,Bad y → ∑ U ∈ univ.filter (fun U => U≤H y),|w U|≤δ :=
      fun y hy => hmass (H y) hy
    have hbad := projection_small W w hw hδ hcoef F H Bad hh hb K0 hp hph hsmall hF
    apply colour_mass_bound (K := K) (E := E) (X := X) (allCompatible C B) H Bad u hbad
    · intro y hy
      dsimp [Bad] at hy
      omega
    · intro y a ha b hb
      simp only [colourFibre,allCompatible,mem_filter,mem_univ,true_and] at ha hb
      exact compatible_colour_difference C W hrad B y a b ha hb
  · have hm := uniformMeasure_le_one (allCompatible C B)
    have hh := mul_le_mul_of_nonneg_right hq hp.le
    dsimp [p] at *
    nlinarith only [hm,hh,show (1:ℝ)/2<1/(Nat.card E:ℝ) from lt_of_not_ge hph]

end Shadows
