import Shadows.AverageProbability

/-! Signed subspace mixing from the real linear-dual coefficient bound. -/
noncomputable section
namespace Shadows
open Finset
open scoped Classical
attribute [local instance] Fintype.ofFinite

variable {K X I : Type} [Field K] [Fintype K] [AddCommGroup X] [Module K X]
  [Fintype X] [Fintype I]

theorem signed_subspace_mixing (W : I → Submodule K X) (w : I → ℝ)
    (hw : ∑ i,w i=1) {δ : ℝ} (hδ : 0≤δ)
    (hcoef : ∀ η : Module.Dual K X, η≠0 →
      |∑ i ∈ univ.filter (fun i => W i≤LinearMap.ker η),w i|≤δ)
    (F G : Finset X) :
    |(∑ i,w i*subspaceProbability (W i) F G)-uniformMeasure F*uniformMeasure G|≤δ := by
  have he := signed_mixing_functions W w hw hδ hcoef (oneOn F) (oneOn G)
    (mean_square_oneOn F) (mean_square_oneOn G)
  simpa only [subspaceProbability,mean_oneOn] using he

theorem signed_subspace_mixing_uniform (W : I → Submodule K X) (w : I → ℝ)
    (hw : ∑ i,w i=1) {δ : ℝ} (hδ : 0≤δ)
    (hcoef : ∀ η : Module.Dual K X, η≠0 →
      |∑ i ∈ univ.filter (fun i => W i≤LinearMap.ker η),w i|≤δ)
    (F G : Finset X) :
    |(∑ i,w i*((∑ x : X,∑ z : W i,if x∈F ∧ x+z∈G then (1:ℝ) else 0)/
      ((Fintype.card X:ℝ)*(Nat.card (W i):ℝ))))-
      ((F.card:ℝ)/Fintype.card X)*((G.card:ℝ)/Fintype.card X)|≤δ := by
  simpa only [subspaceProbability_eq_uniform,uniformMeasure] using
    signed_subspace_mixing W w hw hδ hcoef F G

end Shadows
