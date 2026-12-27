import Shadows.AverageBasic

noncomputable section
namespace Shadows
open Finset
open scoped Classical
attribute [local instance] Fintype.ofFinite

variable {K X : Type} [Field K] [Fintype K] [AddCommGroup X] [Module K X] [Fintype X]

instance finiteDual : Finite (Module.Dual K X) :=
  Finite.of_injective (fun η : Module.Dual K X => (η : X → K)) DFunLike.coe_injective

omit [Fintype K] in
lemma card_annihilator (W : Submodule K X) :
    (Nat.card W.dualAnnihilator:ℝ)*(Nat.card W:ℝ)=(Fintype.card X:ℝ) := by
  let : FiniteDimensional K X := Module.Finite.of_finite
  have he := W.card_eq_card_quotient_mul_card
  have hq : Nat.card (X ⧸ W)=Nat.card W.dualAnnihilator :=
    Nat.card_congr (Subspace.quotEquivAnnihilator W).toEquiv
  rw [hq] at he
  have hh := congrArg (fun n : ℕ => (n:ℝ)) he.symm
  simpa only [Nat.cast_mul,Nat.card_eq_fintype_card,mul_comm] using hh

lemma card_kernel (η : Module.Dual K X) (hη : η≠0) :
    (Nat.card (LinearMap.ker η):ℝ)*(Fintype.card K:ℝ)=(Fintype.card X:ℝ) := by
  have he := (LinearMap.ker η).card_eq_card_quotient_mul_card
  have hq : Nat.card (X ⧸ LinearMap.ker η)=Nat.card K :=
    Nat.card_congr (η.quotKerEquivOfSurjective (LinearMap.surjective_of_ne_zero hη)).toEquiv
  rw [hq] at he
  have hh := congrArg (fun n : ℕ => (n:ℝ)) he.symm
  simpa only [Nat.cast_mul,Nat.card_eq_fintype_card] using hh

omit [Fintype K] [Fintype X] in
lemma annihilator_separates (W : Submodule K X) {v : X} (hv : v∉W) :
    ∃ η : W.dualAnnihilator, η.val v≠0 := by
  by_contra hn
  push Not at hn
  apply hv
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W v).mp
  intro η hη
  exact hn ⟨η,hη⟩

def evalAnn (W : Submodule K X) (v : X) : Module.Dual K W.dualAnnihilator where
  toFun η := η.val v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype K] [Fintype X] in
lemma evalAnn_ne_zero (W : Submodule K X) {v : X} (hv : v∉W) : evalAnn W v≠0 := by
  obtain ⟨η,hη⟩ := annihilator_separates W hv
  intro he
  have hh := LinearMap.congr_fun he η
  exact hη hh

omit [Fintype K] [Fintype X] in
lemma annihilator_iff (W : Submodule K X) (η : Module.Dual K X) :
    η∈W.dualAnnihilator ↔ W≤LinearMap.ker η := by
  rw [Submodule.mem_dualAnnihilator]
  rfl

lemma ann_scalar_sum (W : Submodule K X) (v : X) :
    (∑ η : W.dualAnnihilator,
      ((Fintype.card K:ℝ)*(if η.val v=0 then 1 else 0)-1)) =
      ((Fintype.card K:ℝ)-1)*(Nat.card W.dualAnnihilator:ℝ)*
        (if v∈W then 1 else 0) := by
  by_cases hv : v∈W
  · have hh (η : W.dualAnnihilator) : η.val v=0 :=
      (Submodule.mem_dualAnnihilator η.val).mp η.property v hv
    simp only [hh,ite_true,hv,mul_one,sum_const,card_univ,nsmul_eq_mul,
      Nat.card_eq_fintype_card]
    ring
  · simp only [hv,ite_false,mul_zero,sum_sub_distrib,← mul_sum,
      sum_const,card_univ,nsmul_eq_mul,mul_one]
    rw [sum_indicator_card]
    have he := card_kernel (K := K) (X := W.dualAnnihilator) (evalAnn W v) (evalAnn_ne_zero W hv)
    change (Fintype.card K:ℝ)*(Nat.card (LinearMap.ker (evalAnn W v)):ℝ)-
      (Fintype.card W.dualAnnihilator:ℝ)=0
    simpa only [Nat.card_eq_fintype_card,mul_comm] using sub_eq_zero.mpr he

def annSet (W : Submodule K X) : Finset (Module.Dual K X) :=
  univ.filter (fun η => W≤LinearMap.ker η)

lemma annSet_scalar_sum (W : Submodule K X) (v : X) :
    (∑ η ∈ annSet W,((Fintype.card K:ℝ)*(if η v=0 then 1 else 0)-1)) =
      ((Fintype.card K:ℝ)-1)*(Nat.card W.dualAnnihilator:ℝ)*(if v∈W then 1 else 0) := by
  rw [annSet,sum_filter]
  have he := sum_subtype_ite (fun η : Module.Dual K X => η∈W.dualAnnihilator)
    (fun η => (Fintype.card K:ℝ)*(if η v=0 then 1 else 0)-1)
  simp only [annihilator_iff] at he
  rw [he]
  exact ann_scalar_sum W v

omit [Fintype K] in
lemma ann_card_eq_ratio (W : Submodule K X) :
    (Nat.card W.dualAnnihilator:ℝ)=(Fintype.card X:ℝ)/(Nat.card W:ℝ) := by
  apply (eq_div_iff (by exact_mod_cast (Nat.card_pos (α := W)).ne')).mpr
  exact card_annihilator W

lemma card_field_sub_one_pos : 0<(Fintype.card K:ℝ)-1 := by
  have he : (1:ℝ)<Fintype.card K := by exact_mod_cast (Fintype.one_lt_card (α := K))
  linarith

end Shadows
