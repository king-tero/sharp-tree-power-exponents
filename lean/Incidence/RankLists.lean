import Incidence.RankLinear
import Incidence.RankAverage
import Exteriors.Amplify

noncomputable section
namespace Incidence
open Module
open scoped Classical

variable {K E X : Type} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup X] [Module K X] {h : ℕ}

def rootLinear (C : X →ₗ[K] X →ₗ[K] Dual K E)
    (w : Fin h → Alphabet K E X) :
    Alphabet K E X →ₗ[K] (Fin h → Dual K E) :=
  LinearMap.pi fun i => LinearMap.snd K X (Dual K E) -
    (C (w i).1).comp (LinearMap.fst K X (Dual K E))

@[simp] theorem rootLinear_apply (C : X →ₗ[K] X →ₗ[K] Dual K E)
    (w : Fin h → Alphabet K E X) (z : Alphabet K E X) (i : Fin h) :
    rootLinear C w z i = z.2 - C (w i).1 z.1 := rfl

def rootWitness (C : X →ₗ[K] X →ₗ[K] Dual K E)
    (η : Dual K (Fin h → Dual K E)) :
    (Fin h → Alphabet K E X) →ₗ[K] Dual K X :=
  LinearMap.mk₂ K (fun w x => η (fun i => C (w i).1 x))
    (by
      intro u v x
      simp only [Pi.add_apply, Prod.fst_add, map_add, LinearMap.add_apply]
      exact map_add η _ _)
    (by
      intro c w x
      simp only [Pi.smul_apply, Prod.smul_fst, map_smul, LinearMap.smul_apply]
      exact map_smul η _ _)
    (by
      intro w x y
      simp only [map_add]
      exact map_add η _ _)
    (by
      intro c w x
      simp only [map_smul]
      exact map_smul η _ _)

@[simp] theorem rootWitness_apply (C : X →ₗ[K] X →ₗ[K] Dual K E)
    (η : Dual K (Fin h → Dual K E)) (w : Fin h → Alphabet K E X) (x : X) :
    rootWitness C η w x = η (fun i => C (w i).1 x) := rfl

private theorem exists_annihilator {V W : Type} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (L : V →ₗ[K] W) (hn : ¬Function.Surjective L) :
    ∃ η : Dual K W, η ≠ 0 ∧ η.comp L = 0 := by
  obtain ⟨η, hη, hr⟩ := L.range.exists_le_ker_of_lt_top
    (lt_top_iff_ne_top.mpr (fun h => hn (LinearMap.range_eq_top.mp h)))
  refine ⟨η, hη, ?_⟩
  ext x
  exact hr ⟨x, rfl⟩

private theorem exists_nonzero_component (η : Dual K (Fin h → Dual K E)) (hη : η ≠ 0) :
    ∃ i : Fin h, η.comp (LinearMap.single K (fun _ : Fin h => Dual K E) i) ≠ 0 := by
  by_contra hn
  push Not at hn
  apply hη
  apply LinearMap.ext
  intro z
  change η z = 0
  rw [← Finset.univ_sum_single z, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  exact congrArg (fun f => f (z i)) (hn i)

private theorem annihilator_imp_witness (C : X →ₗ[K] X →ₗ[K] Dual K E)
    (w : Fin h → Alphabet K E X) (η : Dual K (Fin h → Dual K E))
    (hη : η.comp (rootLinear C w) = 0) : rootWitness C η w = 0 := by
  ext x
  have hh := congrArg (fun f => f (x, 0)) hη
  have hv : rootLinear C w (x, 0) = -(fun i => C (w i).1 x) := by ext i; simp
  simpa only [LinearMap.comp_apply, hv, map_neg, LinearMap.zero_apply, neg_eq_zero, rootWitness_apply] using hh

private theorem rootWitness_rank [FiniteDimensional K E] [FiniteDimensional K X]
    (C : X →ₗ[K] X →ₗ[K] Dual K E) {D : ℕ}
    (hD : ∀ e : E, e ≠ 0 → D ≤ finrank K (LinearMap.range (Exteriors.scalarForm C e)))
    (η : Dual K (Fin h → Dual K E)) (hη : η ≠ 0) :
    D ≤ finrank K (LinearMap.range (rootWitness C η)) := by
  obtain ⟨i, hi⟩ := exists_nonzero_component η hη
  obtain ⟨e, he⟩ := (Module.evalEquiv K E).surjective
    (η.comp (LinearMap.single K (fun _ : Fin h => Dual K E) i))
  have he0 : e ≠ 0 := by
    intro hz
    apply hi
    rw [← he, hz, map_zero]
  have hr : LinearMap.range (Exteriors.scalarForm C e) ≤ LinearMap.range (rootWitness C η) := by
    rintro _ ⟨x, rfl⟩
    refine ⟨Pi.single i (x, 0), ?_⟩
    ext z
    have hv : (fun j => C ((Pi.single i (x, (0 : Dual K E)) : Fin h → Alphabet K E X) j).1 z) =
        Pi.single i (C x z) := by
      funext j
      by_cases hj : j = i <;> simp [hj]
    rw [rootWitness_apply, hv]
    have hh := congrArg (fun f => f (C x z)) he
    exact hh.symm
  exact (hD e he0).trans (Submodule.finrank_mono hr)

private theorem card_dual_eq [Fintype K] {V : Type} [AddCommGroup V] [Module K V]
    [Fintype V] [Fintype (Dual K V)] : Fintype.card (Dual K V) = Fintype.card V := by
  rw [Module.card_eq_pow_finrank (K := K) (V := Dual K V), Subspace.dual_finrank_eq,
    ← Module.card_eq_pow_finrank (K := K) (V := V)]

variable [Fintype K] [Fintype E] [Fintype X] [Fintype (Dual K E)]

omit [Fintype K] [Fintype E] in
private theorem commonDensity_eq_fibre_prob
    (C : X →ₗ[K] X →ₗ[K] Dual K E) (w : Fin h → Alphabet K E X) :
    commonDensity K E X C w =
      uniformProb (fun z => rootLinear C w z = fun i => -(w i).2) := by
  unfold commonDensity
  congr 1
  funext z
  apply propext
  constructor
  · intro hz
    funext i
    change z.2 - C (w i).1 z.1 = -(w i).2
    rw [← hz i]
    abel
  · intro hz i
    have hi := congrFun hz i
    change z.2 - C (w i).1 z.1 = -(w i).2 at hi
    change (w i).2 + z.2 = C (w i).1 z.1
    calc (w i).2 + z.2 = (w i).2 + (z.2 - C (w i).1 z.1) + C (w i).1 z.1 := by abel
      _ = C (w i).1 z.1 := by rw [hi]; abel

theorem commonDensity_of_surjective
    (C : X →ₗ[K] X →ₗ[K] Dual K E) (w : Fin h → Alphabet K E X)
    (hw : Function.Surjective (rootLinear C w)) :
    commonDensity K E X C w = (density E)^h := by
  rw [commonDensity_eq_fibre_prob, linear_fibre_prob_of_surjective _ hw]
  simp [density, card_dual_eq (K := K), Nat.card_eq_fintype_card]

theorem commonDensity_one
    (C : X →ₗ[K] X →ₗ[K] Dual K E) (w : Fin 1 → Alphabet K E X) :
    commonDensity K E X C w = density E := by
  have hs : Function.Surjective (rootLinear C w) := by
    intro f
    refine ⟨(0, f 0), ?_⟩
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp
  simpa using commonDensity_of_surjective C w hs

theorem rank_failure_bound [FiniteDimensional K E] [FiniteDimensional K X]
    (C : X →ₗ[K] X →ₗ[K] Dual K E) {D : ℕ}
    (hD : ∀ e : E, e ≠ 0 → D ≤ finrank K (LinearMap.range (Exteriors.scalarForm C e))) :
    uniformProb (fun w : Fin h → Alphabet K E X => ¬Function.Surjective (rootLinear C w)) ≤
      (Fintype.card K : ℝ)^(finrank K E * h) / (Fintype.card K : ℝ)^D := by
  let : Fintype (Dual K (Fin h → Dual K E)) :=
    Fintype.ofInjective (fun η => (η : (Fin h → Dual K E) → K)) DFunLike.coe_injective
  have hcover : uniformProb (fun w : Fin h → Alphabet K E X =>
      ¬Function.Surjective (rootLinear C w)) ≤
      uniformProb (fun w => ∃ η : Dual K (Fin h → Dual K E),
        η ≠ 0 ∧ rootWitness C η w = 0) := by
    apply uniformProb_mono
    intro w hw
    obtain ⟨η, hη, hηw⟩ := exists_annihilator (rootLinear C w) hw
    exact ⟨η, hη, annihilator_imp_witness C w η hηw⟩
  have heach (η : Dual K (Fin h → Dual K E)) :
      uniformProb (fun w : Fin h → Alphabet K E X => η ≠ 0 ∧ rootWitness C η w = 0) ≤
        1 / (Fintype.card K : ℝ)^D := by
    by_cases hη : η = 0
    · subst η
      have hp : (fun w : Fin h → Alphabet K E X =>
          (0 : Dual K (Fin h → Dual K E)) ≠ 0 ∧ rootWitness C 0 w = 0) =
          (fun _ => False) := by funext w; simp
      rw [hp, uniformProb_false]
      positivity
    · exact (uniformProb_mono (fun _ hw => hw.2)).trans
        (linear_fibre_prob_le_rank (rootWitness C η) (rootWitness_rank C hD η hη) 0)
  have hu := uniformProb_exists_le_const
    (fun (η : Dual K (Fin h → Dual K E)) w => η ≠ 0 ∧ rootWitness C η w = 0)
    (1 / (Fintype.card K : ℝ)^D) heach
  have hc : Fintype.card (Dual K (Fin h → Dual K E)) =
      Fintype.card K ^ (finrank K E * h) := by
    rw [card_dual_eq (K := K), Fintype.card_fun, card_dual_eq (K := K),
      Module.card_eq_pow_finrank (K := K) (V := E), Fintype.card_fin, ← pow_mul]
  calc _ ≤ _ := hcover.trans hu
    _ = _ := by rw [hc, Nat.cast_pow]; ring

theorem marked_list_regularity [FiniteDimensional K E] [FiniteDimensional K X]
    (C : X →ₗ[K] X →ₗ[K] Dual K E) {D : ℕ}
    (hD : ∀ e : E, e ≠ 0 → D ≤ finrank K (LinearMap.range (Exteriors.scalarForm C e))) :
    uniformProb (fun w : Fin h → Alphabet K E X =>
      commonDensity K E X C w ≠ (density E)^h) ≤
      (Fintype.card K : ℝ)^(finrank K E * h) / (Fintype.card K : ℝ)^D := by
  apply (uniformProb_mono (fun w hw hs => hw (commonDensity_of_surjective C w hs))).trans
  exact rank_failure_bound C hD

end Incidence
