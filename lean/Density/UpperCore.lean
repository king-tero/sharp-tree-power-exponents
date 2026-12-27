import Density.UpperLift

noncomputable section
namespace Density
open BalancedTreePowers SimpleGraph Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]

lemma padTree_maxDensity_lt (T : RootedTree V) (hbal : T.IsBalanced) {r : ℕ}
    (hr : 2 ≤ r) (hu : T.density < (r : ℝ)+1) :
    (padTree T).maxDensity < ceiling T.density r := by
  classical
  obtain ⟨W,hW,hnW,heq⟩ := (padTree T).exists_eq_maxDensity
  obtain ⟨U,hU,hWU,hcard⟩ := padTree_subset_image T W hW
  have hnU : U.Nonempty := Finset.card_pos.mp (by rw [hcard]; exact hnW.card_pos)
  have hj : 0 < (U.card : ℝ) := Nat.cast_pos.mpr hnU.card_pos
  have hrp : 0 < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr1 : 0 ≤ (r : ℝ)-1 := by linarith
  have hbound := T.le_maxDensity hU hnU
  rw [(T.isBalanced_iff_maxDensity_eq_density).mp hbal] at hbound
  have hfirst : (T.eCount U : ℝ) ≤ T.density * U.card :=
    (div_le_iff₀ hj).mp hbound
  have hsecond := eCount_second_bound T hbal hu U hU hnU
  have hsub : 1 ≤ U.card := hnU.card_pos
  have hsecondR : (T.eCount U : ℝ) ≤ (U.card : ℝ)-1+(r : ℝ)*(U \ bareSet T).card := by
    exact_mod_cast hsecond
  have hparts : ((U \ bareSet T).card : ℝ) + ((U ∩ bareSet T).card : ℝ) = U.card := by
    exact_mod_cast Finset.card_sdiff_add_card_inter U (bareSet T)
  have hfirstmul := mul_le_mul_of_nonneg_left hfirst hr1
  have hweight : (r : ℝ)*((T.eCount U : ℝ)+(U ∩ bareSet T).card) ≤
      (((r : ℝ)-1)*T.density+(r : ℝ)+1)*U.card-1 := by
    nlinarith
  have hceil : (r : ℝ)*ceiling T.density r =
      ((r : ℝ)-1)*T.density+(r : ℝ)+1 := by
    unfold ceiling hubMass
    field_simp
    ring
  rw [heq, hWU, padTree_eCount_image, Finset.card_image_of_injective _ Sum.inl_injective,
    Nat.cast_add]
  apply (div_lt_iff₀ hj).mpr
  nlinarith

lemma padTree_power_copy (T : RootedTree V) (k : ℕ) :
    HasCopy ((padTree T).treePowerGraph k) (T.treePowerGraph k) := by
  let f : T.TreePowerVertex k → (padTree T).TreePowerVertex k := fun x =>
    match x with
    | .inl a => .inl ⟨Sum.inl a.val, (inl_mem_padRoots T a.val).mpr a.property⟩
    | .inr (i,a) => .inr (i, ⟨Sum.inl a.val, (padTree_inl_interior T a.val).mpr a.property⟩)
  refine ⟨⟨f, ?_⟩, ?_⟩
  · rintro (a|⟨i,a⟩) (b|⟨j,b⟩) h
    · exact h
    · exact h
    · exact h
    · exact h
  · rintro (a|⟨i,a⟩) (b|⟨j,b⟩) h
    · have hv : a.val = b.val := Sum.inl.inj (congrArg Subtype.val (Sum.inl.inj h))
      exact congrArg Sum.inl (Subtype.ext hv)
    · cases h
    · cases h
    · have hi : i = j := congrArg Prod.fst (Sum.inr.inj h)
      have hv : a.val = b.val := Sum.inl.inj
        (congrArg (fun p => p.2.val) (Sum.inr.inj h))
      exact congrArg Sum.inr (Prod.ext hi (Subtype.ext hv))

theorem exponent_upper_of_theoremTwo (hb : BalancedTreePowers.TheoremTwoStmt)
    (T : RootedTree V) (hbal : T.IsBalanced) {r k : ℕ} (hr : 2 ≤ r)
    (_hl : (r : ℝ) ≤ T.density) (hu : T.density < (r : ℝ)+1) (hk : 0 < k) :
    ∃ s : ℝ, 0 < s ∧ s < ceiling T.density r ∧
      BC.Upper (T.treePowerGraph k) (2-1/s) := by
  have hs := padTree_maxDensity_lt T hbal hr hu
  obtain ⟨C,hC,hCn⟩ := (hb (padTree T) k (by omega) (padTree_has_root T)).1
  refine ⟨(padTree T).maxDensity, (padTree T).maxDensity_pos, hs, C,hC,0,?_⟩
  intro n _
  calc
    (ex n (T.treePowerGraph k) : ℝ) ≤ (ex n ((padTree T).treePowerGraph k) : ℝ) :=
      Nat.cast_le.mpr (ex_mono_of_hasCopy (padTree_power_copy T k))
    _ ≤ C*(n : ℝ)^(2-1/(padTree T).maxDensity) := hCn n

end Density
