import Endpoint.Value

noncomputable section
namespace FromLeft
open BalancedTreePowers Finset
open scoped Classical

private theorem padded_below {V : Type} [Fintype V] [DecidableEq V]
    (T : RootedTree V) (hbal : T.IsBalanced) {r : ℕ}
    (hr : 2≤r) (hu : T.density<(r:ℝ)) : (Density.padTree T).maxDensity<(r:ℝ) := by
  obtain ⟨W,hW,hnW,heq⟩ := (Density.padTree T).exists_eq_maxDensity
  obtain ⟨U,hU,hWU,hcard⟩ := Density.padTree_subset_image T W hW
  have hnU : U.Nonempty := Finset.card_pos.mp (by rw [hcard]; exact hnW.card_pos)
  have hj : (0:ℝ)<U.card := Nat.cast_pos.mpr hnU.card_pos
  have hru : T.density<((r-1:ℕ):ℝ)+1 := by
    rw [Nat.cast_sub (by omega : 1≤r)]
    push_cast
    linarith
  have hs := Density.eCount_second_bound T hbal hru U hU hnU
  have hparts := Finset.card_sdiff_add_card_inter U (Density.bareSet T)
  have hpartsMul := congrArg (fun z : ℕ => (r-1)*z) hparts
  have hrsub : r-1+1=r := by omega
  have hrmul := congrArg (fun z : ℕ => z*U.card) hrsub
  have hcardsub : U.card-1+1=U.card := by have := hnU.card_pos; omega
  have hz : (U∩Density.bareSet T).card≤(r-1)*(U∩Density.bareSet T).card :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hb : T.eCount U+(U∩Density.bareSet T).card<r*U.card := by
    nlinarith
  rw [heq,hWU,Density.padTree_eCount_image,
    Finset.card_image_of_injective _ Sum.inl_injective]
  apply (div_lt_iff₀ hj).mpr
  exact_mod_cast hb

theorem below {r : ℕ} {ρ γ : ℝ} {L : Bool}
    (hr : 2≤r) (hu : ρ<(r:ℝ)) (h : γ∈Density.spectrum ρ L) :
    γ<2-1/(r:ℝ) := by
  obtain ⟨V,hv,hd,T,hbal,hρ,_,k,hk,hlo⟩ := h
  have hp := padded_below T hbal hr (by rwa [hρ])
  obtain ⟨C,hC,hCn⟩ :=
    (theorem_two (Density.padTree T) k (by omega) (Density.padTree_has_root T)).1
  have hupper : BC.Upper (T.treePowerGraph k)
      (2-1/(Density.padTree T).maxDensity) := by
    refine ⟨C,hC,0,?_⟩
    intro n _
    exact (Nat.cast_le.mpr (ex_mono_of_hasCopy (Density.padTree_power_copy T k))).trans (hCn n)
  have hγ : γ≤2-1/(Density.padTree T).maxDensity :=
    le_of_not_gt (fun hh => hlo.not_upper hh hupper)
  exact hγ.trans_lt (Density.exponent_strict (Density.padTree T).maxDensity_pos hp)

end FromLeft
