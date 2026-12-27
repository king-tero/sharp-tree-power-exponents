import Envelope.ProfileFinite

noncomputable section
namespace Envelope
open BalancedTreePowers Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]

lemma padTree_maxDensity_le_C (T : RootedTree V) (hbal : T.IsBalanced)
    {r A B b : ℕ} (hr : 2 ≤ r) (hl : (r:ℝ) ≤ T.density)
    (hu : T.density < (r:ℝ)+1) (hA : 0 < A) (hB : 0 < B)
    (h : (r:ℝ)+1-T.density = (A:ℝ)/B) (hb : bareCount T ≤ b) :
    (Density.padTree T).maxDensity ≤ C T.density r A B b := by
  obtain ⟨W,hW,hnW,heq⟩ := (Density.padTree T).exists_eq_maxDensity
  obtain ⟨U,hU,hWU,hcard⟩ := Density.padTree_subset_image T W hW
  have hnU : U.Nonempty := Finset.card_pos.mp (by rw [hcard]; exact hnW.card_pos)
  have hj : 0 < (U.card:ℝ) := Nat.cast_pos.mpr hnU.card_pos
  have hbound := T.le_maxDensity hU hnU
  rw [(T.isBalanced_iff_maxDensity_eq_density).mp hbal] at hbound
  have hfirst : (T.eCount U:ℝ) ≤ T.density*U.card := (div_le_iff₀ hj).mp hbound
  have hi : (U ∩ Density.bareSet T).card ≤ b :=
    (Finset.card_le_card (Finset.inter_subset_right)).trans hb
  have hsecond := Density.eCount_second_bound T hbal hu U hU hnU
  have hparts := Finset.card_sdiff_add_card_inter U (Density.bareSet T)
  have hsub : U.card-1+1=U.card := Nat.sub_add_cancel hnU.card_pos
  have hcap : T.eCount U+r*(U ∩ Density.bareSet T).card+1 ≤ (r+1)*U.card := by
    nlinarith
  rw [heq,hWU,Density.padTree_eCount_image,
    Finset.card_image_of_injective _ Sum.inl_injective]
  by_cases hi0 : (U ∩ Density.bareSet T).card = 0
  · simpa only [hi0, Nat.add_zero] using hbound.trans (rho_le_C T.density r A B b)
  · exact finite_bound hr hl hu hA hB h hnU.card_pos (by omega) hi hfirst hcap

lemma exponent_mono {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    2-1/s ≤ 2-1/t := by
  rcases hst.eq_or_lt with h | h
  · rw [h]
  · exact (Density.exponent_strict hs h).le

lemma upper_mono {X : Type} {F : SimpleGraph X} {s t : ℝ}
    (hst : s ≤ t) (hs : BC.Upper F s) : BC.Upper F t := by
  obtain ⟨K,hK,n₀,hn⟩ := hs
  refine ⟨K,hK,max n₀ 1,?_⟩
  intro n hn'
  have hnp : (1:ℝ) ≤ n := by exact_mod_cast (le_trans (le_max_right n₀ 1) hn')
  exact (hn n (le_trans (le_max_left n₀ 1) hn')).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnp hst) hK.le)

theorem exponent_upper (T : RootedTree V) (hbal : T.IsBalanced)
    {r A B b k : ℕ} (hr : 2 ≤ r) (hl : (r:ℝ) ≤ T.density)
    (hu : T.density < (r:ℝ)+1) (hA : 0 < A) (hB : 0 < B)
    (h : (r:ℝ)+1-T.density = (A:ℝ)/B) (hb : bareCount T ≤ b) (hk : 0 < k) :
    BC.Upper (T.treePowerGraph k) (2-1/C T.density r A B b) := by
  have hD := padTree_maxDensity_le_C T hbal hr hl hu hA hB h hb
  obtain ⟨K,hK,hn⟩ := (BalancedTreePowers.theorem_two (Density.padTree T) k (by omega)
    (Density.padTree_has_root T)).1
  apply upper_mono (exponent_mono (Density.padTree T).maxDensity_pos hD)
  refine ⟨K,hK,0,?_⟩
  intro n _
  exact (Nat.cast_le.mpr (ex_mono_of_hasCopy (Density.padTree_power_copy T k))).trans (hn n)

theorem spectrum_bound {ρ γ : ℝ} {r A B b : ℕ} {leaves exact : Bool}
    (hr : 2 ≤ r) (hl : (r:ℝ) ≤ ρ) (hu : ρ < (r:ℝ)+1)
    (hA : 0 < A) (hB : 0 < B) (h : (r:ℝ)+1-ρ = (A:ℝ)/B)
    (hγ : γ ∈ spectrum ρ leaves b exact) : γ ≤ 2-1/C ρ r A B b := by
  obtain ⟨V,hV,hd,T,hbal,rfl,_,hb,k,hk,hlo⟩ := hγ
  have hb' : bareCount T ≤ b := by
    cases exact
    · exact hb
    · exact le_of_eq hb
  have hu' := exponent_upper T hbal hr hl hu hA hB h hb' hk
  exact le_of_not_gt (fun hh => hlo.not_upper hh hu')

end Envelope
