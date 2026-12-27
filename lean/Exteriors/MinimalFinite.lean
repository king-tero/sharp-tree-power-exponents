import Exteriors.MinimalAlgebra

noncomputable section
open Module Finset
open scoped Classical
namespace Exteriors.Minimal

variable {K V A : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup A] [Module K A]

abbrev Family {d : ℕ} (ξ : AlternatingMap K V A (Fin d))
    (P : Submodule K V) (j : ℕ) :=
  {U : Submodule K V // MaxZero ξ P U ∧ finrank K P = finrank K U + j}

abbrev Good {n : ℕ} (ξ : AlternatingMap K V A (Fin (n+1)))
    (P U : Submodule K V) := {x : U // (x : V) ∉ radical ξ P}

abbrev Pairs {n : ℕ} (ξ : AlternatingMap K V A (Fin (n+1)))
    (P : Submodule K V) (j : ℕ) := Σ U : Family ξ P j, Good ξ P U.val

theorem card_le_one_subsingleton {T : Type} [Subsingleton T] : Nat.card T ≤ 1 := by
  have h := Nat.card_le_card_of_injective (fun _ : T => Unit.unit)
    (fun _ _ _ => Subsingleton.elim _ _)
  simpa only [show Nat.card Unit = 1 by simp] using h

theorem card_le_twice_nonmem (U R : Submodule K V) [Finite U]
    (h : ∃ x ∈ U, x ∉ R) :
    Nat.card U ≤ 2 * Nat.card {x : U // (x : V) ∉ R} := by
  classical
  obtain ⟨x,hx,hxR⟩ := h
  let x0 : U := ⟨x,hx⟩
  let G := {x : U // (x : V) ∉ R}
  have hg : ∀ y : U, (y : V) ∈ R → ((y+x0 : U) : V) ∉ R := by
    intro y hy hh
    have h0 := R.sub_mem hh hy
    have h1 : x ∈ R := by simpa only [Submodule.coe_add, x0, add_sub_cancel_left] using h0
    exact hxR h1
  let f : U → Bool × G := fun y => if hy : (y : V) ∈ R then
    (false, ⟨y+x0,hg y hy⟩) else (true,⟨y,hy⟩)
  have hinj : Function.Injective f := by
    intro y z he
    by_cases hy : (y : V) ∈ R <;> by_cases hz : (z : V) ∈ R
    · have hh := congrArg (fun v : Bool × G => v.2.val) he
      have h1 : y+x0=z+x0 := by simpa only [f, dite_eq_left hy, dite_eq_left hz] using hh
      exact add_right_cancel h1
    · have hh := congrArg Prod.fst he
      simp only [f, dite_eq_left hy, dite_eq_right hz, Bool.false_eq_true] at hh
    · have hh := congrArg Prod.fst he
      simp only [f, dite_eq_right hy, dite_eq_left hz, Bool.true_eq_false] at hh
    · have hh := congrArg (fun v : Bool × G => v.2.val) he
      simpa only [f, dite_eq_right hy, dite_eq_right hz] using hh
  have hc := Nat.card_le_card_of_injective f hinj
  simpa only [Nat.card_prod, show Nat.card Bool = 2 by simp] using hc

theorem exists_maxZero [Finite K] [FiniteDimensional K V] {d : ℕ}
    (ξ : AlternatingMap K V A (Fin d)) (P U : Submodule K V)
    (hU : U ≤ P) (hz : Vanishes ξ U) : ∃ M, U ≤ M ∧ MaxZero ξ P M := by
  classical
  let : Finite V := Module.finite_of_finite K
  let : Fintype (Submodule K V) := Fintype.ofFinite _
  let s : Finset (Submodule K V) := univ.filter fun M => U ≤ M ∧ M ≤ P ∧ Vanishes ξ M
  have hs : s.Nonempty := ⟨U, by simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨le_rfl,hU,hz⟩⟩
  obtain ⟨M,hM,hmax⟩ := Finset.exists_max_image s (fun M => finrank K M) hs
  have hm : U ≤ M ∧ M ≤ P ∧ Vanishes ξ M := by simpa only [s, Finset.mem_filter, Finset.mem_univ, true_and] using hM
  refine ⟨M,hm.1,hm.2.1,hm.2.2,?_⟩
  intro S hMS hSP hzS
  have hSm : S ∈ s := by
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hm.1.trans hMS.le,hSP,hzS⟩
  have hdim := Submodule.finrank_lt_finrank_of_lt hMS
  have hdim' := hmax S hSm
  omega

theorem family_card_zero {ξ : AlternatingMap K V A (Fin 0)} (P : Submodule K V) (j : ℕ) :
    Nat.card (Family ξ P j) ≤ 1 := by
  have : Subsingleton (Family ξ P j) := ⟨by
    intro U W
    apply Subtype.ext
    exact (maxZero_zero_eq U.property.1).trans (maxZero_zero_eq W.property.1).symm⟩
  exact card_le_one_subsingleton

theorem family_card_one {ξ : AlternatingMap K V A (Fin 1)} (P : Submodule K V) (j : ℕ) :
    Nat.card (Family ξ P j) ≤ 1 := by
  have : Subsingleton (Family ξ P j) := ⟨by
    intro U W
    apply Subtype.ext
    exact (maxZero_one_eq U.property.1).trans (maxZero_one_eq W.property.1).symm⟩
  exact card_le_one_subsingleton

theorem family_card_codim_zero [FiniteDimensional K V] {d : ℕ}
    (ξ : AlternatingMap K V A (Fin d)) (P : Submodule K V) :
    Nat.card (Family ξ P 0) ≤ 1 := by
  have he : ∀ U : Family ξ P 0, U.val = P := by
    intro U
    apply Submodule.eq_of_le_of_finrank_eq U.property.1.1
    simpa only [Nat.add_zero] using U.property.2.symm
  have : Subsingleton (Family ξ P 0) := ⟨by
    intro U W
    exact Subtype.ext ((he U).trans (he W).symm)⟩
  exact card_le_one_subsingleton

theorem card_codim [Fintype K] [FiniteDimensional K V]
    {P U : Submodule K V} {j : ℕ} (h : finrank K P = finrank K U+j) :
    Nat.card P = (Fintype.card K)^j * Nat.card U := by
  rw [Module.natCard_eq_pow_finrank (K := K) (V := P),
    Module.natCard_eq_pow_finrank (K := K) (V := U),h,pow_add]
  simp only [Nat.card_eq_fintype_card]
  exact Nat.mul_comm _ _

theorem card_codim_small [Fintype K] [FiniteDimensional K V]
    {P U : Submodule K V} {j : ℕ} (h : finrank K P = finrank K U+j) :
    Nat.card U = (Fintype.card K)^(finrank K P-j) := by
  have he : finrank K U = finrank K P-j := by omega
  rw [Module.natCard_eq_pow_finrank (K := K) (V := U),he,Nat.card_eq_fintype_card]

theorem pair_lower [Fintype K] [FiniteDimensional K V] {n j : ℕ}
    (ξ : AlternatingMap K V A (Fin (n+2))) (P : Submodule K V) (hj : 0<j) :
    Nat.card (Family ξ P j) * (Fintype.card K)^(finrank K P-j) ≤
      2*Nat.card (Pairs ξ P j) := by
  classical
  let : Finite V := Module.finite_of_finite K
  let : Fintype (Submodule K V) := Fintype.ofFinite _
  have hs : ∀ U : Family ξ P j,
      (Fintype.card K)^(finrank K P-j) ≤ 2*Nat.card (Good ξ P U.val) := by
    intro U
    have hlt : U.val < P := by
      refine lt_of_le_of_ne U.property.1.1 ?_
      intro he
      have hd := U.property.2
      rw [he] at hd
      omega
    have hg := maxZero_exists_good U.property.1 hlt
    have hc := card_le_twice_nonmem U.val (radical ξ P) hg
    rwa [card_codim_small U.property.2] at hc
  have hsum := Finset.sum_le_sum (s := (univ : Finset (Family ξ P j)))
    (fun U _ => hs U)
  rw [Nat.card_eq_fintype_card (α := Family ξ P j),Nat.card_sigma]
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, ← Finset.mul_sum] using hsum

abbrev Cover {n : ℕ} (ξ : AlternatingMap K V A (Fin (n+1)))
    (P : Submodule K V) (j : ℕ) :=
  Σ φ : P, Σ l : Fin j,
    Σ M : Family (ξ.curryLeft φ.val) P (l.val+1),
      Family ξ M.val (j-(l.val+1))

theorem exists_cover [Fintype K] [FiniteDimensional K V] {n j : ℕ}
    (ξ : AlternatingMap K V A (Fin (n+2))) (P : Submodule K V)
    (u : Pairs ξ P j) : ∃ t : Cover ξ P j,
      t.2.2.2.val=u.1.val ∧ t.1.val=u.2.val.val := by
  rcases u with ⟨U,φ⟩
  let ψ : P := ⟨φ.val.val,U.property.1.1 φ.val.property⟩
  have hn : ¬Vanishes (ξ.curryLeft ψ.val) P := φ.property
  have hv : Vanishes (ξ.curryLeft ψ.val) U.val :=
    contraction_vanishes U.property.1.2.1 φ.val.property
  obtain ⟨M,hUM,hM⟩ := exists_maxZero (ξ.curryLeft ψ.val) P U.val U.property.1.1 hv
  have hMP : M<P := by
    refine lt_of_le_of_ne hM.1 ?_
    intro he
    exact hn (he ▸ hM.2.1)
  have hdMP := Submodule.finrank_lt_finrank_of_lt hMP
  have hdUM := Submodule.finrank_mono hUM
  have hdU := U.property.2
  let l : Fin j := ⟨finrank K P-finrank K M-1,by omega⟩
  have hl : l.val+1=finrank K P-finrank K M := by dsimp [l]; omega
  have hdimM : finrank K P=finrank K M+(l.val+1) := by omega
  have hdimU : finrank K M=finrank K U.val+(j-(l.val+1)) := by omega
  refine ⟨⟨ψ,l,⟨M,hM,hdimM⟩,⟨U.val,maxZero_restrict U.property.1 hUM hM.1,hdimU⟩⟩,rfl,rfl⟩

theorem pairs_ext {n j : ℕ} {ξ : AlternatingMap K V A (Fin (n+1))}
    {P : Submodule K V} {u v : Pairs ξ P j}
    (hU : u.1.val=v.1.val) (hφ : u.2.val.val=v.2.val.val) : u=v := by
  rcases u with ⟨U,x⟩
  rcases v with ⟨W,y⟩
  have he : U=W := Subtype.ext hU
  subst W
  have he' : x=y := Subtype.ext (Subtype.ext hφ)
  subst y
  rfl

theorem pair_le_cover [Fintype K] [FiniteDimensional K V] {n j : ℕ}
    (ξ : AlternatingMap K V A (Fin (n+2))) (P : Submodule K V) :
    Nat.card (Pairs ξ P j) ≤ Nat.card (Cover ξ P j) := by
  classical
  let : Finite V := Module.finite_of_finite K
  let f : Pairs ξ P j → Cover ξ P j := fun u => Classical.choose (exists_cover ξ P u)
  have hf : ∀ u, (f u).2.2.2.val=u.1.val ∧ (f u).1.val=u.2.val.val :=
    fun u => Classical.choose_spec (exists_cover ξ P u)
  apply Nat.card_le_card_of_injective f
  intro u v he
  apply pairs_ext
  · exact (hf u).1.symm.trans ((congrArg (fun t : Cover ξ P j => t.2.2.2.val) he).trans (hf v).1)
  · exact (hf u).2.symm.trans ((congrArg (fun t : Cover ξ P j => t.1.val) he).trans (hf v).2)

end Exteriors.Minimal
