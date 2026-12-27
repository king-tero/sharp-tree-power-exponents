import Exteriors.Basic

noncomputable section
namespace Exteriors
open Module
open scoped Classical

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]

private def augLeft (e : E) : Dual K E →ₗ[K] Dual K E × K :=
  (LinearMap.id).prod (Dual.eval K E e)

private def augRight : Dual K E →ₗ[K] Dual K E × K :=
  (LinearMap.id).prod 0

@[simp] private lemma augLeft_apply (e : E) (f : Dual K E) :
    augLeft e f = (f, f e) := rfl
@[simp] private lemma augRight_apply (f : Dual K E) :
    augRight f = (f, 0) := rfl

private def biAlt {d : ℕ}
    (D : AlternatingMap K (Dual K E × K) K (Fin d ⊕ Fin d)) (e : E) :
    AlternatingMap K (Dual K E)
      (AlternatingMap K (Dual K E) K (Fin d)) (Fin d) where
  toFun v :=
    { toFun := fun w => D (Sum.elim (fun i => augLeft e (v i))
        (fun i => augRight (w i)))
      map_update_add' := by
        intro _ w i f g
        have hu (f : Dual K E) :
            Sum.elim (fun j => augLeft e (v j))
                (fun j => augRight (Function.update w i f j)) =
            Function.update (Sum.elim (fun j => augLeft e (v j))
                (fun j => augRight (w j))) (.inr i) (augRight f) := by
          funext j
          cases j with
      | inl j => by_cases hj : j = i <;> simp [hj]
      | inr j => by_cases hj : j = i <;> simp [hj]
        simp only [hu, map_add]
        exact D.map_update_add _ _ _ _
      map_update_smul' := by
        intro _ w i c f
        have hu (f : Dual K E) :
            Sum.elim (fun j => augLeft e (v j))
                (fun j => augRight (Function.update w i f j)) =
            Function.update (Sum.elim (fun j => augLeft e (v j))
                (fun j => augRight (w j))) (.inr i) (augRight f) := by
          funext j
          cases j with
      | inl j => by_cases hj : j = i <;> simp [hj]
      | inr j => by_cases hj : j = i <;> simp [hj]
        simp only [hu, map_smul]
        exact D.map_update_smul _ _ _ _
      map_eq_zero_of_eq' := by
        intro w i j hij hne
        apply D.map_eq_zero_of_eq (i := .inr i) (j := .inr j)
        · simpa using congrArg (augRight (K := K) (E := E)) hij
        · simpa using hne }
  map_update_add' := by
    intro _ v i f g
    apply AlternatingMap.ext
    intro w
    change D _ = D _ + D _
    have hu (f : Dual K E) :
        Sum.elim (fun j => augLeft e (Function.update v i f j))
            (fun j => augRight (w j)) =
        Function.update (Sum.elim (fun j => augLeft e (v j))
            (fun j => augRight (w j))) (.inl i) (augLeft e f) := by
      funext j
      cases j with
      | inl j => by_cases hj : j = i <;> simp [hj]
      | inr j => by_cases hj : j = i <;> simp [hj]
    simp only [hu, map_add]
    exact D.map_update_add _ _ _ _
  map_update_smul' := by
    intro _ v i c f
    apply AlternatingMap.ext
    intro w
    change D _ = c • D _
    have hu (f : Dual K E) :
        Sum.elim (fun j => augLeft e (Function.update v i f j))
            (fun j => augRight (w j)) =
        Function.update (Sum.elim (fun j => augLeft e (v j))
            (fun j => augRight (w j))) (.inl i) (augLeft e f) := by
      funext j
      cases j with
      | inl j => by_cases hj : j = i <;> simp [hj]
      | inr j => by_cases hj : j = i <;> simp [hj]
    simp only [hu, map_smul]
    exact D.map_update_smul _ _ _ _
  map_eq_zero_of_eq' := by
    intro v i j hij hne
    apply AlternatingMap.ext
    intro w
    change D _ = 0
    apply D.map_eq_zero_of_eq (i := .inl i) (j := .inl j)
    · simpa using congrArg (augLeft (K := K) e) hij
    · simpa using hne

private def pairAt {d : ℕ}
    (D : AlternatingMap K (Dual K E × K) K (Fin d ⊕ Fin d)) (e : E) :
    Block K E d →ₗ[K] Block K E d →ₗ[K] K :=
  (exteriorPower.alternatingMapLinearEquiv.toLinearMap).comp
    (exteriorPower.alternatingMapLinearEquiv (biAlt D e))

@[simp] private lemma pairAt_ιMulti {d : ℕ}
    (D : AlternatingMap K (Dual K E × K) K (Fin d ⊕ Fin d)) (e : E)
    (v w : Fin d → Dual K E) :
    pairAt D e (exteriorPower.ιMulti K d v) (exteriorPower.ιMulti K d w) =
      D (Sum.elim (fun i => (v i, v i e)) (fun i => (w i, 0))) := by
  simp [pairAt, biAlt]

private def detAlt {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (b : Basis ι K (Dual K E)) (σ : (ι ⊕ Unit) ≃ (Fin d ⊕ Fin d)) :
    AlternatingMap K (Dual K E × K) K (Fin d ⊕ Fin d) :=
  (b.prod (Basis.singleton Unit K)).det.domDomCongr σ

private def bottomRow {ι : Type} {d : ℕ}
    (σ : (ι ⊕ Unit) ≃ (Fin d ⊕ Fin d)) (e : E)
    (v _w : Fin d → Dual K E) : (ι ⊕ Unit) → K :=
  fun j => Sum.elim (fun i => v i e) (fun _ => 0) (σ j)

private def detMatrix {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (b : Basis ι K (Dual K E)) (σ : (ι ⊕ Unit) ≃ (Fin d ⊕ Fin d)) (e : E)
    (v w : Fin d → Dual K E) : Matrix (ι ⊕ Unit) (ι ⊕ Unit) K :=
  (b.prod (Basis.singleton Unit K)).toMatrix
    (fun j => Sum.elim (fun i => (v i, v i e)) (fun i => (w i, 0)) (σ j))

private lemma detMatrix_update {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (b : Basis ι K (Dual K E)) (σ : (ι ⊕ Unit) ≃ (Fin d ⊕ Fin d)) (e : E)
    (v w : Fin d → Dual K E) :
    detMatrix b σ e v w =
      (detMatrix b σ 0 v w).updateRow (.inr ()) (bottomRow σ e v w) := by
  ext i j
  cases i with
  | inl i =>
    cases h : σ j <;>
      simp [detMatrix, Matrix.updateRow_apply, Basis.toMatrix_apply,
        Basis.prod_repr_inl, h]
  | inr i =>
    cases i
    cases h : σ j <;>
      simp [detMatrix, Matrix.updateRow_apply, Basis.toMatrix_apply,
        Basis.prod_repr_inr, bottomRow, h]

private lemma detAlt_add {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (b : Basis ι K (Dual K E)) (σ : (ι ⊕ Unit) ≃ (Fin d ⊕ Fin d)) (e f : E)
    (v w : Fin d → Dual K E) :
    pairAt (detAlt b σ) (e + f) (exteriorPower.ιMulti K d v)
        (exteriorPower.ιMulti K d w) =
      pairAt (detAlt b σ) e (exteriorPower.ιMulti K d v)
        (exteriorPower.ιMulti K d w) +
      pairAt (detAlt b σ) f (exteriorPower.ιMulti K d v)
        (exteriorPower.ιMulti K d w) := by
  simp only [pairAt_ιMulti, detAlt, AlternatingMap.domDomCongr_apply, Basis.det_apply]
  change (detMatrix b σ (e + f) v w).det =
    (detMatrix b σ e v w).det + (detMatrix b σ f v w).det
  rw [detMatrix_update b σ (e + f), detMatrix_update b σ e, detMatrix_update b σ f]
  have hb : bottomRow σ (e + f) v w = bottomRow σ e v w + bottomRow σ f v w := by
    funext j
    cases h : σ j <;> simp [bottomRow, h]
  rw [hb, Matrix.det_updateRow_add]

private lemma detAlt_smul {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (b : Basis ι K (Dual K E)) (σ : (ι ⊕ Unit) ≃ (Fin d ⊕ Fin d)) (c : K) (e : E)
    (v w : Fin d → Dual K E) :
    pairAt (detAlt b σ) (c • e) (exteriorPower.ιMulti K d v)
        (exteriorPower.ιMulti K d w) =
      c • pairAt (detAlt b σ) e (exteriorPower.ιMulti K d v)
        (exteriorPower.ιMulti K d w) := by
  simp only [pairAt_ιMulti, detAlt, AlternatingMap.domDomCongr_apply, Basis.det_apply]
  change (detMatrix b σ (c • e) v w).det = c • (detMatrix b σ e v w).det
  rw [detMatrix_update b σ (c • e), detMatrix_update b σ e]
  have hb : bottomRow σ (c • e) v w = c • bottomRow σ e v w := by
    funext j
    cases h : σ j <;> simp [bottomRow, h]
  rw [hb, Matrix.det_updateRow_smul]
  rfl

private lemma pairAt_add {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (b : Basis ι K (Dual K E)) (σ : (ι ⊕ Unit) ≃ (Fin d ⊕ Fin d)) (e f : E) :
    pairAt (detAlt b σ) (e + f) = pairAt (detAlt b σ) e + pairAt (detAlt b σ) f := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro w
  exact detAlt_add b σ e f v w

private lemma pairAt_smul {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (b : Basis ι K (Dual K E)) (σ : (ι ⊕ Unit) ≃ (Fin d ⊕ Fin d)) (c : K) (e : E) :
    pairAt (detAlt b σ) (c • e) = c • pairAt (detAlt b σ) e := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro w
  exact detAlt_smul b σ c e v w

private def pair {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (b : Basis ι K (Dual K E)) (σ : (ι ⊕ Unit) ≃ (Fin d ⊕ Fin d)) :
    Block K E d →ₗ[K] Block K E d →ₗ[K] Dual K E :=
  LinearMap.mk₂ K
    (fun x y =>
      { toFun := fun e => pairAt (detAlt b σ) e x y
        map_add' := by intro e f; rw [pairAt_add]; rfl
        map_smul' := by intro c e; rw [pairAt_smul]; rfl })
    (by
      intro x x' y
      ext e
      change pairAt (detAlt b σ) e (x + x') y = _
      simp only [map_add, LinearMap.add_apply]
      rfl)
    (by
      intro c x y
      ext e
      change pairAt (detAlt b σ) e (c • x) y = _
      simp only [map_smul, LinearMap.smul_apply]
      rfl)
    (by
      intro x y y'
      ext e
      change pairAt (detAlt b σ) e x (y + y') = _
      rw [map_add]
      rfl)
    (by
      intro c x y
      ext e
      change pairAt (detAlt b σ) e x (c • y) = _
      rw [map_smul]
      rfl)

@[simp] private lemma pair_apply {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (b : Basis ι K (Dual K E)) (σ : (ι ⊕ Unit) ≃ (Fin d ⊕ Fin d))
    (e : E) (x y : Block K E d) :
    pair b σ x y e = pairAt (detAlt b σ) e x y := rfl

private lemma detAlt_zero_of_kill {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (b : Basis ι K (Dual K E)) (σ : (ι ⊕ Unit) ≃ (Fin d ⊕ Fin d))
    (L : Dual K E × K →ₗ[K] K) (hL : L ≠ 0)
    (v : (Fin d ⊕ Fin d) → Dual K E × K) (hv : ∀ i, L (v i) = 0) :
    detAlt b σ v = 0 := by
  by_contra h
  change (b.prod (Basis.singleton Unit K)).det (v ∘ σ) ≠ 0 at h
  obtain ⟨hli, hspan⟩ :=
    (b.prod (Basis.singleton Unit K)).is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr h)
  let b' := Basis.mk hli hspan.ge
  apply hL
  apply b'.ext
  intro i
  simpa [b', Basis.coe_mk] using hv (σ i)

private lemma pairAt_kill_left {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (b : Basis ι K (Dual K E)) (σ : (ι ⊕ Unit) ≃ (Fin d ⊕ Fin d))
    (U : Submodule K E) (e : E) (he : e ∈ U)
    (x : Block K E d) (hx : x ∈ part d U) : pairAt (detAlt b σ) e x = 0 := by
  have hle : part d U ≤ LinearMap.ker (pairAt (detAlt b σ) e) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, hv, rfl⟩
    change pairAt (detAlt b σ) e (exteriorPower.ιMulti K d v) = 0
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro w
    simp only [LinearMap.compAlternatingMap_apply, pairAt_ιMulti]
    apply detAlt_zero_of_kill b σ (LinearMap.snd K (Dual K E) K)
    · intro h
      have := congrArg (fun f => f (0, 1)) h
      simp at this
    · intro i
      cases i <;> simp [hv _ e he]
  exact hle hx

private lemma pairAt_kill_right {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (b : Basis ι K (Dual K E)) (σ : (ι ⊕ Unit) ≃ (Fin d ⊕ Fin d))
    (U : Submodule K E) (e : E) (he : e ∈ U)
    (x : Block K E d) (hx : x ∈ part d U) : (pairAt (detAlt b σ) e).flip x = 0 := by
  have hle : part d U ≤ LinearMap.ker (pairAt (detAlt b σ) e).flip := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, hv, rfl⟩
    change (pairAt (detAlt b σ) e).flip (exteriorPower.ιMulti K d v) = 0
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro w
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.flip_apply, pairAt_ιMulti]
    apply detAlt_zero_of_kill b σ
      ((Dual.eval K E e).comp (LinearMap.fst K (Dual K E) K) -
        LinearMap.snd K (Dual K E) K)
    · intro h
      have := congrArg (fun f => f (0, 1)) h
      simp at this
    · intro i
      cases i <;> simp [hv _ e he]
  exact hle hx

private abbrev TopIndex (n : ℕ) := Option (Fin n ⊕ Fin n)

private def leftIndex {n : ℕ} : Fin (n + 1) → TopIndex n :=
  Fin.cases none (fun i => some (.inl i))

private def rightIndex {n : ℕ} : Fin (n + 1) → TopIndex n :=
  Fin.cases none (fun i => some (.inr i))

private lemma augmented_independent {n : ℕ}
    (b : Basis (TopIndex n) K (Dual K E)) (e : E) (he : b none e ≠ 0) :
    LinearIndependent K
      (Sum.elim (fun i => (b (leftIndex i), b (leftIndex i) e))
        (fun i => (b (rightIndex i), (0 : K)))) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have hl (j : Fin n) : c (.inl j.succ) = 0 := by
    have h := congrArg
      (fun z => ((b.coord (some (.inl j))).comp (LinearMap.fst K (Dual K E) K)) z) hc
    simp only [map_sum, map_smul, map_zero] at h
    simpa [Fintype.sum_sum_type, Fin.sum_univ_succ, leftIndex, rightIndex,
      Basis.coord_apply, Finsupp.single_apply] using h
  have hr (j : Fin n) : c (.inr j.succ) = 0 := by
    have h := congrArg
      (fun z => ((b.coord (some (.inr j))).comp (LinearMap.fst K (Dual K E) K)) z) hc
    simp only [map_sum, map_smul, map_zero] at h
    simpa [Fintype.sum_sum_type, Fin.sum_univ_succ, leftIndex, rightIndex,
      Basis.coord_apply, Finsupp.single_apply] using h
  have h0 : c (.inl 0) + c (.inr 0) = 0 := by
    have h := congrArg
      (fun z => ((b.coord none).comp (LinearMap.fst K (Dual K E) K)) z) hc
    simp only [map_sum, map_smul, map_zero] at h
    simpa [Fintype.sum_sum_type, Fin.sum_univ_succ, leftIndex, rightIndex,
      Basis.coord_apply, Finsupp.single_apply] using h
  have hbot : c (.inl 0) * b none e = 0 := by
    have h := congrArg (LinearMap.snd K (Dual K E) K) hc
    simp only [map_sum, map_smul, map_zero] at h
    simpa [Fintype.sum_sum_type, Fin.sum_univ_succ, leftIndex, rightIndex, hl, hr] using h
  have hl0 : c (.inl 0) = 0 := (mul_eq_zero.mp hbot).resolve_right he
  have hr0 : c (.inr 0) = 0 := by simpa [hl0] using h0
  cases i with
  | inl i => exact Fin.cases hl0 hl i
  | inr i => exact Fin.cases hr0 hr i

private lemma basis_nonzero_eval {ι : Type} [Fintype ι]
    (b : Basis ι K (Dual K E)) (e : E) (he : e ≠ 0) : ∃ i, b i e ≠ 0 := by
  by_contra h
  push Not at h
  have hz : Dual.eval K E e = 0 := by
    apply b.ext
    intro i
    exact h i
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K he
  have := congrArg (fun g => g f) hz
  simp [hf] at this

private lemma pair_nonzero {n : ℕ}
    (b : Basis (TopIndex n) K (Dual K E))
    (σ : (TopIndex n ⊕ Unit) ≃ (Fin (n + 1) ⊕ Fin (n + 1)))
    (e : E) (he : e ≠ 0) :
    ∃ x y, pair b σ x y e ≠ 0 := by
  obtain ⟨j, hj⟩ := basis_nonzero_eval b e he
  let b' := b.reindex (Equiv.swap none j)
  have he' : b' none e ≠ 0 := by simpa [b'] using hj
  let v : Fin (n + 1) → Dual K E := fun i => b' (leftIndex i)
  let w : Fin (n + 1) → Dual K E := fun i => b' (rightIndex i)
  let z : (Fin (n + 1) ⊕ Fin (n + 1)) → Dual K E × K :=
    Sum.elim (fun i => (v i, v i e)) (fun i => (w i, 0))
  have hli : LinearIndependent K (z ∘ σ) :=
    (augmented_independent b' e he').comp σ σ.injective
  have hcard : Fintype.card (TopIndex n ⊕ Unit) = finrank K (Dual K E × K) :=
    (finrank_eq_card_basis (b.prod (Basis.singleton Unit K))).symm
  have hspan : Submodule.span K (Set.range (z ∘ σ)) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank hcard
  have hdet : (b.prod (Basis.singleton Unit K)).det (z ∘ σ) ≠ 0 :=
    isUnit_iff_ne_zero.mp ((b.prod (Basis.singleton Unit K)).is_basis_iff_det.mp ⟨hli, hspan⟩)
  refine ⟨exteriorPower.ιMulti K (n + 1) v, exteriorPower.ιMulti K (n + 1) w, ?_⟩
  simpa [pair_apply, pairAt_ιMulti, detAlt, AlternatingMap.domDomCongr_apply, z] using hdet

theorem exteriors_pair [FiniteDimensional K E] {d : ℕ}
    (hd : 1 ≤ d) (hm : finrank K E + 1 = 2 * d) :
    ∃ B : Block K E d →ₗ[K] Block K E d →ₗ[K] Dual K E,
      (∀ U : Submodule K E, ∀ e ∈ U, ∀ x ∈ part d U, ∀ y,
        B x y e = 0 ∧ B y x e = 0) ∧
      (∀ e : E, e ≠ 0 → ∃ x y, B x y e ≠ 0) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hdim : finrank K (Dual K E) = Fintype.card (TopIndex n) := by
    rw [Subspace.dual_finrank_eq]
    simp only [TopIndex, Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
    omega
  let b : Basis (TopIndex n) K (Dual K E) :=
    (Module.finBasisOfFinrankEq K (Dual K E) hdim).reindex
      (Fintype.equivFin (TopIndex n)).symm
  let σ : (TopIndex n ⊕ Unit) ≃ (Fin (n + 1) ⊕ Fin (n + 1)) :=
    Fintype.equivOfCardEq (by simp [TopIndex]; omega)
  refine ⟨pair b σ, ?_, pair_nonzero b σ⟩
  intro U e he x hx y
  constructor
  · rw [pair_apply, pairAt_kill_left b σ U e he x hx]
    rfl
  · change (pairAt (detAlt b σ) e).flip x y = 0
    rw [pairAt_kill_right b σ U e he x hx]
    rfl

end Exteriors
