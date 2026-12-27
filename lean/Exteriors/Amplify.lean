import Exteriors.Basic

noncomputable section
namespace Exteriors
open Module
open scoped Classical

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d D : ℕ}

def amplify (B : Block K E d →ₗ[K] Block K E d →ₗ[K] Dual K E) :
    Rows K E d D →ₗ[K] Rows K E d D →ₗ[K] Dual K E :=
  ∑ i : Fin D, (B.compl₂ (LinearMap.proj i)).comp (LinearMap.proj i)

@[simp] theorem amplify_apply
    (B : Block K E d →ₗ[K] Block K E d →ₗ[K] Dual K E)
    (x y : Rows K E d D) : amplify B x y = sumPair B x y := by
  simp [amplify, sumPair]

variable {M : Type} [AddCommGroup M] [Module K M]

def scalarForm (C : M →ₗ[K] M →ₗ[K] Dual K E) (e : E) : M →ₗ[K] Dual K M :=
  C.compr₂ (Dual.eval K E e)

@[simp] theorem scalarForm_apply (C : M →ₗ[K] M →ₗ[K] Dual K E) (e : E) (x y : M) :
    scalarForm C e x y = C x y e := rfl

@[simp] theorem scalarForm_flip (C : M →ₗ[K] M →ₗ[K] Dual K E) (e : E) :
    scalarForm C.flip e = (scalarForm C e).flip := rfl

@[simp] theorem amplify_flip
    (B : Block K E d →ₗ[K] Block K E d →ₗ[K] Dual K E) :
    (amplify B : Rows K E d D →ₗ[K] Rows K E d D →ₗ[K] Dual K E).flip =
      amplify B.flip := by
  ext x y e
  simp [sumPair]

theorem amplify_vanish
    (B : Block K E d →ₗ[K] Block K E d →ₗ[K] Dual K E)
    (hB : ∀ U : Submodule K E, ∀ e ∈ U, ∀ x ∈ part d U, ∀ y,
      B x y e = 0 ∧ B y x e = 0)
    (U : Submodule K E) (e : E) (he : e ∈ U)
    (x : Rows K E d D) (hx : x ∈ fibre d D U) (y : Rows K E d D) :
    amplify B x y e = 0 ∧ amplify B y x e = 0 := by
  have hx' : ∀ i, x i ∈ part d U := fun i => (Submodule.mem_pi.mp hx) i (Set.mem_univ i)
  constructor
  · simp only [amplify_apply, sumPair, LinearMap.sum_apply]
    exact Finset.sum_eq_zero (fun i _ => (hB U e he (x i) (hx' i) (y i)).1)
  · simp only [amplify_apply, sumPair, LinearMap.sum_apply]
    exact Finset.sum_eq_zero (fun i _ => (hB U e he (x i) (hx' i) (y i)).2)

@[simp] theorem amplify_single_single
    (B : Block K E d →ₗ[K] Block K E d →ₗ[K] Dual K E)
    (i j : Fin D) (x y : Block K E d) :
    amplify B (Pi.single i x) (Pi.single j y) = if i = j then B x y else 0 := by
  simp only [amplify_apply, sumPair, Pi.single_apply]
  by_cases hij : i = j
  · subst j
    have ht (a : Fin D) : (B (if a = i then x else 0)) (if a = i then y else 0) =
        if a = i then B x y else 0 := by
      by_cases ha : a = i <;> simp [ha]
    simp_rw [ht]
    simp
  · rw [ite_eq_right hij]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hki : k = i
    · subst k
      simp [hij]
    · simp [hki]

private theorem rank_of_diagonal [FiniteDimensional K M] {n : ℕ}
    (C : M →ₗ[K] Dual K M) (x y : Fin n → M) (a : K) (ha : a ≠ 0)
    (hdiag : ∀ i j, C (x i) (y j) = if i = j then a else 0) :
    n ≤ finrank K (LinearMap.range C) := by
  let v : Fin n → LinearMap.range C := fun i => ⟨C (x i), ⟨x i, rfl⟩⟩
  have hli : LinearIndependent K v := by
    apply (Fintype.linearIndependent_iff (R := K) (v := v)).mpr
    intro c hc j
    let L : LinearMap.range C →ₗ[K] K :=
      (Dual.eval K M (y j)).comp (LinearMap.range C).subtype
    have h := congrArg (fun z => L z) hc
    simp only [map_sum, map_smul, map_zero] at h
    have hz : c j * a = 0 := by
      simpa [L, v, hdiag] using h
    exact (mul_eq_zero.mp hz).resolve_right ha
  simpa using hli.fintype_card_le_finrank

theorem amplify_rank_of_ne_zero [FiniteDimensional K E]
    (B : Block K E d →ₗ[K] Block K E d →ₗ[K] Dual K E)
    (e : E) (x y : Block K E d) (hxy : B x y e ≠ 0) :
    D ≤ finrank K (LinearMap.range (scalarForm (amplify B :
      Rows K E d D →ₗ[K] Rows K E d D →ₗ[K] Dual K E) e)) := by
  apply rank_of_diagonal _ (fun i : Fin D => Pi.single i x)
    (fun i => Pi.single i y) (B x y e) hxy
  intro i j
  rw [scalarForm_apply, amplify_single_single]
  split_ifs <;> rfl

theorem amplify_rank [FiniteDimensional K E]
    (B : Block K E d →ₗ[K] Block K E d →ₗ[K] Dual K E)
    (hB : ∀ e : E, e ≠ 0 → ∃ x y, B x y e ≠ 0)
    (e : E) (he : e ≠ 0) :
    D ≤ finrank K (LinearMap.range (scalarForm (amplify B :
      Rows K E d D →ₗ[K] Rows K E d D →ₗ[K] Dual K E) e)) := by
  obtain ⟨x, y, hxy⟩ := hB e he
  exact amplify_rank_of_ne_zero B e x y hxy

theorem amplify_flip_rank [FiniteDimensional K E]
    (B : Block K E d →ₗ[K] Block K E d →ₗ[K] Dual K E)
    (hB : ∀ e : E, e ≠ 0 → ∃ x y, B x y e ≠ 0)
    (e : E) (he : e ≠ 0) :
    D ≤ finrank K (LinearMap.range (scalarForm (amplify B :
      Rows K E d D →ₗ[K] Rows K E d D →ₗ[K] Dual K E).flip e)) := by
  rw [amplify_flip]
  obtain ⟨x, y, hxy⟩ := hB e he
  exact amplify_rank_of_ne_zero B.flip e y x hxy

theorem exteriors_amplify [FiniteDimensional K E]
    (B : Block K E d →ₗ[K] Block K E d →ₗ[K] Dual K E)
    (hkill : ∀ U : Submodule K E, ∀ e ∈ U, ∀ x ∈ part d U, ∀ y,
      B x y e = 0 ∧ B y x e = 0)
    (hB : ∀ e : E, e ≠ 0 → ∃ x y, B x y e ≠ 0) :
    ∃ C : Rows K E d D →ₗ[K] Rows K E d D →ₗ[K] Dual K E,
      (∀ x y, C x y = sumPair B x y) ∧
      (∀ U : Submodule K E, ∀ e ∈ U, ∀ x ∈ fibre d D U, ∀ y,
        C x y e = 0 ∧ C y x e = 0) ∧
      (∀ e : E, e ≠ 0 →
        D ≤ finrank K (LinearMap.range (scalarForm C e)) ∧
        D ≤ finrank K (LinearMap.range (scalarForm C.flip e))) := by
  refine ⟨amplify B, amplify_apply B, amplify_vanish B hkill, ?_⟩
  intro e he
  exact ⟨amplify_rank B hB e he, amplify_flip_rank B hB e he⟩

def coordinateTest (η : Dual K (Rows K E d D)) :
    AlternatingMap K (Dual K E) (Fin D → K) (Fin d) :=
  AlternatingMap.pi fun i =>
    (η.comp (LinearMap.single K (fun _ : Fin D => Block K E d) i)).compAlternatingMap
      (exteriorPower.ιMulti K d)

@[simp] theorem coordinateTest_apply (η : Dual K (Rows K E d D))
    (v : Fin d → Dual K E) (i : Fin D) :
    coordinateTest η v i = η (Pi.single i (exteriorPower.ιMulti K d v)) := rfl

theorem coordinateTest_kills_iff (η : Dual K (Rows K E d D)) (U : Submodule K E) :
    fibre d D U ≤ LinearMap.ker η ↔ Kills (coordinateTest η) U := by
  constructor
  · intro h v hv
    funext i
    apply h
    apply Submodule.mem_pi.mpr
    intro j _
    change (Pi.single i (exteriorPower.ιMulti K d v) : Rows K E d D) j ∈ part d U
    by_cases hji : j = i
    · subst j
      simp only [Pi.single_eq_same]
      exact Submodule.subset_span ⟨v, hv, rfl⟩
    · simp [hji]
  · intro h x hx
    change η x = 0
    have hcoord (i : Fin D) :
        part d U ≤ LinearMap.ker
          (η.comp (LinearMap.single K (fun _ : Fin D => Block K E d) i)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨v, hv, rfl⟩
      exact congrFun (h v hv) i
    rw [← Finset.univ_sum_single x, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    exact hcoord i ((Submodule.mem_pi.mp hx) i (Set.mem_univ i))

@[simp] theorem part_bot : part (K := K) (E := E) d ⊥ = ⊤ := by
  apply top_unique
  rw [← exteriorPower.ιMulti_span K d (Dual K E)]
  apply Submodule.span_mono
  rintro _ ⟨v, rfl⟩
  refine ⟨v, ?_, rfl⟩
  intro i y hy
  have : y = 0 := by simpa using hy
  simp [this]

@[simp] theorem fibre_bot : fibre (K := K) (E := E) d D ⊥ = ⊤ := by
  simp [fibre]

theorem coordinateTest_nonzero (η : Dual K (Rows K E d D)) (hη : η ≠ 0) :
    ¬ Kills (coordinateTest η) ⊥ := by
  intro h
  apply hη
  apply LinearMap.ker_eq_top.mp
  apply top_unique
  simpa using (coordinateTest_kills_iff η ⊥).mpr h

theorem coordinate_test_of_ne_zero (η : Dual K (Rows K E d D)) (hη : η ≠ 0) :
    ∃ ξ : AlternatingMap K (Dual K E) (Fin D → K) (Fin d),
      ¬ Kills ξ ⊥ ∧ ∀ U : Submodule K E,
        fibre d D U ≤ LinearMap.ker η ↔ Kills ξ U :=
  ⟨coordinateTest η, coordinateTest_nonzero η hη, coordinateTest_kills_iff η⟩

end Exteriors
