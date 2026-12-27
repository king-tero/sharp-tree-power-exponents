import Exteriors.Amplify

noncomputable section
namespace Exteriors
open Module
open scoped Classical

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E] {d D : ℕ}

private def leftRows : Rows K E d (D + D) →ₗ[K] Rows K E d D :=
  LinearMap.pi fun i => LinearMap.proj (Fin.castAdd D i)

private def rightRows : Rows K E d (D + D) →ₗ[K] Rows K E d D :=
  LinearMap.pi fun i => LinearMap.proj (Fin.natAdd D i)

private def putLeft : Rows K E d D →ₗ[K] Rows K E d (D + D) :=
  LinearMap.pi fun i => Fin.addCases (fun j => LinearMap.proj j) (fun _ => 0) i

private def putRight : Rows K E d D →ₗ[K] Rows K E d (D + D) :=
  LinearMap.pi fun i => Fin.addCases (fun _ => 0) (fun j => LinearMap.proj j) i

@[simp] private theorem left_putLeft (x : Rows K E d D) : leftRows (putLeft x) = x := by
  ext i
  simp only [leftRows, putLeft, LinearMap.pi_apply, LinearMap.proj_apply, Fin.addCases_left]

@[simp] private theorem right_putRight (x : Rows K E d D) : rightRows (putRight x) = x := by
  ext i
  simp only [rightRows, putRight, LinearMap.pi_apply, LinearMap.proj_apply, Fin.addCases_right]

@[simp] private theorem left_putRight (x : Rows K E d D) : leftRows (putRight x) = 0 := by
  ext i
  simp only [leftRows, putRight, LinearMap.pi_apply, LinearMap.proj_apply, Fin.addCases_left, LinearMap.zero_apply, Pi.zero_apply]

@[simp] private theorem right_putLeft (x : Rows K E d D) : rightRows (putLeft x) = 0 := by
  ext i
  simp only [rightRows, putLeft, LinearMap.pi_apply, LinearMap.proj_apply, Fin.addCases_right, LinearMap.zero_apply, Pi.zero_apply]

def symmetrize (C : Rows K E d D →ₗ[K] Rows K E d D →ₗ[K] Dual K E) :
    Rows K E d (D + D) →ₗ[K] Rows K E d (D + D) →ₗ[K] Dual K E :=
  let A := (C.compl₂ rightRows).comp leftRows
  A + A.flip

@[simp] theorem symmetrize_apply
    (C : Rows K E d D →ₗ[K] Rows K E d D →ₗ[K] Dual K E)
    (x y : Rows K E d (D + D)) :
    symmetrize C x y = C (leftRows x) (rightRows y) + C (leftRows y) (rightRows x) := rfl

theorem symmetrize_symmetric
    (C : Rows K E d D →ₗ[K] Rows K E d D →ₗ[K] Dual K E)
    (x y : Rows K E d (D + D)) : symmetrize C x y = symmetrize C y x := by
  rw [symmetrize_apply, symmetrize_apply]
  exact add_comm _ _

private theorem leftRows_mem_fibre (U : Submodule K E) (x : Rows K E d (D + D))
    (hx : x ∈ fibre d (D + D) U) : leftRows x ∈ fibre d D U := by
  apply Submodule.mem_pi.mpr
  intro i _
  exact (Submodule.mem_pi.mp hx) (Fin.castAdd D i) (Set.mem_univ _)

private theorem rightRows_mem_fibre (U : Submodule K E) (x : Rows K E d (D + D))
    (hx : x ∈ fibre d (D + D) U) : rightRows x ∈ fibre d D U := by
  apply Submodule.mem_pi.mpr
  intro i _
  exact (Submodule.mem_pi.mp hx) (Fin.natAdd D i) (Set.mem_univ _)

theorem symmetrize_vanish
    (C : Rows K E d D →ₗ[K] Rows K E d D →ₗ[K] Dual K E)
    (hC : ∀ U : Submodule K E, ∀ e ∈ U, ∀ x ∈ fibre d D U, ∀ y,
      C x y e = 0 ∧ C y x e = 0)
    (U : Submodule K E) (e : E) (he : e ∈ U)
    (x : Rows K E d (D + D)) (hx : x ∈ fibre d (D + D) U)
    (y : Rows K E d (D + D)) : symmetrize C x y e = 0 := by
  rw [symmetrize_apply, LinearMap.add_apply]
  rw [(hC U e he (leftRows x) (leftRows_mem_fibre U x hx) (rightRows y)).1,
    (hC U e he (rightRows x) (rightRows_mem_fibre U x hx) (leftRows y)).2]
  exact add_zero 0

private theorem symmetrize_restrict
    (C : Rows K E d D →ₗ[K] Rows K E d D →ₗ[K] Dual K E)
    (x y : Rows K E d D) : symmetrize C (putLeft x) (putRight y) = C x y := by
  simp

theorem symmetrize_rank [FiniteDimensional K E]
    (C : Rows K E d D →ₗ[K] Rows K E d D →ₗ[K] Dual K E) (e : E) :
    finrank K (LinearMap.range (scalarForm C e)) ≤
      finrank K (LinearMap.range (scalarForm (symmetrize C) e)) := by
  let S := scalarForm (symmetrize C) e
  let F : LinearMap.range S →ₗ[K] Dual K (Rows K E d D) :=
    putRight.dualMap.comp (LinearMap.range S).subtype
  have hr : LinearMap.range (scalarForm C e) ≤ LinearMap.range F := by
    rintro _ ⟨x, rfl⟩
    refine ⟨⟨S (putLeft x), ⟨putLeft x, rfl⟩⟩, ?_⟩
    apply LinearMap.ext
    intro y
    change symmetrize C (putLeft x) (putRight y) e = C x y e
    rw [symmetrize_restrict]
  exact (Submodule.finrank_mono hr).trans F.finrank_range_le

theorem exteriors_symmetric [FiniteDimensional K E]
    (B : Block K E d →ₗ[K] Block K E d →ₗ[K] Dual K E)
    (hkill : ∀ U : Submodule K E, ∀ e ∈ U, ∀ x ∈ part d U, ∀ y,
      B x y e = 0 ∧ B y x e = 0)
    (hB : ∀ e : E, e ≠ 0 → ∃ x y, B x y e ≠ 0) (D : ℕ) :
    ∃ D' : ℕ, ∃ C : Rows K E d D' →ₗ[K] Rows K E d D' →ₗ[K] Dual K E,
      (∀ x y, C x y = C y x) ∧
      (∀ U : Submodule K E, ∀ e ∈ U, ∀ x ∈ fibre d D' U, ∀ y, C x y e = 0) ∧
      (∀ e : E, e ≠ 0 → D ≤ finrank K (LinearMap.range (scalarForm C e))) := by
  refine ⟨D + D, symmetrize (amplify B), symmetrize_symmetric _, ?_, ?_⟩
  · exact symmetrize_vanish _ (amplify_vanish B hkill)
  · intro e he
    exact (amplify_rank B hB e he).trans (symmetrize_rank _ e)

end Exteriors
