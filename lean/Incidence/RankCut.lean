import Incidence.RankLists

noncomputable section
namespace Incidence
open Module
open scoped Classical

variable {α β : Type} [Fintype α] [Fintype β]

theorem average_mul_average (f : α → ℝ) (g : β → ℝ) :
    average f * average g = average (fun x => average (fun y => f x * g y)) := by
  simp only [average_const_mul, average_mul_const]

theorem average_square_expand (f : α → β → ℝ) :
    average (fun y => (average (fun x => f x y))^2) =
      average (fun x => average (fun z => average (fun y => f x y * f z y))) := by
  simp_rw [pow_two, average_mul_average]
  rw [average_comm]
  congr 1
  funext x
  rw [average_comm]

private def edgeFlag (R : α → β → Prop) (x : α) (y : β) : ℝ := if R x y then 1 else 0

def pairDensity (R : α → β → Prop) (x z : α) : ℝ :=
  uniformProb (fun y => R x y ∧ R z y)

omit [Fintype α] in
private lemma pairDensity_average (R : α → β → Prop) (x z : α) :
    pairDensity R x z = average (fun y => edgeFlag R x y * edgeFlag R z y) := by
  rw [pairDensity, uniformProb_eq_average]
  congr 1
  funext y
  by_cases hx : R x y <;> by_cases hz : R z y <;> simp [edgeFlag, hx, hz]

omit [Fintype α] in
private lemma centered_pair (R : α → β → Prop) (p : ℝ)
    (hrow : ∀ x, average (edgeFlag R x) = p) (x z : α) :
    average (fun y => (edgeFlag R x y - p) * (edgeFlag R z y - p)) =
      pairDensity R x z - p^2 := by
  have hf (y : β) : (edgeFlag R x y - p) * (edgeFlag R z y - p) =
      edgeFlag R x y * edgeFlag R z y - edgeFlag R x y * p - edgeFlag R z y * p + p^2 := by ring
  simp_rw [hf]
  rw [average_add, average_sub, average_sub, average_mul_const, average_mul_const,
    hrow x, hrow z, ← pairDensity_average]
  by_cases hb : IsEmpty β
  · let _ := hb
    have hp : p = 0 := by simpa [average] using (hrow x).symm
    simp [hp, average]
  · let _ : Nonempty β := not_isEmpty_iff.mp hb
    rw [average_const]
    ring

private lemma cut_centered (R : α → β → Prop) (p : ℝ) (A : Finset α) (B : Finset β) :
    uniformProb (fun z : α × β => z.1 ∈ A ∧ z.2 ∈ B ∧ R z.1 z.2) -
        p * uniformProb (fun x => x ∈ A) * uniformProb (fun y => y ∈ B) =
      average (fun y => (if y ∈ B then 1 else 0) *
        average (fun x => (if x ∈ A then 1 else 0) * (edgeFlag R x y - p))) := by
  have hcut : uniformProb (fun z : α × β => z.1 ∈ A ∧ z.2 ∈ B ∧ R z.1 z.2) =
      average (fun y => (if y ∈ B then 1 else 0) *
        average (fun x => (if x ∈ A then 1 else 0) * edgeFlag R x y)) := by
    rw [uniformProb_eq_average, average_prod, average_comm]
    simp_rw [← average_const_mul]
    congr 1
    funext y
    congr 1
    funext x
    by_cases ha : x ∈ A <;> by_cases hb : y ∈ B <;> by_cases hr : R x y <;>
      simp [edgeFlag, ha, hb, hr]
  rw [hcut]
  have hinner (y : β) :
      average (fun x => (if x ∈ A then 1 else 0) * (edgeFlag R x y - p)) =
      average (fun x => (if x ∈ A then 1 else 0) * edgeFlag R x y) -
        uniformProb (fun x => x ∈ A) * p := by
    simp_rw [mul_sub]
    rw [average_sub, average_mul_const, average_flag]
  simp_rw [hinner, mul_sub]
  rw [average_sub, average_mul_const, average_flag]
  ring

theorem relation_cut_bound [Nonempty β]
    (R : α → β → Prop) (p : ℝ)
    (hrow : ∀ x, uniformProb (R x) = p) (A : Finset α) (B : Finset β) :
    |uniformProb (fun z : α × β => z.1 ∈ A ∧ z.2 ∈ B ∧ R z.1 z.2) -
        p * uniformProb (fun x => x ∈ A) * uniformProb (fun y => y ∈ B)|^2 ≤
      uniformProb (fun z : α × α => pairDensity R z.1 z.2 ≠ p^2) := by
  have hrow' : ∀ x, average (edgeFlag R x) = p := by
    intro x
    exact (uniformProb_eq_average (R x)).symm.trans (hrow x)
  let a : α → ℝ := fun x => if x ∈ A then 1 else 0
  let b : β → ℝ := fun y => if y ∈ B then 1 else 0
  let g : β → ℝ := fun y => average (fun x => a x * (edgeFlag R x y - p))
  have hv : average (fun y => (g y)^2) ≤
      uniformProb (fun z : α × α => pairDensity R z.1 z.2 ≠ p^2) := by
    rw [show (fun y => (g y)^2) =
      (fun y => (average (fun x => a x * (edgeFlag R x y - p)))^2) from rfl,
      average_square_expand]
    have hterm (x z : α) :
        average (fun y => a x * (edgeFlag R x y - p) * (a z * (edgeFlag R z y - p))) =
          a x * a z * (pairDensity R x z - p^2) := by
      have heq (y : β) : a x * (edgeFlag R x y - p) * (a z * (edgeFlag R z y - p)) =
          (a x * a z) * ((edgeFlag R x y - p) * (edgeFlag R z y - p)) := by ring
      simp_rw [heq]
      rw [average_const_mul, centered_pair R p hrow']
    simp_rw [hterm]
    rw [uniformProb_eq_average, average_prod]
    apply average_mono
    intro x
    apply average_mono
    intro z
    have hp : pairDensity R x z ≤ 1 := uniformProb_le_one _
    by_cases hx : x ∈ A <;> by_cases hz : z ∈ A <;>
      by_cases hbad : pairDensity R x z = p^2 <;>
      simp [a, hx, hz, hbad]; nlinarith [sq_nonneg p]
  have hb : average (fun y => (b y)^2) ≤ 1 := by
    calc _ ≤ average (fun _ : β => 1) := average_mono (fun y => by simp [b]; split_ifs <;> norm_num)
      _ = 1 := average_const 1
  have hg : 0 ≤ average (fun y => (g y)^2) := average_nonneg (fun y => sq_nonneg _)
  rw [cut_centered, sq_abs]
  exact (average_cauchy b g).trans ((mul_le_mul_of_nonneg_right hb hg).trans (by simpa using hv))

variable {K E X : Type} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup X] [Module K X] [Fintype K] [Fintype E] [Fintype X]
    [Fintype (Dual K E)]

omit [Fintype K] [Fintype E] in
private theorem pairDensity_eq_commonDensity
    (C : X →ₗ[K] X →ₗ[K] Dual K E) (x z : Alphabet K E X) :
    commonDensity K E X C ![x, z] = pairDensity (Rel K E X C) x z := by
  unfold commonDensity pairDensity
  congr 1
  funext y
  apply propext
  simp [Fin.forall_fin_two]

theorem cut_mixing [FiniteDimensional K E] [FiniteDimensional K X]
    (C : X →ₗ[K] X →ₗ[K] Dual K E) {D : ℕ}
    (hD : ∀ e : E, e ≠ 0 → D ≤ finrank K (LinearMap.range (Exteriors.scalarForm C e)))
    (A B : Finset (Alphabet K E X)) :
    |uniformProb (fun z : Alphabet K E X × Alphabet K E X =>
          z.1 ∈ A ∧ z.2 ∈ B ∧ Rel K E X C z.1 z.2) -
        density E * uniformProb (fun x => x ∈ A) * uniformProb (fun y => y ∈ B)|^2 ≤
      (Fintype.card K : ℝ)^(2 * finrank K E) / (Fintype.card K : ℝ)^D := by
  have hrow (x : Alphabet K E X) : uniformProb (Rel K E X C x) = density E := by
    simpa [commonDensity, Fin.forall_fin_one] using commonDensity_one C (fun _ => x)
  have heq :
      uniformProb (fun z : Alphabet K E X × Alphabet K E X =>
        pairDensity (Rel K E X C) z.1 z.2 ≠ (density E)^2) =
      uniformProb (fun w : Fin 2 → Alphabet K E X =>
        commonDensity K E X C w ≠ (density E)^2) := by
    calc _ = uniformProb (fun z : Alphabet K E X × Alphabet K E X =>
        commonDensity K E X C ((finTwoArrowEquiv (Alphabet K E X)).symm z) ≠ (density E)^2) := by
          congr 1
          funext z
          rw [finTwoArrowEquiv_symm_apply, pairDensity_eq_commonDensity]
      _ = _ := uniformProb_equiv (finTwoArrowEquiv (Alphabet K E X)).symm
        (fun w : Fin 2 → Alphabet K E X => commonDensity K E X C w ≠ (density E)^2)
  have hcut := relation_cut_bound (Rel K E X C) (density E) hrow A B
  rw [heq] at hcut
  have hbad := marked_list_regularity (h := 2) C hD
  rw [Nat.mul_comm (finrank K E) 2] at hbad
  exact hcut.trans hbad

end Incidence
