import Mathlib

/-! A test on d-forms in the dual of the direction space. -/
noncomputable section
namespace Exteriors
open Module
open scoped Classical

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
abbrev Block (K E : Type) [Field K] [AddCommGroup E] [Module K E] (d : ℕ) :=
  ⋀[K]^d (Dual K E)

abbrev Rows (K E : Type) [Field K] [AddCommGroup E] [Module K E] (d D : ℕ) :=
  Fin D → Block K E d

variable {d D : ℕ} {A : Type} [AddCommGroup A] [Module K A]

def Kills (ξ : AlternatingMap K (Dual K E) A (Fin d)) (U : Submodule K E) : Prop :=
  ∀ v : Fin d → Dual K E, (∀ i, ∀ x ∈ U, v i x = 0) → ξ v = 0

def FirstKill (ξ : AlternatingMap K (Dual K E) A (Fin d)) (H U : Submodule K E) : Prop :=
  H ≤ U ∧ Kills ξ U ∧ ∀ S : Submodule K E, H ≤ S → S < U → ¬ Kills ξ S

def part (d : ℕ) (U : Submodule K E) : Submodule K (Block K E d) :=
  Submodule.span K {x | ∃ v : Fin d → Dual K E,
    (∀ i, ∀ y ∈ U, v i y = 0) ∧ x = exteriorPower.ιMulti K d v}

def fibre (d D : ℕ) (U : Submodule K E) : Submodule K (Rows K E d D) :=
  Submodule.pi Set.univ (fun _ => part d U)

def sumPair (B : Block K E d →ₗ[K] Block K E d →ₗ[K] Dual K E)
    (x y : Rows K E d D) : Dual K E :=
  ∑ i, B (x i) (y i)

end Exteriors

