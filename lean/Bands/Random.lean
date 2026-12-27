import Bands.Constraints
import Density.Exposure

/-! Necessary constraints using the asymmetric incidence graph. -/
noncomputable section
namespace Bands
open Density (Safe Rows Queries Query Trial test)
open BC (Word)
open scoped Classical
variable {c k q D N L : ℕ} (B : Pattern)

def regular (x : Rows q D L N) : Prop := ∀ y : B.Y, Safe (B.Input y) x

def bundles (f : B.Near c k → Fin N) (x : Rows q D L N) : Prop :=
  ∀ (i : B.X) (j : Fin c) (l : Fin k) (h : Fin L),
    Density.agrees (x (f (.inl (.inl (i,j)))) h) (x (f (.inr (i,l))) h)

def demand (f : B.Near c k → Fin N) (x : Rows q D L N)
    (p : B.Far k) (z : Word (Query q D) L) : Prop :=
  requireHub B (fun i v => test (x i) v) f p z

def hit (m : Placement B c k N) (v : Trial q D L N) : Prop :=
  (Function.Injective m.1 ∧ Function.Injective m.2 ∧ regular B v.1 ∧ bundles B m.1 v.1) ∧
    ∀ p, demand B m.1 v.1 p (v.2 (m.2 p))

lemma hit_of_appears (v : Trial q D L N) (h : appears B c k (Density.edge v))
    (hx : regular B v.1) : ∃ m : Placement B c k N, hit B m v := by
  obtain ⟨m,hf,hy,he,ht⟩ := h
  refine ⟨m,⟨hf,hy,hx,?_⟩,ht⟩
  intro i j l s
  obtain ⟨z,h₁,h₂⟩ := he i j l
  exact ⟨(v.2 z s).1, (h₁ s).trans (h₂ s).symm⟩

end Bands

