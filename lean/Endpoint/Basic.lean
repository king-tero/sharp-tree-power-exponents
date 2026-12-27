import Bands.Basic
import StrictDensity.Grid

/-! A family of finite cores with one fewer root at the central hub. -/
noncomputable section
namespace Endpoint
open Bands Density
open scoped Classical
variable {u r : ℕ}

abbrev Site (u r : ℕ) := Density.Core u (r-1)
abbrev mid : Site u r := .inr Density.mainHub
abbrev stem (i : Fin u) : Site u r := .inl i
abbrev outer (i : Fin u) (j : Fin (r-1)) : Site u r := .inr (Density.privateHub i j)

def up : Site u r → Site u r
  | .inl _ => mid
  | .inr (.inl _) => mid
  | .inr (.inr (i,_)) => stem i

def level : Site u r → ℕ
  | .inl _ => 1
  | .inr (.inl _) => 0
  | .inr (.inr _) => 2

def kind : Site u r → Bool
  | .inl _ => false
  | .inr _ => true

def leaves : Site u r → ℕ
  | .inl _ => 0
  | .inr (.inl _) => r-1
  | .inr (.inr _) => r

def core (u r : ℕ) : Pattern where
  V := Site u r
  top := mid
  parent := up
  height := level
  top_height := rfl
  step := by rintro (i|(_|⟨i,j⟩)) h <;> first | rfl | exact (h rfl).elim
  kind := kind
  kind_top := rfl
  alternate := by
    rintro (i|(_|⟨i,j⟩)) h
    · change true ≠ false; decide
    · exact (h rfl).elim
    · change false ≠ true; decide
  rootCount := leaves

end Endpoint
