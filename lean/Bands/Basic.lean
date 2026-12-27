import Density.Scope
import Density.Growth
import Density.RealizeGraft

/-! Alternating branches. False denotes a vertex without root neighbours.
The top keeps the edge to its future parent in its mass equation. -/
noncomputable section
namespace Bands
open Finset BalancedTreePowers
open scoped Classical

structure Branch (ρ : ℝ) (r : ℕ) (colour : Bool) (val : ℝ) where
  V : Type
  [finite : Fintype V]
  [eqd : DecidableEq V]
  top : V
  parent : V → V
  height : V → ℕ
  top_height : height top = 0
  step : ∀ i, i ≠ top → height (parent i)+1 = height i
  kind : V → Bool
  kind_top : kind top = colour
  alternate : ∀ i, i ≠ top → kind (parent i) ≠ kind i
  load : V → ℝ
  range : ∀ i, 0 ≤ load i ∧ load i ≤ 1
  terminal : load top = val
  mass : ∀ i, (if kind i then (r:ℝ) else 0) + (1-load i) +
    (∑ j, if j≠top ∧ parent j=i then load j else 0) = ρ

attribute [instance] Branch.finite Branch.eqd
namespace Branch
variable {ρ val : ℝ} {r : ℕ} {col : Bool} (B : Branch ρ r col val)
abbrev X := {i : B.V // B.kind i = false}
abbrev Y := {i : B.V // B.kind i = true}
def link (x : B.X) (y : B.Y) : Prop :=
  (x.val ≠ B.top ∧ B.parent x.val = y.val) ∨
  (y.val ≠ B.top ∧ B.parent y.val = x.val)

def nbr (y : B.Y) : Finset B.X := univ.filter (fun x => B.link x y)

abbrev nx := Fintype.card B.X
abbrev ny := Fintype.card B.Y
def size := B.nx + B.ny
def demand := ∑ y : B.Y, (r + (B.nbr y).card)
def price := B.demand + B.nx

end Branch

structure Pattern where
  V : Type
  [finite : Fintype V]
  [eqd : DecidableEq V]
  top : V
  parent : V → V
  height : V → ℕ
  top_height : height top = 0
  step : ∀ i, i ≠ top → height (parent i)+1 = height i
  kind : V → Bool
  kind_top : kind top = true
  alternate : ∀ i, i ≠ top → kind (parent i) ≠ kind i
  rootCount : V → ℕ

attribute [instance] Pattern.finite Pattern.eqd

namespace Pattern
variable (B : Pattern)
abbrev X := {i : B.V // B.kind i = false}
abbrev Y := {i : B.V // B.kind i = true}
def link (x : B.X) (y : B.Y) : Prop :=
  (x.val ≠ B.top ∧ B.parent x.val = y.val) ∨
  (y.val ≠ B.top ∧ B.parent y.val = x.val)

def nbr (y : B.Y) : Finset B.X := univ.filter (fun x => B.link x y)

abbrev nx := Fintype.card B.X
abbrev ny := Fintype.card B.Y
def size := B.nx + B.ny
def arity (y : B.Y) := B.rootCount y.val
def demand := ∑ y : B.Y, (B.arity y + (B.nbr y).card)
def price := B.demand + B.nx

abbrev Roots (c : ℕ) := (B.X × Fin c) ⊕ ((y : B.Y) × Fin (B.arity y))
abbrev Near (c k : ℕ) := B.Roots c ⊕ B.X × Fin k
abbrev Far (k : ℕ) := B.Y × Fin k

abbrev y₀ : B.Y := ⟨B.top,B.kind_top⟩
def leafCount := Fintype.card ((y : B.Y) × Fin (B.arity y))
end Pattern

structure Fragment {W : Type} [Fintype W] [DecidableEq W]
    (T : RootedTree W) (B : Pattern) (c : ℕ) where
  base : Bool → B.V → W
  root : Bool → B.Roots c → W
  base_inj : ∀ b, Function.Injective (base b)
  root_inj : ∀ b, Function.Injective (root b)
  interior : ∀ b a, base b a ∈ T.interior
  rooted : ∀ b a, root b a ∈ T.roots
  edge : ∀ b i, i ≠ B.top → T.tree.Adj (base b i) (base b (B.parent i))
  leaf : ∀ b y l, T.tree.Adj (root b (.inr ⟨y,l⟩)) (base b y.val)
  arm : ∀ b x j, ∃ w ∈ T.interior,
    T.tree.Adj (root b (.inl (x,j))) w ∧ T.tree.Adj (base b x.val) w
  opposite : ∀ side : W → Bool, (∀ a z, T.tree.Adj a z → side a ≠ side z) →
    side (base false B.top) ≠ side (base true B.top)


def Branch.pattern {ρ val : ℝ} {r : ℕ} (B : Branch ρ r true val) : Pattern where
  V := B.V
  top := B.top
  parent := B.parent
  height := B.height
  top_height := B.top_height
  step := B.step
  kind := B.kind
  kind_top := B.kind_top
  alternate := B.alternate
  rootCount := fun _ => r

def Viable (ρ : ℝ) (r : ℕ) (s : ℝ) : Prop :=
  ∃ B : Branch ρ r true (Density.hubMass ρ r),
    s * (B.size:ℝ) < (B.price:ℝ)

def Seed (ρ : ℝ) (r : ℕ) : Prop := Nonempty (Branch ρ r false 0)
end Bands

