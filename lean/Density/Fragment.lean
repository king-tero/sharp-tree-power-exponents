import Density.Basic

noncomputable section
namespace Density
open BalancedTreePowers
open scoped Classical

abbrev mainHub {u g : ℕ} : Hub u g := .inl ()
abbrev privateHub {u g : ℕ} (i : Fin u) (j : Fin g) : Hub u g := .inr (i,j)

structure Fragment {V : Type} [Fintype V] [DecidableEq V]
    (T : RootedTree V) (u g r c : ℕ) where
  base : Bool → Core u g → V
  root : Bool → Roots u g r c → V
  base_inj : ∀ b, Function.Injective (base b)
  root_inj : ∀ b, Function.Injective (root b)
  interior : ∀ b a, base b a ∈ T.interior
  rooted : ∀ b a, root b a ∈ T.roots
  central : ∀ b i, T.tree.Adj (base b (.inl i)) (base b (.inr mainHub))
  outer : ∀ b i j, T.tree.Adj (base b (.inl i)) (base b (.inr (privateHub i j)))
  leaf : ∀ b y l, T.tree.Adj (root b (.inr (y,l))) (base b (.inr y))
  arm : ∀ b i j, ∃ w ∈ T.interior,
    T.tree.Adj (root b (.inl (i,j))) w ∧ T.tree.Adj (base b (.inl i)) w
  opposite : ∀ side : V → Bool, (∀ a z, T.tree.Adj a z → side a ≠ side z) →
    side (base false (.inr mainHub)) ≠ side (base true (.inr mainHub))

def LeafRooted {V : Type} [Fintype V] [DecidableEq V] (T : RootedTree V) : Prop :=
  ∀ v, v ∈ T.roots ↔ T.tree.degree v = 1

/-- A chain counted from the tip towards its point of attachment. -/
structure Chain (ρ s t : ℝ) where
  len : ℕ
  pos : 0 < len
  roots : Fin len → ℕ
  load : ℕ → ℝ
  start : load 0 = s
  finish : load len = t
  range : ∀ j ≤ len, 0 ≤ load j ∧ load j ≤ 1
  step : ∀ j : Fin len, load (j.val + 1) = load j.val + (1 + (roots j : ℝ) - ρ)

def Chain.marked {ρ s t : ℝ} (P : Chain ρ s t) : Prop :=
  ∀ i, 0 < P.roots i

def hubMass (ρ : ℝ) (r : ℕ) := 1 + (r:ℝ) - ρ
def stemMass (ρ x : ℝ) (g r : ℕ) := 1 - ρ + (g:ℝ) * hubMass ρ r + x

structure Recipe (ρ : ℝ) (u g r : ℕ) where
  u_pos : 0 < u
  g_pos : 0 < g
  r_ge : 2 ≤ r
  z : Chain ρ 0 0
  z_mark : z.marked
  addX : ℝ
  x : Chain ρ 0 addX
  x_mark : x.marked
  addB : ℝ
  b : Chain ρ 0 addB
  b_mark : b.marked
  connector : Chain ρ 1 0
  even : Even connector.len
  hub : 0 ≤ hubMass ρ r ∧ hubMass ρ r ≤ 1
  stem : 0 ≤ stemMass ρ addX g r ∧ stemMass ρ addX g r ≤ 1
  total : hubMass ρ r + (u:ℝ) * stemMass ρ addX g r + addB = 1

def Realized (ρ : ℝ) (u g r c : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (T : RootedTree V),
    T.IsBalanced ∧ T.density = ρ ∧ LeafRooted T ∧ Nonempty (Fragment T u g r c)

end Density
