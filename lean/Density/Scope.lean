import Density.Fragment

namespace Density
noncomputable section

def RationalDensity (ρ : ℝ) : Prop := ∃ p d : ℕ, 0 < d ∧ ρ = (p:ℝ) / d

def hubs (u g : ℕ) := 1 + u*g
def size (u g : ℕ) := u + hubs u g
def price (u g r : ℕ) := (u+g*u) + r * hubs u g + u

def Admits (ρ s : ℝ) : Prop :=
  ∃ u g r : ℕ, Nonempty (Recipe ρ u g r) ∧ s * (size u g:ℝ) < (price u g r:ℝ)

def ceiling (ρ : ℝ) (r : ℕ) : ℝ := ρ + hubMass ρ r / r

end
end Density
