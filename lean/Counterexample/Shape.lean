import BalancedTreePowers.Defs
import Mathlib.Tactic.DeriveFintype

namespace BC

inductive Vertex (c : ℕ) where
  | centre : Vertex c
  | hub : Fin 2 → Vertex c
  | feeder : Fin c → Vertex c
  | hubRoot : Fin 2 → Fin 2 → Vertex c
  | feederRoot : Fin c → Vertex c
  deriving DecidableEq, Fintype

open Vertex

def IsRoot {c : ℕ} : Vertex c → Prop
  | hubRoot _ _ => True
  | feederRoot _ => True
  | _ => False

instance {c : ℕ} : DecidablePred (@IsRoot c) := fun v => by cases v <;> simp [IsRoot] <;> infer_instance

def Parent {c : ℕ} : Vertex c → Vertex c → Prop
  | hub _, centre => True
  | feeder _, centre => True
  | hubRoot i _, hub j => i = j
  | feederRoot i, feeder j => i = j
  | _, _ => False

instance {c : ℕ} : DecidableRel (@Parent c) := fun u v => by
  cases u <;> cases v <;> simp [Parent] <;> infer_instance

def graph (c : ℕ) : SimpleGraph (Vertex c) where
  Adj u v := Parent u v ∨ Parent v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by intro v; cases v <;> simp [Parent]⟩

instance (c : ℕ) : DecidableRel (graph c).Adj := fun u v => inferInstanceAs (Decidable (Parent u v ∨ Parent v u))

@[simp] theorem graph_adj {c : ℕ} (u v : Vertex c) :
    (graph c).Adj u v ↔ Parent u v ∨ Parent v u := Iff.rfl

end BC
