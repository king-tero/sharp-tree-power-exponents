import Filters.Events

noncomputable section
namespace Filters
open Finset BC Incidence BalancedTreePowers
open scoped Classical

variable {Ω : Type} [Fintype Ω] {b v κ r J c k L N : ℕ}

omit [Fintype Ω] in
lemma links_of_host_adj (R : Ω → Ω → Prop) (hsym : ∀ a b,R a b ↔ R b a)
    (x : Trial Ω L N) {a d : Ind N} (h : (BC.host (edge R x)).Adj a d) :
    links R (x a) (x d) := by
  cases a with
  | inl i =>
    cases d with
    | inl j => exact False.elim h
    | inr j => exact h
  | inr i =>
    cases d with
    | inl j =>
      intro l
      exact (hsym _ _).mp (h l)
    | inr j => exact False.elim h

namespace Pattern.Fragment
variable {P : Pattern} {V : Type} [Fintype V] [DecidableEq V] {T : RootedTree V}
    (F : P.Fragment T c)

def recordVertex : P.Part c k → T.TreePowerVertex k
  | .inl a => .inl ⟨F.root a,F.rooted a⟩
  | .inr (i,a) => .inr (i,⟨F.base a,F.interior a⟩)

lemma recordVertex_injective : Function.Injective (F.recordVertex (k := k)) := by
  rintro (a|⟨i,a⟩) (d|⟨j,d⟩) he
  · exact congrArg Sum.inl (F.root_inj (congrArg Subtype.val (Sum.inl.inj he)))
  · cases he
  · cases he
  · have hh := Sum.inr.inj he
    have hab : a=d := F.base_inj (congrArg (fun z => z.2.val) hh)
    have hij : i=j := congrArg (fun z => z.1) hh
    exact congrArg Sum.inr (Prod.ext hij hab)

end Pattern.Fragment

lemma appears_of_copy {P : Pattern} {V : Type} [Fintype V] [DecidableEq V]
    {T : RootedTree V} (F : P.Fragment T c) (A : Law Ω b v κ r J)
    (x : Trial Ω L N) (h : HasCopy (BC.host (edge A.R x)) (T.treePowerGraph k)) :
    P.Appears A.R c k x := by
  obtain ⟨f,hf⟩ := h
  refine ⟨f ∘ F.recordVertex,hf.comp F.recordVertex_injective,?_⟩
  intro i l
  constructor
  · intro a
    change x (f (F.recordVertex (.inr (i,a)))) l ∈
      allowed A.R (P.roots a) (fun j => x (f (F.recordVertex (.inl ⟨a,j⟩))) l)
    by_cases ha : P.roots a=0
    · rw [allowed,ite_eq_left ha]
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro z hz
      obtain ⟨j,_,rfl⟩ := mem_image.mp hz
      obtain ⟨w,hw,hr,hb⟩ := F.far a j ha
      let u : T.TreePowerVertex k := .inr (i,⟨w,hw⟩)
      have hroot : (T.treePowerGraph k).Adj (F.recordVertex (.inl ⟨a,j⟩)) u := hr
      have hbase : (T.treePowerGraph k).Adj (F.recordVertex (.inr (i,a))) u := ⟨rfl,hb⟩
      exact ⟨x (f u) l,links_of_host_adj A.R A.sym x (f.map_rel' hroot) l,
        links_of_host_adj A.R A.sym x (f.map_rel' hbase) l⟩
    · rw [allowed,ite_eq_right ha]
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro j
      have he : (T.treePowerGraph k).Adj (F.recordVertex (.inl ⟨a,j⟩))
          (F.recordVertex (.inr (i,a))) := F.near a j ha
      exact links_of_host_adj A.R A.sym x (f.map_rel' he) l
  · intro ab hab
    have he : (T.treePowerGraph k).Adj (F.recordVertex (.inr (i,ab.1)))
        (F.recordVertex (.inr (i,ab.2))) := ⟨rfl,F.edge ab hab⟩
    exact links_of_host_adj A.R A.sym x (f.map_rel' he) l

end Filters
