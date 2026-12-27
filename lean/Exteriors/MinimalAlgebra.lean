import Exteriors.Basic

noncomputable section
open Module
open scoped Classical
namespace Exteriors
namespace Minimal

variable {K V A : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup A] [Module K A]

def Vanishes {d : ℕ} (ξ : AlternatingMap K V A (Fin d)) (U : Submodule K V) : Prop :=
  ∀ v : Fin d → V, (∀ i, v i ∈ U) → ξ v = 0

def MaxZero {d : ℕ} (ξ : AlternatingMap K V A (Fin d))
    (P U : Submodule K V) : Prop :=
  U ≤ P ∧ Vanishes ξ U ∧ ∀ S : Submodule K V, U < S → S ≤ P → ¬Vanishes ξ S

theorem vanishes_mono {d : ℕ} {ξ : AlternatingMap K V A (Fin d)}
    {P U : Submodule K V} (h : U ≤ P) (hp : Vanishes ξ P) : Vanishes ξ U :=
  fun v hv => hp v (fun i => h (hv i))

def radical {n : ℕ} (ξ : AlternatingMap K V A (Fin (n+1)))
    (P : Submodule K V) : Submodule K V where
  carrier := {x | Vanishes (ξ.curryLeft x) P}
  zero_mem' := by intro v hv; simp
  add_mem' := by
    intro x y hx hy v hv
    simp only [map_add, AlternatingMap.add_apply]
    rw [hx v hv, hy v hv, add_zero]
  smul_mem' := by
    intro c x hx v hv
    simp only [map_smul, AlternatingMap.smul_apply]
    rw [hx v hv, smul_zero]

theorem contraction_vanishes {n : ℕ} {ξ : AlternatingMap K V A (Fin (n+1))}
    {U : Submodule K V} (h : Vanishes ξ U) {x : V} (hx : x ∈ U) :
    Vanishes (ξ.curryLeft x) U := by
  intro v hv
  apply h
  intro i
  refine Fin.cases hx (fun j => hv j) i

theorem maxZero_restrict {d : ℕ} {ξ : AlternatingMap K V A (Fin d)}
    {P U S : Submodule K V} (h : MaxZero ξ P U) (hu : U ≤ S) (hs : S ≤ P) :
    MaxZero ξ S U :=
  ⟨hu,h.2.1,fun T ht hT => h.2.2 T ht (hT.trans hs)⟩

theorem radical_second {n : ℕ} (ξ : AlternatingMap K V A (Fin (n+2)))
    (P : Submodule K V) {u v : V} (hu : u ∈ radical ξ P) (hv : v ∈ P)
    (t : Fin n → V) (ht : ∀ i, t i ∈ P) :
    ((ξ.curryLeft v).curryLeft u) t = 0 := by
  have huv : ((ξ.curryLeft u).curryLeft v) t = 0 := by
    apply hu
    intro i
    exact Fin.cases hv ht i
  have h := congrArg (fun f : AlternatingMap K V A (Fin n) => f t)
    (AlternatingMap.curryLeft_same ξ (u+v))
  simpa only [map_add, AlternatingMap.curryLeft_add, LinearMap.add_apply, AlternatingMap.add_apply,
    AlternatingMap.curryLeft_same, AlternatingMap.zero_apply, huv, add_zero, zero_add] using h

theorem vanishes_sup_line {n : ℕ} (ξ : AlternatingMap K V A (Fin (n+2)))
    {P U : Submodule K V} (hUP : U ≤ P) (hUR : U ≤ radical ξ P)
    {v : V} (hv : v ∈ P) : Vanishes ξ (U ⊔ Submodule.span K {v}) := by
  intro w hw
  have hSP : U ⊔ Submodule.span K {v} ≤ P :=
    sup_le hUP (Submodule.span_le.mpr (by intro x hx; simpa using (Set.mem_singleton_iff.mp hx ▸ hv)))
  have hp : ∀ i, w i ∈ P := fun i => hSP (hw i)
  rcases Submodule.mem_sup.mp (hw 0) with ⟨u0,hu0,x0,hx0,h0⟩
  rcases Submodule.mem_sup.mp (hw 1) with ⟨u1,hu1,x1,hx1,h1⟩
  obtain ⟨c0,hc0⟩ := Submodule.mem_span_singleton.mp hx0
  obtain ⟨c1,hc1⟩ := Submodule.mem_span_singleton.mp hx1
  subst x0
  subst x1
  let t := Fin.tail (Fin.tail w)
  have ht : ∀ i, t i ∈ P := fun i => hp i.succ.succ
  have hu0val : (ξ.curryLeft u0) (Fin.cons (w 1) t) = 0 := by
    apply hUR hu0
    intro i
    exact Fin.cases (hp 1) ht i
  have hu1val : ((ξ.curryLeft v).curryLeft u1) t = 0 :=
    radical_second ξ P (hUR hu1) hv t ht
  have hvval : ((ξ.curryLeft v).curryLeft v) t = 0 := by
    rw [AlternatingMap.curryLeft_same]
    rfl
  have hsecond : ((ξ.curryLeft v).curryLeft (w 1)) t = 0 := by
    rw [← h1, map_add, map_smul, AlternatingMap.add_apply, AlternatingMap.smul_apply,
      hu1val, hvval, smul_zero, zero_add]
  change (ξ.curryLeft v) (Fin.cons (w 1) t) = 0 at hsecond
  rw [← Fin.cons_self_tail w, ← Fin.cons_self_tail (Fin.tail w)]
  change (ξ.curryLeft (w 0)) (Fin.cons (w 1) t) = 0
  rw [← h0, map_add, map_smul, AlternatingMap.add_apply, AlternatingMap.smul_apply,
    hu0val, hsecond, smul_zero, zero_add]

theorem maxZero_exists_good {n : ℕ} {ξ : AlternatingMap K V A (Fin (n+2))}
    {P U : Submodule K V} (h : MaxZero ξ P U) (hlt : U < P) :
    ∃ x ∈ U, ¬Vanishes (ξ.curryLeft x) P := by
  by_contra hn
  push Not at hn
  have hUR : U ≤ radical ξ P := hn
  obtain ⟨v,hvP,hvU⟩ := SetLike.exists_of_lt hlt
  have hsub : U ⊔ Submodule.span K {v} ≤ P :=
    sup_le h.1 (Submodule.span_le.mpr (by intro x hx; simpa using (Set.mem_singleton_iff.mp hx ▸ hvP)))
  have hstrict : U < U ⊔ Submodule.span K {v} := by
    refine lt_of_le_of_ne le_sup_left ?_
    intro he
    have hle : Submodule.span K {v} ≤ U ⊔ Submodule.span K {v} := le_sup_right
    have hm : v ∈ U ⊔ Submodule.span K {v} :=
      hle (Submodule.subset_span (Set.mem_singleton v))
    exact hvU (he ▸ hm)
  exact h.2.2 _ hstrict hsub (vanishes_sup_line ξ h.1 hUR hvP)

theorem vanishes_zero_iff (ξ : AlternatingMap K V A (Fin 0)) (U : Submodule K V) :
    Vanishes ξ U ↔ ξ = 0 := by
  constructor
  · intro h
    ext v
    exact h v (fun i => Fin.elim0 i)
  · intro h
    subst ξ
    intro v hv
    rfl

theorem vanishes_one_iff (ξ : AlternatingMap K V A (Fin 1)) (U : Submodule K V) :
    Vanishes ξ U ↔ U ≤ LinearMap.ker ξ.curryLeft := by
  constructor
  · intro h x hx
    change ξ.curryLeft x = 0
    ext v
    apply h
    intro i
    exact Fin.cases hx (fun j => Fin.elim0 j) i
  · intro h v hv
    have hc : ξ.curryLeft (v 0) = 0 := h (hv 0)
    have he := congrArg (fun f : AlternatingMap K V A (Fin 0) => f (Fin.tail v)) hc
    change ξ (Fin.cons (v 0) (Fin.tail v)) = 0 at he
    rwa [Fin.cons_self_tail] at he

theorem maxZero_zero_eq {ξ : AlternatingMap K V A (Fin 0)}
    {P U : Submodule K V} (h : MaxZero ξ P U) : U = P := by
  by_contra he
  have hp : Vanishes ξ P := (vanishes_zero_iff ξ P).mpr ((vanishes_zero_iff ξ U).mp h.2.1)
  exact h.2.2 P (lt_of_le_of_ne h.1 he) le_rfl hp

theorem maxZero_one_eq {ξ : AlternatingMap K V A (Fin 1)}
    {P U : Submodule K V} (h : MaxZero ξ P U) : U = P ⊓ LinearMap.ker ξ.curryLeft := by
  have hu : U ≤ P ⊓ LinearMap.ker ξ.curryLeft :=
    le_inf h.1 ((vanishes_one_iff ξ U).mp h.2.1)
  by_contra he
  exact h.2.2 _ (lt_of_le_of_ne hu he) inf_le_left
    ((vanishes_one_iff ξ _).mpr inf_le_right)

end Minimal
end Exteriors
