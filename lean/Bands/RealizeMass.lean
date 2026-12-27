import Bands.RealizeShape

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
namespace Bands.Plan
open Density Finset
open scoped Classical
variable {ρ : ℝ} {r : ℕ} (P : Plan ρ r)

theorem sum_sites (f : P.Site→ℝ) :
    ∑ v,f v=(∑ b : Bool,∑ i,f (P.copySite b i))+∑ j,f (.inr j) := by
  simp [copySite,Fintype.sum_sum_type,Fintype.sum_prod_type]

def incoming (v : P.Site) : ℝ :=
  ∑ w,if w≠P.central false ∧ P.parent w=v then P.load w else 0

theorem parent_connector_core (j : Fin P.connector.len) (a : Bool×P.branch.V) :
    P.parent (.inr j)=.inl a ↔ P.connector.next j=none ∧ P.central false=.inl a := by
  cases h : P.connector.next j <;> simp [parent,h,central]

theorem parent_connector_connector (i j : Fin P.connector.len) :
    P.parent (.inr i)=.inr j ↔ P.connector.next i=some j := by
  cases h : P.connector.next i <;> simp [parent,h,central]

theorem connector_to_core (a : Bool×P.branch.V) :
    (∑ j : Fin P.connector.len,
      if (Sum.inr j : P.Site)≠P.central false ∧ P.parent (.inr j)=.inl a then P.load (.inr j) else 0)=0 := by
  simp only [central,ne_eq,Sum.inr_ne_inl,not_false_eq_true,true_and,load]
  simp_rw [P.parent_connector_core]
  by_cases ha : P.central false=Sum.inl a
  · simpa [ha,P.connector.finish] using P.connector.flow_none
  · simp [ha]

theorem copy_term (b s : Bool) (i j : P.branch.V) :
    (if P.copySite s j≠P.central false ∧ P.parent (P.copySite s j)=P.copySite b i
      then P.load (P.copySite s j) else 0)=
    if s=b then (if j≠P.branch.top ∧ P.branch.parent j=i then P.branch.load j else 0) else 0 := by
  by_cases hj : j=P.branch.top
  · subst j
    cases s <;> cases b <;> simp [copySite,central,parent]
  · cases s <;> cases b <;> simp [copySite,central,parent,load,hj]

theorem incoming_copy (b : Bool) (i : P.branch.V) :
    P.incoming (P.copySite b i)=
      ∑ j,if j≠P.branch.top ∧ P.branch.parent j=i then P.branch.load j else 0 := by
  unfold incoming
  rw [P.sum_sites]
  have hz := P.connector_to_core (b,i)
  simp only [copySite] at hz ⊢
  erw [hz]
  change (∑ s : Bool,∑ j,
    if P.copySite s j≠P.central false ∧ P.parent (P.copySite s j)=P.copySite b i
      then P.load (P.copySite s j) else 0)+0=_
  simp_rw [P.copy_term]
  cases b <;> simp

theorem copy_connector_term (b : Bool) (i : P.branch.V) (j : Fin P.connector.len) :
    (if P.copySite b i≠P.central false ∧ P.parent (P.copySite b i)=.inr j
      then P.load (P.copySite b i) else 0)=
      if b=true ∧ i=P.branch.top ∧ j.val=0 then 1 else 0 := by
  by_cases hi : i=P.branch.top
  · subst i; cases b <;> simp [copySite,central,parent,load,Fin.ext_iff,eq_comm]
  · cases b <;> simp [copySite,central,parent,hi]

theorem incoming_connector (j : Fin P.connector.len) :
    P.incoming (.inr j)=P.connector.load j.val := by
  unfold incoming
  rw [P.sum_sites]
  simp_rw [P.copy_connector_term]
  simp only [central,ne_eq,Sum.inr_ne_inl,not_false_eq_true,true_and]
  simp_rw [P.parent_connector_connector]
  simp only [load]
  rw [P.connector.flow_some]
  by_cases hj : j.val=0
  · simp [hj,P.connector.start]
    have he : (Finset.univ.filter (fun x : P.branch.V => x=P.branch.top))={P.branch.top} := by
      ext x
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    rw [he]
    simp
  · simp [hj]

def armIncoming (c : ℕ) (v : P.Site) : ℝ :=
  ∑ a : P.Arm c,if P.attach a=v then P.armEnd a else 0

theorem armIncoming_copy (c : ℕ) (b : Bool) (i : P.branch.V) :
    P.armIncoming c (P.copySite b i)=if i=P.branch.top then 1-hubMass ρ r else 0 := by
  simp only [armIncoming,Fintype.sum_prod_type,Fintype.sum_sum_type,armEnd,
    ite_self,Finset.sum_const_zero,zero_add,Fintype.sum_unique]
  cases b <;> simp [attach,central,copySite,eq_comm]

theorem armIncoming_connector (c : ℕ) (j : Fin P.connector.len) :
    P.armIncoming c (.inr j)=0 := by
  simp [armIncoming,attach,central,copySite,Fintype.sum_prod_type,Fintype.sum_sum_type]

theorem mass_base (c : ℕ) (v : P.Site) :
    (P.rootCount v:ℝ)+(if v=P.central false then 0 else 1-P.load v)+
      P.incoming v+P.armIncoming c v=ρ := by
  rcases v with ⟨b,i⟩ | j
  · change (P.rootCount (P.copySite b i):ℝ)+(if P.copySite b i=P.central false then 0 else 1-P.load (P.copySite b i))+
      P.incoming (P.copySite b i)+P.armIncoming c (P.copySite b i)=ρ
    rw [P.incoming_copy,P.armIncoming_copy]
    have hm := P.branch.mass i
    by_cases hi : i=P.branch.top
    · subst i
      rw [P.branch.terminal] at hm
      simp only [P.branch.kind_top,ite_true] at hm
      cases b <;> simp [rootCount,copySite,central,load,P.branch.kind_top] <;> linarith
    · have hni : (i=P.branch.top ↔ False) := iff_false_intro hi
      cases b <;> simpa [rootCount,copySite,central,load,hi] using hm
  · rw [P.incoming_connector,P.armIncoming_connector]
    simp only [rootCount,load,central,reduceCtorEq,ite_false,add_zero]
    have h := P.connector.root_payment j
    linarith

def skeleton (c : ℕ) :=
  P.scaffold.realize (P.armEnd (c:=c)) (P.armChain (c:=c)) (P.attach (c:=c)) (P.mass_base c)

instance (priority := 2000) fullSiteDecEq (c : ℕ) :
    DecidableEq (Scaffold.Graft (B:=P.Site) (P.armEnd (c:=c)) (P.armChain (c:=c))) :=
  inferInstanceAs (DecidableEq (P.Site ⊕ ((a : P.Arm c) × Fin (P.armChain a).len)))

end Bands.Plan
