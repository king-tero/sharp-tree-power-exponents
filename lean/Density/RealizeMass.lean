import Density.RealizeShape

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
namespace Density.Recipe
open Finset
open scoped Classical
variable {ρ : ℝ} {u g r : ℕ} (F : Recipe ρ u g r)

theorem sum_sites (f : F.Site→ℝ) :
    ∑ v,f v=(∑ b : Bool, ((∑ i,f (F.stemSite b i))+f (F.central b)+
      (∑ i,∑ j,f (F.privateSite b i j)))) + ∑ j,f (.inr j) := by
  simp [central,stemSite,privateSite,Fintype.sum_sum_type,Fintype.sum_prod_type]
  ring

def incoming (v : F.Site) : ℝ :=
  ∑ w,if w≠F.central false ∧ F.parent w=v then F.load w else 0

theorem parent_connector_core (j : Fin F.connector.len) (a : Bool×Core u g) :
    F.parent (.inr j)=.inl a ↔ F.connector.next j=none ∧ F.central false=.inl a := by
  cases h : F.connector.next j <;> simp [parent,h,central]

theorem parent_connector_connector (i j : Fin F.connector.len) :
    F.parent (.inr i)=.inr j ↔ F.connector.next i=some j := by
  cases h : F.connector.next i <;> simp [parent,h,central]

theorem connector_to_core (a : Bool×Core u g) :
    (∑ j : Fin F.connector.len,
      if (Sum.inr j : F.Site)≠F.central false ∧ F.parent (.inr j)=.inl a then F.load (.inr j) else 0)=0 := by
  simp only [central,ne_eq,Sum.inr_ne_inl,not_false_eq_true,true_and,load]
  simp_rw [F.parent_connector_core]
  by_cases ha : F.central false=Sum.inl a
  · simpa [ha,F.connector.finish] using F.connector.flow_none
  · simp [ha]

theorem incoming_central (b : Bool) : F.incoming (F.central b)=(u:ℝ)*stemMass ρ F.addX g r := by
  unfold incoming
  rw [F.sum_sites]
  have hz := F.connector_to_core (b,.inr mainHub)
  simp only [central] at hz ⊢
  erw [hz]
  cases b <;> simp [parent,central,stemSite,privateSite,load,ite_and,Finset.sum_ite_irrel]

theorem incoming_stem (b : Bool) (i : Fin u) :
    F.incoming (F.stemSite b i)=(g:ℝ)*hubMass ρ r := by
  unfold incoming
  rw [F.sum_sites]
  have hz := F.connector_to_core (b,.inl i)
  simp only [stemSite,central] at hz ⊢
  erw [hz]
  cases b <;> simp [parent,central,stemSite,privateSite,load,ite_and,Finset.sum_ite_irrel]

theorem incoming_private (b : Bool) (i : Fin u) (j : Fin g) :
    F.incoming (F.privateSite b i j)=0 := by
  unfold incoming
  rw [F.sum_sites]
  have hz := F.connector_to_core (b,.inr (privateHub i j))
  simp only [privateSite,central] at hz ⊢
  erw [hz]
  cases b <;> simp [parent,central,stemSite,load]

theorem incoming_connector (j : Fin F.connector.len) :
    F.incoming (.inr j)=F.connector.load j.val := by
  unfold incoming
  rw [F.sum_sites]
  simp only [central,ne_eq,Sum.inr_ne_inl,not_false_eq_true,true_and]
  simp_rw [F.parent_connector_connector]
  simp only [load]
  rw [F.connector.flow_some]
  simp [parent,stemSite,privateSite,central,Fin.ext_iff,eq_comm]
  by_cases hj : j.val=0
  · simp [hj,F.connector.start]
  · simp [hj]

def armIncoming (c : ℕ) (v : F.Site) : ℝ :=
  ∑ a : Arm (u:=u) c,if F.attach a=v then F.armEnd a else 0

theorem armIncoming_central (c : ℕ) (b : Bool) : F.armIncoming c (F.central b)=F.addB := by
  cases b <;> simp [armIncoming,attach,armEnd,central,stemSite,
    Fintype.sum_prod_type,Fintype.sum_sum_type,Finset.sum_ite_irrel]

theorem armIncoming_stem (c : ℕ) (b : Bool) (i : Fin u) :
    F.armIncoming c (F.stemSite b i)=F.addX := by
  cases b <;> simp [armIncoming,attach,armEnd,central,stemSite,
    Fintype.sum_prod_type,Fintype.sum_sum_type,ite_and,Finset.sum_ite_irrel]

theorem armIncoming_private (c : ℕ) (b : Bool) (i : Fin u) (j : Fin g) :
    F.armIncoming c (F.privateSite b i j)=0 := by
  cases b <;> simp [armIncoming,attach,armEnd,central,stemSite,privateSite,
    Fintype.sum_prod_type,Fintype.sum_sum_type]

theorem armIncoming_connector (c : ℕ) (j : Fin F.connector.len) :
    F.armIncoming c (.inr j)=0 := by
  simp [armIncoming,attach,central,stemSite,Fintype.sum_prod_type,Fintype.sum_sum_type]

theorem mass_base (c : ℕ) (v : F.Site) :
    (F.rootCount v:ℝ)+(if v=F.central false then 0 else 1-F.load v)+
      F.incoming v+F.armIncoming c v=ρ := by
  rcases v with ⟨b,a⟩ | j
  · rcases a with i | hub
    · change _+(if F.stemSite b i=F.central false then 0 else 1-F.load (F.stemSite b i))+
        F.incoming (F.stemSite b i)+F.armIncoming c (F.stemSite b i)=ρ
      rw [F.incoming_stem,F.armIncoming_stem]
      simp [rootCount,stemSite,central,load,stemMass]
      ring
    · rcases hub with un | ⟨i,j⟩
      · cases un
        change _+(if F.central b=F.central false then 0 else 1-F.load (F.central b))+
          F.incoming (F.central b)+F.armIncoming c (F.central b)=ρ
        rw [F.incoming_central,F.armIncoming_central]
        have ht := F.total
        unfold hubMass at ht
        cases b <;> simp [rootCount,central,load] <;> linarith
      · change _+(if F.privateSite b i j=F.central false then 0 else 1-F.load (F.privateSite b i j))+
          F.incoming (F.privateSite b i j)+F.armIncoming c (F.privateSite b i j)=ρ
        rw [F.incoming_private,F.armIncoming_private]
        simp [rootCount,privateSite,central,load,hubMass]
        ring
  · rw [F.incoming_connector,F.armIncoming_connector]
    simp only [rootCount,load,central,reduceCtorEq,ite_false,add_zero]
    have h := F.connector.root_payment j
    linarith

def skeleton (c : ℕ) :=
  F.scaffold.realize (F.armEnd (c:=c)) (F.armChain (c:=c)) (F.attach (c:=c)) (by
    intro v
    exact F.mass_base c v)

instance (priority := 2000) fullSiteDecEq (c : ℕ) :
    DecidableEq (Scaffold.Graft (B:=F.Site) (F.armEnd (c:=c)) (F.armChain (c:=c))) :=
  inferInstanceAs (DecidableEq (F.Site ⊕ ((a : Arm (u:=u) c) × Fin (F.armChain a).len)))

include F in
theorem rho_ge_two : 2≤ρ := by
  have hr : (2:ℝ)≤(r:ℝ) := by exact_mod_cast F.r_ge
  have hh := F.hub.2
  unfold hubMass at hh
  linarith

end Density.Recipe
