import Endpoint.Basic
import Mathlib.Tactic

noncomputable section
open Finset
open scoped Classical
namespace Endpoint
open Bands Density

def stemEquiv (u r : ℕ) : Fin u ≃ (core u r).X where
  toFun i := ⟨.inl i,rfl⟩
  invFun x := match x with
    | ⟨.inl i,_⟩ => i
    | ⟨.inr _,h⟩ => False.elim (by cases h)
  left_inv i := rfl
  right_inv x := by
    rcases x with ⟨x,h⟩
    cases x with
    | inl i => rfl
    | inr y => cases h

private def hubEquiv (u r : ℕ) : Hub u (r-1) ≃ (core u r).Y where
  toFun y := ⟨.inr y,rfl⟩
  invFun y := match y with
    | ⟨.inl _,h⟩ => False.elim (by cases h)
    | ⟨.inr z,_⟩ => z
  left_inv y := rfl
  right_inv y := by
    rcases y with ⟨y,h⟩
    cases y with
    | inl i => cases h
    | inr z => rfl

private theorem nx_count (u r : ℕ) : (core u r).nx = u := by
  exact (Fintype.card_congr (stemEquiv u r)).symm.trans (Fintype.card_fin u)

private theorem ny_count (u r : ℕ) : (core u r).ny = 1+u*(r-1) := by
  change Fintype.card (core u r).Y = _
  rw [← Fintype.card_congr (hubEquiv u r)]
  simp [Hub]

theorem core_size (u r : ℕ) (hr : 2 ≤ r) : (core u r).size = 1+u*r := by
  rw [Pattern.size,nx_count,ny_count]
  have hs : r-1+1=r := by omega
  nlinarith

private theorem nbr_mid (u r : ℕ) :
    (core u r).nbr (hubEquiv u r mainHub) = univ := by
  ext x
  obtain ⟨i,rfl⟩ := (stemEquiv u r).surjective x
  simp only [Pattern.nbr,Finset.mem_filter,Finset.mem_univ,true_and]
  change (core u r).link ⟨.inl i,rfl⟩ ⟨.inr mainHub,rfl⟩ ↔ True
  simp [Pattern.link,core,up,mainHub]

private theorem nbr_outer (u r : ℕ) (i : Fin u) (j : Fin (r-1)) :
    (core u r).nbr (hubEquiv u r (privateHub i j)) = {stemEquiv u r i} := by
  ext x
  obtain ⟨a,rfl⟩ := (stemEquiv u r).surjective x
  simp only [Pattern.nbr,Finset.mem_filter,Finset.mem_univ,true_and,
    Finset.mem_singleton]
  change (core u r).link ⟨.inl a,rfl⟩ ⟨.inr (privateHub i j),rfl⟩ ↔
    (⟨.inl a,rfl⟩ : (core u r).X) = ⟨.inl i,rfl⟩
  simp [Pattern.link,core,up,mainHub,privateHub,eq_comm]
  constructor
  · intro h
    apply Subtype.ext
    exact congrArg Sum.inl h
  · intro h
    exact Sum.inl.inj (congrArg Subtype.val h)

private theorem demand_count (u r : ℕ) :
    (core u r).demand = (r-1+u) + (u*(r-1))*(r+1) := by
  unfold Pattern.demand
  rw [← (hubEquiv u r).sum_comp (fun y => (core u r).arity y + ((core u r).nbr y).card)]
  rw [Fintype.sum_sum_type]
  have hm : (core u r).arity (hubEquiv u r mainHub) = r-1 := rfl
  have ho (i : Fin u) (j : Fin (r-1)) :
      (core u r).arity (hubEquiv u r (privateHub i j)) = r := rfl
  simp only [Fintype.sum_unique,Fintype.sum_prod_type]
  change (core u r).arity (hubEquiv u r mainHub) +
      ((core u r).nbr (hubEquiv u r mainHub)).card +
      (∑ i : Fin u, ∑ j : Fin (r-1),
        ((core u r).arity (hubEquiv u r (privateHub i j)) +
          ((core u r).nbr (hubEquiv u r (privateHub i j))).card)) = _
  have hx : Fintype.card (core u r).X = u := nx_count u r
  simp only [hm,ho,nbr_mid,nbr_outer,Finset.card_univ,Finset.card_singleton,hx,
    Finset.sum_const,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  ring

theorem core_price (u r : ℕ) (hr : 2 ≤ r) :
    (core u r).price + 1 = r*(1+u*r)+u := by
  rw [Pattern.price,demand_count,nx_count]
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel]
  ring

end Endpoint
