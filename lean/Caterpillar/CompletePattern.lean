import Caterpillar.Base
import Filters.Pattern
import Envelope.ProfileDefs

noncomputable section
namespace Caterpillar.Body
open Finset
open scoped Classical
variable {ρ : ℝ} (B : Caterpillar.Body ρ)

def pattern : Filters.Pattern where
  V := B.V
  ne := ⟨B.sc.top⟩
  edges := (univ.filter (· ≠ B.sc.top)).image (fun v => (v, B.sc.parent v))
  loopless := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    have hs := B.sc.step v (mem_filter.mp hv).2
    intro h
    change v = B.sc.parent v at h
    rw [← h] at hs
    omega
  directed := by
    intro x hx hh
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨w,hw,he⟩ := mem_image.mp hh
    have hv' := B.sc.step v (mem_filter.mp hv).2
    have hw' := B.sc.step w (mem_filter.mp hw).2
    have h₁ : w = B.sc.parent v := congrArg Prod.fst he
    have h₂ : B.sc.parent w = v := congrArg Prod.snd he
    rw [h₂] at hw'
    rw [h₁] at hw'
    omega
  roots := B.sc.roots

@[simp] theorem pattern_size : B.pattern.size = B.size := rfl
@[simp] theorem pattern_roots (v : B.V) : B.pattern.roots v = B.sc.roots v := rfl

theorem pattern_edge_iff (x : B.V × B.V) : x ∈ B.pattern.edges ↔
    x.1 ≠ B.sc.top ∧ x.2 = B.sc.parent x.1 := by
  change x ∈ (univ.filter (· ≠ B.sc.top)).image (fun v => (v, B.sc.parent v)) ↔ _
  constructor
  · intro hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    exact ⟨(mem_filter.mp hv).2,rfl⟩
  · rintro ⟨h₁,h₂⟩
    exact mem_image.mpr ⟨x.1,mem_filter.mpr ⟨mem_univ _,h₁⟩,Prod.ext rfl h₂.symm⟩

theorem pattern_edges_card : B.pattern.edges.card + 1 = B.size := by
  change ((univ.filter (· ≠ B.sc.top)).image (fun v => (v, B.sc.parent v))).card + 1 = _
  rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
  have h := card_filter_add_card_filter_not (s := (univ : Finset B.V)) (p := fun v => v = B.sc.top)
  simp only [filter_eq', mem_univ, ite_true, card_singleton] at h
  simpa [size, add_comm] using h

end Caterpillar.Body
