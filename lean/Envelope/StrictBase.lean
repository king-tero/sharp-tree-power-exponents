import Envelope.StrictBaseBody
import Endpoint.Value

/-! The baseline lower exponent is approached by strictly balanced, leaf-rooted
fully marked trees at every rational density at least two. -/
noncomputable section
namespace Envelope
open Density BalancedTreePowers Finset
open scoped Classical

/-- A rational density at least two has a strict skeleton with a private root
at every interior position. -/
theorem strict_marked_skeleton {ρ : ℝ} (hq : RationalDensity ρ) (hρ : 2 ≤ ρ) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (S : Skeleton ρ I),
      S.interiorLoads ∧ (∀ i, 0 < S.roots i) := by
  let r := ⌊ρ⌋₊
  have hr : 2 ≤ r := Nat.le_floor hρ
  have hrl : (r:ℝ) ≤ ρ := Nat.floor_le (by linarith)
  have hru : ρ < (r:ℝ)+1 := Nat.lt_floor_add_one ρ
  by_cases he : ρ=(r:ℝ)
  · rw [he]
    let S := Endpoint.star hr
    exact ⟨Unit,inferInstance,inferInstance,S,
      by rintro ⟨⟩ hn; exact (hn rfl).elim,
      by intro i; change 0 < r; omega⟩
  have ht₀ : 0 < ρ-r := sub_pos.mpr (lt_of_le_of_ne hrl (Ne.symm he))
  have ht₁ : ρ-r < 1 := by linarith
  obtain ⟨p,b,hb,hpb,hpbρ⟩ := Endpoint.reduced hq
  have hgrid : Grid b (ρ-r) :=
    Grid.sub ⟨p,by simpa using hpbρ⟩ (Grid.nat b r)
  obtain ⟨P,hmark,hstrict⟩ := grid_chain hρ hb hpb hpbρ ht₀ ht₁ hgrid
  let A : Scaffold Unit := {
    top := ()
    parent := id
    height := fun _ => 0
    top_height := rfl
    step := by rintro ⟨⟩ hn; exact (hn rfl).elim
    roots := fun _ => r
    roots_pos := ⟨(),by omega⟩
    load := fun _ => 0
    range := fun _ => ⟨le_rfl,zero_le_one⟩ }
  have hm (i : Unit) : (A.roots i:ℝ)+(if i=A.top then 0 else 1-A.load i)+
      (∑ j,if j≠A.top ∧ A.parent j=i then A.load j else 0)+
      (∑ a : Unit,if (():Unit)=i then ρ-r else 0)=ρ := by
    cases i
    simp [A]
  let S := A.realize (fun _ : Unit => ρ-r) (fun _ : Unit => P) (fun _ => ()) hm
  refine ⟨_,inferInstance,inferInstance,S,?_,?_⟩
  · rintro (i|⟨a,j⟩) hn
    · cases i
      exact (hn rfl).elim
    · exact hstrict j
  · rintro (i|⟨a,j⟩)
    · change 0 < r
      omega
    · exact hmark j

theorem strict_base {ρ β : ℝ} (hq : Density.RationalDensity ρ) (hρ : 2 ≤ ρ)
    (hβ : β < 2-1/ρ) (L : Bool) :
    ∃ γ ∈ Endpoint.strictSpectrum ρ L, β < γ := by
  obtain ⟨I,hI,hd,S,hstrict,hmark⟩ := strict_marked_skeleton hq hρ
  obtain ⟨k,hk,γ,hγ,hlo⟩ := marked_skeleton_lower S hmark (by linarith) hβ
  exact ⟨γ,⟨S.Vertex,inferInstance,inferInstance,S.tree,S.strict_balance hstrict,
    S.density,fun _ => S.leafRooted hρ,k,hk,hlo⟩,hγ⟩

end Envelope
