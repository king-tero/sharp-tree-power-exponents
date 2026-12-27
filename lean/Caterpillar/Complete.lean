import Caterpillar.CompleteFragment
import Caterpillar.Payment

noncomputable section
namespace Caterpillar.Body
open Density BalancedTreePowers
open scoped Classical
variable {ρ : ℝ} (B : Caterpillar.Body ρ)

theorem completion_exists (hq : RationalDensity ρ) (hρ : 2≤ρ) (hw : 0<B.weight)
    (c n : ℕ) : Nonempty (B.Completion c n) := by
  obtain ⟨K,hK⟩ := B.affine
  obtain ⟨C,hC⟩ := marked_chain_of_affine hq hρ B.size K
    (by have h := B.sc.range B.sc.top; change 0≤1-B.sc.load B.sc.top; linarith)
    (by linarith) hK
  obtain ⟨Z,hZ⟩ := marked_zero_chain hq hρ
  obtain ⟨O,hO⟩ := Caterpillar.marked_one_chain hq hρ
  let r := ⌊ρ⌋₊
  have hr : 1≤r := Nat.le_floor (n:=1) (by norm_num; linarith)
  have hlow : (r:ℝ)≤ρ := Nat.floor_le (by linarith)
  have hhigh : ρ<(r:ℝ)+1 := Nat.lt_floor_add_one ρ
  obtain ⟨F,hF⟩ := marked_chain_of_affine hq hρ 1 r
    (by linarith : 0≤ρ-r) (by linarith : ρ-r<1) (by simp)
  exact ⟨⟨r,hr,C,hC,Z,hZ,O,hO,F,hF⟩⟩

theorem complete_skeleton (hq : RationalDensity ρ) (hρ : 2≤ρ) (hw : 0<B.weight)
    (c b : ℕ) (hb : B.bare≤b) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (S : Skeleton ρ I),
      Envelope.bareCount S.tree=b ∧ Nonempty (B.pattern.Fragment S.tree c) := by
  obtain ⟨P⟩ := B.completion_exists hq hρ hw c (b-B.bare)
  refine ⟨P.FullSite,inferInstance,inferInstance,P.skeleton,?_,⟨P.fragment⟩⟩
  rw [P.bareCount]
  omega

theorem complete (hq : RationalDensity ρ) (hρ : 2≤ρ) (hw : 0<B.weight)
    (c b : ℕ) (hb : B.bare≤b) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (T : RootedTree V),
      T.IsBalanced ∧ T.density=ρ ∧ LeafRooted T ∧ Envelope.bareCount T=b ∧
        Nonempty (B.pattern.Fragment T c) := by
  obtain ⟨I,_,_,S,hb',hF⟩ := B.complete_skeleton hq hρ hw c b hb
  exact ⟨S.Vertex,inferInstance,inferInstance,S.tree,S.balanced,S.density,
    S.leafRooted hρ,hb',hF⟩

end Caterpillar.Body
