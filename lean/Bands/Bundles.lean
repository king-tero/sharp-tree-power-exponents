import Bands.Random
import Density.Bundles

/-! Relabel only the vertices in the agreement tests. -/
noncomputable section
namespace Bands
open BC (chance chance_mono)
open scoped Classical
variable {b D w c k N L : ℕ} (B : Pattern)

private def index : Density.Near B.nx 0 0 c k → B.Near c k
  | .inl (.inl (i,j)) => .inl (.inl ((Fintype.equivFin B.X).symm i,j))
  | .inl (.inr (_,j)) => Fin.elim0 j
  | .inr (i,j) => .inr ((Fintype.equivFin B.X).symm i,j)

private lemma index_inj : Function.Injective (index (c:=c) (k:=k) B) := by
  rintro ((⟨i,j⟩|⟨_,e⟩)|⟨i,j⟩) ((⟨i',j'⟩|⟨_,e'⟩)|⟨i',j'⟩) he
  all_goals first | exact Fin.elim0 e | exact Fin.elim0 e' | simp [index] at he ⊢
  all_goals exact he

theorem bundles_bound (hb : 2 ≤ b) (hw : w ≤ b)
    (hc : Fintype.card (Density.Row (2^b) D) ≤ c) (hk : k = 2^w*c)
    {f : B.Near c k → Fin N} (hf : Function.Injective f) :
    chance (bundles B (q:=2^b) (D:=D) (L:=L) f) ≤ Density.armCost b w B.nx k L := by
  refine le_trans ?_ (Density.bundles_bound hb hw hc hk (L:=L) (hf.comp (index_inj B)))
  apply chance_mono
  intro x hx i j l h
  exact hx ((Fintype.equivFin B.X).symm i) j l h

end Bands

