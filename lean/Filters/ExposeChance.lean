import Filters.Events

noncomputable section
namespace Filters
open BC Finset
open scoped Classical

lemma chance_pi_any {ι α : Type} [Fintype ι] [Fintype α]
    (F : Fintype (ι → α)) (P : ι → α → Prop) :
    @chance (ι → α) F (fun x => ∀ i, P i (x i)) = ∏ i, chance (P i) := by
  exact (congrArg (fun G : Fintype (ι → α) =>
    @chance (ι → α) G (fun x => ∀ i, P i (x i)))
      (Subsingleton.elim F (@Pi.instFintype ι (fun _ => α) (Classical.decEq ι)
        inferInstance (fun _ => inferInstance)))).trans (chance_pi P)

end Filters
