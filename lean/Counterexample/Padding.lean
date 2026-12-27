import Counterexample.Basic

/-! Passing to arbitrary orders and larger powers. -/
noncomputable section
namespace BC
open BalancedTreePowers SimpleGraph Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]

lemma incident (T : RootedTree V) (v : V) : ∃ u, T.tree.Adj v u := by
  obtain ⟨a, ha⟩ := T.roots_nonempty
  obtain ⟨b, hb⟩ := T.interior_nonempty
  have hab : a ≠ b := fun h => (mem_sdiff.mp hb).2 (h ▸ ha)
  obtain ⟨w, hw⟩ : ∃ w, v ≠ w := by
    by_cases h : v = a
    · exact ⟨b, h.symm ▸ hab⟩
    · exact ⟨a, h⟩
  obtain ⟨p⟩ := T.isTree.connected v w
  cases p with
  | nil => exact (hw rfl).elim
  | cons h _ => exact ⟨_,h⟩

lemma power_incident (T : RootedTree V) {k : ℕ} (hk : 0 < k)
    (x : T.TreePowerVertex k) : ∃ y, (T.treePowerGraph k).Adj x y := by
  obtain ⟨i, v, rfl⟩ : ∃ (i : Fin k) (v : V), T.copyHom k i v = x := by
    rcases x with r | ⟨i,u⟩
    · exact ⟨⟨0,hk⟩, r.val, by simp [RootedTree.copyHom, r.property]⟩
    · exact ⟨i, u.val, by simp [RootedTree.copyHom, T.mem_interior_iff.mp u.property]⟩
  obtain ⟨u, hu⟩ := incident T v
  exact ⟨_, (T.copyHom k i).map_adj hu⟩

lemma unpad {X Y Z : Type} {F : SimpleGraph X} (hinc : ∀ x, ∃ y, F.Adj x y)
    (G : SimpleGraph Y) (e : Y ↪ Z) (h : HasCopy (G.map e) F) : HasCopy G F := by
  obtain ⟨f, hf⟩ := h
  have hpre (x : X) : ∃ y, e y = f x := by
    obtain ⟨x', hx⟩ := hinc x
    obtain ⟨y, _, _, hy, _⟩ := (map_adj e G _ _).mp (f.map_adj hx)
    exact ⟨y, hy⟩
  choose g hg using hpre
  refine ⟨⟨g, ?_⟩, ?_⟩
  · intro a b hab
    apply (map_adj_apply (G := G) (f := e)).mp
    rw [hg, hg]
    exact f.map_adj hab
  · intro a b hab
    apply hf
    rw [← hg, ← hg]
    exact congrArg e (show g a = g b from hab)

def pairs {N : ℕ} (E : Fin N → Fin N → Prop) : Finset (Fin N × Fin N) :=
  univ.filter fun p => E p.1 p.2

/-- Padding the host with isolated vertices preserves avoidance. We count
each ordered pair of opposite classes by just one unordered edge. -/
theorem pairs_le_ex {N n k : ℕ} (E : Fin N → Fin N → Prop) (hn : 2*N ≤ n)
    (T : RootedTree V) (hk : 0 < k) (h : ¬HasCopy (host E) (T.treePowerGraph k)) :
    (pairs E).card ≤ ex n (T.treePowerGraph k) := by
  have hcard : Fintype.card (Fin N ⊕ Fin N) ≤ Fintype.card (Fin n) := by
    simpa [two_mul] using hn
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  have hf : ¬HasCopy ((host E).map e) (T.treePowerGraph k) :=
    fun he => h (unpad (power_incident T hk) _ _ he)
  refine le_trans ?_ (edgeCount_le_ex hf)
  rw [edgeCount_eq_card_edgeFinset]
  apply card_le_card_of_injOn (fun p : Fin N × Fin N => s(e (.inl p.1), e (.inr p.2)))
  · intro p hp
    apply mem_edgeFinset.mpr
    apply (mem_edgeSet _).mpr
    exact map_adj_apply.mpr (mem_filter.mp hp).2
  · rintro ⟨a,b⟩ _ ⟨x,y⟩ _ hxy
    rcases Sym2.eq_iff.mp hxy with h₁|h₂
    · exact Prod.ext (Sum.inl.inj (e.injective h₁.1)) (Sum.inr.inj (e.injective h₁.2))
    · cases e.injective h₂.1

theorem power_mono (T : RootedTree V) {k l : ℕ} (hkl : k ≤ l) :
    HasCopy (T.treePowerGraph l) (T.treePowerGraph k) := by
  let f : T.TreePowerVertex k → T.TreePowerVertex l :=
    Sum.map id (Prod.map (Fin.castLEEmb hkl) id)
  refine ⟨⟨f, ?_⟩, ?_⟩
  · rintro (a|⟨i,a⟩) (b|⟨j,b⟩) h
    · exact h
    · exact h
    · exact h
    · exact ⟨congrArg (Fin.castLEEmb hkl) h.1, h.2⟩
  · change Function.Injective f
    rintro (a|⟨i,a⟩) (b|⟨j,b⟩) h <;> simp [f] at h ⊢ <;> exact h

end BC
