import StrictDensity.Local

/-! The exceptional fractions have locally bounded denominators off the integers. -/
noncomputable section
namespace Density
open BalancedTreePowers
open scoped Classical

theorem strict_compact {K : Set ℝ} (hK : IsCompact K)
    (hint : ∀ x ∈ K, ∃ r : ℕ, 2 ≤ r ∧ (r:ℝ) < x ∧ x < (r:ℝ)+1) :
    ∃ d : ℕ, 2 ≤ d ∧ ∀ p b : ℕ, d ≤ b → Nat.Coprime p b →
      (p:ℝ)/b ∈ K → StrictFailure ((p:ℝ)/b) d := by
  let U (n : ℕ) := interior (window (n+2))
  have hc : K ⊆ ⋃ n, U n := by
    intro x hx
    obtain ⟨r,hr,hl,hu⟩ := hint x hx
    obtain ⟨d,hd,ε,hε,hsub⟩ := strict_local hr hl hu
    apply Set.mem_iUnion.mpr
    refine ⟨d-2,?_⟩
    unfold U
    rw [Nat.sub_add_cancel hd]
    exact mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨ε,hε,hsub⟩)
  obtain ⟨t,hcover⟩ := hK.elim_finite_subcover U (fun _ => isOpen_interior) hc
  let d := t.sup id + 2
  have hd : 2 ≤ d := by dsimp [d]; omega
  refine ⟨d,hd,?_⟩
  intro p b hb hpb hσ
  obtain ⟨n,ht⟩ := Set.mem_iUnion.mp (hcover hσ)
  obtain ⟨hn,hx⟩ := Set.mem_iUnion.mp ht
  have hnd : n+2 ≤ d := Nat.add_le_add_right (Finset.le_sup (f:=id) hn) 2
  have he := window_mono (by omega) hnd (interior_subset hx)
  have hpos : 0 < b := by omega
  exact he p b hb hpb (mul_div_cancel₀ _ (by positivity))

theorem uniform_strict_counterexamples {r : ℕ} {l u : ℝ} (hr : 2 ≤ r)
    (hl : (r:ℝ) < l) (hu : u < (r:ℝ)+1) :
    ∃ d : ℕ, 2 ≤ d ∧ ∀ p b : ℕ, d ≤ b → Nat.Coprime p b →
      l ≤ (p:ℝ)/b → (p:ℝ)/b ≤ u →
        ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (T : RootedTree V),
          BC.StrictlyBalanced T ∧ T.density = (p:ℝ)/b ∧ LeafRooted T ∧
            ∃ γ : ℝ, (2 - 1/T.density) + 1/(d:ℝ) < γ ∧ ∀ k ≥ d,
              LowerAt (T.treePowerGraph k) γ ∧ ¬BC.Upper (T.treePowerGraph k) (2 - 1/T.density) := by
  obtain ⟨d,hd,h⟩ := strict_compact (K := Set.Icc l u) isCompact_Icc
    (fun _ hx => ⟨r,hr,hl.trans_le hx.1,hx.2.trans_lt hu⟩)
  refine ⟨d,hd,?_⟩
  intro p b hb hpb h₁ h₂
  obtain ⟨V,hv,ht,T,hs,hρ,hL,γ,hγ,hk⟩ := h p b hb hpb ⟨h₁,h₂⟩
  exact ⟨V,hv,ht,T,hs,hρ,hL,γ,by rwa [hρ],hk⟩

end Density

