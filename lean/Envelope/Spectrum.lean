import Envelope.Lower
import Envelope.Limit
import Caterpillar.NoBare

noncomputable section
namespace Envelope
open Density

variable {ρ s β : ℝ} {r A B b : ℕ}

lemma optimal_core (hr : 2 ≤ r) (hl : (r:ℝ) ≤ ρ) (hu : ρ < (r:ℝ)+1)
    (hA : 0 < A) (hB : 0 < B) (h : (r:ℝ)+1-ρ = (A:ℝ)/B) (b : ℕ) :
    ∃ P : Caterpillar.Body ρ, P.bare ≤ b ∧ 0 < P.weight ∧
      (P.pattern.price:ℝ)/P.pattern.size = C ρ r A B b := by
  by_cases hb : 0 < b
  · exact positive_core hr hl hu hA hB h hb
  have hρ : 2 ≤ ρ := (show (2:ℝ) ≤ r by exact_mod_cast hr).trans hl
  obtain ⟨P,hP,hW⟩ := Caterpillar.no_bare_body (rational_of_mass hr hl hB h) hρ
  have h₀ : b = 0 := by omega
  refine ⟨P,by omega,by rw [hW]; norm_num,?_⟩
  have hpos : (0:ℝ) < P.size := Nat.cast_pos.mpr P.pattern.size_pos
  rw [P.price_eq,P.pattern_size,h₀,C_zero,hP,hW,Nat.cast_zero,div_eq_iff hpos.ne']
  ring

theorem profile_lower (hr : 2 ≤ r) (hl : (r:ℝ) ≤ ρ) (hu : ρ < (r:ℝ)+1)
    (hA : 0 < A) (hB : 0 < B) (h : (r:ℝ)+1-ρ = (A:ℝ)/B)
    (hs : 1 < s) (hc : s < C ρ r A B b) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (S : Skeleton ρ I),
      bareCount S.tree = b ∧ ∃ (k₀ : ℕ) (γ : ℝ), 0 < k₀ ∧ 2-1/s < γ ∧
        ∀ k ≥ k₀, LowerAt (S.tree.treePowerGraph k) γ := by
  obtain ⟨P,hbare,hw,hprice⟩ := optimal_core hr hl hu hA hB h b
  have hρ : 2 ≤ ρ := (show (2:ℝ) ≤ r by exact_mod_cast hr).trans hl
  exact realize (rational_of_mass hr hl hB h) hρ P hbare hw hs (hc.trans_eq hprice.symm)

/-- The flag exact prescribes the number of exceptions when true, and gives
an upper bound when false. The two root conventions also give the same answer. -/
theorem profile (hr : 2 ≤ r) (hl : (r:ℝ) ≤ ρ) (hu : ρ < (r:ℝ)+1)
    (hA : 0 < A) (hB : 0 < B) (h : (r:ℝ)+1-ρ = (A:ℝ)/B)
    (b : ℕ) (leaves exact : Bool) :
    IsLUB (spectrum ρ leaves b exact) (2-1/C ρ r A B b) := by
  refine ⟨fun _ hγ => spectrum_bound hr hl hu hA hB h hγ,?_⟩
  intro β hβ
  by_contra! hgt
  have hρ : 2 ≤ ρ := (show (2:ℝ) ≤ r by exact_mod_cast hr).trans hl
  have hc : 1 < C ρ r A B b := by linarith only [rho_le_C ρ r A B b,hρ]
  obtain ⟨s,hs,hlo,hgs⟩ := choose_slope hc hgt
  obtain ⟨I,hI,hdec,S,hb,k,γ,hk,hγ,ht⟩ := profile_lower hr hl hu hA hB h hs hlo
  have hmem : γ ∈ spectrum ρ leaves b exact := by
    refine ⟨S.Vertex,inferInstance,inferInstance,S.tree,S.balanced,S.density,
      fun _ => S.leafRooted hρ,?_,k,hk,ht k le_rfl⟩
    simp [hb]
  exact (not_lt_of_ge (hβ hmem)) (hgs.trans hγ)

/-- The upper endpoint is a least upper bound, independently of the roots convention. -/
theorem full (hq : RationalDensity ρ) (hr : 2 ≤ r)
    (hl : (r:ℝ) ≤ ρ) (hu : ρ < (r:ℝ)+1) (leaves : Bool) :
    IsLUB (Density.spectrum ρ leaves) (2-1/ceiling ρ r) := by
  obtain ⟨A,B,hA,hB,h⟩ := mass_of_rational hq hu
  exact full_of_profile hr hl hu hA hB h leaves
    (fun b _ => profile hr hl hu hA hB h b leaves false)

theorem nonattainment (hr : 2 ≤ r) (hl : (r:ℝ) ≤ ρ) (hu : ρ < (r:ℝ)+1)
    (leaves : Bool) :
    2-1/ceiling ρ r ∉ Density.spectrum ρ leaves :=
  fun h => lt_irrefl _ (below_ceiling hr hl hu h)

end Envelope

