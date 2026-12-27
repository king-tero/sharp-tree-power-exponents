import Envelope.StrictBase
import Envelope.Continuity
import FromLeft.Main

/-! Large differences between the two suprema occur at only finitely
many rational densities, even on the unbounded interval. -/
noncomputable section
namespace Envelope
open Density Endpoint

def defect (x : ℝ) (L : Bool) : ℝ :=
  sSup (Density.spectrum x L) - sSup (strictSpectrum x L)

variable {x ρ δ : ℝ} {r : ℕ}

lemma strict_floor_bound (hq : RationalDensity ρ) (hρ : 2 ≤ ρ) (L : Bool) :
    2-1/ρ ≤ sSup (strictSpectrum ρ L) := by
  have hr : 2 ≤ ⌊ρ⌋₊ := Nat.le_floor hρ
  have hl := Nat.floor_le (show 0 ≤ ρ by linarith)
  have hu : ρ < (⌊ρ⌋₊:ℝ)+1 := by simpa using Nat.lt_succ_floor ρ
  have hs := (full hq hr hl hu L).bddAbove.mono (Endpoint.sub (ρ:=ρ) (L:=L))
  by_contra! h
  obtain ⟨γ,hγ,hlt⟩ := strict_base hq hρ h L
  exact (not_lt_of_ge (le_csSup hs hγ)) hlt

lemma defect_bounds (hq : RationalDensity ρ) (hρ : 2 ≤ ρ) (L : Bool) :
    0 ≤ defect ρ L ∧ defect ρ L < 1/ρ := by
  have hr : 2 ≤ ⌊ρ⌋₊ := Nat.le_floor hρ
  have hl := Nat.floor_le (show 0 ≤ ρ by linarith)
  have hu : ρ < (⌊ρ⌋₊:ℝ)+1 := by simpa using Nat.lt_succ_floor ρ
  have hf := full hq hr hl hu L
  have hi : 0 < ceiling ρ ⌊ρ⌋₊ := by
    have hm : 0 < hubMass ρ ⌊ρ⌋₊ := by unfold hubMass; linarith only [hu]
    unfold ceiling
    exact add_pos (by linarith) (div_pos hm (by positivity))
  obtain ⟨γ,hγ,_⟩ := strict_base hq hρ (sub_lt_self _ zero_lt_one) L
  unfold defect
  constructor
  · exact sub_nonneg.mpr (csSup_le ⟨γ,hγ⟩ fun _ h => le_csSup hf.bddAbove (Endpoint.sub h))
  · rw [hf.csSup_eq hf.nonempty]
    linarith only [strict_floor_bound hq hρ L,one_div_pos.mpr hi]

lemma difference_lt {a b z : ℝ} (ha : |a-z| < δ/2) (hb : |b-z| < δ/2) :
    b - a < δ := by
  rw [abs_lt] at ha hb
  linarith only [ha.1,hb.2]

lemma punctured_defect (hx : 2 ≤ x) (L : Bool) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ρ : ℝ, RationalDensity ρ → ρ ≠ x → |ρ-x| < ε →
      defect ρ L < δ := by
  let r := ⌊x⌋₊
  have hr : 2 ≤ r := Nat.le_floor hx
  have hl : (r:ℝ) ≤ x := Nat.floor_le (by linarith)
  have hu : x < (r:ℝ)+1 := by simpa [r] using Nat.lt_succ_floor x
  have hd := half_pos hδ
  rcases hl.eq_or_lt with he | ht
  · obtain ⟨l,hlh,hlo⟩ := FromLeft.left_limit hr L hd
    obtain ⟨u,huh,hup⟩ := Endpoint.right_limit hr L hd
    refine ⟨min l u,lt_min hlh huh,?_⟩
    intro ρ hq hne h
    obtain ⟨hm,hp⟩ := abs_lt.mp h
    rcases lt_or_gt_of_ne hne with hlt|hgt
    · obtain ⟨_,ha,hb⟩ := hlo ρ hq (by linarith only [hm,he,min_le_left l u])
        (hlt.trans_eq he.symm)
      exact difference_lt ha hb
    · obtain ⟨_,ha,hb⟩ := hup ρ hq (he.trans_lt hgt)
        (by linarith only [hp,he,min_le_right l u])
      exact difference_lt ha hb
  · obtain ⟨ε,hε,h⟩ := common_limit hr ht hu L hd
    refine ⟨ε,hε,fun ρ hq hn he => ?_⟩
    obtain ⟨_,ha,hb⟩ := h ρ hq hn he
    exact difference_lt ha hb

theorem finite_defects (L : Bool) (hδ : 0 < δ) :
    {ρ : ℝ | RationalDensity ρ ∧ 2 ≤ ρ ∧ δ ≤ defect ρ L}.Finite := by
  let I := Set.Icc (2:ℝ) (1/δ)
  choose ε hp h using fun x : I => punctured_defect x.property.1 L hδ
  let U : I → Set ℝ := fun x => Metric.ball (x:ℝ) (ε x)
  have hu : I ⊆ ⋃ x, U x := fun x hx =>
    Set.mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self (hp ⟨x,hx⟩)⟩
  obtain ⟨F,hF⟩ := isCompact_Icc.elim_finite_subcover U (fun _ => Metric.isOpen_ball) hu
  apply (F.finite_toSet.image (fun x : I => (x:ℝ))).subset
  rintro ρ ⟨hq,hρ,hD⟩
  have hlt := hD.trans_lt (defect_bounds hq hρ L).2
  have hsmall : ρ ≤ 1/δ :=
    (le_div_iff₀ hδ).mpr (by
      rw [mul_comm]
      exact ((lt_div_iff₀ (by linarith : 0 < ρ)).mp hlt).le)
  obtain ⟨x,hx⟩ := Set.mem_iUnion.mp (hF (show ρ ∈ I from ⟨hρ,hsmall⟩))
  obtain ⟨he,hs⟩ := Set.mem_iUnion.mp hx
  refine ⟨x,he,?_⟩
  by_contra hne
  exact not_lt_of_ge hD (h x ρ hq (Ne.symm hne)
    (by simpa only [U,Metric.mem_ball,Real.dist_eq] using hs))

end Envelope
