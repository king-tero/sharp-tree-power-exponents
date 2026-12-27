import Incidence.RankAverage

noncomputable section
namespace Incidence
open scoped Classical

variable {Ω V : Type} [Fintype Ω] [Nonempty Ω] [Fintype V]

def placements (R : Ω → Ω → Prop) (S : V → Finset Ω)
    (e : Finset (V × V)) (z : V → Ω) : Prop :=
  (∀ i, z i ∈ S i) ∧ ∀ ab ∈ e, R (z ab.1) (z ab.2)

private def fill (a b : V) (z : {v // v ≠ a ∧ v ≠ b} → Ω)
    (xy : Ω × Ω) (v : V) : Ω :=
  if ha : v = a then xy.1 else if hb : v = b then xy.2 else z ⟨v, ha, hb⟩

private def splitPair (a b : V) (hab : a ≠ b) :
    (V → Ω) ≃ ({v // v ≠ a ∧ v ≠ b} → Ω) × (Ω × Ω) where
  toFun f := (fun v => f v, (f a, f b))
  invFun z := fill a b z.1 z.2
  left_inv f := by funext v; simp only [fill]; split_ifs <;> simp_all
  right_inv z := by
    rcases z with ⟨z, x, y⟩
    apply Prod.ext
    · funext v
      simp [fill, v.property.1, v.property.2]
    · simp [fill, hab.symm]

omit [Fintype Ω] [Nonempty Ω] [Fintype V] in
private theorem rectangle (R : Ω → Ω → Prop) (S : V → Finset Ω)
    (e : Finset (V × V)) (a b : V) (hab : a ≠ b)
    (h1 : (a,b) ∉ e) (h2 : (b,a) ∉ e)
    (z : {v // v ≠ a ∧ v ≠ b} → Ω) (x x' y y' : Ω)
    (hx : placements R S e (fill a b z (x,y')))
    (hy : placements R S e (fill a b z (x',y))) :
    placements R S e (fill a b z (x,y)) := by
  constructor
  · intro v
    by_cases ha : v = a
    · simpa [fill, ha] using hx.1 v
    · by_cases hb : v = b
      · simpa [fill, ha, hb, hab.symm] using hy.1 v
      · simpa [fill, ha, hb] using hx.1 v
  · rintro ⟨u,v⟩ huv
    have hxu := hx.2 (u,v) huv
    have hyu := hy.2 (u,v) huv
    have hcross : ¬(u = a ∧ v = b) ∧ ¬(u = b ∧ v = a) := by
      constructor <;> rintro ⟨rfl,rfl⟩ <;> contradiction
    simp only [fill] at hxu hyu ⊢
    split_ifs at * <;> grind

omit [Nonempty Ω] in
private theorem rectangle_bound (R : Ω → Ω → Prop) (p δ : ℝ)
    (hd : ∀ A B : Finset Ω,
      |uniformProb (fun z : Ω × Ω => z.1 ∈ A ∧ z.2 ∈ B ∧ R z.1 z.2) -
        p * ((A.card : ℝ) / Fintype.card Ω) * ((B.card : ℝ) / Fintype.card Ω)| ≤ δ)
    (P : Ω × Ω → Prop)
    (hP : ∀ x x' y y', P (x,y') → P (x',y) → P (x,y)) :
    uniformProb (fun xy => P xy ∧ R xy.1 xy.2) ≤ p * uniformProb P + δ := by
  let A : Finset Ω := Finset.univ.filter (fun x => ∃ y, P (x,y))
  let B : Finset Ω := Finset.univ.filter (fun y => ∃ x, P (x,y))
  have he (xy : Ω × Ω) : P xy ↔ xy.1 ∈ A ∧ xy.2 ∈ B := by
    constructor
    · intro h
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, xy.2, h⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, xy.1, h⟩⟩
    · rintro ⟨hx,hy⟩
      obtain ⟨y,hxy⟩ := (Finset.mem_filter.mp hx).2
      obtain ⟨x,hyx⟩ := (Finset.mem_filter.mp hy).2
      exact hP xy.1 x xy.2 y hxy hyx
  have hp : uniformProb P = ((A.card : ℝ) / Fintype.card Ω) *
      ((B.card : ℝ) / Fintype.card Ω) := by
    have hf : Finset.univ.filter P = A ×ˢ B := by ext xy; simp [he xy]
    simp [uniformProb, hf, Finset.card_product, Fintype.card_prod, Nat.cast_mul, div_mul_div_comm]
  have hr : uniformProb (fun xy => P xy ∧ R xy.1 xy.2) =
      uniformProb (fun xy : Ω × Ω => xy.1 ∈ A ∧ xy.2 ∈ B ∧ R xy.1 xy.2) := by
    congr 1
    funext xy
    exact propext (by rw [he]; exact and_assoc)
  rw [hr, hp]
  have hh := (abs_le.mp (hd A B)).2
  nlinarith

/-- Replacing one oriented edge by its density costs at most its rectangle discrepancy. -/
theorem placements_insert_le (R : Ω → Ω → Prop) (S : V → Finset Ω)
    (e : Finset (V × V)) (a b : V) (hab : a ≠ b)
    (h1 : (a,b) ∉ e) (h2 : (b,a) ∉ e) (p δ : ℝ)
    (hd : ∀ A B : Finset Ω,
      |uniformProb (fun z : Ω × Ω => z.1 ∈ A ∧ z.2 ∈ B ∧ R z.1 z.2) -
        p * ((A.card : ℝ) / Fintype.card Ω) * ((B.card : ℝ) / Fintype.card Ω)| ≤ δ) :
    uniformProb (placements R S (insert (a,b) e)) ≤
      p * uniformProb (placements R S e) + δ := by
  have hs (d : Finset (V × V)) : uniformProb (placements R S d) =
      average (fun z : {v // v ≠ a ∧ v ≠ b} → Ω =>
        uniformProb (fun xy => placements R S d (fill a b z xy))) := by
    calc
      _ = uniformProb (fun z => placements R S d ((splitPair a b hab).symm z)) :=
        (uniformProb_equiv (splitPair a b hab).symm _).symm
      _ = _ := uniformProb_prod _
  rw [hs, hs]
  have hpoint (z : {v // v ≠ a ∧ v ≠ b} → Ω) :
      uniformProb (fun xy => placements R S (insert (a,b) e) (fill a b z xy)) ≤
      p * uniformProb (fun xy => placements R S e (fill a b z xy)) + δ := by
    have he : (fun xy => placements R S (insert (a,b) e) (fill a b z xy)) =
        (fun xy => placements R S e (fill a b z xy) ∧ R xy.1 xy.2) := by
      funext xy
      apply propext
      simp only [placements, Finset.forall_mem_insert]
      simp only [fill, hab.symm, ↓reduceDIte]
      tauto
    rw [he]
    exact rectangle_bound R p δ hd _ (rectangle R S e a b hab h1 h2 z)
  exact (average_mono hpoint).trans_eq (by simp)

omit [Nonempty Ω] in
/-- Independent uniform labels obey the product formula for vertex restrictions. -/
theorem uniformProb_vertex_sets (S : V → Finset Ω) :
    uniformProb (fun z : V → Ω => ∀ i, z i ∈ S i) =
      ∏ i, ((S i).card : ℝ) / Fintype.card Ω := by
  calc
    _ = uniformProb (fun z => z ∈ Fintype.piFinset S) := by
      congr 1
      funext z
      exact propext (by simp)
    _ = _ := by
      rw [uniformProb_mem]
      simp only [Fintype.card_piFinset, Fintype.card_pi,
        Nat.cast_prod, Finset.prod_div_distrib]

/-- Counting lemma for a finite simple oriented graph and arbitrary vertex lists. -/
theorem placements_bound (R : Ω → Ω → Prop) (S : V → Finset Ω)
    (e : Finset (V × V)) (hloop : ∀ ab ∈ e, ab.1 ≠ ab.2)
    (hrev : ∀ ab ∈ e, (ab.2,ab.1) ∉ e) (p δ : ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hδ : 0 ≤ δ)
    (hd : ∀ A B : Finset Ω,
      |uniformProb (fun z : Ω × Ω => z.1 ∈ A ∧ z.2 ∈ B ∧ R z.1 z.2) -
        p * ((A.card : ℝ) / Fintype.card Ω) * ((B.card : ℝ) / Fintype.card Ω)| ≤ δ) :
    uniformProb (placements R S e) ≤
      p ^ e.card * (∏ i, ((S i).card : ℝ) / Fintype.card Ω) + e.card * δ := by
  induction e using Finset.induction_on with
  | empty =>
    have he : placements R S ∅ = (fun z : V → Ω => ∀ i, z i ∈ S i) := by
      funext z
      simp [placements]
    rw [he, uniformProb_vertex_sets]
    simp
  | @insert ab e hab ih =>
    have hl : ∀ cd ∈ e, cd.1 ≠ cd.2 := fun cd hc => hloop cd (Finset.mem_insert_of_mem hc)
    have hr : ∀ cd ∈ e, (cd.2,cd.1) ∉ e := by
      intro cd hc hcd
      exact hrev cd (Finset.mem_insert_of_mem hc) (Finset.mem_insert_of_mem hcd)
    have hba : (ab.2,ab.1) ∉ e := by
      intro h
      exact hrev ab (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem h)
    have hh := placements_insert_le R S e ab.1 ab.2
      (hloop ab (Finset.mem_insert_self _ _)) hab hba p δ hd
    have hi := mul_le_mul_of_nonneg_left (ih hl hr) hp
    have he : p * ((e.card : ℝ) * δ) ≤ (e.card : ℝ) * δ :=
      mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg _) hδ) hp1
    rw [Finset.card_insert_of_notMem hab, pow_succ, Nat.cast_add, Nat.cast_one]
    nlinarith

/-- Capping each list measure absorbs the accumulated rectangle error. -/
theorem placements_bound_capped (R : Ω → Ω → Prop) (S : V → Finset Ω)
    (e : Finset (V × V)) (hloop : ∀ ab ∈ e, ab.1 ≠ ab.2)
    (hrev : ∀ ab ∈ e, (ab.2,ab.1) ∉ e) (p δ a : ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hδ : 0 ≤ δ)
    (hd : ∀ A B : Finset Ω,
      |uniformProb (fun z : Ω × Ω => z.1 ∈ A ∧ z.2 ∈ B ∧ R z.1 z.2) -
        p * ((A.card : ℝ) / Fintype.card Ω) * ((B.card : ℝ) / Fintype.card Ω)| ≤ δ)
    (ha : 0 ≤ a) (herr : e.card * δ ≤ p ^ e.card * a ^ Fintype.card V) :
    uniformProb (placements R S e) ≤
      2 * p ^ e.card * ∏ i, max (((S i).card : ℝ) / Fintype.card Ω) a := by
  have hprod : (∏ i, ((S i).card : ℝ) / Fintype.card Ω) ≤
      ∏ i, max (((S i).card : ℝ) / Fintype.card Ω) a := by
    apply Finset.prod_le_prod₀
    · intro i _
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · intro i _
      exact le_max_left _ _
  have hpow : a ^ Fintype.card V ≤
      ∏ i, max (((S i).card : ℝ) / Fintype.card Ω) a := by
    calc
      _ = ∏ _ : V, a := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => ha) (fun _ _ => le_max_right _ _)
  have hm := mul_le_mul_of_nonneg_left hprod (pow_nonneg hp e.card)
  have he := mul_le_mul_of_nonneg_left hpow (pow_nonneg hp e.card)
  have h := placements_bound R S e hloop hrev p δ hp hp1 hδ hd
  nlinarith

end Incidence
