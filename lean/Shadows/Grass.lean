import Shadows.GrassTransport

noncomputable section
open Finset
open scoped Classical
namespace Shadows
variable (K E : Type) [Field K] [Fintype K] [AddCommGroup E] [Module K E]
  [FiniteDimensional K E]
attribute [local instance] Fintype.ofFinite

private theorem card_pred_real {α : Type} [Fintype α] (P : α → Prop) :
    (Nat.card {x // P x} : ℝ) = ∑ x, if P x then (1 : ℝ) else 0 := by
  simp [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.sum_boole]

private theorem containing_card (k : ℕ) (J : Submodule K E) :
    Nat.card (Containing K E k J) = ((level K E k).filter (fun U => J ≤ U)).card := by
  let f : Containing K E k J ≃ ↥((level K E k).filter (fun U => J ≤ U)) :=
    { toFun := fun U => ⟨U.val.val,Finset.mem_filter.mpr ⟨U.val.property,U.property⟩⟩
      invFun := fun U => ⟨⟨U.val,(Finset.mem_filter.mp U.property).1⟩,
        (Finset.mem_filter.mp U.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr f,Nat.card_eq_fintype_card,Fintype.card_coe]

private theorem frame_incidence {j k : ℕ} (hj : j ≤ k) (J : Submodule K E)
    (hJ : Module.finrank K J = j) :
    ((level K E k).card : ℝ) *
        (∏ i ∈ range j, ((Fintype.card K : ℝ)^k - (Fintype.card K : ℝ)^i)) =
      (Nat.card (Frame K E j) : ℝ) * (Nat.card (Containing K E k J) : ℝ) := by
  have : Finite E := Module.finite_of_finite K
  have hs :
      (∑ U : Level K E k,
        (Nat.card {v : Frame K E j // frameSpan K E v ≤ U.val} : ℝ)) =
      ∑ v : Frame K E j, (Nat.card (Containing K E k (frameSpan K E v)) : ℝ) := by
    simp_rw [card_pred_real]
    exact Finset.sum_comm
  have hleft (U : Level K E k) :
      (Nat.card {v : Frame K E j // frameSpan K E v ≤ U.val} : ℝ) =
      ∏ i ∈ range j, ((Fintype.card K : ℝ)^k - (Fintype.card K : ℝ)^i) := by
    have hu : Module.finrank K U.val = k := (mem_level K E k U.val).mp U.property
    rw [frame_in_card_real K E U.val (by omega),hu]
  have hright (v : Frame K E j) :
      Nat.card (Containing K E k (frameSpan K E v)) = Nat.card (Containing K E k J) := by
    exact containing_card_eq K E (frameSpan K E v) J (by rw [frameSpan_finrank,hJ])
  simp_rw [hleft,hright] at hs
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,
    Fintype.card_coe,Nat.card_eq_fintype_card] using hs

private theorem frame_card_pos {j : ℕ} (hj : j ≤ Module.finrank K E) :
    (0 : ℝ) < Nat.card (Frame K E j) := by
  have : Finite E := Module.finite_of_finite K
  obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_finrank hj
  have : Nonempty (Frame K E j) := ⟨⟨v,hv⟩⟩
  exact_mod_cast (Nat.card_pos : 0 < Nat.card (Frame K E j))

theorem containment_probability (k : ℕ) (hk : k ≤ Module.finrank K E)
    (J : Submodule K E) :
    (((level K E k).filter (fun U => J ≤ U)).card : ℝ) / (level K E k).card =
      (∏ i ∈ range (Module.finrank K J),
        ((Fintype.card K : ℝ)^k - (Fintype.card K : ℝ)^i)) /
      (∏ i ∈ range (Module.finrank K J),
        ((Fintype.card K : ℝ)^Module.finrank K E - (Fintype.card K : ℝ)^i)) := by
  let j := Module.finrank K J
  by_cases hj : j ≤ k
  · have hjm : j ≤ Module.finrank K E := J.finrank_le
    have hden : (0 : ℝ) <
        ∏ i ∈ range j,
          ((Fintype.card K : ℝ)^Module.finrank K E - (Fintype.card K : ℝ)^i) := by
      rw [← frame_card_real K E hjm]
      exact frame_card_pos K E hjm
    have hlevel : (0 : ℝ) < (level K E k).card := by
      exact_mod_cast Finset.card_pos.mpr (level_nonempty K E hk)
    have he := frame_incidence K E hj J rfl
    rw [frame_card_real K E hjm,containing_card K E] at he
    apply (div_eq_div_iff (ne_of_gt hlevel) (ne_of_gt hden)).mpr
    nlinarith [he]
  · have hempty : (level K E k).filter (fun U => J ≤ U) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro U hu
      obtain ⟨hU,hJU⟩ := Finset.mem_filter.mp hu
      have hdim : Module.finrank K U = k := (mem_level K E k U).mp hU
      have hle := Submodule.finrank_mono hJU
      omega
    have hzero : (∏ i ∈ range j,
        ((Fintype.card K : ℝ)^k - (Fintype.card K : ℝ)^i)) = 0 := by
      apply Finset.prod_eq_zero_iff.mpr
      exact ⟨k,Finset.mem_range.mpr (by omega),sub_self _⟩
    change _ = _ / _
    simp only [hempty,Finset.card_empty,Nat.cast_zero,zero_div]
    exact (div_eq_zero_iff.mpr (Or.inl hzero)).symm


private theorem level_filter_card (k : ℕ) (P : Submodule K E → Prop) :
    (Nat.card {U : Level K E k // P U.val} : ℝ) =
      (((level K E k).filter P).card : ℝ) := by
  let e : {U : Level K E k // P U.val} ≃ ↥((level K E k).filter P) :=
    { toFun := fun U => ⟨U.val.val,Finset.mem_filter.mpr ⟨U.val.property,U.property⟩⟩
      invFun := fun U => ⟨⟨U.val,(Finset.mem_filter.mp U.property).1⟩,
        (Finset.mem_filter.mp U.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]

private theorem restricted_incidence {k : ℕ} (H : Submodule K E)
    (hk : k ≤ Module.finrank K H) :
    (((level K E k).filter (fun U => U ≤ H)).card : ℝ) *
        (∏ i ∈ range k, ((Fintype.card K : ℝ)^k - (Fintype.card K : ℝ)^i)) =
      ∏ i ∈ range k,
        ((Fintype.card K : ℝ)^Module.finrank K H - (Fintype.card K : ℝ)^i) := by
  have : Finite E := Module.finite_of_finite K
  have hspan (v : Frame K E k) (U : Level K E k) :
      frameSpan K E v ≤ U.val ↔ U.val = frameSpan K E v := by
    constructor
    · intro h
      apply Eq.symm
      apply Submodule.eq_of_le_of_finrank_eq h
      rw [frameSpan_finrank,(mem_level K E k U.val).mp U.property]
    · intro h
      rw [h]
  have hsum (v : Frame K E k) :
      (∑ U : Level K E k,
        if frameSpan K E v ≤ U.val ∧ U.val ≤ H then (1 : ℝ) else 0) =
      if frameSpan K E v ≤ H then 1 else 0 := by
    let U₀ : Level K E k := ⟨frameSpan K E v,(mem_level K E k _).mpr (frameSpan_finrank K E v)⟩
    have he (U : Level K E k) : frameSpan K E v ≤ U.val ↔ U = U₀ := by
      rw [hspan]
      constructor
      · intro h
        apply Subtype.ext
        exact h
      · intro h
        exact congrArg Subtype.val h
    simp_rw [he]
    rw [Finset.sum_eq_single U₀]
    · simp only [true_and]
      rfl
    · intro U _ hU
      simp [hU]
    · simp
  have hs :
      (∑ U : Level K E k,
        (Nat.card {v : Frame K E k // frameSpan K E v ≤ U.val ∧ U.val ≤ H} : ℝ)) =
      ∑ v : Frame K E k,
        (Nat.card {U : Level K E k // frameSpan K E v ≤ U.val ∧ U.val ≤ H} : ℝ) := by
    simp_rw [card_pred_real]
    exact Finset.sum_comm
  have hleft (U : Level K E k) :
      (Nat.card {v : Frame K E k // frameSpan K E v ≤ U.val ∧ U.val ≤ H} : ℝ) =
      if U.val ≤ H then
        (∏ i ∈ range k, ((Fintype.card K : ℝ)^k - (Fintype.card K : ℝ)^i)) else 0 := by
    by_cases hu : U.val ≤ H
    · have hdim : Module.finrank K U.val = k := (mem_level K E k U.val).mp U.property
      have h := frame_in_card_real K E U.val (show k ≤ Module.finrank K U.val by omega)
      simpa [hu,hdim] using h
    · rw [card_pred_real]
      simp [hu]
  have hright (v : Frame K E k) :
      (Nat.card {U : Level K E k // frameSpan K E v ≤ U.val ∧ U.val ≤ H} : ℝ) =
      if frameSpan K E v ≤ H then 1 else 0 := by
    rw [card_pred_real]
    convert hsum v using 2
    split_ifs <;> rfl
  simp_rw [hleft,hright] at hs
  have he :
      (∑ U : Level K E k,
        if U.val ≤ H then
          (∏ i ∈ range k, ((Fintype.card K : ℝ)^k - (Fintype.card K : ℝ)^i)) else 0) =
      (((level K E k).filter (fun U => U ≤ H)).card : ℝ) *
        (∏ i ∈ range k, ((Fintype.card K : ℝ)^k - (Fintype.card K : ℝ)^i)) := by
    rw [← level_filter_card K E k (fun U => U ≤ H),card_pred_real,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro U _
    by_cases hu : U.val ≤ H <;> simp [hu]
  rw [he] at hs
  rw [← card_pred_real,frame_in_card_real K E H hk] at hs
  exact hs

private theorem product_positive {n k : ℕ} (hk : k ≤ n) :
    (0 : ℝ) < ∏ i ∈ range k,
      ((Fintype.card K : ℝ)^n - (Fintype.card K : ℝ)^i) := by
  have hq : (1 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.one_lt_card
  apply Finset.prod_pos
  intro i hi
  exact sub_pos.mpr (pow_lt_pow_right₀ hq (by have := Finset.mem_range.mp hi; omega))

theorem inside_probability (k : ℕ) (hk : k ≤ Module.finrank K E)
    (H : Submodule K E) (hH : k ≤ Module.finrank K H) :
    (((level K E k).filter (fun U => U ≤ H)).card : ℝ) / (level K E k).card =
      (∏ i ∈ range k,
        ((Fintype.card K : ℝ)^Module.finrank K H - (Fintype.card K : ℝ)^i)) /
      (∏ i ∈ range k,
        ((Fintype.card K : ℝ)^Module.finrank K E - (Fintype.card K : ℝ)^i)) := by
  have heH := restricted_incidence K E H hH
  have heTop := restricted_incidence K E (⊤ : Submodule K E) (by simpa using hk)
  simp only [le_top,Finset.filter_true,finrank_top] at heTop
  have hlevel : (0 : ℝ) < (level K E k).card := by
    exact_mod_cast Finset.card_pos.mpr (level_nonempty K E hk)
  apply (div_eq_div_iff (ne_of_gt hlevel) (ne_of_gt (product_positive K hk))).mpr
  have h₁ := congrArg (fun x : ℝ => x * (level K E k).card) heH
  have h₂ := congrArg (fun x : ℝ =>
    (((level K E k).filter (fun U => U ≤ H)).card : ℝ) * x) heTop
  nlinarith [h₁,h₂]


private theorem factor_bound (q : ℝ) (hq : 2 ≤ q) {i n m : ℕ}
    (hin : i < n) (hnm : n ≤ m) :
    0 ≤ (q^n-q^i)/(q^m-q^i) ∧
      (q^n-q^i)/(q^m-q^i) ≤ 2/q^(m-n) := by
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  have hden : 0 < q^m-q^i :=
    sub_pos.mpr (pow_lt_pow_right₀ hq1 (hin.trans_le hnm))
  have htwo : 2*q^i ≤ q^m := by
    calc
      _ ≤ q*q^i := mul_le_mul_of_nonneg_right hq (by positivity)
      _ = q^(i+1) := by rw [pow_succ]; ring
      _ ≤ q^m := pow_le_pow_right₀ hq1.le (by omega)
  have hhalf : q^m/2 ≤ q^m-q^i := by linarith
  constructor
  · exact div_nonneg (sub_nonneg.mpr (pow_lt_pow_right₀ hq1 hin).le) hden.le
  · calc
      _ ≤ q^n/(q^m-q^i) :=
        div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) hden.le
      _ ≤ q^n/(q^m/2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hhalf
      _ = 2/q^(m-n) := by
        have he : q^m = q^(m-n)*q^n := by
          rw [← pow_add]
          congr 1
          omega
        have hn : q^n ≠ 0 := ne_of_gt (pow_pos hq0 _)
        have hd : q^(m-n) ≠ 0 := ne_of_gt (pow_pos hq0 _)
        rw [he]
        field_simp [hn,hd]

theorem inside_probability_le (k : ℕ) (hk : k ≤ Module.finrank K E)
    (H : Submodule K E) :
    (((level K E k).filter (fun U => U ≤ H)).card : ℝ) / (level K E k).card ≤
      (2 : ℝ)^k / (Fintype.card K : ℝ)^((Module.finrank K E-Module.finrank K H)*k) := by
  by_cases hH : k ≤ Module.finrank K H
  · rw [inside_probability K E k hk H hH,← Finset.prod_div_distrib]
    have hq : (2 : ℝ) ≤ Fintype.card K := by
      exact_mod_cast Nat.succ_le_of_lt (Fintype.one_lt_card (α := K))
    calc
      _ ≤ ∏ _ ∈ range k,
          (2 : ℝ)/(Fintype.card K : ℝ)^(Module.finrank K E-Module.finrank K H) := by
        apply Finset.prod_le_prod₀
        · intro i hi
          exact (factor_bound _ hq ((Finset.mem_range.mp hi).trans_le hH) H.finrank_le).1
        · intro i hi
          exact (factor_bound _ hq ((Finset.mem_range.mp hi).trans_le hH) H.finrank_le).2
      _ = _ := by simp [← pow_mul]
  · have hempty : (level K E k).filter (fun U => U ≤ H) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro U hu
      obtain ⟨hU,hUH⟩ := Finset.mem_filter.mp hu
      have hdim : Module.finrank K U = k := (mem_level K E k U).mp hU
      have hle := Submodule.finrank_mono hUH
      omega
    simp only [hempty,Finset.card_empty,Nat.cast_zero,zero_div]
    positivity


end Shadows
