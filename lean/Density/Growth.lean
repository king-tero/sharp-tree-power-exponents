import Density.Basic

noncomputable section
namespace Density
open BalancedTreePowers

def LowerAt {U : Type} (H : SimpleGraph U) (γ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    C * (n:ℝ)^γ ≤ (ex n H : ℝ)

theorem LowerAt.mono {U W : Type} {H : SimpleGraph U} {H' : SimpleGraph W}
    {γ : ℝ} (hl : LowerAt H γ) (hc : HasCopy H' H) : LowerAt H' γ := by
  obtain ⟨C,hC,n₀,hn⟩ := hl
  refine ⟨C,hC,n₀,?_⟩
  intro n hn₀
  exact (hn n hn₀).trans (Nat.cast_le.mpr (ex_mono_of_hasCopy hc))

theorem LowerAt.not_upper {U : Type} {H : SimpleGraph U} {γ δ : ℝ}
    (hl : LowerAt H γ) (h : δ < γ) : ¬ BC.Upper H δ := by
  obtain ⟨b,hb,n₀,hlo⟩ := hl
  rintro ⟨C,hC,m₀,hhi⟩
  let g : ℝ := γ-δ
  have hg : 0 < g := sub_pos.mpr h
  obtain ⟨a,ha⟩ := exists_nat_gt ((C/b)^(g⁻¹))
  let n := a+n₀+m₀
  have hx : (C/b)^(g⁻¹) < (n:ℝ) :=
    ha.trans_le (Nat.cast_le.mpr (by omega))
  have hn : 0 < (n:ℝ) := lt_trans (by positivity) hx
  have hu := Real.rpow_lt_rpow (by positivity) hx hg
  rw [Real.rpow_inv_rpow (by positivity) hg.ne'] at hu
  have hv := (div_lt_iff₀' hb).mp hu
  have hbig := mul_lt_mul_of_pos_right hv (Real.rpow_pos_of_pos hn δ)
  rw [mul_assoc,← Real.rpow_add hn,show g+δ=γ from sub_add_cancel _ _] at hbig
  exact (hlo n (by omega)).not_gt ((hhi n (by omega)).trans_lt hbig)

private theorem order_scale {a n : ℕ} (ha : 0<a) (hn : 2*2^a≤n) :
    ∃ L : ℕ, 0<L ∧ 2*2^(a*L)≤n ∧ n≤(2*2^a)*2^(a*L) := by
  let B : ℕ := 2^a
  have hB : 1<B := one_lt_pow₀ (by norm_num : 1<(2:ℕ)) (by omega)
  have h : B≤n/2 := by
    apply (Nat.le_div_iff_mul_le (by norm_num : 0<2)).mpr
    rwa [mul_comm]
  let L := Nat.log B (n/2)
  have h₁ : 1≤L := Nat.le_log_of_pow_le hB (by simpa using h)
  have h₂ : B^L≤n/2 := Nat.pow_log_le_self B (by omega)
  have h₃ : n/2<B^(L+1) := Nat.lt_pow_succ_log_self hB _
  refine ⟨L,h₁,?_,?_⟩
  · rwa [pow_mul,mul_comm,← Nat.le_div_iff_mul_le (by norm_num : 0<2)]
  · have hu : n≤2*B^(L+1) := by omega
    rw [pow_succ',← mul_assoc] at hu
    rwa [pow_mul]

private theorem edge_scale {a b : ℕ} (hb : 0<b) (hab : b<a) (L : ℕ) :
    ((2:ℝ)^(a*L))^2*((1/(2:ℝ)^(b*L))/2) =
      ((2:ℝ)^(a*L))^(2-1/((a:ℝ)/b))/2 := by
  have ha : 0<a := by omega
  have hle : b≤2*a := by omega
  have har : (a:ℝ)≠0 := by positivity
  have hbr : (b:ℝ)≠0 := by positivity
  have he : (a:ℝ)*(2-1/((a:ℝ)/b))=((2*a-b:ℕ):ℝ) := by
    rw [Nat.cast_sub hle]
    push_cast
    field_simp
  have hp : ((2:ℝ)^(a*L))^(2-1/((a:ℝ)/b))=(2:ℝ)^((2*a-b)*L) := by
    rw [← Real.rpow_natCast_mul (by norm_num),
      ← Real.rpow_natCast (2:ℝ) ((2*a-b)*L)]
    congr 1
    calc
      ((a*L:ℕ):ℝ)*(2-1/((a:ℝ)/b))
          = ((a:ℝ)*(2-1/((a:ℝ)/b)))*(L:ℝ) := by push_cast; ring
      _ = (((2*a-b)*L:ℕ):ℝ) := by rw [he]; push_cast; rfl
  have hsum : (2*a-b)*L+b*L=a*L*2 := by
    rw [← Nat.add_mul,Nat.sub_add_cancel hle]
    ring
  rw [hp,← pow_mul,← hsum,pow_add]
  field_simp

theorem grow {U : Type} {H : SimpleGraph U} {a b : ℕ}
    (hb : 0<b) (hab : b<a)
    (h : ∀ L : ℕ, 0<L → ∀ n : ℕ, 2*2^(a*L)≤n →
      (((2:ℕ)^(a*L):ℕ):ℝ)^2*((1/(2:ℝ)^(b*L))/2)≤(ex n H:ℝ)) :
    LowerAt H (2-1/((a:ℝ)/b)) := by
  let γ := 2-1/((a:ℝ)/b)
  have ha : 0<a := by omega
  have har : (0:ℝ)<a := by positivity
  have hbr : (0:ℝ)<b := by positivity
  have habr : (b:ℝ)<a := by exact_mod_cast hab
  have hratio : 1<(a:ℝ)/b := (one_lt_div hbr).mpr habr
  have hγ : 0≤γ := by
    have hrec : 1/((a:ℝ)/b)<1 := (div_lt_one (by positivity)).mpr hratio
    dsimp [γ]
    linarith
  let D := (2:ℝ)*2^a
  have hD : 0<D := by dsimp [D]; positivity
  refine ⟨1/(2*D^γ),by positivity,2*2^a,?_⟩
  intro n hn
  obtain ⟨L,hL,hL₁,hL₂⟩ := order_scale ha hn
  have hlo : ((2:ℝ)^(a*L))^2*((1/(2:ℝ)^(b*L))/2)≤(ex n H:ℝ) := by
    exact_mod_cast h L hL n hL₁
  refine le_trans ?_ hlo
  rw [edge_scale hb hab]
  have hu : (n:ℝ)≤D*(2:ℝ)^(a*L) := by
    dsimp [D]
    exact_mod_cast hL₂
  have hp := Real.rpow_le_rpow (by positivity) hu hγ
  rw [Real.mul_rpow hD.le (by positivity)] at hp
  refine (mul_le_mul_of_nonneg_left hp
    (by positivity : 0≤1/(2*D^γ))).trans ?_
  apply le_of_eq
  change 1/(2*D^γ)*(D^γ*((2:ℝ)^(a*L))^γ)=((2:ℝ)^(a*L))^γ/2
  field_simp

end Density
