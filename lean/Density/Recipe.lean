import Density.RecipeChains
import Mathlib.Algebra.Order.Floor.Semiring

noncomputable section
namespace Density

theorem recipe_exists {ρ x b : ℝ} {u g r : ℕ}
    (hq : RationalDensity ρ) (hl : 2 ≤ ρ)
    (hu : 0 < u) (hg : 0 < g) (hr : 2 ≤ r)
    (hx : ∃ P : Chain ρ 0 x, P.marked)
    (hb : ∃ P : Chain ρ 0 b, P.marked)
    (hh : 0 ≤ hubMass ρ r ∧ hubMass ρ r ≤ 1)
    (ht : 0 ≤ stemMass ρ x g r ∧ stemMass ρ x g r ≤ 1)
    (he : hubMass ρ r + (u:ℝ)*stemMass ρ x g r + b = 1) :
    Nonempty (Recipe ρ u g r) := by
  obtain ⟨Z,hZ⟩ := marked_zero_chain hq hl
  obtain ⟨X,hX⟩ := hx
  obtain ⟨B,hB⟩ := hb
  obtain ⟨P,hP⟩ := even_connector hq hl
  exact ⟨{
    u_pos := hu
    g_pos := hg
    r_ge := hr
    z := Z
    z_mark := hZ
    addX := x
    x := X
    x_mark := hX
    addB := b
    b := B
    b_mark := hB
    connector := P
    even := hP
    hub := hh
    stem := ht
    total := he }⟩

theorem star_admits {ρ : ℝ} (hq : RationalDensity ρ) (hl : 2 ≤ ρ) :
    Admits ρ ρ := by
  let r := Nat.floor ρ
  have hρ₀ : 0 ≤ ρ := by linarith
  have hr : 2 ≤ r := (Nat.le_floor_iff hρ₀).mpr (by exact hl)
  have hrl : (r:ℝ) ≤ ρ := Nat.floor_le hρ₀
  have hru : ρ < (r:ℝ)+1 := by simpa [r] using Nat.lt_succ_floor ρ
  let a := hubMass ρ r
  have ha : 0 < a := by dsimp [a,hubMass]; linarith
  have ha₁ : a ≤ 1 := by dsimp [a,hubMass]; linarith
  have hratio : 2 ≤ ρ/a := (le_div_iff₀ ha).mpr (by nlinarith)
  let m := Nat.floor (ρ/a)
  have hratio₀ : 0 ≤ ρ/a := by positivity
  have hm : 2 ≤ m := (Nat.le_floor_iff hratio₀).mpr (by exact hratio)
  have hml : (m:ℝ) ≤ ρ/a := Nat.floor_le hratio₀
  have hmu : ρ/a < (m:ℝ)+1 := by simpa [m] using Nat.lt_succ_floor (ρ/a)
  let δ := ρ-(m:ℝ)*a
  have hδ₀ : 0 ≤ δ := by
    have h := (le_div_iff₀ ha).mp hml
    dsimp [δ]
    linarith
  have hδa : δ < a := by
    have h := (div_lt_iff₀ ha).mp hmu
    dsimp [δ]
    nlinarith
  have hδ₁ : δ < 1 := lt_of_lt_of_le hδa ha₁
  have hmg : ((m-1:ℕ):ℝ)=(m:ℝ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m)]
    norm_num
  have hx : ∃ P : Chain ρ 0 δ, P.marked := by
    apply marked_chain_of_affine hq hl (m+1) (m*(r+1)) hδ₀ hδ₁
    dsimp [δ,a,hubMass]
    push_cast
    ring
  have hb : ∃ P : Chain ρ 0 0, P.marked := marked_zero_chain hq hl
  have hstem : stemMass ρ δ (m-1) r=1-a := by
    dsimp [stemMass,δ]
    rw [hmg]
    dsimp [a]
    ring
  have hR : Nonempty (Recipe ρ 1 (m-1) r) := by
    apply recipe_exists hq hl (by omega) (by omega) hr hx hb
      ⟨ha.le,ha₁⟩
    · rw [hstem]
      constructor <;> linarith
    · rw [hstem]
      dsimp [a]
      norm_num
  refine ⟨1,m-1,r,hR,?_⟩
  simp only [size,hubs,price,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
  rw [hmg]
  dsimp [δ,a,hubMass] at hδ₁
  nlinarith

theorem ceiling_admits {ρ s : ℝ} {r M : ℕ}
    (hq : RationalDensity ρ) (hr : 2 ≤ r)
    (hl : (r:ℝ) ≤ ρ) (hu : ρ < (r:ℝ)+1)
    (hm : (M:ℝ)*hubMass ρ r=ρ-1) (hs : s < ceiling ρ r) :
    Admits ρ s := by
  have hr₂ : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hρ₂ : 2 ≤ ρ := by linarith
  let a := hubMass ρ r
  have ha : 0 < a := by dsimp [a,hubMass]; linarith
  have ha₁ : a ≤ 1 := by dsimp [a,hubMass]; linarith
  have hM : 0 < M := by
    by_contra h
    have hzero : M=0 := by omega
    simp only [hzero,Nat.cast_zero,zero_mul] at hm
    linarith
  have hplus : a*((M:ℝ)+1)=(r:ℝ) := by
    dsimp [a,hubMass] at *
    nlinarith
  have hrne : (r:ℝ)≠0 := by positivity
  have hce : ceiling ρ r*((M:ℝ)+1)=2+((r:ℝ)+1)*M := by
    change (ρ+a/(r:ℝ))*((M:ℝ)+1)=_
    calc
      (ρ+a/(r:ℝ))*((M:ℝ)+1)
          = ρ*((M:ℝ)+1)+(a*((M:ℝ)+1))/(r:ℝ) := by ring
      _ = ρ*((M:ℝ)+1)+1 := by rw [hplus,div_self hrne]
      _ = 2+((r:ℝ)+1)*M := by dsimp [hubMass] at hm; nlinarith
  let C := 2+((r:ℝ)+1)*M-s*((M:ℝ)+1)
  have hC : 0 < C := by
    have h := mul_lt_mul_of_pos_right hs (by positivity : 0 < (M:ℝ)+1)
    rw [hce] at h
    dsimp [C]
    linarith
  obtain ⟨u,hu'⟩ := exists_nat_gt (max 0 ((s-(r:ℝ))/C))
  have hu₀ : (0:ℝ)<u := lt_of_le_of_lt (le_max_left _ _) hu'
  have huNat : 0<u := by exact_mod_cast hu₀
  have huC : s-(r:ℝ)<(u:ℝ)*C := by
    apply (div_lt_iff₀ hC).mp
    exact lt_of_le_of_lt (le_max_right _ _) hu'
  have hx : ∃ P : Chain ρ 0 0, P.marked := marked_zero_chain hq hρ₂
  have hb : ∃ P : Chain ρ 0 (ρ-(r:ℝ)), P.marked := by
    apply marked_chain_of_affine hq hρ₂ 1 r (by linarith) (by linarith)
    simp
  have hstem : stemMass ρ 0 M r=0 := by
    dsimp [stemMass]
    linarith [hm]
  have hR : Nonempty (Recipe ρ u M r) := by
    apply recipe_exists hq hρ₂ huNat hM hr hx hb ⟨ha.le,ha₁⟩
    · rw [hstem]
      norm_num
    · rw [hstem]
      dsimp [hubMass]
      ring
  refine ⟨u,M,r,hR,?_⟩
  simp only [size,hubs,price,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
  dsimp [C] at huC
  nlinarith

end Density
