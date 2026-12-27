import Density.Scope
import Mathlib.Algebra.Order.Floor.Ring

noncomputable section
namespace Density

private def pathLoad (ρ : ℝ) (n : ℕ) : ℝ := Int.fract (-(n : ℝ) * ρ)

private def pathRootInt (ρ : ℝ) (n : ℕ) : ℤ :=
  ⌊-(n : ℝ) * ρ⌋ - ⌊-((n + 1 : ℕ) : ℝ) * ρ⌋ - 1

private theorem pathRootInt_pos {ρ : ℝ} (hl : 2 ≤ ρ) (n : ℕ) :
    0 < pathRootInt ρ n := by
  have h₁ := Int.fract_nonneg (-((n + 1 : ℕ) : ℝ) * ρ)
  have h₂ := Int.fract_lt_one (-(n : ℝ) * ρ)
  have hk : (0 : ℝ) < (pathRootInt ρ n : ℝ) := by
    dsimp [pathRootInt]
    push_cast
    simp only [Int.fract] at h₁ h₂
    push_cast at h₁
    nlinarith
  exact_mod_cast hk

private theorem path_step {ρ : ℝ} (hl : 2 ≤ ρ) (n : ℕ) :
    pathLoad ρ (n+1) = pathLoad ρ n +
      (1 + ((pathRootInt ρ n).toNat : ℝ) - ρ) := by
  have hk := Int.toNat_of_nonneg (le_of_lt (pathRootInt_pos hl n))
  have hkr : ((pathRootInt ρ n).toNat : ℝ) = (pathRootInt ρ n : ℝ) := by
    exact_mod_cast hk
  rw [hkr]
  simp only [pathLoad, pathRootInt, Int.fract]
  push_cast
  ring

private def fractionalChain {ρ t : ℝ} (hl : 2 ≤ ρ) (N : ℕ) (hN : 0 < N)
    (ht : pathLoad ρ N = t) : Chain ρ 0 t where
  len := N
  pos := hN
  roots j := (pathRootInt ρ j.val).toNat
  load := pathLoad ρ
  start := by simp [pathLoad]
  finish := ht
  range j _ := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  step j := path_step hl j.val

private theorem fractionalChain_marked {ρ t : ℝ} (hl : 2 ≤ ρ) (N : ℕ) (hN : 0 < N)
    (ht : pathLoad ρ N = t) : (fractionalChain hl N hN ht).marked := by
  intro i
  have hp := pathRootInt_pos hl i.val
  change 0 < (pathRootInt ρ i.val).toNat
  omega

theorem marked_chain_of_integral {ρ t : ℝ} (hl : 2 ≤ ρ)
    (N : ℕ) (hN : 0 < N) (ht₀ : 0 ≤ t) (ht₁ : t < 1)
    (J : ℤ) (hJ : (N : ℝ) * ρ + t = (J : ℝ)) :
    ∃ P : Chain ρ 0 t, P.marked := by
  have ht : pathLoad ρ N = t := by
    apply Int.fract_eq_iff.mpr
    refine ⟨ht₀,ht₁,-J,?_⟩
    push_cast
    linarith
  exact ⟨fractionalChain hl N hN ht, fractionalChain_marked hl N hN ht⟩

theorem strict_chain_of_integral {ρ t : ℝ} (hl : 2 ≤ ρ)
    (N : ℕ) (hN : 0 < N) (ht₀ : 0 < t) (ht₁ : t < 1)
    (J : ℤ) (hJ : (N : ℝ) * ρ + t = (J : ℝ))
    (hp : ∀ n : ℕ, 0 < n → n ≤ N → ∀ z : ℤ, (n:ℝ) * ρ ≠ (z:ℝ)) :
    ∃ P : Chain ρ 0 t, P.marked ∧
      ∀ j : Fin P.len, 0 < P.load (j.val+1) ∧ P.load (j.val+1) < 1 := by
  have ht : pathLoad ρ N = t := by
    apply Int.fract_eq_iff.mpr
    refine ⟨ht₀.le,ht₁,-J,?_⟩
    push_cast
    linarith
  refine ⟨fractionalChain hl N hN ht, fractionalChain_marked hl N hN ht,?_⟩
  intro j
  change 0 < pathLoad ρ (j.val+1) ∧ pathLoad ρ (j.val+1) < 1
  refine ⟨lt_of_le_of_ne (Int.fract_nonneg _) ?_,Int.fract_lt_one _⟩
  intro e
  obtain ⟨z,hz⟩ := Int.fract_eq_zero_iff.mp e.symm
  apply hp (j.val+1) (Nat.succ_pos _) (Nat.succ_le_of_lt j.isLt) (-z)
  push_cast at hz ⊢
  linarith

theorem marked_chain_of_affine {ρ t : ℝ} (hq : RationalDensity ρ)
    (hl : 2 ≤ ρ) (n k : ℕ) (ht₀ : 0 ≤ t) (ht₁ : t < 1)
    (ht : t = (n : ℝ) * ρ - k) : ∃ P : Chain ρ 0 t, P.marked := by
  obtain ⟨p,d,hd,hρ⟩ := hq
  let N := n*(d-1)+d
  have hN : 0 < N := by dsimp [N]; omega
  have hd' : d-1+1=d := by omega
  have hsum : N+n=(n+1)*d := by
    dsimp [N]
    have h := congrArg (fun a : ℕ => n*a) hd'
    nlinarith
  have hsumr : (N : ℝ)+(n : ℝ)=((n+1 : ℕ) : ℝ)*(d : ℝ) := by
    exact_mod_cast hsum
  have hdne : (d : ℝ) ≠ 0 := by positivity
  have hp : (d : ℝ)*ρ=(p : ℝ) := by rw [hρ]; field_simp
  apply marked_chain_of_integral hl N hN ht₀ ht₁
    (((n+1)*p : ℕ) - (k : ℤ))
  push_cast
  calc
    (N : ℝ)*ρ+t = ((N : ℝ)+(n : ℝ))*ρ-k := by rw [ht]; ring
    _ = (((n+1 : ℕ) : ℝ)*(d : ℝ))*ρ-k := by rw [hsumr]
    _ = ((n : ℝ)+1)*p-k := by rw [mul_assoc,hp]; push_cast; rfl

theorem marked_zero_chain {ρ : ℝ} (hq : RationalDensity ρ) (hl : 2 ≤ ρ) :
    ∃ P : Chain ρ 0 0, P.marked :=
  marked_chain_of_affine hq hl 0 0 (by norm_num) (by norm_num) (by simp)

private def connectorOfZero {ρ : ℝ} (P : Chain ρ 0 0) (hm : P.marked) :
    Chain ρ 1 0 where
  len := P.len
  pos := P.pos
  roots i := if i.val=0 then P.roots i - 1 else P.roots i
  load n := if n=0 then 1 else P.load n
  start := by simp
  finish := by simp [Nat.ne_of_gt P.pos,P.finish]
  range j hj := by
    by_cases h : j=0
    · simp [h]
    · simpa [h] using P.range j hj
  step j := by
    have hsucc : j.val+1≠0 := by omega
    by_cases hj : j.val=0
    · simp only [hj,ite_true,ite_false,Nat.zero_add,one_ne_zero]
      have h := P.step j
      rw [hj,P.start] at h
      have hmj : 1 ≤ P.roots j := hm j
      rw [Nat.cast_sub hmj]
      push_cast
      linarith
    · simpa [hsucc,hj] using P.step j

theorem even_connector {ρ : ℝ} (hq : RationalDensity ρ) (hl : 2 ≤ ρ) :
    ∃ P : Chain ρ 1 0, Even P.len := by
  obtain ⟨p,d,hd,hρ⟩ := hq
  have hN : 0 < 2*d := by omega
  have hInt : ((2*d : ℕ) : ℝ)*ρ+0 = ((2*p : ℕ) : ℝ) := by
    rw [hρ]
    push_cast
    have hdne : (d : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have ht : pathLoad ρ (2*d) = 0 := by
    apply Int.fract_eq_iff.mpr
    refine ⟨by norm_num,by norm_num,-(2*p : ℤ),?_⟩
    push_cast
    push_cast at hInt
    linarith
  let Q : Chain ρ 0 0 := fractionalChain hl (2*d) hN ht
  have hQ : Q.marked := fractionalChain_marked hl (2*d) hN ht
  refine ⟨connectorOfZero Q hQ,?_⟩
  change Even Q.len
  have hlen : Q.len=2*d := rfl
  rw [hlen]
  exact ⟨d,by omega⟩

end Density
