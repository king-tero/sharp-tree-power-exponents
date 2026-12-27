import FromLeft.Chain

/-! Near r from the left a fixed tree with r-1 private roots at each
position has small positive total weight. A final path fills the deficit. -/
noncomputable section
namespace FromLeft
open Density BalancedTreePowers
abbrev Arms (g c : ℕ) := (Fin 1 × Fin c) ⊕ Hub 1 g
abbrev Position (g c : ℕ) := Bool × (Unit ⊕ Arms g c)
def massFactor (g c : ℕ) := 1 + Fintype.card (Arms g c)

structure Plan (ρ : ℝ) (g r c : ℕ) where
  hρ : 1 < ρ
  hr : 0 < r
  δ : ℝ
  x : ℝ
  hd : 0 < δ ∧ δ < 1
  hx : 0 < x ∧ x < 1
  outer : (r:ℝ) + (1-δ) = ρ
  center : (r:ℝ) + (1-x) + Fintype.card (Arms g c)*δ = ρ
  tail : Chain ρ 0 (1-2*x)
  proper : ∀ j : Fin tail.len, 0 < tail.load (j.val+1) ∧ tail.load (j.val+1) < 1

theorem plans (g r c : ℕ) (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ρ : ℝ, RationalDensity ρ → (r:ℝ)+1-ε < ρ →
        ρ < (r:ℝ)+1 → Nonempty (Plan ρ g r c) := by
  let m := massFactor g c
  have hm : (m:ℝ) = 1 + (Fintype.card (Arms g c):ℝ) := by simp [m,massFactor]
  have hm₁ : (1:ℝ) ≤ m := by rw [hm]; exact le_add_of_nonneg_right (by positivity)
  have hm₀ : (0:ℝ) < m := by linarith
  refine ⟨1/(2*m),by positivity,?_⟩
  intro ρ hq hl hu
  obtain ⟨p,b,hb,hpb,he⟩ := Endpoint.reduced hq
  let δ := (r:ℝ)+1-ρ
  let x := (m:ℝ)*δ
  have hd : 0 < δ := sub_pos.mpr hu
  have hx : 0 < x := mul_pos hm₀ hd
  have hsmall : 2*x < 1 := by
    have ht : δ < 1/(2*m) := by dsimp [δ];linarith only [hl]
    unfold x
    linarith only [(lt_div_iff₀ (by positivity : (0:ℝ) < 2*m)).mp ht]
  have hd' : δ ≤ x := le_mul_of_one_le_left hd.le hm₁
  have hr₁ : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hρ : 1 < ρ := by dsimp [δ] at hd';linarith
  have hg : Grid b δ := ((Grid.nat b r).add (Grid.one b)).sub ⟨p,by simpa using he⟩
  have hgx := Endpoint.mul_grid m hg
  have hgt : Grid b (1-2*x) := by
    have h2 := Endpoint.mul_grid 2 hgx
    norm_num at h2
    exact (Grid.one b).sub h2
  obtain ⟨C,hC⟩ := chain_exists hρ hb hpb he hgt (by linarith) (by linarith)
  refine ⟨⟨hρ,hr,δ,x,⟨hd,by linarith⟩,⟨hx,by linarith⟩,?_,?_,C,hC⟩⟩
  · unfold δ; ring
  · unfold x
    rw [hm]
    unfold δ
    ring

end FromLeft
