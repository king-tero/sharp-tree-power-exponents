import Endpoint.Basic
import StrictDensity.Balance

/-! At densities just above an integer we use positive arm weights.
The two central vertices are adjacent and one carries a correcting path. -/
noncomputable section
namespace Endpoint
open Density

structure Plan (ρ : ℝ) (u r c : ℕ) where
  hr : 2 ≤ r
  hρ : 2 ≤ ρ
  h : ℝ
  x : ℝ
  y : ℝ
  z : ℝ
  outer_range : 0 < h ∧ h < 1
  stem_range : 0 < x ∧ x < 1
  mid_range : 0 < y ∧ y < 1
  outer_eq : (r:ℝ)+(1-h)=ρ
  stem_eq : 1-x+((r-1:ℕ):ℝ)*h+(c:ℝ)*z=ρ
  mid_eq : ((r-1:ℕ):ℝ)+(1-y)+(u:ℝ)*x=ρ
  fan : Chain ρ 0 z
  fan_mark : fan.marked
  fan_range : ∀ j : Fin fan.len, 0 < fan.load (j.val+1) ∧ fan.load (j.val+1) < 1
  back : Chain ρ 0 (1-2*y)
  back_range : ∀ j : Fin back.len, 0 < back.load (j.val+1) ∧ back.load (j.val+1) < 1

lemma mul_grid {b : ℕ} {x : ℝ} (n : ℕ) (h : Grid b x) : Grid b ((n:ℝ)*x) := by
  obtain ⟨z,hz⟩ := h
  refine ⟨(n:ℤ)*z,?_⟩
  rw [mul_left_comm,hz,Int.cast_mul,Int.cast_natCast]

variable {ρ : ℝ} {p b u r c : ℕ}

theorem plans (hu : 2 ≤ u) (hr : 2 ≤ r) (hc : 0 < c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {ρ : ℝ} {p b : ℕ}, 0 < b → Nat.Coprime p b →
      (b:ℝ)*ρ = p → (r:ℝ) < ρ → ρ < (r:ℝ)+ε → Nonempty (Plan ρ u r c) := by
  have hu' : (2:ℝ) ≤ u := by exact_mod_cast hu
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hc' : (1:ℝ) ≤ c := by exact_mod_cast hc
  let M := 2*(u:ℝ)*c*(r+1)
  have hM : 0 < M := by unfold M; positivity
  refine ⟨1/M,by positivity,?_⟩
  intro ρ p b hb hpb hρ hl hh
  let θ := ρ-r
  let z := ((r:ℝ)+1)*θ
  let x := c*z-(r:ℝ)*θ
  let y := u*x-θ
  have ht : 0 < θ := sub_pos.mpr hl
  have hz : 0 < z := by unfold z; positivity
  have hc₀ : z ≤ c*z := by simpa using mul_le_mul_of_nonneg_right hc' hz.le
  have hx : θ ≤ x := by dsimp only [x,z] at *; linarith
  have hx₀ : 0 < x := ht.trans_le hx
  have hy : x ≤ y := by
    dsimp only [y]
    linarith [mul_le_mul_of_nonneg_right hu' hx₀.le]
  have hsmall : 2*(u:ℝ)*(c*z) < 1 := by
    have h := (lt_div_iff₀ hM).mp (show θ < 1/M by dsimp [θ]; linarith)
    dsimp only [M] at h
    dsimp only [z]
    linarith
  have hy₀ : 0 < y := hx₀.trans_le hy
  have hy₁ : 0 < 1-2*y := by
    have hx' : x ≤ c*z := sub_le_self _ (by positivity)
    dsimp only [y]
    linarith [mul_le_mul_of_nonneg_left hx' (by positivity : (0:ℝ) ≤ u)]
  have hz₁ : z < 1 := by
    linarith [mul_le_mul_of_nonneg_right hu' (hz.le.trans hc₀)]
  have hθ : Grid b θ := by
    have hp : Grid b ρ := ⟨p,by simpa using hρ⟩
    exact hp.sub (Grid.nat b r)
  have hz' : Grid b z := by
    unfold z; rw [add_mul,one_mul]
    exact (mul_grid r hθ).add hθ
  have gx : Grid b x := (mul_grid c hz').sub (mul_grid r hθ)
  have gy : Grid b (1-2*y) := by
    have h2 := mul_grid 2 ((mul_grid u gx).sub hθ)
    norm_num at h2
    exact (Grid.one b).sub h2
  have hρ₂ : 2 ≤ ρ := by linarith
  obtain ⟨A,hA,hA'⟩ := grid_chain hρ₂ hb hpb hρ hz hz₁ hz'
  obtain ⟨C,_,hC⟩ := grid_chain hρ₂ hb hpb hρ hy₁ (by linarith) gy
  have hpred : ((r-1:ℕ):ℝ) = r-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one]
  refine ⟨⟨hr,hρ₂,1-θ,x,y,z,⟨by linarith,by linarith⟩,⟨hx₀,by linarith⟩,
    ⟨hy₀,by linarith⟩,?_,?_,?_,A,hA,hA',C,hC⟩⟩
  · unfold θ; ring
  · rw [hpred]; unfold x θ; ring
  · rw [hpred]; unfold y θ; ring

end Endpoint
