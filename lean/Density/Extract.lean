import Density.Fragment

/-! A shared central leaf fixes the orientation across all copies. -/
noncomputable section
namespace Density
open BalancedTreePowers
open scoped Classical
variable {u g r c k N : ℕ}

def centralInputs (j : Fin k) : Fin r ⊕ Fin u → Near u g r c k
  | .inl a => .inl (.inr (mainHub, a))
  | .inr i => .inr (i,j)

def sideInputs (i : Fin u) (l : Fin g) (j : Fin k) : Fin r ⊕ Unit → Near u g r c k
  | .inl a => .inl (.inr (privateHub i l, a))
  | .inr _ => .inr (i,j)

lemma central_inj (j : Fin k) :
    Function.Injective (centralInputs (r:=r) (g:=g) (u:=u) (c:=c) j) := by
  rintro (a|i) (b|l) h <;> simp [centralInputs] at h ⊢ <;> exact h

lemma side_inj (i : Fin u) (l : Fin g) (j : Fin k) :
    Function.Injective (sideInputs (r:=r) (c:=c) i l j) := by
  rintro (a|_) (b|_) h <;> simp [sideInputs] at h ⊢
  exact h

def requireHub {Z : Type} (E : Fin N → Z → Prop) (f : Near u g r c k → Fin N)
    (p : Far u g k) (z : Z) : Prop :=
  match p.1 with
  | .inl _ => ∀ a, E (f (centralInputs p.2 a)) z
  | .inr (i,l) => ∀ a, E (f (sideInputs i l p.2 a)) z

abbrev Placement (u g r c k N : ℕ) :=
  (Near u g r c k → Fin N) × (Far u g k → Fin N)

def appears (u g r c k : ℕ) (E : Fin N → Fin N → Prop) : Prop :=
  ∃ a : Placement u g r c k N, Function.Injective a.1 ∧ Function.Injective a.2 ∧
    (∀ (i : Fin u) (j : Fin c) (l : Fin k), ∃ w,
      E (a.1 (.inl (.inl (i,j)))) w ∧ E (a.1 (.inr (i,l))) w) ∧
    ∀ p, requireHub E a.1 p (a.2 p)

variable {V : Type} [Fintype V] [DecidableEq V] {T : RootedTree V}
namespace Fragment
variable (F : Fragment T u g r c) (b : Bool)

def near : Near u g r c k → T.TreePowerVertex k
  | .inl a => .inl ⟨F.root b a,F.rooted b a⟩
  | .inr (i,j) => .inr (j,⟨F.base b (.inl i), F.interior b _⟩)

def far (p : Far u g k) : T.TreePowerVertex k :=
  .inr (p.2,⟨F.base b (.inr p.1), F.interior b _⟩)

lemma near_inj : Function.Injective (F.near (k:=k) b) := by
  rintro (a|⟨i,j⟩) (a'|⟨i',j'⟩) h
  · exact congrArg Sum.inl (F.root_inj b (congrArg Subtype.val (Sum.inl.inj h)))
  · cases h
  · cases h
  · have he := Sum.inr.inj h
    have hi : i = i' := Sum.inl.inj (F.base_inj b (congrArg (fun x => x.2.val) he))
    exact congrArg Sum.inr (Prod.ext hi (congrArg Prod.fst he))

lemma far_inj : Function.Injective (F.far (k:=k) b) := by
  rintro ⟨i,j⟩ ⟨i',j'⟩ h
  have he := Sum.inr.inj h
  have hi : i = i' := Sum.inr.inj (F.base_inj b (congrArg (fun x => x.2.val) he))
  exact Prod.ext hi (congrArg Prod.fst he)


lemma common_power (i : Fin u) (j : Fin c) (l : Fin k) :
    ∃ w, (T.treePowerGraph k).Adj (F.near b (.inl (.inl (i,j)))) w ∧
      (T.treePowerGraph k).Adj (F.near b (.inr (i,l))) w := by
  obtain ⟨w,hw,hr,hb⟩ := F.arm b i j
  exact ⟨.inr (l,⟨w,hw⟩),hr,rfl,hb⟩

lemma adj_leaf (y : Hub u g) (a : Fin r) (j : Fin k) :
    (T.treePowerGraph k).Adj (F.near b (.inl (.inr (y,a)))) (F.far b (y,j)) :=
  F.leaf b y a

lemma adj_central (i : Fin u) (j : Fin k) :
    (T.treePowerGraph k).Adj (F.near b (.inr (i,j))) (F.far b (mainHub,j)) :=
  ⟨rfl,F.central b i⟩

lemma adj_outer (i : Fin u) (l : Fin g) (j : Fin k) :
    (T.treePowerGraph k).Adj (F.near b (.inr (i,j))) (F.far b (privateHub i l,j)) :=
  ⟨rfl,F.outer b i l⟩

lemma far_eq (y : Hub u g) (j : Fin k) :
    F.far b (y,j) = T.copyHom k j (F.base b (.inr y)) := by
  simp [RootedTree.copyHom, T.mem_interior_iff.mp (F.interior b (.inr y)), far]
end Fragment

private def colour : Fin N ⊕ Fin N → Bool
  | .inl _ => false
  | .inr _ => true
private lemma different {E : Fin N → Fin N → Prop} {x y : Fin N ⊕ Fin N}
    (h : (BC.host E).Adj x y) : colour x ≠ colour y := by
  cases x <;> cases y <;> simp_all [BC.host, colour]

private lemma is_left {E : Fin N → Fin N → Prop} {x y : Fin N ⊕ Fin N}
    (h : (BC.host E).Adj x y) (hy : colour y = true) : colour x = false := by
  have := different h
  cases hx : colour x <;> simp_all

private lemma is_right {E : Fin N → Fin N → Prop} {x y : Fin N ⊕ Fin N}
    (h : (BC.host E).Adj x y) (hx : colour x = false) : colour y = true := by
  have := different h
  cases hy : colour y <;> simp_all

private lemma orientation (F : Fragment T u g r c) (j : Fin k)
    {E : Fin N → Fin N → Prop} (f : T.treePowerGraph k →g BC.host E) :
    ∃ b : Bool, colour (f (F.far b (mainHub,j))) = true := by
  have h := F.opposite (fun v => colour (f (T.copyHom k j v)))
    (fun _ _ e => different (f.map_rel' ((T.copyHom k j).map_rel' e)))
  simp only [← F.far_eq] at h
  by_cases h₀ : colour (f (F.far false (mainHub,j))) = true
  · exact ⟨false,h₀⟩
  · refine ⟨true,?_⟩
    cases h₁ : colour (f (F.far true (mainHub,j))) <;> simp_all


lemma appears_of_copy (F : Fragment T u g r c) (hr : 0 < r) (hk : 0 < k)
    (E : Fin N → Fin N → Prop)
    (h : HasCopy (BC.host E) (T.treePowerGraph k)) : appears u g r c k E := by
  obtain ⟨f,hf⟩ := h
  let j₀ : Fin k := ⟨0,hk⟩
  let a₀ : Fin r := ⟨0,hr⟩
  obtain ⟨b,hb⟩ := orientation F j₀ f
  have hb' := is_left (f.map_rel' (F.adj_leaf b mainHub a₀ j₀)) hb
  have hmain (j : Fin k) : colour (f (F.far b (mainHub,j))) = true :=
    is_right (f.map_rel' (F.adj_leaf b mainHub a₀ j)) hb'
  have hX (i : Fin u) (j : Fin k) : colour (f (F.near b (.inr (i,j)))) = false :=
    is_left (f.map_rel' (F.adj_central b i j)) (hmain j)
  have hY (p : Far u g k) : colour (f (F.far b p)) = true := by
    rcases p with ⟨(_|⟨i,l⟩),j⟩
    · exact hmain j
    · exact is_right (f.map_rel' (F.adj_outer b i l j)) (hX i j)
  have hN (a : Near u g r c k) : colour (f (F.near b a)) = false := by
    rcases a with (⟨i,t⟩|⟨y,l⟩)|⟨i,j⟩
    · obtain ⟨w,hw,hw'⟩ := F.common_power b i t j₀
      exact is_left (f.map_rel' hw) (is_right (f.map_rel' hw') (hX i j₀))
    · exact is_left (f.map_rel' (F.adj_leaf b y l j₀)) (hY (y,j₀))
    · exact hX i j

  have hn (a : Near u g r c k) : ∃ n, f (F.near b a) = Sum.inl n := by
    have he := hN a
    cases e : f (F.near b a) with
    | inl n => exact ⟨n,rfl⟩
    | inr n => simp [e, colour] at he
  choose n hn using hn
  have hg (p : Far u g k) : ∃ v, f (F.far b p) = Sum.inr v := by
    have he := hY p
    cases e : f (F.far b p) with
    | inr v => exact ⟨v,rfl⟩
    | inl v => simp [e, colour] at he
  choose y hy using hg
  refine ⟨(n,y),?_,?_,?_,?_⟩
  · intro a z e
    apply F.near_inj b
    apply hf
    rw [hn a, hn z]
    exact congrArg Sum.inl e
  · intro p p' e
    apply F.far_inj b
    apply hf
    rw [hy p, hy p']
    exact congrArg Sum.inr e
  · intro i t j
    obtain ⟨w,ew,ew'⟩ := F.common_power b i t j
    have hw : (BC.host E).Adj (f (F.near b (.inl (.inl (i,t))))) (f w) := f.map_rel' ew
    have hw' : (BC.host E).Adj (f (F.near b (.inr (i,j)))) (f w) := f.map_rel' ew'
    rw [hn (.inl (.inl (i,t)))] at hw
    rw [hn (.inr (i,j))] at hw'
    cases e : f w with
    | inl z =>
      rw [e] at hw
      exact False.elim hw
    | inr z =>
      rw [e] at hw hw'
      exact ⟨z,hw,hw'⟩

  · have edge (a : Near u g r c k) (p : Far u g k)
        (e : (T.treePowerGraph k).Adj (F.near b a) (F.far b p)) : E (n a) (y p) := by
      have he : (BC.host E).Adj (f (F.near b a)) (f (F.far b p)) := f.map_rel' e
      rw [hn a, hy p] at he
      exact he
    rintro ⟨(_|⟨i,l⟩),j⟩
    · rintro (a|i)
      · exact edge _ _ (F.adj_leaf b mainHub a j)
      · exact edge _ _ (F.adj_central b i j)
    · rintro (a|_)
      · exact edge _ _ (F.adj_leaf b (privateHub i l) a j)
      · exact edge _ _ (F.adj_outer b i l j)

end Density
