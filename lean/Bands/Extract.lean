import Bands.Constraints

noncomputable section
namespace Bands
open BalancedTreePowers
open scoped Classical
variable {c k N : ℕ}
variable {V : Type} [Fintype V] [DecidableEq V] {T : RootedTree V}
variable {B : Pattern}

namespace Fragment
variable (F : Fragment T B c) (b : Bool)

def near : B.Near c k → T.TreePowerVertex k
  | .inl a => .inl ⟨F.root b a,F.rooted b a⟩
  | .inr (x,j) => .inr (j,⟨F.base b x.val,F.interior b _⟩)

def far (p : B.Far k) : T.TreePowerVertex k :=
  .inr (p.2,⟨F.base b p.1.val,F.interior b _⟩)

lemma near_inj : Function.Injective (F.near (k:=k) b) := by
  rintro (a|⟨x,j⟩) (a'|⟨x',j'⟩) h
  · exact congrArg Sum.inl (F.root_inj b (congrArg Subtype.val (Sum.inl.inj h)))
  · cases h
  · cases h
  · have he := Sum.inr.inj h
    have hx : x = x' := Subtype.ext (F.base_inj b (congrArg (fun p => p.2.val) he))
    exact congrArg Sum.inr (Prod.ext hx (congrArg Prod.fst he))

lemma far_inj : Function.Injective (F.far (k:=k) b) := by
  rintro ⟨y,j⟩ ⟨y',j'⟩ h
  have he := Sum.inr.inj h
  have hy : y = y' := Subtype.ext (F.base_inj b (congrArg (fun p => p.2.val) he))
  exact Prod.ext hy (congrArg Prod.fst he)

lemma common_power (x : B.X) (a : Fin c) (j : Fin k) :
    ∃ w, (T.treePowerGraph k).Adj (F.near b (.inl (.inl (x,a)))) w ∧
      (T.treePowerGraph k).Adj (F.near b (.inr (x,j))) w := by
  obtain ⟨w,hw,hr,hb⟩ := F.arm b x a
  exact ⟨.inr (j,⟨w,hw⟩),hr,rfl,hb⟩

lemma adj_leaf (y : B.Y) (a : Fin (B.arity y)) (j : Fin k) :
    (T.treePowerGraph k).Adj (F.near b (.inl (.inr ⟨y,a⟩))) (F.far b (y,j)) :=
  F.leaf b y a

lemma adj_nbr (y : B.Y) (x : ↥(B.nbr y)) (j : Fin k) :
    (T.treePowerGraph k).Adj (F.near b (.inr (x.val,j))) (F.far b (y,j)) := by
  have h := (Finset.mem_filter.mp x.property).2
  rcases h with ⟨hx,hp⟩ | ⟨hy,hp⟩
  · exact ⟨rfl, by simpa only [hp] using F.edge b x.val.val hx⟩
  · exact ⟨rfl, by simpa only [hp] using (F.edge b y.val hy).symm⟩

lemma far_eq (y : B.Y) (j : Fin k) :
    F.far b (y,j) = T.copyHom k j (F.base b y.val) := by
  simp [RootedTree.copyHom, T.mem_interior_iff.mp (F.interior b y.val), far]

lemma near_eq (x : B.X) (j : Fin k) :
    F.near b (.inr (x,j)) = T.copyHom k j (F.base b x.val) := by
  simp [RootedTree.copyHom, T.mem_interior_iff.mp (F.interior b x.val), near]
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

private lemma orientation (F : Fragment T B c) (j : Fin k)
    {E : Fin N → Fin N → Prop} (f : T.treePowerGraph k →g BC.host E) :
    ∃ b : Bool, colour (f (F.far b (B.y₀,j))) = true := by
  have h := F.opposite (fun v => colour (f (T.copyHom k j v)))
    (fun _ _ e => different (f.map_rel' ((T.copyHom k j).map_rel' e)))
  have hn : colour (f (F.far false (B.y₀,j))) ≠ colour (f (F.far true (B.y₀,j))) := by
    rw [F.far_eq,F.far_eq]
    exact h
  by_cases h₀ : colour (f (F.far false (B.y₀,j))) = true
  · exact ⟨false,h₀⟩
  · refine ⟨true,?_⟩
    cases h₁ : colour (f (F.far true (B.y₀,j))) <;> simp_all

theorem appears_of_copy (F : Fragment T B c) (hr : 0 < B.arity B.y₀) (hk : 0 < k)
    (E : Fin N → Fin N → Prop)
    (h : HasCopy (BC.host E) (T.treePowerGraph k)) : appears B c k E := by
  obtain ⟨f,hf⟩ := h
  let j₀ : Fin k := ⟨0,hk⟩
  let a₀ : Fin (B.arity B.y₀) := ⟨0,hr⟩
  obtain ⟨b,hb⟩ := orientation F j₀ f
  have hb' := is_left (f.map_rel' (F.adj_leaf b B.y₀ a₀ j₀)) hb
  have hmain (j : Fin k) : colour (f (F.far b (B.y₀,j))) = true :=
    is_right (f.map_rel' (F.adj_leaf b B.y₀ a₀ j)) hb'
  have hkind (j : Fin k) (v : B.V) :
      colour (f (T.copyHom k j (F.base b v))) = B.kind v := by
    induction n : B.height v using Nat.strong_induction_on generalizing v with
    | h n ih =>
      by_cases hv : v=B.top
      · subst v
        have hh := hmain j
        rw [F.far_eq] at hh
        simpa only [B.kind_top] using hh
      · have hs := B.step v hv
        have hp := ih (B.height (B.parent v)) (by omega) (B.parent v) rfl
        have he : colour (f (T.copyHom k j (F.base b v))) ≠
            colour (f (T.copyHom k j (F.base b (B.parent v)))) :=
          different (f.map_rel' ((T.copyHom k j).map_rel' (F.edge b v hv)))
        rw [hp] at he
        have ha := B.alternate v hv
        cases hc : colour (f (T.copyHom k j (F.base b v))) <;>
          cases hvk : B.kind v <;> cases hpk : B.kind (B.parent v) <;> simp_all
  have hX (x : B.X) (j : Fin k) : colour (f (F.near b (.inr (x,j)))) = false := by
    rw [F.near_eq]
    exact (hkind j x.val).trans x.property
  have hY (p : B.Far k) : colour (f (F.far b p)) = true := by
    rcases p with ⟨y,j⟩
    rw [F.far_eq]
    exact (hkind j y.val).trans y.property
  have hN (a : B.Near c k) : colour (f (F.near b a)) = false := by
    rcases a with (⟨x,a⟩|⟨y,a⟩)|⟨x,j⟩
    · obtain ⟨w,hw,hw'⟩ := F.common_power b x a j₀
      exact is_left (f.map_rel' hw) (is_right (f.map_rel' hw') (hX x j₀))
    · exact is_left (f.map_rel' (F.adj_leaf b y a j₀)) (hY (y,j₀))
    · exact hX x j
  have hn (a : B.Near c k) : ∃ n, f (F.near b a)=Sum.inl n := by
    have he := hN a
    cases e : f (F.near b a) with
    | inl n => exact ⟨n,rfl⟩
    | inr n => simp [e,colour] at he
  choose n hn using hn
  have hg (p : B.Far k) : ∃ v, f (F.far b p)=Sum.inr v := by
    have he := hY p
    cases e : f (F.far b p) with
    | inr v => exact ⟨v,rfl⟩
    | inl v => simp [e,colour] at he
  choose y hy using hg
  refine ⟨(n,y),?_,?_,?_,?_⟩
  · intro a z e
    apply F.near_inj b
    apply hf
    rw [hn a,hn z]
    exact congrArg Sum.inl e
  · intro p p' e
    apply F.far_inj b
    apply hf
    rw [hy p,hy p']
    exact congrArg Sum.inr e
  · intro x a j
    obtain ⟨w,ew,ew'⟩ := F.common_power b x a j
    have hw : (BC.host E).Adj (f (F.near b (.inl (.inl (x,a))))) (f w) := f.map_rel' ew
    have hw' : (BC.host E).Adj (f (F.near b (.inr (x,j)))) (f w) := f.map_rel' ew'
    rw [hn (.inl (.inl (x,a)))] at hw
    rw [hn (.inr (x,j))] at hw'
    cases e : f w with
    | inl z => rw [e] at hw; exact False.elim hw
    | inr z => rw [e] at hw hw'; exact ⟨z,hw,hw'⟩
  · have edge (a : B.Near c k) (p : B.Far k)
        (e : (T.treePowerGraph k).Adj (F.near b a) (F.far b p)) : E (n a) (y p) := by
      have he : (BC.host E).Adj (f (F.near b a)) (f (F.far b p)) := f.map_rel' e
      rw [hn a,hy p] at he
      exact he
    intro p a
    rcases p with ⟨v,j⟩
    cases a with
    | inl a => exact edge _ _ (F.adj_leaf b v a j)
    | inr x => exact edge _ _ (F.adj_nbr b v x j)

end Bands
