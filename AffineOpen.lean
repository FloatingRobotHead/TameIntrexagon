module
public import Stability

/-!
# Open control of all disjoint pairs and all fixed coordinates
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Topology Function
noncomputable section
variable {V X : Type} [Fintype V] {K : Tower.Complex V} [TopologicalSpace X] [T2Space X]

theorem separated_near {f : C(↥K.points,X)} (inj : Injective f) :
    ∃ U : Set C(↥K.points,X), IsOpen U ∧ f ∈ U ∧ ∀ g ∈ U,
      ∀ z ∈ separated K, g z.1 ≠ g z.2 := by
  letI : CompactSpace ↥K.points := isCompact_iff_compactSpace.mp K.compact
  let N := {p : C(↥K.points,X) × (↥K.points × ↥K.points) | p.1 p.2.1 ≠ p.1 p.2.2}
  have op : IsOpen N :=
    isOpen_ne_fun (continuous_eval.comp (continuous_fst.prodMk continuous_snd.fst))
      (continuous_eval.comp (continuous_fst.prodMk continuous_snd.snd))
  have sub : ({f} : Set C(↥K.points,X)) ×ˢ separated K ⊆ N := by
    rintro ⟨g,x,y⟩ ⟨hg,hs⟩ h
    change g = f at hg
    subst g
    exact separated_ne hs (inj h)
  obtain ⟨U,_,o,_,m,n,s⟩ := generalized_tube_lemma isCompact_singleton (compact_separated K) op sub
  exact ⟨U,o,m rfl,fun g hg z hz => s (show (g,z) ∈ _ from ⟨hg,n hz⟩)⟩

theorem stable {q : X → R3} (loc : IsLocallyInjective q)
    {f : C(↥K.points,X)} (inj : Injective f) :
    ∃ U : Set C(↥K.points,X), IsOpen U ∧ f ∈ U ∧ ∀ g ∈ U, ∀ p : V → R3,
      (∀ x, q (g x) = affine p x) → IsClosedEmbedding g := by
  letI : CompactSpace ↥K.points := isCompact_iff_compactSpace.mp K.compact
  obtain ⟨U,o,m,h⟩ := separated_near inj
  exact ⟨U,o,m,fun g hg p a => g.continuous.isClosedEmbedding
    (injective_of_separated loc g.continuous a (h g hg))⟩

def realization (K : Tower.Complex V) (p : V → R3) : C(↥K.points,R3) :=
  ⟨affine p,by unfold affine; exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_subtype_val).smul continuous_const⟩

theorem realization_cont (K : Tower.Complex V) : Continuous (realization K) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : (V → R3) × ↥K.points => ∑ i, z.2.val i • z.1 i)
  exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_snd.subtype_val).smul
    ((continuous_apply i).comp continuous_fst)

theorem realization_fixed {p r : V → R3} {W : Set V} (same : EqOn r p Wᶜ)
    (x : ↥K.points) (hx : ∀ i ∈ W, x.val i = 0) :
    realization K r x = realization K p x := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i ∈ W
  · simp only [hx i h,zero_smul]
  rw [same (show i ∈ Wᶜ from h)]

theorem general_near (W : Set V) (p : V → R3)
    {N : Set C(↥K.points,R3)} (op : IsOpen N) (mem : realization K p ∈ N) :
    ∃ r : V → R3, Generic W r ∧ realization K r ∈ N ∧ EqOn r p Wᶜ ∧
      ∀ x : ↥K.points, (∀ i ∈ W, x.val i = 0) → realization K r x = realization K p x := by
  obtain ⟨r,m,h,g⟩ := simultaneous W (op.preimage (realization_cont K)) (p := p) mem
  exact ⟨r,g,m,h,realization_fixed h⟩

end
end WeakSakuma.Position
end
