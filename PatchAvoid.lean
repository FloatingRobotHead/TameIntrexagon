module
public import RawChart
public import BandOpen

/-!
# Excluding other parts of the source from a crossing chart

The open parts of the two source bands contain both preimages of each
central point. The image of their compact complement can therefore be
removed from the target without losing any point of the middle curve.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology

theorem CrossingPatch.avoid {X : Type*} [TopologicalSpace X] [T2Space X]
    {f : StandardDisk → X} {γ η : T → StandardDisk}
    (P : CrossingPatch f γ η) (c : Continuous f) (two : AtMostTwo f)
    (sep : Disjoint (range γ) (range η)) :
    ∃ V : Set X, IsOpen V ∧ range (f ∘ γ) ⊆ V ∧
      ∀ s u v, P.j (s,u,v) ∈ V → P.j (s,u,v) ∈ range f →
        u = halfLevel ∨ v = halfLevel := by
  let D := {p : T × I | 0 < p.2 ∧ p.2 < 1}
  let U := P.A '' D ∪ P.B '' D
  have op : IsOpen U := (band_open P.ea).union (band_open P.eb)
  have closed : IsClosed (f '' Uᶜ) := (op.isClosed_compl.isCompact.image c).isClosed
  refine ⟨(f '' Uᶜ)ᶜ,closed.isOpen_compl,?_,?_⟩
  · rintro _ ⟨s,rfl⟩ ⟨z,hz,eq⟩
    have hγ :
      γ s ∈ range (fun t => P.A (t,halfLevel)) := by rw [P.centerA]; exact mem_range_self s
    obtain ⟨t,ht⟩ := hγ
    change P.A (t,halfLevel) = γ s at ht
    change f z = f (γ s) at eq
    rw [← ht] at eq
    have neq : P.A (t,halfLevel) ≠ P.B (t,halfLevel) := by
      rw [← P.centerA,← P.centerB] at sep
      exact fun h => disjoint_left.mp sep (mem_range_self t) ⟨t,h.symm⟩
    have mid : (t,halfLevel) ∈ D := by
      change (0 : ℝ) < 1/2 ∧ (1 : ℝ)/2 < 1
      norm_num
    apply hz
    by_cases a : P.A (t,halfLevel) = z
    · exact Or.inl ⟨_,mid,a⟩
    have b := two _ _ _ neq a ((P.hor t halfLevel).symm.trans (P.vert t halfLevel)) eq.symm
    exact Or.inr ⟨_,mid,b⟩
  · rintro s u v h ⟨z,eq⟩
    have hz : z ∈ U := by
      by_contra bad
      exact h ⟨z,bad,eq⟩
    rcases hz with ⟨⟨t,w⟩,_,rfl⟩ | ⟨⟨t,w⟩,_,rfl⟩
    · have e := P.ej.injective (eq.symm.trans (P.hor t w).symm)
      exact Or.inr (congrArg Prod.snd (congrArg Prod.snd e))
    · have e := P.ej.injective (eq.symm.trans (P.vert t w).symm)
      exact Or.inl (congrArg Prod.fst (congrArg Prod.snd e))

end WeakSakuma
end
