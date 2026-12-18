module
public import Statement

/-! Finite unions of closed line segments in three-space. -/

@[expose] public section
namespace WeakSakuma
open Set

def Polygonal (S : Set R3) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (a b : ι → R3), S = ⋃ i, segment ℝ (a i) (b i)

theorem Polygonal.segment (a b : R3) : Polygonal (_root_.segment ℝ a b) := by
  exact ⟨Unit,inferInstance,fun _ => a,fun _ => b, (iUnion_const _).symm⟩

theorem Polygonal.union {S T : Set R3} (h : Polygonal S) (g : Polygonal T) :
    Polygonal (S ∪ T) := by
  obtain ⟨ι,_,a,b,rfl⟩ := h
  obtain ⟨κ,_,u,v,rfl⟩ := g
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim a u,Sum.elim b v,?_⟩
  rw [iUnion_sum]
  rfl

theorem Polygonal.empty : Polygonal ∅ := by
  exact ⟨Empty,inferInstance,Empty.elim,Empty.elim,by simp⟩

theorem Polygonal.singleton (a : R3) : Polygonal {a} := by
  simpa only [segment_same] using Polygonal.segment a a

end WeakSakuma
end
