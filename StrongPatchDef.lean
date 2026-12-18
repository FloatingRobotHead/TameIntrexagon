module

public import StrongBarrier
public import StrongAnchor

@[expose] public section
namespace Tame.Ray.Box.ConeTest
open Set Filter Topology Split
noncomputable section
variable {K : Knot}

structure Removed (D : ConeTest K) (Z : Set FourPoints) : Prop where
  compact : IsCompact Z
  clopen : D.B ∩ Z = D.B ∩ interior Z
  saturated : ∀ Q ∈ Support.planes K, ∀ C ⊆ InSection K Q, IsConnected C →
    (C ∩ (D.B ∩ Z)).Nonempty → Disjoint C (D.B \ Z)
  remove : ∃ F : Field, (∀ i, Continuous (F i)) ∧
    (∀ i v, ∀ r ∈ Icc 0 (lastStation K), ‖F i (v,r)‖ ≤ D.η / 2) ∧
    (∀ i v, v ∉ Z → ∀ r, F i (v,r) = 0) ∧
    ∀ z ∈ D.shifted F 1, vertices K D.w z.1 ∉ Z

theorem Removed.closed {D : ConeTest K} {Z : Set FourPoints} (r : D.Removed Z) :
    IsClosed (D.B \ Z) := by
  have h : D.B \ Z = D.B \ interior Z := by
    ext y
    exact ⟨fun e => ⟨e.1,fun h => e.2 (interior_subset h)⟩,fun e =>
      ⟨e.1,fun h => e.2 (show y ∈ D.B ∩ interior Z from r.clopen ▸
        (show y ∈ D.B ∩ Z from ⟨e.1,h⟩)).2⟩⟩
  rw [h]
  exact D.bcompact.isClosed.inter isOpen_interior.isClosed_compl

end
end Tame.Ray.Box.ConeTest
