module

public import StrongAnchorArcs

@[expose] public section

/-! A compact support for correcting the heights on a common section. -/
namespace Tame.Ray.Box
open Set Topology
noncomputable section
variable {K : Knot}

structure AnchorPatch (D : ConeTest K) (P I V : Set Space) (U Z : Set FourPoints)
    (α : FourPoints → ℝ) : Prop where
  compact : IsCompact Z
  sub : Z ⊆ U
  cont : Continuous α
  unit : ∀ v, α v ∈ Icc (0:ℝ) 1
  zero : ∀ v ∉ Z, α v = 0
  inside : ∀ v : FourPoints, (∀ j, v j ∈ V) → v ∈ interior Z ∧ α v = 1
  clear : ∀ v ∈ Z, ∀ j, v j ∈ range K.curve → v j ∉ V → v j ∉ P
  covered : D.B ∩ labelFrames (P,I,I) ⊆ interior Z
  clopen : D.B ∩ Z = D.B ∩ interior Z
  saturated : ∀ Q ∈ Support.planes K, ∀ C ⊆ InSection K Q, IsConnected C →
    (C ∩ (D.B ∩ Z)).Nonempty → Disjoint C (D.B \ Z)

end
end Tame.Ray.Box
