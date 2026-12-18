module

public import ShapeAdjustedLimit

@[expose] public section

namespace Tame.Ray.Box.ConeTest
open Set Filter Topology Split
noncomputable section
variable {K : Knot}

structure Barrier (D : ConeTest K) (f : Schedule D.τ) (L : Time → PairLevel)
    (t : Time) (Z : Set FourPoints) : Prop where
  compact : IsCompact Z
  remove : ∃ F : Field, (∀ i, Continuous (F i)) ∧
    (∀ i v, ∀ r ∈ Icc 0 (lastStation K), ‖F i (v,r)‖ ≤ D.η / 2) ∧
    (∀ i v, v ∉ Z → ∀ r, F i (v,r) = 0) ∧
    ∀ z ∈ (D.vary f (L t)).shifted F 1, vertices K D.w z.1 ∉ Z

end
end Tame.Ray.Box.ConeTest
