module
public import Mesh

/-! # Triangulated maps with no size or collar condition -/
@[expose] public section
namespace WeakSakuma.Position
open Set Topology Tower Function Radial
noncomputable section

/-- There is no requirement that distinct triangles have disjoint images.
The coordinates on the source are topological. -/
structure TriangleMap (f : StandardDisk → R3) where
  V : Type
  [finite : Fintype V]
  K : Tower.Complex V
  dim : ∀ x ∈ K.points, ({i | x i ≠ 0} : Set V).ncard ≤ 3
  coord : StandardDisk ≃ₜ ↥K.points
  v : V → R3
  linear : ∀ z, f z = affine v (coord z)

attribute [instance] TriangleMap.finite

end
end WeakSakuma.Position
end
