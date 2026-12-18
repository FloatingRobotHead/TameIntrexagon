module

public import ClassicKnots
public import Mathlib.Analysis.Convex.Topology

@[expose] public section

namespace Tame.ClassicalKnots
open Set Hull

/-- Every plane meeting the convex hull of a connected set already meets the set. -/
theorem convexHull_subset_secondHull {K : Knot} {C : Set Space} (hc : IsPreconnected C)
    (sub : C ⊆ secondHull K) : convexHull ℝ C ⊆ secondHull K := by
  intro x hx H n
  have h := (hc.image H H.continuous_of_finiteDimensional.continuousOn).convex.linear_preimage H
  have incl : C ⊆ H ⁻¹' (H '' C) := fun y hy => mem_image_of_mem _ hy
  obtain ⟨y,hy,e⟩ := convexHull_min incl h hx
  rw [←e]
  exact sub hy H n

/-- Every connected component of the second hull is convex. -/
theorem second_hull_components_convex (K : Knot) (p : Space) :
    Convex ℝ (connectedComponentIn (secondHull K) p) := by
  by_cases hp : p ∈ secondHull K
  · let C := connectedComponentIn (secondHull K) p
    have inC : p ∈ C := mem_connectedComponentIn hp
    have sub : convexHull ℝ C ⊆ secondHull K :=
      convexHull_subset_secondHull isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
    have le : convexHull ℝ C ⊆ C := (convex_convexHull ℝ C).isPreconnected.subset_connectedComponentIn
      (subset_convexHull ℝ C inC) sub
    change Convex ℝ C
    rw [←le.antisymm (subset_convexHull ℝ C)]
    exact convex_convexHull ℝ C
  rw [connectedComponentIn_eq_empty hp]
  exact convex_empty
end Tame.ClassicalKnots
