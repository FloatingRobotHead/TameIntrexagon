module
public import DoubleBlocks

/-!
# Compact convex sets with an injective linear coordinate

The extrema determine the two endpoints, possibly equal. Interpolating
in the coordinate and using injectivity recovers every point of the set.
-/

@[expose] public section
namespace WeakSakuma.Position
open Set

theorem compact_segment {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Set E}
    (ne : B.Nonempty) (co : IsCompact B) (cv : Convex ℝ B)
    (L : E →L[ℝ] ℝ) (inj : Set.InjOn L B) :
    ∃ x y, B = segment ℝ x y := by
  obtain ⟨x,hx,lo⟩ := co.exists_isMinOn ne L.continuous.continuousOn
  obtain ⟨y,hy,hi⟩ := co.exists_isMaxOn ne L.continuous.continuousOn
  refine ⟨x,y,Set.Subset.antisymm ?_ (cv.segment_subset hx hy)⟩
  intro z hz
  have mem : L z ∈ segment ℝ (L x) (L y) := by
    rw [segment_eq_Icc (lo hy)]
    exact ⟨lo hz,hi hz⟩
  obtain ⟨u,v,hu,hv,total,eq⟩ := mem
  exact ⟨u,v,hu,hv,total,inj (cv hx hy hu hv total) hz (by rw [map_add,map_smul,map_smul,eq])⟩

end WeakSakuma.Position
end
