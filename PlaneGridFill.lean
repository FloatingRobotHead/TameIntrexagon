module

public import PlaneTiling
public import PlaneGridBound

@[expose] public section

/-! A bounded filled union of squares is itself a finite union of
squares from the very same lattice. -/
namespace Tame.PlaneHull
open Set
local notation "P" => ℝ × ℝ

theorem fill_cells {r : ℝ} (p : 0 < r) (s : Finset (ℤ × ℤ)) (q : P)
    (cp : IsCompact (fill (⋃ i ∈ s, cell r i) q)) :
    ∃ t : Finset (ℤ × ℤ), fill (⋃ i ∈ s, cell r i) q = ⋃ i ∈ t, cell r i := by
  let T := ⋃ i ∈ s, cell r i
  have cl : IsClosed T := (s.isCompact_biUnion fun i _ => cell_compact r i).isClosed
  have cover : ∀ x ∈ T, ∃ i, x ∈ cell r i ∧ cell r i ⊆ T := by
    intro x hx
    obtain ⟨i,h,hi⟩ := mem_iUnion₂.mp hx
    exact ⟨i,hi,subset_biUnion_of_mem h⟩
  have fin : {i | center r i ∈ fill T q}.Finite :=
    (grid_finite p cp).subset fun i h => ⟨center r i,interior_subset (center_mem p i),h⟩
  refine ⟨fin.toFinset,?_⟩
  simpa only [Set.Finite.mem_toFinset] using fill_cell_union p cl q cover

end Tame.PlaneHull
