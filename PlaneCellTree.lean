module

public import PlaneGridCover
public import PlaneGridFill
public import PlaneColumns

@[expose] public section

/-!
# Finite convex covers inside bounded complementary domains

Enlarge the compact set to a connected compact neighborhood. Cover by a
fine square grid, fill the bounded gaps, and merge vertical runs. This
produces connected unions of convex pieces without triple intersections
whose complements are path connected.
-/
namespace Tame.PlaneHull
open Set
local notation "P" => (ℝ × ℝ)

theorem cell_tree {K E : Set P} {a : P}
    (cl : IsClosed K) (ck : IsConnected K) (ha : a ∉ K)
    (bounded : Bornology.IsBounded (pathComponentIn Kᶜ a))
    (cp : IsCompact E) (sub : E ⊆ pathComponentIn Kᶜ a) :
    ∃ s : Finset (Set P), E ⊆ interior (⋃ i ∈ s, i) ∧
      (⋃ i ∈ s, i) ⊆ pathComponentIn Kᶜ a ∧
      (∀ i ∈ s, IsCompact i) ∧ (∀ i ∈ s, Convex ℝ i) ∧ (∀ i ∈ s, i.Nonempty) ∧
      (∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i ≠ j → i ≠ k → j ≠ k → Disjoint (i ∩ j) k) ∧
      IsConnected (⋃ i ∈ s, i) ∧ IsPathConnected (⋃ i ∈ s, i)ᶜ := by
  have op := cl.isOpen_compl.pathComponentIn a
  obtain ⟨T,e,u,c,d⟩ := enlarge_interior op (isPathConnected_pathComponentIn ha) cp sub
  obtain ⟨r,p,t,b,v,k,h⟩ := grid_cover c d op u
  obtain ⟨q,hq⟩ := ck.nonempty
  obtain ⟨f,w,compact,conn,ext⟩ := hull cl ck hq bounded k h v
  obtain ⟨j,eq⟩ := fill_cells p t q compact
  obtain ⟨s,eq',ks,cv,n,no3⟩ := plane_columns p j
  refine ⟨s,?_,?_,ks,cv,n,no3,?_,?_⟩
  · rw [eq',← eq]
    exact e.trans (interior_mono (b.trans f))
  · rwa [eq',← eq]
  · rwa [eq',← eq]
  rwa [eq',← eq]

end Tame.PlaneHull
