module

public import PlaneGridBound
public import PlaneTiling

@[expose] public section

/-! Retain every closed cell meeting the given connected compactum.
Each has small diameter and meets the compactum, keeping their union
connected and inside the prescribed open set. -/
namespace Tame.PlaneHull
open Set Metric
local notation "P" => (ℝ × ℝ)

private theorem cell_distance {r : ℝ} {i : ℤ × ℤ} {x y : P}
    (hx : x ∈ cell r i) (hy : y ∈ cell r i) : dist x y ≤ r := by
  have small {a b c : ℝ} (u : a ∈ Icc c (c+r)) (v : b ∈ Icc c (c+r)) : dist a b ≤ r := by
    rw [Real.dist_eq,abs_le]
    obtain ⟨s,t⟩ := u
    obtain ⟨l,h⟩ := v
    constructor <;> linarith
  rw [Prod.dist_eq]
  exact max_le (small hx.1 hy.1) (small hx.2 hy.2)

theorem grid_cover {T U : Set P} (cp : IsCompact T) (ct : IsConnected T)
    (op : IsOpen U) (sub : T ⊆ U) :
    ∃ r : ℝ, 0 < r ∧ ∃ s : Finset (ℤ × ℤ), T ⊆ (⋃ i ∈ s, cell r i) ∧
      (⋃ i ∈ s, cell r i) ⊆ U ∧ IsCompact (⋃ i ∈ s, cell r i) ∧
      IsConnected (⋃ i ∈ s, cell r i) := by
  obtain ⟨δ,hd,inc⟩ := cp.exists_thickening_subset_open op sub
  let r := δ/2
  have p : 0 < r := half_pos hd
  have finite := grid_finite p cp
  let s := finite.toFinset
  have meet (i) (hi : i ∈ s) : (cell r i ∩ T).Nonempty := finite.mem_toFinset.mp hi
  have cover : T ⊆ ⋃ i ∈ s, cell r i := by
    intro x hx
    obtain ⟨i,hi⟩ := cell_cover p x
    exact mem_biUnion (finite.mem_toFinset.mpr ⟨x,hi,hx⟩) hi
  refine ⟨r,p,s,cover,?_,s.isCompact_biUnion (fun i _ => cell_compact r i),?_⟩
  · intro x hx
    obtain ⟨i,hi,mem⟩ := mem_iUnion₂.mp hx
    obtain ⟨y,hy,hT⟩ := meet i hi
    exact inc (mem_thickening_iff.mpr ⟨y,hT,(cell_distance mem hy).trans_lt (half_lt_self hd)⟩)
  obtain ⟨a,ha⟩ := ct.nonempty
  refine ⟨⟨a,cover ha⟩,isPreconnected_of_forall a ?_⟩
  intro x hx
  obtain ⟨i,hi,mem⟩ := mem_iUnion₂.mp hx
  have cv : Convex ℝ (cell r i) := (convex_Icc _ _).prod (convex_Icc _ _)
  have conn := (cv.isConnected ⟨x,mem⟩).union (meet i hi) ct
  exact ⟨cell r i ∪ T,union_subset (subset_biUnion_of_mem hi) cover,Or.inr ha,
    Or.inl mem,conn.2⟩

end Tame.PlaneHull
