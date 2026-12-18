module
public import Polygonal
public import Statement
public import PLThree

/-!
# Images of segments under a polyhedral square filling

Restrict the parameter of a closed segment to each compact convex
region. A nonempty restriction is itself a closed interval, including
the case when the segment only touches the region in one point.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology
noncomputable section

theorem Polygonal.iUnion {ι : Type} [Finite ι] (S : ι → Set R3)
    (h : ∀ i, Polygonal (S i)) : Polygonal (⋃ i, S i) := by
  have aux (s : Set ι) (fin : s.Finite) : Polygonal (⋃ i ∈ s, S i) := by
    induction s,fin using Set.Finite.induction_on with
    | empty => simpa using Polygonal.empty
    | @insert i s _ _ ih =>
      rw [biUnion_insert]
      exact (h i).union ih
  simpa using aux univ finite_univ

namespace PolyhedralMap

def affinePiece (c a b : R3) : Plane →ᵃ[ℝ] R3 :=
  AffineMap.const ℝ Plane c +
    ((LinearMap.fst ℝ ℝ ℝ).smulRight a).toAffineMap +
    ((LinearMap.snd ℝ ℝ ℝ).smulRight b).toAffineMap

theorem segment_piece (x y : Plane) {S : Set Plane} (hs : Convex ℝ S)
    (hc : IsCompact S) (f : Plane →ᵃ[ℝ] R3) :
    Polygonal (f '' (_root_.segment ℝ x y ∩ S)) := by
  let l : ℝ →ᵃ[ℝ] Plane := AffineMap.lineMap x y
  have cl : Continuous l := by
    have eq : ⇑l = fun t : ℝ => (1-t) • x + t • y :=
      funext fun t => AffineMap.lineMap_apply_module _ _ _
    rw [eq]
    exact ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  let T := Icc 0 1 ∩ l ⁻¹' S
  have cv : Convex ℝ T := (convex_Icc 0 1).inter (hs.affine_preimage l)
  have cp : IsCompact T := isCompact_Icc.inter_right (hc.isClosed.preimage cl)
  have eq : _root_.segment ℝ x y ∩ S = l '' T := by
    rw [segment_eq_image_lineMap]
    exact (image_inter_preimage l _ _).symm
  rw [eq]
  rcases T.eq_empty_or_nonempty with empty|ne
  · rw [empty,image_empty,image_empty]
    exact Polygonal.empty
  obtain ⟨s,lo⟩ := cp.exists_isLeast ne
  obtain ⟨t,hi⟩ := cp.exists_isGreatest ne
  have int : T = _root_.segment ℝ s t := by
    refine Subset.antisymm ?_ (cv.segment_subset lo.1 hi.1)
    rw [segment_eq_Icc (lo.2 hi.1)]
    exact fun _ h => ⟨lo.2 h,hi.2 h⟩
  rw [int,image_segment,image_segment]
  exact Polygonal.segment _ _

theorem segment {d : Plane → R3} (hd : PolyhedralMap d)
    {x y : Plane} (hx : x ∈ slab) (hy : y ∈ slab) :
    Polygonal (d '' _root_.segment ℝ x y) := by
  obtain ⟨ι,fin,R,c,a,b,cover,forms⟩ := hd
  have sub : _root_.segment ℝ x y ⊆ ⋃ i, R i := fun z hz =>
    mem_iUnion.mpr (cover z ((PolyhedralOn.square.convex convex_univ).segment_subset hx hy hz))
  rw [← inter_eq_left.mpr sub,inter_iUnion,image_iUnion]
  apply Polygonal.iUnion
  intro i
  obtain ⟨_,_,cv,cp,eq⟩ := forms i
  have h : d '' (_root_.segment ℝ x y ∩ R i) =
      affinePiece (c i) (a i) (b i) '' (_root_.segment ℝ x y ∩ R i) :=
    image_congr fun z hz => eq z hz.2
  rw [h]
  exact segment_piece _ _ cv cp _

end PolyhedralMap
end
end WeakSakuma
end
