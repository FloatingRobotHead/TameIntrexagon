module
public import MarkConnected

/-!
# The marked terminal curve is polygonal

On a lifted patch take the support of a marked point, then truncate
that face by the patch inequality. Every point of this cell projects
into the marked subcomplex. The cell is connected and meets the chosen
lift, so it lies wholly in that lift.
-/
@[expose] public section
namespace WeakSakuma.Presentation.Rise
open Set Topology Function Tower Radial StarGraph
noncomputable section
variable {F : Domain → R3} {R : ℝ} {m : ℤ} {P : Presentation F R} {f : StandardDisk → R3}
    (H : P.Rise f)

theorem lifted_mark (h : ProperMap F m f) (em : IsClosedEmbedding (slope F m))
    (mark : ∀ x : ↥P.K.points, P.e x ∈ range (slope F m) →
      ({v | x.val v ≠ 0} : Set P.V).ncard ≤ 2)
    (face : ∀ x y : ↥P.K.points, P.e x ∈ range (slope F m) →
      (∀ v, x.val v = 0 → y.val v = 0) → P.e y ∈ range (slope F m)) :
    ∃ S : Set ↥H.L.indices, S.Finite ∧
      (∀ p ∈ S, (H.L.vertices H.B p).Finite ∧ (H.L.vertices H.B p).ncard ≤ 2) ∧
      H.L.coordinates H.r '' range H.curve = ⋃ p ∈ S, convexHull ℝ (H.L.vertices H.B p) := by
  classical
  have small : (1/8:ℝ) < 1/4 := by norm_num
  let coord := H.L.coordinates H.r
  let cell := fun p : ↥H.L.indices => convexHull ℝ (H.L.vertices H.B p)
  let S := {p : ↥H.L.indices | p.val.2.ncard ≤ 2 ∧ cell p ⊆ coord '' range H.curve}
  refine ⟨S,toFinite S,?_,Subset.antisymm ?_ ?_⟩
  · intro p hp
    exact ⟨(H.L.vertex_count H.B p P.dim).1,(Set.ncard_image_le
      (f := H.L.linearCopy H.B p.val.1 ∘ corner (H.L.v p.val.1) (1/8))
      (toFinite p.val.2)).trans hp.1⟩
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨j,hj⟩ := H.L.piece_cover H.last.full z
    let x := H.r.q z
    let s := {v | x.val v ≠ 0}
    have marked : P.e x ∈ range (slope F m) := by
      obtain ⟨t,ht⟩ := hz
      refine ⟨t,?_⟩
      exact ((H.down_disk (diskBoundary t)).trans (h.boundary t)).symm.trans
        (congrArg (P.e ∘ H.r.q) ht)
    have idx : (j,s) ∈ H.L.indices :=
      ⟨(H.L.piece_sub H.r j hj).1.ne',x.val,x.property,fun _ => Iff.rfl⟩
    let p : ↥H.L.indices := ⟨(j,s),idx⟩
    have within : coord z ∈ cell p := by
      rw [show cell p = _ from H.L.hull_vertices H.B p small]
      refine ⟨x.val,?_,(H.L.linear_on_piece H.last.tracks H.r small P.dim hj).symm⟩
      exact ⟨P.K.nonneg _ x.property,P.K.total _ x.property,fun _ hv => not_not.mp hv,
        H.L.projected H.r hj⟩
    refine mem_iUnion₂.mpr ⟨p,⟨mark x marked,?_⟩,within⟩
    have sub : cell p ⊆ range coord := by
      rw [show range coord = _ from H.L.range_coordinates H.last.full H.last.tracks H.r small P.dim]
      exact subset_iUnion _ p
    have im := image_preimage_eq_of_subset sub
    have conn : IsPreconnected (coord ⁻¹' cell p) := by
      have e := H.L.coordinates_embedding H.last.full H.last.tracks H.r small P.dim
      apply e.isEmbedding.isInducing.isPreconnected_image.mp
      change IsPreconnected (coord '' (coord ⁻¹' cell p))
      rw [im]
      exact (convex_convexHull ℝ _).isPreconnected
    have maps : MapsTo (P.e ∘ H.r.q) (coord ⁻¹' cell p) (range (slope F m)) := by
      intro y hy
      apply face x (H.r.q y) marked
      intro v hv
      change coord y ∈ convexHull ℝ (H.L.vertices H.B p) at hy
      rw [H.L.hull_vertices H.B p small] at hy
      obtain ⟨u,hu,e⟩ := hy
      have eq : u = (H.r.q y).val := congrArg Prod.fst e
      rw [← eq]
      exact hu.2.2.1 v (fun n => n hv)
    exact im ▸ image_mono (H.connected_mark h em conn ⟨z,within,hz⟩ maps)
  intro q hq
  obtain ⟨p,hp,e⟩ := mem_iUnion₂.mp hq
  exact hp.2 e

end
end WeakSakuma.Presentation.Rise
end
