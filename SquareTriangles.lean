module
public import TriangleMap
public import Triangulate
public import PLThree
public import PlanarSigns
public import AffineTriangle
public import MeshSigns

/-!
# A common triangulation of a polyhedral square map

Add the tests for every affine piece to the square's sign arrangement.
Each vertex in a point's support then satisfies every inequality defining
a piece containing the point. This allows the same affine formula to
evaluate the map at the point and at all of its supporting vertices.
-/

@[expose] public section
namespace WeakSakuma.PolyhedralMap
open Set Topology Function Radial
noncomputable section

theorem triangles {d : Plane → R3} (hd : PolyhedralMap d) (e : StandardDisk ≃ₜ ↥slab) :
    Nonempty (Position.TriangleMap (fun z => d (e z).val)) := by
  obtain ⟨ι,fin,R,c,a,b,cover,data⟩ := hd
  obtain ⟨K,inst,p,signs⟩ := planar_signs R (fun i => (data i).2.1)
  have compact : IsCompact slab := by
    have eq : slab = Metric.closedBall (0 : Plane) 1 := by
      ext x
      simp [slab,Metric.mem_closedBall]
    rw [eq]
    exact isCompact_closedBall _ _
  obtain ⟨J,inst',A,reg,_,extra⟩ := common_cells compact slab_hulls.forget slab_hulls.forget p
  let u := A.realize_embedding.toHomeomorph.trans (Homeomorph.setCongr (A.realize_range.trans reg))
  let g := e.trans u.symm
  have eq (z) : A.realize (g z) = (e z).val := congrArg Subtype.val (u.apply_symm_apply (e z))
  have poly : FiniteHulls A.region 3 := by rw [reg]; exact slab_hulls
  refine ⟨⟨A.V,A.K,A.dim_from_hulls poly,g,d ∘ A.center,fun z => ?_⟩⟩
  obtain ⟨i,hi⟩ := cover _ (e z).property
  rw [← eq] at hi ⊢
  have within (j) (hj : (g z).val j ≠ 0) : A.center j ∈ R i :=
    signs _ _ hi _ (fun k => A.vertex_sign (g z) j hj (p k) (extra k))
  have formula := (data i).2.2.2.2
  exact A.apply_piece d (g z) (c i) (a i) (b i) (formula _ hi)
    (fun j hj => formula _ (within j hj))

end
end WeakSakuma.PolyhedralMap
end
