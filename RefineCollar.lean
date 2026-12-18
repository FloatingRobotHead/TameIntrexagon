module
public import TriangleMap
public import CollarTests
public import SimplexHulls
public import MeshSigns
public import CommonCells
public import AffineTriangle

/-!
# Refinement away from a protected collar

In coordinates on the original source complex, the closed inner disk
and a closed outer collar are disjoint compact sets. Finitely many
affine tests separate them even after weak inequalities are taken at
both ends. In the resulting subdivision, no vertex is used by points
of both sets. The map on the disk is unchanged.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Topology Tower Function Radial
noncomputable section
variable {X : Type} [TopologicalSpace X] [T2Space X] {p : ConnectedCover X}
  {a : T → X} {U : Set X} {q : X → R3} {D : Upstairs p a U}

omit [T2Space X] in
theorem TriangleMap.refine (M : TriangleMap (q ∘ D.shadow)) {b c : ℝ} (bc : b < c)
    (small : c < 1)
    (clear : ∀ z w : StandardDisk, b ≤ ‖z.val‖ → D.shadow z = D.shadow w → z = w) :
    Nonempty (Mesh q D) := by
  let f := fun z => (M.coord z).val
  have cf : Continuous f := M.coord.continuous.subtype_val
  let L := {z : StandardDisk | ‖z.val‖ ≤ b}
  let R := {z : StandardDisk | c ≤ ‖z.val‖}
  have cl : IsCompact L := (isClosed_le continuous_subtype_val.norm continuous_const).isCompact
  have cr : IsCompact R := (isClosed_le continuous_const continuous_subtype_val.norm).isCompact
  have dis : Disjoint (f '' L) (f '' R) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,eq⟩
    have e : w = z := M.coord.injective (Subtype.ext eq)
    subst w
    exact bc.not_ge (le_trans hw hz)
  obtain ⟨I,inst,tests,sep⟩ := collar_tests (cl.image cf) (cr.image cf) dis
  have hulls := M.K.hulls M.dim
  obtain ⟨J,fin,A,reg,_,extra⟩ := common_cells M.K.compact hulls.forget hulls.forget tests
  let e : ↥A.K.points ≃ₜ ↥M.K.points := A.realize_embedding.toHomeomorph.trans
    (Homeomorph.setCongr (A.realize_range.trans reg))
  let g := M.coord.trans e.symm
  have eq (z) : A.realize (g z) = f z := congrArg Subtype.val (e.apply_symm_apply (M.coord z))
  let W := {i : A.V | ∃ z ∈ L, (g z).val i ≠ 0}
  refine ⟨⟨A.V,A.K,A.dim_from_hulls (reg.symm ▸ hulls),g,
    fun j => ∑ i, (A.center j) i • M.v i,?_,W,b,c,bc,small,clear,?_,?_⟩⟩
  · intro z
    have lin := A.linear_refine M.v (g z)
    rw [eq] at lin
    exact (M.linear z).trans lin
  · rintro z hz i ⟨w,hw,hi⟩
    by_contra hn
    apply sep _ (mem_image_of_mem f hw) _ (mem_image_of_mem f (show z ∈ R from hz.le))
      (A.center i)
    · intro j hj
      exact A.vertex_sign (g w) i hi _ (extra j) (by rwa [eq])
    · intro j hj
      exact A.vertex_sign (g z) i hn _ (extra j) (by rwa [eq])
  · exact fun z hz i hi => ⟨z,hz.le,hi⟩

omit [T2Space X] in
theorem TriangleMap.mesh (M : TriangleMap (q ∘ D.shadow)) (two : p.Two)
    (ia : Injective a) (out : ∀ s, a s ∉ U) : Nonempty (Mesh q D) := by
  obtain ⟨r,_,lt,clear⟩ := protected_projection two D.emb.isEmbedding ia out D.edge D.inside
  obtain ⟨b,rb,b1⟩ := exists_between lt
  obtain ⟨c,bc,c1⟩ := exists_between b1
  exact M.refine bc c1 (fun z w h => clear z w (rb.trans_le h))

end
end WeakSakuma.Position
end
