module
public import CommonCells
public import BoundaryDimension
public import BoundaryImage
public import TerminalCells
public import VertexStars

/-!
# Triangulating the terminal triple

Both boundary and lifted slope are full subcomplexes, of dimension
at most two and one respectively. This uses a single subdivision of
the level, including the seams between the original truncated cells.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology Tower Radial
noncomputable section

theorem FiniteCells.vertex_used {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {J : Type} [Fintype J] (A : FiniteCells E J) (i : A.V) :
    ∃ x : ↥A.K.points, 0 < x.val i := by
  classical
  let u : A.V → ℝ := fun j => if j = i then 1 else 0
  have hu : A.Coords u := by
    refine ⟨fun j => ?_,by simp [u],?_⟩
    · unfold u
      split <;> norm_num
    intro j k hj hk
    have e : j = i := Classical.byContradiction fun ne => hj (if_neg ne)
    have f : k = i := Classical.byContradiction fun ne => hk (if_neg ne)
    rw [e,f]
    exact Or.inl Subset.rfl
  exact ⟨⟨u,hu⟩,show 0 < u i by simp [u]⟩

namespace Presentation.Rise
variable {F : Domain → R3} {m : ℤ} {f : StandardDisk → R3}
  {R : ℝ} {P : Presentation F R} (H : P.Rise f)

theorem triangulate (cf : Continuous F) (h : ProperMap F m f)
    (em : IsClosedEmbedding (slope F m)) (ad : P.Adapted m) :
    Nonempty H.Triangulation := by
  letI : CompactSpace ↥H.L.block := isCompact_iff_compactSpace.mp H.L.compact
  letI : CompactSpace H.B.X := H.last.full.compact
  have gm := H.region_hulls
  have gn := H.curve_hulls h em ad
  obtain ⟨J,inst,A,reg,mark,extra⟩ := common_cells (isCompact_range H.embed_closed.continuous)
    gm.forget gn.forget H.supplementary
  have face := H.boundary_closed_faces ad A reg extra
  let e : ↥A.K.points ≃ₜ H.B.X := (A.realize_embedding.toHomeomorph.trans
    (Homeomorph.setCongr (A.realize_range.trans reg))).trans H.embed_closed.isEmbedding.toHomeomorph.symm
  have eq (x : ↥A.K.points) : H.embed (e x) = A.point x.val := by
    let r := H.embed_closed.isEmbedding.toHomeomorph
    let y := (A.realize_embedding.toHomeomorph.trans (Homeomorph.setCongr (A.realize_range.trans reg))) x
    exact congrArg Subtype.val (r.apply_symm_apply y)
  have mem (x : ↥A.K.points) (S : Set H.B.X) :
      e x ∈ S ↔ A.point x.val ∈ H.embed '' S := by
    rw [← eq]
    exact (H.embed_closed.injective.mem_set_image).symm
  have sub : H.embed '' H.interiorSetᶜ ⊆ A.region := reg.symm ▸ image_subset_range _ _
  obtain ⟨L,_,loc,bd⟩ := H.projection_tests cf ad
  rw [← show A.region = range (H.L.coordinates H.r) from reg] at loc bd
  have total : FiniteHulls A.region 4 := by rw [reg]; exact gm
  have sat : ∀ x ∈ A.region, ∀ y, A.label x ⊆ A.label y → y ∈ A.region :=
    fun x hx y s => A.saturated x hx y (A.sub_iff.mp s).1 (A.sub_iff.mp s).2
  refine ⟨⟨A.V,A.K,e,A.vertex_used,⟨A.center,eq⟩,?_,?_,?_,?_,?_⟩⟩
  · exact fun x => A.cover_dim total sat x.property (A.point_in_region x.property)
  · exact ⟨{i | A.center i ∈ H.embed '' H.interiorSetᶜ},
      fun x => (mem x _).trans (A.point_marked_iff face x.property)⟩
  · exact fun x hx => A.boundary_dim face sub L loc bd x.property ((mem x _).mp hx)
  · exact ⟨{i | A.center i ∈ H.embed '' range H.curve},
      fun x => (mem x _).trans (A.point_marked_iff mark x.property)⟩
  · exact fun x hx => A.cover_dim gn mark x.property ((mem x _).mp hx)

variable {H}

def Triangulation.star (D : H.Triangulation) (i : D.V) : Set H.B.X :=
  {x | 0 < (D.e.symm x).val i}

theorem Triangulation.star_nonempty (D : H.Triangulation) (i : D.V) : (D.star i).Nonempty := by
  obtain ⟨x,p⟩ := D.vertices i
  exact ⟨D.e x,show 0 < (D.e.symm (D.e x)).val i by rwa [D.e.symm_apply_apply]⟩

theorem Triangulation.star_exact (D : H.Triangulation) : Terminal.CoversExact D.star := by
  letI : CompactSpace ↥H.L.block := isCompact_iff_compactSpace.mp H.L.compact
  letI : ConnectedSpace H.B.X := H.last.connected H.cg
  exact D.K.star_cover D.e H.last.terminal.1

end Presentation.Rise
end
end WeakSakuma
end
