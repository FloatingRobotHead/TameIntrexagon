module
public import ReplacementSquare
public import DoubleSegments

/-!
# What a failed descent would force

A relative PL replacement is enough to produce a mesh, position it
while protecting a collar, and obtain the full collision set as a
finite union of segments in paired source coordinates. The remaining
crossing question concerns the topology of those segments and the
existence of simultaneous transverse charts around the resulting curves.
-/
@[expose] public section
namespace WeakSakuma.Presentation.Rise
open Set Function Topology Radial Tower Position
noncomputable section
variable {F : Domain → R3} {m : ℤ} {f : StandardDisk → R3} {R : ℝ}
  {P : Presentation F R} {H : P.Rise f}

abbrev OverDisk (W : H.Breakdown) :=
  Upstairs W.p (W.A.f ∘ H.rimSource) (regularPart W.r.q P.openPart)

def PolygonalFailure (W : H.Breakdown) : Prop :=
  ∃ (D : OverDisk W) (M : Mesh (P.e ∘ W.r.q) D) (E : OverDisk W),
    (∀ s, E.d (diskBoundary s) = W.up.d (diskBoundary s)) ∧ M.Positioned E ∧
    (collisions E.shadow).Nonempty ∧ IsCompact (collisions E.shadow) ∧
    AtMostTwo E.shadow ∧ IsLocallyInjective E.shadow ∧
    Segments (doubleCoords M.coord E.shadow) ∧
    IsEmpty (TransverseCircles E.shadow (regularPart W.r.q P.openPart))

/-- A triangular representative alone also suffices for the reduction.
This avoids the stronger square requirement at a cover stage. -/
def TriangleReplace (W : H.Breakdown) : Prop :=
  ∃ D : OverDisk W, (∀ s, D.d (diskBoundary s) = W.up.d (diskBoundary s)) ∧
    Nonempty (TriangleMap (P.e ∘ W.r.q ∘ D.shadow))

theorem triangle_of_square (h : ProperMap F m f)
    (em : IsClosedEmbedding (slope F m)) (W : H.Breakdown) (rep : CoverReplace W) :
    TriangleReplace W := by
  obtain ⟨D,b,⟨M⟩⟩ := mesh_at_failure h em W rep
  exact ⟨D,b,⟨⟨M.V,M.K,M.dim,M.coord,M.v,M.linear⟩⟩⟩

theorem polygonal_of_triangle (cf : Continuous F) (h : ProperMap F m f)
    (em : IsClosedEmbedding (slope F m)) (W : H.Breakdown) (rep : TriangleReplace W) :
    PolygonalFailure W := by
  have base (s) : P.e (H.L.stage.f (H.rimSource s)) = slope F m s :=
    (H.down _).trans (h.boundary s)
  have inj : Injective (H.L.stage.f ∘ H.rimSource) := fun {s t} e =>
    em.injective ((base s).symm.trans ((congrArg P.e e).trans (base t)))
  have out (s) : H.L.stage.f (H.rimSource s) ∉ P.openPart := by
    intro e
    exact e.2 ((base s).symm ▸ slope_in F m s)
  obtain ⟨ia,oa⟩ := rim_at_level W.r H.rimSource P.openPart inj out
  obtain ⟨D,bd,⟨T⟩⟩ := rep
  obtain ⟨M⟩ := TriangleMap.mesh (q := P.e ∘ W.r.q) (D := D) T W.two ia oa
  obtain ⟨E,_,fixed,pos,ne,no⟩ := H.generic_obstruction cf W D M isOpen_univ (mem_univ _)
  have loc := local_image W.start (W.start.good (imageStage_full _)) W.r
  have seg := pos.segments W.two (loc.comp_left P.emb.injective)
  refine ⟨D,M,E,?_,pos,ne,(collisions_closed W.two E.emb.isEmbedding).isCompact,
    AtMostTwo.proj W.two E.emb.injective,E.locally,seg,?_⟩
  · intro s
    exact (fixed (diskBoundary s) (by simpa using M.small)).trans (bd s)
  · exact ⟨fun c => no.false (c.bands W.two E.emb.isEmbedding).some⟩

theorem polygonal_failure (cf : Continuous F) (h : ProperMap F m f)
    (em : IsClosedEmbedding (slope F m)) (W : H.Breakdown) (rep : CoverReplace W) :
    PolygonalFailure W :=
  polygonal_of_triangle cf h em W (triangle_of_square h em W rep)

end
end WeakSakuma.Presentation.Rise
end
