module
public import ViewMap
public import RayOnto
public import ArrPresentation
public import MidCone
public import ArcClass

/-!
# Edge links of an exterior cut out by finitely many planes

The quotient along an edge sends its normalized link homeomorphically
onto a sector of the unit circle. At an interior midpoint the sector
is the circle. At a boundary midpoint its two ends are precisely the
directions belonging to the boundary subcomplex.
-/
@[expose] public section
namespace WeakSakuma.Arrangement
open Set Topology Function Filter Frontier Radial
noncomputable section
variable {J : Type} [Fintype J] (A : Arrangement J)
variable {i w : A.V} {q : R3 →ₗ[ℝ] Plane} {S : Set Plane}

theorem view (ne : i ≠ w) (h : (cone A.K i w).Nonempty)
    (ker : ∀ x, q x = 0 ↔ ∃ t : ℝ, x = t • A.vec i w) (onto : Surjective q)
    (hom : ∀ x : Plane, ∀ t : ℝ, 0 < t → (t • x ∈ S ↔ x ∈ S))
    (near : ∀ᶠ z in 𝓝 (A.mid i w), z ∈ A.region ↔ q (z - A.mid i w) ∈ S) :
    IsCompact (sector S) ∧
    ∃ e : ↥(Frontier.normalized A.K i w) ≃ₜ ↥(sector S), ∀ p,
      (⟨p.val,p.property.1⟩ : ↥(cone A.K i w)) ∈ coneBoundary A.bound i w ↔
        (e p).val ∉ interior (sector S) := by
  have inj := A.dir_inj ne ker
  let N := Frontier.normalized A.K i w
  letI : CompactSpace ↥N := isCompact_iff_compactSpace.mp A.normalized_compact
  let r : ↥N → ↥fullPlane.unit := fun p =>
    ⟨A.ray i q p.val,mem_univ _,A.ray_norm ne h inj p.property⟩
  have test (p : ↥N) := A.ray_test ne h inj (q.isOpenMap_of_finiteDimensional onto)
    hom near p (r p) rfl
  have cr : Continuous r := (A.ray_emb ne h inj).continuous.subtype_mk _
  have ir : Injective r := fun _ _ e => (A.ray_emb ne h inj).injective (congrArg Subtype.val e)
  have eq : range r = sector S := by
    refine Subset.antisymm (range_subset_iff.mpr (fun p => (test p).1)) ?_
    intro b hb
    obtain ⟨p,hp⟩ := A.ray_onto ne h ker onto hom near (A.mid_rep ne h) (s := b.val)
      b.property.2 hb
    exact ⟨p,Subtype.ext hp⟩
  have compact := isCompact_range cr
  rw [eq] at compact
  let e := (cr.isClosedEmbedding ir).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr eq)
  exact ⟨compact,e,fun p => (test p).2⟩

theorem edge_links (localCharts : ∀ {m : R3} (hm : m ∈ A.region), m ∉ interior A.region →
    BoundaryChartAt ((Subtype.val : ↥A.region → R3) ⁻¹' (interior A.region)ᶜ) ⟨m,hm⟩) :
    EdgeLinks A.K A.bound := by
  refine ⟨A.boundary_faces,?_⟩
  intro i w ne h
  obtain ⟨q,ker,onto,S,hom,near⟩ := A.local_cone ne h
  obtain ⟨compact,e,mark⟩ := A.view ne h ker onto hom near
  have op := q.isOpenMap_of_finiteDimensional onto
  obtain ⟨z,hz,_⟩ := A.mid_rep ne h
  have hm : A.mid i w ∈ A.region := hz ▸ A.point_in_region z.property
  have all := sector_all op hom near hm
  by_cases inside : A.mid i w ∈ interior A.region
  · exact .inl ⟨A.mid_interior ne h inside,
      ⟨e.trans ((Homeomorph.setCongr (all.mpr inside)).trans (Homeomorph.Set.univ _))⟩⟩
  obtain ⟨conn,nonempty⟩ := sector_connected op onto hom near hm inside (localCharts hm inside)
  obtain ⟨a,ends⟩ := arc_class compact conn (mt all.mp inside) nonempty
  exact .inr ⟨e.trans a,fun p => (mark p).trans (ends (e p))⟩

theorem exterior_links {F : Radial.Domain → R3} {R : ℝ} (eq : A.region = exterior F R)
    (cf : Continuous F) (hi : InjOn F DoubleTube) (ho : IsOpen (F '' OpenDouble))
    (big : F '' Tube ⊆ Metric.ball (0:R3) R) :
    EdgeLinks (A.presentation eq).K (A.presentation eq).openPartᶜ := by
  have bd : (A.presentation eq).openPartᶜ = A.bound := by
    ext x
    change A.point x.val ∉ inside F R ↔ A.point x.val ∉ interior A.region
    rw [eq,interior_exterior cf]
  rw [bd]
  exact A.edge_links (A.chart_region eq cf hi ho big)

end
end WeakSakuma.Arrangement
end
