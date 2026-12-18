module
public import Mesh
public import StarCells
public import SimplicialLinks
public import FrontierCharts
public import ExteriorBoundary
public import Incidence
public import Ambient
public import LocalCrossing

/-!
# Winding one, the terminal cut and the descent obstruction

The unconditional result is winding_one_cases. The hypotheses needed
for the topological disk conclusion are exposed in disk_from_geometry.
Piecewise linearity of a constructed disk is not asserted here.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function Tower Radial Position
noncomputable section
variable {F : Domain → R3} {m : ℤ} {f : StandardDisk → R3}
  {R : ℝ} {P : Presentation F R}

namespace Presentation.Rise
variable (H : P.Rise f)

theorem top_from_cut (cf : Continuous F) (hi : InjOn F DoubleTube)
    (ho : IsOpen (F '' OpenDouble)) (bound : F '' Tube ⊆ Metric.ball (0:R3) R)
    (h : ProperMap F m f) (em : IsClosedEmbedding (slope F m))
    (edges : Frontier.SimplicialLinks P.K P.openPartᶜ) (cut : MarkedCut H.curve) :
    Spans H.curve H.interiorSet :=
  H.top_disk cf h em cut (H.last.half_boxes H.r (by norm_num) P.dim
    (P.boundary_charts cf hi ho bound) edges.charts)

/-- Properties of the actual terminal space, before any cut or
general position hypothesis. -/
structure Verified (F₀ : Domain → R3) (m₀ : ℤ) : Prop where
  proj : ∀ z, P.e (H.r.q (H.disk z)) = f z
  count : H.j ≤ H.n.choose 2
  simple : IsClosedEmbedding H.curve
  edge : ∀ s, P.e (H.r.q (H.curve s)) = slope F₀ m₀ s
  proper : ∀ z, H.disk z ∈ H.interiorSet ↔ ‖z.val‖ < 1
  isolated : ∀ z w, 1/2 < ‖z.val‖ → H.disk z = H.disk w → z = w
  terminal : ∀ p : ConnectedCover H.B.X, ¬ p.Two
  exactness : Terminal.CoversExact (H.L.piece H.B)
  closed : CompactSpace H.B.X
  connected : ConnectedSpace H.B.X
  localModel : IsLocalHomeomorphOn H.r.q (range H.disk)
  polyhedral : ∃ e : H.B.X → (P.V → ℝ) × (Fin H.n → ℝ), IsClosedEmbedding e ∧
    (∀ x, (e x).1 = (H.r.q x).val) ∧
    ∃ S : Set (Set ((P.V → ℝ) × (Fin H.n → ℝ))), S.Finite ∧
      (∀ s ∈ S, s.Finite ∧ s.ncard ≤ 4) ∧ range e = ⋃ s ∈ S, convexHull ℝ s

theorem verified (h : ProperMap F m f) (em : IsClosedEmbedding (slope F m))
    (b : range f ⊆ Metric.ball (0:R3) R) : H.Verified F m := by
  letI : CompactSpace ↥H.L.block := isCompact_iff_compactSpace.mp H.L.compact
  exact ⟨H.down_disk,H.last.bound,H.embedded h em,fun s =>
    (H.down_disk _).trans (h.boundary s),H.proper h b,H.collar h,H.last.terminal.1,
    H.last.coversExact H.cg (by norm_num) P.dim,H.last.full.compact,H.last.connected H.cg,H.locally,
    H.L.polyhedral H.last.full H.last.tracks H.r (by norm_num) P.dim⟩

/-- In a failing projection no embedding with this projected rim can
admit the required local crossing models. If such an embedding is
triangulated, even arbitrarily small generic perturbations of it must
fail to admit those models. -/
theorem generic_obstruction (cf : Continuous F) (W : H.Breakdown)
    (D : Upstairs W.p (W.A.f ∘ H.rimSource) (regularPart W.r.q P.openPart))
    (M : Mesh (P.e ∘ W.r.q) D)
    {N : Set C(StandardDisk,W.p.E)} (op : IsOpen N)
    (mem : (⟨D.d,D.emb.continuous⟩ : C(StandardDisk,W.p.E)) ∈ N) :
    ∃ E : Upstairs W.p (W.A.f ∘ H.rimSource) (regularPart W.r.q P.openPart),
      (⟨E.d,E.emb.continuous⟩ : C(StandardDisk,W.p.E)) ∈ N ∧
      (∀ z : StandardDisk, M.c < ‖z.val‖ → E.d z = D.d z) ∧ M.Positioned E ∧
      (collisions E.shadow).Nonempty ∧ IsEmpty (BandProjection E.shadow (regularPart W.r.q P.openPart)) := by
  have li := local_image W.start (W.start.good (imageStage_full _)) W.r
  obtain ⟨E,e,b,g⟩ := M.position W.two (P.emb.continuous.comp W.r.cont)
    (li.comp_left P.emb.injective) (P.local_projection cf W.r.q)
    (regularPart_open W.r.cont (P.op cf)) op mem
  refine ⟨E,e,b,g,?_,⟨fun data => W.bad (E.resolved W.two data)⟩⟩
  by_contra no
  exact W.bad (E.simple (fun {z w} h => by
    by_contra ne
    exact no ⟨(z,w),ne,h⟩))

/-- One chart is requested for a single pair in an arbitrarily small
neighborhood. Choosing mutually disjoint charts, pairing the circles
and constructing the new strips are all conclusions of the surgery proof. -/
def LocalCrossings {X : Type} [TopologicalSpace X] [T2Space X]
    {p : ConnectedCover X} {a : T → X} {U : Set X} {q : X → R3}
    {D : Upstairs p a U} (M : Mesh q D) : Prop :=
  ∃ G : Set C(StandardDisk,p.E), IsOpen G ∧ (⟨D.d,D.emb.continuous⟩ : C(StandardDisk,p.E)) ∈ G ∧
    ∀ E : Upstairs p a U, (⟨E.d,E.emb.continuous⟩ : C(StandardDisk,p.E)) ∈ G →
      M.Positioned E → Nonempty (TransverseCircles E.shadow U)

/-- Concrete input needed per step. Only the covers in chains of the
chosen length and with the chosen ends are tested. An embedding in
the cover is already available. We ask for a triangulated representative
and band charts for sufficiently close realizations in general position.
The representative can change away from the boundary. -/
def StepGeometry : Prop :=
  ∀ (i k : ℕ), i + k + 1 = H.j → ∀ (A C : Stage ↥H.L.block),
    Chain DoubleStep (imageStage H.L.stage) A i → Chain DoubleStep C H.B k →
    ∀ (r : Projection H.L.stage A) (p : ConnectedCover A.X), p.Two →
    ∀ u : C.X → p.E, Continuous u → Injective u → (∀ x, p.q (u (C.f x)) = A.f x) →
    ∀ D : Upstairs p (A.f ∘ H.rimSource) (regularPart r.q P.openPart),
      range D.d ⊆ range u → (collisions D.shadow).Nonempty →
    ∃ E : Upstairs p (A.f ∘ H.rimSource) (regularPart r.q P.openPart),
      (∀ s, E.d (diskBoundary s) = D.d (diskBoundary s)) ∧
      ∃ M : Mesh (P.e ∘ r.q) E, LocalCrossings M

theorem disk_from_geometry (cf : Continuous F) (hi : InjOn F DoubleTube)
    (ho : IsOpen (F '' OpenDouble)) (bound : F '' Tube ⊆ Metric.ball (0:R3) R)
    (h : ProperMap F m f) (em : IsClosedEmbedding (slope F m))
    (edges : Frontier.SimplicialLinks P.K P.openPartᶜ)
    (cut : MarkedCut H.curve) (steps : H.StepGeometry) : ExteriorDisk F m ∧ CoreDisk F := by
  have top := H.top_from_cut cf hi ho bound h em edges cut
  rcases H.exterior_or_failure h top with yes | other
  · exact ⟨yes,core_of_exterior cf hi h yes⟩
  obtain ⟨W⟩ := other
  obtain ⟨_,_,ne,_⟩ := H.at_failure h em W
  obtain ⟨D,_,M,N,on',mem,bands⟩ := steps W.i W.k W.count W.A W.C W.start W.finish
    W.r W.p W.two W.u W.cu W.iu W.projects W.up W.retained ne
  obtain ⟨E,e,_,g,_,no⟩ := H.generic_obstruction cf W D M on' mem
  obtain ⟨curves⟩ := bands E e g
  exact (no.false (curves.bands W.two E.emb.isEmbedding).some).elim

end Presentation.Rise

/-- No geometric side conditions on the input loops. After the radius
is chosen the conclusions apply to every supplied presentation.
The alternative is between an embedded exterior disk and two precise
geometric obstructions at the terminal level or on descent. -/
theorem winding_one_cases (cf : Continuous F) (hi : InjOn F DoubleTube)
    (ho : IsOpen (F '' OpenDouble)) (total : TotalOne (OnePoint.some ∘ F)) :
    ∃ m f, ProperMap F m f ∧ IsClosedEmbedding (slope F m) ∧
    ∃ R₀ : ℝ, ∀ R ≥ R₀, F '' Tube ∪ range f ⊆ Metric.ball (0:R3) R ∧
      range f ⊆ exterior F R ∧ ∀ P : Presentation F R, ∃ H : P.Rise f,
        H.Verified F m ∧ (Frontier.SimplicialLinks P.K P.openPartᶜ →
          (ExteriorDisk F m ∧ CoreDisk F) ∨ IsEmpty (MarkedCut H.curve) ∨
            (Spans H.curve H.interiorSet ∧ Nonempty H.Breakdown ∧ ¬ H.StepGeometry)) := by
  obtain ⟨m,f,h,em,R₀,r⟩ := (winding_one_exterior cf hi ho).mp total
  refine ⟨m,f,h,em,R₀,fun R hr => ?_⟩
  obtain ⟨b,s,rise⟩ := r R hr
  refine ⟨b,s,fun P => ?_⟩
  obtain ⟨H⟩ := rise P
  refine ⟨H,H.verified h em (subset_union_right.trans b),fun edges => ?_⟩
  by_cases d : ExteriorDisk F m
  · exact .inl ⟨d,core_of_exterior cf hi h d⟩
  right
  by_cases M : Nonempty (MarkedCut H.curve)
  · obtain ⟨cut⟩ := M
    have b' : F '' Tube ⊆ Metric.ball (0:R3) R := subset_union_left.trans b
    have top := H.top_from_cut cf hi ho b' h em edges cut
    exact .inr ⟨top,(H.exterior_or_failure h top).resolve_left d,
      fun steps => d (H.disk_from_geometry cf hi ho b' h em edges cut steps).1⟩
  exact .inl ⟨fun cut => M ⟨cut⟩⟩

/-- Conditional topological conclusion. The input to geometry is just
the selected proper filling and a lower bound on the box size. One
finite presentation, one marked cut and one tower suffice. -/
theorem winding_one_disks (cf : Continuous F) (hi : InjOn F DoubleTube)
    (ho : IsOpen (F '' OpenDouble)) (total : TotalOne (OnePoint.some ∘ F))
    (geometry : ∀ m f, ProperMap F m f → IsClosedEmbedding (slope F m) →
      ∀ R₀ : ℝ, (∀ R ≥ R₀, F '' Tube ∪ range f ⊆ Metric.ball (0:R3) R ∧ range f ⊆ exterior F R) →
      ∃ R ≥ R₀, ∃ P : Presentation F R, Frontier.SimplicialLinks P.K P.openPartᶜ ∧
        ∃ H : P.Rise f, Nonempty (MarkedCut H.curve) ∧ H.StepGeometry) :
    (∃ m, IsClosedEmbedding (slope F m) ∧ ExteriorDisk F m) ∧ CoreDisk F := by
  obtain ⟨m,f,h,em,R₀,r⟩ := (winding_one_exterior cf hi ho).mp total
  obtain ⟨R,b,P,edges,H,⟨cut⟩,steps⟩ := geometry m f h em R₀
    (fun R le => ⟨(r R le).1,(r R le).2.1⟩)
  obtain ⟨d,k⟩ := H.disk_from_geometry cf hi ho
    (subset_union_left.trans (r R b).1) h em edges cut steps
  exact ⟨⟨m,em,d⟩,k⟩

end
end WeakSakuma
end
