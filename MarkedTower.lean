module
public import ArrLinks
public import MarkedComplex
public import Sweep

/-!
# An exterior triangulation containing the prescribed slope

The order complex of sign faces realizes the entire exterior. The
slope is a full subcomplex of dimension at most one. No triangulation,
choice of edge links or boundary atlas is required as input.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function Tower Radial
noncomputable section
variable {F : Domain → R3} {m : ℤ} {f : StandardDisk → R3}
  {R : ℝ} {P : Presentation F R}

structure Presentation.Adapted (P : Presentation F R) (m : ℤ) : Prop where
  affine : ∃ v : P.V → R3, ∀ x, P.e x = ∑ i, x.val i • v i
  links : Frontier.EdgeLinks P.K P.openPartᶜ
  graph : ∃ W : Set P.V, ∀ x, P.e x ∈ range (slope F m) ↔ ∀ i, x.val i ≠ 0 → i ∈ W
  small : ∀ x, P.e x ∈ range (slope F m) → ({i | x.val i ≠ 0} : Set P.V).ncard ≤ 2

theorem Presentation.Adapted.faces (ad : P.Adapted m) (x y : ↥P.K.points)
    (p : P.e x ∈ range (slope F m)) (sub : ∀ v, x.val v = 0 → y.val v = 0) :
    P.e y ∈ range (slope F m) := by
  obtain ⟨_,g⟩ := ad.graph
  exact (g y).mpr (fun v hv => (g x).mp p v (mt (sub v) hv))

theorem adapted_presentation (cf : Continuous F) (hi : InjOn F DoubleTube)
    (ho : IsOpen (F '' OpenDouble)) (pl : ChartFormulas F)
    (big : F '' Tube ⊆ Metric.ball (0:R3) R) (m : ℤ) :
    ∃ P : Presentation F R, P.Adapted m := by
  obtain ⟨J,inst,A,eq,_,sat⟩ := marked_arrangement cf hi ho pl R m
  exact ⟨A.presentation eq,⟨A.center,fun _ => rfl⟩,A.exterior_links eq cf hi ho big,
    ⟨{i | A.center i ∈ range (slope F m)},fun x => A.point_marked_iff sat x.property⟩,
    fun x p => A.marked_dim (slope_polygonal cf pl m) sat x.property p⟩

namespace Presentation.Rise
variable (H : P.Rise f)

theorem atlas (cf : Continuous F) (hi : InjOn F DoubleTube)
    (ho : IsOpen (F '' OpenDouble)) (big : F '' Tube ⊆ Metric.ball (0:R3) R)
    (ad : P.Adapted m) : HasBoundaryCharts H.interiorSetᶜ :=
  H.L.boundary_charts H.last.full H.last.tracks H.r
    (StarGraph.large_coordinate H.L.pos (by norm_num) P.dim)
    (P.boundary_charts cf hi ho big) ad.links.charts

/-- The push into the interior works even if there are additional
contacts with the boundary away from the prescribed curve. -/
theorem push_top (cf : Continuous F) (charts : HasBoundaryCharts H.interiorSetᶜ)
    (top : Spans H.curve univ) : Spans H.curve H.interiorSet := by
  letI : CompactSpace ↥H.L.block := isCompact_iff_compactSpace.mp H.L.compact
  letI : CompactSpace H.B.X := H.last.full.compact
  obtain ⟨d,emb,bd,_⟩ := top
  obtain ⟨g,eg,bg,hg⟩ := push_disk (H.interior_open cf).isClosed_compl charts.boxes emb.isEmbedding
  exact ⟨g,eg,fun s => (bg s).trans (bd s),fun z hz => not_not.mp (hg z hz)⟩

theorem descend_steps (cf : Continuous F) (h : ProperMap F m f)
    (em : IsClosedEmbedding (slope F m)) (top : Spans H.curve H.interiorSet)
    (steps : H.StepGeometry) : ExteriorDisk F m := by
  rcases H.exterior_or_failure h top with yes | other
  · exact yes
  obtain ⟨W⟩ := other
  obtain ⟨_,_,ne,_⟩ := H.at_failure h em W
  obtain ⟨D,_,M,N,on',mem,bands⟩ := steps W.i W.k W.count W.A W.C W.start W.finish
    W.r W.p W.two W.u W.cu W.iu W.projects W.up W.retained ne
  obtain ⟨E,e,_,g,_,no⟩ := H.generic_obstruction cf W D M on' mem
  obtain ⟨curves⟩ := bands E e g
  exact (no.false (curves.bands W.two E.emb.isEmbedding).some).elim

theorem alternatives (cf : Continuous F) (hi : InjOn F DoubleTube) (h : ProperMap F m f)
    (em : IsClosedEmbedding (slope F m)) (charts : HasBoundaryCharts H.interiorSetᶜ) :
    (ExteriorDisk F m ∧ CoreDisk F) ∨
    (IsEmpty (MarkedCut H.curve) ∧ ¬ Spans H.curve univ) ∨
    (Spans H.curve H.interiorSet ∧ Nonempty H.Breakdown ∧ ¬ H.StepGeometry) := by
  by_cases d : ExteriorDisk F m
  · exact .inl ⟨d,core_of_exterior cf hi h d⟩
  right
  by_cases top : Spans H.curve univ
  · have disk := H.push_top cf charts top
    exact .inr ⟨disk,(H.exterior_or_failure h disk).resolve_left d,
      fun steps => d (H.descend_steps cf h em disk steps)⟩
  left
  refine ⟨⟨fun cut => ?_⟩,top⟩
  obtain ⟨g,eg,hg,_⟩ := H.top_disk cf h em cut charts.boxes
  exact top ⟨g,eg,hg,fun _ _ => mem_univ _⟩

end Presentation.Rise

theorem winding_one_marked_tower (cf : Continuous F) (hi : InjOn F DoubleTube)
    (ho : IsOpen (F '' OpenDouble)) (pl : ChartFormulas F)
    (total : TotalOne (OnePoint.some ∘ F)) :
    ∃ m f, ProperMap F m f ∧ IsClosedEmbedding (slope F m) ∧
    ∃ R₀ : ℝ, ∀ R ≥ R₀, F '' Tube ∪ range f ⊆ Metric.ball (0:R3) R ∧
      range f ⊆ exterior F R ∧ ∃ P : Presentation F R, P.Adapted m ∧
        ∀ H : P.Rise f, H.Verified F m ∧ HasBoundaryCharts H.interiorSetᶜ ∧
        ((ExteriorDisk F m ∧ CoreDisk F) ∨
          (IsEmpty (MarkedCut H.curve) ∧ ¬ Spans H.curve univ) ∨
          (Spans H.curve H.interiorSet ∧ Nonempty H.Breakdown ∧ ¬ H.StepGeometry)) := by
  obtain ⟨m,f,h,em,R₀,r⟩ := (winding_one_exterior cf hi ho).mp total
  refine ⟨m,f,h,em,R₀,fun R hr => ?_⟩
  obtain ⟨b,s,_⟩ := r R hr
  have big : F '' Tube ⊆ Metric.ball (0:R3) R := subset_union_left.trans b
  obtain ⟨P,ad⟩ := adapted_presentation cf hi ho pl big m
  refine ⟨b,s,P,ad,fun H => ?_⟩
  have charts := H.atlas cf hi ho big ad
  exact ⟨H.verified h em (subset_union_right.trans b),charts,H.alternatives cf hi h em charts⟩

end
end WeakSakuma
end
