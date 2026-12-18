module

public import StarTarget
public import Link
public import Relative

/-!
# Boundary charts on the levels of a tower of truncated stars

The boundary at each level is the complement of the points with a full
projection chart and interior image. Near a point without a full chart,
the incident star coordinates identify the new part of the boundary
with a zero section. Its intersection with the old boundary is a corner.
-/
@[expose] public section
namespace WeakSakuma.StarGraph
open Set Function Topology Tower
noncomputable section

variable {V : Type} [Fintype V] {K : Tower.Complex V} {f : StandardDisk → ↥K.points}
    {a : ℝ} {n m : ℕ} (L : StarGraph K f a n)
    {B : Stage ↥L.block} {O : Set ↥K.points}

/-- An atlas on the boundary follows from the starting atlas and the
two-dimensional charts on the transverse sections through tied labels.
No charts on any intermediate level appear among the hypotheses. -/
theorem boundary_charts_of_sections (full : Full B)
    (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) (large : ∀ y : ↥K.points, ∃ w, a < y.val w)
    (old : HasBoundaryCharts Oᶜ)
    (support : ∀ y z : ↥K.points, (∀ i, y.val i = 0 ↔ z.val i = 0) →
      (y ∈ Oᶜ ↔ z ∈ Oᶜ))
    (sections : ∀ A : Finset V, ∀ hA : A.Nonempty, ∀ y : ↥(Frontier.face K A hA a),
      (∀ i ∈ A, y.val.val i = a) → SectionChart (Subtype.val ⁻¹' Oᶜ) y) :
    HasBoundaryCharts (regularPart r.q O)ᶜ := by
  intro x hx
  by_cases reg : ∃ e : OpenPartialHomeomorph B.X ↥K.points, x ∈ e.source ∧ r.q = e
  · have xb : r.q x ∈ Oᶜ := fun h => hx ⟨h,reg⟩
    obtain ⟨e,src,eq⟩ := reg
    refine BoundaryChartAt.pullback (e := e) (D := Oᶜ) src ?_ ?_
    · intro y hy
      rw [← show r.q y = e y from congrFun eq y]
      exact ⟨fun h h' => h ⟨h',e,hy,eq⟩,fun h h' => h h'.1⟩
    rw [← show r.q x = e x from congrFun eq x]
    exact old _ xb
  let A := L.labels B x
  have hA : A.Nonempty := L.labels_nonempty full x
  have tied : ∀ i ∈ A, (r.q x).val i = a := L.labels_eq_of_irregular full tr r large x reg
  obtain ⟨w,hw⟩ := large (r.q x)
  obtain ⟨U,ou,xu,W,ow,k,ht,cut,supp,center⟩ := Frontier.chart A hA L.pos (r.q x) tied w hw
  have model := L.chart tr r x
  rw [L.target_region x] at model
  obtain ⟨e,proj⟩ := model
  let F : Set ↥(Frontier.region K A a) :=
    {p | p.val ∈ Oᶜ ∨ Frontier.height A hA a p.val.val = 0}
  have nb := L.incident_neighborhood full x
  refine BoundaryChartAt.of_subspace (D := F) isOpen_interior nb interior_subset e ?_ ?_
  · intro p hp
    change ¬ (r.q p.val ∈ O ∧ ∃ d : OpenPartialHomeomorph B.X ↥K.points,
      p.val ∈ d.source ∧ r.q = d) ↔
      (e p).val ∈ Oᶜ ∨ Frontier.height A hA a (e p).val.val = 0
    have nn := (Frontier.mem_region A hA a (e p).val).mp (e p).property
    rw [L.regular_nearby_iff full tr r large x p.val hp,← proj p]
    constructor
    · intro h
      by_cases o : (e p).val ∈ O
      · exact .inr (le_antisymm (le_of_not_gt (fun lt => h ⟨o,lt⟩)) nn)
      exact .inl o
    rintro (h|h) ⟨o,lt⟩
    · exact h o
    exact lt.ne' h
  let z := e ⟨x,interior_subset nb⟩
  have ex : z.val = r.q x := proj _
  have zu : z.val ∈ U := by rw [ex]; exact xu
  refine BoundaryChartAt.of_product_model (z := z) (D := Subtype.val ⁻¹' Oᶜ) ou zu ow k cut ?_ ?_
  · intro p hp
    rw [ht]
    exact or_congr (support _ _ (supp p)).symm Iff.rfl
  apply sections A hA
  rw [(center ⟨z.val,zu⟩ ex).1]
  exact tied

/-- Boundary charts at every stage from the original boundary charts
and the cones on the edge links of the original complex. -/
theorem boundary_charts (full : Full B)
    (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) (large : ∀ y : ↥K.points, ∃ w, a < y.val w)
    (old : HasBoundaryCharts Oᶜ) (edges : Frontier.EdgeCharts K Oᶜ) :
    HasBoundaryCharts (regularPart r.q O)ᶜ := by
  refine L.boundary_charts_of_sections full tr r large old edges.support ?_
  intro A hA y hy
  obtain ⟨w,hw⟩ := large y.val
  exact Frontier.section_of_edges edges A hA L.pos y hy w hw

variable {L}

theorem Last.half_boxes (h : L.Last B m) (r : Projection L.stage B)
    (small : a < 1/4) (dim : ∀ x ∈ K.points, ({v | x v ≠ 0} : Set V).ncard ≤ 4)
    (old : HasBoundaryCharts Oᶜ) (edges : Frontier.EdgeCharts K Oᶜ) :
    HasHalfBoxes (regularPart r.q O)ᶜ :=
  (L.boundary_charts h.full h.tracks r (large_coordinate L.pos small dim) old edges).boxes

end
end WeakSakuma.StarGraph
end
