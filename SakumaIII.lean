module
public import ChainConnected
public import ProjectCells

/-!
# Winding one on a triangulated terminal level

Theorem winding_one_chain takes just the tube hypotheses and the total
winding condition. Its filling is a finite mod-two chain. The requested
embedded PL disk is stronger. Theorem winding_one_cases_III describes
the residual obstructions, and winding_one_III is conditional on the
three remaining constructions.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Tower Radial Terminal
noncomputable section
variable {F : Domain → R3} {m : ℤ} {f : StandardDisk → R3} {R : ℝ} {P : Presentation F R}

namespace Presentation.Rise
variable (H : P.Rise f)

/-- All statements here concern the same terminal space, triangulation,
edge enumeration and chain. Triangle multiplicities are counted before
projection back to the exterior. -/
structure Filled (m : ℤ) : Prop where
  verified : H.Verified F m
  charts : HasBoundaryCharts H.interiorSetᶜ
  data : ∃ (D : H.Triangulation) (N : D.Numbering) (B : Finset (Fin N.sk.f)),
    N.sk.VertexJoined ∧ N.sk.AllExact ∧
    N.ChainFilling B ∧
    (∀ C : Finset (Fin N.sk.f), C.Nonempty → C ⊂ B →
      ∃ i ∉ N.rimEdges, ∃ t ∈ C, ∃ u ∈ B \ C, i ∈ N.sk.sidesOf t ∧ i ∈ N.sk.sidesOf u) ∧
    (range H.curve = ⋃ i ∈ N.rimEdges, D.traceEdge N.sk N.v i) ∧
    (range (slope F m) = (P.e ∘ H.r.q) '' (⋃ i ∈ N.rimEdges, D.traceEdge N.sk N.v i)) ∧
    (∃ v : D.V → R3, ∀ x : ↥D.K.points, P.e (H.r.q (D.e x)) = ∑ i, x.val i • v i) ∧
    (∀ x : ↥D.K.points, Set.InjOn (P.e ∘ H.r.q ∘ D.e)
      {p : ↥D.K.points | ∀ i, x.val i = 0 → p.val i = 0})

theorem filled (cf : Continuous F) (h : ProperMap F m f) (em : IsClosedEmbedding (slope F m))
    (ad : P.Adapted m) (v : H.Verified F m) (charts : HasBoundaryCharts H.interiorSetᶜ) :
    H.Filled m := by
  obtain ⟨D⟩ := H.triangulate cf h em ad
  obtain ⟨N⟩ := D.numbering
  obtain ⟨B,b⟩ := N.fill v.simple
  have eq := D.edge_trace N.sk N.v N.nerve v.simple
  refine ⟨v,charts,D,N,B,N.joined,N.exactness,b,b.connected v.simple,eq,?_,
    D.project_cells cf ad⟩
  have map : (P.e ∘ H.r.q) ∘ H.curve = slope F m := funext v.edge
  rw [← show range H.curve = ⋃ i ∈ N.rimEdges, D.traceEdge N.sk N.v i from eq,
    ← range_comp,map]

end Presentation.Rise

/-- A conclusion from the original winding hypothesis, without an
assumed exterior triangulation, terminal cut, or descent hypothesis. -/
theorem winding_one_chain (cf : Continuous F) (hi : InjOn F DoubleTube)
    (ho : IsOpen (F '' OpenDouble)) (pl : ChartFormulas F)
    (total : TotalOne (OnePoint.some ∘ F)) :
    ∃ m f, ProperMap F m f ∧ IsClosedEmbedding (slope F m) ∧
    ∃ R₀ : ℝ, ∀ R ≥ R₀, F '' Tube ∪ range f ⊆ Metric.ball (0:R3) R ∧
      range f ⊆ exterior F R ∧ ∃ P : Presentation F R, P.Adapted m ∧
      Nonempty (P.Rise f) ∧ ∀ H : P.Rise f, H.Filled m := by
  obtain ⟨m,f,h,em,R₀,r⟩ := winding_one_marked_tower cf hi ho pl total
  refine ⟨m,f,h,em,R₀,fun R hr => ?_⟩
  obtain ⟨b,s,P,ad,all⟩ := r R hr
  exact ⟨b,s,P,ad,P.rise h.cont s,fun H =>
    H.filled cf h em ad (all H).1 (all H).2.1⟩

theorem winding_one_cases_III (cf : Continuous F) (hi : InjOn F DoubleTube)
    (ho : IsOpen (F '' OpenDouble)) (pl : ChartFormulas F)
    (total : TotalOne (OnePoint.some ∘ F)) :
    Conclusion F ∨ ∃ (m : ℤ) (f : StandardDisk → R3) (R : ℝ)
      (P : Presentation F R) (H : P.Rise f),
      ProperMap F m f ∧ IsClosedEmbedding (slope F m) ∧
      F '' Tube ∪ range f ⊆ Metric.ball (0:R3) R ∧
      P.Adapted m ∧ H.Filled m ∧ ¬ Nonempty (SlopeSquare F m) ∧
      ((ExteriorDisk F m ∧ CoreDisk F) ∨
        (IsEmpty (MarkedCut H.curve) ∧ ¬ Spans H.curve univ) ∨
        (Spans H.curve H.interiorSet ∧ Nonempty H.Breakdown ∧ ¬ H.StepGeometry)) := by
  by_cases c : Conclusion F
  · exact .inl c
  obtain ⟨m,f,h,em,R,r⟩ := winding_one_chain cf hi ho pl total
  obtain ⟨b,_,P,ad,⟨H⟩,a⟩ := r R le_rfl
  exact .inr ⟨m,f,R,P,H,h,em,b,ad,a H,
    fun x => c ((conclusion_iff_square cf hi pl).mpr ⟨m,x⟩),
    H.alternatives cf hi h em (a H).charts⟩

/-- Conditional result. The terminal argument only needs a disk in the
whole level. Either a cut or another construction of that disk suffices.
No normal neighborhood of the final square is assumed. -/
theorem winding_one_III (cf : Continuous F) (hi : InjOn F DoubleTube)
    (ho : IsOpen (F '' OpenDouble)) (pl : ChartFormulas F)
    (total : TotalOne (OnePoint.some ∘ F))
    (terminal : ∀ m f R (P : Presentation F R) (H : P.Rise f), ProperMap F m f →
      P.Adapted m → H.Filled m → Nonempty (MarkedCut H.curve) ∨ Spans H.curve univ)
    (descent : ∀ m f R (P : Presentation F R) (H : P.Rise f), ProperMap F m f →
      P.Adapted m → H.Filled m → Spans H.curve H.interiorSet →
      Nonempty H.Breakdown → H.StepGeometry)
    (realize : ∀ m, ExteriorDisk F m → Nonempty (SlopeSquare F m)) :
    Conclusion F := by
  rcases winding_one_cases_III cf hi ho pl total with c|⟨m,f,R,P,H,h,_,_,ad,v,no,ob⟩
  · exact c
  exfalso
  rcases ob with ⟨d,_⟩|⟨empty,none⟩|⟨disk,bad,steps⟩
  · exact no (realize m d)
  · rcases terminal m f R P H h ad v with cut|top
    · exact cut.elim empty.false
    exact none top
  exact steps (descent m f R P H h ad v disk bad)

end
end WeakSakuma
end
