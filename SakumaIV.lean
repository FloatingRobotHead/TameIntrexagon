module
public import SideMap
public import PolygonalFailure

/-!
# Winding one gives embedded disks at the top of the tower

There is no terminal cut or terminal disk hypothesis here. The
uppermost lifted slope bounds two disks in the boundary meeting
exactly along that slope. A further embedding has its open disk
in the interior. This last embedding is topological.

The final theorems separate the remaining questions about PL
replacement and crossing neighborhoods at lower levels.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology Tower Radial Terminal Position
noncomputable section
variable {F : Domain → R3} {m : ℤ} {f : StandardDisk → R3} {R : ℝ} {P : Presentation F R}

namespace Presentation.Rise
variable (H : P.Rise f)

def AffineSide (g : StandardDisk → H.B.X) : Prop :=
  ∃ M : TriangleMap (P.e ∘ H.r.q ∘ g), ∀ x : ↥M.K.points,
    InjOn (Position.affine (K := M.K) M.v)
      {p : ↥M.K.points | ∀ i, x.val i = 0 → p.val i = 0}

structure TerminalResult (m : ℤ) : Prop where
  verified : H.Verified F m
  charts : HasBoundaryCharts H.interiorSetᶜ
  sides : H.TwoDisks
  realization : ∃ (D : H.Triangulation) (N : D.Numbering) (A B : Finset (Fin N.sk.f)), N.Pair A B ∧
    ∀ g : StandardDisk → H.B.X, IsClosedEmbedding g →
      (range g = N.support A ∨ range g = N.support B) → H.AffineSide g
  proper : Spans H.curve H.interiorSet

theorem finish_top (cf : Continuous F) (h : ProperMap F m f)
    (em : IsClosedEmbedding (slope F m)) (ad : P.Adapted m) (v : H.Verified F m)
    (charts : HasBoundaryCharts H.interiorSetᶜ) : H.TerminalResult m := by
  obtain ⟨D⟩ := H.triangulate cf h em ad
  obtain ⟨N⟩ := D.numbering
  obtain ⟨A,B,pair⟩ := N.pair cf ad v charts
  obtain ⟨two,proper⟩ := H.terminal_disks cf h em ad v charts
  refine ⟨v,charts,two,⟨D,N,A,B,pair,?_⟩,proper⟩
  rintro g eg (r|r)
  · exact Triangulation.Numbering.side_map cf ad eg r
  · exact Triangulation.Numbering.side_map cf ad eg r

/-- The zero-step case has no descent problem. -/
theorem zero_disks (cf : Continuous F) (hi : InjOn F DoubleTube) (h : ProperMap F m f)
    (a : H.TerminalResult m) (zero : H.j = 0) : ExteriorDisk F m ∧ CoreDisk F := by
  have ext := H.zero h a.proper zero
  exact ⟨ext,core_of_exterior cf hi h ext⟩

theorem positive_failure (cf : Continuous F) (h : ProperMap F m f)
    (em : IsClosedEmbedding (slope F m)) (a : H.TerminalResult m)
    (no : ¬ ExteriorDisk F m) :
    0 < H.j ∧ ¬ H.StepGeometry ∧ ∃ W : H.Breakdown,
      (¬ TriangleReplace W ∧ ¬ CoverReplace W) ∨ PolygonalFailure W := by
  obtain ⟨W⟩ := (H.exterior_or_failure h a.proper).resolve_left no
  have ht := (H.at_failure h em W).1
  refine ⟨by omega,fun steps => no (H.descend_steps cf h em a.proper steps),W,?_⟩
  by_cases rep : TriangleReplace W
  · exact .inr (polygonal_of_triangle cf h em W rep)
  exact .inl ⟨rep,fun r => rep (triangle_of_square h em W r)⟩

end Presentation.Rise

/-- Unconditional terminal theorem from the original winding and tube hypotheses. -/
theorem winding_one_terminal (cf : Continuous F) (hi : InjOn F DoubleTube)
    (ho : IsOpen (F '' OpenDouble)) (pl : ChartFormulas F)
    (total : TotalOne (OnePoint.some ∘ F)) :
    ∃ m f, ProperMap F m f ∧ IsClosedEmbedding (slope F m) ∧
    ∃ R₀ : ℝ, ∀ R ≥ R₀, F '' Tube ∪ range f ⊆ Metric.ball (0:R3) R ∧
      range f ⊆ exterior F R ∧ ∃ P : Presentation F R, P.Adapted m ∧
      Nonempty (P.Rise f) ∧ ∀ H : P.Rise f, H.TerminalResult m := by
  obtain ⟨m,f,h,em,R₀,r⟩ := winding_one_marked_tower cf hi ho pl total
  refine ⟨m,f,h,em,R₀,fun R hr => ?_⟩
  obtain ⟨b,s,P,ad,all⟩ := r R hr
  exact ⟨b,s,P,ad,P.rise h.cont s,fun H =>
    H.finish_top cf h em ad (all H).1 (all H).2.1⟩

open Presentation.Rise in
theorem winding_one_cases_IV (cf : Continuous F) (hi : InjOn F DoubleTube)
    (ho : IsOpen (F '' OpenDouble)) (pl : ChartFormulas F)
    (total : TotalOne (OnePoint.some ∘ F)) :
    Conclusion F ∨ ∃ (m : ℤ) (f : StandardDisk → R3) (R : ℝ)
      (P : Presentation F R) (H : P.Rise f),
      ProperMap F m f ∧ IsClosedEmbedding (slope F m) ∧
      F '' Tube ∪ range f ⊆ Metric.ball (0:R3) R ∧
      P.Adapted m ∧ H.TerminalResult m ∧ ¬ Nonempty (SlopeSquare F m) ∧
      ((ExteriorDisk F m ∧ CoreDisk F ∧ ¬ PLReplace id (slope F m) (F '' Tube)ᶜ) ∨
        (0 < H.j ∧ ¬ H.StepGeometry ∧ ∃ W : H.Breakdown,
          (¬ TriangleReplace W ∧ ¬ CoverReplace W) ∨ PolygonalFailure W)) := by
  by_cases c : Conclusion F
  · exact .inl c
  obtain ⟨m,f,h,em,R,r⟩ := winding_one_terminal cf hi ho pl total
  obtain ⟨b,_,P,ad,⟨H⟩,a⟩ := r R le_rfl
  have n : ¬ Nonempty (SlopeSquare F m) :=
    fun x => c ((conclusion_iff_square cf hi pl).mpr ⟨m,x⟩)
  refine .inr ⟨m,f,R,P,H,h,em,b,ad,a H,n,?_⟩
  by_cases d : ExteriorDisk F m
  · exact .inl ⟨d,core_of_exterior cf hi h d,fun rep => n (replace_base rep d)⟩
  exact .inr (H.positive_failure cf h em (a H) d)

/-- The former conditional proof with its terminal hypothesis discharged. -/
theorem winding_one_IV (cf : Continuous F) (hi : InjOn F DoubleTube)
    (ho : IsOpen (F '' OpenDouble)) (pl : ChartFormulas F)
    (total : TotalOne (OnePoint.some ∘ F))
    (descent : ∀ m f R (P : Presentation F R) (H : P.Rise f), ProperMap F m f →
      P.Adapted m → H.TerminalResult m → 0 < H.j → Nonempty H.Breakdown → H.StepGeometry)
    (realize : ∀ m, ExteriorDisk F m → Nonempty (SlopeSquare F m)) :
    Conclusion F := by
  rcases winding_one_cases_IV cf hi ho pl total with c|⟨m,f,R,P,H,h,_,_,ad,a,n,ob⟩
  · exact c
  exfalso
  rcases ob with ⟨d,_⟩|⟨j,steps,W,_⟩
  · exact n (realize m d)
  exact steps (descent m f R P H h ad a j ⟨W⟩)

namespace Presentation.Rise
variable {H : P.Rise f}

/-- Crossing neighborhoods are needed only for positioned disks over
a failed step with the actual lifted boundary. The finite segment
description is provided to the construction. -/
def PolygonCharts (W : H.Breakdown) : Prop :=
  ∀ (D : OverDisk W) (M : Mesh (P.e ∘ W.r.q) D) (E : OverDisk W),
    (∀ s, E.d (diskBoundary s) = W.up.d (diskBoundary s)) → M.Positioned E →
    (collisions E.shadow).Nonempty → IsCompact (collisions E.shadow) →
    AtMostTwo E.shadow → IsLocallyInjective E.shadow →
    Segments (doubleCoords M.coord E.shadow) →
    Nonempty (TransverseCircles E.shadow (regularPart W.r.q P.openPart))

theorem rule_out_failure (W : H.Breakdown) (charts : PolygonCharts W) :
    ¬ PolygonalFailure W := by
  rintro ⟨D,M,E,b,pos,ne,co,t,l,s,n⟩
  exact (charts D M E b pos ne co t l s).elim n.false

end Presentation.Rise

open Presentation.Rise in
/-- A second reduction. A triangulated representative at each obstruction
and local crossing charts for positioned representatives suffice for
descent. At the base we need the PL square for the given parametrization. -/
theorem winding_one_from_polygons (cf : Continuous F) (hi : InjOn F DoubleTube)
    (ho : IsOpen (F '' OpenDouble)) (pl : ChartFormulas F)
    (total : TotalOne (OnePoint.some ∘ F))
    (cover : ∀ m f R (P : Presentation F R) (H : P.Rise f), ProperMap F m f →
      P.Adapted m → H.TerminalResult m → 0 < H.j → ∀ W : H.Breakdown,
      TriangleReplace W ∧ PolygonCharts W)
    (base : ∀ m, IsClosedEmbedding (slope F m) → PLReplace id (slope F m) (F '' Tube)ᶜ) :
    Conclusion F := by
  rcases winding_one_cases_IV cf hi ho pl total with c|⟨m,f,R,P,H,h,em,_,ad,a,_,ob⟩
  · exact c
  exfalso
  rcases ob with ⟨_,_,n⟩|⟨j,_,W,bad⟩
  · exact n (base m em)
  obtain ⟨tri,charts⟩ := cover m f R P H h ad a j W
  exact bad.elim (fun n => n.1 tri) (rule_out_failure W charts)

end
end WeakSakuma
end
