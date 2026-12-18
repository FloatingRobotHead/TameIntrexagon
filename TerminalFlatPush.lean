module
public import PeakClear
public import VertexDisk
public import PeakCone
public import PeakFace
public import PeakMarked
public import FlatTerminal

/-!
# Moving the marked boundary disk into the interior

The link of each boundary vertex has a square parametrization. Its cone
identifies the closed star with a pyramid whose side is the boundary.
Vertical displacement vanishes on the base and along the marked rays.
These finitely many embeddings preserve the prescribed rim and the
finite plane cover of every disk they move.
-/
@[expose] public section
namespace WeakSakuma.Presentation.Rise
open Set Function Topology Radial Tower Terminal
open scoped Classical
noncomputable section
variable {F : Domain → R3} {m : ℤ} {f : StandardDisk → R3} {R : ℝ}
  {P : Presentation F R} {H : P.Rise f}

namespace Triangulation
variable (D : H.Triangulation)

theorem clear_vertex (cf : Continuous F) (ad : P.Adapted m)
    (charts : HasBoundaryCharts H.interiorSetᶜ) (sub : range H.curve ⊆ H.interiorSetᶜ)
    (v : D.V) {W : Set D.V}
    (bd : ∀ x, D.e x ∈ H.interiorSetᶜ ↔ ∀ i, x.val i ≠ 0 → i ∈ W) (hv : v ∈ W) :
    FlatCleared (P.e ∘ H.r.q) H.interiorSetᶜ (range H.curve) (D.star v) := by
  obtain ⟨b,eb,rb,rim,form⟩ := D.vertex_disk cf ad charts v bd hv
  obtain ⟨j,ej,rj,cone,star⟩ := D.peak_cone v b eb rb
  obtain ⟨fj,side⟩ := D.peak_face cf ad v bd hv b eb rim form j cone
  have mem (p) : j p ∈ D.closedStar v := rj ▸ mem_range_self p
  have inj : Injective ((P.e ∘ H.r.q) ∘ j) :=
    fun x y eq => ej.injective (D.closedStar_inj cf ad v (mem x) (mem y) eq)
  have int : D.star v ⊆ interior (range j) := by
    rw [rj]
    exact interior_maximal (fun x hx => ⟨x,hx,fun _ h => h⟩) (D.K.star_open D.e v)
  exact peak_clear ej.isEmbedding fj ((P.emb.continuous.comp H.r.cont).comp ej.continuous)
    inj side star int sub (D.marked_rays v b eb.injective j cone)

include D in
theorem clear_boundary (cf : Continuous F) (ad : P.Adapted m)
    (charts : HasBoundaryCharts H.interiorSetᶜ) (sub : range H.curve ⊆ H.interiorSetᶜ) :
    FlatCleared (P.e ∘ H.r.q) H.interiorSetᶜ (range H.curve) H.interiorSetᶜ := by
  obtain ⟨W,bd⟩ := D.boundary
  have covered : H.interiorSetᶜ ⊆ ⋃ v ∈ W, D.star v := by
    intro x hx
    obtain ⟨i,hi⟩ := D.K.star_exists D.e x
    exact mem_iUnion₂.mpr ⟨i,(D.mark_bd bd x).mp hx hi,hi⟩
  exact (FlatCleared.cover (A := D.star) (toFinite W)
    (fun v hv => D.clear_vertex cf ad charts sub v bd hv)).mono covered

end Triangulation

theorem TerminalResult.flat_top (top : H.TerminalResult m) (cf : Continuous F)
    (ad : P.Adapted m) : FlatSpan (P.e ∘ H.r.q) H.curve H.interiorSet := by
  obtain ⟨g,eg,rim,sub,planes⟩ := top.flat_boundary
  obtain ⟨D,_⟩ := top.realization
  have mark : range H.curve ⊆ H.interiorSetᶜ := by
    rintro _ ⟨s,rfl⟩
    exact sub ⟨diskBoundary s,rim s⟩
  exact (D.clear_boundary cf ad top.charts mark).push eg rim planes

end
end WeakSakuma.Presentation.Rise
end
