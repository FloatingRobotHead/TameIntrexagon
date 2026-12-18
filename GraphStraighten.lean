module

public import ProjectionSeparation
public import FiberGraph
public import FiberGate
public import FiberMotion
public import CellSwitch

@[expose] public section

/-!
# Replacing a locally projected knot by an inscribed polygon

In each small cell, transport its graph to the chord within each
level plane, tapering the displacement before it reaches any remote
piece of the curve. The same taper misses all remote chords. The
height interval protects the nearby arcs and chords. Thus the finitely
many ambient isotopies can be composed in any order.
-/
namespace Tame
open Set Filter
open scoped NNReal
noncomputable section

namespace MeshArc
variable {K : Knot} {n : ℕ} {δ ε : ℝ}

theorem switch (f : Fine K n δ ε) (i : Fin (n+3)) :
    ∃ H : Space ≃ₜ Space, (∀ U : Set Space, AmbientIsotopic U (H '' U)) ∧
      H '' arc K i = chord K i ∧ ∀ j, j ≠ i →
        H '' arc K j = arc K j ∧ H '' chord K j = chord K j := by
  obtain ⟨L,mono⟩ := f.charts i
  obtain ⟨d,cd,perp,small,zero,im⟩ :=
    graph_displacement (K := K) (lt i) L (mono.mono (local_interval f)) f.pos (f.small i)
  obtain ⟨w,cw,one,off,lip⟩ := fiber_gate f.pos (K.curve (first i)) d small
  obtain ⟨H,cf,ci,eq⟩ := fiber_motion L d cd perp w cw (c := 1/2) (by norm_num)
    (by simpa using lip)
  refine ⟨H 1,fun U => ⟨H,cf,ci,fun x => by simp [eq],rfl⟩,?_,?_⟩
  · refine Eq.trans (image_congr ?_) im
    intro x hx
    have b := close_cell f (j := i) (x := x) (Or.inl hx)
    simp [eq,one x b]
  intro j ne
  have fixed (x : Space) (hx : x ∈ arc K j ∪ chord K j) : H 1 x = x := by
    rcases shield f ne mono hx with h|h
    · simp [eq,off x h]
    simp [eq,zero _ h]
  exact ⟨(image_congr (g := id) (fun x hx => fixed x (.inl hx))).trans (image_id _),
    (image_congr (g := id) (fun x hx => fixed x (.inr hx))).trans (image_id _)⟩

def sample (K : Knot) (n : ℕ) (i : Fin (n+3)) : Space := K.curve (first i)

theorem straighten (f : Fine K n δ ε) :
    Function.Injective (polygonMap (sample K n)) ∧
      AmbientIsotopic (range K.curve) (range (polygonMap (sample K n))) := by
  obtain ⟨H,iso,ag⟩ := switch_cells (arc K) (chord K) (switch f)
  have dis (i j : Fin (n+3)) (ne : j ≠ i) : Disjoint (chord K i) (chord K j) := by
    rw [← ag i,← ag j,Set.disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    exact Set.disjoint_left.mp (disjoint_arcs K ne) hx ((H.injective eq) ▸ hy)
  obtain ⟨inj,im⟩ := chord_polygon K n dis
  refine ⟨inj,?_⟩
  have e : H '' range K.curve = range (polygonMap (sample K n)) := by
    rw [← arc_union K n,image_iUnion,show range (polygonMap (sample K n)) = _ from im]
    exact iUnion_congr ag
  rw [← e]
  exact iso _

end MeshArc

/-- Every sufficiently fine uniform inscribed polygon is embedded and
ambient-isotopic to the input curve. The projection may change from
point to point. No derivative of the curve is required. -/
theorem LocallyProjected.inscribed {K : Knot} (h : LocallyProjected K) :
    ∀ᶠ n : ℕ in atTop, Function.Injective (polygonMap (MeshArc.sample K n)) ∧
      AmbientIsotopic (range K.curve) (range (polygonMap (MeshArc.sample K n))) := by
  obtain ⟨_,_,fine⟩ := MeshArc.eventually_fine h
  exact fine.mono fun _ f => MeshArc.straighten f

end
end Tame
