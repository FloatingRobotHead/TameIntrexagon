module

public import PairLoop
public import PolygonKnot
public import WindingTransfer

@[expose] public section

/-! # The round circle is ambiently isotopic to an embedded triangle

This provides the reverse implication in the exact reduction to images
of a circle. No polygonal chart is part of that residual statement.
-/
namespace Tame
open Set
noncomputable section

private def triangle : Fin 3 → Space := ![!₂[0,0,0], !₂[0,1,0], !₂[0,0,1]]

private theorem triangle_embedding : Function.Injective (polygonMap triangle) := by
  rintro ⟨i,s⟩ ⟨j,t⟩ e
  have a := congrArg (fun v : Space => v 1) e
  have b := congrArg (fun v : Space => v 2) e
  have h := s.property
  have g := t.property
  simp only [mem_Ico] at h g
  fin_cases i <;> fin_cases j
  · change (1 - s.val) * 0 + s.val * 1 = (1 - t.val) * 0 + t.val * 1 at a
    change (1 - s.val) * 0 + s.val * 0 = (1 - t.val) * 0 + t.val * 0 at b
    apply Prod.ext
    · rfl
    apply Subtype.ext
    change s.val = t.val
    linarith only [h.1,h.2,g.1,g.2,a,b]
  · change (1 - s.val) * 0 + s.val * 1 = (1 - t.val) * 1 + t.val * 0 at a
    change (1 - s.val) * 0 + s.val * 0 = (1 - t.val) * 0 + t.val * 1 at b
    exfalso
    linarith only [h.1,h.2,g.1,g.2,a,b]
  · change (1 - s.val) * 0 + s.val * 1 = (1 - t.val) * 0 + t.val * 0 at a
    change (1 - s.val) * 0 + s.val * 0 = (1 - t.val) * 1 + t.val * 0 at b
    exfalso
    linarith only [h.1,h.2,g.1,g.2,a,b]
  · change (1 - s.val) * 1 + s.val * 0 = (1 - t.val) * 0 + t.val * 1 at a
    change (1 - s.val) * 0 + s.val * 1 = (1 - t.val) * 0 + t.val * 0 at b
    exfalso
    linarith only [h.1,h.2,g.1,g.2,a,b]
  · change (1 - s.val) * 1 + s.val * 0 = (1 - t.val) * 1 + t.val * 0 at a
    change (1 - s.val) * 0 + s.val * 1 = (1 - t.val) * 0 + t.val * 1 at b
    apply Prod.ext
    · rfl
    apply Subtype.ext
    change s.val = t.val
    linarith only [h.1,h.2,g.1,g.2,a,b]
  · change (1 - s.val) * 1 + s.val * 0 = (1 - t.val) * 0 + t.val * 0 at a
    change (1 - s.val) * 0 + s.val * 1 = (1 - t.val) * 1 + t.val * 0 at b
    exfalso
    linarith only [h.1,h.2,g.1,g.2,a,b]
  · change (1 - s.val) * 0 + s.val * 0 = (1 - t.val) * 0 + t.val * 1 at a
    change (1 - s.val) * 1 + s.val * 0 = (1 - t.val) * 0 + t.val * 0 at b
    exfalso
    linarith only [h.1,h.2,g.1,g.2,a,b]
  · change (1 - s.val) * 0 + s.val * 0 = (1 - t.val) * 1 + t.val * 0 at a
    change (1 - s.val) * 1 + s.val * 0 = (1 - t.val) * 0 + t.val * 1 at b
    exfalso
    linarith only [h.1,h.2,g.1,g.2,a,b]
  · change (1 - s.val) * 0 + s.val * 0 = (1 - t.val) * 0 + t.val * 0 at a
    change (1 - s.val) * 1 + s.val * 0 = (1 - t.val) * 1 + t.val * 0 at b
    apply Prod.ext
    · rfl
    apply Subtype.ext
    change s.val = t.val
    linarith only [h.1,h.2,g.1,g.2,a,b]

private theorem triangle_unknot : IsUnknot (range (polygonMap triangle)) := by
  obtain ⟨K,e,_⟩ := polygon_knot (n := 0) triangle triangle_embedding
  have zero : ∀ t, K.curve t 0 = 0 := by
    intro t
    obtain ⟨⟨i,s⟩,h⟩ := (show K.curve t ∈ range (polygonMap triangle) by rw [← e]; exact mem_range_self t)
    rw [← h]
    have flat : ∀ j, triangle j 0 = 0 := by intro j; fin_cases j <;> rfl
    simp [polygonMap,edge,flat]
  rw [← e]
  apply PairArc.projected_loop _ K.continuous K.periodic
  intro x hx y hy eq
  apply K.embedded hx hy
  ext i
  fin_cases i
  · exact (zero x).trans (zero y).symm
  · exact congrArg Complex.re eq
  · exact congrArg Complex.im eq

theorem round_triangle :
    ∃ v : Fin 3 → Space, Function.Injective (polygonMap v) ∧
      AmbientIsotopic roundCircle (range (polygonMap v)) :=
  ⟨triangle,triangle_embedding,AmbientIsotopic.symm triangle_unknot⟩

theorem HomeomorphicCircle.tame {K : Knot} (h : HomeomorphicCircle (range K.curve)) : IsTame K := by
  obtain ⟨H,e⟩ := h
  obtain ⟨v,inj,G,_,_,_,im⟩ := round_triangle
  refine ⟨0,v,H.trans (G 1),inj,?_⟩
  rw [← im,← e,image_image]
  rfl

end
end Tame
