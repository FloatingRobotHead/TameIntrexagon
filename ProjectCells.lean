module
public import Triangulate

/-!
# Projecting the terminal triangulation simplex by simplex

The linear projection of the terminal coordinates gives the vertex images.
Two points of one simplex with equal projections can be joined to a common
point by segments whose projections agree. Local injectivity gives uniqueness
of these lifts along the segments, hence equality of their endpoints.
-/

@[expose] public section
namespace WeakSakuma.Presentation.Rise
open Set Function Topology Tower Radial StarGraph
noncomputable section

variable {F : Domain → R3} {m : ℤ} {f : StandardDisk → R3}
    {R : ℝ} {P : Presentation F R} {H : P.Rise f}

theorem Triangulation.project_cells (D : H.Triangulation) (cf : Continuous F)
    (ad : P.Adapted m) :
    (∃ v : D.V → R3, ∀ x : ↥D.K.points, P.e (H.r.q (D.e x)) = ∑ i, x.val i • v i) ∧
    (∀ x : ↥D.K.points, Set.InjOn (P.e ∘ H.r.q ∘ D.e)
      {p : ↥D.K.points | ∀ i, x.val i = 0 → p.val i = 0}) := by
  obtain ⟨L,proj,_,_⟩ := H.projection_tests cf ad
  obtain ⟨v,hv⟩ := D.linear
  have aff (x : ↥D.K.points) :
      P.e (H.r.q (D.e x)) = Position.affine (L ∘ v) x := by
    rw [← proj]
    change L (H.embed (D.e x)) = _
    rw [hv,map_sum]
    simp only [Position.affine,map_smul,comp_apply]
  refine ⟨⟨L ∘ v,aff⟩,?_⟩
  intro x y hy z hz eq
  have loc : IsLocallyInjective (P.e ∘ H.r.q) :=
    (H.last.locally_injective H.r).comp_left P.emb.injective
  have cy : Continuous (fun t => D.e (line x y hy t)) :=
    D.e.continuous.comp (continuous_line continuous_const continuous_const continuous_id (fun _ => hy))
  have cz : Continuous (fun t => D.e (line x z hz t)) :=
    D.e.continuous.comp (continuous_line continuous_const continuous_const continuous_id (fun _ => hz))
  have same : Position.affine (L ∘ v) y = Position.affine (L ∘ v) z :=
    (aff _).symm.trans (eq.trans (aff _))
  have last := Position.local_unique loc cy cz
    (by intro t; simp only [comp_apply,aff,Position.affine_line,same]) (by simp)
  exact D.e.injective (by simpa only [line_one] using last)

end
end WeakSakuma.Presentation.Rise
end
