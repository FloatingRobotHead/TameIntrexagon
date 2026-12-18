module
public import CircleGraph
public import MarkDegree

/-!
# Realizing the marked cycle on the terminal triangulation

The trace of a marked edge is its entire closed simplex. Points of
the curve with two nonzero coordinates lie on the corresponding edge.
A point with a single nonzero coordinate is covered by either of its
two incident marked edges.
-/
@[expose] public section
namespace WeakSakuma.Presentation.Rise.Triangulation
open Set Function Topology Radial
noncomputable section
variable {F : Domain → R3} {f : StandardDisk → R3} {R : ℝ}
    {P : Presentation F R} {H : P.Rise f}
    (D : H.Triangulation) (S : Terminal.Skeleton) (e : Fin S.v ≃ D.V)

def traceEdge (i : Fin S.e) : Set H.B.X :=
  {x | ∀ v, (D.e.symm x).val v ≠ 0 → v = e (S.left i) ∨ v = e (S.right i)}

theorem trace_subset {i : Fin S.e} (hi : i ∈ D.curveEdges S e) :
    D.traceEdge S e i ⊆ range H.curve := by
  obtain ⟨y,hy,l,r⟩ := (D.mem_curveEdges S e i).mp hi
  obtain ⟨W,hw⟩ := D.marked
  have supp := (hw (D.e.symm y)).mp (by rwa [D.e.apply_symm_apply])
  intro x hx
  rw [← D.e.apply_symm_apply x,hw]
  intro v hv
  rcases hx v hv with a|a
  · rw [a]
    exact supp _ (show 0 < (D.e.symm y).val (e (S.left i)) from l).ne'
  rw [a]
  exact supp _ (show 0 < (D.e.symm y).val (e (S.right i)) from r).ne'

theorem edge_trace (nerve : S.Nerve (D.star ∘ e)) (em : IsClosedEmbedding H.curve) :
    range H.curve = ⋃ i ∈ D.curveEdges S e, D.traceEdge S e i := by
  refine subset_antisymm ?_ (iUnion₂_subset fun _ hi => D.trace_subset S e hi)
  rintro _ ⟨s,rfl⟩
  obtain ⟨v,hv⟩ := D.K.star_exists D.e (H.curve s)
  obtain ⟨a,rfl⟩ := e.surjective v
  have pa : 0 < D.curveCoord s (e a) := hv
  by_cases sec : ∃ b, b ≠ a ∧ 0 < D.curveCoord s (e b)
  · obtain ⟨b,ne,pb⟩ := sec
    have cover (v) (p : D.curveCoord s v ≠ 0) : v = e a ∨ v = e b := by
      have z := (circle_coords D.curveCoord (fun t => D.K.total _ (D.curveCoord_mem t))
        D.curveCoord_small (e.injective.ne ne) pa pb).2
      exact or_iff_not_imp_left.mpr fun va => by_contra fun vb => p (z _ va vb)
    obtain ⟨i,h⟩ := ((nerve.pairs a b).mp ⟨H.curve s,pa,pb⟩).resolve_left ne.symm
    refine mem_iUnion₂.mpr ⟨i,?_,?_⟩
    · apply (D.mem_curveEdges S e i).mpr
      rcases h with ⟨l,r⟩|⟨l,r⟩
      · rw [l,r]
        exact ⟨_,mem_range_self s,pa,pb⟩
      rw [l,r]
      exact ⟨_,mem_range_self s,pb,pa⟩
    intro v p
    rcases h with ⟨l,r⟩|⟨l,r⟩
    · rw [l,r]
      exact cover v p
    rw [l,r]
    exact (cover v p).symm
  have degree := D.edge_degree_at S e nerve (D.valence em) a ⟨H.curve s,hv,mem_range_self s⟩
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (degree.symm ▸ (by decide : 0 < (2:ℕ)))
  obtain ⟨m,touch⟩ := Finset.mem_filter.mp hi
  refine mem_iUnion₂.mpr ⟨i,m,?_⟩
  intro v p
  obtain ⟨b,rfl⟩ := e.surjective v
  have eq : b = a := by_contra fun n =>
    sec ⟨b,n,lt_of_le_of_ne (D.K.nonneg _ (D.curveCoord_mem s) _) (Ne.symm p)⟩
  exact touch.imp (fun l => congrArg e (eq.trans l.symm)) (fun r => congrArg e (eq.trans r.symm))

end
end WeakSakuma.Presentation.Rise.Triangulation
end
