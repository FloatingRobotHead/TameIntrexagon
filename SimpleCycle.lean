module
public import EdgeTrace

/-!
# The marked edges form a single mod-two cycle

Any nontrivial partition into two families of edges splits the curve
into two closed sets. Connectedness forces the two families to share
a vertex. At that vertex each family uses exactly one incident edge.
-/
@[expose] public section
namespace WeakSakuma.Presentation.Rise.Triangulation
open Set Function Topology Radial
noncomputable section

variable {F : Domain → R3} {f : StandardDisk → R3} {R : ℝ}
    {P : Presentation F R} {H : P.Rise f}
    (D : H.Triangulation) (S : Terminal.Skeleton) (e : Fin S.v ≃ D.V)

theorem trace_closed (i : Fin S.e) : IsClosed (D.traceEdge S e i) := by
  let U := {v : D.V | v ≠ e (S.left i) ∧ v ≠ e (S.right i)}
  have eq : D.traceEdge S e i = ⋂ v ∈ U, {x | (D.e.symm x).val v = 0} := by
    ext x
    constructor
    · intro h
      exact mem_iInter₂.mpr fun v hv => by_contra fun n =>
        (h v n).elim hv.1 hv.2
    intro h v hv
    exact or_iff_not_imp_left.mpr fun l => by_contra fun r =>
      hv (mem_iInter₂.mp h v ⟨l,r⟩)
  rw [eq]
  exact isClosed_iInter fun v => isClosed_iInter fun _ =>
    isClosed_eq ((continuous_apply v).comp D.e.symm.continuous.subtype_val) continuous_const

theorem trace_hit {i : Fin S.e} (hi : i ∈ D.curveEdges S e) :
    (range H.curve ∩ D.traceEdge S e i).Nonempty := by
  obtain ⟨x,hx,l,_⟩ := (D.mem_curveEdges S e i).mp hi
  obtain ⟨s,_,off⟩ := D.curve_vertex _ ⟨x,l,hx⟩
  exact ⟨H.curve s,mem_range_self _,fun v hv =>
    Or.inl (by_contra fun ne => hv (off v ne))⟩

theorem edge_partition (nerve : S.Nerve (D.star ∘ e)) (em : IsClosedEmbedding H.curve)
    {A : Finset (Fin S.e)} (ne : A.Nonempty) (strict : A ⊂ D.curveEdges S e) :
    ∃ v, (A.filter (fun i => S.left i = v ∨ S.right i = v)).card = 1 := by
  let B := D.curveEdges S e \ A
  let trace (C : Finset (Fin S.e)) := ⋃ i ∈ C, D.traceEdge S e i
  have closed (C) : IsClosed (trace C) := isClosed_biUnion_finset fun i _ => D.trace_closed S e i
  have cover : range H.curve ⊆ trace A ∪ trace B := by
    rw [D.edge_trace S e nerve em]
    refine iUnion₂_subset fun i hi x hx => ?_
    by_cases h : i ∈ A
    · exact Or.inl (mem_iUnion₂.mpr ⟨i,h,hx⟩)
    exact Or.inr (mem_iUnion₂.mpr ⟨i,Finset.mem_sdiff.mpr ⟨hi,h⟩,hx⟩)
  have meetA : (range H.curve ∩ trace A).Nonempty := by
    obtain ⟨i,hi⟩ := ne
    obtain ⟨x,hx,hit⟩ := D.trace_hit S e (strict.1 hi)
    exact ⟨x,hx,mem_iUnion₂.mpr ⟨i,hi,hit⟩⟩
  have meetB : (range H.curve ∩ trace B).Nonempty := by
    obtain ⟨j,hj,nj⟩ := Finset.exists_of_ssubset strict
    obtain ⟨x,hx,hit⟩ := D.trace_hit S e hj
    exact ⟨x,hx,mem_iUnion₂.mpr ⟨j,Finset.mem_sdiff.mpr ⟨hj,nj⟩,hit⟩⟩
  obtain ⟨x,_,a,b⟩ := isPreconnected_closed_iff.mp (isPreconnected_range em.continuous)
    _ _ (closed A) (closed B) cover meetA meetB
  obtain ⟨i,ai,u⟩ := mem_iUnion₂.mp a
  obtain ⟨j,bj,w⟩ := mem_iUnion₂.mp b
  obtain ⟨mj,nj⟩ := Finset.mem_sdiff.mp bj
  obtain ⟨v,hv⟩ := D.K.star_exists D.e x
  obtain ⟨k,rfl⟩ := e.surjective v
  have p : (D.e.symm x).val (e k) ≠ 0 := (show 0 < (D.e.symm x).val (e k) from hv).ne'
  let inc (a) := S.left a = k ∨ S.right a = k
  have left : inc i := (u (e k) p).imp (fun eq => e.injective eq.symm) (fun eq => e.injective eq.symm)
  have right : inc j := (w (e k) p).imp (fun eq => e.injective eq.symm) (fun eq => e.injective eq.symm)
  refine ⟨k,?_⟩
  have pos : 0 < (A.filter inc).card := Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨ai,left⟩⟩
  have lt : (A.filter inc).card < ((D.curveEdges S e).filter inc).card := by
    apply Finset.card_lt_card
    exact (Finset.ssubset_iff_of_subset (Finset.filter_subset_filter inc strict.1)).mpr
      ⟨j,Finset.mem_filter.mpr ⟨mj,right⟩,fun h => nj (Finset.mem_filter.mp h).1⟩
  have degree := D.edge_degree S e nerve (D.valence em) k
  unfold inc at pos lt
  omega

theorem simple_cycle (nerve : S.Nerve (D.star ∘ e)) (em : IsClosedEmbedding H.curve)
    {A : Finset (Fin S.e)} (sub : A ⊆ D.curveEdges S e)
    (ev : ∀ v, Even (A.filter (fun i => S.left i = v ∨ S.right i = v)).card) :
    A = ∅ ∨ A = D.curveEdges S e := by
  refine or_iff_not_imp_left.mpr fun ne => by_contra fun h => ?_
  obtain ⟨v,one⟩ := D.edge_partition S e nerve em (Finset.nonempty_iff_ne_empty.mpr ne)
    (Finset.ssubset_iff_subset_ne.mpr ⟨sub,h⟩)
  have bad := Nat.even_iff.mp (ev v)
  rw [one] at bad
  exact (by decide : 1 % 2 ≠ (0 : ℕ)) bad

end
end WeakSakuma.Presentation.Rise.Triangulation
end
