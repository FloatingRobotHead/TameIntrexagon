module
public import Triangulate
public import StarSkeleton

/-!
# Degree of the marked curve in the star nerve

A nerve edge is marked when both its stars contain the same point of the
lifted slope. The map taking an incident marked edge to its other endpoint
is a bijection onto the neighbors of that vertex along the curve.
-/
@[expose] public section
namespace WeakSakuma.Presentation.Rise.Triangulation
open Set Function Topology Radial
noncomputable section
variable {F : Domain → R3} {f : StandardDisk → R3} {R : ℝ}
    {P : Presentation F R} {H : P.Rise f}
    (D : H.Triangulation) (S : Terminal.Skeleton) (e : Fin S.v ≃ D.V)

open scoped Classical in
def curveEdges : Finset (Fin S.e) :=
  Finset.univ.filter fun i => ∃ x ∈ range H.curve,
    x ∈ D.star (e (S.left i)) ∧ x ∈ D.star (e (S.right i))

theorem mem_curveEdges (i : Fin S.e) :
    i ∈ D.curveEdges S e ↔ ∃ x ∈ range H.curve,
      x ∈ D.star (e (S.left i)) ∧ x ∈ D.star (e (S.right i)) := by
  simp [curveEdges]

variable (nerve : S.Nerve (D.star ∘ e))
    (valence : ∀ i, (D.star i ∩ range H.curve).Nonempty → ∃ a b : D.V, a ≠ b ∧ ∀ j,
      (i ≠ j ∧ ∃ x ∈ range H.curve, x ∈ D.star i ∧ x ∈ D.star j) ↔ j = a ∨ j = b)
include nerve valence

theorem edge_degree_at (v : Fin S.v) (meet : (D.star (e v) ∩ range H.curve).Nonempty) :
    ((D.curveEdges S e).filter (fun i => S.left i = v ∨ S.right i = v)).card = 2 := by
  classical
  obtain ⟨a,b,ne,ab⟩ := valence _ meet
  let other (i : Fin S.e) := if S.left i = v then S.right i else S.left i
  have ends (i) (hi : S.left i = v ∨ S.right i = v) : S.Ends i v (other i) := by
    by_cases l : S.left i = v
    · exact Or.inl ⟨l,(if_pos l).symm⟩
    exact Or.inr ⟨(if_neg l).symm,hi.resolve_left l⟩
  refine Eq.trans ?_ (Finset.card_pair ne)
  apply Finset.card_bij (fun i _ => e (other i))
  · intro i hi
    obtain ⟨h,hv⟩ := Finset.mem_filter.mp hi
    obtain ⟨x,hx,hl,hr⟩ := (D.mem_curveEdges S e i).mp h
    simp only [Finset.mem_insert,Finset.mem_singleton]
    apply (ab _).mp
    rcases ends i hv with ⟨l,r⟩ | ⟨l,r⟩
    · rw [← l,← r]
      exact ⟨e.injective.ne (nerve.distinct i),x,hx,hl,hr⟩
    rw [← l,← r]
    exact ⟨e.injective.ne (nerve.distinct i).symm,x,hx,hr,hl⟩
  · intro i hi j hj eq
    have t := ends i (Finset.mem_filter.mp hi).2
    rw [e.injective eq] at t
    exact nerve.unique t (ends j (Finset.mem_filter.mp hj).2)
  intro j hj
  obtain ⟨w,rfl⟩ := e.surjective j
  simp only [Finset.mem_insert,Finset.mem_singleton] at hj
  obtain ⟨diff,x,hx,hv,hw⟩ := (ab _).mpr hj
  have vw : v ≠ w := fun h => diff (congrArg e h)
  obtain ⟨i,hi⟩ := ((nerve.pairs v w).mp ⟨x,hv,hw⟩).resolve_left vw
  rcases hi with ⟨l,r⟩ | ⟨l,r⟩
  · refine ⟨i,Finset.mem_filter.mpr ⟨(D.mem_curveEdges S e i).mpr ?_,Or.inl l⟩,?_⟩
    · rw [l,r]
      exact ⟨x,hx,hv,hw⟩
    simp [other,l,r]
  refine ⟨i,Finset.mem_filter.mpr ⟨(D.mem_curveEdges S e i).mpr ?_,Or.inr r⟩,?_⟩
  · rw [l,r]
    exact ⟨x,hx,hw,hv⟩
  simp [other,l,vw.symm]

theorem edge_degree : ∀ v,
    ((D.curveEdges S e).filter (fun i => S.left i = v ∨ S.right i = v)).card = 0 ∨
    ((D.curveEdges S e).filter (fun i => S.left i = v ∨ S.right i = v)).card = 2 := by
  intro v
  by_cases meet : (D.star (e v) ∩ range H.curve).Nonempty
  · exact Or.inr (D.edge_degree_at S e nerve valence v meet)
  left
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_of_forall_notMem
  intro i hi
  obtain ⟨h,hv⟩ := Finset.mem_filter.mp hi
  obtain ⟨x,hx,hl,hr⟩ := (D.mem_curveEdges S e i).mp h
  apply meet
  refine ⟨x,?_,hx⟩
  rcases hv with rfl | rfl
  · exact hl
  exact hr

theorem curveEdges_nonempty : (D.curveEdges S e).Nonempty := by
  obtain ⟨i,hi⟩ := D.K.star_exists D.e (H.curve 0)
  obtain ⟨v,rfl⟩ := e.surjective i
  have deg := D.edge_degree_at S e nerve valence v ⟨H.curve 0,hi,mem_range_self _⟩
  exact (Finset.card_pos.mp (deg.symm ▸ (by decide : 0 < (2 : ℕ)))).mono
    (Finset.filter_subset _ _)

end
end WeakSakuma.Presentation.Rise.Triangulation
end
