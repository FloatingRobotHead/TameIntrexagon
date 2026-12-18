module
public import FaceChain
public import FaceBoundary
public import SimpleCycle

/-!
# The triangles connect across edges away from the rim

For any proper nonempty selection, the boundary cannot consist entirely
of marked edges. If it did it would be empty or the entire circle,
contradicting minimality. An unmarked odd edge in the selection must
also be an odd edge of the complement.
-/
@[expose] public section
namespace WeakSakuma.Presentation.Rise.Triangulation.Numbering
open Set Topology Radial Terminal
noncomputable section
variable {F : Domain → R3} {f : StandardDisk → R3}
  {R : ℝ} {P : Presentation F R} {H : P.Rise f} {D : H.Triangulation}
  {N : D.Numbering} {B : Finset (Fin N.sk.f)}

theorem ChainFilling.bridge (b : N.ChainFilling B) (em : IsClosedEmbedding H.curve)
    (C : Finset (Fin N.sk.f)) (ne : C.Nonempty) (sub : C ⊂ B) :
    ∃ i ∉ N.rimEdges, Odd (C.filter (fun t => i ∈ N.sk.sidesOf t)).card ∧
      Odd ((B \ C).filter (fun t => i ∈ N.sk.sidesOf t)).card := by
  obtain ⟨A,eq,degree⟩ := N.sk.boundary_even N.triangles N.distinct N.nerve.distinct C
  have outside : ¬ A ⊆ N.rimEdges := by
    intro h
    rcases D.simple_cycle N.sk N.v N.nerve em h degree with zero|all
    · apply ne.ne_empty
      exact b.noClosed C sub.1 (fun x => by rw [eq,zero,Finset.sum_empty])
    exact b.minimal C sub (fun x => (eq x).trans (by rw [all]))
  obtain ⟨i,hi,un⟩ := Finset.not_subset.mp outside
  have odd := (N.sk.fill_parity N.distinct eq i).mpr hi
  refine ⟨i,un,odd,?_⟩
  have no := mt (b.parity i).mp un
  have plus := congrArg (fun Z : Finset (Fin N.sk.f) =>
    (Z.filter (fun t => i ∈ N.sk.sidesOf t)).card) (Finset.sdiff_union_of_subset sub.1)
  rw [Finset.filter_union,Finset.card_union_of_disjoint
    (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) Finset.sdiff_disjoint)] at plus
  rw [← plus] at no
  simp only [Nat.odd_iff] at no odd ⊢
  omega

theorem ChainFilling.connected (b : N.ChainFilling B) (em : IsClosedEmbedding H.curve)
    (C : Finset (Fin N.sk.f)) (ne : C.Nonempty) (sub : C ⊂ B) :
    ∃ i ∉ N.rimEdges, ∃ t ∈ C, ∃ u ∈ B \ C, i ∈ N.sk.sidesOf t ∧ i ∈ N.sk.sidesOf u := by
  obtain ⟨i,out,a,d⟩ := b.bridge em C ne sub
  obtain ⟨t,ht⟩ := Finset.card_pos.mp a.pos
  obtain ⟨u,hu⟩ := Finset.card_pos.mp d.pos
  obtain ⟨tc,ti⟩ := Finset.mem_filter.mp ht
  obtain ⟨ub,ui⟩ := Finset.mem_filter.mp hu
  exact ⟨i,out,t,tc,u,ub,ti,ui⟩

end
end WeakSakuma.Presentation.Rise.Triangulation.Numbering
end
