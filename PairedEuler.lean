module
public import PieceFill
public import PieceLower
public import MinimalPart

/-!
# Euler bound for a closed subpiece

Deleting one triangle from a closed mod-two chain preserves every edge.
Given a filling inside the chain, either that filling or its complement
avoids the deleted triangle. Thus the punctured piece still fills every
cycle, and restoring the triangle increases its Euler count by one.
-/
@[expose] public section
namespace WeakSakuma.Terminal.Skeleton
noncomputable section
variable (S : Skeleton)

/-- No edge of a closed chain disappears when one triangle is deleted. -/
theorem closed_erase_edges (dis : S.Distinct) {A : Finset (Fin S.f)}
    (closed : ∀ x : Vec S.e, ∑ t ∈ A, S.d₁ x t = 0) (t : Fin S.f) :
    S.usedEdges (A.erase t) = S.usedEdges A := by
  have fill (x : Vec S.e) : ∑ u ∈ A, S.d₁ x u = ∑ i ∈ (∅ : Finset (Fin S.e)), x i := by
    rw [closed,Finset.sum_empty]
  apply Finset.Subset.antisymm
  · intro i hi
    obtain ⟨u,hu,hi⟩ := Finset.mem_biUnion.mp hi
    exact Finset.mem_biUnion.mpr ⟨u,(Finset.mem_erase.mp hu).2,hi⟩
  intro i hi
  by_contra lost
  have only (u) (hu : u ∈ A) (si : i ∈ S.sidesOf u) : u = t := by
    by_contra ne
    exact lost (Finset.mem_biUnion.mpr ⟨u,Finset.mem_erase.mpr ⟨ne,hu⟩,si⟩)
  obtain ⟨u,hu,si⟩ := Finset.mem_biUnion.mp hi
  have eq : (A.filter fun w => i ∈ S.sidesOf w) = {t} := by
    ext w
    rw [Finset.mem_filter,Finset.mem_singleton]
    exact ⟨fun h => only w h.1 h.2,fun h => (h.trans (only u hu si).symm).symm ▸ ⟨hu,si⟩⟩
  apply Finset.notMem_empty i
  apply (S.fill_parity dis fill i).mp
  rw [eq,Finset.card_singleton]
  exact odd_one

theorem paired_lower (tri : S.Triangles) (dis : S.Distinct) {L A : Finset (Fin S.f)}
    (thin : S.thin L) (sub : A ⊆ L) (ne : A.Nonempty)
    (closed : ∀ x : Vec S.e, ∑ t ∈ A, S.d₁ x t = 0)
    (parent : ∀ C ⊆ S.usedEdges L, (∀ z : Vec S.v, ∑ i ∈ C, S.d₀ z i = 0) →
      ∃ Y ⊆ L, ∀ x : Vec S.e, ∑ t ∈ Y, S.d₁ x t = ∑ i ∈ C, x i) :
    2 ≤ S.euler A := by
  obtain ⟨t,ht⟩ := ne
  have edges := S.closed_erase_edges dis closed t
  have verts : S.usedVertices (A.erase t) = S.usedVertices A := by rw [usedVertices,edges,usedVertices]
  have alive : (A.erase t).Nonempty := by
    have h : S.i t ∈ S.usedEdges (A.erase t) := by
      rw [edges]
      exact Finset.mem_biUnion.mpr ⟨t,ht,by simp [sidesOf]⟩
    obtain ⟨u,hu,_⟩ := Finset.mem_biUnion.mp h
    exact ⟨u,hu⟩
  have fill := S.piece_fill tri dis ∅
    (fun C h _ => .inl (Finset.Subset.antisymm h (Finset.empty_subset C))) thin sub
    (fun x => by rw [closed,Finset.sum_empty]) parent
  have lower : 1 ≤ S.euler (A.erase t) := by
    apply S.piece_lower_of_fill _ alive
    intro C support cycle
    rw [edges] at support
    obtain ⟨Y,sy,cy⟩ := fill C support cycle
    by_cases hy : t ∈ Y
    · refine ⟨A \ Y,?_,S.dual_part C sy closed cy⟩
      intro u hu
      obtain ⟨ha,ny⟩ := Finset.mem_sdiff.mp hu
      exact Finset.mem_erase.mpr ⟨fun e => ny (e.symm ▸ hy),ha⟩
    exact ⟨Y,fun u hu => Finset.mem_erase.mpr ⟨fun e => hy (e ▸ hu),sy hu⟩,cy⟩
  unfold euler at lower ⊢
  rw [verts,edges,Finset.card_erase_of_mem ht] at lower
  have pos := Finset.card_pos.mpr (show A.Nonempty from ⟨t,ht⟩)
  omega

end
end WeakSakuma.Terminal.Skeleton
end
