module
public import Piece

/-!
# Restricting fillings to one piece

Given a cycle supported on a piece, choose a filling in the whole
complex. The part of this filling outside the piece can have boundary
only on the rim. Simplicity of the rim gives two possibilities. The
inside part fills the cycle if the discrepancy vanishes, and its
complement in the piece fills the cycle if the discrepancy is the rim.
-/
@[expose] public section
namespace WeakSakuma.Terminal.Skeleton
noncomputable section
variable (S : Skeleton) {D A Y : Finset (Fin S.f)} {P C : Finset (Fin S.e)}

/-- Any edge on the exterior part of the filling must touch the piece.
It has at least one incident face outside, hence precisely one inside. -/
theorem outside_boundary (dis : S.Distinct) (thin : S.thin D) (sub : A ⊆ D)
    (fill : ∀ x : Vec S.e, (∑ t ∈ A, S.d₁ x t) = ∑ i ∈ P, x i)
    (support : C ⊆ S.usedEdges A) (ysub : Y ⊆ D)
    (yfill : ∀ x : Vec S.e, (∑ t ∈ Y, S.d₁ x t) = ∑ i ∈ C, x i) :
    S.faceBoundary (Y \ A) ⊆ P := by
  intro i hi
  let side := fun t => i ∈ S.sidesOf t
  have odd : Odd ((Y \ A).filter side).card := (Finset.mem_filter.mp hi).2
  obtain ⟨t,ht⟩ := Finset.card_pos.mp odd.pos
  obtain ⟨out,ts⟩ := Finset.mem_filter.mp ht
  obtain ⟨ty,ta⟩ := Finset.mem_sdiff.mp out
  have touch : i ∈ S.usedEdges A := by
    by_contra no
    have eq : (Y \ A).filter side = Y.filter side := by
      ext u
      simp only [Finset.mem_filter,Finset.mem_sdiff]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,
        fun h => ⟨⟨h.1,fun ua => no (Finset.mem_biUnion.mpr ⟨u,ua,h.2⟩)⟩,h.2⟩⟩
    rw [eq] at odd
    exact no (support ((S.fill_parity dis yfill i).mp odd))
  obtain ⟨u,ua,us⟩ := Finset.mem_biUnion.mp touch
  have pos : 0 < (A.filter side).card := Finset.card_pos.mpr
    ⟨u,Finset.mem_filter.mpr ⟨ua,us⟩⟩
  have proper : A.filter side ⊂ D.filter side := by
    refine ⟨Finset.filter_subset_filter _ sub,fun inc => ta ?_⟩
    exact (Finset.mem_filter.mp (inc (Finset.mem_filter.mpr ⟨ysub ty,ts⟩))).1
  have lt := (Finset.card_lt_card proper).trans_le (thin i)
  have one : (A.filter side).card = 1 := by omega
  apply (S.fill_parity dis fill i).mp
  change Odd (A.filter side).card
  rw [one]
  exact odd_one

theorem piece_fill (tri : S.Triangles) (dis : S.Distinct) (P : Finset (Fin S.e))
    (simple : ∀ C ⊆ P, (∀ z : Vec S.v, ∑ i ∈ C, S.d₀ z i = 0) → C = ∅ ∨ C = P)
    {D : Finset (Fin S.f)} (thin : S.thin D) {A : Finset (Fin S.f)} (sub : A ⊆ D)
    (fill : ∀ x : Vec S.e, (∑ t ∈ A, S.d₁ x t) = ∑ i ∈ P, x i)
    (parent_fill : ∀ C ⊆ S.usedEdges D, (∀ z : Vec S.v, ∑ i ∈ C, S.d₀ z i = 0) →
      ∃ Y ⊆ D, ∀ x : Vec S.e, (∑ t ∈ Y, S.d₁ x t) = ∑ i ∈ C, x i) :
    ∀ C ⊆ S.usedEdges A, (∀ z : Vec S.v, ∑ i ∈ C, S.d₀ z i = 0) →
      ∃ Y ⊆ A, ∀ x : Vec S.e, (∑ t ∈ Y, S.d₁ x t) = ∑ i ∈ C, x i := by
  intro C support cycle
  have sc : C ⊆ S.usedEdges D := by
    intro i hi
    obtain ⟨t,ha,ht⟩ := Finset.mem_biUnion.mp (support hi)
    exact Finset.mem_biUnion.mpr ⟨t,sub ha,ht⟩
  obtain ⟨Y,ysub,yfill⟩ := parent_fill C sc cycle
  let Q := S.faceBoundary (Y \ A)
  have inc : Q ⊆ P := S.outside_boundary dis thin sub fill support ysub yfill
  have even (z : Vec S.v) : ∑ i ∈ Q, S.d₀ z i = 0 := by
    have zero : S.d₁ (S.d₀ z) = 0 := LinearMap.mem_ker.mp (S.complex tri ⟨_,rfl⟩)
    unfold Q
    rw [← S.boundary_sum dis,zero]
    exact Finset.sum_const_zero
  let Z := Y \ (Y \ A)
  have inside : Z ⊆ A := by
    intro t ht
    obtain ⟨ty,nt⟩ := Finset.mem_sdiff.mp ht
    by_contra ta
    exact nt (Finset.mem_sdiff.mpr ⟨ty,ta⟩)
  have parts (x : Vec S.e) :
      (∑ t ∈ Z, S.d₁ x t) + (∑ i ∈ Q, x i) = ∑ i ∈ C, x i := by
    unfold Q Z
    rw [← S.boundary_sum dis,Finset.sum_sdiff Finset.sdiff_subset,yfill]
  rcases simple Q inc even with empty|all
  · refine ⟨Z,inside,fun x => ?_⟩
    rw [← parts x,empty,Finset.sum_empty,add_zero]
  refine ⟨A \ Z,Finset.sdiff_subset,fun x => ?_⟩
  rw [← parts x,all,← fill x,← Finset.sum_sdiff inside,add_left_comm,
    ZModModule.add_self,add_zero]

end
end WeakSakuma.Terminal.Skeleton
end
