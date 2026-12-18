module
public import SakumaIII
public import StarSkeleton

/-!
# Parity of the four triangular faces of a tetrahedron

A fixed edge of the tetrahedron occurs in exactly two triangular faces,
one for each vertex outside the edge. All other edges occur zero times.
The mod-two boundary of the collection of faces therefore vanishes.
-/

@[expose] public section
namespace WeakSakuma.Terminal
noncomputable section
variable {X V : Type} {U : V → Set X} {k : ℕ}

open scoped Classical in
/-- The indices of all triangles contained in the given tetrahedron. -/
def facets (T : Fin k ≃ Overlap U 3) (s : Overlap U 4) : Finset (Fin k) :=
  Finset.univ.filter fun t => (T t).val ⊆ s.val

@[simp] theorem mem_facets {T : Fin k ≃ Overlap U 3} {s : Overlap U 4} {t : Fin k} :
    t ∈ facets T s ↔ (T t).val ⊆ s.val := by
  classical
  simp [facets]

theorem tetra_edge_count (S : Skeleton)
    (E : Fin S.e ≃ Overlap U 2) (T : Fin S.f ≃ Overlap U 3)
    (sides : ∀ a t, a ∈ S.sidesOf t ↔ (E a).val ⊆ (T t).val)
    (s : Overlap U 4) (a : Fin S.e) :
    ((facets T s).filter fun t => a ∈ S.sidesOf t).card = 0 ∨
    ((facets T s).filter fun t => a ∈ S.sidesOf t).card = 2 := by
  classical
  by_cases h : (E a).val ⊆ s.val
  case neg =>
    left
    rw [Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
    intro t ht
    obtain ⟨inS,side⟩ := Finset.mem_filter.mp ht
    exact h (((sides a t).mp side).trans (mem_facets.mp inS))
  right
  let A := (E a).val
  let B := s.val \ A
  have two : A.card = 2 := (E a).property.1
  have size : B.card = 2 := by
    unfold B
    rw [Finset.card_sdiff_of_subset (show A ⊆ s.val from h),s.property.1,two]
  have sub (i : V) (hi : i ∈ B) : insert i A ⊆ s.val :=
    Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hi).1,h⟩
  have three (i : V) (hi : i ∈ B) : (insert i A).card = 3 := by
    rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hi).2,two]
  obtain ⟨x,hx⟩ := s.property.2
  let face (i : V) (hi : i ∈ B) : Overlap U 3 :=
    ⟨insert i A,three i hi,x,fun j hj => hx j (sub i hi hj)⟩
  let index (i : V) (hi : i ∈ B) := T.symm (face i hi)
  have eq (i : V) (hi : i ∈ B) : (T (index i hi)).val = insert i A := by
    unfold index
    rw [T.apply_symm_apply]
  refine Eq.trans (Eq.symm ?_) size
  apply Finset.card_bij index
  · intro i hi
    rw [Finset.mem_filter,mem_facets,sides,eq i hi]
    exact ⟨sub i hi,Finset.subset_insert _ _⟩
  · intro i hi j hj same
    have inc : insert i A = insert j A := by rw [← eq i hi,same,eq j hj]
    have mem : i ∈ insert j A := inc ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_insert.mp mem).resolve_right (Finset.mem_sdiff.mp hi).2
  intro t ht
  rw [Finset.mem_filter,mem_facets,sides] at ht
  have lt : A.card < (T t).val.card := by rw [two,(T t).property.1]; decide
  obtain ⟨i,hi,notin⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
  have bit : i ∈ B := Finset.mem_sdiff.mpr ⟨ht.1 hi,notin⟩
  refine ⟨i,bit,T.injective (Subtype.ext ?_)⟩
  rw [eq i bit]
  apply Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨hi,ht.2⟩)
  rw [three i bit,(T t).property.1]

theorem tetra_parity (S : Skeleton)
    (E : Fin S.e ≃ Overlap U 2) (T : Fin S.f ≃ Overlap U 3)
    (sides : ∀ a t, a ∈ S.sidesOf t ↔ (E a).val ⊆ (T t).val)
    (dis : S.Distinct) (s : Overlap U 4) (x : Vec S.e) :
    ∑ i ∈ facets T s, S.d₁ x i = 0 := by
  have none : S.faceBoundary (facets T s) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a h
    have odd := (Finset.mem_filter.mp h).2
    rw [Nat.odd_iff] at odd
    rcases tetra_edge_count S E T sides s a with h|h <;> rw [h] at odd <;> contradiction
  rw [S.boundary_sum dis,none,Finset.sum_empty]

end
end WeakSakuma.Terminal
end
