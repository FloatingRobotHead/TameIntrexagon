module
public import TetraParity

/-!
# Propagating a relative cochain through the tetrahedra

Two different tetrahedra sharing a triangle exhaust the cofaces of
that triangle. It cannot belong to the boundary. Its elementary cochain
therefore has zero boundary restriction, and its incidence column is the
sum of the two tetrahedral basis vectors.
-/
@[expose] public section
namespace WeakSakuma.Terminal
open Set Function
open scoped Classical
noncomputable section

theorem tet_constant {V X : Type} [Fintype V] (U : V → Set X) (W : Set V) {k l : ℕ}
    (T : Fin k ≃ Overlap U 3) (b : Fin l ↪ Fin k)
    (bd : ∀ i, i ∈ Set.range b ↔ ↑(T i).val ⊆ W)
    (pair : ∀ t : Overlap U 3,
      {s : Overlap U 4 | t.val ⊆ s.val}.ncard = if ↑t.val ⊆ W then 1 else 2)
    (conn : ∀ w : Overlap U 4 → Bit, (∀ i j, (∃ t : Overlap U 3,
      t.val ⊆ i.val ∧ t.val ⊆ j.val) → w i = w j) → ∀ i j, w i = w j) :
    ∀ w : Overlap U 4 → Bit, (∀ i j, (∃ t : Fin k,
      (fun s => ∑ a ∈ facets T s, (atom t : Vec k) a) = atom i + atom j ∧
      (atom t : Vec k) ∘ b = 0) → w i = w j) → ∀ i j, w i = w j := by
  intro w step
  apply conn w
  rintro i j ⟨t,hi,hj⟩
  by_cases ne : i = j
  · rw [ne]
  obtain ⟨a,rfl⟩ := T.surjective t
  let A := {s : Overlap U 4 | (T a).val ⊆ s.val}
  have incl : ({i,j} : Set (Overlap U 4)) ⊆ A := by
    rintro s (rfl|h)
    · exact hi
    rw [mem_singleton_iff.mp h]
    exact hj
  have size : A.ncard = if ↑(T a).val ⊆ W then 1 else 2 := pair _
  have inside : ¬ ↑(T a).val ⊆ W := by
    intro sub
    have le := Set.ncard_le_ncard incl
    rw [Set.ncard_pair ne,size,if_pos sub] at le
    exact (by decide : ¬ (2 : ℕ) ≤ 1) le
  rw [if_neg inside] at size
  have eq := Set.eq_of_subset_of_ncard_le incl (size.trans (Set.ncard_pair ne).symm).le
  apply step i j
  refine ⟨a,?_,?_⟩
  · funext s
    have mem : a ∈ facets T s ↔ s = i ∨ s = j := by
      rw [mem_facets]
      change s ∈ A ↔ _
      rw [← eq,mem_insert_iff,mem_singleton_iff]
    have val : (∑ u ∈ facets T s, (atom a : Vec k) u) =
        if a ∈ facets T s then 1 else 0 := by
      simp [atom,Pi.basisFun_apply,Pi.single_apply]
    rw [val]
    by_cases h : s = i
    · subst s
      simp [atom,Pi.basisFun_apply,mem,ne]
    by_cases g : s = j
    · subst s
      simp [atom,Pi.basisFun_apply,mem,Ne.symm ne]
    simp [atom,Pi.basisFun_apply,mem,h,g]
  funext d
  have n : b d ≠ a := fun h => inside ((bd a).mp ⟨d,h⟩)
  simp [atom,Pi.basisFun_apply,n]

end
end WeakSakuma.Terminal
end
