module
public import InducedFaces

/-!
# Coboundary commutes with restriction to an induced nerve

Number the simplices on the two nerves independently. The resulting
index maps identify the entire set of sides of each included triangle,
so restriction preserves its coboundary sum.
-/
@[expose] public section
namespace WeakSakuma.Terminal
open Set Function
noncomputable section
variable {V X : Type} (U : V → Set X) (W : Set V)

section
variable {k i j : ℕ} (T : Fin i ≃ Overlap U k) (T' : Fin j ≃ Overlap (induced U W) k)

/-- Include a simplex using the chosen enumerations on both nerves. -/
def indexMap : Fin j ↪ Fin i :=
  (T'.toEmbedding.trans (includeFace U W)).trans T.symm.toEmbedding

theorem index_apply (t : Fin j) :
    T (indexMap U W T T' t) = includeFace U W (T' t) :=
  T.apply_symm_apply _

theorem index_range (t : Fin i) :
    t ∈ Set.range (indexMap U W T T') ↔ (↑(T t).val : Set V) ⊆ W := by
  rw [← include_range]
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨T' u,(index_apply U W T T' u).symm⟩
  rintro ⟨s,h⟩
  exact ⟨T'.symm s,T.injective (by rw [index_apply,T'.apply_symm_apply,h])⟩

end

variable (S B : Skeleton) (E : Fin S.e ≃ Overlap U 2) (T : Fin S.f ≃ Overlap U 3)
    (E' : Fin B.e ≃ Overlap (induced U W) 2) (T' : Fin B.f ≃ Overlap (induced U W) 3)
    (sides : ∀ a t, a ∈ S.sidesOf t ↔ (E a).val ⊆ (T t).val)
    (sides' : ∀ a t, a ∈ B.sidesOf t ↔ (E' a).val ⊆ (T' t).val)
include sides sides'

theorem index_sides (a : Fin B.e) (t : Fin B.f) :
    indexMap U W E E' a ∈ S.sidesOf (indexMap U W T T' t) ↔ a ∈ B.sidesOf t := by
  rw [sides,sides',index_apply,index_apply,include_subset]

theorem index_sides_eq (t : Fin B.f) :
    S.sidesOf (indexMap U W T T' t) = (B.sidesOf t).map (indexMap U W E E') := by
  ext a
  rw [Finset.mem_map]
  constructor
  · intro h
    obtain ⟨r,eq,sub⟩ := include_edge U W E T sides a (T' t) h
    refine ⟨E'.symm r,?_,E.injective ?_⟩
    · rwa [sides',E'.apply_symm_apply]
    rw [index_apply,E'.apply_symm_apply,eq]
  rintro ⟨i,hi,rfl⟩
  exact (index_sides U W S B E T E' T' sides sides' i t).mpr hi

theorem induced_chain (dis : S.Distinct) (dis' : B.Distinct) (x : Vec S.e) :
    S.d₁ x ∘ indexMap U W T T' = B.d₁ (x ∘ indexMap U W E E') := by
  funext t
  rw [Function.comp_apply,Skeleton.by_sides dis,Skeleton.by_sides dis',
    index_sides_eq U W S B E T E' T' sides sides',Finset.sum_map]
  rfl

end
end WeakSakuma.Terminal
end
