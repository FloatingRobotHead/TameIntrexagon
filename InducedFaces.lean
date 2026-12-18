module
public import SakumaIII

/-!
# The induced nerve on a subset of labels

A simplex belongs to the induced nerve exactly when all its vertices
belong to the label subset. In particular every side of an included
triangle comes from an edge of the induced nerve.
-/
@[expose] public section
namespace WeakSakuma.Terminal
open Set Function
noncomputable section
variable {V X : Type} (U : V → Set X) (W : Set V)

abbrev induced (v : ↥W) := U v.val

/-- Include an overlap by forgetting that each label belongs to W. -/
def includeFace {k : ℕ} : Overlap (induced U W) k ↪ Overlap U k where
  toFun s := ⟨s.val.map (Embedding.subtype (· ∈ W)),by rw [Finset.card_map,s.property.1],by
    obtain ⟨x,h⟩ := s.property.2
    refine ⟨x,?_⟩
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
    exact h j hj⟩
  inj' := by
    intro a b h
    exact Subtype.ext (Finset.map_injective (Embedding.subtype (· ∈ W)) (congrArg Subtype.val h))

theorem include_subset {k l : ℕ} (s : Overlap (induced U W) k) (t : Overlap (induced U W) l) :
    (includeFace U W s).val ⊆ (includeFace U W t).val ↔ s.val ⊆ t.val :=
  Finset.map_subset_map (f := Embedding.subtype (· ∈ W))

theorem include_range {k : ℕ} (t : Overlap U k) :
    t ∈ Set.range (includeFace U W) ↔ (↑t.val : Set V) ⊆ W := by
  classical
  constructor
  · rintro ⟨s,rfl⟩ i hi
    change i ∈ s.val.map (Embedding.subtype (· ∈ W)) at hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
    exact j.property
  intro h
  obtain ⟨x,hx⟩ := t.property.2
  let f := Embedding.subtype (· ∈ W)
  let u := t.val.subtype (· ∈ W)
  have eq : u.map f = t.val := Finset.subtype_map_of_mem (fun _ hi => h hi)
  have size : u.card = k := by rw [← Finset.card_map f,eq,t.property.1]
  exact ⟨⟨u,size,x,fun i hi => hx i.val (Finset.mem_subtype.mp hi)⟩,Subtype.ext eq⟩

/-- Every face of an included simplex is also an included simplex. -/
theorem include_of_subset {k l : ℕ} (s : Overlap U k) (t : Overlap (induced U W) l)
    (h : s.val ⊆ (includeFace U W t).val) :
    ∃ r : Overlap (induced U W) k, includeFace U W r = s ∧ r.val ⊆ t.val := by
  have sub := (include_range U W _).mp (mem_range_self t)
  obtain ⟨r,rfl⟩ := (include_range U W s).mpr (fun _ hi => sub (h hi))
  exact ⟨r,rfl,(include_subset U W r t).mp h⟩

/-- Edge incidence in an enumeration of the ambient two-skeleton. -/
theorem include_edge {S : Skeleton} (E : Fin S.e ≃ Overlap U 2) (T : Fin S.f ≃ Overlap U 3)
    (sides : ∀ a t, a ∈ S.sidesOf t ↔ (E a).val ⊆ (T t).val)
    (a : Fin S.e) (t : Overlap (induced U W) 3)
    (h : a ∈ S.sidesOf (T.symm (includeFace U W t))) :
    ∃ r : Overlap (induced U W) 2, includeFace U W r = E a ∧ r.val ⊆ t.val := by
  apply include_of_subset U W
  simpa only [T.apply_symm_apply] using (sides a _).mp h

end
end WeakSakuma.Terminal
end
