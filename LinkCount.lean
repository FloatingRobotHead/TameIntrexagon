module
public import SakumaIII

/-!
# Flags of simplices and links

Deleting a distinguished vertex gives a bijection from simplices
through that vertex to the simplices of its link. This bijection
preserves face inclusions and counts each simplex once per vertex.
The empty face needs a nonempty vertex set in the cover, since the
definition of an overlap requires an ambient witness.
-/
@[expose] public section
namespace WeakSakuma.Terminal
open Set Function
noncomputable section

variable {V X : Type} (U : V → Set X)

abbrev linkFamily (v : V) (i : {i : V // i ≠ v}) := U v ∩ U i.val

namespace Overlap
open scoped Classical
variable (v : V) {k l : ℕ}

/-- Delete the marked vertex from an incident simplex. -/
def dropVertex (s : {s : Overlap U (k+1) // v ∈ s.val}) :
    Overlap (linkFamily U v) k := by
  refine ⟨s.val.val.subtype (· ≠ v),?_,?_⟩
  · rw [Finset.card_subtype,Finset.filter_ne',Finset.card_erase_of_mem s.property,
      s.val.property.1,Nat.add_sub_cancel]
  obtain ⟨x,hx⟩ := s.val.property.2
  exact ⟨x,fun i hi => ⟨hx _ s.property,hx i.val (Finset.mem_subtype.mp hi)⟩⟩

theorem drop_sub {s : {s : Overlap U (k+1) // v ∈ s.val}}
    {t : {t : Overlap U (l+1) // v ∈ t.val}} :
    (dropVertex U v s).val ⊆ (dropVertex U v t).val ↔ s.val.val ⊆ t.val.val := by
  constructor
  · intro h i hi
    by_cases e : i = v
    · exact e.symm ▸ t.property
    have m : (⟨i,e⟩ : {i : V // i ≠ v}) ∈ (dropVertex U v s).val := Finset.mem_subtype.mpr hi
    exact Finset.mem_subtype.mp (h m)
  intro h _ hi
  exact Finset.mem_subtype.mpr (h (Finset.mem_subtype.mp hi))

theorem drop_inj : Injective (dropVertex U v (k := k)) := by
  intro s t h
  refine Subtype.ext (Subtype.ext (Finset.Subset.antisymm
    ((drop_sub U v).mp ?_) ((drop_sub U v).mp ?_)))
  · rw [h]
  rw [h]

theorem drop_surj (h : 0 < k ∨ (U v).Nonempty) :
    Surjective (dropVertex U v (k := k)) := by
  intro y
  have meet : ∃ x ∈ U v, ∀ i ∈ y.val, x ∈ U i.val := by
    by_cases ne : y.val.Nonempty
    · obtain ⟨x,hx⟩ := y.property.2
      obtain ⟨i,hi⟩ := ne
      exact ⟨x,(hx i hi).1,fun j hj => (hx _ hj).2⟩
    have no : ¬ 0 < k := fun pos => ne (Finset.card_pos.mp (y.property.1.symm ▸ pos))
    obtain ⟨x,hx⟩ := h.resolve_left no
    exact ⟨x,hx,fun i hi => (ne ⟨i,hi⟩).elim⟩
  obtain ⟨x,mem,hx⟩ := meet
  let f := Embedding.subtype (fun i : V => i ≠ v)
  let s := insert v (y.val.map f)
  have n : v ∉ y.val.map f := by
    intro e
    obtain ⟨i,_,p⟩ := Finset.mem_map.mp e
    exact i.property p
  have card : s.card = k+1 := by
    rw [show s = _ from rfl,Finset.card_insert_of_notMem n,Finset.card_map,y.property.1]
  have all (w) (hw : w ∈ s) : x ∈ U w := by
    rcases Finset.mem_insert.mp hw with rfl|q
    · exact mem
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp q
    exact hx i hi
  let t : Overlap U (k+1) := ⟨s,card,x,all⟩
  refine ⟨⟨t,Finset.mem_insert_self _ _⟩,Subtype.ext ?_⟩
  ext i
  change i ∈ s.subtype (· ≠ v) ↔ i ∈ y.val
  rw [Finset.mem_subtype,Finset.mem_insert,or_iff_right i.property]
  exact Finset.mem_map' f

end Overlap

private theorem sum_links_aux [Fintype V] (k : ℕ)
    (h : ∀ v, 0 < k ∨ (U v).Nonempty) :
    (∑ v : V, (Nat.card (Overlap (linkFamily U v) k) : ℤ)) =
      (k+1 : ℤ) * Nat.card (Overlap U (k+1)) := by
  classical
  have count (v : V) : (Nat.card (Overlap (linkFamily U v) k) : ℤ) =
      ∑ s : Overlap U (k+1), if v ∈ s.val then (1:ℤ) else 0 := by
    let eq := Equiv.ofBijective (Overlap.dropVertex U v)
      ⟨Overlap.drop_inj U v,Overlap.drop_surj U v (h v)⟩
    rw [← Nat.card_congr eq,Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.sum_boole]
  simp_rw [count]
  rw [Finset.sum_comm]
  have flags (s : Overlap U (k+1)) :
      (∑ v : V, if v ∈ s.val then (1:ℤ) else 0) = (k+1 : ℤ) := by
    rw [Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter,s.property.1]
    simp
  simp_rw [flags]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card,mul_comm]

theorem sum_links [Fintype V] (k : ℕ) (pos : 0 < k) :
    (∑ v : V, (Nat.card (Overlap (fun i : {i : V // i ≠ v} => U v ∩ U i.val) k) : ℤ)) =
      (k+1 : ℤ) * Nat.card (Overlap U (k+1)) :=
  sum_links_aux U k (fun _ => Or.inl pos)

theorem sum_links_nonempty [Fintype V] (k : ℕ) (ne : ∀ v, (U v).Nonempty) :
    (∑ v : V, (Nat.card (Overlap (fun i : {i : V // i ≠ v} => U v ∩ U i.val) k) : ℤ)) =
      (k+1 : ℤ) * Nat.card (Overlap U (k+1)) :=
  sum_links_aux U k (fun v => Or.inr (ne v))

theorem link_cofaces (v : V)
    (e : Overlap (fun i : {i : V // i ≠ v} => U v ∩ U i.val) 2) :
    ∃ t : Overlap U 3, v ∈ t.val ∧
      ({a : Overlap (fun i : {i : V // i ≠ v} => U v ∩ U i.val) 3 | e.val ⊆ a.val} : Set _).ncard =
        ({s : Overlap U 4 | t.val ⊆ s.val} : Set _).ncard := by
  obtain ⟨t,rfl⟩ := Overlap.drop_surj U v (k := 2) (Or.inl (by decide)) e
  refine ⟨t.val,t.property,Eq.symm ?_⟩
  have inc (s : Overlap U 4) (hs : t.val.val ⊆ s.val) : v ∈ s.val := hs t.property
  refine Set.ncard_congr (fun s hs => Overlap.dropVertex U v (k := 3) ⟨s,inc s hs⟩) ?_ ?_ ?_
  · intro s hs
    exact (Overlap.drop_sub U v).mpr hs
  · intro s r hs hr eq
    exact congrArg Subtype.val (Overlap.drop_inj U v eq)
  intro a ha
  obtain ⟨s,rfl⟩ := Overlap.drop_surj U v (k := 3) (Or.inl (by decide)) a
  exact ⟨s.val,(Overlap.drop_sub U v).mp ha,rfl⟩

end
end WeakSakuma.Terminal
end
