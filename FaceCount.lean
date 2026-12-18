module
public import LinkCount

/-!
# Counting tetrahedron and triangle incidences

Each tetrahedron has four triangular faces. A triangle on the full
boundary subcomplex is counted once, and every other triangle twice.
-/
@[expose] public section
namespace WeakSakuma.Terminal
open Set Function
noncomputable section

variable {V X : Type} (U : V → Set X)

theorem overlap_restrict (W : Set V) (k : ℕ) :
    {t : Overlap U k | (↑t.val : Set V) ⊆ W}.ncard =
      Nat.card (Overlap (fun v : ↥W => U v.val) k) := by
  classical
  let R := {t : Overlap U k | (↑t.val : Set V) ⊆ W}
  let f (s : Overlap (fun v : ↥W => U v.val) k) : ↥R := by
    refine ⟨⟨s.val.map (Embedding.subtype (· ∈ W)),(Finset.card_map _).trans s.property.1,?_⟩,?_⟩
    · obtain ⟨x,h⟩ := s.property.2
      refine ⟨x,fun i hi => ?_⟩
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
      exact h j hj
    intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
    exact j.property
  have maps (s) : (f s).val.val = s.val.map (Embedding.subtype (· ∈ W)) := rfl
  have inj : Injective f := by
    intro s t h
    apply Subtype.ext
    ext i
    have eq : s.val.map (Embedding.subtype (· ∈ W)) = t.val.map (Embedding.subtype (· ∈ W)) :=
      (maps s).symm.trans ((congrArg (fun a : ↥R => a.val.val) h).trans (maps t))
    rw [← Finset.mem_map' (Embedding.subtype (· ∈ W)),eq,Finset.mem_map']
  have sur : Surjective f := by
    intro y
    let a := y.val.val.subtype (· ∈ W)
    have inc : ∀ i ∈ y.val.val, i ∈ W := fun _ hi => y.property hi
    have size : a.card = k := by
      rw [show a = _ from rfl,Finset.card_subtype,Finset.filter_true_of_mem inc,y.val.property.1]
    obtain ⟨x,h⟩ := y.val.property.2
    let t : Overlap (fun v : ↥W => U v.val) k := ⟨a,size,x,fun j hj => h _ (Finset.mem_subtype.mp hj)⟩
    refine ⟨t,Subtype.ext (Subtype.ext ?_)⟩
    rw [maps]
    ext i
    constructor
    · intro hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
      exact Finset.mem_subtype.mp hj
    intro hi
    exact Finset.mem_map.mpr ⟨⟨i,inc i hi⟩,Finset.mem_subtype.mpr hi,rfl⟩
  exact (Nat.card_coe_set_eq R).symm.trans (Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩).symm)

theorem overlap_faces {k n : ℕ} (s : Overlap U n) :
    {t : Overlap U k | t.val ⊆ s.val}.ncard = n.choose k := by
  classical
  have eq : {t : Overlap U k | t.val ⊆ s.val}.ncard =
      (↑(s.val.powersetCard k) : Set (Finset V)).ncard := by
    refine Set.ncard_congr (fun t _ => t.val) (fun t ht =>
      Finset.mem_powersetCard.mpr ⟨ht,t.property.1⟩) (fun _ _ _ _ h => Subtype.ext h) ?_
    intro a ha
    obtain ⟨sub,card⟩ := Finset.mem_powersetCard.mp ha
    obtain ⟨x,h⟩ := s.property.2
    exact ⟨⟨a,card,x,fun i hi => h i (sub hi)⟩,sub,rfl⟩
  rw [eq,Set.ncard_coe_finset,Finset.card_powersetCard,s.property.1]

private theorem flags_card {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (∑ x : α, if p x then (1:ℤ) else 0) = ({x | p x}.ncard : ℤ) := by
  rw [Finset.sum_boole,← Set.ncard_coe_finset]
  congr 2
  ext i
  simp

open scoped Classical in
theorem face_count [Fintype V] (W : Set V)
    (pair : ∀ t : Overlap U 3, {s : Overlap U 4 | t.val ⊆ s.val}.ncard =
      if (↑t.val : Set V) ⊆ W then 1 else 2) :
    4 * (Nat.card (Overlap U 4) : ℤ) + Nat.card (Overlap (fun v : ↥W => U v.val) 3) =
      2 * Nat.card (Overlap U 3) := by
  classical
  have byTet (s : Overlap U 4) :
      (∑ t : Overlap U 3, if t.val ⊆ s.val then (1:ℤ) else 0) = 4 := by
    rw [flags_card,overlap_faces]
    decide
  have byTri (t : Overlap U 3) :
      (∑ s : Overlap U 4, if t.val ⊆ s.val then (1:ℤ) else 0) +
        (if (↑t.val : Set V) ⊆ W then 1 else 0) = 2 := by
    rw [flags_card,pair]
    split <;> decide
  have eq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun t _ => byTri t)
  rw [Finset.sum_add_distrib,Finset.sum_comm,flags_card,overlap_restrict] at eq
  simp_rw [byTet] at eq
  rw [Finset.sum_const,Finset.sum_const,Finset.card_univ,Finset.card_univ,nsmul_eq_mul,
    nsmul_eq_mul,mul_comm,mul_comm _ (2:ℤ)] at eq
  simpa only [Nat.card_eq_fintype_card] using eq

end
end WeakSakuma.Terminal
end
