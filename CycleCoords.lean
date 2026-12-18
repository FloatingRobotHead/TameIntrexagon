module
public import PairSmall

/-!
# Passing from ordered pairs of coordinates to the disk

On the double locus the first projection is injective. It gives
embedded disjoint circles in the source disk, and their exact coordinate
formulas are retained.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Function Topology Tower
noncomputable section

theorem double_circles {V X : Type} [Fintype V] {K : Tower.Complex V}
    {g : StandardDisk → X} (e : StandardDisk ≃ₜ ↥K.points) (two : AtMostTwo g)
    {L : Type} (γ : L → T → (V → ℝ) × (V → ℝ)) (emb : ∀ i, IsEmbedding (γ i))
    (sep : ∀ i j, i ≠ j → Disjoint (range (γ i)) (range (γ j)))
    (cover : doubleCoords e g = ⋃ i, range (γ i)) :
    ∃ δ : L → T → StandardDisk, (∀ i, IsEmbedding (δ i)) ∧
      (∀ i j, i ≠ j → Disjoint (range (δ i)) (range (δ j))) ∧
      (∀ z, (∃ w, z ≠ w ∧ g z = g w) ↔ ∃ i s, δ i s = z) ∧
      (∀ i s, (e (δ i s)).val = (γ i s).1) := by
  have hit (i s) : γ i s ∈ doubleCoords e g := by
    rw [cover]
    exact mem_iUnion.mpr ⟨i,s,rfl⟩
  have mem (i s) : (γ i s).1 ∈ K.points := by
    obtain ⟨z,_,h⟩ := hit i s
    rw [← h]
    exact (e z.1).property
  let δ (i : L) (s : T) := e.symm ⟨(γ i s).1,mem i s⟩
  have eq (i s) : (e (δ i s)).val = (γ i s).1 := congrArg Subtype.val (e.apply_symm_apply _)
  have back {i j : L} {s t : T} (h : δ i s = δ j t) : γ i s = γ j t := by
    apply (pair_projections two e).1 (hit i s) (hit j t)
    rw [← eq,h,eq]
  refine ⟨δ,?_,?_,?_,eq⟩
  · intro i
    have c : Continuous (δ i) :=
      e.symm.continuous.comp ((emb i).continuous.fst.subtype_mk (mem i))
    exact (c.isClosedEmbedding (fun _ _ h => (emb i).injective (back h))).isEmbedding
  · intro i j h
    apply Set.disjoint_left.mpr
    rintro _ ⟨s,rfl⟩ ⟨t,f⟩
    exact Set.disjoint_left.mp (sep i j h) ⟨s,rfl⟩ ⟨t,back f⟩
  intro z
  constructor
  · rintro ⟨w,d,h⟩
    have a : pairCoords e (z,w) ∈ doubleCoords e g := ⟨(z,w),⟨d,h⟩,rfl⟩
    rw [cover] at a
    obtain ⟨i,s,u⟩ := mem_iUnion.mp a
    exact ⟨i,s,e.injective (Subtype.ext ((eq i s).trans (congrArg Prod.fst u)))⟩
  rintro ⟨i,s,rfl⟩
  obtain ⟨⟨x,y⟩,⟨d,h⟩,f⟩ := hit i s
  have hx : δ i s = x :=
    e.injective (Subtype.ext ((eq i s).trans (congrArg Prod.fst f.symm)))
  exact ⟨y,by rw [hx]; exact ⟨d,h⟩⟩

end
end WeakSakuma.Position
end
