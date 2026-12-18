module
public import DoubleSegments
public import TerminalCells

/-!
# Polygonal source loops

The first projection takes each ordered double segment to a segment.
A connected segment in a finite disjoint union of compact loops lies
on a single loop. This recovers finite hulls for each individual loop.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Topology Function Tower
noncomputable section

theorem Segments.component_hulls {Y L : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [Fintype L] {D : L → Set Y} (segments : Segments (⋃ i, D i))
    (closed : ∀ i, IsClosed (D i)) (sep : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    (i : L) : FiniteHulls (D i) 2 := by
  obtain ⟨J,inst,a,b,eq⟩ := segments
  let C := {j : J | (segment ℝ (a j) (b j) ∩ D i).Nonempty}
  let B := ⋃ j : {j : L // i ≠ j}, D j.val
  have cb : IsClosed B := isClosed_iUnion_of_finite fun j => closed j.val
  have cov : (⋃ j, segment ℝ (a j) (b j)) ⊆ D i ∪ B := by
    rw [← eq]
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    by_cases h : i = j
    · exact Or.inl (h.symm ▸ hj)
    exact Or.inr (mem_iUnion.mpr ⟨⟨j,h⟩,hj⟩)
  refine finite_hulls (s := fun j => {a j,b j}) (toFinite C) ?_ ?_
  · intro j _
    refine ⟨by simp,?_⟩
    by_cases h : a j = b j
    · simp [h]
    exact (ncard_pair h).le
  simp only [convexHull_pair]
  apply Subset.antisymm
  · intro x hx
    have h : x ∈ ⋃ j, segment ℝ (a j) (b j) := eq ▸ mem_iUnion.mpr ⟨i,hx⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    exact mem_iUnion₂.mpr ⟨j,⟨x,hj,hx⟩,hj⟩
  intro x hx
  obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp hx
  have sub : segment ℝ (a j) (b j) ⊆ D i ∪ B :=
    (subset_iUnion _ j).trans cov
  rcases sub hx with hi|hb
  · exact hi
  obtain ⟨y,_,hi,hb⟩ := isPreconnected_closed_iff.mp
    (convex_segment (a j) (b j)).isPreconnected _ _ (closed i) cb sub hj ⟨x,hx,hb⟩
  obtain ⟨k,hk⟩ := mem_iUnion.mp hb
  exact (disjoint_left.mp (sep i k.val k.property) hi hk).elim

theorem loop_hulls {V X L : Type} [Fintype V] [Fintype L] {K : Tower.Complex V}
    {g : StandardDisk → X} (e : StandardDisk ≃ₜ ↥K.points)
    (segments : Segments (doubleCoords e g)) (δ : L → T → StandardDisk)
    (emb : ∀ i, IsEmbedding (δ i))
    (sep : ∀ i j, i ≠ j → Disjoint (range (δ i)) (range (δ j)))
    (locus : ∀ z, (∃ w, z ≠ w ∧ g z = g w) ↔ ∃ i s, δ i s = z)
    (i : L) : FiniteHulls (range fun s => (e (δ i s)).val) 2 := by
  let D (j) := range fun s => (e (δ j s)).val
  have closed (j) : IsClosed (D j) :=
    (isCompact_range (e.continuous.comp (emb j).continuous).subtype_val).isClosed
  have dis (j k) (ne : j ≠ k) : Disjoint (D j) (D k) := by
    apply disjoint_left.mpr
    rintro _ ⟨s,rfl⟩ ⟨t,eq⟩
    exact disjoint_left.mp (sep j k ne) (mem_range_self s)
      ⟨t,e.injective (Subtype.ext eq)⟩
  refine Segments.component_hulls ?_ closed dis i
  let P := (LinearMap.fst ℝ (V → ℝ) (V → ℝ)).toAffineMap
  have eq : (⋃ j, D j) = P '' doubleCoords e g := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,s,rfl⟩ := mem_iUnion.mp hx
      obtain ⟨w,ne,eq⟩ := (locus _).mpr ⟨j,s,rfl⟩
      exact ⟨_,⟨(δ j s,w),⟨ne,eq⟩,rfl⟩,rfl⟩
    rintro ⟨_,⟨⟨z,w⟩,hz,rfl⟩,rfl⟩
    obtain ⟨j,s,rfl⟩ := (locus z).mp ⟨w,hz⟩
    exact mem_iUnion.mpr ⟨j,s,rfl⟩
  obtain ⟨J,inst,a,b,h⟩ := segments
  refine ⟨J,inst,P ∘ a,P ∘ b,?_⟩
  rw [eq,h,image_iUnion]
  exact iUnion_congr fun j => _root_.image_segment ℝ P (a j) (b j)

end
end WeakSakuma.Position
end
