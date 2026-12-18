module
public import CycleCoords
public import CycleSegments
public import CycleSwap

/-!
# Embedded projections from an orientation of the segments

If one outgoing edge and one incoming edge meet at each vertex, and
swapping the two preimages reverses each directed edge, every source
circle projects injectively. This argument only uses finite paths,
the swap involution, and connectedness.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Function Topology Tower
noncomputable section

variable {V X : Type} [Fintype V] {K : Tower.Complex V} {g : StandardDisk → X}
  (e : StandardDisk ≃ₜ ↥K.points)

theorem double_off (g : StandardDisk → X) : ∀ x ∈ doubleCoords e g, x.1 ≠ x.2 := by
  rintro _ ⟨z,hz,rfl⟩ eq
  exact hz.1 (e.injective (Subtype.ext eq))

theorem double_swap (two : AtMostTwo g) {x y} (hx : x ∈ doubleCoords e g)
    (hy : y ∈ doubleCoords e g) {z w : StandardDisk} (neq : z ≠ w) (eq : g z = g w)
    (ex : (e z).val = x.1) (ey : (e w).val = y.1) :
    x.swap = y := by
  have proj := (pair_projections two e).1
  have a : pairCoords e (z,w) = x := proj ⟨(z,w),⟨neq,eq⟩,rfl⟩ hx ex
  have b : pairCoords e (w,z) = y := proj ⟨(w,z),⟨neq.symm,eq.symm⟩,rfl⟩ hy ey
  rw [← a,← b]
  rfl

theorem projected_circles [TopologicalSpace X] [T2Space X]
    (two : AtMostTwo g) (cg : Continuous g) {J : Type} [Fintype J]
    (a b : J → (V → ℝ) × (V → ℝ))
    (cover : doubleCoords e g = ⋃ i, segment ℝ (a i) (b i))
    (ne : ∀ j, a j ≠ b j)
    (meet : ∀ i j, i ≠ j → ∀ x ∈ segment ℝ (a i) (b i),
      x ∈ segment ℝ (a j) (b j) → x = a i ∨ x = b i)
    (degree : ∀ x, (∃ j, x = a j ∨ x = b j) →
      ∃ j k, j ≠ k ∧ ∀ i, (x = a i ∨ x = b i) ↔ i = j ∨ i = k)
    (ia : Injective a) (ib : Injective b)
    (rev : ∀ i, ∃ j, (a i).swap = b j ∧ (b i).swap = a j) :
    ∃ (L : Type) (_ : Fintype L) (δ : L → T → StandardDisk),
      (∀ i, IsEmbedding (δ i)) ∧
      (∀ i j, i ≠ j → Disjoint (range (δ i)) (range (δ j))) ∧
      (∀ z, (∃ w, z ≠ w ∧ g z = g w) ↔ ∃ i s, δ i s = z) ∧
      ∀ i, IsEmbedding (g ∘ δ i) := by
  have join (i : J) : ∃ j, b i = a j := by
    obtain ⟨j,k,d,eq⟩ := degree (b i) ⟨i,.inr rfl⟩
    rcases (eq i).mp (.inr rfl) with rfl|rfl
    · exact ⟨k,((eq k).mpr (.inr rfl)).resolve_right (fun h => d (ib h))⟩
    exact ⟨j,((eq j).mpr (.inl rfl)).resolve_right (fun h => d (ib h.symm))⟩
  obtain ⟨L,fin,γ,emb,sep,cov⟩ := cycle_segments a b ne meet degree
  obtain ⟨δ,ed,sd,locus,eq⟩ := double_circles e two γ emb sep (cover.trans cov)
  refine ⟨L,fin,δ,ed,sd,locus,fun i => ?_⟩
  apply IsClosedEmbedding.isEmbedding
  apply (cg.comp (ed i).continuous).isClosedEmbedding
  intro s t h
  by_contra d
  have sub : range (γ i) ⊆ ⋃ j, segment ℝ (a j) (b j) := by
    rw [cov]
    exact subset_iUnion (fun j => range (γ j)) i
  have inc : range (γ i) ⊆ doubleCoords e g := by rwa [cover]
  have swapping := double_swap e two (inc (mem_range_self s)) (inc (mem_range_self t))
    ((ed i).injective.ne d) h (eq i s) (eq i t)
  have off : ∀ x ∈ ⋃ j, segment ℝ (a j) (b j), x.1 ≠ x.2 := by
    rw [← cover]
    exact double_off e g
  exact no_pair_swap a b ia ib join rev meet off (isPreconnected_range (emb i).continuous)
    sub (mem_range_self s) ⟨t,swapping.symm⟩

end
end WeakSakuma.Position
end
