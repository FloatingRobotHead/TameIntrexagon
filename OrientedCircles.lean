module
public import CycleSign
public import ProjectedCircles

/-!
# Coherent signs give embedded projected double circles

Choose the direction of each segment by its sign. Opposite signs
at each join give one edge in each direction. Coordinate swap reverses
the resulting orientation.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Function Topology Tower
noncomputable section

variable {V X : Type} [Fintype V] {K : Tower.Complex V} {g : StandardDisk → X}
  (e : StandardDisk ≃ₜ ↥K.points)

theorem oriented_circles [TopologicalSpace X] [T2Space X]
    (two : AtMostTwo g) (cg : Continuous g) {J : Type} [Fintype J]
    (a b : J → (V → ℝ) × (V → ℝ))
    (cover : doubleCoords e g = ⋃ i, segment ℝ (a i) (b i))
    (ne : ∀ j, a j ≠ b j)
    (meet : ∀ i j, i ≠ j → ∀ x ∈ segment ℝ (a i) (b i),
      x ∈ segment ℝ (a j) (b j) → x = a i ∨ x = b i)
    (degree : ∀ x, (∃ j, x = a j ∨ x = b j) →
      ∃ j k, j ≠ k ∧ ∀ i, (x = a i ∨ x = b i) ↔ i = j ∨ i = k)
    (sign : J → ((V → ℝ) × (V → ℝ)) → ((V → ℝ) × (V → ℝ)) → ℝ)
    (flip : ∀ i, ∃ j, ((a i).swap = a j ∧ (b i).swap = b j ∨
      (a i).swap = b j ∧ (b i).swap = a j) ∧ ∀ x y, sign j x.swap y.swap = -sign i x y)
    (nonzero : ∀ i, sign i (a i) (b i) ≠ 0)
    (neg : ∀ i x y, sign i x y = -sign i y x)
    (adj : ∀ i j, i ≠ j → ∀ x y z,
      (x = a i ∧ y = b i ∨ x = b i ∧ y = a i) →
      (x = a j ∧ z = b j ∨ x = b j ∧ z = a j) →
      sign i x y * sign j x z < 0) :
    ∃ (L : Type) (_ : Fintype L) (δ : L → T → StandardDisk),
      (∀ i, IsEmbedding (δ i)) ∧
      (∀ i j, i ≠ j → Disjoint (range (δ i)) (range (δ j))) ∧
      (∀ z, (∃ w, z ≠ w ∧ g z = g w) ↔ ∃ i s, δ i s = z) ∧
      ∀ i, IsEmbedding (g ∘ δ i) := by
  obtain ⟨A,B,ends,ia,ib,rev⟩ := cycle_sign a b Prod.swap sign flip nonzero neg adj
  have seg (i) : segment ℝ (A i) (B i) = segment ℝ (a i) (b i) := by
    rcases ends i with ⟨u,v⟩|⟨u,v⟩
    · rw [u,v]
    rw [u,v,segment_symm]
  have mem (x i) : (x = A i ∨ x = B i) ↔ (x = a i ∨ x = b i) := by
    rcases ends i with ⟨u,v⟩|⟨u,v⟩
    · rw [u,v]
    rw [u,v,or_comm]
  refine projected_circles e two cg A B ?_ ?_ ?_ ?_ ia ib rev
  · rw [cover]
    exact iUnion_congr fun i => (seg i).symm
  · intro i
    rcases ends i with ⟨u,v⟩|⟨u,v⟩
    · rw [u,v]; exact ne i
    rw [u,v]; exact (ne i).symm
  · intro i j d x hi hj
    exact (mem x i).mpr (meet i j d x (by rwa [← seg]) (by rwa [← seg]))
  · simpa only [mem] using degree

end
end WeakSakuma.Position
end
