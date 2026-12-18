module
public import CycleRealize
public import CycleGraph

/-!
# A finite straight graph of degree two is a union of embedded circles
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology
noncomputable section

theorem cycle_segments {J E : Type} [Fintype J] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : J → E) (ne : ∀ j, a j ≠ b j)
    (meet : ∀ i j, i ≠ j → ∀ x ∈ segment ℝ (a i) (b i),
      x ∈ segment ℝ (a j) (b j) → x = a i ∨ x = b i)
    (degree : ∀ x : E, (∃ j, x = a j ∨ x = b j) →
      ∃ j k, j ≠ k ∧ ∀ i, (x = a i ∨ x = b i) ↔ i = j ∨ i = k) :
    ∃ (L : Type) (_ : Fintype L) (γ : L → T → E), (∀ i, IsEmbedding (γ i)) ∧
      (∀ i j, i ≠ j → Disjoint (range (γ i)) (range (γ j))) ∧
      (⋃ j, segment ℝ (a j) (b j)) = ⋃ i, range (γ i) := by
  obtain ⟨L,fin,n,nz,e,s,inj,dis,cov,edges,ends⟩ := cycle_graph a b ne degree
  letI : ∀ l, NeZero (n l) := nz
  obtain ⟨γ,yes⟩ := SegmentCycle.realize a b ne meet e s inj dis cov edges ends
  exact ⟨L,fin,γ,yes⟩

end
end WeakSakuma
end
