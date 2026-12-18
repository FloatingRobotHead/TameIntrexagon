module
public import CappedCircles

/-!
# Matching the two parametrizations of a double circle

Recover the parameter change from the two projected embeddings.
The two lifts remain distinct because their source circles are disjoint.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology

theorem CappedCircles.mate {X : Type} [TopologicalSpace X]
    {f : StandardDisk → X} {U : Set X} (H : CappedCircles f U)
    {i j : H.L} (ne : i ≠ j) (same : range (f ∘ H.γ i) = range (f ∘ H.γ j)) :
    ∃ η : T → StandardDisk, Continuous η ∧ range η = range (H.γ j) ∧
      (∀ s, H.γ i s ≠ η s) ∧ ∀ s, f (η s) = f (H.γ i s) := by
  obtain ⟨h,m⟩ := trace_matching (H.projected i) (H.projected j) same
  refine ⟨H.γ j ∘ h,(H.emb j).continuous.comp h.continuous,
    h.surjective.range_comp (H.γ j),?_,m⟩
  intro s e
  exact Set.disjoint_left.mp (H.sep i j ne) (mem_range_self s) ⟨h s,e.symm⟩

end WeakSakuma
end
