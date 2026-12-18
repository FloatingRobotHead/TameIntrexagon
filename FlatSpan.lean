module
public import FlatTools
@[expose] public section
namespace WeakSakuma
open Set Topology
noncomputable section
variable {X : Type} [TopologicalSpace X]
def FlatSpan (q : X → R3) (a : T → X) (U : Set X) : Prop :=
  ∃ e : StandardDisk → X, IsClosedEmbedding e ∧ (∀ s, e (diskBoundary s) = a s) ∧
    (∀ z : StandardDisk, ‖z.val‖ < 1 → e z ∈ U) ∧ FlatCover (range (q ∘ e)) 2

theorem FlatSpan.spans {q : X → R3} {a : T → X} {U : Set X} (d : FlatSpan q a U) : Spans a U := by
  obtain ⟨e,he,b,i,_⟩ := d
  exact ⟨e,he,b,i⟩

end
end WeakSakuma
end
