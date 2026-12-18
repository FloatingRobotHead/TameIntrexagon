module
public import TerminalCells

/-!
# Containment in finitely many affine subspaces

The definition refers only to the image. No linear parametrization,
face structure or triangulation is required.
-/
@[expose] public section
namespace WeakSakuma
open Set
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def FlatCover (S : Set E) (n : ℕ) : Prop :=
  ∃ A : Set (AffineSubspace ℝ E), A.Finite ∧
    (∀ a ∈ A, Module.finrank ℝ a.direction ≤ n) ∧ ∀ x ∈ S, ∃ a ∈ A, x ∈ a

end
end WeakSakuma
end
