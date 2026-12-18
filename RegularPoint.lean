module
public import FiniteCells

/-! # A regular point of a disk carried by finitely many affine planes -/
@[expose] public section
namespace WeakSakuma
open Set
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def PlaneRegular (P L : Set (AffineSubspace ℝ E)) (x : E) (p : AffineSubspace ℝ E) : Prop :=
  p ∈ P ∧ x ∈ p ∧ (∀ q ∈ P, x ∈ q → q = p) ∧ ∀ l ∈ L, x ∉ l

end WeakSakuma
end
