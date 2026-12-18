module
public import OrientedNormal
public import DoubleBlocks

/-!
# A scalar orientation for ordered intersection segments

The sum of the two positions gives a symmetric displacement even before
one uses the fact that the two positions coincide. Reversing the segment
or exchanging the two sheets each negates the orientation.
-/
@[expose] public section
namespace WeakSakuma.Position
noncomputable section
variable {V : Type} [Fintype V] (u : Orientation V) (v : V → R3)
    (S T : Finset V) (x y : (V → ℝ) × (V → ℝ))

def pairSign :=
  vol (normalAt u v S) (normalAt u v T)
    ((combine v y.1 + combine v y.2) - (combine v x.1 + combine v x.2))

theorem pairSign_neg : pairSign u v S T y x = -pairSign u v S T x y := by
  have neg (a b p q : R3) : vol a b (p-q) = -vol a b (q-p) := by
    simp [vol]
    ring
  exact neg _ _ _ _

theorem pairSign_swap : pairSign u v T S x.swap y.swap = -pairSign u v S T x y := by
  have swap (a b p : R3) : vol b a p = -vol a b p := by
    simp [vol]
    ring
  change vol (normalAt u v T) (normalAt u v S)
    ((combine v y.2 + combine v y.1) - (combine v x.2 + combine v x.1)) = _
  rw [add_comm (combine v y.2),add_comm (combine v x.2)]
  exact swap _ _ _

end
end WeakSakuma.Position
end
