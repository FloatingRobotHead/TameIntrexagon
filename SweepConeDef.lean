module

public import ForcedSigns

@[expose] public section

/-!
# Coordinates of a two-color sweep

The mixed color is `rev`. In angular order the horizontal and vertical
axes have indices 0 and 5. A signed column can contribute negatively in
coordinate `b` only away from the perpendicular axis.
-/

namespace Tame.Ray.Box.ConeTest
open Set
noncomputable section

def sweepAxis (b : Bool) : Fin 6 := if b then 5 else 0

variable {K : Knot} (D : ConeTest K) {P : Set Space}

def sweepNonneg (E : PlaneEquation P) (z : D.S) (b : Bool) : Prop :=
  ∀ j : Fin 6, j ≠ sweepAxis (!b) → ¬ D.side E.H E.d z.val j (-Model.orient j)

/-- The two station multipliers are `r` on the other color and `d` on the
mixed color. The decay factors `x` and `y` remain in coordinate order. -/
def sweepHit (E : PlaneEquation P) (z : D.S) (rev : Bool) (x y r d : ℝ) : Prop :=
  D.cone E.H E.d z.val ((if rev then r else d)*x, (if rev then d else r)*y)

end
end Tame.Ray.Box.ConeTest
