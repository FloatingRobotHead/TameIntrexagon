module

public import CylinderShell
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-! Two successive polar changes of coordinates for an open torus shell. -/
namespace Tame.Cylinder
noncomputable section

def tube (u : AddCircle (1:ℝ) → ℝ × ℝ) (c A B : ℝ) (p : Base) : Space :=
  let q := (c, (0 : ℝ)) + Real.exp (A*p.2+B) • u p.1.2
  coord.symm (Real.exp q.1 • u p.1.1, q.2)

end
end Tame.Cylinder
