module

public import Mathlib.Topology.Instances.AddCircle.Real

@[expose] public section

/-! The universal covering of the product of the two-torus and the line. -/
namespace Tame.Cylinder
noncomputable section

abbrev X := (ℝ × ℝ) × ℝ
abbrev Y := (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) × ℝ
abbrev Total := X
abbrev Base := Y

def cover (x : X) : Y := ((x.1.1, x.1.2), x.2)

end
end Tame.Cylinder
