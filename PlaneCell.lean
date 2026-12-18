module

public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-! Closed squares on an integer lattice of mesh r. -/
namespace Tame.PlaneHull
open Set
noncomputable section

def cell (r : ℝ) (i : ℤ × ℤ) : Set (ℝ × ℝ) :=
  Icc (r*i.1) (r*i.1+r) ×ˢ Icc (r*i.2) (r*i.2+r)

def center (r : ℝ) (i : ℤ × ℤ) : ℝ × ℝ := (r*i.1+r/2,r*i.2+r/2)

end
end Tame.PlaneHull
