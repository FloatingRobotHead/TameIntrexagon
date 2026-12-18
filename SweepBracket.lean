module

public import MixedBracket
public import HitTargets
public import SweepRestrict

@[expose] public section

/-!
# Signs in a bracket of three hits

Adapted from the parallel MixedBracket development, using the sweep
restriction for all six columns and its red-nearer counterpart.

The two ordered records need only share the spatial hit of the other
color. A positive departure at the first mixed hit excludes a positive
departure at the shared hit. A negative departure at the shared hit
forces the last mixed hit to be inactive.
-/
namespace Tame.Ray.Box
open Set Topology Filter Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {m n k : ℕ} {rev : Bool}

open Mixed
variable {E : PlaneEquation A.P}

theorem Mixed.access_hit (b : Bool) {u : ℝ} (z : (A.test m n k).S) :
    Access K E u (A.hitPoint b z) ↔
      (A.test m n k).side E.H E.d z.val (ConeTest.sweepAxis b) u := by
  unfold ScaleArray.hitPoint
  rw [access_curve]
  cases b <;> exact (mem_closure_iff_frequently (s := {x : ℝ | 0 < u * (E.H (K.curve x) - E.d)})).symm

end
end Tame.Ray.Box
