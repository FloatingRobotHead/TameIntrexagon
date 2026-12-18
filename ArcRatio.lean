module

public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-!
# Limiting station of the transverse chord

The interpolation weight of S is bounded by the ratio of the distances
of T and S to the axis. Both distances may tend to zero.
-/
namespace Tame.Arc
open Filter Topology

theorem cross_limit {xT xS fT fS : ℕ → ℝ} {t s : ℝ}
    (pt : ∀ i, 0 < xT i) (ns : ∀ i, xS i < 0)
    (rt : Tendsto (fun i => |xT i| / |xS i|) atTop (𝓝 0))
    (ct : Tendsto fT atTop (𝓝 t)) (cs : Tendsto fS atTop (𝓝 s)) :
    Tendsto (fun i => fT i - (fT i - fS i)/(xT i - xS i)*xT i) atTop (𝓝 t) := by
  have weight : Tendsto (fun i => xT i / (xT i - xS i)) atTop (𝓝 0) := by
    refine squeeze_zero (fun i => div_nonneg (pt i).le
      (sub_nonneg.mpr ((ns i).trans (pt i)).le)) ?_ rt
    intro i
    rw [abs_of_pos (pt i),abs_of_neg (ns i),sub_eq_add_neg]
    exact div_le_div_of_nonneg_left (pt i).le (neg_pos.mpr (ns i))
      (le_add_of_nonneg_left (pt i).le)
  simpa only [Pi.sub_apply,Pi.mul_apply,div_mul_eq_mul_div,mul_div_assoc,mul_zero,sub_zero]
    using ct.sub ((ct.sub cs).mul weight)

end Tame.Arc
