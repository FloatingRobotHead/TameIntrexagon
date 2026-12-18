module

public import MarkerRatioModel

@[expose] public section

/-! One numerical bound works in either traversal. It tends to zero
uniformly in the choice of the second index. -/
namespace Tame.Ray.Box.ScaleArray
open Filter Topology Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} (A : ScaleArray K L)

def narrowBound (m n : ℕ) : ℝ := 4*A.upper*A.μ m n/A.p m + A.μ m n/A.p m

theorem narrowBound_zero (n : ℕ → ℕ) :
    Tendsto (fun m => A.narrowBound m (n m)) atTop (𝓝 0) := by
  have small : Tendsto (fun m => A.μ m (n m)/A.p m) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds A.p_zero ?_ ?_
    · exact fun m => (div_pos (A.sizes m (n m)).2.2.1 (A.sizes m (n m)).1).le
    intro m
    obtain ⟨hp,_,_,_,_,_,sq⟩ := A.sizes m (n m)
    exact (div_le_iff₀ hp).mpr (by rwa [← pow_two])
  simpa only [narrowBound,mul_div_assoc,mul_zero,add_zero] using
    (small.const_mul (4*A.upper)).add small

namespace Cluster
variable {A} {m n : ℕ} {E : PlaneEquation A.P} {a b : ℝ} (c : A.Cluster m n E a b)

theorem narrow_pentagon (pic : c.picture) :
    ∃ rev : Bool, c.StationOrder rev ∧
      let P := K.curve ∘ fiveTimes c.t rev
      Narrow (P 0) (P 1) (P 2) (P 3) (P 4) (A.narrowBound m n) := by
  obtain ⟨hp,small,hμ,ma,_⟩ := A.sizes m n
  rcases pic with h|h
  · refine ⟨false,h.2.1,?_⟩
    simp only [Function.comp_apply,curve_fiveTimes]
    exact h.narrow_bound hp le_rfl (c.bound false).2 hμ ma
  refine ⟨true,h.2.1,?_⟩
  simp only [Function.comp_apply,curve_fiveTimes]
  exact h.narrow_bound hp (by linarith only [small]) (c.bound true).2 hμ ma

end Cluster
end
end Tame.Ray.Box.ScaleArray
