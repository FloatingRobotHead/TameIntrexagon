module

public import ConeReduction

@[expose] public section

/-!
# Uniform gaps and the two fixed sections at a row limit

Both section components are closed. Hence every cluster retains the
same two section memberships, as well as the three uniform time gaps.
-/
namespace Tame.Ray.Box
open Set Filter Topology Split
noncomputable section

theorem SectionInterval.isClosed_of_listed {K : Knot} {P S : Set Space}
    (s : SectionInterval K P S) (hp : P ∈ Support.planes K) : IsClosed S := by
  obtain ⟨t,ht,_,eq,_⟩ := s
  have h : K.curve t ∈ range K.curve ∩ P := ⟨mem_range_self _,ht⟩
  rw [eq,connectedComponentIn_eq_image h]
  exact ((knot_compact K).isClosed.inter (listed_closed hp)).isClosedMap_subtype_val _
    isClosed_connectedComponent

namespace ScaleArray
variable {K : Knot} {L : Set (Set Space)} (A : ScaleArray K L)

theorem left_closed : IsClosed A.I := A.pin.left.isClosed_of_listed A.pin.listed
theorem right_closed : IsClosed A.J := A.pin.right.isClosed_of_listed A.pin.listed

namespace Cluster
variable {A} {m n : ℕ} {E : PlaneEquation A.P} {a b : ℝ} (c : A.Cluster m n E a b)

theorem left_end : K.curve (c.t 0) ∈ A.I := by
  apply A.left_closed.mem_of_tendsto ((K.continuous.tendsto _).comp (c.time_limit 0))
  exact Eventually.of_forall fun k => (A.pin.ends _ _ (c.signed k).1).1

theorem right_end : K.curve (c.t 3) ∈ A.J := by
  apply A.right_closed.mem_of_tendsto ((K.continuous.tendsto _).comp (c.time_limit 3))
  exact Eventually.of_forall fun k => (A.pin.ends _ _ (c.signed k).1).2.2.1

theorem right_tip : K.curve (c.t 4) ∈ A.J := by
  apply A.right_closed.mem_of_tendsto ((K.continuous.tendsto _).comp (c.time_limit 4))
  exact Eventually.of_forall fun k => (A.pin.ends _ _ (c.signed k).1).2.2.2

theorem short : c.t 3 < c.t 0 + 1 :=
  c.order.2.2.1.trans (c.order.2.2.2.1.trans_lt c.order.2.2.2.2)

theorem start_bounds : c.t 0 ∈ Icc (0:ℝ) 1 := by
  apply isClosed_Icc.mem_of_tendsto (c.time_limit 0)
  exact Eventually.of_forall fun k => (c.z (c.φ k)).val.1.1.1.property

private theorem solution_gaps {D : ConeTest K} (reg : D.Regular) (z : D.S) :
    let t := timesOf D.hw D.hs z.val
    D.σ ≤ t 2 - t 0 ∧ D.σ ≤ t 3 - t 2 ∧ D.σ ≤ t 0 + 1 - t 5 := by
  obtain ⟨h₁,h₂,_,h₄⟩ := (reg.real _ z.property).gaps
  refine ⟨?_,?_,?_⟩ <;> dsimp [timesOf,orderedTimes,six] <;> linarith

theorem gap_bounds :
    (A.R 0).σ ≤ c.t 2 - c.t 0 ∧ (A.R 0).σ ≤ c.t 3 - c.t 2 ∧
    (A.R 0).σ ≤ c.t 0 + 1 - c.t 5 := by
  have g (k : ℕ) :
      let t := A.clock6 (c.z (c.φ k))
      (A.R 0).σ ≤ t 2 - t 0 ∧ (A.R 0).σ ≤ t 3 - t 2 ∧ (A.R 0).σ ≤ t 0 + 1 - t 5 := by
    rw [← (A.control.common (cell m n (c.φ k))).2.1]
    exact solution_gaps (A.control.marked _).reg (c.z (c.φ k))
  exact ⟨ge_of_tendsto' ((c.time_limit 2).sub (c.time_limit 0)) (fun k => (g k).1),
    ge_of_tendsto' ((c.time_limit 3).sub (c.time_limit 2)) (fun k => (g k).2.1),
    ge_of_tendsto' (((c.time_limit 0).add tendsto_const_nhds).sub (c.time_limit 5))
      (fun k => (g k).2.2)⟩

end Cluster
end ScaleArray
end
end Tame.Ray.Box
