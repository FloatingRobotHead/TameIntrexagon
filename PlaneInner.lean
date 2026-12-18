module

public import PlaneCompress
public import PlaneDisk

@[expose] public section

/-! Compress the part of the bounded complementary component away from
a neighborhood of the separator, keeping a round boundary round. -/
namespace Tame
open Set Metric
local notation "P" => (ℝ × ℝ)

theorem plane_inner {K V : Set P} (cp : IsCompact K) (cn : IsConnected K)
    (h0 : (0:P) ∉ K) (bd : Bornology.IsBounded (pathComponentIn Kᶜ 0))
    (ov : IsOpen V) (kv : K ⊆ V)
    {r : ℝ} (hr : 0 < r) (small : ∀ x ∈ K, r < ‖x‖) :
    ∃ (h : P ≃ₜ P) (a : ℝ), 0 < a ∧ a < r ∧ h 0 = 0 ∧
      EqOn h id (pathComponentIn Kᶜ 0)ᶜ ∧
      (∀ x, a ≤ ‖h x‖ ↔ r ≤ ‖x‖) ∧ ∀ x ∈ pathComponentIn Kᶜ 0, x ∉ V → ‖h x‖ < r := by
  let U := pathComponentIn Kᶜ (0:P)
  have closed : IsCompact (closure U) :=
    isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure,bd.closure⟩
  have incl : closure U \ V ⊆ U := by
    intro x hx
    by_contra bad
    have fr : x ∈ frontier U := ⟨hx.1,fun h => bad (interior_subset h)⟩
    exact hx.2 (kv (not_not.mp (frontier_reached cp.isClosed.isOpen_compl 0 fr)))
  obtain ⟨R,rR,disk⟩ := larger_inner_disk cp cn hr small
  obtain ⟨G,fix,send,zero,t,ht,sc⟩ := plane_compress cp.isClosed cn h0 bd
    ((closed.diff ov).union (isCompact_closedBall 0 R)) (union_subset incl disk)
    (mem_pathComponentIn_self h0) isOpen_ball (mem_ball_self hr)
  exact adjust_inner_disk hr rR disk G fix send zero ht (by simpa using sc)

end Tame
