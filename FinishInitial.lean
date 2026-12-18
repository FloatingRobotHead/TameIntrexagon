module

public import PlaneBounded
public import PlaneBounds

@[expose] public section

/-! Translate a point of the bounded complementary component to the origin.
The compact separator then lies strictly between two concentric squares. -/
namespace Tame
open Set
local notation "P" => (ℝ × ℝ)

theorem initial_plane_chart {C : Set P} (cp : IsCompact C) (cn : IsConnected C)
    (two : TwoSides C) :
    ∃ (e : P ≃ₜ P) (r R : ℝ), 0 < r ∧ (0:P) ∉ e '' C ∧
      Bornology.IsBounded (pathComponentIn (e '' C)ᶜ 0) ∧
      (∀ x ∈ e '' C, r < ‖x‖) ∧ (∀ x ∈ e '' C, ‖x‖ < R) := by
  obtain ⟨a,ha,bd⟩ := bounded_side cp two
  let e := Homeomorph.subRight a
  have ea : e a = 0 := sub_self a
  have h0 : (0:P) ∉ e '' C := by
    rw [← ea]
    exact fun h => ha (e.injective.mem_set_image.mp h)
  have b := bounded_image bd e
  rw [ea] at b
  have k := cp.image e.continuous
  obtain ⟨x,hx,m⟩ := k.exists_isMinOn (cn.nonempty.image e) continuous_id.norm.continuousOn
  have pos : 0 < ‖x‖ := norm_pos_iff.mpr (fun h => h0 (h ▸ hx))
  obtain ⟨R,large⟩ := k.isBounded.subset_ball (0:P)
  refine ⟨e,‖x‖/2,R,half_pos pos,h0,b,fun y hy => (half_lt_self pos).trans_le (m hy),?_⟩
  intro y hy
  simpa only [Metric.mem_ball,dist_zero_right] using large hy

end Tame
