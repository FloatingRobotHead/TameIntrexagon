module

public import SweepTripleArea

@[expose] public section

/-!
# Fixed-coordinate form of the three-hit calculation

The first limit measures how far the anchor lies above PG. The second
measures the slope difference between PV and PG. Only the longitudinal
separations need to be nonzero.
-/
namespace Tame.Ray.Box.ScaleArray.Sweep
open Filter Topology
noncomputable section

def slope (l x : Space →ₗ[ℝ] ℝ) (P G : Space) := x (G-P) / l (G-P)

namespace Converges
variable {A U T P V G : ℕ → Space} {μ a v g : ℕ → ℝ}
  {A₀ U₀ T₀ : Space} {a₀ v₀ g₀ : ℝ}
  (h : Converges A U T P V G μ a v g A₀ U₀ T₀ a₀ v₀ g₀)
  (l x : Space →ₗ[ℝ] ℝ)
include h

theorem offset_limit (hl : 0 < l U₀) (hg : a₀ < g₀) :
    Tendsto (fun i => (x (A i - P i) - slope l x (P i) (G i) * l (A i - P i)) / μ i)
      atTop (𝓝 (area l x U₀ T₀ / (4 * l U₀))) := by
  have ag := sub_pos.mpr hg
  have good := mul_pos ag hl
  have t := (h.anchor_area_limit l x).div (h.long_last l) good.ne'
  rw [show (g₀-a₀) * area l x U₀ T₀ / 4 / ((g₀-a₀) * l U₀) =
    area l x U₀ T₀ / (4 * l U₀) by field_simp] at t
  apply t.congr'
  filter_upwards [(h.long_last l).eventually (lt_mem_nhds good)] with i hi
  change 0 < l (G i - P i) at hi
  unfold slope
  rw [lateral l x _ _ _ hi.ne',div_right_comm]
  rfl

theorem slope_gap_limit (hl : 0 < l U₀) (hv : a₀ < v₀) (hg : a₀ < g₀) :
    Tendsto (fun i => (slope l x (P i) (V i) - slope l x (P i) (G i)) / μ i)
      atTop (𝓝 ((3*v₀+1) * area l x U₀ T₀ / (2*(v₀-a₀)*(l U₀)^2))) := by
  have ag := sub_pos.mpr hg
  have av := sub_pos.mpr hv
  have eg := mul_pos ag hl
  have ev := mul_pos av hl
  have t := (h.middle_area_limit l x).div ((h.long_last l).mul (h.long_middle l))
    (mul_pos eg ev).ne'
  rw [show (g₀-a₀) * (3*v₀+1) * area l x U₀ T₀ / 2 / ((g₀-a₀) * l U₀ * ((v₀-a₀) * l U₀)) =
    (3*v₀+1) * area l x U₀ T₀ / (2*(v₀-a₀)*(l U₀)^2) by field_simp] at t
  apply t.congr'
  filter_upwards [(h.long_last l).eventually (lt_mem_nhds eg),
    (h.long_middle l).eventually (lt_mem_nhds ev)] with i gi vi
  change 0 < l (G i - P i) at gi
  change 0 < l (V i - P i) at vi
  unfold slope
  rw [slopes l x _ _ _ gi.ne' vi.ne',div_right_comm]
  rfl

theorem anchor_long :
    Tendsto (fun i => l (A i - P i)) atTop (𝓝 (-(a₀*l U₀))) := by
  have hh := (l.continuous_of_finiteDimensional.tendsto _).comp (h.anchor.sub h.first_hit)
  change Tendsto (fun i => l (A i - P i)) atTop _ at hh
  simpa only [Function.comp_apply,sub_add_cancel_left,map_neg,map_smul,smul_eq_mul,
    sub_add_eq_sub_sub,sub_self,zero_sub] using hh

theorem same_side (hl : 0 < l U₀) (ha : 1 ≤ a₀) (hv : a₀ < v₀) (hg : v₀ < g₀)
    (hd : 0 < area l x U₀ T₀) :
    ∀ᶠ i in atTop, l (A i - P i) < 0 ∧ 0 < l (V i - P i) ∧ l (V i - P i) < l (G i - P i) ∧
      0 < x (A i - P i) - slope l x (P i) (G i) * l (A i - P i) ∧
      slope l x (P i) (G i) < slope l x (P i) (V i) := by
  have ea := (h.anchor_long l).eventually
    (gt_mem_nhds (neg_lt_zero.mpr (mul_pos (lt_of_lt_of_le zero_lt_one ha) hl)))
  have ev := (h.long_middle l).eventually (lt_mem_nhds (mul_pos (sub_pos.mpr hv) hl))
  have eg := (h.long_last l).sub (h.long_middle l)
  have sep : 0 < (g₀-a₀)*l U₀ - (v₀-a₀)*l U₀ :=
    sub_pos.mpr (mul_lt_mul_of_pos_right (sub_lt_sub_right hg _) hl)
  have off := (h.offset_limit l x hl (hv.trans hg)).eventually
    (lt_mem_nhds (div_pos hd (by positivity)))
  have gap := (h.slope_gap_limit l x hl hv (hv.trans hg)).eventually
    (lt_mem_nhds (div_pos (mul_pos (by linarith) hd)
      (mul_pos (mul_pos (by norm_num) (sub_pos.mpr hv)) (sq_pos_of_pos hl))))
  filter_upwards [ea,ev,eg.eventually (lt_mem_nhds sep),off,gap] with i hi hj hk he hf
  exact ⟨hi,hj,sub_pos.mp hk,(div_pos_iff_of_pos_right (h.pos i)).mp he,
    sub_pos.mp ((div_pos_iff_of_pos_right (h.pos i)).mp hf)⟩

end Converges
end
end Tame.Ray.Box.ScaleArray.Sweep
