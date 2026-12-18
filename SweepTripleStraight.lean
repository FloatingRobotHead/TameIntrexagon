module

public import SweepTripleSlopes

@[expose] public section

/-!
# Straight and one-sided anchor neighborhoods

If the anchors lie on the limiting axis, the slope of PG divided by μ
has a positive limit. Its sum with the normalized gap controls PV.
-/
namespace Tame.Ray.Box.ScaleArray.Sweep
open Filter Topology
noncomputable section

namespace Converges
variable {A U T P V G : ℕ → Space} {μ a v g : ℕ → ℝ}
  {A₀ U₀ T₀ : Space} {a₀ v₀ g₀ : ℝ}
  (h : Converges A U T P V G μ a v g A₀ U₀ T₀ a₀ v₀ g₀)
  (l x : Space →ₗ[ℝ] ℝ)
include h

theorem one_sided (hl : 0 < l U₀) (ha : 1 ≤ a₀) (hv : a₀ < v₀) (hg : v₀ < g₀)
    (hd : 0 < area l x U₀ T₀) (side : ∀ᶠ i in atTop, x (A i - P i) ≤ 0) :
    ∀ᶠ i in atTop, 0 < slope l x (P i) (G i) ∧ slope l x (P i) (G i) < slope l x (P i) (V i) := by
  filter_upwards [h.same_side l x hl ha hv hg hd,side] with i hi hj
  have neg := (sub_pos.mp hi.2.2.2.1).trans_le hj
  exact ⟨pos_of_mul_neg_left neg hi.1.le,hi.2.2.2.2⟩

theorem straight_limit (hl : 0 < l U₀) (ha : 1 ≤ a₀) (hg : a₀ < g₀)
    (axis : ∀ᶠ i in atTop, x (A i - P i) = 0) :
    Tendsto (fun i => slope l x (P i) (G i) / μ i) atTop
      (𝓝 (area l x U₀ T₀ / (4 * l U₀) / (a₀ * l U₀))) := by
  have pos := mul_pos (lt_of_lt_of_le zero_lt_one ha) hl
  have hh := (h.anchor_long l).neg
  rw [neg_neg] at hh
  apply ((h.offset_limit l x hl hg).div hh pos.ne').congr'
  filter_upwards [axis,hh.eventually_const_lt pos] with i hi neq
  change 0 < -l (A i - P i) at neq
  have ne := (neg_pos.mp neq).ne
  simp only [Pi.div_apply,hi,zero_sub]
  field_simp

theorem straight_bounds (hl : 0 < l U₀) (ha : 1 ≤ a₀) (hv : a₀ < v₀) (hg : v₀ < g₀)
    (hd : 0 < area l x U₀ T₀) (axis : ∀ᶠ i in atTop, x (A i - P i) = 0) :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ᶠ i in atTop, c * μ i < slope l x (P i) (G i) ∧
      slope l x (P i) (G i) < slope l x (P i) (V i) ∧ slope l x (P i) (V i) < C * μ i := by
  let r := area l x U₀ T₀ / (4 * l U₀) / (a₀ * l U₀)
  let s := (3*v₀+1) * area l x U₀ T₀ / (2*(v₀-a₀)*(l U₀)^2)
  have pr : 0 < r := div_pos (div_pos hd (by positivity))
    (mul_pos (lt_of_lt_of_le zero_lt_one ha) hl)
  have ps : 0 < s := div_pos (mul_pos (by linarith) hd)
    (mul_pos (mul_pos (by norm_num) (sub_pos.mpr hv)) (sq_pos_of_pos hl))
  have cr := h.straight_limit l x hl ha (hv.trans hg) axis
  have cq : Tendsto (fun i => slope l x (P i) (V i) / μ i) atTop (𝓝 (s+r)) := by
    simpa only [← add_div,sub_add_cancel] using (h.slope_gap_limit l x hl hv (hv.trans hg)).add cr
  refine ⟨r/2,s+r+1,half_pos pr,by linarith,?_⟩
  filter_upwards [cr.eventually_const_lt (half_lt_self pr),
    cq.eventually_lt_const (lt_add_one (s+r)),h.same_side l x hl ha hv hg hd] with i lo hi side
  exact ⟨(lt_div_iff₀ (h.pos i)).mp lo,side.2.2.2.2,(div_lt_iff₀ (h.pos i)).mp hi⟩

end Converges
end
end Tame.Ray.Box.ScaleArray.Sweep
