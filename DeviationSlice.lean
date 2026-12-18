module

public import RatioSlice

@[expose] public section

/-!
# A fixed point away from the limiting line

If the slope difference has the same sign as the transverse coordinate
of E, any sufficiently small fixed fraction of EP gives a strict slice
for all sufficiently late indices. The proof treats either orientation
of the transverse coordinate.
-/
namespace Tame.Triangle
open Filter Topology Set

private theorem between_by_sign {a b x : ℝ} (ha : 0 < a * x) (hb : 0 < (b-a) * x) :
    a ∈ uIoo 0 b := by
  rcases mul_pos_iff.mp ha with ⟨pa,px⟩ | ⟨na,nx⟩
  · exact mem_uIoo_of_lt pa (sub_pos.mp (pos_of_mul_pos_left hb px.le))
  · exact mem_uIoo_of_gt (sub_neg.mp (neg_of_mul_pos_left hb nx.le)) na

theorem fixed_deviation_slice {ℓ x V T u : ℝ} {v t q r : ℕ → ℝ}
    (hV : 0 < V) (hVT : V < T) (hx : x ≠ 0)
    (cv : Tendsto v atTop (𝓝 V)) (ct : Tendsto t atTop (𝓝 T))
    (cq : Tendsto q atTop (𝓝 0)) (cr : Tendsto r atTop (𝓝 0))
    (side : ∀ᶠ n in atTop, 0 < (q n - r n) * x)
    (hu : 0 < u) (hy : u * ℓ < V) :
    ∀ᶠ n in atTop, u * ℓ < v n ∧ 0 < v n ∧ v n < t n ∧
      (q n - r n) * v n ∈ uIoo 0
        ((u*x - r n * (u*ℓ)) * (t n - v n) / (t n - u*ℓ)) := by
  have hden := sub_pos.mpr (hy.trans hVT)
  have right : Tendsto
      (fun n => (u*x - r n * (u*ℓ)) * (t n - v n) / (t n - u*ℓ))
      atTop (𝓝 (u*x * (T-V) / (T-u*ℓ))) := by
    have H := (((tendsto_const_nhds (x := u*x)).sub (cr.mul_const (u*ℓ))).mul (ct.sub cv)).div
      (ct.sub (tendsto_const_nhds (x := u*ℓ))) hden.ne'
    change Tendsto (fun n => (u*x - r n * (u*ℓ)) * (t n - v n) / (t n - u*ℓ)) atTop _ at H
    simpa only [zero_mul,sub_zero] using H
  have left : Tendsto (fun n => (q n - r n) * v n) atTop (𝓝 0) := by
    simpa only [sub_zero,zero_mul] using (cq.sub cr).mul cv
  have away : 0 < (u*x * (T-V) / (T-u*ℓ) - 0) * x := by
    rw [sub_zero,div_mul_eq_mul_div,mul_right_comm (u*x),mul_assoc u]
    exact div_pos (mul_pos (mul_pos hu (mul_self_pos.mpr hx)) (sub_pos.mpr hVT)) hden
  have sep : ∀ᶠ n in atTop, v n < t n :=
    ((ct.sub cv).eventually_const_lt (sub_pos.mpr hVT)).mono fun _ h => sub_pos.mp h
  filter_upwards [cv.eventually_const_lt hy,cv.eventually_const_lt hV,sep,side,
    ((right.sub left).mul_const x).eventually_const_lt away] with n hyv hv hvt hs hb
  refine ⟨hyv,hv,hvt,between_by_sign ?_ hb⟩
  rw [mul_right_comm]
  exact mul_pos hs hv

theorem deviation_slice {ℓ x V T ε : ℝ} {v t q r : ℕ → ℝ}
    (hV : 0 < V) (hVT : V < T) (hx : x ≠ 0)
    (cv : Tendsto v atTop (𝓝 V)) (ct : Tendsto t atTop (𝓝 T))
    (cq : Tendsto q atTop (𝓝 0)) (cr : Tendsto r atTop (𝓝 0))
    (side : ∀ᶠ n in atTop, 0 < (q n - r n) * x) (hε : 0 < ε) :
    ∃ u ∈ Ioo (0:ℝ) 1, u < ε ∧ u * ℓ < V ∧
      ∀ᶠ n in atTop, u * ℓ < v n ∧ 0 < v n ∧ v n < t n ∧
        (q n - r n) * v n ∈ uIoo 0
          ((u*x - r n * (u*ℓ)) * (t n - v n) / (t n - u*ℓ)) := by
  let w (n : ℕ) := 1 / ((n : ℝ) + 1)
  have cw : Tendsto w atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have cy : Tendsto (fun n => w n * ℓ) atTop (𝓝 0) := by
    simpa only [zero_mul] using cw.mul_const ℓ
  obtain ⟨n,h₁,h₂,h₃⟩ := ((cw.eventually_lt_const one_pos).and
    ((cw.eventually_lt_const hε).and (cy.eventually_lt_const hV))).exists
  have pos : 0 < w n := one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) one_pos)
  exact ⟨w n,⟨pos,h₁⟩,h₂,h₃,fixed_deviation_slice hV hVT hx cv ct cq cr side pos h₃⟩

end Tame.Triangle
