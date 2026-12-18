module

public import Tame.Statement
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-!
# Selecting Q inside a subarc that crosses the slope of G

Use a negative station y for Y on the axis through P. On the subarc
the station v lies strictly between zero and t. Divide the transverse
displacement X-rv by t-v. The open slice is exactly the interval
between zero and the positive constant (0-ry)/(t-y) in that coordinate.
-/
namespace Tame.Triangle
open Set Filter Topology

private theorem cross_inside {a b c : ℝ} {f : ℝ → ℝ} (cf : ContinuousOn f (uIcc a b))
    (lo : f a < c) (hi : c < f b) : ∃ z ∈ uIoo a b, f z = c := by
  rcases le_total a b with ab|ba
  · rw [uIcc_of_le ab] at cf
    rw [uIoo_of_le ab]
    exact intermediate_value_Ioo ab cf ⟨lo,hi⟩
  rw [uIcc_of_ge ba] at cf
  rw [uIoo_of_ge ba]
  exact intermediate_value_Ioo' ba cf ⟨lo,hi⟩

theorem negative_station {H : ℝ → Space} {L X : Space →ₗ[ℝ] ℝ} {P : Space}
    {a b y t r : ℝ} (ch : Continuous H) (hy : y < 0) (hr : 0 < r)
    (bounds : ∀ f ∈ uIcc a b, 0 < L (H f - P) ∧ L (H f - P) < t)
    (ha : X (H a - P) = 0) (hb : r * L (H b - P) < X (H b - P)) :
    ∃ f ∈ uIoo a b, ∃ q : ℝ, r < q ∧ X (H f - P) = q * L (H f - P) ∧
      y < L (H f - P) ∧ 0 < L (H f - P) ∧ L (H f - P) < t ∧
      (q-r) * L (H f - P) ∈ uIoo 0
        ((0-r*y) * (t - L (H f - P)) / (t-y)) := by
  let v (f : ℝ) := L (H f - P)
  let x (f : ℝ) := X (H f - P)
  let g (f : ℝ) := (x f - r*v f) / (t-v f)
  have cv : Continuous v := L.continuous_of_finiteDimensional.comp (ch.sub continuous_const)
  have cx : Continuous x := X.continuous_of_finiteDimensional.comp (ch.sub continuous_const)
  have cg : ContinuousOn g (uIcc a b) :=
    (cx.sub (continuous_const.mul cv)).continuousOn.div
      (continuous_const.sub cv).continuousOn fun f hf => (sub_pos.mpr (bounds f hf).2).ne'
  obtain ⟨pa,ta⟩ := bounds a left_mem_uIcc
  have neg : g a < 0 := div_neg_of_neg_of_pos
    (sub_neg.mpr (ha.trans_lt (mul_pos hr pa))) (sub_pos.mpr ta)
  have pos : 0 < g b :=
    div_pos (sub_pos.mpr hb) (sub_pos.mpr (bounds b right_mem_uIcc).2)
  have bound : 0 < (0-r*y)/(t-y) :=
    div_pos (sub_pos.mpr (mul_neg_of_pos_of_neg hr hy)) (sub_pos.mpr (hy.trans (pa.trans ta)))
  obtain ⟨c,hc,lim⟩ := exists_between (lt_min pos bound)
  obtain ⟨f,hf,he⟩ := cross_inside cg (neg.trans hc) (lt_min_iff.mp lim).1
  obtain ⟨pv,tv⟩ := bounds f (uIoo_subset_uIcc_self hf)
  have tv' : 0 < t - v f := sub_pos.mpr tv
  let q := x f / v f
  have eq : q * v f = x f := div_mul_cancel₀ (x f) pv.ne'
  have hit : (q-r) * v f = c * (t-v f) := by
    rw [sub_mul,eq]
    exact (div_eq_iff tv'.ne').mp he
  have lower : 0 < (q-r)*v f := hit.symm ▸ mul_pos hc tv'
  refine ⟨f,hf,q,sub_pos.mp (pos_of_mul_pos_left lower pv.le),eq.symm,
    hy.trans pv,pv,tv,mem_uIoo_of_lt lower ?_⟩
  rw [hit,← div_mul_eq_mul_div]
  exact mul_lt_mul_of_pos_right (lt_min_iff.mp lim).2 tv'


/-- For a shrinking subarc it suffices to check station bounds at
the limiting point. The arriving times may approach from either side. -/
theorem negative_station_eventually {H : ℝ → Space} {L X : Space →ₗ[ℝ] ℝ} {P : Space}
    {a y T : ℝ} {b t r : ℕ → ℝ} (ch : Continuous H) (hy : y < 0)
    (cb : Tendsto b atTop (𝓝 a)) (ct : Tendsto t atTop (𝓝 T))
    (vpos : 0 < L (H a - P)) (vlt : L (H a - P) < T)
    (ha : X (H a - P) = 0)
    (late : ∀ᶠ n in atTop, 0 < r n ∧ r n * L (H (b n) - P) < X (H (b n) - P)) :
    ∀ᶠ n in atTop, ∃ f ∈ uIoo a (b n), ∃ q : ℝ, r n < q ∧ X (H f - P) = q * L (H f - P) ∧
      y < L (H f - P) ∧ 0 < L (H f - P) ∧ L (H f - P) < t n ∧
      (q-r n) * L (H f - P) ∈ uIoo 0
        ((0-r n*y) * (t n - L (H f - P)) / (t n-y)) := by
  obtain ⟨m,vm,mt⟩ := exists_between vlt
  have cv : Continuous (fun f => L (H f - P)) :=
    L.continuous_of_finiteDimensional.comp (ch.sub continuous_const)
  have near := (cv.tendsto a) (Ioo_mem_nhds vpos vm)
  have all := tendsto_smallSets_iff.mp (tendsto_const_nhds.uIcc cb) _ near
  filter_upwards [all,ct.eventually_const_lt mt,late] with n bounds below signs
  apply negative_station ch hy signs.1 _ ha signs.2
  intro f hf
  have h : L (H f - P) ∈ Ioo 0 m := bounds hf
  exact ⟨h.1,h.2.trans below⟩

end Tame.Triangle
