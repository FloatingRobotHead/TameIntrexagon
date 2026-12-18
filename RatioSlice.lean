module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A crossing obtained from a uniform lower bound on slope ratios

With the transverse coordinate of Y equal to zero the bounds for the
open slice have an equivalent formulation in terms of q/r. The lower
threshold vanishes as the stations of Q and Y approach the same point.
-/
namespace Tame.Triangle
open Filter Topology Set

theorem ratio_slice {y v t q r : ℝ} (hy : 0 < y) (hyv : y < v) (hvt : v < t)
    (hr : 0 < r) (lo : t * (v-y) / (v * (t-y)) < q/r) (hi : q/r < 1) :
    (q-r) * v ∈ uIoo 0 ((0 - r*y) * (t-v) / (t-y)) := by
  have hv := hy.trans hyv
  have hty := sub_pos.mpr (hyv.trans hvt)
  have cross := (div_lt_div_iff₀ (mul_pos hv hty) hr).mp lo
  have diff : q < r := by simpa only [one_mul] using (div_lt_iff₀ hr).mp hi
  have edge : (0 - r*y) * (t-v) / (t-y) < (q-r) * v := by
    apply (div_lt_iff₀ hty).mpr
    linarith only [cross]
  exact mem_uIoo_of_gt edge (mul_neg_of_neg_of_pos (sub_neg.mpr diff) hv)

theorem ratio_slice_eventually {V T d : ℝ} {y v t q r : ℕ → ℝ}
    (hV : 0 < V) (hVT : V < T) (hd : 0 < d)
    (cy : Tendsto y atTop (𝓝 V)) (cv : Tendsto v atTop (𝓝 V))
    (ct : Tendsto t atTop (𝓝 T)) (ord : ∀ᶠ n in atTop, y n < v n)
    (rat : ∀ᶠ n in atTop, 0 < r n ∧ d < q n / r n ∧ q n / r n < 1) :
    ∀ᶠ n in atTop, 0 < y n ∧ y n < v n ∧ 0 < v n ∧ v n < t n ∧
      (q n - r n) * v n ∈ uIoo 0 ((0 - r n * y n) * (t n - v n) / (t n - y n)) := by
  have limit : Tendsto (fun n => t n * (v n - y n) / (v n * (t n - y n))) atTop (𝓝 0) := by
    have H := (ct.mul (cv.sub cy)).div (cv.mul (ct.sub cy)) (mul_pos hV (sub_pos.mpr hVT)).ne'
    change Tendsto (fun n => t n * (v n - y n) / (v n * (t n - y n))) atTop _ at H
    simpa only [sub_self,mul_zero,zero_div] using H
  have sep : ∀ᶠ n in atTop, v n < t n :=
    ((ct.sub cv).eventually_const_lt (sub_pos.mpr hVT)).mono fun _ h => sub_pos.mp h
  filter_upwards [cy.eventually_const_lt hV,ord,sep,
    rat,limit.eventually_lt_const hd] with n hy hyv hvt hrat bound
  exact ⟨hy,hyv,hy.trans hyv,hvt,ratio_slice hy hyv hvt hrat.1 (bound.trans hrat.2.1) hrat.2.2⟩


/-- Move strictly back along a station coordinate by a vanishing amount. -/
noncomputable def sliceStation (V : ℝ) (n : ℕ) : ℝ := V - 1 / ((n : ℝ) + 1)

theorem sliceStation_lt (V : ℝ) (n : ℕ) : sliceStation V n < V :=
  sub_lt_self _ (one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) one_pos))

theorem sliceStation_limit (V : ℝ) : Tendsto (sliceStation V) atTop (𝓝 V) := by
  have H := (tendsto_const_nhds (x := V)).sub
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  change Tendsto (sliceStation V) atTop (𝓝 (V - 0)) at H
  simpa only [sub_zero] using H

theorem ratio_slice_from_right {V T d : ℝ} {v t q r : ℕ → ℝ}
    (hV : 0 < V) (hVT : V < T) (hd : 0 < d)
    (cv : Tendsto v atTop (𝓝 V)) (ct : Tendsto t atTop (𝓝 T))
    (ord : ∀ᶠ n in atTop, V < v n)
    (rat : ∀ᶠ n in atTop, 0 < r n ∧ d < q n / r n ∧ q n / r n < 1) :
    ∀ᶠ n in atTop, 0 < sliceStation V n ∧ sliceStation V n < v n ∧ 0 < v n ∧ v n < t n ∧
      (q n - r n) * v n ∈ uIoo 0
        ((0 - r n * sliceStation V n) * (t n - v n) / (t n - sliceStation V n)) :=
  ratio_slice_eventually hV hVT hd (sliceStation_limit V) cv ct
    (ord.mono fun n hn => (sliceStation_lt V n).trans hn) rat

/-- The approach direction can also be arbitrary. Back up from the
smaller of the limiting and current stations. -/
theorem exists_ratio_slice {V T d : ℝ} {v t q r : ℕ → ℝ}
    (hV : 0 < V) (hVT : V < T) (hd : 0 < d)
    (cv : Tendsto v atTop (𝓝 V)) (ct : Tendsto t atTop (𝓝 T))
    (rat : ∀ᶠ n in atTop, 0 < r n ∧ d < q n / r n ∧ q n / r n < 1) :
    ∃ y : ℕ → ℝ, Tendsto y atTop (𝓝 V) ∧ (∀ n, y n < V) ∧
      ∀ᶠ n in atTop, 0 < y n ∧ y n < v n ∧ 0 < v n ∧ v n < t n ∧
        (q n - r n) * v n ∈ uIoo 0 ((0 - r n * y n) * (t n - v n) / (t n - y n)) := by
  let y n := sliceStation (min V (v n)) n
  have cm : Tendsto (fun n => min V (v n)) atTop (𝓝 V) := by
    simpa only [min_self] using (tendsto_const_nhds (x := V)).min cv
  have cy : Tendsto y atTop (𝓝 V) := by
    simpa only [y,sliceStation,sub_zero] using
      cm.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have small (n : ℕ) : y n < min V (v n) := sliceStation_lt _ _
  exact ⟨y,cy,fun n => (small n).trans_le (min_le_left _ _),
    ratio_slice_eventually hV hVT hd cy cv ct
      (Eventually.of_forall fun n => (small n).trans_le (min_le_right _ _)) rat⟩

end Tame.Triangle
