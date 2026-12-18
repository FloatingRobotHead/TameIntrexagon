module

public import CutLimit
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-!
# Crossings near the limiting axis

The same strict conditions cover a point approaching the axis and a small
fixed displacement from it. The allowed size of that fixed displacement
is chosen before the sequences of stations and slopes.
-/
namespace Tame.Triangle
open Set Filter Topology

def AxisContact (H : ℝ → Space) (L X : Space →ₗ[ℝ] ℝ) (P : Space) (w g Y : ℝ) : Prop :=
  (0:ℝ) ∈ uIoo (X (H w-P)) (X (H g-P)) ∧
    ∀ f ∈ uIcc w g, X (H f-P) = 0 → L (H f-P) < Y

namespace AxisContact
variable {H : ℝ → Space} {L X : Space →ₗ[ℝ] ℝ} {P : Space}
  {w g Y T : ℝ} {y z t r : ℕ → ℝ}

private theorem at_axis (h : AxisContact H L X P w g Y) (lt : Y < T) :
    T*(0-0*Y) ∈ uIoo (cutForm L X Y 0 T 0 (H w-P)) (cutForm L X Y 0 T 0 (H g-P)) ∧
    ∀ f ∈ uIcc w g, cutForm L X Y 0 T 0 (H f-P) = T*(0-0*Y) → L (H f-P) < Y := by
  have ht := sub_pos.mpr lt
  simp only [cutForm_apply,zero_mul,sub_zero,mul_zero]
  constructor
  · have b := h.1
    rw [uIoo_eq_union] at b
    rcases b with ⟨l,u⟩ | ⟨l,u⟩
    · exact mem_uIoo_of_lt (mul_neg_of_pos_of_neg ht l) (mul_pos ht u)
    exact mem_uIoo_of_gt (mul_neg_of_pos_of_neg ht l) (mul_pos ht u)
  exact fun f hf e => h.2 f hf ((mul_eq_zero.mp e).resolve_left ht.ne')

theorem cuts (h : AxisContact H L X P w g Y) (cH : Continuous H)
    (cy : Tendsto y atTop (𝓝 Y)) (cz : Tendsto z atTop (𝓝 0))
    (ct : Tendsto t atTop (𝓝 T)) (cr : Tendsto r atTop (𝓝 0)) (lt : Y < T) :
    ∀ᶠ n in atTop, ∃ f ∈ uIcc w g,
      cutForm L X (y n) (z n) (t n) (r n) (H f-P) = t n*(z n-r n*y n) ∧ L (H f-P) < y n :=
  cut_limit cH cy cz ct cr (h.at_axis lt).1 (h.at_axis lt).2

private theorem uniformly_small {B : ℝ → Prop}
    (ev : ∀ u : ℕ → ℝ, Tendsto u atTop (𝓝 0) → ∀ᶠ n in atTop, B (u n)) :
    ∃ ε > 0, ∀ u ∈ Ioo (0:ℝ) ε, B u := by
  by_contra! bad
  let a (n : ℕ) := 1 / ((n : ℝ) + 1)
  have ca : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have pos (n : ℕ) : 0 < a n := one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) one_pos)
  choose u hu fail using fun n => bad (a n) (pos n)
  have cu : Tendsto u atTop (𝓝 0) :=
    tendsto_const_nhds.squeeze ca (fun n => (hu n).1.le) (fun n => (hu n).2.le)
  obtain ⟨n,hn⟩ := (ev u cu).exists
  exact fail n hn

theorem deviation (h : AxisContact H L X P w g 0) (cH : Continuous H)
    (ht : 0 < T) (ℓ x : ℝ) :
    ∃ ε > 0, ∀ u ∈ Ioo (0:ℝ) ε, ∀ {t r : ℕ → ℝ},
      Tendsto t atTop (𝓝 T) → Tendsto r atTop (𝓝 0) →
      ∀ᶠ n in atTop, ∃ f ∈ uIcc w g,
        cutForm L X (u*ℓ) (u*x) (t n) (r n) (H f-P) =
          t n*(u*x-r n*(u*ℓ)) ∧ L (H f-P) < u*ℓ := by
  apply uniformly_small
  intro u cu
  have cy : Tendsto (fun n => u n*ℓ) atTop (𝓝 0) := by simpa only [zero_mul] using cu.mul_const ℓ
  have cz : Tendsto (fun n => u n*x) atTop (𝓝 0) := by simpa only [zero_mul] using cu.mul_const x
  obtain ⟨st,bl⟩ := h.at_axis ht
  filter_upwards [cut_limit_all cH cy cz tendsto_const_nhds tendsto_const_nhds st bl]
    with i hi t r ct cr
  exact cut_limit cH tendsto_const_nhds tendsto_const_nhds ct cr hi.1 hi.2

end AxisContact
end Tame.Triangle
